import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128707__k13
/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP.Outside.V_meta_127425__k13 (hostiefofostie, PR #146348). -/

namespace Core

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization

theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def isStrictAsc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictAsc (b :: rest)
theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem not_isEmpty_ne_nil {l : List Nat} (h : (!l.isEmpty) = true) : l ≠ [] := by
  cases l <;> simp at h ⊢
private theorem isStrictAsc_lt_all {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) :
    ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    simp only [isStrictAsc, Bool.and_eq_true] at h
    have hab : a < b := blt_lt h.1
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact hab
    | inr mem => exact Nat.lt_trans hab (ih h.2 x mem)
theorem isStrictAsc_nodup {l : List Nat} (h : isStrictAsc l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    | cons b tail =>
      have hlt := isStrictAsc_lt_all h
      simp only [isStrictAsc, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun mem => Nat.lt_irrefl a (hlt a mem), ih h.2⟩
theorem isStrictAsc_tail {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) : isStrictAsc l = true := by
  cases l with
  | nil => rfl
  | cons b rest => simp only [isStrictAsc, Bool.and_eq_true] at h; exact h.2
theorem isStrictAsc_cons_of_lt_all {a : Nat} {l : List Nat}
    (hlt : ∀ x ∈ l, a < x) (hl : isStrictAsc l = true) : isStrictAsc (a :: l) = true := by
  cases l with
  | nil => rfl
  | cons b rest =>
    have hab : a < b := hlt b (List.mem_cons_self ..)
    have hblt : Nat.blt a b = true := Nat.ble_eq_true_of_le hab
    simp [isStrictAsc, hblt, hl]
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, m => if m == 0 then [] else if (m &&& 1) == 1 then w :: maskWords ws (m >>> 1) else maskWords ws (m >>> 1)
theorem maskWords_sub {ws : List Nat} {m : Nat} : ∀ x ∈ maskWords ws m, x ∈ ws := by
  induction ws generalizing m with
  | nil => intro x hx; cases hx
  | cons w ws ih =>
    intro x hx
    simp only [maskWords] at hx
    split at hx
    · cases hx
    · split at hx
      · cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self ..
        | inr h => exact List.mem_cons_of_mem w (ih x h)
      · exact List.mem_cons_of_mem w (ih x hx)
theorem maskWords_strictAsc {ws : List Nat} {m : Nat} (h : isStrictAsc ws = true) :
    isStrictAsc (maskWords ws m) = true := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [maskWords]
    split
    · rfl
    · split
      · apply isStrictAsc_cons_of_lt_all
        · intro x hx; exact isStrictAsc_lt_all h x (maskWords_sub x hx)
        · exact ih (isStrictAsc_tail h)
      · exact ih (isStrictAsc_tail h)
def full : Nat := 18446744073709551615
def target : Nat := 18085311443111553536
def roots : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,
  18374966859414961920,18446462603027742720,18446744069414584320]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 6 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | w :: ws, r, q => (!w.testBit r || w.testBit q) && rowLeB ws r q
private theorem rowLeB_mem {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    ∀ w ∈ ws, w.testBit r = true → w.testBit q = true := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons u us ih =>
    simp only [rowLeB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
    intro w hw hr
    cases List.mem_cons.mp hw with
    | inl eq =>
      subst eq
      cases ok.1 with
      | inl h => rw [h] at hr; cases hr
      | inr h => exact h
    | inr mem => exact ih ok.2 w mem hr
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  exact rowLeB_mem ok w (List.mem_toFinset.mp hw) hr
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def grid (s : Nat) := tile s (fun _ => 1) 64
def clip (w : Nat) := w &&& full
def rowGrid : Nat :=
  let a := 1 ||| (1 <<< 66)
  let b := a ||| (a <<< 132)
  let c := b ||| (b <<< 264)
  let d := c ||| (c <<< 528)
  let e := d ||| (d <<< 1056)
  e ||| (e <<< 2112)
def diagonalGrid : Nat :=
  let a := 1 ||| (1 <<< 65)
  let b := a ||| (a <<< 130)
  let c := b ||| (b <<< 260)
  let d := c ||| (c <<< 520)
  let e := d ||| (d <<< 1040)
  e ||| (e <<< 2080)
theorem rowGrid_eq : rowGrid = grid 66 := by decide +kernel
theorem diagonalGrid_eq : diagonalGrid = grid 65 := by decide +kernel
def rows (w : Nat) := rowGrid * clip w
def diagonal (w : Nat) := (diagonalGrid * clip w) &&& rowGrid
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/66
  let p:=j % 66
  have hp : p<66 := Nat.mod_lt _ (by decide)
  have pos : 66*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,diagonalGrid_eq,rowGrid_eq,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 66 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 66 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 66*q+0 = 65*q+q := by omega
      rw [align,tileBit 65 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 66 (fun _=>clip w) 64 := by simp [rows,rowGrid_eq,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 66 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget : Nat := rows target &&& cols (full ^^^ target)
theorem sparseTarget_eq : sparseTarget = (rows target &&& cols (full ^^^ target)) := rfl
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<66) :
    (rows w).testBit (66*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 66 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (66*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/66
  let p:=j % 66
  have hp0 : p<66 := Nat.mod_lt _ (by decide)
  have eq : 66*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget_eq,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 66 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<64) : full.testBit r=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets : Nat := rows full &&& (rows target ^^^ cols target)
theorem pairTargets_eq : pairTargets = (rows full &&& (rows target ^^^ cols target)) := rfl
def difTable : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, rows w ^^^ cols w) :: difTable ws
theorem difTable_eq (ws : List Nat) : difTable ws = ws.map (fun w => (w, rows w ^^^ cols w)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [difTable, ih]
def except (i : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => if p.1 == i then except i ps else p.2 ||| except i ps
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => cases mem
  | cons cur tail ih =>
    cases List.mem_cons.mp mem with
    | inl eq =>
      subst eq
      have hne : (w == i) = false := beq_false_of_ne ne
      simp [except, hne, Nat.testBit_or, h]
    | inr later =>
      simp only [except]
      split
      · exact ih later
      · simp only [Nat.testBit_or, Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (66*q+r)=v.testBit r ∧ (cols v).testBit (66*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 66 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (66*q+r) = true ∧ (except w (difTable ws)).testBit (66*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (66*q+r) <;> cases b : (except w (difTable ws)).testBit (66*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets_eq,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws := by
      rw [difTable_eq]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (66*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def sensList (ds : List (Nat × Nat)) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, sensitive ds w) :: sensList ds ws
def allEdge (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: bs => sensorEdge a b && allEdge a bs
def allPairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => allEdge a rest && allPairs rest
private theorem allEdge_sound {a : Nat × Nat} {bs : List (Nat × Nat)} (h : allEdge a bs = true) :
    ∀ b ∈ bs, sensorEdge a b = true := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons b bs ih =>
    simp only [allEdge, Bool.and_eq_true] at h
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact h.1
    | inr mem => exact ih h.2 x mem
private theorem mem_sensList {ds : List (Nat × Nat)} {vs : List Nat} {w : Nat} (hw : w ∈ vs) :
    (w, sensitive ds w) ∈ sensList ds vs := by
  induction vs with
  | nil => cases hw
  | cons v vs ih =>
    cases List.mem_cons.mp hw with
    | inl eq => subst eq; exact List.mem_cons_self ..
    | inr mem => exact List.mem_cons_of_mem _ (ih mem)
private theorem allPairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allPairs (sensList ds vs) = true) :
    ∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true := by
  induction vs with
  | nil => intro i hi; cases hi
  | cons v vs ih =>
    simp only [sensList, allPairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    intro i hi j hj hij
    cases List.mem_cons.mp hi with
    | inl ei =>
      subst ei
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; omega
      | inr mj => exact allEdge_sound hp.1 _ (mem_sensList mj)
    | inr mi =>
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; have := hlt i mi; omega
      | inr mj => exact ih (isStrictAsc_tail hord) hp.2 i mi j mj hij
def matrixCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  isStrictAsc ws && Nat.blt (budget+2) (ws.length+vs.length) &&
    allPairs (sensList (difTable ws) vs)
theorem matrixCliqueM_sound {s : State} {mask : Nat}
    (pass : matrixCliqueM s.words mask s.bin = true) : ¬Possible full target s := by
  simp only [matrixCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨ndb,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 2 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  have covered := allPairs_sens nvb hp
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (covered i hi j hj lt)
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def allBinatePairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => bothSigns a.1 a.2 && allEdge a rest && allBinatePairs rest
private theorem allBinatePairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allBinatePairs (sensList ds vs) = true) :
    (∀ i ∈ vs, bothSigns i (sensitive ds i) = true) ∧
    (∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true) := by
  induction vs with
  | nil => exact ⟨(fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩
  | cons v vs ih =>
    simp only [sensList, allBinatePairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    have hsub := ih (isStrictAsc_tail hord) hp.2
    refine ⟨?_, ?_⟩
    · intro i hi
      cases List.mem_cons.mp hi with
      | inl ei => subst ei; exact hp.1.1
      | inr mi => exact hsub.1 i mi
    · intro i hi j hj hij
      cases List.mem_cons.mp hi with
      | inl ei =>
        subst ei
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; omega
        | inr mj => exact allEdge_sound hp.1.2 _ (mem_sensList mj)
      | inr mi =>
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; have := hlt i mi; omega
        | inr mj => exact hsub.2 i mi j mj hij
def binateCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  (!vs.isEmpty) && isStrictAsc ws && Nat.blt (budget+1) (ws.length+vs.length) &&
    allBinatePairs (sensList (difTable ws) vs)
theorem binateCliqueM_false {s : State} {mask b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateCliqueM s.words mask s.bin=true) : False := by
  simp only [binateCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have notEmpty := not_isEmpty_ne_nil neB
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 1 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  obtain ⟨hboth,hcov⟩ := allBinatePairs_sens nvb hp
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (hboth i hi))
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (hcov i hi j hj lt)
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
theorem binateCliqueM_sound {s : State} {mask : Nat} (pass : binateCliqueM s.words mask s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateCliqueM_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.matrixCliqueM (rootState 8 u).words 47 (rootState 8 u).bin = true := by
      change Matrix.matrixCliqueM roots 47 8 = true
      decide +kernel
    exact Matrix.matrixCliqueM_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 32) (xs := [40, 42, 58]) run (by decide +kernel)
    have two : successiveDrops target 32 [40, 42, 58] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 9 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end MorningSuffix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := isStrictAsc ws
  pairs.filterMap fun k =>
    if nd && Nat.blt (bin+1) (count tail.length a.1 b.1 k.1 k.2) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (isStrictAsc_nodup nd) ha hb fresh ka kb (inv==0)] at card
    have greater := blt_lt large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def p : List Nat → Nat := List.foldl (fun acc w => (acc <<< 64) ||| w) 0
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => (v &&& 63) :: extractRows k (v >>> 6)
def packedHint (s : State) (code : Nat) : Bool :=
  let tag := code &&& 3
  if tag == 1 then
    Matrix.matrixCliqueM s.words (code >>> 2) s.bin
  else if tag == 3 then
    Matrix.binateCliqueM s.words (code >>> 2) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code >>> 2)
    chainB full s.words (rs.headD 0) rs.tail && Nat.ble (2^s.inv) (successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  dsimp only at pass
  split at pass
  · exact Matrix.matrixCliqueM_sound pass
  · split at pass
    · exact Matrix.binateCliqueM_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := ble_le high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => a == b && eqListNat as bs
  | _, _ => false
theorem eqListNat_eq {xs ys : List Nat} (h : eqListNat xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [eqListNat] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [eqListNat] at h
    | cons b bs =>
      simp only [eqListNat, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, ih h.2]
def eqOptState (o : Option State) (t : State) : Bool :=
  match o with
  | none => false
  | some s => s.bin == t.bin && s.inv == t.inv && eqListNat s.words t.words
theorem eqOptState_eq {o : Option State} {t : State} (h : eqOptState o t = true) : o = some t := by
  cases o with
  | none => simp [eqOptState] at h
  | some s =>
    simp only [eqOptState, Bool.and_eq_true, beq_iff_eq] at h
    have hw := eqListNat_eq h.2
    cases s; cases t; simp_all
def edgesAux (syms : Array Nat) (next : Nat → Option State) (split ebits emask : Nat) : List State → Nat → Option Nat
  | [], s => some s
  | t :: ts, s =>
    if (s &&& 1) == 0 then
      if packedHint t (syms.getD ((s >>> 1) &&& 3) 0) then edgesAux syms next split ebits emask ts (s >>> 3) else none
    else if (s &&& 2) == 0 then
      if packedHint t (syms.getD (4 + ((s >>> 2) &&& 15)) 0) then edgesAux syms next split ebits emask ts (s >>> 6) else none
    else if (s &&& 4) == 0 then
      if packedHint t (syms.getD (20 + ((s >>> 3) &&& 63)) 0) then edgesAux syms next split ebits emask ts (s >>> 9) else none
    else
      let r := s >>> 3
      let code := r &&& emask
      let tail := r >>> ebits
      if Nat.blt code split then
        if eqOptState (next code) t then edgesAux syms next split ebits emask ts tail else none
      else if packedHint t (syms.getD (84 + (code - split)) 0) then edgesAux syms next split ebits emask ts tail else none
theorem edgesAux_sound {syms next split ebits emask ts s rest} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edgesAux syms next split ebits emask ts s = some rest) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edgesAux] at ok
    split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact packedHint_sound hcut
        | inr tail => exact ih ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h => subst h; exact packedHint_sound hcut
          | inr tail => exact ih ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h => subst h; exact packedHint_sound hcut
            | inr tail => exact ih ok _ tail
          · cases ok
        · split at ok
          · split at ok
            · rename_i hfound
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact later _ _ (eqOptState_eq hfound)
              | inr tail => exact ih ok _ tail
            · cases ok
          · split at ok
            · rename_i hcut
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact packedHint_sound hcut
              | inr tail => exact ih ok _ tail
            · cases ok
theorem rowOK_sound {syms next split ebits emask s code rest} (past : ∀ i t, next i = some t → ¬Possible full target t) (hnd : doneAt target s = false) (ok : edgesAux syms next split ebits emask (Fused.children s) code = some rest) : ¬Possible full target s := by
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · rw [terminal] at hnd; cases hnd
  · exact edgesAux_sound past ok t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary.getD ((v &&& 511) - 1) 0 :: extras dictionary k (v >>> 9)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code &&& 7
  let xs := maskWords roots ((code >>> 3) &&& 63) ++ extras dict 4 (code >>> 9)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem A {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (_i : Nat) (_t : State) (h : (none : Option State) = some _t) : ¬Possible full target _t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix MorningSuffix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages.getD (i >>> 4) 0
  (word >>> (width * (i &&& 15))) &&& ((1 <<< width) - 1)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if Nat.blt i n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunkAux (syms : Array Nat) (bank next : Nat → Option State) (split ebits emask : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      if doneAt target s then false
      else match edgesAux syms next split ebits emask (Fused.children s) code with
      | none => false
      | some rest => chunkAux syms bank next split ebits emask (start+1) len rest
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) (start len code : Nat) : Bool :=
  chunkAux book.symbols bank next split ebits ((1 <<< ebits) - 1) start len code
theorem chunkAuxSafe {syms bank next split ebits emask len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunkAux syms bank next split ebits emask start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    simp only [chunkAux] at pass
    cases e : bank start with
    | none => simp [e] at pass
    | some t =>
      rw [e] at pass
      dsimp only at pass
      cases hnd : doneAt target t with
      | true => simp [hnd] at pass
      | false =>
        simp only [hnd, Bool.false_eq_true, ite_false] at pass
        cases he : edgesAux syms next split ebits emask (Fused.children t) code with
        | none => simp [he] at pass
        | some rest =>
          rw [he] at pass
          dsimp only at pass
          intro i lo hi z get
          by_cases eq : i=start
          · subst i
            rw [e] at get
            exact Option.some.inj get ▸ rowOK_sound later hnd he
          · exact ih pass _ (by omega) (by omega) _ get
theorem chunkSafe {book bank next split ebits len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next split ebits start len code = true) : SafeN bank start len :=
  chunkAuxSafe later pass
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : Nat.blt i n = true
  · have hlt := blt_lt h
    exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def B : Codebook := ⟨[], #[0x7,0x43,0x23,0x83,0x13,0xb,0x103,0x63,0x33,0x17,0x27,0x1b,0xc3,0x53,0x93,0x47,0x4b,0x3aaa880,0x2b,0xa3,0x123,0x203,0x73,0x10d,0x8b,0x2cf38c0,0x143,0x37,0x113,0x3aa8824,0x596480,0x3b,0xf,0x38c3288,0x87,0x8d,0xb3,0xaaa880,0x289,0x209,0xe3,0x149,0x145,0x67,0x20d,0x32c1050,0x99,0x189,0x219,0x183,0x38c1050,0x115,0x119,0x309,0x249,0x69a480,0x11d,0x5b,0x14d,0x205,0x6b,0x1d,0x9b,0x125,0x159,0xd,0x19,0x10b,0x409,0x185,0x129,0x169,0x12d,0x328a480,0x291,0x24d38c0,0x165,0x285,0x139,0x191,0x328a880,0x4d,0x109,0x155,0x229,0x215,0x124c124,0x151,0x163,0x824184,0x3aa8a2c,0x3aaa884,0xad,0x18d,0x245,0x89,0x32caa8,0x114c32c,0x2d,0x95,0xab,0x135,0x199,0x301,0x305,0x311,0x1154534,0x59,0xd3,0x211,0x6d,0x9d,0x34d164,0x65924c,0x3aa8a24,0x133,0x57,0x105,0x28b2c0,0x186514c,0x181,0x55514c,0x114d258,0x124d154,0x39,0xa7,0x34d250,0xc718c0,0x3288824,0x31,0x35,0xcd,0x107,0x131,0x2498658,0x32aa880,0x29,0x97,0x1b9,0x231,0x411,0xb1,0xb5,0x171,0x225,0x2c9,0x10c3288,0x85,0x161,0x179,0x1a9,0x239,0x329,0x28a480,0x28a880,0xa8a880,0x328a884,0x15,0xa9,0xc9,0x186480,0xc34554,0x2484124,0x3aa8884,0x79,0xbd,0x111,0x195,0x269,0x319,0x32ca24,0x4510c0,0x534c70,0x1154594,0x11cf288,0x2cd38c0,0x328a484,0x32a8824,0x3aa8880,0x2f,0x5d,0x75,0xb9,0xc5,0xdd,0x259,0x299,0x2a9,0x1865154,0x1a70c34,0x3d,0x91,0xcb,0x1b1,0x251,0x283,0x114d250,0x18c1050,0x2cb8e2c,0x3aaa824,0x1f,0x4f,0x69,0xa5,0xf9,0x153,0x19d,0x1a1,0x1ad,0x221,0x223,0x351,0x34d150,0x396480,0x584124,0x24828a8,0x2882498,0x3aa6880,0x25,0x55,0xd9,0xf5,0x13d,0x15d,0x175,0x1d9,0x271,0x2a1,0x2b1,0x2d1,0x331,0x324880,0x34d0c0,0x45124c,0x524880,0x596488,0xa9a480,0x1a70c24,0x1a78e34,0x2480050,0x2882494,0x28a8a2c,0x2c738c0,0x3288880,0x3288884,0x3a98824,0x49,0x65,0x7d,0xc7,0xd1,0xd5,0x121,0x1a5,0x1b5,0x1c3,0x1c9,0x1d1,0x1e9,0x1f1,0x243,0x261,0x2c1,0x349,0x34d050,0x38e480,0x434554,0x49a480,0x659254,0x65b2c0,0x796480,0xa2c34c,0xc34584,0xeaa880,0x1254124,0x1aa8824,0x1aaa880,0x2498450,0x2498688,0x32a8a24,0x3ae78c0]⟩
def E : Array Nat := #[0xff00ff00ff00ff,0xfcfcfcfcfcfcfcfc,0x3333333333333333,0xcccccccc00000000,0xfafafafafafafafa,0xeeeeeeeeeeeeeeee,0xffff0000ffff,0xfcfc0000fcfc0000,0xcccc0000cccc0000,0xffffffffff00ff00,0x303030303030303,0xf0f00000f0f00000,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xfff0fff0ff00ff00,0xf0f0f0f000000000,0xfffff0f0fffff0f0,0x33333333ffffffff,0xf0f0fffff0f0ffff,0xfafaaaaafafaaaaa,0x3333333300000000,0xaa00aa00aa00aa00,0xffffffffaa00aa00,0xbbbbbbbbbbbbbbbb,0xfcfcfcfccccccccc,0xffffaaaaffffaaaa,0x1111111111111111,0xfcfcf0f0fcfcf0f0,0x303ffff0303ffff,0xf0f0f0f0f0f0f0f,0xfffcfffcfffcfffc,0x3333ffff3333ffff,0xffffffff,0x5555555555555555,0xf000f00ff00ff,0x33003300330033,0xf000f000f000f,0xffffccccffffcccc,0xff00ff0000000000,0xffaaffaaffaaffaa,0xff00ff00000000,0xf0f00000f0f,0x3000300030003,0x3030f0f03030f0f,0xffffaa00ffffaa00,0xf0f0f0f0f0f00000,0xfcfcfcfc00000000,0xcccc0000cccc,0xcccccccccccc0000,0xffff0303ffff0303,0x303ffff00000000,0xffcc0000ffcc0000,0xffff000000000000,0xffff3333ffff3333,0x303030333333333,0xfcfcccccfcfccccc,0xcccccccc88888888,0xeeeeeeeeaaaaaaaa,0xeeeeeeeecccccccc,0xffccff00ffccff00,0xaaffaaffaaffaaff,0xabababababababab,0xffffccccffff0000,0x555500005555,0xbb00bb00bb00bb00,0xfcfcfcfcf0f0f0f0,0xfffcfffcffccffcc,0xfffff0f0ffff0000,0x33003300ff00ff00,0x5050505050505050,0x8888888888888888,0xecececececececec,0xfff0fff000000000,0xfffcfffcff00ff00,0xffffffffffff0000,0xffff00000000,0x505050505050505,0x4444444444444444,0xafafafafafafafaf,0xccccccccffffffff,0xf0f0a0a0f0f0a0a0,0xf0f0fcfcf0f0fcfc,0xfefeaaaafefeaaaa,0xffccffccff00ff00,0xfffffffff0f0f0f0,0x333300003333,0x3030303030303030,0xa0a0a0a0a0a0a0a0,0xaaaaaaaa00000000,0xfafafafaaaaaaaaa,0xfcfcccccf0f00000,0xfefeeeeefefeeeee,0xffffaaaaffff0000,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xeeee0000eeee,0x3000300330033,0x55005500550055,0xff00ffffffffff,0x3330333033303330,0xa8a8a8a8a8a8a8a8,0xcccfcccfcccfcccf,0xccffccff00ff00ff,0xeeccaa00eeccaa00,0xeeeeeeee00000000,0xf3f3f3f3f3f3f3f3,0xfcfcfcfcfcfccccc,0xfff00000fff00000,0xffff1111ffff1111,0xffff3333ffff0000,0xffffcccc00000000,0xffffeeeeffffeeee,0x3300ff003300ff,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xf0f0f0f00000000,0x333333333333ffff,0xdcdcdcdcdcdcdcdc,0xff00ff00aa00aa00,0xffaaffaaff00ff00,0xfffcff00fffcff00,0xfffcfffccccccccc,0xffffffff00ff00ff,0xf0f0000ffff,0xcccc00000000,0xf000f000f000f0,0xfc00fc00fc00fc,0xf0f0f0fffffffff,0x1111111133333333,0x1111111155555555,0x3333333377777777,0xaaaaeeeeaaaaaaaa,0xcccccccc00cc00cc,0xcccfcccf00000000,0xccfcccfcccfcccfc,0xf0f0f0f0ffffffff,0xf0fcf0fcf0fcf0fc,0xf8f8f8f8f8f8f8f8,0xfcfca8a8fcfca8a8,0xfcfcf0f0cccc0000,0xfefefefefefefefe,0xffccffcc00000000,0xffeeffeeffeeffee,0xfff0fff0fff0ff00,0xfffafffafffafffa,0xfffffffffcfc0000,0xffffffffffff,0x3000300ff00ff,0x3000333333333,0xf000fffffffff,0x33003300ff00ff,0x33ffff0033ffff,0x30303030f0f0f0f,0x3030303ffffffff,0x303333303033333,0x1313131313131313,0xaaaa0000aaaa0000,0xaaaaafafaaaaafaf,0xaaaaffffaaaaffff,0xaaafaaafaaafaaaf,0xbabababababababa,0xbb33bb33bb33bb33,0xcccc8888cccc8888,0xcccfcccfccffccff,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0f000f000,0xfafa0000fafa0000,0xfafafafa00000000,0xfcfcccccfcfc0000,0xfcfcfcfca8a8a8a8,0xfcfcfcfcf8f8f8f8,0xfcfcfcfcfcccfccc,0xfcfcfcfcfcfc0000,0xfcfcfcfcfcfcf0f0,0xfefefefeaaaaaaaa,0xfefefefecccccccc,0xfefefefefafafafa,0xfefefefefcfcfcfc,0xff50ff50ff50ff50,0xfff00000ff000000,0xfff0aaa0fff0aaa0,0xfff0ff00fff0ff00,0xfffc0000fffc0000,0xffff000fffff00ff,0xffffcccccccccccc,0xfffff0f000000000,0xffffffff33333333,0xfffffffff0f00000,0x111100001111,0x333300000000,0x33330000ffff,0x3333ffffffff,0x444400004444,0xfcfc0000fcfc,0xfff00000ff00,0x300ff000300ff,0xf000f000f00ff,0xf00ff000f00ff,0xfffff000fffff,0x55005500ff00ff,0xff00ff55ff55ff,0x101111101011111,0x101555501015555,0x300ff000300ff00,0x303030300000000,0x303030303033333,0x3030f0f3333ffff,0x30333330f0fffff,0x1111111100000000,0x11111111ffffffff,0x113355ff113355ff,0x2222222222222222,0x3030303000000000,0x30303030f0f0f0f0,0x3330333033003300,0x33303330fff0fff0,0x3333333333003300,0x3333333333330000,0xaaaabbbbaaaabbbb,0xaaaaeeeeaaaaeeee,0xaabbaabbaabbaabb,0xaafaaafaaafaaafa,0xab00ab00ab00ab00,0xb0b0b0b0b0b0b0b0,0xbbbbbbbb00000000,0xbbbbbbbbaaaaaaaa,0xbbbbbbbbffffffff,0xc0c0c0c0c0c0c0c0,0xccc0ccc0cc00cc00,0xcccfcccf000f000f,0xcceecceecceeccee,0xe0e0e0e0e0e0e0e0,0xeaeaeaeaeaeaeaea,0xf0fff0ff00ff00ff,0xf3f3f3f333333333,0xfafaf0f0fafaf0f0,0xfafafefefafafefe,0xfbfbbbbbfbfbbbbb,0xff30ff30ff00ff00,0xffccffccffccff00,0xffeeffeeff00ff00,0xfffafffaff00ff00,0xfffcfff0ffccff00,0xfffcfffcfffcff00,0xffff030300000000,0xffff333300000000,0xffff3333ffffffff,0xffffababffffabab,0xffffbbbbffffbbbb,0xfffff0f0f0f0f0f0,0xf0f0f0f0f0f,0xf0fffffffff,0x333333333333,0x545400005454,0x555000005550,0xfcfc00000000,0xfcfc0000cccc,0xfff000000000,0xfff00000fff0,0x30003000300ff,0x3000f003300ff,0x3ffff0003ffff,0x5000500050005,0x5000500ff00ff,0xc000c00cc00cc,0xf000f00000000,0xf555f000f555f,0xfffff00ffffff,0x11001100110011,0x11001100ff00ff,0x33003300000000,0x330033003300ff,0x330033ffffffff,0xaf00af00af00af,0xee00ee00ee00ee,0xf000f000000000,0xfa00fa00fa00fa,0xfc00fc00cc00cc,0xff00ff00aa00aa,0x101010101010101,0x101010103030303,0x101010105050505,0x101010133333333,0x101010155555555,0x3000300ff00ff00,0x303030303030f0f,0x30303030303ffff,0x303030303330333,0x303030307070707,0x303030357575757,0x30333330303ffff,0x303575703035757,0x1010101010101010,0x1110111011101110,0x2323232323232323,0x3330333000000000,0x33303330ff00ff00,0x3333333322222222,0x3333333330303030,0x3333777733337777,0x333f333f33ff33ff,0x88cc88cc88cc88cc,0xa3a3a3a3a3a3a3a3,0xa8fca8fca8fca8fc,0xaa88ffccaa88ffcc,0xaaaafefeaaaafefe,0xaaaafffaaaaafffa,0xaaeeaaeeaaeeaaee,0xab03ab03ab03ab03,0xabababab00000000,0xabababab03030303,0xababababafafafaf,0xababababffffffff,0xbbb0bbb0bb00bb00,0xbbb0bbb0bbb0bbb0,0xbbbabbbabbbabbba,0xcccfcccf00ff00ff,0xcccfcccfffffffff,0xccfcccfccccccccc,0xeeefeeef00000000,0xeeefeeefeeefeeef,0xf0f0fcfc00000000,0xf0f0fcfc0000cccc,0xf0f3f0f3f0f3f0f3,0xf0faf0faf0faf0fa,0xf0fcf0fc00cc00cc,0xf3f3f3f3f0f0f0f0,0xfafafffffafaffff,0xfcfcfcfc00fc00fc,0xfcfcfcfcf0fcf0fc,0xfcff00fffcff00ff,0xfcfffcff00ff00ff,0xff10ff10ff10ff10,0xfff0fffcff00ff00,0xffff000f00000000,0xffff000fffff000f,0xffff000fffffffff,0xffff0101ffff0101,0xffff0303ffff3333,0xffff0303ffffffff,0xffffaaafffffaaaf,0xffffffff03030303]
def p9u3d0 := pageBank E 12 1 9 #[0x1fb]
def p9u3d1 := pageBank E 11 15 15 #[p [0x87ec4fd8,0x5fb17f637ee1fd42,0xfa1ef40ee9efd3dd,0xa0ff41faa2fd45f2]]
def p9u3d2 := pageBank E 10 72 26 #[p [0x30afa81,0x407ea1801fa80007,0xf902117e81445f20,0x237e81845f20027,0x7e88803b92201fe4,0x4045f204117c8084,0x5f222237c8889df2],p [0x1e00ee41,0x3dda1e3a768183d,0xda4f0f7684007fa0,0x401fa8002bfa0201,0xfa81407fa0601fa8,0x31fa0310fe40c0,0x3b9030f7e44007ea],p [0x503de81,0x80f7a1000ee81003,0xba0200ee81403ba0,0x600ee80443b9100f,0x768103dfa003a7e8,0x83dda050f768183,0xdfa0027fe8780f79],p [0x26fe80,0x80deb000dfe84042,0xfa0410be80843fa0,0x447e800a1fa0210,0xbe81442fa8810be8,0x1842fa5010be8400,0xf7a0403de8080f7a],p [0x7,0xeec0033fb00407e8,0x25fa02027ac001,0x17b0005fe8080bdb]]
def p9u3d3 := pageBank E 9 119 32 #[p [0x13803b9108807e9,0x288807f1011807f9,0x13807e9000037f9,0x3c45b2006445f2,0x8825f1101045e2,0x20457202cc45b2,0x10888dd201d845f2,0x10889de2006045f1],p [0x4007f9001007e9,0x2bf9000807e9,0x1407f9001807e9,0x8817f9101445d2,0x167ba00088dda,0xedfa101845e2,0x89dea000031f9,0x108803b9011803b9],p [0x800c03b9005403b9,0x100c03a9280c03b9,0x6003b9200c3de9,0x543df9000ce9f9,0x100c3dc9280c3dd9,0x300c3de900603df9,0x13c07f9000017f9,0x3c07aa014007e9],p [0x10780399307803b9,0x13c03b9003c07ba,0x6407ea000d01f9,0x82bea0020076a,0x101407ca000c9bf9,0x831ea800c42f9,0x5442f9100c43e9,0x22007f9000025f9],p [0x22003b9014003b9,0x3c3d9a00643dda,0x483df910103dca,0x203d5a10183dca,0x6c3df900089fda,0x20780f7901d00f79,0x30780f79013c0f79,0x207803b901d003b9],p [0x10100f6a002c0f79,0x10140f5a01340f79,0x10180f6a006403ba,0x20003b9004803b9,0x101003aa0020033a,0x2c03b91014039a,0x13403b9101803aa,0x6c03b9100443b9],p [0x1817ea000837ea,0x3c42ba006442fa,0x101042ea002c43f9,0x8a1ea0020427a,0x2c42f9101442da,0x101842ea006c42f9,0x114042ea003c0f3a,0x640f7a02000f79],p [0x47ba,0x6ffa000825ea,0x3b7a001017ea,0x1417da00089bda]]
def p9u3d4 := pageBank E 8 59 38 #[p [0x40501f,0x240288817d100000,0x896e40011817d900,0x93fe40013817e,0x9000020c7a401118,0x3990007600ee401,0x13803a9000b301ee,0x40111807c9000760,0x1fa40000837e9004,0x22097840106045e1],p [0x41510b,0xa40000825e903203,0xea40105403a980,0xa0300e240106003a,0x9004150f72401060,0x3dc90044f01f2400,0x1017e90000505f6,0x40001817e90000f0,0x1ee40006407e9000,0x20afa4000200769],p [0x11e,0xe40104803a90044d,0xe640106c03a900,0x45000ea4010483dc,0x90041b0f72602078,0x3890101e00c6603,0x7803890044f00e6,0x40000c47b9000001,0xbfe40100c9bc901e,0x310ae40c80c42e9],p [0xdc42f,0x90080b10ba400140,0x17e90041b10ba400,0xdc0f790080b03da,0x4000003b7900a0b0,0x3d64011340f5900c,0xb03da4000dc03b9]]
def p10u2d0 := pageBank E 12 1 9 #[0x1fa]
def p10u2d1 := pageBank E 11 30 17 #[p [0x9dfd,0xd7e83bf41bfa16f,0xd147eb93f405fa58,0xfd02fe91ff40dfa0,0x7fc80fe4077207f9],p [0xd7f497fa27f,0xd057e843f4abfa04,0xfd2ffe967f4bdfa0,0xcfd08fe827f44dfa]]
def p10u2d2 := pageBank E 10 247 26 #[p [0xe01fe43,0x407e91601fe4a007,0xf90201fe40807e95,0x801fe41407f9032b,0xfe400d5f94701fe4,0x1807f90601fa40da,0x9f91801fe40031f9],p [0x1001fe55,0x407f90401fe41007,0xe95f01fe56407f95,0xe01fe40c2bf9000a,0xfe6ec07f90c01fe4,0x4407f90901fa6740,0x7f91a01fe4006df9],p [0x9d00ee46,0x803b9e400ee40803,0xb95800ee41403b90,0x13f6e51c03b90600,0xee404e7b901396e4,0xf403b93501fe52c0,0x7f92701fe42807f9],p [0x600fe40,0x7bf93500ee52c03,0xb91000ee55403b90,0x400ee57c03b95900,0xee57803b90114ee5,0xec03b90c00ee4440,0x3b90900ee49803b9],p [0x4ffe4d,0x403f92700ee42803,0xb91000fe41003f90,0x14fe44403f90900,0xfe46803f90e00ee4,0x3403b91600ee4a00,0x3b90200fe41403f9],p [0xa03fe44,0xff90403fe40099,0xf90c03de4980f791,0xa03de4380ff90d03,0xfe4580ff92803fe4,0x80ff90503fe4002,0x7f90603fe40061f9],p [0x11037e80,0xe1fa0604fa8380d,0xfa0047fe8340dea0,0x747ea340dfa0203,0x7e8080dea05037e8,0x188ff2060dfe4003,0x7f93503de49c0ff9],p [0x53fe81,0x419da0504fe8980b,0xfa1a02fc80123fa0,0xe02f68340bfa0202,0xfe8080bda0223fe8,0x115fa0045768400,0xdfa0034fe8300dfa],p [0x2045e80,0x117a02067689805,0xea1a017e8003ffa0,0x20b7e8a005fa0232,0xfe80817f90005fe4,0x8b1fa00247e8009,0x1ea00547e81409fa],p [0x2804fe80,0xc5f90074fe92c05,0xfa27017e82805fa0,0x217fe8005ffa0208,0x7e95405fa02027e8,0x809ea5f017e808b,0x3fa5e017e80011fa],p [0x3506fe80,0x11dfa0a06ee83421,0xfa0d027a80069fa1,0x106fe8681bfa0012,0x7e4002efa110b7e8,0x242dfa0016de8382,0xdba0d0b6e84451fa],p [0x107e40,0xdffa26087e800ad,0xf900767e800a3fa0,0x51fe80081f93507,0x7e80093fa0a076e8,0x3809fa00367e8381,0x3fa1a077e8004bf9],p [0x1c7e80,0x71ea000a7e80029,0xf2005d7e8444ffa0,0xa08fe84409fa0015,0x7e49c13fa0a04fe8,0x4013fa0404fa8301,0x37a001e6e80039fa],p [0x217e80,0x75fa04097e40025,0xf90052fe800bb7a0,0x3c6e80077fa001d,0xfa800efba001cfe8,0x73ea1006768017,0x8fa0c027e8016dba],p [0x31fe40,0x14dfa00227e8001f,0xfa0f086e8001fba1,0x9087e80033fa002d,0x7e95420fa0a023e8,0x4009fa001ffe9500,0x9ba002a6e90809fa],p [0x1f5fa005cfe8,0x127f900177e8005,0xdda0018fe80063ea]]
def p10u2d3 := pageBank E 9 762 35 #[p [0x60c00fc2001,0xc7e40000e1fc80,0x3031f90008863f2,0x90c7a40000f9f,0xc8003831f9000686,0x3d2001820ee40000,0x41dc8000831f9000,0x1063d20018707e40,0xa18fc8001831f1],p [0x62380fc2200,0x601fa400d203f486,0x1807e9110300fd2,0x1c0601fa4011e03f,0x4c681807e9050300,0xfd20c032bfa400d4,0x6f48100da9e9000,0x300fd2004101ee40,0x83003f480060aff9],p [0xd0280fd2040,0x501fa4080a03ec81,0x1407c9040195fd2,0x152bfe40006d5f,0xc8280cafd9000100,0xfd200a101fe400d4,0x10fc801a809e9000,0x29abf2044701fa40,0x18fc8101807e9],p [0x1a0100fd2003,0x6017a4003e03f481,0x5807e9280100fd2,0x46501fa408b003f,0x48012007e9005400,0xff20a0401fa4000a,0x15fc8283007d9050,0x480fd2340501fc40,0x6c05fc8701407d9],p [0x4b0100fd24e0,0x201fa4280403f481,0xbc07e9001780fd2,0x41001fa5540403f,0x48116407e95e0100,0xfd204030afa40004,0x15f4dd80807e9000,0x400fd2040801da40,0x1003b48103007c9],p [0x110680fd2340,0xd01fa4002e037c88,0x85807f9090b00fd2,0x2d01de4382c03d,0xc8685807a9000028,0xbf2222801fe4a012,0x3f4800bc07f9020,0x200fd2be0201fa40,0x415fc800200779],p [0x3dbf2003,0x6087e4006c0cbc80,0x12407f90a0700f72,0x1c0401fa4001c15f,0xc8702407e91a0700,0xff20000327e4d41a,0x3f48023807e90a0,0x680f521a1001fa40,0x1a15f4800d007e9],p [0xa00ff2001,0x401fc4017403fc88,0x89c07f90a0880ff2,0x220401fa4002215f,0xc9382407e90a0480,0xfd2200901fa40012,0x15f4860240769001,0xe00f52001c01fa40,0xa203fc8028c07e9],p [0x401855d2004,0xb0abe4002015fc80,0x102af900001bbf2,0x156afe4000147f,0xc80001c5f9000200,0xfd200bb0abe44018,0x3ec802f006f90c0,0x200fd2000c0afe40,0x16c03dc800e007e9],p [0x4aff2140,0x401ba4400803f4aa,0x1007a9002a00f52,0x840401fa4008403f,0x4800e807e9005280,0xff200000afe400ba,0x3bc801e007b9001,0xd80fd2007701ee40,0x7203f48000255f9],p [0x9700772002,0xe01fe4005c03ec80,0xc407e9000036bf2,0xa601fe40000d9f,0xc8011007f9000780,0xff21e1001ee4001e,0x3dc8c84007e9000,0xc80ff2001901fa40,0xb403fc803ac21f9],p [0x6009fb72000,0x189ee4400273dc82,0x4e7a905009cf72,0x8900ee4180273d,0x4804d003b911009c,0xb721201396e40802,0x72dc8051403b9007,0x380772223d00ee42,0x47a01dc810f403b9],p [0x438077200d,0xe00ee4088e01dc80,0x22803b9004500732,0x200600ee400d201d,0xc8601803b9110300,0x772007000ee41812,0x1d4803a003b98d0,0x300772040600ee40,0x80c01d48281803b9],p [0x22c00772004,0x800ee4009001d480,0x2a003b9050200772,0xa700ee4141801c,0xc8282403b9260280,0x772340500ec40003,0x15dc8101403b9020,0x28073208013f6e40,0x314dc82804fd99],p [0x20800772aa0,0x200ee4080801dc81,0x1003a95f0100772,0x45900ee5780401d,0xc8100453b97b0100,0x772000800ee40810,0x19c800200339260,0x100752340200ee40,0x8ca01dc80004ffb9],p [0x7b0880772200,0x900ee4101201d484,0x80453b97b0480772,0x180900ce4003801d,0xc801bc03b9260800,0x77200ec00ee400a2,0x1dc8028c03b9007,0x480772960200ee40,0x85e01dc800bc03b9],p [0x1c80772003,0x900ea4000117dc82,0x452b9004280772,0x8500ea4401801c,0xc802f002b90c0200,0x772003800ee40070,0x1d48005003b9000,0xa0076200ba00ee44,0x40801dc8880453b9],p [0x2200772321,0xee4003201dc80,0x16803b9007504372,0x200400ee4007e01d,0xca101003b9002100,0x772003a00ee400ce,0x4dc80000cfb9005,0x280772005d00ce40,0x7601dc800ec03a9],p [0x202807b2220,0x600fe4181201f487,0x1803b9004780772,0x1a0600ea4080c01f,0x4800447bf900048f,0x7f200021efe401f4,0x1dc802e403b9001,0x700772002e00e640,0x6201dc800c403a9],p [0x111400772500,0x900ee49c0401dc85,0x803b90202007d2,0x214fe4001001f,0xc8002003791a0100,0x7f2001f00ee4082c,0x1dc9400803b91a0,0x2807e2009100ee43,0x80a01cc8681403b9],p [0x24807721c0,0x400ee400d801dc87,0x2403b91a0700772,0x6a0d00ee4011c01d,0xc8684003b90d0200,0x752003400ee4441a,0x1dc8d03403b9000,0xb80572221600ee42,0x42c01dc800b40339],p [0x22007f2000,0xf00ee4003201fc85,0x1002b900020a5f2,0x222700ee4282201d,0xc8881003f900088a,0x7f24e0900ee42812,0x1dc8802403f9040,0x4807d2000914fe40,0x3801fc9a83803b9],p [0xd0301fd2040,0x603fa4002606fc80,0xc1f900080c3f2,0x3efe4001830b,0xc8000861e900028c,0x3f20000297e40000,0x52ec80001b9f9000,0x727ff2000d4ffe40,0x148fc8029803b9],p [0xe0281fb2040,0x503f64004e13fc80,0x2827f90009843b2,0x13027e4001c13e,0xc8003427f9000985,0xbf2002809fe40004,0x13ec8001427d90c0,0x301ef2007003de43,0x80c07fc8023c0ff9],p [0x1781ff2040,0x403fa400044cfc80,0x200f79020601eb2,0x4c0203da4680407b,0xc8007c0ff9020b01,0xff2500203fe40000,0xc2fc8029c0f79050,0x601eb24c0503de46,0x80a07b8802440ff9],p [0x3601ef2340,0xe03de4000103fc9a,0x8340f79004701ff2,0x140d03ee4342007f,0xc868100fe9000693,0x3f2003403de4681a,0x7bc8005c0ef90e0,0xb01f721a1603ee49,0xc0407fc850080ff9],p [0x1f81ef2000,0xa263e4401807ac86,0x100f79001c01ef2,0x3803da4002807b,0xc800500f71003781,0xef24c1003de400a2,0x7bc9a8380f79002,0x481ff2140e03ee43,0x80807fc8003899f9],p [0x606ff2001,0x10dfe400121bf480,0xdbf9000706ff2,0xd0dfa400041bf,0xc8000837e9000286,0xff2001b92fe40030,0x1bf8802e40f79000,0x781ff2000f03ee40,0x3207fc850100ef9],p [0x11a7d4000,0x8037a8081006b500,0x200d6a020601b94,0x70017a8003e06f,0x50000891ea020319,0x7c4040605fa4000c,0xbf4810140dca004,0x686ff204060dfa40,0x201bfc80001a3f9],p [0x34bf2001,0x4037c8000c2afc80,0x17bf90c03026d4,0x3c036a8003806f,0x50001841e90e0302,0x7d4000612fe40001,0xdfc800d00dea110,0x681bd40006127a40,0xd18fc8001817f9],p [0x4016f4000,0x505fe4080a04e500,0x200bda0204016b4,0x802d68980405e,0x50d0080bd2000f81,0x7b4040505f64000a,0xbec8011c17f9000,0x781b740019037a80,0xb406f900001e3ba],p [0x2c7f4004,0x202f68000a3af900,0x1425f9005b01734,0xa0c04d68007805d,0xd000700bda000288,0x3f200052b7e4000a,0x40f8800020ff9003,0x6017b4340e02f480,0xa25ec8001449f9],p [0x337f2015,0x605fe400180bec80,0x6817f900000cbf2,0x3205de4000032b,0xc8005817f9001402,0xff2003e05fe40000,0x3efc8016017f9000,0x273f200484e7a40,0xf2dd0000161fa],p [0x1782ff2040,0x405fa400100bbc80,0xc80579003282ff2,0x21f7e400960bf,0xc8009c17f9000502,0xff2001005fe400aa,0xbfc8001017f9000,0x202fd2005f05fe40,0xb20bfc8017817f9],p [0x1053a4006,0xf017a8000456f480,0x117fa0001147b4,0x1a045e8000440f,0xc800283fba000f81,0x3d400005bde80034,0x1ffd0000057f9000,0xb809f4002d015e80,0x3e16dd00008c5f9],p [0x4013d4000,0x3cee800001dfc80,0xbc117a0204012d4,0x20ede40124083,0xd00020217a000401,0x2d40079044e80070,0x8b50014c117a000,0x4076f200000ede40,0x81804e50000829da],p [0x26bf2000,0xf016e8000412fc85,0x808ea001f80bd4,0xa802026a800043af,0x50101025e9000104,0xbd200000cfe800ba,0x2bd001e005ba000,0x10efd40077016e80,0xaafd0000873ea],p [0x1683674001,0x6126e400502afc80,0xa039fa0014083f2,0x11317e4001262f,0xc800015bfa00010b,0xbb4000218fa80004,0x63fc8012805ba000,0x1013d400024d7e40,0x4add000015ffa],p [0x8893f2001,0xa127e4000144fc80,0x1bbf9000b845f4,0x16157e4002e097,0xd000702dfa00001a,0x3f40016107e4002e,0xe5d070242dba001,0x683a74001612ee40,0x2e0d5d088342dba],p [0x22037f4000,0x21fe8001e0ddd05,0x3408aa000684bd2,0x34027a8000098f,0xc850441bba110681,0x3d4000d157e4001a,0x40fc800d449f9000,0x5093720010127e40,0x824f4800021ff9],p [0xa07027741c0,0x404fa8001c20fc80,0x16bfa0007103f2,0x3512fe4001425d,0xc800104bf9000042,0xbf2000912fe40034,0x25fc80002a1f9000,0x19bf20000507e40,0x1a93fc8000223f9],p [0x2209af4002,0x607ee8004c19f500,0x40adf900002fbf2,0x6dfe400012cf,0xc8000183f9000724,0xff200003d7e80000,0x96fc800001fba0a0,0x701174000e097e40,0xc7fc8012413fa],p [0x1006026b4180,0x404da8007810dd00,0xf009aa00001c772,0x270e7e800141cf,0xd0007009ea000002,0x2f40000167e4004e,0x20fc8002841f9000,0x8083f20004107a40,0x1820bc8000181f9],p [0x2e053e4000,0x7e7e4002263fc85,0x4408fa00088fef4,0x11097e4004e2af,0xc8002855f900020a,0xbf200004f7e40012,0x63fc8003c13fa000,0x7827740000467e82,0x80809750002425e9],p [0x32372000,0x40fe401643bf500,0xed03e9000032772,0x41fe4015639f,0x5000e507e9000783,0x3340019067680000,0x5bfd0003025f9000,0x31b7200004dfe40,0x709bf48005009f2],p [0x225f72000,0x4bee4000899fc80,0x133f9000020bf2,0x54096e4000845d,0xc8010825f9000504,0x9f20010097e40024,0x157c80001eff9000,0x911772000022ee40,0x24d6fc80001c7f9],p [0x2b3f4000,0x3e7e4000023fc80,0x4047b90007ad374,0xf72ee800860fd,0xd0003c47b9000008,0xf72000f0cee80020,0x37fc800646ff9000,0xdff2000f026e80,0x3204f5000017ff9],p [0xfbf,0xc80001fbf9000024,0x374000035fe80120,0x2ecd001ac5dda000,0x1d7f200f018ea80,0x15c31f5000c4ebe9]]
def p10u2d4 := pageBank E 8 736 42 #[p [0x220d0c,0x7a400003083b9000,0x1120ee400000883,0xb900000270fa4000,0x2031e90004080c5,0xa400002031690004,0xc0c7240003e405e,0x900001f0c7a40010,0x6083a9000041706e,0x400000831e900040,0x50c72400101831e1],p [0x1e0601,0xea402d01807e1000,0xf101ea400a01807,0xe1000ca101f84001,0x10407a90000412be,0xe400003c31b90000,0x190c7a400005031f,0x10018090c5a40000,0xf031a900001c0c7a,0x400702431e900000,0x9dfe40000d031e9],p [0x6c0506,0x564000014c9d9001,0x501da40010142b,0xc900100501f24204,0x14074900100501d,0x25a0101407c1006c,0x202f2400f81407c,0x90000ef01ee40000,0x6407e90000020afa,0x4000020076900040,0x501f2400003cd5b9],p [0x141f01,0xea400007c2be9000,0xb701da400d07c07,0xe9002e0201ba4016,0x8080769003e1601e,0xa400000945e90000,0xf201ee40002c007e,0x90000b101fa40210,0x1407c9000a3a01f8,0x4506024074900780,0x501ea400e01407c9],p [0x7901,0xea40178200769000,0x4080ada404902006,0x6900101001da4000,0x202b6900f20801c,0xa402982007690004,0xc0af2400105007c,0x900041401f040002,0x2c07e900045101f2,0x400d02007690000f,0x6017a40000d81169],p [0xad01,0xfa40010b807c9000,0x26d7a4000009b3,0xe900940201ea4000,0x12807a90000af01f,0xa400780807a900ba,0x201da403c00807a,0x900ee0201ea40002,0xa807e9005e030aba,0x40001b805e900000,0x2717a40000202be9],p [0x2e1101,0xbe400b82406e9003,0x81601fa40001a007,0xe9002e0e01ae4e04,0x85807a9005a0e01c,0xe4000058c9b9002e,0xd01aa510685807a,0x9005a0d01ca40000,0x3545a900501c01fa,0x400012807b900002,0xf0abe40010102ae9],p [0x361c,0x5a40001e807e9000,0xf01ee4a0701006,0xa900920901fa4a07,0x2407a9001c090af,0xa4000028c9b90000,0x947e400000279f,0x900880d01fa40001,0xc07e9001e0d01ea,0x40000d02be928220,0xd01ea40088342be9],p [0xb81401,0xf840003b829f1282,0x20401ba400782407,0xe9001e0901ea4000,0x23007e940180901d,0x240060242b690078,0x1001ea40000f02ba,0x9004e1c01fa40050,0x7007e900001c0afa,0x40000d81fb900003,0x60cfa401b0401959],p [0x6b,0xfe402183c07a9000,0xf6bee400786407,0xa900000f75ee4007,0x81007a90000310ab,0xa400003c2bb90000,0xef0aee40000642be,0x9001e0c01e6400c8,0x3007c900005b01fa,0x40001b8197900280,0x401f840000502bf1],p [0x80a0600,0xe2400321c03a9000,0xcde00ec400051803,0xb901120400ea4002,0xa24039901120600e,0xa400e004e5b90004,0xe700ea400e0f403b,0x900013000ee40002,0x4007b900006b01fa,0x40480b8079900d62,0xe01f240002b007e9],p [0xa013f,0xe640004fc03b9010,0xe0400ea4002a1c03,0x9900320600ea402d,0x1803b100280600e,0xc4c0302403290038,0x600ea40011a403a,0x900100600ea42040,0x18032900100600ca,0x403800803a900044,0x800ea4003004ffa9],p [0x8b00,0xee400d0200339000,0x8013fea40002c003,0xb90000b100ee4021,0x140399000a3a00e,0xc450602403190038,0x500e64004014033,0x9080a0400e240040,0x14039908100500c6,0x4004014031998040,0x500e25a010140391],p [0x43b00,0xea40002a803b9000,0x43900ea420200452,0xa900014900ee4001,0x21403a900100400e,0xa401782003390810,0x400ca4049020023,0x900101000ce40040,0x10032900700800ca,0x4029820033900014,0xb044e403780803a9],p [0xf61c00,0xee40000200339008,0x82600ce401306403,0xa90000ad00ee4001,0xb8039900043100e,0xa400101003a90001,0x4c016e40002bc03b,0x900000233ee401f8,0x803a900043a00ea,0x400119c09a900001,0x900ee402e8080339],p [0x1643b00,0xea40558e403a9029,0x48500ea400016c03,0xb900000c33ee400a,0x1003b100b81400e,0xc40088fc03390000,0x1133ee510200452b,0x900008c00ee44048,0x452a940180900c6,0x4c02024032900380,0x400ea400e00453b9],p [0x5a0200,0xce40360140399681,0xc0500e4400f81403,0x9900380600fa4e03,0x2403a900680600e,0xa510681803a9003e,0x600ea40000707bf,0x900006b00ee40358,0xb80399015c3100ea,0x40000062db900001,0x9756e400c81003a9],p [0xb500,0xee402203403b9000,0x4300ee401a01003,0xa9441a0400ea400b,0x84402b9002e0900a,0xe400e05803b90000,0x6800ee401407003b,0x928040400aa40010,0x1052e9003e0400ea,0x40002dc033900341,0xf00ee400b80802b9],p [0x98,0xfe40002b003b9282,0x20400ae400881052,0xf9001e0900ee4000,0x23003f928080900a,0xa400202452e9004e,0x1c00ee400507003b,0x900380400fa40000,0x7053f900002c00fe,0x1e803b900920,0x900ee4e0202403a9],p [0xf18,0x6e400006461e9000,0xa1fe400000109,0xf100200c18564000,0xe061690000023ef,0xa40000206169000a,0xc1856400101461c,0x9000052087640000,0x14a5d9000052a176,0x40003b4a5d900000,0x26e7a4000001dbf9],p [0x41302,0x72400007c27d9000,0x4130b76401400827,0xd900009109f6400a,0x180f7100680603d,0xa40040180f690818,0x603d240380080f6,0x9003e0603fa40070,0x4c0dd9001a13037a,0x400104c0dc900000,0xc305e4000008c1e9],p [0xf09,0xe6400006427d9001,0x413023e40000fc27,0x7900004909f64005,0x382799001c13027,0x6400503427b9001a,0x130876400684c09e,0x900001709be40070,0x4c2d99001a130b6e,0x401380827d900140,0x209f640000bc27d9],p [0x45103,0xd6400507c0fb9003,0xe0403fa400d07c0f,0x7900002b03fe000b,0x8080ef9003e1603e,0xe400000201f90000,0x1a615e400000265f,0x900d80503d65a070,0x140f5100100503d6,0x66010140f4968040,0x503d4400003c27d9],p [0x99,0xfe400010c0ff9001,0xe0d03ee400503498,0xb900680403da400b,0x8380eb9002e0d03a,0xe4a010100ee9007e,0x203da40040100f6,0x9000008265e42060,0x100f4900041403d6,0x40010500f5100de0,0x203da400022c0f79],p [0x1eb403,0xce402183c0fb9000,0xf61ee400000203,0xf9001e0c03c6400c,0x8300f5900005b03d,0xe400a0100f7100b8,0x1403dc401303c0f3,0x9004c1903da40001,0xe80ff9281c0403ae,0x400503898b90000b,0x503de400000205f9],p [0x93,0x7e40000d037e9002,0x20d0dfa4000009a3,0xe90000080dfa4001,0x2037690000080dd,0xa400103037c90000,0x6d017a400007c37e,0x90004050df240005,0x3437b90000760dfa,0x400028437f100041,0x80df8400000187f9],p [0xc6505,0xf840010187de1000,0x6905fa400601817,0xc900640605da4003,0xf817e1000a0605f,0x2400003c37b90000,0x190dfa400016837f,0x10000140dfc40060,0x24376900003c0dea,0x400007037e900006,0xd065e400702437e9],p [0x220612,0x7a40005480d79000,0x32035e40000187d,0xf1000002697a4000,0x183be90004060ed,0xa40040183b690000,0x60eda40010500dc,0x20000025efa40000,0x1857e90000024e7a,0x4004018176900640,0x2035a400012017e9],p [0x4051f,0x74400281017c9003,0x40505f4401901417,0x59000a3e05f44000,0x1847b90000061bf,0xa40000021db90000,0x638ea400001859e,0x9001806105a40070,0x1841e9000c0912fa,0x400000283f900000,0x64c7a400681855e9],p [0x1c0520,0x74400d0144bd1000,0x5337640000143b,0x790004051d708001,0x1425c90000050ef,0x640010143b5900a6,0x802d480040143b5,0x90000050ed640010,0x14adc90004052074,0x400001457d900100,0x505d640190080b59],p [0x2d05,0xde40000026bf9000,0xdf05ee40000026d,0xf90000007c7e4000,0x25ff9000000846,0xe400000237f90000,0x8d7e400001533d,0x9000005417c40000,0x158d9900000538ee,0x400001459d9000a0,0xc105640000158fd9],p [0x9b,0xfe40001dc17b9000,0x3905fa400012d9a,0xf900000405fa4006,0x1017c900001405f,0x6400005017d10000,0x5105f64000001ebf,0x900001a195e40190,0x1017690000327ade,0x40000c809790000f,0x8195e400005c16f9],p [0x2d0f,0xce800005857b9000,0x4a05ee400401017,0x69006402025a4000,0x207d790000026fe,0xe40000b817d90000,0x3105fa400003c17b,0x900140405ba402a0,0x1017a900003a05fa,0x4000174177900007,0x805ee40000ec17e9],p [0x260,0x7a40000097de9000,0x26dfa400000249,0xf900001a0ede4000,0x2081790000007f7,0xe400000983e90014,0x1f022a800007c25e,0x9000000835e40000,0x7c81f900000a15ee,0x400001057e900001,0xa15fe400005c3eba],p [0x10040e,0xda40000206779000,0x8199e40001e43b,0x39000008664e4000,0xe03b690000530ed,0xe40000403b790000,0x40eda4000074677,0x900001d199e40000,0x75993900001d185a,0x400103025c900041,0x40270802e00829c2],p [0x241,0xfa400002025e9000,0x626e40000103b,0xe900004a044e8000,0x213579000408095,0xa40000bc3b790004,0x40eda400003c113,0xa0000a9045a80000,0x202569000008624e,0x4000021376900000,0x865de40002483a79],p [0x222,0xee40000097fe9000,0x4044bea400000905,0xe900a802096a4001,0x108ba9001402093,0xa40010482ae90000,0xf7017a40010488ba,0x900000271fa40000,0x6ff9000002646e,0x400000903e900000,0x264ee400000245f9],p [0x1712,0x2e400885849b9000,0x2d124e40000a059,0xf900001c317e4000,0x1e9ba0000008ff,0xe4000008ebe90000,0x24a6e400000825e,0x90000028eee40000,0x129b90000008e7e,0x4000002a9f900000,0x9cfe400000847b9],p [0x2415,0x7e0000069bbf1000,0x17153e400005c38,0xfa000016167e4000,0x1a7f9000017103,0xe400b83812ba0000,0xe346e800705841b,0x900001712ae40048,0x584bb900002d12ce,0x40001982db9002e1,0x106ae800685855b9],p [0xaa,0xfe4000034f9f9000,0x30fe400003447,0xb900140d092a4000,0xd025e90000044c7,0xa400883425e90014,0xd156e400681055e,0x900000d4f7e40001,0x1049f900000f126e,0x400501048a900141,0x1126e400881049e9],p [0x281c0404,0xaa800702425e9000,0x49107e400503841,0xb9001c04107a4000,0x217f90000007ff,0xe40050104ab90000,0x737e40050244bb,0x900080912fa40000,0x804bf8000000a7fe,0x4000028cdb900000,0x437e400002541f9],p [0xf10,0x7e400003c41b9001,0x404103a400803041,0x59001804105a4000,0x98f97900002611e,0xe400003cadb90000,0x192b7a40000012bf,0x9000000a8fe40000,0x27df900000011ee,0x400503824b900000,0x6c7e40000252df9],p [0x67,0xfe400502424e9001,0xe0c04c6800016c13,0x6a001809095a4000,0x1e7ba00003c096,0xa4000040e3b90000,0x438ea4000070c7f,0x900141c023a80000,0x7025e90000000ede,0x400009c59f900000,0xa167e400001059e9],p [0xb240,0xfa40000e643e9000,0xab41fa400003047,0x9900000c1bf64000,0x1a1f900000c22e,0xe400005025f10000,0x14657c400504424f,0x900001122ee40050,0x1054f900003f155e,0x400002447f9001e0,0x911ee400002447b9],p [0xe511,0xee400010c47b9000,0xf526e40002e047,0xb900002384ee4000,0x29047b900001911e,0xe400003c6fb90000,0xa9fe400001047b,0x90000041bfa40000,0x271f900000f096e,0x400006425e900004,0x56b6e40000ee33e9],p [0x62,0xee40000019df9000,0x2e62e640000b99d,0xd9000031886a4000,0xc63de90000f03ae,0xa40002b8ebe90000,0x907e400000171f,0x9000000527e40000,0x3e19b900000f96ee,0x400003cc3b90000b,0x411ee40002e01fb9]]
def p10u2d5 := pageBank E 7 135 43 #[p [0x2e0e0480d520,0x1c6801ea400002e,0x645c80000b4c9392,0xe110680d520000f4,0x1ea401281003948,0x78200729006e01,0x32920004140af04,0x9dc14e0800b87,0xc06a9002d0f80e53,0x4c100501d0400000,0x13adc800105031c1],p [0xa16007700,0x2c14fe0005c38,0x15c800b0b003b80,0x1e8b3f000b609,0xca4e0100229548,0x54820032904051d,0x7034c100500c44,0xdc14b88f0602,0x4070900007980f52,0x6c0f0646400d83,0x20ca4800b87006e9],p [0x3f0104e920,0x141f09e64000026,0x2bec000b80826d90,0x1f0985b32082806,0x3d0400002860b88,0x1030c149000f06,0xc23200320c18524,0x484f0800003,0xca5990000a714b32,0xcf00fe050700,0x80154800e01052e9],p [0x20a06f820,0xda0206524003cc2,0x7dc00002540ff80,0x3081ff0082804,0x3d06e0082807a08,0x50ac0fb800170f,0x81d72002c2b03ee0,0x10c1e13cc80001e,0x827d9140e0981132,0x4309f64005c1,0xc134c800b83426b9],p [0x168ae720,0x280405f04017028,0xbe0800101505c10,0x802b2ea2001005,0x19964014c0a1da88,0x28746659000802,0x8faa2000a3a05f04,0x1407c800401,0x8666900060e8ccd2,0x10061f58400500,0xc0be080001b42971],p [0x4252720,0x4a0ece4000010,0x239c800002247690,0x54876d2001004,0x199a40020667d348,0x3c3b3900040e,0x8ccd2003a333e9a4,0x82812e0800105,0x195c1000a0f84952,0x140415aa400005,0x640fc000005c56b9],p [0x121f3f00,0x1424156e000013c,0x24fc000005c58f90,0x734f72002e0e,0x102e4005c12255c8,0x1a04bb9001610,0x9770000017332e4,0x5a669c800b83,0x454b900170889172,0x2c24156e000005,0x862fc000000209b9],p [0xa0e049d20,0x2c31fe0002808,0x2c74800008047f80,0xf1008f70001e0c,0x104640000b620b48,0x29b0b9140e04,0x849520000204b7e0,0x5038082054800002,0x9ccb914040489552,0x142012ee000001,0x4865c800028041f8],p [0xf432e4,0x10c235c800000,0x27bb90000004a772,0x180911c6400001,0x2d0b480000020bb9]]
def p10u2d6 := pageBank E 6 15 35 #[p [0x2e2,0x12ae05c482a5c04,0x2106661840e8ccc2,0xda020a5045c56075,0xc0784cc3980009a5,0x7b0001330f602826,0x2bcc0b87c2699130,0xb0af300414305045,0xc58015c370082941]]
def p10u2d7 := pageBank E 5 1 32 #[0xb84c5698]
namespace Cp9u3d4
def R := chunk B p9u3d4 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe noNext ok
theorem a0 : Q 0 [0x14100,0x6800500002a085,0x48214606040a0814,0x10b3980e420a9291,0x4a0146081081150,0x40c4603908148960,0xb031180e020aa215,0x31180e16022c892] := by decide +kernel
theorem a1 : Q 8 [0x40c4640720ac1,0x591214091401204,0x21400000001010a8,0x140000a080283,0x22000a9440021214,0x485420a0c008285,0xa4008944002121,0x4015031180e16020,0xc880031000a00005] := by decide +kernel
theorem a2 : Q 16 [0x8188c070,0x320828a161408940,0x8108500a14091400,0x108500a428114010,0x20100a410a90428c,0xc08141029040840,0x8c1050588000c460,0x3840a440820828a0,0x6031104105192030,0x15a0301762452911] := by decide +kernel
theorem a3 : Q 24 [0x111aa0245428a0,0xe4b6d82c0c460380,0x82a880000000000a,0x2800000d00002800,0x1a0000c600028,0xd000028000a,0x2811906610415200,0x2119066064105142] := by decide +kernel
theorem a4 : Q 32 [0x6231000008a07,0x200028ac8188028a,0x4a08b8000620006,0x3000140000128000,0x1400000000000000,0x28a06090a8414180,0x1050a014108cc066,0x820302480d85c08a,0x4c42e985c0e9a682,0xe82922e172041cb6] := by decide +kernel
theorem a5 : Q 40 [0x1010,0xa8000140000a0802,0x832000900d000028,0x62000001400,0x1a00000a0000,0x68002a05000,0xc16119066144060a,0x90084641990820a9,0x2001206200005020] := by decide +kernel
theorem a6 : Q 48 [0x111aa1385428392,0xdb0000028c000401,0x50000000a00040a9,0x90000c80107f0000,0xb88000645c032b,0x902a000000a00040,0x1454c80000000020,0x540000002800802,0xa640000005000030] := by decide +kernel
theorem a7 : R 56 3 (p [0xc2a062,0x164c08ba6985156c,0x8917417022ed202b,0xa08114010210201]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 59 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x2493dd1454d511b0,0xc99236288d8ea254,0xa5448da1388ac03f,0x4d2c9526523ca352,0x385062301c85052c,0x81f68724f7e5efa9,0x3e01fb5041041450,0x31106020828c9018,0xad017602a264188,0xc35039a7bdb6b1d5,0x7afcdd8e6ea28a28,0xa28a850451451791,0x50a08a28a0e04505,0x22a16540f2f8fa4,0xf7cac5d07af79750,0x84641990408b903e,0xf3e4fcfd47f20fda,0xe25a152828a2e150,0x2855903e58e49efd,0x47f20fc83f6a1031,0x180e41022e40f963,0x927bf2f7d49f6b80,0x3c9268a3a8d8ea92,0x648d88d8ea889529,0x48e21388a8b007d2,0xc97448a291bca34d] := by decide +kernel
theorem a1 : Q 8 [0xc600,0xb42b9002d000b432,0x28001b801901b150,0x318b45c70b6dd85c,0x762684f0cb2d11a3,0x659404924924e0ce,0xc7bdb1782a85db56,0xfd813e4b6c01f602,0xfb4986162d82c2c2,0x49048282b763dec0,0xe974946d5bf2074b,0xb0c08b86981d8258,0x1241289c0be21b02,0x7174c6e190b7603f,0xb4d34b91b249a288,0xd8aa8ac99288d8aa,0x3622544cca4d9dea,0x22b2b762f4951a6a,0xe4d4996649345155,0x11b1d93246c511b1,0xd44a94a89194ac05,0xd6d2c951aca5cb28,0xd345145145150a08,0xa28a2f22a1411451,0x41c08a0a04542ca8,0x1e558f49ef958ba0,0xf5ef2ea85408a811,0x70a90a0ac81f4472,0x4f7e41fa8fe41fb5] := by decide +kernel
theorem a2 : Q 16 [0xa2,0x8a28a2a141145145,0xe45428228a283811,0x41408a0a95172eee,0x90df2ea0bcd7292c,0x211906641022a5a3,0x78564847c19f027c,0x4bdaa152828a2e15,0x20a5a37856483fd,0xae0bf80fe258a818,0x8c0728ea1410525a,0x37963927bf20fdab,0xf2cfda840c460390,0x408a9629e15920df,0x57dae25e09f249a,0x28ea363aa4992362,0x363aa2254a523884,0xe22a2c13f4b25592,0x28a451a000000210,0xc80d302db8,0xa8b000044f00238,0x1ef001b8249249,0x318000642aa06,0x40000642a2800238,0x318545c6001900fc,0x58155521795c9a13] := by decide +kernel
theorem a3 : Q 24 [0x4586172586151,0x384f8241430382b7,0x612eb03a5d25181d,0x249ee8a2863b2648,0xd8aa88d8894cca4d,0x43ea288ab71ed6d2,0x54ca363aaa45486c,0x9a2862aa49923628,0x8d8ea254a5448ca5,0x611eb6964a9951d5,0x5228d489d8f695cb,0x2c23d659579310ea,0xdcab5964fbca92db,0xc492492b338f78dc,0x760ff8dc6ec13f49,0x86162d82c2c24904,0x8282b763d83a5d25,0x1b07f8083a5c303a,0x493446c55451d932,0x46c55446c44a6652,0xa288ab71ed6d2548,0xf29146ecb2c0e196,0x481d4924924c406d,0x83bec19f41b641fb,0x57c08991dbb7b34,0xe644540c46033215,0xd42820a4b46f4472,0x627e0efb53eadfb5] := by decide +kernel
theorem a4 : Q 32 [0x489d9a68c,0x79619eb2cb1f76cf,0x7fd6396503c7dd63,0x193db2492512b18f,0x34f1b2e371d863ec,0x2ff6399cf0c2e060,0x585581c09149890a,0x2dd9a731b85a8517,0x6c2db32db0af9861,0x41d32c2ec8122929,0x2145bb34c6d85b01,0x58dc2db32db0a758,0x381d32d81c8124c,0x7d490d863cc6e16,0x8d24cb1bb655a92a,0xc0e1a60760960490,0x4a061510d85fa934,0xc6e58dc2d1b60bf1,0x4b3244ecb0b75966,0x9a772cab5906f2de,0xa0daadabe2712492,0x4a2ab7adb76c2bf4,0xb6ec29f636e4776c,0x10003200400,0x5800a8558bcfc5,0x8388d23e2c3ed5ee,0x27f590d93446c2a2,0x8e9b2648d8aa88d8,0x894cca5451156e3d,0xada4a9946a47948a] := by decide +kernel
theorem a5 : Q 40 [0xc600ef00,0x640645cbd005140,0x24016800e60c6064,0xb4002d0c8a001c,0xe0064322a0630153,0x18b8e0c8b76d0e34,0xd3063000039c13,0x83edf77dc621f600,0x36280630d316aa,0x2e4c9e401be2d168,0xa48035c924900000,0xc6034c0,0x6406494001be000c,0x8140145009000002,0xa2d0a819002d02d0,0xc8028006b8643200,0xa832c8645a2e3b5b,0xa1f16ec4e0483a6,0x585d902452729749,0xa2dd9a636c2d170,0x22ac6e16d8b6c2dd,0x6c09174cb6072049,0x309486c33c698dc2,0xd141156374cb6cd3,0x525c48c2e0761702,0x90a4c489174d00b9,0x6370b6ccb6cd3525] := by decide +kernel
theorem a6 : Q 48 [0x8188c80e415820b,0x22c53cdbc91bf8d7,0x88beadfb5185c0e9,0xb0ab029122931224,0x5d88ba131ba0172c,0x6e16d9b6d9a6a4a2,0xa062301c2c041916,0x29e6de48d7c6bc31,0xf6b80393b122920e,0x59243c505cc2930,0x9c48b84649241f13,0x9f495e9248a4824,0xc2612913b42b2d0a,0x4723702f201e58d4,0x3cb123ff124fabd,0xc4ec72479d0cbb1b,0xa1db430ec0b27130,0x317724e276247fe8,0x8d174c85249245c8,0x1c0f3b1ef25b6db6,0xc3df6249986152d8,0x615120905056ec7b,0x581d2e928c0e181d,0x249ee8a2a6a88d86,0x4c91b1446c7512a5,0x2a246d09c4561eeb,0x6964a99491e5228d] := by decide +kernel
theorem a7 : Q 56 [0x3a7063051c0,0x1383edf64fc1a0,0x3ec00fb0280630e9,0xc5aa8b93279009b8,0xb45a292012f24924,0x18c0,0x74e0026e00a28168,0xa930002d0280480,0x5400c854050320,0xc854014004bc32,0xc8642a2e305a1500,0x5899f4378652410a,0x90428c0c0814102b,0x10fdbb2493e79e41,0xe8204204608282c5,0x883e6de48efc6bcf,0x3c83f6a16170389d,0x85c0a42931210a17,0x4c85172c6e16d996,0xd88fa92800188c07,0x8148b0ffdf9c91c,0xf8d7867e25ed4104,0x105140c06220820a,0x3240602b40602ec4,0x8a52226e9736fbf6,0xdb79f7bfe6ec7375] := by decide +kernel
theorem a8 : Q 64 [0xc05c0e,0x996c0e409261290d,0x8a78d31b85b85045,0x58ddb2db34d49454,0x2ce41985808322c8,0xbccbc925f9e785fe,0xd712c00000000034,0xf0000cbc03180d3c,0x149005a00005a02,0xa890090006418c00,0x10cc00000190a8a0,0x2a63167a00b42,0xa8064322a5ea3400,0xc6034f,0x32f005240b4055,0xb400090000a8,0x190a80800c8019b,0x576150050032f0cb,0x2190a8b3d1685404,0x17a1915000000b00,0xa3806301f6,0xa2802d028005a0,0x2a2a9480480190c8,0x3180028190000190,0xa8a00002a6316002,0xd0a8b03219497a8d] := by decide +kernel
theorem a9 : Q 72 [0x542aa8542a00101,0xa8542a000050190,0xd30c8567a0a20002,0x8200a0c805a00b4e,0x60e615032005a191,0x680050190d300af8,0x2a0c8b743a50c81,0x71db020820a06030,0x104140c06220cd01,0x80c48190d459acbf,0x547bcd879ac5e5d5,0x401050c10a14c8b,0xcf32547e79e79ea3,0xfb5270176274cb60,0x72049305f524362a,0xe34c6e168b0158dd,0x32db34d497011906,0x6420aa2dae65e494,0x7d57f157d49f6a00,0xc86400800c8000b,0x540d0065215738,0xa2f127fdb65f6dff,0xb75faaf508464199,0x55082c8b22f32f2,0x49beabf8a7ed5fb5] := by decide +kernel
theorem a10 : Q 80 [0x2403400280011,0x4a62abf091c14705,0xdc1ef27500d001a0,0x500011005888001,0xa2c00d15250a3f7d,0xc9f7d93f86fbc27b,0xcdd400024700074e,0x152707d801f60084,0x6df787c500c6630,0x28f0c98c524048e,0x15318a48645b7249,0x27b60d000340002a,0xa0014a62c9f0a3,0xc16f037c44f27500,0x318000642aa0640,0x2a190a8a002de1,0x93180a98c5c6002d,0xa8b032ca4bd4680,0x1a000a802800547,0xe2abf091c137059c,0x1ef27500000c600b,0x42b9002d000b4322,0x800b380190c8a85a,0x63015318b8e16dbb,0x6871a28a28ad9c51,0x79145145298a28a0,0xb245161145145028,0xa0c141e40ad31451,0x45028a052be28249] := by decide +kernel
theorem a11 : Q 88 [0x2085cfe15f835e1,0x978158d0fb500006,0xbc001a7854900000,0x6406c500c663001,0x9f0c98c527b6018f,0xa98c96ce0322b62,0x922f24c0fb669c00,0x2a0000208515778,0x93e0cf832e1b7888,0xfb5000318000642a,0x800c8000642a2800,0xcb864c602a63167a,0xb42a806591794b,0xd468000540000090,0xabbc2bf063c32f0d,0xbc2c7da800000000,0x5040151f8b27c187,0xa3c0ef07bc9d400,0xc6c800066d50320,0x3215140000bcb,0xa2c005a151606432,0x9267d2fe1900000c,0x76802d39e75a005a,0x16864500177003,0x219150318179745c,0x70645bb6b6156e2d] := by decide +kernel
theorem a12 : Q 96 [0x9c4a57c4ea59389,0x19ea5a5756e4e241,0x6482c160b059bbd6,0xb05922311924932,0x9c9f4464924932bc,0x9a4464932bc9349a,0xd92492692d9e2354,0x44e05140c9362577,0x82ca64ca72516494,0xc98ded6235427247,0x4926c4aef05a3f26,0x57928b24df931bda,0xa44ed0acb4291cb0,0x2f201e58d403cb12,0x6ff124fabdc4e871,0xda5c74bb430ed8dd,0xc46a82939230192,0x6c4aef05a3f26579,0x28b247f9281f6a00,0x1000000280001,0x419408059caef655,0xfb2cbddb076563cb,0xa800000080608592,0xe24f836e1e61b788,0x8fb500031b200019,0xb5000000336aec2a,0x280001797459e802,0xd0aa0190c8a97a19] := by decide +kernel
theorem a13 : Q 104 [0x8,0x50228020402015a5,0x7e31e4a47d57f1af,0x20fda840c4603908,0x1489637f9b79259f,0x1af14fcb3f6a0820,0xca0e06030104184c,0x60334060334d27a,0xbbc068ffd4590f79,0xfea0797580e80920,0xe9a69b1325c168fc,0x93ae4a2c920e4a07,0xdac46a84e2649b6c,0x4e7f0594c939e4ea,0x494c940fb5d81649,0x3b1273f13b12fb07,0x238540ea72889245,0x174176c08bb638f3,0x6da23b34c5145581,0x88c0728e8208296f,0x2f856495fc71f6b8,0x47e25c86a4a28a62,0x54454527be4b1ab2,0x46a46a50a3f7d94d,0x2ba2e1d2f0a07375] := by decide +kernel
theorem a14 : R 112 7 (p [0x4042a0000500002,0x8200a0c9ca3fe55f,0xb2a3c93a4764f7d3,0xaa42a10506004142,0x80563af8db9261f3,0xcf1af20fdae0b031,0x180e020aa2c53c2b,0x24bbe35e2af807ed,0x40003200495c0000,0x2e2000191700cae,0x40ab129e327df6cb,0xed6df6ac76deb850,0x2250204214038e7e,0x35e4a47d57f1af2f,0x7daa140914001085,0xad29f19f2547e7,0x9e35e0efb5084641,0x934102912c8bc65c,0x92df9e788bed4fb5]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14)))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 119 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x24934515511b1,0xd93246c511b1d44a,0x94a891949ab1eb04,0xfaca5cb34ca351a6,0xc25384563307fd5e,0x7082fc24b8425d96,0x5964e6cdabb64776,0xaed91dc26b2c9ced,0xb576c8eed5db23b8,0x6db423ed5db2c5f6,0x843b23bc4db57673,0x3cf3983fb297e23f,0x6151c2a385470a8d,0x24895a14ce851ba1,0x46e8522913b4299d,0xa37428dd0a4702f,0x5a80786680786680,0x78d46e39920efa12,0x41bc90675e93eaf7,0x436aef4309f7e861,0x5fd0dabbc6c213d,0xc200fa18415f1b0,0x84c5145145771c28,0x228a28b88a2f22f3,0x8504514517914478,0x8278248228381141,0x970238328aee1693,0xe7a529c8679f4a7b,0xd24b3ef4d7a75924,0xf748e9aa49923623,0x63aa2254a5232934,0xffd4580dd4b8f7a2,0x5ca357309f3c294e,0x333cf25a7bc29af0,0x81fc3aa44ec7b4ee,0x580dd659659d6c0b,0xd63966b27de59d27,0x1789c4924eede775,0x34e01fd803f1fb9f,0x3a4d29e1679e933e,0xf49b83a4cfbf5d41,0x41041055c0c064a,0xba0820ca0e06031,0x1079041a61301888,0x2239409e601f0715,0x70325c02fe9f3fb3,0x2e033cff53dcfbd3,0x5fdd7d25c9268a2a,0xa2363b2648d8a236,0x3a89529512329356,0x3d600fd14b9668d6,0x613e78589c66c5e4,0xb6ff8535e1d61007] := by decide +kernel
theorem a1 : Q 8 [0x24364,0xd148a9b264a23623,0x62a895144573295b,0x49763255ca5ca361,0x68f8539c6684e6b4,0xef8535e10ef8441c,0x5a15015030002,0xa19168019c02a0e6,0x1cc0150b8e942aa,0x8b8e1708d6bc469c,0xf7b427119ac466b3,0x99ac37f5924d11b1,0x5514764c91b15511,0xb112999577115144,0x75b255b495226c2b,0x5f0a738cd09cd69d,0xf082fc29af084b9a,0x680fd0ff3610f734,0x7709b08779a5b019,0xa9389c39b364709b,0xe6cd918ce170a83,0x80d13c660319a0cd,0x4478666930e78437,0xf6763f7f70aee10d,0x78427084be076594,0x4683a65902492492,0x4e88ec7bdbb78176,0x4db063ec16fb6c14,0xfb04fe263648ac16,0x11e486793a920ee2,0x8a28a2e22ba28aee,0x141145145745e45c,0x45c2822b22ba288c,0x5144609208a0cb8f,0x60e3283831c1c45e,0x70b4a2e962721b17,0xd24ba7506f35d3a8,0x20820820ab8180c9,0x41741041941c0c06,0x220f20834c260311,0x447285fcc16f190,0x719a4b82bc1c71f5,0x17e8ac0610feea0c,0xe6bf497eeb249a23,0x63aa3aa4992363a8,0xd8a2257329529516,0x38f6b053e88d351a,0x9186370a538ccf3f,0x54f7852be13ef875] := by decide +kernel
theorem a2 : Q 16 [0x244ec7b4ae59,0x61cf59655e4c71d5,0xb956b2c9f79525b7,0x89249256671ef1b8,0xec37f8dc6ec35e32,0xe53d9aa7a338b7ec,0xcd7b313f0773ef49,0xeba4c30b16c16161,0x248241415bb1ec1d,0x2e928d86fe020e97,0xc0e24a648ac162c,0xe48db9226e4837c9,0x2688d8aa8a3b2648,0xd8aa88d8894cca54,0x51156e3dada4a91e,0x5228d84a70a738cd,0x9c4bd3be135c27d,0xf0eb249a28ea363a,0xa4992362363aa225,0x4a523884e22a2c35,0xfa592ac9145228d8,0x4a708ac662be24ef,0x384d70eb0803a854,0x2a4fd0cc91a750e8,0x5d6535cc343ceb50,0xe85d633e91842691,0x3b42b9cb4291d0a3,0x702f6280796351b8,0x6680784648cbe249,0xf57ba12463f63a1d,0xcb43d0c220f8dd0,0xe8743a13427a1846,0x1edb45fed39a13da,0xd6e73b4e62ef68ed,0xd709e39e39cff76a,0x239ced39feedd1ba,0xed39c8cf1c5bce62,0xceb3e88f6e8cefc6,0x67376739a1388f36,0xeb71f39aece62bee,0xb75bae49ce6a3d81,0x6492f3d6922afb12,0x71229fa52451f1a4,0xe27679cbc9d9e719,0x389d9e7193b3d132,0x54fc168ce4dec168,0xce0b0582c07a260b,0x19e89922339fec9d,0x9ecc4fc9399226e4,0xfb06eb2e4a4ce733,0x24464897930c1bac,0xb929311ccc9f4912,0x72612447c9d9ecc4,0x5c987db1800056d0,0x30005a0321903000,0x320e76887802a005,0xc19168b8e945c235,0xaf11a73ded09c469,0xde23359cd35c3ff5] := by decide +kernel
theorem a3 : Q 24 [0x1965946f65ad,0xc83d9b59b481d91d,0x8cfd6511d94473c7,0x3c7b59b511d9918c,0xfdb64678e3ff6bb3,0xb28df8e6c0687f68,0xfbacffed9919df80,0xed5dda3de33198cd,0xc9ed518001cc2b68,0x18002d02d0a81900,0x730c839da7fe00a8,0x3205c70645a2e3a5,0x1708da1c46f3bda3,0x79cd3bce6f339a7b,0xebac86c9a2915364,0xd1446c5cc4512a28,0xb994ada6c64a92e5,0x1b0b43c32be3346f,0x79a77c29efeebeea,0x2d0a80a818002,0xd0a8b40190541cc0,0x39802a171d28b591,0x71c2e11a2c46f3bd,0xa379cde6734ef39a,0x7bebac92688d8aa8,0xa3b2689988a88d88,0x94ccabb88a8a23ad,0x92ada4a9136145c2,0xcb19a37bcd3be1d6,0x14f7f758b0c2e4b0,0xc2a270f382414303,0x82b761df581d2e92,0x8c0e2469c91582c5,0xfc979923ae49f7c9,0x27ba28a18ec99236,0x2aa236225332934f,0xfd451156e3dada4a,0x9946c75548a84a70,0xa738cd09c55d3be1,0x35c29af0eb21b268,0xa18aa92648d8a236,0x3a89529512329587,0x3d6d2c9532a3aaa4,0x51b08cfc22b198bb,0x8a7bce135c24b875] := by decide +kernel
theorem a4 : Q 32 [0x104,0x10703019e82e8208,0x2a828e0603250415,0x41a6526f84c06032,0xdc4cf1906505d566,0xc0c9ea2fd6580d1b,0xfd65bcd3bfd4f7a7,0x5270076996c0e409,0x261391dd21b12bc1,0x6ecd31a2c6e99637,0x38ac4ea491782c8,0x3c91572497c92582,0xca0820d20ab8180,0x820832838180c441,0xe410613018882239,0xa020baacd8d07188,0xc97dd7d22701903f,0xacb14735fa4ba754,0x89d9a695c4aeb2cb,0x2cabc9927a97281e,0x5956b2a4b6f12492,0x4acce69e371d891f,0x1b8dd88df545ecd4,0x3d19c7ff66f3d989,0xfeae0e93d4104104,0x194157030180ba08,0x20aa0a38180f3250,0x41541a6130180f32,0xdcd388f33607188c,0x97d45faf7e0346ff,0x59626e6bf75a75c3,0x20e996076409049,0x252045bb34c6c48e,0x32c6e071d16372c4,0xa2c921f058fb9247,0xe489793a82082082,0xbb819282ec04104,0x1941c0c441e60208,0x34c2623c84c1e603,0x311bc45188838e34,0x1c66f517e90b80c7,0xbfd6588f9afdd7d2,0x5b2cb2cb65adc8bd,0x9b59b489d91d8cd9,0x65add9447b4f1ed6,0x6d5db323c59b6467,0x8ea1f6bb3b2f7f8e,0x6c06e4f690facffe,0xd991ca39e3dabbb4,0x85f1198cdc9ed447] := by decide +kernel
theorem a5 : Q 40 [0x2a150150,0x802a1501500014,0x6452e7a0a201778,0x555141a408057672,0x99eca4fb25cecbdf,0x8ad39d9627a75000,0x168540540c000a86,0x406401405452c02d,0xf005271a2d16b385,0xa2e11b3b9cd27c87,0xde673159cd39ce69,0x4f0ea00555000808,0x540542a000280001,0x410c82d70c8545e4,0x1c51958028327283,0xfca4fb28dec9678b,0xfa13b279e43d4000,0x2b6819d680168168,0x640140057e1901b0,0x541902e38322d17,0x1c6cb43d8465311a,0x4f907a379cd09ce6,0x58e733cf19ea0069,0x8540057e002700d8,0x6cadc4a036000d80,0x280c8698b0325116,0xda01538a48052e29,0x249250e83ee349f3,0xc72af3c71ff3c716,0xf08f3cf85ea00542,0xa02a001010a8542a,0xc6280c869cf4,0x14402a70aaa2f208,0x28327283fca4fb2,0x53eca378b3a13b2c,0x5e43d40005a15015,0x32005a191680050,0x150d300a5c015687,0x4a2d645c76c2341f,0x11a4f8fba379cca3,0xce684e733cf19ebc,0xd0f9a1f283fcd0c4,0x653e6878b8ff3438,0x645cd51f3c88f1c7,0x98719687c8ef1287,0xc7994d9687c93fe2,0x23a7d96862327786,0x196878aee151c2a3] := by decide +kernel
theorem a6 : Q 48 [0x9c,0x49efd668fa924f78,0x9c85e4e2712882c3,0x6482c90582c160b0,0x5926934b24d24364,0x80c0649266e49249,0x265e49263e492fb4,0xcf3c741f7d99fbed,0x16fb29c6cf9f5d41,0x41441941a412418,0xe30105104860824,0x380b80c067a4d2e1,0xa0d30933788a30d0,0x61309900699ef5e8,0x3e034580d16535af,0x1a2e9d410419419,0x41a4124180c07106,0x504860830170180c,0xf490dc341a613019,0x49b0984c8034cf7a,0xf41f01ea03d4a66b,0x19f3d3aa44ed0a4,0x742b2cb02f4a8079,0xf2cb524d2f1265,0xf89c4e3743a1371b,0xb675b3bb9ba0fa2d,0x16eb3277594dd71b,0x875489da148e8565,0x91b8178d403c8079,0x65bd24378931fc4e,0x271ba1c6ed09bb3a,0xc56e6e83e8b45bac,0x67dd653759f3c3a8,0x15540020002a155,0x4c5c000500002834,0x8641878642a2f20a,0x20402ce533d949f6,0x596c9838ad39d94a,0x7a7502d002b68180,0x32190cda92e00a,0x2ff0c8a5802921,0x9185a1916e37422e,0x11b3b9cd27c8bde6,0x734e7398ace694f0,0xea00a5854005fe00,0x2405406c00001406,0x452c90daa3a4b864,0x32c805de292db00b,0x7c93d702922b4cf3,0xc749f3c72f73c750,0xf3c754f15a53a4f5] := by decide +kernel
theorem a7 : Q 56 [0x20820820a,0xb8180c9417410419,0x41c0c0798883c820,0xd30980c44111cc70,0xf1164105d566c683,0x8c965f517e97380c,0xa7fd658db9afd25d,0x3a8a8188c0728ea0,0x4105632fc5be494b,0xe37fc48f8ddf053c,0x9268a2aa2363b264,0x8d8a2363a8952951,0x232958ddd6d2c951,0xaca5cb28d3613278,0x4563328f23f79c26,0xb852be1d41041a41,0x6506524180c0410,0x4194121d26df0170,0x180c26030d04473d,0x24d9e1a0d2088e98,0x4c26401a67bd7a0f,0x80d1603458d3ad78,0xcf9e9d522768568,0x523965817900f1a8,0x70b5fe5900f126b,0xfbd269789c4e3763,0x7438dd0e861d9d6c,0xeee6e53d5a1dd653,0x7594dd67cf0ebb02,0xc9c4c0c1c893b126,0xbf89d11a0e990249,0x24cda23b1ee4db6d,0xb1a7ec48ac1650e4,0x9ab93a9232e49fb8,0xa2e228a2e2231446,0x2bb8504514517917,0x9171170a08a2f228,0x8c5141241141971e,0xc1445c41c08a0ea7,0x5a4564327fa75a75,0x18f35d27ef21b268,0x8d85431d524c91b1,0xd46c51129194a94a,0x8a5c7b58d3d648a3,0x522a129c22b1993b,0xebac21df0883c24b] := by decide +kernel
theorem a8 : Q 64 [0x145145,0x145428228a28bc8a,0x8504514507022828,0x1141529b7ca62f49,0xdbca4de3ce21f282,0x7a15022a045c2a05,0x2b1b3e30f24b5f1,0xd7e267c3bf811c10,0x4104105597030192,0xfa0820ca0e060311,0x7904184c0622c84,0xc1e6680c4799b1a0,0xe31192fa8bf4c1c0,0x659feb2c75cd7e92,0xe9d6493dd1454d51,0x1b0c99236288d8ea,0x254a5448da1388ac,0x74eb6964a99491e5,0x228d84a708ac6658,0xe4bef384d7081fc3,0xae14188c0720414b,0x1afe2ff24aff1cbe,0x257c74f80dc10410,0x5140c44180820a32,0x40602b405d80a912,0x322269a39a56edb3,0x9f559279a38e6817,0xa44ecb1cbacb34d3,0xb9655ac83796f506,0xd56a6f89c4924928,0xaadeb6ddb1c7e96d,0xd8dff636e4776cd5,0xccff665ee8ce55fb,0x379eccd619e7de93,0xd4540c46033215d8,0x2820ac66f8bbc92a,0x7c71f8e1f0dfe0c7] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 72 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0xec7632,0xe3b18f1daec76a31,0xd9a3c8d77a35d8ee,0x863bd18c3aec5ffa,0x65aebb17741f99d0,0xd462b3576a732710,0x7658acdbc5665e89,0xfa8ec762de3b1671,0xdaec76a309c8e473,0x3d1aec76a309e8c5,0x7d762afd341aec53,0xec660ea3518a3953,0xa2799387f97b84b9,0x5781b92b9fbeb2ca,0x43a6913f947626f2,0xfb2fa25f296c874d,0x36397a69371fb2fb,0x63974749f790cb5c,0x70b0190c0683974,0x7eccd2624feaee91,0x1ff445f679ba667e,0x84fd10fd516d8e20,0xedae1fe11e6bd496,0x3b1d9f79a387b8ed,0x763b0ef1d9f79a3c,0xce46bb1da0ff4ce3,0xca3ce3cfbcb1fa6b,0xb0e7b1d8e861bfaa,0x2d13d967ee5eef33,0x77659bfeba9a680f,0xd0d73610cf347709,0xb08639a5b019a938,0x9c39b364709b0e6c,0xd918ce1709c780cb,0x5c660319a0cd2cf8,0x666930bf842df676,0x3f7f70aee10af842,0x7085384f94db3c56,0xc7e12e11ef302f27,0x71d8ecfbcd1c21c7,0x6bb1d83f8ecfbcd1,0xe67a35d8ed07e467,0x1e51e71e7de58fd3,0x5d83bd8ec74306f3,0x5a1ba279b79fb957,0x9acddcd66be0cfaa,0x28a28d28c289a134,0x4b6684d12da28d32,0xc289a1344b6684d1,0x2dca4334066a0d1a,0x99a8346a7e82f9a1,0x3a415fd04f465668,0x4e1047840fe5a1a8,0xe36a31593381beac,0xb02f3596cb753958,0x1396c07cb6132dd4,0xe5733d1f0e46132d,0x963947a0d37d0753,0xfd80b807cac01e86,0x4fe4de89e65e7ee4,0xae4b37f27735fd75] := by decide +kernel
theorem a1 : R 8 7 (p [0xa28a28aee38504,0x5145171145e45e70,0xa08a28a2f2288f12,0x3f04904507022832,0xe23705117107523c,0xf48cb90c5be913fa,0x48bc35c21e902792,0x4f748e9aa4992362,0x363aa2254a523293,0x4a1d45887d4b8f6b,0x2452451b08efc231,0xe331671370f78433,0xe12278407d22763d,0xa772c43eb2cb2ceb,0x642eb1cb3593ef2c,0xe938bc4e24927238,0xf7a9a76207d87dc7,0x5c6fd2630f0b15f4,0x9907a4c49d2617e0,0xbe02e28a28a2e22b,0xa28aee1411451457,0x45e45c45c2822b22,0xba288c5144609208,0xa0cb8f60e20705d7,0x41d48dbd22fe4315,0x7a47fe911f0b7077,0xa415e493446c7547,0x5493246c751b1444,0xae652a52a2c71ed6,0x1f7591a8c234f08b,0xb8cc53c45c39e11e,0xf842be1047442688,0x4d133f450748f3a2,0x138477d1099aa344,0x268a34cb0a26a268,0x4d12dca4334066a2,0x6a0d1a9fa3ae6d26,0x84e91cf361342708,0xe39a133426a31593,0x38a3eba84f9ad464,0xfe67e8331f5473bf,0x5975184d461360f9,0x1933e8c99ccfc99c,0xcfca1c6fd4636ea3,0x1af518d3a8c67d46,0xa368f3576a72a745,0xa2ca686f1b26fd75]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 15 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0xb65ba9ca,0xc3b96c3796c265ba,0x9cae67a3e1c8c265,0xb1fe31d06c5d0753,0xfd8670985f098570,0x9e11d4383f45e0dc,0x1782703e05c07807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d7
def R := chunk B p10u2d7 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe noNext ok
theorem a0 : R 0 1 0x16b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 1 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0xb5d,0xac03807b98005141] := by decide +kernel
theorem a1 : R 8 7 (p [0x6bc11450,0x8060a28201ee76b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 15 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x20,0x830104100e002282,0x1e0208208b05042,0x9102941649202a09,0x515d14515d80100,0x8a28a28208b00201] := by decide +kernel
theorem a1 : Q 8 [0xa0402010410601,0x540400059249018a,0x4924924924920324] := by decide +kernel
theorem a2 : Q 16 [0x1804400,0x14008800014500,0x4100e0a04140c1,0x451403202a414514,0x580804106020820a] := by decide +kernel
theorem a3 : Q 24 [0x20a03c079e7b9802,0x140150004028028] := by decide +kernel
theorem a4 : Q 32 [0x504000030,0x1153a0c045145164] := by decide +kernel
theorem a5 : Q 40 [0x2,0x8190106405e0bee6,0x7d87fccf609c504,0xf00f800000402e00,0x5c500000002e0c] := by decide +kernel
theorem a6 : Q 48 [0x4f02784f03e,0x79c508e0fc580dc5,0x14514504e28a09c1] := by decide +kernel
theorem a7 : Q 56 [0x8228215e404,0x1041041808208570,0x8f7307e0dee60002,0x402e03d705f73] := by decide +kernel
theorem a8 : Q 64 [0x490030021000180,0x8140a0514540c808,0x2248124a41010602,0x80810000020857] := by decide +kernel
theorem a9 : Q 72 [0x200a1010020,0x404440505d045,0x50020100aa080550,0x28a2033020822406,0xa0502822c046492] := by decide +kernel
theorem a10 : Q 80 [0x20,0x124901624920be08,0x3011600402082282,0x15e4041062901484,0x80000800a435d878,0x482008028487784f] := by decide +kernel
theorem a11 : Q 88 [0x80086000,0x4100040020410418,0x8408a0104100832,0x9608008a0a064041,0x94b0449240602283,0x29724819c6000405] := by decide +kernel
theorem a12 : Q 96 [0x1dec78a28,0xa2c1451451451437,0x86f0def5c0000002] := by decide +kernel
theorem a13 : Q 104 [0x1ebbd70407858e01,0xee08228a1dc1801] := by decide +kernel
theorem a14 : Q 112 [0x3013ce05,0x145160a28a08229e,0x73ce08a2c1657987] := by decide +kernel
theorem a15 : Q 120 [0x31,0xfa1f030000800a0,0x800a0100820c101] := by decide +kernel
theorem a16 : R 128 7 (p [0xa28,0xa81808285008a28a,0x28a0800000002804,0x5041920041140002]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 135 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x4901,0x50582c98c800e082,0xa06622a741808b3,0x2a58a6d81772c28,0xb8514d145041c082,0x2e160228208228a0,0xc04104504180822a,0x62301c2c041910a,0x8188c066150aec06,0xb2020c466112912] := by decide +kernel
theorem a1 : Q 8 [0x228a28a2f,0x208a28a28a08a28a,0x2a208a0a20815d14,0x5141145e45045045,0x145145145c28a68a,0x28a0e045145c28a2,0x8a28a0188c074141,0x9120411417410414,0xc141760208288a8,0x114100c064064162,0x9221240410414503,0x1106020828c90d06,0x2b405d8098d2891] := by decide +kernel
theorem a2 : Q 16 [0x540c070aa02,0xc008041085143a2,0x80458e8aa0038a39,0x1451410702083858,0xc054460a28a0104,0x10503110602082a4,0x5d80cd390602818,0x8540e464070a0831,0xa08381170208a28,0x208228a819c8b202,0x2820e4082282e820,0x82a0a0828c045045] := by decide +kernel
theorem a3 : Q 24 [0x4054821a04,0x8114140a10282322,0x8210a2820820a060,0x2ec04105480c0668,0xc06240c808008a0,0x1405144545141080,0xa28a28a1402a8150,0x4506023020826804,0x5180208b81041145,0x808a08208a018082,0x2820c041150a9217,0x22807cc8140820a] := by decide +kernel
theorem a4 : Q 32 [0x4140cc4,0x1153a0c7f7164044,0xc0a96255f982a821,0x52c8215208518181,0x282052081081182,0xa0b1000188c0708,0x1488104105140c06,0x220820a3240602b4,0x602ec48a5222103,0x11901c82b0416448,0x5485408b24041512] := by decide +kernel
theorem a5 : Q 40 [0x28,0xa28a28a2a5017401,0x40028200141c8548,0x140a40c9365b4494,0x49000188c80e4158,0x2091020805504105,0x3050798282e820a,0x200a28a0c0640648,0x919248b652404104,0x145030188820828c,0x90180ed0101780ba,0x9488c10540a68f16,0xab9050aabe01141] := by decide +kernel
theorem a6 : Q 48 [0x202a1520851,0x8181028205208108,0x11820a0b1200c442,0x1a0a02064c82b00b,0x264080605a08c8a0,0x8052141070208381,0x8a222c150a014082,0x818a407640820a41,0x3918a0390560162] := by decide +kernel
theorem a7 : Q 56 [0x1,0x164afd12ca28814a,0xb200202a58a60aa,0x96c0832820a0603,0x25041051520301e6,0x680c062950324a08,0xda0302afec303111,0x811b013ed8682e93,0x2081888408c807d0,0xa0aa45960274b4c,0x3f3642acb215031,0x115022e16020a912] := by decide +kernel
theorem a8 : Q 64 [0x1203,0xfd49201bc98c80,0xc92020a80a8a0931,0x92003820820a9018,0x6e0820a69c80c04,0xf7334bc060292479,0x900bc104020820a2,0x114021004514204,0x152040e50551a3d4,0xc602080550410503,0x505d041440a81e4,0x10502a022a741808,0xae8a28a28aec1411,0x45163a2822ba28af,0xee08208b1022831d] := by decide +kernel
theorem a9 : Q 72 [0x20820,0xa060311041441520,0x28c05d5a03018914,0xc88c80c4c832027,0xc06292440c524903,0x20c0649220629240,0x414883018882082d,0x2f240603b405180b,0xb1229488a0625220,0x475344a240a04104,0x145030104146480c,0x5680c05d8914a44,0x4104105a5d030188,0x82a40603b405180b,0xfbc48a5222082082,0x8820820828ad0505,0xd041170202e08263] := by decide +kernel
theorem a10 : Q 80 [0x1,0x40c4420460a0aa4,0x480a81888408c141,0x548b2081888408c1,0x41548b2081081182,0xa0a058921702445,0x1500814104140cc4,0x1153a0c03f06022a,0x14188c070b010644,0x82002a820a06030,0x505d041450141041] := by decide +kernel
theorem a11 : Q 88 [0x2c825415ad062212,0x4640ae82a828285,0x224120622102320a,0xaa4482062210230,0x5050a440048188c0,0x708148944a027c51,0x6c924925264a28a2,0x892be28a2db68924,0x96410210c1414209,0x40470811a0505512] := by decide +kernel
theorem a12 : Q 96 [0x1041941c0c0,0x6220820e05f80c05,0xd9809e032c4799b0,0x32220bf20a082082,0x8180c44104152030,0x176601f80c459890,0x322228a28a28b010,0x4514514504174114,0x51663c822822822c,0x808ca2894516d124,0x924921812828e804,0x14446a44e254c92] := by decide +kernel
theorem a13 : Q 104 [0x10,0x61417c1904560305,0x7f00c962010e20a,0x2043c580494822b0,0x1822b0507700c462,0x84145136185c0fe,0x30a36027c0e06fc3,0x2070c0e00ff1680e,0xe821520851900f82,0x19e048141028180,0xdf241019d080cca4] := by decide +kernel
theorem a14 : Q 112 [0x820822a808a0f301,0x1720410411410411,0x5033916404507604,0x40705811341b0572,0x172c0e1a208100b3,0xa40461a0b8005504,0x142820a300a08301] := by decide +kernel
theorem a15 : Q 120 [0x28a28a,0x28b0504514515d76,0x3a28228a2820822c,0x408a0c7705811a0c,0x30c85d9042a410a3,0x30205040ac85c30,0xd85cb61402014303,0x9000a04020e07080,0x8301041041805501] := by decide +kernel
theorem a16 : Q 128 [0x1894926413f120,0x5020aa0828180820,0xa90180bb34060312,0x6444119040a001c,0x8c80e014428a28a2,0x8bc8a2a045145097,0x14580820a063a08a,0xc08f808a28a28a2,0x8a12e2a16208f160] := by decide +kernel
theorem a17 : Q 136 [0x28028a7b028,0x1500851451401401,0x40a05318a80a1914,0x514515402fc00230,0x2320994810a7828c,0x827c1082142412a0,0xa0424811904f8410,0xa103810410a70702,0xb0310a28a01041c0,0x83a020c511145481] := by decide +kernel
theorem a18 : Q 144 [0x2c12,0x42e0720501402800,0xc07210489208540,0x853842a097430302,0x40a081494801411f,0x925054a020805506,0xa0804104020a228,0x40114500a0451451,0x451451455101f8b0,0x1740a15e0c008050,0x1415af140a2853d6,0x5001801040215e8,0x5145028aa01b8a80] := by decide +kernel
theorem a19 : Q 152 [0x4114174020822,0x8501141e6022e408,0x382d04d06c19c85c,0x96041141e4020822,0x852022e408282410,0x23408282c4850521,0x5022c82a8082a2d3,0xa904324af812085,0xc9928a288950d5,0x14a565b44a3aaa4b,0x490b81c8140500a] := by decide +kernel
theorem a20 : Q 160 [0x68002a0500040,0x1800000000000162,0x85482150c0c0902,0x82052081888408c8,0x2a8282a912410a90,0x428c0c0902820520,0x9031108119050552,0x2410210230414162] := by decide +kernel
theorem a21 : Q 168 [0x68000,0x5403180281800000,0x5450050000000a,0x8a00a00000000005,0x40ba05048000140a,0x5000000540a0014,0x5005408a00] := by decide +kernel
theorem a22 : Q 176 [0x6800014000024,0x340000a00040015,0x140000a080,0xd00016010000,0x1a003400a0002200,0xb110003458924006,0x4000000000d00002,0x8200028005140145] := by decide +kernel
theorem a23 : Q 184 [0x5000a28a28028,0xa081412,0x140b0000000,0xa05000000540140,0x18c00050000,0x63000006ac414,0x5000000140068145] := by decide +kernel
theorem a24 : Q 192 [0x680000a8005,0x101a00,0xa80240340002a0,0xa000bf040015000,0xa8a000c80282,0x34000580080,0xd001a00500011,0x2dc58881a0068a,0x9200320000000000,0x12dc00a8005028] := by decide +kernel
theorem a25 : Q 200 [0x34002800064,0x141000002a00002,0xa080a8240028a,0xa0814000000002,0x8200001a000a8c08,0x15000a000090,0xc6000005f8a0,0x5000020001a05005] := by decide +kernel
theorem a26 : Q 208 [0x6005804000,0x20d00d00280007b0,0xd162200068b0034,0x5490000002000005,0x525001a000a18000,0x18e00b1100034580,0x1a2a35208800f600,0x1010004450400050,0x5d01114190000d00,0x115000282005b8,0x820828a06220c0,0x5220c0602b405d80,0xa912322210000000] := by decide +kernel
theorem a27 : Q 216 [0xd000,0xa80050400000480,0x2a0014100000,0x900d0000282005a1,0xc913092492490012,0xa800540ba0,0x400800900d000028,0x2000400100000050,0x640a0800800600,0xd000b22204000] := by decide +kernel
theorem a28 : Q 224 [0x250a81888a814,0x2a06020a40024000,0xa8c08229208209,0xa2822c1410410410,0x450100c800000000,0x240340002a00a00,0xbf1490413411602,0x822800000000504,0x68000141000] := by decide +kernel
theorem a29 : Q 232 [0x41403400,0x6801400044016220,0x68b00345490002,0xa000000006400000,0x15001201a0000,0x2a0054002a05d000,0xd0000282008,0x900d00002820,0x8240340028001] := by decide +kernel
theorem a30 : Q 240 [0xa28a2,0x8a2ce45045145174,0x400a80000000000,0x2a05d1240cfd8ddb,0x2db4c00000028a00,0x140a0080002801ae,0x1a0500514067806,0x800002800867a141] := by decide +kernel
theorem a31 : Q 248 [0xd00002820,0x48068000141,0x1201a000050,0x40001002a0040000,0x35c0003200a082e8,0x5145145e451451,0x4504114114574114,0x144102aa28080000,0x356004b7028a08a,0xa80004af00082800,0x6ac0a04015000000] := by decide +kernel
theorem a32 : Q 256 [0x6811aa4c15c1,0xb928850437c0001,0xa00015000a080000,0x6800014100400,0x48068000141000,0x45140a050281411,0x40a20b0116028516,0x320301200005001] := by decide +kernel
theorem a33 : Q 264 [0x340,0xa81740100202a,0x140088028a2800,0x5145e45028a080ab,0xe28a28d0235455f9,0x82a8215653204023,0xa8005040005040] := by decide +kernel
theorem a34 : Q 272 [0x148a5004a82,0x81020ac02a05250,0x6071311aa4d36db4,0x46a84924ed012492,0x41302354982a85db,0x200d001a00500011,0x5888001a2c00d1,0x5240698055fc0ed1,0x1a0e936c0bb26db6] := by decide +kernel
theorem a35 : Q 280 [0x5000088028000,0x80cc320348360ae4,0x2e58040044504008,0x8141008828208281,0x80c0410451414814,0x8a04106077c4a248,0x1e5077a1000400e7] := by decide +kernel
theorem a36 : Q 288 [0x1,0x600087c143fc43c,0x41e6420f10a1ee1f,0xeb4e1ee1ce9b4dcb,0xf86fa83e1901a0c3,0xa36041030a01181] := by decide +kernel
theorem a37 : Q 296 [0x41140,0xa08a08a08a0ba0c8,0x820000000014101,0x22a045041032141,0x190a22e0a5810411,0xf89229442a04105,0x45ee8841d2452881] := by decide +kernel
theorem a38 : Q 304 [0x80a814180e462697,0x410940641451451,0x45145127050228a2,0x8a28ae8a28a05145,0x1457450521451451,0x451451451451447c,0x1408a28a28a2ba28,0xa28145162428b010,0x7230105448190514,0x5145145028a2c485] := by decide +kernel
theorem a39 : Q 312 [0x450,0x409f820508116022,0x8224e08301804dc1,0xa0320a28a28a28b,0xc8a28a28a2ba0a04,0x5145145745160208,0xa28a28b1d1411451,0x4107904505097822,0xc80013f000026e05,0x790050400000202,0xa0000054548,0x8b2039180c520324,0x12f0410414503018,0x882082d2f240602b,0x4041755891891911] := by decide +kernel
theorem a40 : Q 320 [0x2af10428e005,0x4008002400020a4a,0x5ad0a0a16033480a,0x494900000028e050,0x790150053c504080,0xe460147008524064] := by decide +kernel
theorem a41 : Q 328 [0x26,0x90182fea2925ac5d,0xd2a38b348a8e2baa,0x8f6b42be924d8b78,0xb3a15f05256b1451,0x4514514515db5820,0xc600000157,0x8a78022b206520,0x402002a08ac8088c,0xc072040222d22324] := by decide +kernel
theorem a42 : Q 336 [0xcba481501145,0x1451451451451451,0x8f1871410411459c,0x50450463c1041141,0xe4115f0410410461,0xd0afc8a8e2a920bb,0x8b05154b5a4af152] := by decide +kernel
theorem a43 : Q 344 [0x514,0x5145150a08a28a2f,0x3ca1411451411af0,0x4505022829415404,0x65c5520a33e81060,0xa28a851451451503,0x5885fc514514514,0x51791469c5045145,0xe4514114514519f1,0x45145145dc51467c,0x58ad76b408285dc1] := by decide +kernel
theorem a44 : Q 352 [0x8140042a,0xe008a0514104114,0x1145041045045045,0x458805405400a80,0x28028145140a0514,0x18c514555f145040,0xa288ac8088cc0410,0x42a01042d2446490,0xa8002000105154,0x74096e0a1557e0a,0x81054828a28a28a2,0x8a28cb8a28a0a045] := by decide +kernel
theorem a45 : Q 360 [0x4540012df04,0x120925c0177838ea,0x81052500001055,0x7c71d69db3d41d41,0xc6dd36a0e2dea0f0,0x4ea0f034da83c000,0xdf8208b3c1bf010a,0xfa436e0104104500,0x8a0f208a0ba0a041] := by decide +kernel
theorem a46 : Q 368 [0x90,0x1c8c022501920bfc,0x8240446640703110,0x88b491192411590,0x1901041116922324,0x3af104000,0x8002ae9200,0xeb85004b7000,0x160192dc0039e926,0x701001000482020,0x232042a24146924] := by decide +kernel
theorem a47 : Q 376 [0x1145041145,0x450458a00002082,0x865d0ef8c0005029,0x49010424bc924460,0x9206502150088015,0x24040208a0021507,0x7600237e08228208,0xa08c783810609203,0x15a042a20dfc80,0xe187922324822064] := by decide +kernel
theorem a48 : Q 384 [0x114f00003,0x9e00000540020008,0x5400100048000,0x411a743ce165c143,0x3f81041045092e08,0x2082082000000150,0x500500104104500,0x8a0f208a0ba0a041] := by decide +kernel
theorem a49 : Q 392 [0x5,0x40a0002d00500a00,0x41886bd0f78228,0x8a01408a0e20a0,0x41008a08540a0114,0x11417414082000a8,0x40405400050406,0x403183cca0413f12,0x4540980426,0xe000a80000c80000,0xa810010000000009,0x5e000075c014b00c] := by decide +kernel
theorem a50 : Q 400 [0x20a066208a9d060f,0xb83011302a58a608,0x25b6110311901d90,0x56082448215242e0,0x72052028482060b9,0x20a008480a85c81,0x160140301062330a,0x90320228008a0140,0x8a0f208a0ba0a041] := by decide +kernel
theorem a51 : Q 408 [0x10450,0x5d041045501141e6,0x22ec08208055041,0x50a0828c0282082,0x8062301c2052240,0x820154104140c060,0xa0ba0828a0282082,0xc06406492440cd2,0x490104105140c062,0x20820a3240602b40,0x602ec48a51146480,0xc1f7514907fe4c64] := by decide +kernel
theorem a52 : Q 416 [0x206039210,0x44810a2184141428,0x1008201207428a,0x28828a0a83fe2a00,0x10702083a020c511,0x145c0820820820a0,0x6031104105480c05,0xd9a4a0c06240c451,0x81c8c80e0144851,0x4514514515443ee2,0xc05d029038041c0e] := by decide +kernel
theorem a53 : Q 424 [0x904080528a10ba,0xc1240a590b850225,0x204214020008400,0x20f88242a104490,0x20151242c8924941,0x4091680020100a08,0x5490b81c81480a12] := by decide +kernel
theorem a54 : Q 432 [0x1900221,0xf000000b88000645,0xcb902a04102c808a,0x2c66782af356883e,0x6ae0ffc06406280c,0x924185004c041810,0x8072081888408c1,0x415489240a9144a4,0x4944a2442e2a5114,0xe4b140820a48542,0xab106008108500a] := by decide +kernel
theorem a55 : Q 440 [0x90a2a4,0x2a17615240a14548,0x542ec2a481896c02,0x513b16090ab03118,0xe020aa282214011,0x24140301901001,0x2000190001801b41,0x1991113820466034,0x1190215122d22324] := by decide +kernel
theorem a56 : Q 448 [0x190028000a8,0x28000162491a850,0x410204020800900,0x2a005430001041,0x170b0514522f1451,0x45145145408a2cd1,0xa0010500832020c] := by decide +kernel
theorem a57 : Q 456 [0x8942,0x3f930505052c2812,0x25002122371402a4,0x130380640803010,0x2808542410148500,0xa524485912490000,0x1810054281200,0x4100a00000031a80,0xa00005800a92] := by decide +kernel
theorem a58 : Q 464 [0x2,0x8ae8a28aec00805a,0x7c10b70497c124fd,0xa8202f0466444ae0,0x811980d076408540,0x3093f69223244600,0x6400891c000002,0xe200d80657205e54,0x6404189480c900a,0x803a58018151c540,0x82a4185002afcc04,0x8c280724815269,0x929224928911f8a9,0x445033217140820a] := by decide +kernel
theorem a59 : Q 472 [0x14514506314002aa,0x38a28a28a28a0002,0x98c5140bc8145000,0xa05145145140a28a,0x82080002400001b,0xb80a2a0282e8,0x22a80114553ce857,0x82fd11bad5133e0b,0x311901c1056082c,0x4a08850044000623,0x50083051418c800,0x90000c8000c06185] := by decide +kernel
theorem a60 : Q 480 [0x42a82ac41c080450,0x92144900040a0ac8,0x100c436105052267,0x1600000008080000,0x6314010100506400,0x6800142140,0x1208010850500090,0xc00160028b0500,0x1141005040a08263] := by decide +kernel
theorem a61 : Q 488 [0x485420ab1,0x48108c010210a014,0x90a8582ac5204546,0xa28208a8114540a,0x702282010450650,0x30228c08a20a08ab,0x505588381045045,0x141428a28a2ba28a,0x28b0514514242a10,0x5060041050228050,0x18e02150000,0x2800014100506448,0x5420a0c00828500a] := by decide +kernel
theorem a62 : Q 496 [0x1202ac6,0x48303a405085145,0x145c45145160a08a,0x28a28a28ae8a28a2,0x8b88a85145145185,0x414092490228a28a,0x28a2a808b8549217,0x397ad0281050a28,0xa28b88a28b88a851,0x451451b617082ec7,0x6c0e47018118500e] := by decide +kernel
theorem a63 : Q 504 [0x242a160ab,0x1060a28208a81145,0x40ac90a8415620c0,0x10210a0159215082,0xac41810210a01492,0x516040a30a044a04,0x842804008080027,0x7880a00000080802,0x1078a120000013,0xb85000003da8c0e0,0x2c69804de92659] := by decide +kernel
theorem a64 : Q 512 [0x6490a84156281802,0x4214029215042ac,0x4030449214028502,0x6db0bb0230a01c08,0x9148810929921405,0x140911b820100a48,0x5420ab1060081085,0xa42a15082ac418,0x204214029215082,0xac4180204204500a] := by decide +kernel
theorem a65 : Q 520 [0x9202a44,0xcdeb7789fd78d00f,0xa67f0b143ec0627f,0xc340302364f7d86d,0xd28a28bd6b491249,0x249240a522c94492,0x4a2c2a88a0720414,0x9240a829b1291692,0x24911fc492217145,0x170a29a28a28a0e0,0x45145c2e15242a10,0x558a06008108500a] := by decide +kernel
theorem a66 : Q 528 [0x24,0x548a35d2cbe2975,0x26e8a7d49f898a7f,0x120a962982bb2db0,0x640092dc00000,0x2e2000191700cae4,0xaa0041072a3b1ba,0x28f0320862974920,0x80200a124af1c718,0xa5c5004d841811b6,0x76c20a0555ff994,0x7a910294999bc6ff,0x778a1f78f013e67f] := by decide +kernel
theorem a67 : Q 536 [0x4,0x9103202a49019018,0xa03249019010a490,0x4828020a01054041,0x808a283208850044,0x41402a230504456,0x404466020804692a,0xd244648011402050,0x8a0f2282282e828,0x1060391808520324] := by decide +kernel
theorem a68 : Q 544 [0x6400115f800064,0x1710000c8b80657,0x2854912962bf5904,0x5085c925c815668,0x7cb2c95eb2249c49,0x23924924ec43f9a3,0xf62b7db6c00c4001,0x2bc0228006228145,0xc40c45940a28a011,0x45145145153478a0,0xf228a28a2832c045,0x145e41c08bc82811,0x5992280a82090abe,0x404116022c84783a,0xf35689de38fc2af1,0x451459202cce08e7,0x83ab04a9d13783ab] := by decide +kernel
theorem a69 : Q 552 [0x48233116b,0x8204664068232061,0x6f89169223249208,0xc93222d78a480820,0x88b491192487b56b,0x5145092543da9116,0x4925124ae4929113,0xa2cf490000640092,0xdc0000099c40019d,0x80654b78157201a0,0x3400a0002204459,0x345c68068a920,0x2a000225b820000,0xbc8000562bc80a8,0xb859044080011902,0x1582e849f2490004,0x800b1c0180005805] := by decide +kernel
theorem a70 : Q 560 [0x240000180c3492,0x40419122d177e2c7,0x5aa04744b1451451,0x45145428a094c10c,0x704b9c12dfda824b,0x4144105140c0622,0x6820a324061a0ad0,0x180bb1228191100f,0x6003400a0002201b,0x1164000d170068a9,0x204104169740c062,0x20820a3240602b40,0x417558914a444466,0x404466020c008d09,0x7d69244648006406,0x400994b7000005c4,0x33b00cae50ab9] := by decide +kernel
theorem a71 : Q 568 [0xc82062210,0x2305055102082010,0x6020a06030505d04,0x1442028a08200019,0x28000a80c8a190,0x645c0322a4a088,0x500440090580180c,0x14506492020c899d,0xd17fe2f75e3409e9,0x67d288159406c522,0x9140544a29019103,0x209228a480004800,0xbdc0003200c00186] := by decide +kernel
theorem a72 : Q 576 [0x208208281988208a,0x9d060200c01a0014,0x5c0518558188c070,0xb01062485420a0c0,0x828500a00000d00,0x28200082062210,0x2305050a44002403,0x40000a0800648542,0xa0c02820a04500a] := by decide +kernel
theorem a73 : Q 584 [0x180340000b8,0x4901d2406280c,0x920240340028001d,0x8240c46207210244,0xcf12c0ac0c464d84,0x4924300680300161,0x89062301d8a7f6c2,0xbb446a448256d32] := by decide +kernel
theorem a74 : Q 592 [0xbfc0,0xb800360b03118,0xe020aa200600d00,0x2e000c00000190,0xa58000140000b801,0x76d92154141c0820,0x8a12145145145145,0x745145160a08a2e5,0x94141151808208a0,0xbbc0000a08002] := by decide +kernel
theorem a75 : Q 600 [0x9344c,0xc511b318fa8aa8a2,0xcb692a4cae5948d3,0x1f40c5c000320050,0x15010000164a03,0x2b965206187c4298,0x7c9019229133badd,0xe3075e340ae967d6,0x8815854141502118,0x20410811402b20b,0x311081180505522] := by decide +kernel
theorem a76 : Q 608 [0x2822a2f76,0x68fa9af83ba3b9ab,0xc37850133f041041,0xc0c064a08328269e,0xc06033405505d56,0x6c099bc92c34f801,0x34704cfc00000202,0x15000100002a0baa,0x8028265f20228266,0xe08228265e0a0410,0x418cde64e2b31f79,0x82fb3f993a497317] := by decide +kernel
theorem a77 : Q 616 [0x1bbad3b6798,0xba6d41e09cdbc104,0x1041c08325041160,0xa082282050099382,0x8a2820e0410522c,0x561de6cfa843a3b9,0xb3a895cc141cf244,0x68a00828a6bf2028,0x1041808a28324896,0xbc500414d5e40522,0x820c045060a2a45,0xeecd3f507f357477] := by decide +kernel
theorem a78 : Q 624 [0x91bba50180c49736,0xf110a0dfe6c28410,0xa020600761403800,0x50001501000016,0x4a032b965206ee10] := by decide +kernel
theorem a79 : Q 632 [0xa28a28a28a2c,0x14514500190dfd6c,0x28c20a3400838500,0xedeb1dfc30200906,0x1a0a345010410503,0x1889a082a40602e,0xcc53f0188b312064,0x4402083010541410,0x51805140310a0001,0x582c008305141808] := by decide +kernel
theorem a80 : Q 640 [0x1453a71,0x4514514514504515,0x208b05163a28228,0x273e08228a72e73e,0x8b81161cbad3aef,0xabfa83a8399fc13a,0x6d369b3875071451,0x4514516404514514,0x114514e3c1145145,0x828a28a29c78b811,0x45145045150208b2,0x6045041c2c141387] := by decide +kernel
theorem a81 : Q 648 [0x2c163bd65ce7,0xdcbcefcebdadcefc,0x10703ae61004104e,0xdd5ccebee6013973,0xaf000208a00208a0,0x8a28208b02a28208,0x2280411402283c8a,0x8a0ba0a04100ec7,0x3e0e104c0ec09d3e] := by decide +kernel
theorem a82 : Q 656 [0x1019,0x18a40648b617082,0xe06020e1403879c5,0x145145145145160a,0x8a28a28a28a28a0,0x822a041160228000,0x4042a000050000,0x28200a0c990c4e3b,0xf17629fc0e3c7c80,0x22e0413c70450082,0x8a1406322c04114,0x1c81041070b053b7] := by decide +kernel
theorem a83 : Q 664 [0xd0e00208,0x28f9d2d0ee2a07ae,0x214021580a408a0,0xa3df428020a75f20,0xa0830514100900f5,0xc0000a80400a0024,0x150079e05405,0x5400,0x28000008a08208a0,0xa045808a0f281041] := by decide +kernel
theorem a84 : Q 672 [0x143000150050,0x2c01915729442,0x9fb830a6b2e21e7d,0xee5e7fed6e7fe160,0x7232207002a40001,0x90024b7000000b88,0x645c032b902a0,0x61fba429f7821fe7,0xde280040a2042141] := by decide +kernel
theorem a85 : Q 680 [0x225854,0x82821580828114,0x1422e2440c14efc1,0x88c47fe05160a2a1,0x4142c02831fe0a0b,0x8322e0853e3d7065,0x1c51450450411450,0x4a6086b8281e0eb0,0xf3c1258208381808,0x3840418a222c1450,0x640628916b77901d,0x3cd04fa727041041,0x950301889a082a40,0x602ecd018c831206,0x444000000002a928] := by decide +kernel
theorem a86 : Q 688 [0x804100903a145,0x14414150a9c54048,0x80080c800500005,0x60502080410a0a08,0x208208230b053e70,0x41030a853df00054,0x41700000802c05d] := by decide +kernel
theorem a87 : Q 696 [0x1040c442046,0xa0aa459242a1055,0x8830040842805641,0x2062210230505522,0x5400202105c00,0x2801900c6283c802,0x832208102ac54490,0x14290488590140f8,0x2820844150104022,0x8a0c000641000001,0x22007451414402,0x1060208428a1d14,0xa2a855e28e45145] := by decide +kernel
theorem a88 : Q 704 [0x28a28a28a28,0xb05045145c450012,0x2802c0509f,0xa0450028500a154,0x1411518082811740,0x96490b81083f1028,0x2282b058180e084,0x162160a051450051,0x60a2814502c48542,0xab106008108500a] := by decide +kernel
theorem a89 : Q 712 [0x40041c320,0x348360ae42e4b0a2,0x8a86e28a28a28a08,0x20a041160228002a,0x28a28a0502,0x8140a0814020a178,0x1410011402802080,0x4000000002820248,0x5410a0180148500a] := by decide +kernel
theorem a90 : Q 720 [0x242a1,0x5060041428050a2,0x8a28a28a2c141145,0x145160a28a28a28a,0x28a0822828104580,0x8a0c945001040201,0x1506450410450410,0x4580822022a0082b,0x614608503400ec28,0x76f58f780150050,0x6802814514514,0x5e45428228a28a2c] := by decide +kernel
theorem a91 : Q 728 [0x2021500002800,0x545055005064485,0x420a818020410850,0xa00054002021500,0x28000541755005,0x64490a841562818,0x204214028000321,0x9014300015005000,0x2c0195cb296490a,0x8415628180204214,0x28104106540c062,0x2682082a40602ecd,0x188b3120644720b,0x311081180505522] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22)))))) (A (A (A (A (s a23) (s a24)) (A (s a25) (A (s a26) (s a27)))) (A (A (s a28) (A (s a29) (s a30))) (A (s a31) (A (s a32) (s a33))))) (A (A (A (s a34) (A (s a35) (s a36))) (A (s a37) (A (s a38) (s a39)))) (A (A (s a40) (A (s a41) (s a42))) (A (s a43) (A (s a44) (s a45))))))) (A (A (A (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50)))) (A (A (s a51) (A (s a52) (s a53))) (A (s a54) (A (s a55) (s a56))))) (A (A (A (s a57) (A (s a58) (s a59))) (A (s a60) (A (s a61) (s a62)))) (A (A (s a63) (A (s a64) (s a65))) (A (s a66) (A (s a67) (s a68)))))) (A (A (A (A (s a69) (s a70)) (A (s a71) (A (s a72) (s a73)))) (A (A (s a74) (A (s a75) (s a76))) (A (s a77) (A (s a78) (s a79))))) (A (A (A (s a80) (A (s a81) (s a82))) (A (s a83) (A (s a84) (s a85)))) (A (A (s a86) (A (s a87) (s a88))) (A (s a89) (A (s a90) (s a91))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 736 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x410417,0x4105124194830104,0x10e0820a2481fe03,0xcc061202f92a3110,0x61325f4260c34124,0x1848a28a28a2f22e,0x22f394208a28a2e2,0x28b88bc8228228a2,0x809c100f8bc82482,0x2832ca0af41945b7,0x6e79a79c7935109c,0xbc81dc0df8f26f32,0xf38819cda65a65f4,0x272e269ba659446a,0xd96509c4922819d6,0xd2ad908f646edb6c,0x7489d93b9602fa,0xcb2c057027811d60,0x1fac806f962405f8,0x92404e89271b2e47,0x6371bb003c1c0e9b,0x6052260201f48917,0x6171d22d802f32da,0x4170b16d85509249,0x45a50ab1c0e9749,0x7600783a5d050410,0x749268a288a9264a,0x2362889514a55b16,0x5800fa234d2da34d] := by decide +kernel
theorem a1 : Q 8 [0x249345145,0x1193251446c44a8b,0x18a22b69a4a8d347,0x68d362170b92d854,0x4e0639208b4ac0e5,0xb02fc1d2e92ac082,0xe90d93450c75466,0x4c91b11b1d5112a5,0x29194a8b017f4b25,0x59231d75229228dc,0xa6345c2a581057e1,0x49531a482281dd6c,0x3f074bb2d290523,0xa4ab405b82083941,0x50b1246a59662c75,0x2492140fe08a06f8,0x8140820a924d1474,0xd2da362926057a46,0xc75440975293414e,0xb18a2c09fd1648c7,0x5229915d15d14514,0x5145808228aebb2b,0x15d15dc4b62bb1d3,0x45145163a28228a2,0x820f208a0a01b822,0xc84cc2922c48904b,0x922a249017824823,0xc988928d25224126,0x9249241249041049] := by decide +kernel
theorem a2 : Q 16 [0x34982162,0xd82d0924124a0add,0x8f60e96056ecb604,0x5076141d36172429,0x291228b76c20281e,0x763dccb606f82082,0x820bb8192830104,0x106507280f301041,0x46130180c9658883,0x25d36176511a2e59,0xa4e270bce40e079,0xd8f792db36f6924d,0x11b15514764c91b1,0x5511b1129994a8a2,0x2adc7b5b49523ca4,0x51a0820820ca0b39,0x43019283c8208328,0x2cc0603250790650,0x41af0980c06783cc,0xb57b2d065db1a0e3,0x25071d32ca2356cb,0x284920835d12b6b5,0x6db646ed91bb0381,0xd36c0a44c0419e91,0x234c2dd24db005d6] := by decide +kernel
theorem a3 : Q 24 [0x2493,0x4514524c9451444a,0x8a28b2c6e891e51a,0x6c580b92c322703f,0xc1286c15bb1ed6c0,0xf7da4a08a0e924f7,0x4354e5431d93246c,0x55446c44a6652683,0xbd451156e3dada4a,0x9946ae63aaa45653,0x1b80a96069636254,0xc68250d8f7b60add,0x295a039d69282283,0x94405892342b525b,0x5892085ae0481141,0x44cc4816244dac12,0x11a4927b44924c45,0x2049cc9249049248,0x2282482083482a82,0xca4830180834b05,0x504126d70180cb49,0x3dc97984cf4180c2,0x49064d32511ab65a,0x12492b697231edb6] := by decide +kernel
theorem a4 : Q 32 [0x244ec7b4ae596,0x8facb2af2611756,0xe55acb27de5496de,0x249249599c7bc6e3,0xb043f1b8dd802f86,0x981d824b020944c4,0x36ca6419d8f63606,0xfcd2e46cd2ec2833,0x6174505509c10740,0x8396525d36041041,0xa41a417703010410,0x6507280f30104146,0x130196032505d888,0x325c6cd24b81c2cc,0xac2e050248a8917,0x638196497407038e,0x98117619688d1b24,0x9c48c85db655a5b,0x6c017924d14751b1,0xd524c91b11b1d511,0x2a5291c427115160,0xbe964ab245148a3,0x74cb288d5b2ca124,0x924ac8dd8f791bb6,0xc8e7b6c8ddb6c007] := by decide +kernel
theorem a5 : Q 40 [0x1231208,0x24a081baf9379f40,0x8b4924f6092426e0,0x9c2824d24924ec48,0x208249386596c82d,0xe32c9404924e270b,0x763de16e42ac6ed9,0x6376996511ab2591,0x389256c6a0769723,0x9ed91bb6c913b257,0x2cb059d6582be157,0xa7acab59051f209,0xfe2426e4924924ac,0xabb477b1acec6e38,0xdc6ec00f249074d8,0x5c90a4ebdfa448bb,0x602e045d8f716c48,0xba6376c0a44c2512,0x36985a2822ec11f9,0x96d2558dc2e07617,0x290a4c489c12f17,0x4c2ed824f32d85c0,0xc185581429311228,0xb74c2d176c10f981] := by decide +kernel
theorem a6 : Q 48 [0x12602e162,0xd861613837e09056,0xd8d0add836eb03a5,0xd25181c30389d212,0x2c5b05a1248272cd,0x56ec1af074b06c1,0xa780ec360cf8a01d,0xa42445b2c2c24924,0x1242b703a5d25d82,0xcf01072340a01da6,0x370c2ac0865c4c2e,0xbf9331a09050d8f,0x60e970d29070291c,0x303b4986b7425b6b,0x219750589b4d827,0x63c2b763de8360c,0x3c070d96628c8141,0x7641e641040e88,0x2179f179f16042a0,0x9051c55ca1451451,0x4514517114574517,0x1145c08a28ab3145,0x142fe28a05145514,0x413f145889048b16,0x4d8bcf922938d049,0x2137c082485dc9d8,0x1381241209209049] := by decide +kernel
theorem a7 : Q 56 [0x124822503844e1,0x5ab087d60500dd03,0x842e1204101e70a0,0xa9051e440883c104,0x10415203010414fb,0x59c7d9b8d7060203,0x70414fb59881c18f,0xbad830193badc060,0x294813ff9e24f795,0x2707fc9c4e243ef9,0x37935587bf5a4ec9,0x92db4d921e725375,0xb25b6c8ec93d92ab,0x81924921cf249249,0x2426e49249202f24,0x91b121df26234139,0x121d78092439e492,0x49248649c19c4b6d,0xa4ec4b6d2271383,0x8e4ac48252062209,0x4654924f7892502,0x49241305264270cb,0x4468d92049389d95,0x42ec6ed95696db60,0xbe19688d1b2809c,0x48c85d92db659c92,0x688d8aa88d8ec992,0x362aa23622894cca,0x5448c455b956b63a,0x592a651a91e5228d] := by decide +kernel
theorem a8 : Q 64 [0x2489157a58,0x54e12b92cdb59040,0xa062210230505522,0xd8914fc5a2356cb2,0x849289256db6c545,0x76c8dd91bb6c95a4,0xec734ae5965850e2,0x6f12bac23f596429,0x7c487df124924939,0x9d8d4aec167c6e37,0x6147a44a58f79659,0x5818885060a0aa4,0x40aac1441041a582,0xaaac778180c14382,0xa20a39569570d04,0x42f0d05f6ab10382,0xa834aac4ff137018,0xeb72ae320bee720,0xbed5982bfb480579,0x209de224c6da8a21,0x37c52cc9a9935145,0x11b326b2771f5932,0x512b2cd20abac9ac,0x9a404f4516da2267,0x12fa26a26895d195,0x11279b9335135155,0xb6cd1239aab1039a,0x16f0a7dc7d5669a0,0x47489d8f6b255e58,0x47eb2d9356e593ed,0x57896de25564924a,0xd8f78dc76b8f88dc,0x45fb2ccdc6bec03f] := by decide +kernel
theorem a9 : Q 72 [0x252c2ff095585,0xeeb2585de92c8255,0x2d68311090230505,0x522c49209c818882,0x41049232a492dbc4,0xe249409829321296,0xc7b095c895b0b9d6,0xc4e24f636c0c4460,0x46c1ffdb0d05d262,0x5657624e7a09dd65,0x96271385bfb6db6d,0xb1ab6d92271ef297,0x2c29f596a5ab71ed,0x65965493d9ec5af8,0x9249256b71ef3385,0x9fb14aedb6d829b2,0x12f8d9404e270b1c,0x642e5b658dd92252,0xc7b095c966da4b4a,0x1440c4420460a0aa,0x4582074468d9615f,0xc04e270adc6c19d9,0xb685db66da5b6cb3] := by decide +kernel
theorem a10 : Q 80 [0x1249a2,0x363a8d8ea92648d8,0xea363aa225732934,0x64e91c4271151638,0x38fa592ac9145228,0xd48a362809145ac1,0x924822b24060a936,0x1320ca5400ca6203,0x1f105109996b7123,0xf516cb284e18be2,0x495b646ec1275b69,0x54776db6d89d3123,0x7511ab659427139,0x564a5b6db6c8dd92,0xd92252c12709558e,0x6b25823e96b4240c,0x442830505522d891,0x87cc48c1d446ad96,0x509c4924adb4aa3b,0x96d91bb25b4921ba,0x23622a2362321a92,0x3622a23623894db8,0x8a88d8b3cab59358,0xdcabcb346a351a8d] := by decide +kernel
theorem a11 : Q 88 [0x2ebe0dac0e3c,0x70f01818d683a5d7,0xc90609a409b16b42,0x8cdd203f82082080,0x41041698055041a4,0x126ebf0507904020,0xa2082280f3821504,0x116020de7c1927b0,0x98bd8aa8bd8ec848,0xdfd0dde2aa2f63a8,0x91afa6653e8cfd4f,0x523084e528e64877,0xd124d3294caf522b,0xd1bfa09224143378,0x820524132a21bba8,0xa23502357117b160,0x36f591a120ca4367,0x42491b249a2362a,0xa2363b2648d8aa88,0xd8ea2469e99949a3,0x2f5123684e22adc1,0xd75b4b254ca35228,0xd2491891af920923,0x570891a792082490,0xe793091a39209c89,0x84824130984c93d8,0x4c51497d19fa3648,0x48cdd4511f465ea2,0x2890e7a9ea37144a,0x27d26246a5e9a327] := by decide +kernel
theorem a12 : Q 96 [0x4449,0x3f3048a8079c106f,0x3e0820823c704127,0x4060efc174104360,0xc0c14dc0c180c441,0xd820c2557068e0c,0x44111c2727010bbc,0x94111924938b55c4,0x60edc10410082080,0x45041a5806d04106,0x5975f80c141f58f9,0x8041160208208208,0x32d248301803041a,0x582a820936b80c04,0x1541a69ba3cb493d,0xc641a6720ab099e8,0x30184920c8082883,0x2d374707033d0622,0xa20832832d20e06,0x32c441941070e3e,0x3017660ffc06588,0xf33606444918184a,0x8983af40982d249,0x1d38270b092473e4,0xed0924124104e60a,0xa0aa0828920c0411,0xcb8208289238780c,0x798487de320c941,0x56130d064a0cb092,0x4192904106960ab0,0x31d820a0603072e0,0x820a28a55c80cf41,0xe4154181d3a178cc,0xc9c641bbfce41e55,0x89b80c06240c8087] := by decide +kernel
theorem a13 : Q 104 [0x515d145145868208,0xa2ba2ba2ba2ba2e2,0x2bb0d05d05115d14,0x51458e8a08a28a08,0x3c82282841e08b20,0xa28a28a28a2e228a,0x2e228ae8b8114514,0x80e28a28a28a2905,0xd40622078228a28a,0x28a4071451437902,0x28a28a1b179c1b0d,0x8228a286c5143609,0x2b30450756d6608a,0x17f0756e91ff822d,0x6f6c4c24122c448f,0x7c122c2491f7e242,0x349247ee890491df,0x9311049209209049,0x4824ac48fbd2c09,0xc2ec4e247ce36176,0x387ae30a360ffe07,0xf1f0c81c3038998,0x91f382c589136b04,0x8469249ed1249311,0x481249ec92412492,0x91402493302c448,0x91e7922a2490fba2,0x412477e4c4522490,0x4924f64920920500,0x923df83d7b584d9c,0xc79f0181a49b0607,0x50992536db49b06,0xf9f038902536db1a,0xb84da6c603c50097] := by decide +kernel
theorem a14 : Q 112 [0x126911a22,0xaa446c9241159203,0x51eb8064b102138,0x8289161add81227a,0x5054467c45f04e21,0xf8c133b115d6d061,0x469199345153476a,0x49888e9451d43cf5,0x293486ea28b107d6,0xd132a228a4682082,0x44f04106064e6dc0,0x6111c104181820c0,0xe26db70180c27270,0x380865e623c184aa,0xdb611780aae1a086,0xc92706c37202bd14,0x699487e89a89a437,0x46068aaf266a26a3,0x7dff5b7ed3ea2686,0x3ee3f29a6829d221,0x7909f7ad2b965883,0xeb2cab6d845d3395,0x7935964fbcaa6db7,0x93636f18fdf3d667,0x1ef6295d830fb1bb,0x27f298615698614,0x950120a1b087f607,0x4b82674a56990705,0x23a4a303a493446c,0x55446c93246c5545,0x1d5f34cca5451339,0x56b689946c75548d] := by decide +kernel
theorem a15 : Q 120 [0x490,0x4060b2410182c980,0x301041d82b419482,0x91064a3211bcc089,0x4182d901ce0cc640,0x5b820820820e5091,0xe0b3090e0b208208,0x394c8382fb990705,0xf608309edc541edc,0x741c47ed2d048ff3,0x1048ef2dd71fb8f8,0x8bf63907d0b83907,0x51042c536491a15a,0x92d7bf163a90428b,0xaf830205040a8a02,0x4509b062882148de,0x2c1851c782a11bf0,0xb1246856a4b6b124,0x11ad0b5abbbc0904,0x28054584491a925a,0xf7e2c7524851c383,0x6b40a02805490456,0x480c140329493613,0x20ca545010bc4144] := by decide +kernel
theorem a16 : Q 128 [0x2493dd145,0xc764c91b15511b1,0x1299949b74751445,0x5b8f6b692a651b1d,0x5522a4364d11b0a9,0x264a28a2254514a5,0x65b44a3aaa536185,0x4b0244f185c40727,0x12bf02415b1a3625,0x3e074b86c0e181d2,0x498d88d8aa88d8ec,0x9923622a23622894,0xcca5448c455b956b,0x1ba592a651a91469,0x394c6922a586c4a9,0x8d04ef5a1b1ef6c1,0x33a127d6848f5a4a,0x30a01d94c69212c0,0x911f0b892e4a98d2,0x4127611fe074b969,0x4ad090e0a474940a,0x1d249a23632a236,0x732648d88a88d88e,0x251b29517b1156e5,0x5ac6e964aad46a95,0x1a0820820d20ab81,0x80ca4174104155a2,0x117055ca032905f7,0x48ffc1541a613018,0x88223d6e55c641a6,0x23ccd4e372ce2329] := by decide +kernel
theorem a17 : Q 136 [0x913b2372d0acb,0x2f2872c8dc80789,0xc492bd256c8d351a,0x68ef43b6931b11b0,0x933e29264998a1a8,0xd88950e6a294ad6a,0xda4a9951d552d112,0x325b0a89c4c72412,0x703a4ab625bac0e9,0x74940a01c913b42b,0x2372cb02f201e50e,0x5900f12307c4e249,0x5a1c8d376469a5bd,0x8574574574514514,0x5808228ae8ae8aee,0x25b15d8e9a2ba0a2,0x2ba28a2925c58e8a,0xe822ba28a083c822,0x82852e08b26245db,0x29130944e25fec2,0xd14117625bccb020,0xca0820ca0bba5060,0x30104106505dca03,0x105d051c4c06032,0x505d88832cc6cc6c,0x9249a28ea363a8d9,0x2648d88d8ea88952,0x948e21388a8b0a3f,0x4b2559228c75228d] := by decide +kernel
theorem a18 : Q 144 [0x2698617258615,0x1209050d8e60e970,0x56ec127581d2e928,0xc0e90d93450c5549,0x3246c511b1d44a94,0xa89194ac11f5b4b2,0x54ca8eaa9146c926,0x88d8aa88d8ec9923,0x62aa2363a894cca5,0x448c455b857eb696,0x4a9946a451b249a2,0x362aa728d8ec9923,0x62aa2363a894cca5,0x448c455b856eb696,0x4a9946a451b249a2,0x362aa2363b2648d8,0xaa88d8ea25332951,0x231156e6dada592a,0x651a91e5228d924f,0x7446c55446c764c9,0x1b15511b1d44a665,0x2a24622adc2af5b4,0xb254ca35228d924f,0x7446c55446c764c9,0x1b15511b1d44a665,0x2a24622adcab5b4b,0x254ca363aaa451b2,0x49a2362aa2363b26,0x48d8aa88d8ea2533,0x2951231156e6dada,0x592a651b1d55228d] := by decide +kernel
theorem a19 : Q 152 [0x90d934515511b1d9,0x3246c511b1d44a94,0xa89188acdb58dd2c,0x9532a3aaa451b213,0x1450c764248dea2a,0xa2f62247ce999ea9,0xeac652894493294b,0xd8eaa9144c448b92,0xc3227135c13bd686,0xc33c15bb1ed6da4a,0x30a01924f7451431,0x193246c45446c44a,0x8a228dc7b5b4951a,0x8d88a28d48a34cbe,0xb44d44d44368faee,0xee6a26a3e9efda7d,0x44d59defe534d274,0xc4a8b65a1389c7b4,0xb651dc99d91bb259,0x22763da570cd6596,0x5bd6adc7b5965952,0x4f7892492566706b,0xf6295d834fb1bb49,0x27ba2362a8d8a3b2,0x648d8aa362362253,0x329514455b835eb0,0x67f49523cc55228d] := by decide +kernel
theorem a20 : Q 160 [0x130,0x9c482458b2248ce0,0x9171211a4923a744,0x82493fc988e24639,0x9248e7c924126927,0x6a0904904824a586,0x17658614120a181c,0x35bb139f6074bb13,0x7c607244ecb135d3,0x396263ae72c4af58,0x8be8d796d5105f13,0x8d6493dc9249277a,0xd75b858fb697041f,0x5b81ffa5c0c7c14d,0x86ca0271389ce30c,0x855b2c6eda65945b,0x2ca1389256cb6d2e,0xdb6db244ec7b4ae5,0x9625bacb40d5b894,0xeb2c881f952474f8,0x9249256b72af338f,0x78dc76c6ed817fa4,0xc36162d82c2c2412,0xad82b763d83a5d2,0x51a0386c0f70763b,0xa0cd85d14154271,0x37c5c81072525d36] := by decide +kernel
theorem a21 : Q 168 [0x168005a15c80019,0x5a151400006406,0xc5405a2eb4322dd8,0x5c71ba6d31b86172,0xcb0c2a25138a4e09,0x5056ec2f7581d2e,0x92856ec51f581d2e,0x928c0e924d0d46c5,0x5446c764c91b1551,0x1b1d44945d332951,0x231156e287ada592,0xa651a9146c927ba2,0x362a68ed446c24cf,0x8ec992362aa2363a,0x894cca4dd0ba8918,0x8ab72ad6d2c95328,0xd8eaa9146c92688d,0x8aa88d8ec992362a,0xa2363a894cca5448,0xc455b85deb6964a9,0x946c75548a366986,0x17258615244e1f78,0x241430382b76283a,0xc0e97494607486c9,0xa2862aa2363a696e,0x4c91b1446c7512a5,0x2a24652b0b9d6d2c,0x9532a3aaa451aa28,0x8216258d491a15a9,0x2da8b1d49046b4b6,0xa281d7830205040a] := by decide +kernel
theorem a22 : Q 176 [0x2482,0x83a28a0ab9115905,0x8a011449b4c6e1,0x5490508a8e851b0a,0x35ab6d251573b34f,0x6261248b96861285,0x89249888ab90486,0xd224914121b24914,0x1253f249002a1501,0x5000808542a15000,0x2821901b0c8567a,0xa2006c322720802,0x8320000b42a02a06,0x400b4322d000a832,0x36014fc0150645b,0xa1d28646c76d2400,0xe813223311b14900,0x8064da63705240,0x114dc21b0d6e92ad,0xb4976261248cb430,0x940024a5e4c44946,0x924c481248249249] := by decide +kernel
theorem a23 : Q 184 [0xa28a2814,0x5145140a28a2a04c,0x141e40ad31450450,0x295dc50295bd2256,0x596856c5224e1bf2,0xcb2d8a571389257b,0xb92437b6d2ec75bb,0x438dd68a28a28145,0x140a05028a28a0e5,0xe8a0f2052b38a081,0x40a28a28a2e75a04,0x5571145145645141,0x141c451451450502,0x2957c5171074b682,0x2db88ef607914514,0x5145028a28145028,0xa4a141e40afb1451,0x41140a5571410281,0x5f600a58540055f0,0x13806c2a03600b4,0x140b406c321f62c,0xc9445a002ab8a23,0x2402a78a49248a28,0xa28b88a28b9022aa,0x28a28ac8a2822838,0x8a28a28a0a0452a7,0xed6ec0f22800002d,0xa8190000b42a2d0,0x2800321f603ec542,0xd168b40bb438dd8e] := by decide +kernel
theorem a24 : Q 192 [0x1681281680050,0x186f0401432,0x15000000808544b0,0xd0c8019000a002cb,0x8028200ac8320000,0xb400ada3b03205c7,0x3200a0000b7e00,0xab60c8171d2ec000,0x150a80040400a854,0x5005b68063141,0xc866d1d8642a2f2,0xca00a0c80000084,0x1280318249005,0x84000002d0,0x1a605a05405a00b4,0x12480292000a800b,0x6e002702d7969cb3,0xe06ac0059700500b,0x1f68ec0cdbb2052c,0x3922db40057f1492,0x4924900000000000,0x5406980c8250063,0x15fc0149040149] := by decide +kernel
theorem a25 : Q 200 [0xd30a82f7,0x8009c03605a25003,0x600a032036190017,0x9c524321a62c0c99,0x402bb8b032492400,0xc85432140c800,0x32150151400190a8,0x640b0321a6015bc5,0x8bd46ae500000210,0xb000000d802,0x9200542a150a8540,0x1010a8542a150001,0x406406c321517905,0x10c80d8642a2f20c,0xa02a28322aaaaada,0x3b55954d45556d65,0x954d6590db2af28b,0x368ef194d3400000,0x1501a6002e,0xf800bae2e5e92080,0x28005a02b68063ce,0xb400b4322d000a02,0xa1a6016dc0150b45,0xb68ec322d171c6cb,0x430c8171db0005a0,0xa5800b8e0069,0x81ab0280a81e803d,0x173c5cbd241005] := by decide +kernel
theorem a26 : Q 208 [0xa8,0x1280a80050000001,0x100c1e00a0000c6,0x630011418cc77,0x4700c6630002018c,0xc6018c002d200045,0xc0e2ba28a2c921,0x3145ec5cc467b2f9,0xf1451731544a8a22,0xb98aa24994ae490d,0xa5ea35320000000c,0x6e0000001501a602,0xa05040b412481680,0x292000150018bc00,0x4e062730f985c00d,0x800c1e0181c50036,0xa8ec0b550297fc91,0x6da092402bf8a492,0x48a282c5028a28a2,0x8145145405045029,0x7bc5141529141e40,0xad3140a28a28a28a,0x2a82f228a28a2822,0x83c8aa8a28a28305,0x14180f2297dd2079,0x1591451451451455,0x115515914514515,0xd045079145154645,0x141808a5e7481745] := by decide +kernel
theorem a27 : Q 216 [0x10800000,0x5800000058f14900,0x168545a15032005,0xa191686401405406,0xc320b1e018c54191,0x68b8e94322d171c6,0xecaaaaab6aacaa6a,0x2aab6b2caa6a2c96,0x3d95754fca2cdb8c,0xa69a000aaa000638,0x8542a150000280a,0x85551d864199c321,0x5179071465600028,0x200a0c8000016000,0x1900320197c94,0x18bc00657005028,0xc9e2c044615015,0xa800010101501b0,0x18d5140542a191e,0x86418d5ba38bc828,0x801b005641005064,0x2a005551d80040,0x4054191c00631400,0xd39e8205be84c2a0,0xc62f20f200a0c800,0x5400d800c8e00,0x6407ddf3d0001,0x8fc014000362c05d] := by decide +kernel
theorem a28 : Q 224 [0xc0d,0xbe08540c0dae0918,0x1d8988d0749b605d,0x936db00d83452c2a,0x1b1d800d9e005006,0xc06c06c06cd10833,0xb8b08342a0362d01,0xbf426190fb1718b3,0x465600062716005a,0xf15240d8e0d00360,0x35f8032108558b0,0x34680d8003600aab,0x60d34030f8b802d3,0x8bb60d9a6b73579b,0x9a9cd84d84d0d86,0xc3669a7e134bc269,0xa3c361b84c6e6178,0x1fb0c259f8618610,0x6870000000a09436,0x1300376800b2e280,0x1b0d801b000a0015,0xf7003078a9200000,0x33f81281ab0002c,0xb920033b80001401,0x4100030380000042,0x64580016800,0x36066dc0058f2452,0x451451453378a28a,0x4e0708e2aa2c0c51,0x457d8a28228388aa,0x8a28a297fc127d07,0x9143628a587049a4,0x1c450d92483c8b5b] := by decide +kernel
theorem a29 : Q 232 [0x3578000,0x5040005a001513,0x5b00001b01500360,0x24001900000d000,0x2820000000b0210,0x15000000524,0x161272f00054000,0x9373e06cf35f9a9c,0xd5800e4e00a0320,0x5337922d0018bc52,0x4038f8a49c5c9240,0xe1e02a05200240,0x150000680001410,0x4200001c1,0xc001901b62c00001,0xb60006ff14127160,0x6f701500037780,0x4b6c000024034000,0xa080012482f11f0,0x9059b9c9c4ad0c25,0xa1124c149c23931,0x1489149245249149] := by decide +kernel
theorem a30 : Q 240 [0x5400a81,0x280280003b780000,0x7670051417400150,0xa80a8004042a150a,0x8000318a03203619,0xa8bc828801b0a81,0x790401419000a80a,0x8540020202a150a8,0xa00d58063545e,0x410c8b7d0986418d,0x5ba38bc828802832,0xb40b42a06400,0xc8b42a00a000c80,0xd802a02d170645a2,0xe3a5d80002a15000,0x31c0400a854000c6,0x280a8540b6d0a814,0x10c8b67a0ca15028,0x325201d7c05403ab,0x800e9e0024000054,0x48068000028200,0x2a0005806c7000,0xa48001d1c002e,0x24e7e000000c80a8,0x4e23f0a589434c0,0xa02a0362d070f,0xc839b8b84724f68,0xcac0005240149249] := by decide +kernel
theorem a31 : Q 248 [0x215042a000085,0x4400820c40c06020,0x8228a080000a8079,0xf00000001900f5e0,0xb956c002c05d000,0x15b40c7a740f2e0,0x66d005000078f00,0x5405b68ec0b45c68,0x640b8e376d893d3e,0x98dcb490508f0e2a,0xc2e5b6928bb1d25c,0x2e00042d085a0a47,0x48148ac0820c3bf,0xc4a2481e503cf800,0x360f2e000d810100,0x36006c360191c581,0x82006e500361b3bb,0x818b1410d805c714,0x1005043720029615,0x1e3c007873bf80,0xd86ceee1501b0d80,0x2d00502d01b0c87d,0x8b034da22d0018fc,0x54d805bf15365472,0x9b80c80032043410,0xa8642a2516864321,0x9179051003200140,0x687005040159064] := by decide +kernel
theorem a32 : Q 256 [0x5a,0x2c000f2e001ab0,0x6c0a00f406403f,0x3800fae2e5e81401,0x6027df007a15007a,0x1901401b34eee190,0x6e51280280a80d,0x8647a2e3111680d8,0x1e8b05a3d17d46a4,0xcb34b36b36b26a21,0xb34fcb6b36b26a36,0x86eda7d46db4278c,0xa69a00542a000150,0x63808542a0001506,0x3140542a191ec341,0x440d585418c56410,0xa82e78a0c4622633,0x198cc663319f5cc6,0x8ba633198cc6b3ad,0xa2e98cc6a9f3d175,0x5adeaddd0bbaabe4,0x5405400202150a8,0x542a2d128642a2f2,0xa21500002800014,0x10050640003db816,0x802d025005000001,0xf1c0005005809efe,0x487b780cd145055c,0x88cc82814114182c] := by decide +kernel
theorem a33 : Q 264 [0xb42,0xa2d0a819d6801686,0x45a1900501906ef0,0xc80d802a0c8b45c7,0x4a19168b8e976555,0x555b5565535468aa,0xadacb2a9acb27f76,0x55e5166dc6534d55,0x5555b55655351555,0xb5965535965b6cab,0xca2cdb8ca69a0b3d,0xb927a7c4e349c4e2,0x7120b373920b2416,0xbc0bc4c2492eb24,0x925d7e924bac925d,0x7e924bafdbe392eb,0x249240005a151685,0x40ceb400b4322d0c,0x80280c836b86406c,0x150645a2e38d943,0x22d171c6cb43d955,0x5556d55954d51a2a,0xab6b2caa6b2c9fbd,0x9579459b71968669,0xa000aaa001010155,0x41e7c00280155476,0x6ac0545e41c40b4,0x318a0e200a0c8aa,0xaa8ed5b556553515,0x55b596553516436c,0xaa3be5166dc6534d] := by decide +kernel
theorem a34 : Q 272 [0x34c2a310e0000,0x9c2962501b000028,0x1680d864197c5c23,0x9288b40065714900,0x5249240005a15015,0x168ceb400b4322d0,0x2d0280a832f8071f,0xc9e2a16da3b16e,0x874a2d640b8eda49,0x33ad4e4d524511b1,0x1b3951250e2e8d87,0xb511bb652c52c979,0xe447ce3a67e4de65,0xe4fbe7bfc7937997,0x9a7934e5f288cda1,0xe32e32ca000a8542,0xa001010a80a85400,0x5005200a08641c3,0xc321517905100506,0x4555555b55655351,0x555b5965535964e0,0xecabca2cdb8ca69a,0x2d0a8b42a0640,0xb4322d0c80280a8,0x6d8641bfc0150645,0xa2e3a50c8b45c71b,0xb2aaaaadaab2a9a8,0xaaadacb2a9acb27f,0xf655e5166dc6534d] := by decide +kernel
theorem a35 : Q 280 [0x150a85,0x400a8004042aa8ec,0x2a2d128642a2fa19,0xaaa003b780a8a00,0x50401419000000,0x28200b4015,0x1280f00069854008,0x70013806c4a3560,0x3b380280a80d864,0x34c540b9288b4002,0x920177c52492400a,0x85405400a8808542,0xa15000063140542a,0x190d39e828801502,0x820175c506414514,0x515dc70a08a28a2e,0x228bc8bce1411451,0x70a08a0a04506548,0xf0511790700002c,0xc4380100e,0x32034c0172f40a0,0xb01118642a19000,0xc810d042a250cda,0x3b0c8643229a1900,0xf8e19b400c8a0039,0x38028200ac832000,0x580000003a3802,0xa000b4014016127b] := by decide +kernel
theorem a36 : Q 288 [0x1240a45404,0x1054917ab69106fa,0x24923503cc589049,0x25446824cc812492,0x492713a920ba4c44,0x993124e2490a8540,0x542a000202150a8b,0x44a190a8bc8442a0,0x50000a8a08028,0x320642a032006400,0xa054321512864322,0xfa1100320014001b,0x580322f292002a,0x15542a1554760010,0x10a8542a15000140,0x641d5c3215179051,0xc84178642a2f20e,0x28cac01419155555,0x4776aacaa6a2aab6,0xb2caa6b2ca09d957,0x94656cdb8ca69a00,0x2d0ada2d0ada3b0,0x33ad002d0c8b4320,0xa0320e9e1901b00,0x5419168b8e94322d,0x171c6cb43d955555,0x6d5476caa6a8d155,0x5b596553596503ec,0xabca2cdb8cb4334d] := by decide +kernel
theorem a37 : Q 296 [0x27024938088d,0x52f3f90249433924,0x824924905140e275,0x2642492712492020,0x5680dcd08f731524,0x8148a80020a810af,0x908bdc90bfa25123,0x5244824107004dcc,0x142ba045a492d304,0x9283f04e14124927,0x624969824c249927,0xb152628a292ca5c6,0x49b9a8a289525a6b,0xd851289262492f54,0x922a4c5ec5144621,0x3e12847511514451,0x283f5eda3b8bd662,0x37144a24988d46a3,0x51381249c0446a99,0x24941f824924924,0x94893313a9321389,0x2492490410411410,0x5020c94505d06220,0x8208228320a08a85] := by decide +kernel
theorem a38 : Q 304 [0x4,0x8809309426088f42,0xde7fe78969e549c4,0xa27f1389de34d86d,0x56897d292db4da6f,0x64c944793ab64b6d,0x91d92d3255703249,0x249433924924a0fc,0x9249f1924c246251,0xe4ad0c25004a1fc,0x94692132096d924c,0x45224025b6492012,0xdb24924924904824,0xe022341260211249,0x6982412493092419,0x924924514514502,0x8145745145000b88,0xa28a28223028a051,0x50de2f3e28bcf8a0,0xf210041069055041,0x24180c0710550650,0x6905360c06024da4,0xb4e53ec260301849,0x20ca6020820aa082,0x4830180f20a1dc10,0x6505360c050df01c,0x41a551d8309433c9,0x59064bcc264a0cb0,0x924192c241321380,0x975f255e7d40a924,0xb4c124a19c138544,0x924b6e1301249d89] := by decide +kernel
theorem a39 : Q 312 [0x104,0x102805500ca8180c,0x40041008b983010,0x5048148c00104109,0xb0a0662f5688b751,0x240f29120920bc04,0x46824c0422492db0,0x482413b424906424,0x9240c1a608540c03,0x609189d896983894,0x57eda2341d26d817,0x64db6c4e2515e092,0xb453e022354c812,0x4a27c1209249989d,0x4984e249c4924920,0xbc482e060920b453,0x9311a09332049276,0x84e26f7e482ec84e,0x249c4e2649203119,0x110d10dd1031488,0xd062208564f426c4,0x5014da0623244682,0xbb30324921b0d90,0xdd11b1446c467b0d,0x50a55a861aa186e4,0xda88a88d88e4b1b9,0x572548d46a351a8d] := by decide +kernel
theorem a40 : Q 320 [0x24,0x915f498a219c4623,0x9e128df511514451,0x289f4cc46e289449,0x312f52f4d09a3500,0x296150d8ec008e70,0x280360044d00586,0x221501b1680dfa13,0xc87d8b8c4590001,0x60084f152575f973,0x8dff1881b1a5595,0xd7c98065204d8b9a,0x1508e978e4904044,0xcab88c9375f40c46,0x2f6000c0502111f0,0x2b20b79f924451a5,0x185135134268d28d,0x7467a26a26a3ea21,0xcda7d46566c30cb4,0x334d09c80188d79a,0x446c099115524022,0xa04541022a0c926d,0x31a16467e9201ad4,0x8c7035ab01adcb04,0xcec8bfda4bb6caaa,0xaab6aacaa6a2aab6,0xb2caa6b2ca1fd957,0x94656cdb8cb4334d] := by decide +kernel
theorem a41 : Q 328 [0x820834920c06,0xc1c41541941a41,0x48783018082a834c,0xb4948bc641a6720e,0x28c26030184920ca,0x612012417802520f,0x8a705024944fc169,0x24b4c138526124ed,0x98492482232400a,0x854363b000020202,0x20360017d0436151,0x486406fd098642a2,0xf2086d900043b8a0,0x802832243c241f14,0xe0a6e9d4021b09b0,0x606082a0b5370324,0xa6db61378589b4de,0xc85799972676088f,0x5041041028051fe0,0x194106907e608329,0x40041060a111e01,0x451414378208324,0x101001044a5892ab,0xafa064aa2064a3e6,0x2416492426288a88,0x672594b8c9373514,0x512a4b4d5b3d4ccf,0x5632545128926249,0x2f5122227004a47b,0xa409415249477827,0xa8944924ca49d89] := by decide +kernel
theorem a42 : Q 336 [0x208208,0x2967041050301064,0xa282e820822c1410,0x4542820a40a47400,0x104109b0a0662f42,0x8a24fd44903ca000,0x42d085a0a470592c,0x94f40a45240820c4,0x9bc4a2481e502084,0xaf826255f4c2a492,0x9e0a5928f0004105,0x409070845ee492fd,0x1245251235249259,0x28e8148a04105491,0x7ba28927d1251246,0xa0794927e937b982,0x92f493ea044d9a09,0x2a64085494db6c26,0xc26d18e8b744cb9e,0x25573b05d89bd3b4,0x2fe9dea837c63a47,0xc1041028008a0154,0x32820e29f4060a0,0xe23e601045041041] := by decide +kernel
theorem a43 : Q 344 [0x20820,0x820822805100ca08,0x2882818083291417,0x4004104104500847,0xbc041150a0820820,0xd20a208248301948,0x388288328348295f,0x603290710550699,0x6928ef86834c9798,0x4c064a088e124ea0,0x88e532927120924e,0x2024cc8108924a3,0xbc120924904984e2,0x75241766249c4924,0xa44ac91b72d0bac9,0x4b7e4a7ac91cb2c4,0xa2bf1389257b8dda,0x1d2ed0ed0cb43da1,0x4816967c94759239,0x65817900f1a8679d,0x697b0e05a29f02f0,0x2c16b1bb619cbb0c,0xf619cb787d81060a,0x154032a06030100,0x1040213601141041,0xa82150000200602,0x8296f0410503018,0x8208a28296f4b38,0x903a028df173485] := by decide +kernel
theorem a44 : Q 352 [0x4104114105b,0x6082137e08145008,0x20e045581888a0a6,0x1d64db820822829a,0x704114514514f62b,0xa2a6bc5770a08a28,0xa2e21b17114361bb,0xa38a1bc28228bc8a,0x2317914360cec114,0x1372cc14454c3828,0xe598288a9a7073ae,0xbaea67dd35d45d75,0xd0ddd1c366ba8bbc,0x86d17da2e9ab3453,0x2e89a082082082a4,0x4417602e820820a4,0x418882ec05d04192,0x58882ec4419931f2,0x50530f0146a351a8,0x504104114104115d,0x41041164ec19031,0x4174188820820ca4,0x5808a0e20a6c9160,0x324060305e418082,0x833b912fe0ca649,0x22f414483240e414,0x514515d15d145828,0x228a28aeba28b050,0x45318ae8ae8a2e20,0x8208b0d069072cc1,0x1418000a8542a001,0x10a80a854000500,0x2f20e21909770c,0x8545e41c51005064] := by decide +kernel
theorem a45 : Q 360 [0x10032,0x4064527810320568,0x10a88a2f89192032,0x989446824a87e496,0x49803b20212a4708,0x28ff13028dc6517e,0x5923a6d29936c942,0xf9281f6d26c28bb6,0x585ca289c5b5a87c,0x546e94ad29505d83,0x7b285f6041041041,0x5480c4417410415,0x7829105980a20ba,0xc820c92c06220bb3,0x281e031104368df7,0xd288a3512dc46220,0x8208a084ef820820,0x500820a7ff022a04,0x50535f164fbc0418,0x88a0a7bc10410410,0x5104150d80820820,0xa4418082ea208324,0xb018882ea25b9939,0xf0188827b4740e94,0x46228a79c009df00,0x6c00202006c00d8,0x1b0050400d86c04,0xdf8a086e07747003,0x6ca75c059821b818,0x1249264a28939f24,0xd936da71e2c986e2,0x91f61b49b55a8a29,0xb249b754ac9a498f] := by decide +kernel
theorem a46 : Q 368 [0x410410450555e08,0x208208a0e2082082,0xaa754f8a0c901062,0x22838a9bc1045071,0x70388a28a28a28a,0x28a28a28a2f228ae,0x8a28aa5f06d628a2,0x8a0820822a99c549,0x52ea8fca8759653f,0xacb2d8b41bcb3ade,0x4fbcb4ed4ef969da,0x9bd4cf9661bbefed,0x837ab66ed967b285,0xc5145145c4514577,0xa08a28a288c5e45,0xc79c2822aa28aa5f,0x14511833b045171c,0x4b62838360ea41e5,0x1141c0016800002d,0x296028fc0b80,0x5406400c8014af89,0x1141e00003215000,0x808542a150ac6,0x4d0005401400a370,0x5040819160005cc,0xac1b9a8bf407289,0xc124982032032611,0xc10a802e68080dce,0x444194a80936b924] := by decide +kernel
theorem a47 : Q 376 [0x402082282,0x165e00215041a414,0xd80282b270414536,0x8208a088c106032,0x9141141c41241044,0x60e00ec8084ac7c2,0x25b7898162e16587,0xa6f2c0a281da5326,0xc967b24dbedb5c28,0xa28a28a28a28a28a,0x28a08a2f228bc8a2,0x8a1b067608a08208,0xaa9714514515d145,0x745171170a08a28a,0x28a2ba28aaef1451,0x45145145155aeac7,0x1410411551e28a28,0xa28a2bb850451451,0x71c45179c28228a2,0x8a2ac1f157f82abf,0x45070228395ee08,0xb88395df26176d96,0xc2e573a8acf55b83,0x6bdeb5a520a374a5,0x4d94fe0ec1bc0838,0x514556f8a28aad71,0x455678a08a286c50,0xd8a2f2288f99d8a0,0x8a288c372b1419da,0x9dc1154be2e388a0,0xcec15538a0cec117,0x10544f6b1558e082,0xabf55ba151294ed4,0x14360aa459dced4e,0xe0dae6f419da0553,0xfa3ec180cee76a1f] := by decide +kernel
theorem a48 : Q 384 [0x5aba000cb4,0xf934994df96c0400,0x373c81054cf0181,0x82a820820e060316,0x8e0ba0aa086c1818,0x6efbe0c0f36c10dc,0x64159f838aa08313,0x7018882239a03250,0x43703befcd11cb38,0x8c59b82082a82a82,0xa06031104154154,0x1069920301055055,0x8cc66320baadd1c1,0x75184b6e030111c5,0x1b6a2311002a0055,0x51d8004040540555,0xcef8000a0814b9e8,0x205ac8ec2a0c60f3,0x481137e23b000000,0x2a02a02a0010000,0x8080b1700100514,0x5145145145770a08,0xac8a28ae98ee8e28,0xbc98c5c2838ba28a,0x28ab2706f3e08a73,0x70388ae83961e08,0xbc83810082082282,0xa208540042a0a6c,0x55cc1903141760,0x2282282a5f049041] := by decide +kernel
theorem a49 : Q 392 [0x185ce0390109c238,0x215c29789030373d,0x7bfc81cb4da2d1f4,0xa76ca87db6c178e0,0xe4042576e105d3e2,0x665df8cb6fd94da5,0x336c94ffb24e7edb,0xf9e0723b684aebc,0x1d1007e7899b45a3,0xe94c9b6cb3d9273f,0x6d24c23c55b63b26,0x25dbc512ebe23158,0xcb6f3be936a288d8,0x892a92db50c6db23,0xb4ccc47c45924944,0xac7c955938b4948e,0x9b771f4e3a351ab1,0x600a580036174e00,0x27001b00360002e0,0x296486f11f7df019,0x1b02b6b9f5cb935,0xb6d80a3f243771f0,0x492171e000000140,0x2a1b1d801bb400a,0x3741bb8f801b0001,0x400836150162e2ac,0x98ab0c0e4042570e,0x85705bfe26051be,0x1415b3a9b459fc93,0x6587ecb6b58b982b,0x775b7fcf44daac10,0xa840369b01b4da6d,0xd85b3a6e23734d,0xc8193295a7939564,0xa6c99da6d4eea2f4,0xde55924cef18eb5f] := by decide +kernel
theorem a50 : Q 400 [0x104062322f9,0xe4901808201f9c92,0x220ca64501949380,0xf924b2494b8ae4c7,0x726897bf14522b32,0x6cdd1d2a956a1903,0x6700e99987792b29,0x36a28a194acb655e,0x4949ebd5ea504064,0x64bbb821581902d,0x6810ac1415b3c88c,0x924481bcfc920288,0x2a828820828180c4,0x4174154154154115,0xa1582cc641441057,0xaf22f3e028c44176,0x2d5e03290555f144,0x57b1188c1018bd78,0x810333760400c95,0x69f2032480c553c8,0x4c924b104a25e7a8,0x8015e81908446ad3,0xd288954fa8923524,0x91a8080005379020,0xaa5e6181d90b9af1,0xfe7000b77041547c] := by decide +kernel
theorem a51 : Q 408 [0x442a1b1d800000,0x4042a036adf7c2a1,0x50c80db38070c844,0x1c550000057d8223,0x5978a086c081b,0x1202010411410c0f,0x42a0854021506d6,0x1162d9e03010419,0x514159382082082,0x820838180c60382,0xe820aa0c0c181e81,0x8301071541061301,0x8882239a03250447,0x395cd11cb388c5f,0xfc06440c94b042a2,0x645ad021510100d,0xae49244a48240603,0x252c10a802e68080,0xc868373524911065,0x2a024dae49208cc8,0x6c4a234182332446,0xc897ce0c0056810a,0x88b77901cac79223,0x24c0002b00afdc14,0xbefcabf241d00324,0x360322f7c081902b,0x40c9445b7c80ca64,0x511a092ab7924b24] := by decide +kernel
theorem a52 : Q 416 [0xc80032043,0x410a8542a1516864,0x32198682a8002a00,0xa005c780282040c8,0xb00000015002a02a,0x80061b80080185,0xe00a2821b0000a80,0xa8540020202a150a,0x8000a080b7f00c6a,0x8bc821916b23b0c8,0x31ab747179069020,0x901041828211042a,0x10a806d60022896,0xb80c041064041040,0x208208a084410a80,0x854115800820832,0x820c613c0418c071,0x417602282282adf0,0x490410402a820ca0,0x8301928a08055041,0x60f820c60b8a0021,0x50776002b7704114,0x1045055ae0e04160,0xf8000aed60adbe5c,0xf4b9e567920dac10,0x820a2082c170410,0x41041144f9c0418c,0x714111820c04504,0x460822827b049041] := by decide +kernel
theorem a53 : Q 424 [0xb20aa08288,0x20a86c0622082a82,0xa82a82aa46d1d82c,0xc64166226820c92c,0x60332efe0301573,0xa51148c888288208,0x28a05180820820a0,0x6020baa820b05e45,0xf3c05188833e7018,0xc5115222000aaa0,0x101015558be02a0,0x28202aa8ec062b,0x80a8bc8388168063,0x71a4089df120000,0xb40000b40029602e,0x9c014b02e0032032,0x313c00c47c48000,0x8480190a80190a80,0xa0543200642a00a0,0x2a036190ca64d0c8,0xb406c06452432194,0xcdc7d3ae19152aaa,0xaadacb2a9a8aaab2,0xcb2af2ada1b655b8,0xfa75d566d1de30f2,0x680150a80005418e,0x2150a80a8015063,0x1410a85432199c82,0x880b9f0a8318a085,0x4295e088c44c6633,0x198cc66362398d17,0x4c6633198efbe8d6,0xd174c6635587e8ba,0xad6d72ee88ee3eb3] := by decide +kernel
theorem a54 : Q 432 [0x1a40b0b16,0xcb0b09249241242b,0x703a5d25d995f903,0x91b80a361703a637,0x6c0a44c2513994fb,0xb70a08bb327f6d9,0x92f249a288a8a499,0x23628a2254a56314,0x5991fa688d351a68,0x642a000190028605,0x42a150a864328d0a,0x8002a00a000d802e,0x194191502010410,0x41141088215042a0,0x85410a822b001041,0x8bf78083190e282e,0x820c5f7c041948a0,0x88c1141583824820,0x83282a820820e060,0x325079058fe0aa0c,0xaab17c1976ec161b,0xc6419410631de031,0x8de088e680c941c6,0x557fcd13ffb592c9,0x70c0ec8084e4c10a,0xe0c57c4c0c2f1815,0xfbe40e9b4633e94c,0xdb2bdf649f7db200,0xa500185f5b0be302,0x910983f11b125178,0xe4abbe24bd4a2292] := by decide +kernel
theorem a55 : Q 440 [0x3298d1854b02d27,0xc2e68792a6349049,0xd998f81d2e5a52b4,0x6978291d25c051b2,0x810b1246a496bdf8,0xb1d492159de0dad0,0x2901425249a28a9a,0x3b511b24cd274a28,0xea683a949ad1f514,0x59a2eb689948d351,0xa68ae8ae8a28a28a,0x2c04114574574577,0x12d8aec74d15d051,0x15d14515a1e2c745,0x74115d145041e411,0x414cbf0459099812,0x2c489683922a2496,0x5ba241259fe4c452,0x24904924f6492092,0x4814124820820aa0,0x828920c0652082cf,0x7041051259df0180,0xf30965bca59064a0,0xab09868325065849,0x20ca69d32ca2356c,0xb284e249272376d2,0xe8ee473db2376db6,0xc913b2572cb339d6,0x599becd7667accc7,0x5964cbfc4b2df124,0x92493afeecec6e57,0x6657e371b802ec8f] := by decide +kernel
theorem a56 : Q 448 [0x45015a37ba4e,0x4e6df35ff6cbf5fd,0xf6cbf2d964d97596,0x59b1f89256cd87db,0x35ff49b6376c6ed9,0xaee913b2cd6f5964,0xee59aceb235e5bd4,0xd5fc492492492b5d,0x6dbb66a7e96dc8eb,0x7239aae2a80c4603,0x3642baa18e0a083a,0x37856495ff353f6b,0x995fb5d16511ab6c,0xa124924ed2ed91bb,0x6db4cb288d596449,0x24924e46ecb68ee4,0x73db646ec0078861,0x725b0a89cd472412,0x70396cd3f5b34dc1,0xd2e92e028da49345,0x15524c91b1446c75,0x12a52a24652b339d,0x6d2c9532972ca34d] := by decide +kernel
theorem a57 : Q 456 [0xc2a4018,0x8c072481052dae15,0x925b7cd6fdae6efe,0x258208a0ba0820a0,0x60a0c04105150504,0x191b8a4785af8dd7,0xdac66fcbfbc06406,0x491192480820c51b,0x45a74d9725b9eb54,0xcd75a820820a2818,0x8830104146480c05,0x680bb0152244d8d9,0xa59f6e3b6ff5d4d6,0x679b7f7920a0a890,0x20c8db7592f4a3f5,0xabcd675ab4cc75ab,0x454e830504180c8,0xdc6d7c51bc2cba35,0xcd66a2cc0a9629a3,0xb814b131b5178ac9,0x6d39283f2752596e,0x4dfdd0a81888a811,0x70281052d1bc2b24,0xb1f9b0fb5cd9fc4b] := by decide +kernel
theorem a58 : Q 464 [0x145145,0xda362b70fa15f568,0x3b89efef89041260,0x26e60b87d2001269,0x2492500492498112,0x6920b85c98893494,0x4c921a4c5145ec76,0x426e6a28bd8ea254,0x50c94fa8944932ca,0x525cb2bdf4505d04,0x1050a0828c828323,0x7149f1c1f109e997,0x19ef2fee08a8b703,0x8adbfe84765b3bef,0xef248c9317b1451d,0x91925bfea2aa2f62,0x25336c56c88b2894,0x4932948a6522bdc9,0x69b2c966fb924928,0x9c2dda0db1db6976,0x6f3e5969b2c92cde,0xf249c4a585bb0b76,0x816476c76d96cde7] := by decide +kernel
theorem a59 : Q 472 [0x924f7435454d539,0x46c32648d8a2363a,0x895295123684e22b,0x377d6d2c9532923c,0xae5228d04004500a,0x28a22a28b0251b6,0xf0a714af0b9f35da,0xc697c073e041d30c,0xe401b9b81d2076d,0x94476f5e8b6d5604,0x104104152031105d,0x4104148830105d4,0x4106496031105d99,0xb5f01928223491a8,0xc451145170a2e160,0xa28aa22018d825c7,0x7507505a4e4b8bc,0x1bfb820820a06220,0xc04105480bb019a0,0x32506288d8d9a2bf,0x5c7f89f799ad1f37,0xa3e2a0723203a020,0xac8bc2b42f96ff38,0xdf6b9a2fafef249a,0x23628a18ec99c5e9,0x455446e29c4ea28a,0xd88acb692a34d48a] := by decide +kernel
theorem a60 : Q 480 [0x2cc0a,0x9629827c2ba854b1,0x2534d8ac974b9286,0x72752426e4eb96cb,0x2747ac9659d0f892,0x56cabdb5ba4db1bb,0x6376ce7f489d9673,0xbacb2772cab591af,0x2737ef5399c92712,0x4924ad75b6ec8eb7,0x66a7ec6dc8e72fec,0xb0396481d4e26203,0x6d95706c089b6eda,0x14548542ec2a481c,0x8bdbb25caf9e79a8,0xf81ffb5150301c94,0x75020e8de15925df,0xce4fcf3cd3fda828,0x40b08c8b02c53c2b,0x24bafb5cf3cd37c0,0xf704104140c0602a,0x820a90180cd0180c,0x51486e4fcd15fae4,0x7bdfbccd0779b867] := by decide +kernel
theorem a61 : Q 488 [0x240a052,0x649b2d328a28b22,0xf18dc9773ed76b82,0xdfb5cb2d85cb20b0,0xb84649389050d6e0,0x723b4a35bb6db0a0,0x1d9b785062301992,0x15d828293b7f6c3f,0xac9317e73bed73b,0x5f6a082282e82082,0x8182830507904144,0x514174514199678b,0x1f86278ecfdac0af,0xcd6032032448c926,0x7020c453461f4e8,0xf25d8eb541575a82,0x820a28188830104,0x146480c07680bb01,0x75fa92226e59cd30,0xbbaddd5faea6853c,0xdd41153a0c045041,0x1640614e3a9e2c5e,0x183d1ae6b35820a8,0x15957160ab9050b8,0x2702a29a74fa587d,0xe7cc0e9cdeb54147] := by decide +kernel
theorem a62 : Q 496 [0x693626efe2c25b6b,0x78780b0b1369b04,0x2a96074ba4ba020e,0x9760450763810410,0x4504104104514104,0x107022ac0c94505d,0x59d4e08208a088f0,0x208228a631451451,0x45770a08a28a6315,0xd318a2f22e14564c,0x628a28aeff067608,0xa0e07115d073a7c1,0xc45e41c082083282,0x920c06520ba0820,0xd20a6c180c4410d8,0x20c267a08223a613,0x105d561249a4e2e,0x5348a2ba28a28145,0xe45141e4500e59c1,0x59782f07050ee0eb,0xd60ea000000c801,0x900609c0a5315dfe,0x2ac9c577b8a86f17,0x5bcf9ac104105504,0x124180c05d041941,0x5414d830177bca41,0x5554184c6410795,0x6131105584920bbb,0xe2329c4c84922897,0x5f245e7f0b09f492,0x4025044824ca4ca4,0x980824ca49228049] := by decide +kernel
theorem a63 : Q 504 [0x2141888a85,0xca3ab14f0ac932fe,0x79fed706bf6a2a06,0x4c857541410714f0,0xac932be79bed7069,0xf6b90201816c2322,0xc00a4edf58a78564,0x993f6bb5cf2fc19f,0x274836262d961612,0x49208a5056e074ba,0x4bb3b5e020e97004,0x5076385145145160,0xa08a28a28b050453,0x18a2820822828192,0xe59e5cefd2f27975,0x34d72ea28a2e145c,0x28a28aa220540e59,0xc132383a83a82197,0x25e1e0ea81050314,0x80ed120455917856,0x4bc7f627f627f063,0xf627c540e4620664,0x2baa0a0ac8bc2b4d,0x98ff3c5f6b830fb5] := by decide +kernel
theorem a64 : Q 512 [0x4ac4922a4488,0x29223c4e24125125,0x64c9241240241048,0xa012765965965bb6,0x482f6f449292db5b,0xb397f6db5bb355f6,0xd9a6913b2cb3d9d3,0xb965bb6b2dea7afe,0x589c4928eb7c26b2,0x64b4c9db23a5d9b7,0x91d8ecde7d96070c,0x903a9c4c406d06db,0x361c1136cf57924d,0x11b15511b1d93246,0xc45446c75129994a,0x89188ab7367d6c74,0xb254ca3572ca451b,0x249a2362aa2363b2,0x648d88a88d88a253,0x32951231156e6cfa,0xd8e964a9946a451a,0x28a28a28a8504531,0x8a28bc8a85045145,0x7022828114152a2,0xe5ddd2f4f95961bf,0x35ca4b42a045408b,0x8540a0568de15926,0x67cf47cf3c1b7c4b] := by decide +kernel
theorem a65 : Q 520 [0x93f9c,0x9d9659659a6b2cb7,0xa836d3c3fe271249,0x24a249ef6db4b6ed,0xb1b723bb6912b259,0xfbeb2c9259a6a415,0x620c010210a01491,0x3b255e7ebacb34d6,0x5a068379641b55e1,0xff12abc492492ab7,0xadcabdb20efcf7e3,0xe59aaf66b3ec6ddb,0xb692485252cfbf58,0x235cde8a9ebe9040,0xc153ebc18024e6f0,0x421402857db8ae8a,0x1b17114514542822,0x8ae8bc8a1bc45751,0xa2f20a22bd7c5118,0xa1b14361bc3f8a1b,0x4b314360d22bebc5,0x1419d82282811414,0x913b2cfa759669ac,0x495956b20de589c4,0x924934aadef7ddb3,0x99f2cd57b357f06c,0x37a9ddb7cfe223c4,0x478be5f1a711186c,0x3787f0dacc374be3,0xc4623a717488df6b,0x3a4474b7bc927625,0xf0e48248c897bfa0,0x49a4924926126920,0x13b12db809d896d8,0x22124b4e6449cf77] := by decide +kernel
theorem a66 : Q 528 [0x2596cab44ad,0x9a62a776271302fd,0x85cee105d8ed81c8,0xe030230a01c96c2e,0xc861708f13a06e0a,0x1b6c35bb6da5c280,0x7244a5956b259a62,0xa752490a9d420ab1,0x6008108500a256d,0x3659259f2f89c4e5,0x5a586db41b6db6d8,0xac913a05f96593b9,0x67ebac8d796f53e9,0xf138981392492b5d,0x6ed9cefa5b7680fe,0xc6dc8e4894b52b25,0x9a62a752c854ea90,0x5588300408428056,0x40e070cb405d03a9,0xc4e807c406db36e0,0xdb68038226991d9f,0xfe9225feeb259fde,0x966d8a9dc9028542,0xab106008108500a] := by decide +kernel
theorem a67 : Q 536 [0x9db62606,0xb2cb2c7bc4e83792,0xb6d9fbfb649d936d,0xb6d89cb2ca0ceb2c,0xb417f13895b4db1b,0xb63764894dbcb419,0xd6595691c9579659,0x63556f2ac92564f1,0x3966abc3fe34d5b3,0xa3f2cd57b365f2cd,0x578dd057489d8f6b,0x1cb417d644acb3ad,0xeb966b27de58464e,0x2f1389249d4e3dea,0x69d9d0fb363f6581,0xcb240ea49c4c406d,0x6ed95706cd7fdb36,0x1c11323b6ede5b2c,0xa0aeb2cb1248b04f,0x44ec8ed8f726d8dd,0x9cffb63766bb9296,0x823a5a07eb259562,0xa752c9259fce2a0a,0xab106008108500a,0xc49248b91220a488,0xc9049c4e27120928,0x92b5009041228049] := by decide +kernel
theorem a68 : Q 544 [0x59a17e0a962,0x981772d8929adbc5,0x64c25c944f93a930,0xb724960832820a06,0x4a0c0410515203cc,0x6680c0628a5925f,0x4a6ab857fa89755e,0xbe87bfd25822ed01,0x82e09e370a75b3c2,0x3d11fa879f5f9e27,0x427c9c4c25f13896,0x9e749c1b25b69b4d,0xe0d9308f27d4d86d,0xb787f249249260ee,0x4935b0d924924ba5,0xc9a4e6492da72436,0x1b25127b6dbc3fad,0x7f617031117022ed,0x87db038107624a6,0xb57159288725f0e4,0xea4877c9b9fa1503,0x1115022e507f4814,0x829629e159287fc,0xf7fdae0ebeb9fe4b,0x421d69341ff65962,0x726eb4fdd9307727,0xc64873c9ca393e3c,0x482492a234126640,0x9249249309c4dc7c,0x905d909c49389249] := by decide +kernel
theorem a69 : Q 552 [0x410415203221e082,0xa69c80c04f73657,0xe03014a03107d5e4,0xbee3eb97edeaee3e,0xfc7d5e79ee3e22f0,0x41050208a0830185,0x390ff8b8f868746b,0x9ac25c9264a28a1e,0xf24d93c9c5938a47,0xde4d12ab51453646,0xea52753a3564d287,0x78208a08208288a2,0x8a2822a8282e820a,0x4191b8b87867f90,0xe7dac113c25a9054,0xe40a532af364bf2,0xdfc9d5e7dfed5e10,0xfecf38208a0ba082,0xa060a0820a228a8,0x1e4191b90d786779,0xdfdac10bcd46076,0x42130d7074c10061,0x4f899b4867e94c9b,0x3a7f6cb3d9431f6d,0x16bbbcc969a17ea2,0x529378f64fd6efb,0xbd09fde3c1ffd867] := by decide +kernel
theorem a70 : Q 560 [0x4144105,0x140c04105192028c,0x5680c6be032448c,0x889a5334d4f17f89,0xfeba9b1a73496082,0x83a1f40c44180a9,0x180ed0176028a91,0x23222694cd8cfb6e,0x2ceabc4f9a24f373,0xde28a2ba28a2e87e,0xa08a28a28ae8208,0x22c04115d9811418,0xea25344d3e8c65db,0x7157c9ea892c1041,0x510410410515a0a,0xba2822e05d7e083,0x2370d2f231f229e4,0xeb048f359236e32d,0xb8c393145fe28a2e,0xefb8b7c4633196dc,0x59d26d4511afb8af,0xc4490d92db4db8db,0x662aead914f24944,0xbadc955938b49b8e,0x9b7db4e3a351ab16,0xcb314766d89fb36b,0x3137897b3686ed66,0xd671893b21b0ddae,0xe7757c0db76dadbf,0xedc47edc5b724054,0x924887c5b0f4ba75,0xabcfd75ab511759e,0x790190180a80a881,0x648db7592f4b9f5,0xabcfcf5ab42375ab] := by decide +kernel
theorem a71 : Q 568 [0x410450410,0x5030506020828828,0x505d0410614e2ede,0x1b3e479f6b23ef09,0x6082082818883010,0x5105480bb0145680,0xc06289191134a66e,0x77fd8f7aaf13e689,0xfcdcf7c55c664d14,0x79e28b08f77fd2bc,0x763319c1b4ab4db8,0x1b655b21bebdc526,0xd45122fb09c47659,0xd9fa5d2a4dd748c0,0xd72914b390182832,0x477e031491192404,0x10645aa363a8eb93,0x1c75aa13ba25c80c,0x64924c0c88a68d7,0xea0ce4c6fd6aa39e,0x896008e3864011bf,0x12fb01901b0000,0x57d81680d921bed,0xdf7c32c80ec71496,0xd80dcf27b6052410,0x5220c44180820e87,0xe480c07680e87e02,0x8a9123222694cd35,0xbb6e30edbe839a26,0x7379fe818948a36e,0xa680a92259178d5e,0x4c51f6bb5c25fc4b] := by decide +kernel
theorem a72 : Q 576 [0x244e927e,0x4ae59608fc91f2d1,0xf78e7c69d688bacb,0x291fe2616f892492,0x646eb33b1b8eced7,0xc6eda45e85408a81,0x170a8140ad1bc2b2,0x4e1fa44f9e7824f8,0x968540c445408b81,0x4082968de1592707,0xd017dae15fe25a15,0x6222a045c0a041,0x4b46f0ac990fe807,0xed70adf12d0a8188,0x8a811728ea05020a,0x5a3785649bff401f,0x6ba42f89790a8188,0x8a81170281052c53,0xc2b2641f9fefb5c2,0xafda9fc85408a811,0x70a947502810b14f,0xac937be903e79e1,0x53e25e42a06222a0,0x45c0a052c53c2b24,0xddf9fdfb5d1ffc4b] := by decide +kernel
theorem a73 : Q 584 [0x122734f,0x2372972cd381e59a,0x6b2cb7aa52f89c49,0x24928e33c26aeefb,0x6d91d2ed91d8e474,0xa3d0a948db8a8117,0x405020a5917b764c,0xa1f40df6b858f896,0x4e996c4c46ad9650,0x9c49224fe96da5cb,0x6db6db0a0c4603b4,0x2ff6c0ec494d78f8,0x5f2515e4c0bc9cfb,0x9324f272fe08208a,0x9d06022a04106030,0xa724ef177f0e4e8d,0x73584bc083119340,0x52c53c2b264dfa04,0xfbc7a4bfb0cf8548,0x188c05651d408293,0xb7f6b85649c7f407,0xf6ba4cfb52662460,0xf11ab2c89c4e92f9,0x224ae96d2edb6db6] := by decide +kernel
theorem a74 : Q 592 [0x215206222a04,0x5c8140829645e159,0x2757d047dae17be2,0x5e42a40c445408b9,0x281052c53c2b24e,0x9fa07fb5d2c7c4bc,0x492092482e234126,0x640924924c2713a9,0x20bb213892713895,0x1291df8a2c920414,0xb64ff6ec995fe837,0xef1e16fec33e1418,0x8c0720414b14f0ac,0x93a3e7efed74adf1,0x2c9cb23b6c4e51d7,0x596589244abd6db2,0x326db6d8dda4c945,0x14515dde28a2cb6c,0x92495eff27f7bfdd,0xb4e54f7bf798c5c5,0xaf71fc33e42a0454,0x2e1528eac53c2b24,0xe6fa53f9e7859fb5] := by decide +kernel
theorem a75 : Q 600 [0x41,0x4140c44180820a9,0x17603341fe03145,0x2226e4dcd15fb2ef,0xf1bccd1979b94748,0x95ad59646c32ffd0,0xa265ef933964cc32,0xefcb1389c4c24af7,0x6b75ba1d2dbb43a1,0x841041045041040a,0x1065cc1888a0f20,0xc045141049041045,0xd1b15cb7d16f2e7d,0x463e4b9248b0ee2c,0x80082a4da80a4418,0x8c40a441041808a0,0xc041041141050301,0x64a282e82082283,0x5041150a0829205,0x22a02082a48bd5a2,0x92dfd1251246a079,0x49642a7414283111,0x50285ca5ae857528,0xea05020a5b5c2b24,0xebfa59fb5c2ffc4b] := by decide +kernel
theorem a76 : Q 608 [0x482c7603,0x58e8a2ccfc50623,0x20aa48e832229a15,0xa45feaf353574367,0x573f494534f5b83e,0x801446a1666ea29,0x8d8b2364492360b1,0x448a468a28b88a28,0xb850451451711668,0xe282283a10e08b88,0x38117907528b5ebe,0xee9997d3a8d7cd74,0xdcfc19a382b4cfd1,0x7bb993ea35799bdc,0xff51451451454282,0x28a28bc8a8504507,0x41fc1141408bc82a,0x545cbbba663f2ea3,0x4f35cb73f9242628,0xa4beccbd7b27b264,0xf14515f663ea2254,0x65333d88b28944fa,0x4c98ba5eaf7d0410,0x650703110602083a,0x61f0176033421e03,0x2cd3488fb9375e78,0xafd97ff8de7e8cff,0xdca3cc3e4c9bcc1c,0x572f7798cdf28fe3] := by decide +kernel
theorem a77 : Q 616 [0x5d7e4e3e70f7316,0x6595d7d12ab163a3,0x2085025ef0033b6f,0xf8a01be7e31e6ff2,0x4920b27b09bafa11,0x58bd163a23220305,0x1022f3e0830500c,0x9377041041941a41,0x749d2906020835b0,0x5660ba4cee02fb80,0xce4146130c067a0c,0x94176220d309f613,0x253248693145ec75,0x7b2426f9ea2f63aa,0x4ddd12a246188a86,0x528926594af4948a,0xe52f451451458282,0x28a28b30f1414583,0x36f04560a35c1658,0xdfcd60dcfe4064db,0xe0304064a0893070,0x64060325064d2584,0xc91a722324b24163,0xa28a2cd1e020c960,0x336780c45342b48c,0xfd5e686eea69eae7,0xf3678b020a49162b,0x463cd7f51b7dcff5] := by decide +kernel
theorem a78 : Q 624 [0x101,0x8539db8ae70e8df6,0x5cf1c97730677f3b,0x7f9828144858029b,0x9739112556d4983c,0x26769b703c264ebf,0x18f37f1019203018,0x1906004030a79119,0x2220ca6450194cec,0x9c07c92592492414,0x82c90d575f40c95,0x48bd1606c0408041,0x8280648ce899b628,0x62363321ba26619c,0xbc50d46c374e3d45,0x545165b49526572c,0xa46e88924504a9d3,0x8c2a2499cf804a00,0x928944824ca4ca49,0x14024c9233ece5c9,0x8a219c7646499c3a,0x8aa8bd8894ccf55b,0x222ca25124ca52f5,0x72ca4549ec869310,0xce29213735145ec7,0x512a2864a7d44a24,0x99493da4b96522bd] := by decide +kernel
theorem a79 : Q 632 [0x22,0xc0622e7ee2b9d3a3,0xdd963af25e156045,0x9a0bb02ee0762636,0xbf715933ef251de4,0xb2c91d3924b070ba,0x21502283ce80c170,0x3b128b5f78ac99f3,0x9339f259648e7c92,0x5820820a0602082a,0x405d80cd0bf80c51,0x4889bb9f370bfece,0x5f7ffa8f367be6f0,0x1c1041055a41051a,0x67be483019480c19,0xeb820828933c780c,0x7984c2de320c979,0x84c34192fa130612,0x4832522820820a14,0x1e410518283c8208,0x30a717bf279f11ce,0x99727af097249a29,0xe7c51611f67fa578,0xec8cb38369455951,0x7b8a4da8a247188a,0xcb6962cd2707a479,0x5ca452ce4f1e4fe7,0x7e2b9c7bcc71f867] := by decide +kernel
theorem a80 : Q 640 [0x106904194,0x104906020820d20a,0x6c180c4410d820c2,0x67a08223a6130105,0xd561249a4e2e2329,0xa1bd0bf14e0a6e94,0xdc09b06060829021,0xb02129b6dcc9d089,0xb4dc0e1f53b04373,0x32e893676088d501,0xf18f427041041045,0x41a41041a41f982,0xca45067fe019410,0x41045020a0505dee,0x28828208b41f15d1,0x45145145428228ae,0x8bc8a1bc45751a28,0x6c14459ff8a2e228,0x6c50da0d8a08a28a,0xe04505022828514,0x51682e28a2d03c57,0x49c08a28a1b14362,0x8bc8a1b9d86c5045,0x1450511790495983,0x31714194574126b6,0x8aeef05115c2e49,0x20820832820920ca,0x4176020820d20d01,0xc188833ff9482083,0x988fa0f33d04470,0x98882ec044649a0b,0x85e524890192280c,0x60a0fce492060ca,0x64517a0920c91a72,0x492437d26288a8bd,0x19c84dcd4517b1d4,0x4a8a189186228944,0x932ca5248ae522bd] := by decide +kernel
theorem a81 : Q 648 [0x85a3f8a2ad517b,0xba1bea3d7a3392e8,0xfe28a0ec294c5742,0xf483eb477a2f92e8,0xdf28cf45fb9e53e9,0x62c01b4936036012,0x2846a6d26c1be7d2,0x4c45299b837cfa49,0x4d833b713822833b,0xc63d09c514514514,0x5145145045079045,0x2831b0581e0d15c,0x147f83ac358373f0,0x820822820821504,0x102890a78083289e,0x28223041808a088c,0x505dfe08a09ec124,0x1041041045008228,0x20832820e29f4041,0x888a086c08280451,0x504104154155507,0x33d064a0aa08328,0x20ea238301964a0c,0xa0ca0d0dc180c066,0x80aa0baacd81a0bc,0x92e2688e0924c04d,0xbf14e0a40130925,0xa64a04c24982224d,0x2612893490687e89] := by decide +kernel
theorem a82 : Q 656 [0x41041060208,0x20822cf9c0419031,0x4174106032914104,0x5f99208385581174,0x170b81db131b6138,0xac9a5b9291725964,0x8fdc925820820cb4,0x820d2483019480c1,0x41a41a438301888,0x34af04184cf4188f,0xa0f30980c4417612,0x49a0d29e23291451,0x45145428228a28bc,0x8a85045145070228,0x28114152a2e5ddd3,0x49f95963ef35ca4b,0xc85d47f17685f83b,0x640e2776ec1fc2f9,0x3447273ee48f9c9a,0x4b9397f2662692e0,0x9241712268ef7315,0x124c2dd1209348f2,0x6229124824d24924,0x8248045049041041,0x4140c0623877d2b,0x82e820caa820a2a0,0x60c0653c820c9018,0x8bec1e6680bc1e4a,0xbb1235f63b07988,0xc44515020eda8ae9,0xe90f658f7e8de4b] := by decide +kernel
theorem a83 : Q 664 [0xa28a2ba28a28a,0x28b0105160d35c11,0x58276f05968d6092,0xc514514517914114,0x514580828b0698e0,0xb0dc1a6782cb46b0,0x49608a9d06022820,0xc0646e52fe30be1d,0x9d1ae32e12c10411,0x4104104560822820,0x820d31f022a04504,0x4716a5fc041928a0,0xbb81041041041041,0x5202082082910602,0xba8820c92c06220,0xbb343de032504469,0x235188c441041041,0x548882ec0410410,0x5220c4417602e820,0xc92c4417603343be,0x4a0bb0148a352364,0x93446c511b1d9325,0x15511b1d5f351448,0xc4565b4b2548d48f,0x29146820820820a9,0x18882e820820a44,0x18082eb208324b01,0x8882ea25b9a18f01,0x88827b4740e94451] := by decide +kernel
theorem a84 : Q 672 [0x20820a28,0x188830104146480c,0x5680bb015224644,0x4d299a7776dd47d5,0x7a9a11734969545e,0xa1f96a83acb5efd3,0xb965586d646e5bd5,0xc86f26f26e6bf2e7,0xbe7a2ab7addb3c5f,0x4b6ece37c8ec723a,0xe3e91f9245877164,0x41502910526d45,0x1488311041808a0,0xc93488d8a4584716,0x3b248a9df22c238a,0x82d19e40522082,0xc0450645b1377f1,0x70a73a4061553ff5,0x3dc10aa072cb03a5,0xd25c08a0e924a77e,0x8a2863b26a6fa515,0x65446e2a8bea1aa2,0xb622b2da4a91ab98,0xea450029ce000d8a,0x6f80097de0036006,0xc00057de003603c3,0xc58192b30036c80b,0x31712566038bc90d,0xc0c9241051041441,0x543603113410410,0x5220c06220ba0832,0x4b018882ecd0ff80,0xc94175248a362311] := by decide +kernel
theorem a85 : Q 680 [0xa2e145ab78b85156,0x145405051609e7c1,0xd41def8244f269ce,0x92c5145c28a2e16,0xa28a2d59d444614,0x1298279707507506,0xabe4d37c12583129,0x24caaaf144b22f0a,0xc9aa3e79ec4fe21f,0xecf7820820ca8180,0x820a901760334051,0x80c514889a533457,0xed4ff13ef336a9e6,0xe7bd966a8ecdb53f,0x66d66134361bb591,0xddacc2cda1bb5e3f,0x3f6db5c7f8c30c2,0x8b8a62b49fd4dea,0x2fa90bc9685552f0,0x56a8b15a4dea1fa9,0x9c9752f141c8c80,0xcc9029629e15a4bc,0xf1faa0fb5d527c4b] := by decide +kernel
theorem a86 : Q 688 [0x2b4e0ed30d81,0xd59f4276f2e7af7e,0x969b68b6d66511db,0xd6b020820820e064,0xa0bb010410650703,0x1107980f2083275f,0x110798d30668882e,0xc07188ef5cc9240a,0x456041054917b969,0x537d1251246a0794,0x8514107039162bac,0xba57d96467a7f92d,0x2157285ab78a2820,0xe555705205645edd,0xd63eb0f9e788bfa9,0xef896854e8281152,0x45172aab8aa2052,0xc8bc2b4ab9ebf55f,0xf3cf115f12c5828a,0x2d1fe0311952f91d,0x80a29ac2fa4a7e7d,0xf51eaaeea9deb2ff,0x249577d1454d511b,0xc9aabe9446c7551,0xdd4a4daa7a8ad8b5,0x49d6d1329731d48d] := by decide +kernel
theorem a87 : Q 696 [0xa00a29ec0a054021,0x4140c41c12982c3f,0x4f9e0d6fc1d76a0,0x91fc106504104197,0x30192fa0820ca0e,0x603110790419f38,0xc441e6680c44176,0x688ef5c464a08208,0x20c04140c041928a,0xba08208b01808a8,0x504182c29d69f0be,0x96fd4791beb6f97f,0x145828ae8b051451,0x602094c1acf822b0,0x4f8e0b2d1ac125a9,0x5b70968923524b5e,0xfc58ea496bdf8b3c,0x70456be205004505,0x208228208205101,0x1410626e020c4450,0x7914104904104104,0x1c0c041928a0ba08,0x20d69c1045040a01,0x9df8208a2820e041] := by decide +kernel
theorem a88 : Q 704 [0x145,0x145145e50a08a28a,0xaade28228a2f20e0,0x45052208ac82a5de,0x3cac5fa6bcf2b2c9,0x5e6b9781e94828a0,0xe4925364bf315c9d,0x5eaefe79e253ecf3,0x8208a0ba08a08228,0x208b567141051145,0x50505d04140830a7,0x189f0fcf2bafb584,0x9f84b27298d1b129,0x606abf85254c6920,0x8ae7ada22f81d2e5,0xa52b4ae38291d250,0x8a0e555555b5565,0x5f65555b59655f43,0x6c86d955e4fcd2cd,0xb8c3efb249a2f62a,0xa2f63b2649572c95,0x45ec77d44a6652a2,0x4623adcab5bdd2e9,0x532bd5cb2915e820,0x82083482ae060329,0x5d04105568c65c1,0x97280ca417dd23ff,0x5506984c0622088,0xf5b957190699a9c6,0xe59c465208041042,0x145141c3b8a28aa4,0x43c553d70a7188f0,0xfaf097b5848f95c7] := by decide +kernel
theorem a89 : Q 712 [0x555555b55655d539,0xa8aaadacb2a9acb3,0x21f655e5166dc653,0x4d924d11b15511b1,0xd93246c55446c751,0x29994a89188ab748,0x5d6d2c95328d5cb2,0x9146a15031115022,0xe05020a5a3785649,0xfff581f6babff897,0x249a2362aa2363b2,0x648d8aa88d8ea253,0x32951231156eaffa,0xda592a651a9146aa,0xaaaadaab2a9aa345,0x556d65954d659907,0xb2af28b36e329a6c,0x927ba2362aa2363b,0x2648d8aa88d8ea25,0x332951231156e8ff,0xada592a651a91e52,0x28dc85481888a811,0x70281052c53c2b24,0xfefabefb5d5efc4b,0x924f7446c55446c7,0x64c91b15511b1d44,0xa6652a24622add5e,0xf5b4b254ca35228d] := by decide +kernel
theorem a90 : Q 720 [0x90,0x98a2a6a8bd19c84d,0x6dd55de28a3a89a4,0xba94fb3df53d48c2,0x13889927a2498994,0x91e52f49886c4e4b,0x61513ac3e4822958,0x1d2e5b585d6074ba,0x4a01141c913b42b2,0xc8dcb02f201e58e6,0xb201e2648f892512,0xb43b430a34ddb615,0xd74514515d14580a,0x208a2baecac57457,0x712d8aec74d05d44,0xb62ba28a28b1d141,0x1451410790450548,0xfc1164000019b401,0x69cf2840168005a1,0x91401237005b0786,0x45245a05c71157a2,0xe22dd9966966d66d,0x64d44275cfad7dac,0xdac9acdb27fb6936,0x9b6dc7d099a69385,0xd89d36c0a44c16c1,0xe91236c2d1602b69,0x5bccb4927ba28ea3,0x61524c91b11b1d51,0x12a5291c42711516,0x917e964ab245148a] := by decide +kernel
theorem a91 : Q 728 [0xcda0675a,0x5a05a190050049,0xbc5a03600a85a05c,0x70b45b8d8687b32c,0xd2d9b59b5984da5d,0x2ed66d66166d0dda,0xfbc23fb6db8c30c2,0x4e5b4db2489c4e69,0xa4360ced06591db6,0xd8ac913b0cd65966,0x9a772cd35965bd41,0xbc4e249249455ddf,0x33b679be96ddb23b,0x1c8eb13c927ba28a,0xa362363b2648d88d,0x88d8ea254a5448ca,0x56933acf2fd2c951,0xaca48ae59469b249,0xee8a226a88d864c9,0x1b1446c4512a52a2,0xf6d09ad25f5b5efe,0x4a8d48d351a8d000,0xcda0650802d02d0,0xc8028024ae2d0d30,0x5245a055e8b45a8,0xdf6e8fb13a65b131,0x6d942492434d2da5,0x6eb6d2adb646edb6] := by decide +kernel
theorem a92 : Q 736 [0x555555b1baacab,0xecaad79d5ac3d33d,0x957db33b3287655e,0x6965caf65fb2bfbe,0xa15215022e82a050,0x2b22f6ec9b27eb23,0xe79e273e25a5b0bb,0x2185c4eb23828038,0x6676db4b8500ecb6,0x5965962495b6d36d,0xb1bb244ecb58bd65,0x9a69dcb577d646bc,0xb7aac7f89c492492,0x8ad733b6c8e97672,0x7ec6dc8eede82a49,0xb81caeee814082b,0x6bb764d8df3cf135,0xf587f12f0a0c0724,0x82b735f0ac9403e,0xb17e79eb0be25828,0x820828820a86c062,0x20ba0820822b48c2,0xc05105d44106496,0x31105d9a4ef0192,0x82234a228d462311] := by decide +kernel
theorem a93 : Q 744 [0x10a81150,0x22e1502815a37856,0x4a5df5aff3cf141f,0x12c1941041041970,0x3019282e820832aa,0xe069af01941e550,0x4193f780c44111cd,0x188838cb34476b1,0x1928208348328209,0x20c06520ba0d20ca,0xd20d65c180c441b,0x5b82a834cf499f3c,0xf41a41e5584c0622,0xbb0924d06d5f119,0x4801554002021501,0x50a8000a00005043,0x22c9e190a838d32b,0x50641451791451,0x4514190d04505160,0xb1fc1b47836a7059,0x78d6092c11410411,0x603011411622e6ee,0x59fe32f1ae5a7e12,0xf0ab416682ec0f3a,0x3b128b63beec9b4,0xb936772596493dc9,0x2582083483282092,0xc06520e20da3c19,0x41a41ac783019483,0x687055069967f26c,0xef3d06984c064a08,0x8e124ea0d9be5329] := by decide +kernel
theorem a94 : Q 752 [0x5145145150a08a2,0x8a2f22a141145e45,0x70228281179054a,0x8b97774dbfe5d4a4,0xe6b94968540c4454,0x8b90aea05020a5a,0x378564a0bf5bdf6b,0x8a3f89628a28a28b,0xca141145145e4542,0x8228381141408bc8,0x2a545cbbba6ddf2e,0xa51735ca4b42a40c,0x445408b90281052c,0x8bc2b2504fadcfb5,0xc50fc4b924f7446c,0x54d511b0c764c91b,0x15511b1d44a6652a,0x246d09c455ba58eb,0x6964a9946a47948a,0x34104106540c4414,0x602082a405d80cd0,0x18a291134a668afd,0xb6ff8de66db3cdc3,0x3e42a40c445408b9,0x281052c53c2b250,0x3fadafb5d6c7c4b9,0x24f7446c54d1da88,0xd8499f1d93246c55,0x446c751299949b6c,0xf5123684e22add6c,0x75b4b254ca35228d] := by decide +kernel
theorem a95 : R 760 2 (p [0x83282,0x832838180c94174,0x1041941c0c06220f,0x20833e7018883ccd,0x19417559a23bd71,0x192c86c9a2362891,0x8ec9923628918ea2,0x54a5448c11acab5b,0x4b04691a8d352291]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23)))))) (A (A (A (A (s a24) (A (s a25) (s a26))) (A (s a27) (A (s a28) (s a29)))) (A (A (s a30) (A (s a31) (s a32))) (A (s a33) (A (s a34) (s a35))))) (A (A (A (s a36) (A (s a37) (s a38))) (A (s a39) (A (s a40) (s a41)))) (A (A (s a42) (A (s a43) (s a44))) (A (s a45) (A (s a46) (s a47))))))) (A (A (A (A (A (s a48) (A (s a49) (s a50))) (A (s a51) (A (s a52) (s a53)))) (A (A (s a54) (A (s a55) (s a56))) (A (s a57) (A (s a58) (s a59))))) (A (A (A (s a60) (A (s a61) (s a62))) (A (s a63) (A (s a64) (s a65)))) (A (A (s a66) (A (s a67) (s a68))) (A (s a69) (A (s a70) (s a71)))))) (A (A (A (A (s a72) (A (s a73) (s a74))) (A (s a75) (A (s a76) (s a77)))) (A (A (s a78) (A (s a79) (s a80))) (A (s a81) (A (s a82) (s a83))))) (A (A (A (s a84) (A (s a85) (s a86))) (A (s a87) (A (s a88) (s a89)))) (A (A (s a90) (A (s a91) (s a92))) (A (s a93) (A (s a94) (s a95))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 762 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x6c0b249c4857f62,0x4e242afa52429f8d,0x2713b3c4ecf38c9c,0x4ecf38c919e89920,0xb25c60bc3f82c160,0xbcc7e89923305c2c,0x9119cff64ecc9242,0x8e4a4ce733244648,0x2dc949ecc27e4fa4,0x821c984909bcb290,0xe9a715f296c25f2f,0xa12797d94872d3fb,0x9647cbc13fb2e8fd,0x948753970be03c3b,0xfa430190fdfdfefd,0x9d3fbf7f7cbe1fa,0x11ff7d057a4912b4,0x299cb428dd0a4522,0x76851b96851ba146,0xe05eb500f2d0a01e,0x351b8e64845f13a1,0x25270e6c9f57ba18,0x41ff8d8427a1d0c2,0x10f492256851ba14,0x6e5a146a44ed0a37,0x428dcb428dc0bc33,0x403d0a01e58668dd,0x930bd092107c493,0xaaf743084f43083f,0xf43a18400e69a03f,0x41ee6c20ef347709,0xb09a5b019a0e706f,0xc38a734d709b0ea6,0x8cc1ae33c8f80c19,0xe33018ccdd613583,0x1f03f082fc16fe82,0xbe109d0e109c207f,0x4922568573968523,0xa146a44ed0a372d0,0xa37428dc0bd8a01e,0x58d46e8500f08c90,0x53e249f57ba12617,0xa1c687a1d0c209fd,0xc39af492256851b,0xa146e5a146a44ed0,0xa37428dcb428dc0b,0xd0a01e19d209746e,0x58668dd09208f252,0x6bdc4920875ee861,0x5de8743081ff430e,0x6bcd3407e81dcd84,0xd2dc206f34b709a0,0x3340ce05f840ae6c,0x3c33409f09a33023,0xc20301f8cd060370,0x179b85f1980e1013,0x807c02ffbf7f7080,0x3e10984e109c2007] := by decide +kernel
theorem a1 : Q 8 [0x136482c6ce49a,0xb246be0b2416357,0x24e60b241634f244,0x60b8993130593130,0x5c2f07831a392c30,0x58cfc170bc1b0c16,0xc387360b85c2c3de,0xb84170b05b8f0fe,0x33705e1dcdc2f82c,0x663305e55c170b05,0x8b3c160b2182f0ee,0xbcab82e160b0586,0x1c164305e1dc1795,0x705835c164305811,0xc65f490c64f48ec8,0x748c7c62f480e901,0x8c3e9718c1e9c6b9,0xe9e9c2c5fe0317b,0x80dc7a301cce161e,0xf01aec860cf01e25,0xf0ae038580c58e43,0x1e25c87630185ff,0xfe430180c07e921,0x9a05ac334ce5a15e,0x8cc5df8669148162,0xe7c2df4ce5a1468c,0xc5af86691c0b167e,0xb500c662c740319e,0x35d6a3403d957058,0x79f02f420b858cf3,0xce0b01a01eb70cf4,0x36aef4233cf3e370,0xcf1b084f0ce115fc,0x90070d93d05c4038,0xaa88071d80386c80,0xb15ba157c5544038,0xea1982e16998723f,0x8603067a4466838,0x43370be816998434,0x319a4610d655c16,0x1df40b0590e10d32,0x80691403d8164922,0xa7c6938914fe14b9,0x389147ed49c4a4e2,0x6287d1325278949e,0x89938949ec139203,0x5c2c905929305c2,0xc160b05c2f609c98,0x49859293d9d8c949,0xc39b2490b7929327,0x970f0c908b921072,0x752404f1313f89dc,0x4de26712fb6c7625,0x7127891c47e23711,0x7889d271349887c4,0x2e20f89ccd262078,0x9ecc3ffb38987dd2,0x797f8587bd270b0f,0x3877f0ff130ebaee,0x1781fd9e6ec61cf0,0xbb859f679b49e6c1,0x4e08f00fa4912b42,0x99cb428dd0a45227,0x6851b96851ba146e,0x5eb500f2d0a01e3,0x51b8e64873c9f692,0x7d5eeb743a1b577a,0x18438f8dd0e36109,0xe861e1ec0b2490df,0xe349c6921b7d6938,0x90d7ec49c4a4f44c,0x90d3e2433f8d64e0,0xcb93ae0c782c060b,0x85920b0c39395705,0x85fc160b0590f6a4,0x9ce1cd9387785e07,0xc9a70ffa930bf7f6,0x49cc90bb85bc2ce4,0xfb4934851f52423e,0x49cc905f9349200f] := by decide +kernel
theorem a2 : Q 16 [0x34d23b80fd,0x2379b0919cd1dc26,0x80cd20b8f3e11d79,0xb09b0e95cd22f8cc,0x69f080c61e33018c,0xd0603d6114788be1,0xd7915f5f489f0ae,0xe134b63b84270911,0xe1b0d80386e49c35,0x1b090fd430d924f7,0x446c54d1da88d848,0x6f2648d88a88d88a,0x25332951231156e1,0x13ada592a651a914,0x6ec0b249217e2627,0x8d49909c920feb49,0xc4905f624ed0c24a,0x4dc63a7cc3271293,0xcc3498dbc905c2c9,0x1982c069320792c3,0x5c2c160b05b8f60,0x9c939929349881c9,0x2434e4d3b3b193cb,0x24e70aec94980c80,0xe4c24f59c7fe3f72,0x6919a0c9e5fbfb24,0xe64839c9a49033a1,0xf7a3521f38f7f2c3,0xd74ce5879eb9c035,0x13d1387369871399,0xe8544f44f67aa619,0xb23cb430e89a61e5,0xa26987b079878317,0xf8b9c56f99771acd,0xbeb744f6d2ec13eb,0x7037f4b80be69a3c,0x71df8edcd8714e68,0xef37a5f84d8475e6,0xdf5cd498e9e2709b,0xe6bcd91c4c68f0a,0xeefaf867cd8e7c5b,0xe2afda39b0aed263,0x978433fb3f615dc3,0xc336472386102ba4,0x912b4299cb428dd0,0xa45227685328d974,0x291c0bd6a01e5a14,0x3c6a371cc9d9e27,0x424a4c9f57badd0e,0x86d5de861cde3743,0x8d8427a187870d86,0xc86c9a2362aa2363,0xb0070dc38f51346c,0x23878a9a6b46c3ac,0x74d027c86e48d8aa,0x36546c750cfd3305,0xeea24622adc1ff58,0x32fa592a651a9146,0xba37f74b6ebaeba3,0x7744d45175da9ba5,0xb61c8e67a5f76466,0xc8f86884dd027bae,0xb0c6dec33646ec8d,0x177961a37dfd1a2e,0x9b8270fb9a18f34d] := by decide +kernel
theorem a3 : Q 24 [0x1b02,0xc9c6c2493bf5a4e2,0x48dfb1271242fc4c,0x4f151c91dbe35938,0x9d70ddc905923305,0x94fca6e52f272ae0,0xb18b82c160b21ed4,0x9399225724926924,0x25e49ce199925272,0x8f945c9849287934,0x853f524a0fefec93,0x9920f7269240ef0d,0x86c01c351b0e6e2a,0x68ed430d46c24ff8,0xe9a5b90d931b0a36,0x2aa2363b2648d88a,0x88d88a2533295123,0x1156e127ac6e964a,0x9946a451a9243325,0x2361c53e5a175919,0xd1a913b428dd0a37,0x2d0a3702f42807a1,0x40387379619a3742,0x48a7f424a4f124ea,0xbdd0e8743a1469a5,0xbd0e84d3407e93dc,0x9de6c26c247f34b6,0x33483e3d78714e6,0x9ae1361d4d198d5e,0x1c8f80f03e4e726f,0x8cc063337586664d,0x7267c21b70affa12,0x785770931cd2d8ee,0x109c30d86c01c371,0x2fe1aa186a36125b,0xc86c9a2361c53a88,0xd8e9a5b93246c454,0x46c45129994a8918,0x8ab70a5d6d2c9532,0x8d48a3524895a14c,0xa365d0a452276853,0x396851b092bf4291,0xc0bd6a01e5a14038,0x494f8d46e3992247,0xc4e84985c39e727d,0x5eeb743a1b577a18,0x493f8dd0e36109e8,0x61e1c361b0d01925,0xe1b9270d46c248f8,0xa9a3b46c24878e9a,0x5b924f7446c551b2,0xa363b2648d8aa88d,0x8ea2533295123115,0x6e11fada592a651a,0x9146a50a44ad0bac,0x8fe8dc91b090dd22,0x76851b96851ba146,0xe05e8500f2c3346e,0x19a01e84911be249,0xabaf490a7af743a,0x1469a3bd0e8743a1] := by decide +kernel
theorem a4 : Q 32 [0x16da657b4e664fb,0x47673b47673b5d70,0x991cc7e73d6bda63,0x73998bed39daebb4,0xe662730fe19ce661,0x73079ccc0e5ff19b,0xacbeeebc4b9cf50e,0xbb11973dd6eb75e3,0x897bf111979f111e,0x2eb869e9e23b71b8,0xc478e17c478baf1a,0x6c788ec46e311977,0xf31e33a7a6e32eb8,0x8c465cf75e25f9fe,0xeb75d34311971cd3,0x4066bacd84d85466,0xc3433426032df96d,0xcd84d84d868668ec,0x665af84063335070,0xd0c065a785d6ebf7,0x12f0d0dd659f8546,0xa334d019aeb36151,0x9a3b84d84d0980cb,0x2e58f361519a1384,0xd84d19961c6785f3,0x507080c666bacaff,0xee25e175bafd8546,0xa3869b2688d8aa88,0xd8ec992362aa2363,0xb0073d51351346c3,0x8a7889a6b50c351b,0xe95e226e17d26d3,0x3065ea24622add13,0x5b4b254ca35228d8,0x386e34aee56f86a,0x3612b3c54d1da861,0xa8d84abf1d34b70d,0x364f74351b153476,0xa236123bc764c91b,0x1550d46c75129994,0xa89188ab709fd6d2,0xc95328d48a3649e8,0xc17100e2aa201c7,0x648038682c7ce878,0xf155100e3a816998,0x4343389184343305,0xc2d330e47e10c078,0x6750c01a44668384,0x337559570589dd02,0xc16438434ca01a45,0xe1b0d24aaf0d5e,0xc39b8a9a3b43386a,0xf612a7c74d2dc9ec,0xf4064c5e8cc9ef15,0x53d5ec77d95c848f,0x7d0efe2aa2f63a89,0x1afa6653e8c7d4f5,0x23084e528e6489bd,0x124d3294caf522bd] := by decide +kernel
theorem a5 : Q 40 [0x32cb2c9cd9b59b,0x576c8ee135964e76,0xb23bc6bc36db7dfb,0x59b576c9edf136d3,0x9dabb39ccc47ec30,0xe3438546a8ed51da,0xaa8ed556d55954d4,0x553d7ab23b4f4ec9,0x8dcd51b213555b59,0x64778d73546cb271,0x765535bf28b36e32,0x9a6b2cb2c9cd9b74,0x6c8eed6467eb2c9c,0xedb576c8eed65c76,0xb0e6733b59c40769,0xcc46ebb576c9e7f1,0xe98cd463319b0cf2,0xe78f3c3b6c7677f3,0xbb9dbcece75f3ab9,0xd3ce8e73f619cdce,0x5e72761d8d87ab61,0xb0d8671fbef9c5dc,0x6c3387aee1786771,0x9c1e168361cce666,0xff3539a7dc70b337,0x985cc1ee38596bcb,0xecb2cb27366d66d,0x5db23b84d65939db,0x6b36aed91dc26da6,0xff64763bc4db4e76,0xaece66f75d9bbc47,0xec30e3438546aaaa,0x9b9d51daaa8ecdbe,0xab2a80e954daeac8,0xd5367aa6c735fb2a,0x9adc074b333c3fe1,0x9c066af21a0d9353,0x9a7d91d8ef934390,0xd9303977c860301f,0x3cf3c9a5f9c7919f,0xb29a3f91df3d3e5c,0x6e3c7919fb2f4f99,0x1e2e3c7934380d07,0x91fc4bff98f01cbd,0x37199fc663396878,0x99dd965964e6bb66,0xd66d5db23b84d659,0x39db6b36aed91dc3,0x6da66fb59b576c99,0x9d7665fc4d39ea1d,0x7623f61871a1c2a3] := by decide +kernel
theorem a6 : Q 48 [0x65965939b,0x2c8ec7709acb273b,0x6d66d5db23b5da25,0xe1b6d3abdacdabb6,0x70cebbdcbe26da73,0xb57673447aed10e2,0x3f61871a1c21351f,0x7d51daa3b5646a8,0xeed1da1fd0eea8ec,0xd1da8d0dea8ed555,0x556d5591d8ecd51a,0x2aab6b2caa6b2c9d,0x3d9579459b7194d3,0x4d35460335d68673,0x613546684d460340,0x39f9cd84d84d8546,0x684c667478406333,0x46668f35070badd7,0xebafa7ee25e151c3,0xd0e151a23b44774,0xc8d11dc21342fa15,0xd11d9aa344768a34,0xa30a26a2684d4749,0xffcfbe89a89a8fa7,0x3f369f51959b0c32,0xd0cd3426aaaaa13d,0x55646a8ee4684741,0xfaacaa03a55c6be3,0x5d867d761b2ab8d8,0x6cb0f56caa6cfe7a,0x6436576c399a0dd0,0x5ecaed599a09d03f,0xcf4c873341ebdd93,0x23b8dc60301aa817,0x5476aaaaaa80f559,0x5500e7ff61ccd876,0x36576ac8dc7b3f61,0x84d5c6be35d86c36,0x5571b0d961b2af2e,0x364c7ee37196fcb2,0xf6da7f7b4e67efb4,0xe78a7b47733d2f9c,0xed3f39f7d867d761,0xdabb5d9ced71da73,0x619cd76c33e79ccd,0x8ee3899cce662f11,0xa4ce6bb39fec4763,0x49f0f12fa5f2db96,0x3d93e3b23b6593df,0xb36b36b26a2c391b,0xec76aed931b9aa3,0x6426c361dabb5dda,0xc9acdac338fda6bf,0x71a36db8e17e534d] := by decide +kernel
theorem a7 : Q 56 [0x490c,0xd420b586691c91cb,0xcd7a866ad05a5df,0x623d2392deb2c334,0x6e7582d2cfa575e2,0x5d00c6695fc73403,0x19a55f3ad0cf10c1,0x703c0b4a7e0582f5,0x403c3319eb8672e1,0x5f0ccdd08cf5c33c,0x33c334514510990d,0x119a26a0d12d9a8a,0x2890d28e93f44d41,0xa32b3519486680cd,0x41a8cd51a35301a4,0xdc076346a6690c67,0xacb8573466a8ec76,0xaab6aacaa6a2aab6,0xb2caa6b2ac8d5497,0xdb8a76524ecaed51,0xdf2a34426cb0d957,0x9459b7194d3551da,0x47d22ea8eed1da43,0xd20ea8ed95daa3b3,0x546a8ed51d8ed554,0x776aa3b65535468a,0xaadacb2a8ecd6593,0xcbb2af28b36e329a,0x6aaaaa3bdf3a35d5,0x65501d2aa13d5564,0x6aa3fcfee7bf6550,0x1d2c9dfd957921b3,0xa347ba3bd95daa8e,0x7e4d1e4346fa0f5e,0xec995cbde430180d,0x51daa3bb666a8ed9,0x5daa3b3546a8ed55,0x476a8ef7cf6aacaa,0x6a2aab6b2caa6a2c,0x9ddd95477ca2cdb8,0xca69b6da8d7b6d1d,0xe29ce76bad0cf0a0,0xfd01e733f7da73c5,0x3da8cf39daebb4e6,0x76f3b39cf468c745,0xf9ccdbe697199cd7,0x67311979dd6735d9,0xcd16e23e9bad15f8,0x97453badd6a8ed51,0xdaa89f5476caed51,0xd9aa35476aaa3b55,0x5b4778a765535155,0x5b5965535964ebec,0xabca2cda3bc6534d] := by decide +kernel
theorem a8 : Q 64 [0x9255ba557a,0xa9d654fadb8748c4,0xd079654bad530d5b,0x8371e0d232e5a268,0xdcc3c1a99f1cd44f,0x1a735da01c4f3cf9,0x41e93efb078dc1aa,0x3f60f32e9359b7d9,0x2dfa1d827c6ebf7e,0x84679bd827970afb,0x5c93f05105104144,0x1441441050301888,0x2e828a2830594426,0x90c169a55828c44,0xd4182ea32b051059,0x44260828188cb113,0x5060ba0aa0a97e5b,0x144f0d05189bf80a,0x67e4a0bb12341e62,0x311543d24353fd23,0xb21d2a77a407480e,0x9d5c6a6fa6c643c3,0x3b8d4cee301a97c0,0x74ccefaf3385a6dc,0x6bb21a65c0763e9,0x80e160321a63c076,0x321e25c06967c3f9,0xc07a80d4afe80d4,0x9fe8ed48fe8cd47f,0xe8cfd19fbe3beba8,0xdfd09c2d45f13f7a,0x6335138cfdc2f8ce,0x470b4db8cd76034a,0xf8cf376319c2c669,0x87c3f80c66334ab8,0xcf3633518cfc6333,0x4d019aeb3613615d,0x9a1351a87e1519a0,0x350ba83cd84d8576,0x68ed46a0784d19a6,0xbe101c2bb01e19d4,0x7b97199a8385d70a,0xedd7d3751ee5dd7e,0xe25e151c2a38546a,0x3451450688ec8688,0xcd135135195a2834,0x426434ffa7dd1351,0x3519712e434cb9aa,0x301a57cd41a8c069,0xa734860344d198ce,0x535066a0d36482d3,0xde4a79c170325105,0x920b4ef920b24169,0xd727505b0c961e0d,0x39f134e393482e17,0x83c1937d705a6fc1,0x6932704e0b458683,0x5c2e169b705b0c1,0x70b05b0c170b05a6,0xbc169a7059a0b818,0x2d2787fd41787746,0xa60b0180c160b4bf,0x82d260bc3b82c169,0x4f05a4c1787705ea,0xb49b82082430690,0x4860a2082882c180,0xc21822304860d20a,0x20b4c12183830602,0x99f84304460a2434,0x1824321a65c15412,0x190d31f0060b4c3c,0x1824380305c0e10,0xc07a837b46a70169,0x7f88a32901ea0dee,0x2c17a837b843843] := by decide +kernel
theorem a9 : Q 72 [0x8a25b451a5185134,0x26896cd45144b74c,0xb0a2684c26684d12,0xdcab1f3562e6a0d1,0xa99a8fbcbf6c68ac,0x3cda61cdc38a7361,0x514414414410503,0x18882e82882c820,0xa06031105d055450,0x60a2884c194169ad,0xc3cf61a0a3113506,0xba8cac1541543cb,0x6295e1a0a3137019,0x282ec48d07988c45,0x1448688cd135136f,0xee8cad141a21321a,0xb5d56e89a89a8cb8,0x9721e19cd5180f3c,0xe6aed141a32b0980,0xd3de690c0689a331,0x9ca6a0cd447688ee,0x9583a23b866688ec,0xd51a23b3426a3451,0x9d28c2ae744d442,0x6684d109d2acf557,0xa26a26a3ea79cda7,0xd46566c30cb4334d,0x982082430690512,0x182c180c21822304,0x860d2090c1065055,0xfeaa70603086088c,0x154121832ab89704,0x864357bc0182d48f,0x6090e02e032906,0xf70060b577c34121,0xca407a837b46a701,0x60bd41bdc21c21a4,0x866a119ab9c16922,0x33cb0cf69eadf5ea,0x19ab416ac7ca9f5b,0x70e91cb0cd1b9d60,0xb53be39a018cd47f,0x8d39a8d00c67867c,0xeb433c0b4efe0182,0xe078160bd500f1bb,0x4233d70cf1b867a1,0x19d8f0ce5c2be19e,0x19a28a0d1c67a213,0x21a23356fa26a283,0x45121aafd52e89a8,0x9a834657290cd019,0xaa34519584c069d7,0x348603d51a99a331,0x9d8e5c2b9a133506,0xb4c144104156b82,0xacf04156383018ab,0xf07505868a0c161d,0x363c1c4c1a61a0b4,0xe38c0786705868ca,0xc16182c306997060,0xc0638c16182a82e3,0x8c3c1a8be285c14f,0xfcc1c064a0b0e25d,0xf32f130587358947] := by decide +kernel
theorem a10 : Q 80 [0x4673c663,0x37e232335d99f133,0x1e28997f2997d7be,0xbb2de22c8ee330d6,0x7478361e0c56a272,0x56646ad8caf54e0d,0x88e8d8b8757d737a,0x70877d7d37ac1af6,0x14c9788070e6e10d,0x60d60f32f0bc1af1,0xd25bfabebfb63403,0x4034b1786c661b24,0xd1446c44d653a362,0x3198cc660af0ae5a,0xad86a36d5dc44d09,0xc8c9f4992f11351b,0x114c3f511b293426,0x807177eb23742684,0xd1b8668d46a34d09,0xa34d0982882a8288,0x28820a20828180c4,0x417414551d828aa3,0xb055055055045685,0x60b3190510650580,0xf0d8b87889a8305d,0x46a60832444d8882,0xec61bc0610c15dbc,0x51140388c4724f0a,0xd91ec87258ff9127,0x12c77c4e258df966,0x4b0f30c949c2d8cf,0x9c6c391929361b17,0xf24c985ebebb0d8a,0xe4e1ff313c94706c,0x4727064e0d87ec37,0x2527b04e49a4b8c9,0x49e63d85e4f2d27a,0x930c2492bf725264,0xf2d26baf2495bb92,0x93da3ad1c9e593a9,0x3cb0690550410690,0x5104144906032907,0x105505505121b09c,0x1969b1834aac1f06,0x924560b05e320e34,0xb03c1441603820af,0xfe60e030860dee7a,0x4b8e53ed8c111a2b,0xf84afde228ca411,0x1d2ba784c59f93ac,0xa69d6538e2bef5f3,0x88f15f896c46bdfc,0x57af8d38b0d86239,0x9ccc4733c747cb61,0xd38b0f0aec3c0f88,0xd86bcfbefaf1d77e,0xbb7beff0f97ad213,0x11ac3e9e5aebe911,0xae9e95b7a855a912,0xb4291c91cb428d56,0xab495cfe15e85d7c,0x1748dab97d0bac56,0xadc7350e5c7e952e,0x1f25bfe5a1403d49,0x2e3c4addf124ea4a,0xdbf426ad9f430e29,0xf426e87430eba1d0,0xa28a28ad7cd84d35,0x1356ae896d145c6b,0x4f71c3d347466a28,0xc8f472b8cdbebd8c,0xd44d41a3538526b4,0x78567e684dc6b37e,0x9acbe184d099ab27] := by decide +kernel
theorem a11 : Q 88 [0xa,0x2884c15511d83482,0x8a841461a0a31134,0x260ba896c1441551,0x1d828a20829b0e0c,0x51889ad7705d055,0x5505504568560b3,0x1905104168bc8cd7,0x80a31105d8c8780c,0xa415f3c5115ec462,0x20d20aa0820a3492,0xc06520e20aa0aa0,0xd2ab5bc1a4195591,0x832d22b24560b4de,0x320d20820ca0b67e,0x96cbc667c0610c1b,0xdc26032904474af7,0xe7a4b63e1a0d329f,0x7504468c8e1316be,0x4eb2994a855a9361,0xc9491872d0a355aa,0xd25acf857a1758ad,0x5ba175e29d230b5f,0xf1cd439a1f9331f1,0xa9c70d8f2d0a01e2,0x58efbd25c7892752,0x57af8dda1d0c3ae3,0x743a1356afa18714,0xfa1d0a21344768a2,0xd77a5109c2884cd4,0x5146996144d4512d,0x8ee56839acbf3513,0x5068d4fd6379b4fb,0xad333361356af0ea,0x684cd09aaaaad6f5,0x5591aa3b91f31dac,0xeab2a80e955591ab,0x8d7564723d57b0d8,0x6caae371b2c362fb,0x2ab07f9e990e66ca,0xed87336afb55d95d,0xab336a7b51c8733c,0x33b2b9fcc7ad3d86,0x301b2d3f6476cb2,0xd3736d66d64d4591,0xdb23b61c8d8723b5,0x76cae5cdd1e6bed6,0x1dacc8ed67166161,0xb15ed60bb8dc76da,0x6e8edd1e26a21344,0x768a34a30a26a26a,0x25b447688ee9697c,0xb6384568ae5cd09d,0xe567b9acaf35135,0x1a9fac4f369607fb,0x49b09b09a1334260,0xb49c154168f82882,0xb45c105a1e0c063,0x41c11182e361b3fc,0x171ab2305505c6ac,0x8c171ab2305c7831,0x582c38c82cf790e0,0xd88f0d0580f1c798,0xf677837b71e07c1a,0x699838c9f0610f31,0xf86706f7307015ff,0xc2182c371af3e2e3,0xe38f078778438b1f] := by decide +kernel
theorem a12 : Q 96 [0x1a659446ad965092,0x49c4e46ec7bc8dd9,0x8f654ed8929922b,0x5985c974393a92d,0xcf2420e4ea913b27,0x72ce7f59659ceee6,0xf733ace5f59395f2,0xc4b93f124924939c,0x8e696f671fa3b534,0xed9c4fac6d6ee2b4,0xa7983dc6ee2fd757,0xbb71f5d74985154,0x5b0b942491492491,0x563b1ec152e155bb,0x6713e581251648ac,0x1660727527525b7e,0x482fc9d649345145,0x24c9451444a8a28b,0x2cb1b094e1158cf5,0xf87f79c38c7841f,0xf0effd24895a146e,0x46e5a146a44ed0a3,0x742b2d0a3702f0cd,0xf201e5866807a1,0x25c3f8970be249d5,0x7ba18743084f4308,0x1cd3407eb83cd84,0xd1dc26c2e0734b60,0x335bfedf785bde6c,0x26c3a5735bce336e,0xfc2036eb8cc06334,0x180f585b9edc785b,0x7edb7d7dc0fc38c7,0x5dc30d0d770843db,0x5e8a34a30a26a26a,0x8d12da23b44772c8,0xe515c38a735b4e6a,0xed109a25b1dcad27,0x359ce6a26a3ea4cd,0xa7da4d84d84d3414,0x4154145104140c06,0x220ba0aa0aa0a2a8,0xec14551d82a822b4,0x2b0598c828820c90,0xd06220ba0ca0b8e1,0xb2faf0d051889a83,0x5d46a7191f01843,0x57df144500e2311] := by decide +kernel
theorem a13 : Q 104 [0x14428b1,0x2468ab148d492485,0x42dadd3e2a481c8b,0xceefc2b4bb98ff3c,0xf37df037f6a2ba2b,0xa28a28a28b010451,0x5d15d17117114514,0x58e8a08a28a083c8,0x22829cae08b22253,0x45dce8ae5d131bea,0xcb34d68eb249a236,0x28e9a5b524cedf4a,0x3aa275fa8a526bb5,0xd4596767ac9150c6,0xe115a5bcc5fabce1,0x6f7c2ec78718e4cc,0x48a2c489b58aebf1,0x51a4927b4492e4f4,0x4a42922324924524,0x92490416535c78ac,0x16eb705a59c17a82,0xdbbe0b06b82f5041,0x6905d0419490603,0x106960ba0824dae,0x30198927b84c067,0xa0c2613200ca6b87,0x1580dd5e034afc0d,0x960306780c960820,0x82e820a248329060,0x20ba9c104144974f,0xc07980c25c9f2934,0xb60ca51061325341,0x8683098480ca6b7f,0x1580dd2e034abeac,0xb01b75c078c71451,0x4514517115d42822,0x8a28a28b88aea141,0x145145e451183011,0x41d488c116d06552,0x9a5b05117105528b,0xa45643313d2cba75,0x84d7492f4c9446ad,0x968492493918f6c4,0x94c91582cc3e4ba3,0xc9d4970f920c7275] := by decide +kernel
theorem a14 : Q 112 [0x185cb2d93d,0xfc5cb28852492713,0x85c763de071cb539,0x6a76c4a2c91582cd,0x4e4bddc9d49d490b,0xb93aa44ec9dcb3db,0xd65967b3bd7deaeb,0x2cd64f4fc9e8f897,0x9f924e249272cf12,0xdec6e3b534ed9c4f,0xa94d7ee2b4bf9a7d,0xe6ef2fd750b7859f,0x5d703b288d072c81,0x2713349b6cb3d892,0x9922b0599bc97939,0x3a9211724964ea28,0xa28a2e22ba2e22bb,0xb1141145145c45e4,0x5c45e7204515d144,0x62f2288c12411419,0x72cc1445c41972cc,0x1445c41d8d28ba45,0x643333d3ad3aa4cd,0x7492dd75d77174d2,0xdba8baebb8f26a28,0xbbc88d1a5176559a,0x38a2696c2653098a,0xd0665fd5979b3584,0xc9716145c9617227,0x3c7c52491761563b,0x1ed6cf175b3c3f02,0x4a2c91582ccae4bc,0xc9d49707920f7275,0x924f7435474d5199,0x3246c751b1444ae6,0x526bc1d4a5458e3d,0xace7f591a8d34b69,0x146a4543ac22b199,0x93f579c2eff841df,0x92f298dc28a9606,0x962e15dbe4a98d14,0x9245d8f7b397f0ab,0x1d295a52b477be04,0x92992b9f05991c9d,0x49d496ff920e7275] := by decide +kernel
theorem a15 : Q 120 [0x15,0xd145145745745160,0xa08a28a28aecc58a,0x8a6374574574517,0x1041045171171065,0x6905114c6ee69c1,0xcb30450622534584,0xe89b5d1d69d5266b,0x449628a28a2e228a,0x2bb896f0a08a28a2,0x8bce7eb8a08aa8a2,0x88c514478bf7c124,0x1141c7b071b4cac1,0x745b41d4e8de960f,0x90cd9f4eb4ea1a73,0x5d3ae936176309c5,0xac2bf5c51549dcec,0x1273f3d6054bb1ef,0x3b3f1e0b81d9664,0xa2c915e0cd8e4ea4,0xea4867c97df93a8a,0x28a28a28a28b88a2,0xe228b88a08a28a28,0xa28145154513d3c5,0x1412982fb70582e0,0x9afc1d41d71ac1d4,0x1900000c68000c,0x76e69c056d080168,0x31da02a100007cb8,0xb86f150a9e8f8a2f,0x17d7e2c0f4cf9adf,0x1d71d432e6b14514,0x462ba28b88a29228,0x228ae8b88a28a231,0x6762822926927b14,0x5049069141241141,0x2486536038ac86fa,0x721a65c87ac2cd64,0x3258a28a2ba28bc8,0xa29228228af9f145,0x17117116762822be,0x5c511e25b14125e7,0xe0e2e8a2e388a092,0xca282482490ca6b,0xff1590df1e434c79,0xf50c39ac87a922e,0x24104942a0739e4a,0xc37822e24927b149,0x25e7e0920934924a,0x49849208a482ca7,0x831582df0e0b4c38,0x2f505ea0b0bf82f5] := by decide +kernel
theorem a16 : Q 128 [0x303b288d072c8,0x1249c4ecec9b1bb6,0x59ece3fdb391c98d,0x922b059c3c986f93,0xa921d724964ebb02,0xc9261ff9b64e261e,0xf89c4c2f6a4e2527,0x13877e899293c4e8,0x9938949ec13a4e1c,0xe4a4c170b2416482,0xc160b05c2f609c98,0x6f930b2406032497,0x9b93cb49f0c925c6,0xe4f2d27c326164c3,0x5e270cf863c2fe16,0xf0af853c27e12f08,0xf843e1fe0ff0772d,0xa4e2693837c4d271,0x335ece0cfb3d6270,0x5f82bc13d270b49c,0x2e08f03fc3fa0e27,0xaa4e673349c09dee,0xef2f49fee66f2774,0x3b8bd273399e1fc2,0x7037817e076511a0,0xe99024e266936db6,0x723931b24560b37f,0x930272752439e492,0xc9d6493446c751b1,0xd524c91b1d46c454,0x44ae6529194a8b1c,0xb352e723ad6a451a,0x9146c25384563337,0xbeaf38603f0871e1,0x25baebaee2e9aea2,0xebaee3c9a8a2ef22,0x346945d95c8e8e3a,0xcf44d09c6c262b41,0x9bbf565c05cd6132,0x58a28a28a2bb8e14,0x114c628a2ba2f22e,0x22e14114574511e3,0xf1450490451711,0x71c4b60cba00e0a2,0x2e20e04507528ba4,0x5643373d3ad2cb0d,0xf9ae92593a41745b,0x6154249241272ac1,0x52e054bb3fff67b7,0x83b3fde0a083b3fb,0xc929922b059b7c9d,0x49d490db92fe7275] := by decide +kernel
theorem a17 : Q 136 [0x1248f3c4499,0x8b51477e28a595b5,0x2b6a28a23656d56c,0x9263ed12914527af,0xa4e6fd4a713397c4,0xe1df0b8ebc4f5898,0x85f525a28e2d18e7,0xc71d13637e89a8ca,0x8c6dcdad9a89a8ac,0xf178b4635e6c69d6,0x75b35efef5734d73,0x3ea534e39c9e33f1,0x97d75143883f525a,0x44ec7b592cf463d6,0x596adac706d3ef2c,0x4e2f12b3c4924ec7,0xbd4e59ed7ef8c3c5,0xff672feaf3fe9362,0xfc2f5693837a4f56,0x93103eaf56e0c5dc,0x1041041520301041,0x58ace560c7d9a0c0,0x5cae0829f6fb063e,0xc180cd5b80c05291,0xe9fa94efaf16fbeb,0xb15efae71f899aef,0xafaea4b492151281,0xd1671562b457d605,0x395d03a2ae2a050a,0x2c4bc1408293d1d6,0x8de8a7e627a6fce2,0xfa0cfb5c1ffdae37,0xf127bce93a28e4e2,0x627f89d3badace26,0xfb12756c9c5cee77,0xab64c4bc9c5a25b2,0x4f64924924c43c92,0x4924979f924b93f5,0x29b11c570b893c2d,0x36f0bd6161efd496,0x492093b1311f88d0,0x4999131170492621,0xe4924924c449d11c,0x4e2e427627164ec4,0xe2c165361f8ac169,0xaf05c11c17a82c3c,0xe0bc0782f5256245,0x252062229208b9d2,0x493de27122924920,0x920824920b8db0dc,0x560b88382d34e0b8,0x1f82f505877c164b] := by decide +kernel
theorem a18 : Q 144 [0x18553651c,0x71765052713a4ee0,0xe5b2d4edb128b245,0x60b3bf930b727527,0x5244ae492d2252c7,0xb153ab2cd6496945,0x51031115022e0502,0xa5b5c53c2b24eef,0xa15fb5c24fc4b274,0x5a2356cb284e2713,0x966b65b6db624a64,0x8ac1676f2614e4ea,0x48a7c9937924b489,0xd267c9dcb2cb47fe,0x3bf1bf5a31eb292f,0xe58989fe27132572,0x49c8ed4ed9edfb49,0x3f529b1dc569df3b,0x3c3de13faeb24791,0xfea4b4894b48dc54,0xeac235925b115606,0x222a82e05020a5b5,0xd1bc2b24ebfa12fb,0x5c297c4bc0e42c46,0x83a65a45e09389d2,0x279b4476c5c9b6d8,0xbdb690f931b24560,0xb3ab9308f2752448,0xe492c9d5244c85d2,0xd20f153b92d20759,0xa90a0c445408b81,0x408296d714f0ac93,0xa7e843ed708ff6db,0xc159828820834b05,0xd5996f0323fe0c04,0x1441472cd2ce62c1,0x7da30d062ae0ba0d,0x2b38fbc9dc0603b1,0xcb38682b3a657110,0x607b4cf6791cefa9,0x4d26c674e79cdd27,0x1ef49ea9310fea4b] := by decide +kernel
theorem a19 : Q 152 [0x24920b,0x1d90514553b50148,0x832904194c40cb9e,0x3146d0ad4b3d27d,0xf565a157a96fa25a,0x28a2884c8688cd13,0x513506896d144872,0xd7967a26a26a0d19,0x5ca4334066a0d468,0xa3534180e20e690c,0x7aa353346633cdc,0xb857350683145145,0x14517115d42822b2,0x28a28a2f22ba8504,0x5645145e45118301,0x118a2e22e20ea446,0xe22832a341c5528,0xba456433cfd2cba7,0x584d74ea4a5a58e2,0xa75695fa5a56eb24,0xb2153a9206222a05,0xb81408296d76b85,0x649e5f433f6b84ff,0x8978924527206222,0x9208a4922e749271,0x789c4e2412410492,0x416536478ac169ef,0x5cabc170c705ea0,0xb13b82c9696c7b15,0x3b96cb344ad89c49,0xec5c4c99f0311170,0x22ed147db0381076,0x2752516c8715929e,0x72617e4ea489bc92,0x592b3bb6d23ceb2c,0xb1389d2a7db6da53,0xfb6041d89d491582,0xcf1e4c3fc994b93a,0x9226724969138f79,0x4b963965a96b1c7b,0x59659d24f67b947e,0x2712493b1c7bc6e9,0x1be474a1f6db681e,0xac7f15c0cf0f0393,0xfc0de62a712fea4b] := by decide +kernel
theorem a20 : Q 160 [0x13a7f4,0x7ece7e72fe8ce71,0xfe8cfd19ce1fd2d8,0xfdd1c2e6ff13f64,0x6339bb8cf3cf7d79,0x18ce1633c8fccc06,0x3397b80c0785fd18,0xce16337c3e1fec60,0x39b78cc66e9719e1,0x5f23e33098ce6cee,0xbaecadd11bbeba8b,0xaeba239afcd3dd45,0xde44732f469987a2,0xecae988fa22347d4,0x194d94e2b41a87f5,0x658bbcd683c07820,0x8208a0cd7c105020,0xc4410622283c8208,0x2283c83307141045,0x790503cc45c9abc,0x15c50bc658b9cd73,0x1f35490291514d3,0xc1041511b327522f,0x629347591a9246c4,0xa2294cff14f0af28,0x3f579e16fe99bec0,0x7ed5d75d77174d75,0x175d771e4d751779,0x11cc7d1a65fe8bb2,0xc45d1c5134265309,0x8ad06a07d5962d73,0x584f01e0820d2082,0x920c06038d332f0,0x410690664e0c0603,0xcd331f84c43e034c,0x26032c941a61309a,0x4068b64feec07317,0x1ea2cf3580f01e0,0x3d649ec2623628a4,0xbecc3e42660ea22a,0x288fb2ff44c43d4f,0x5128944fa91aa95e,0x8cf40ec97158ce5e,0xfe3798cc58e33d0b,0x8cfc628a28a28a2b,0xa28b88a2c1411451,0x45145141b58a0831,0xb065de08ac196b82,0x9ff05962b735824b] := by decide +kernel
theorem a21 : Q 168 [0x8208a08,0x208a08a0834b141c,0x4104196673e0a0e3,0x1171be082083018,0x538ce7940f93a78a,0x574db2e0cbe12c10,0x41065a490602ec04,0x1a582e820936b80c,0x41741a69c0bcc49,0x3dc341a6220d3098,0xcf4184c2640194d,0x9be2b01d01c06a4f,0x81b2c063270192c1,0x51065a702e0e062,0x26833d041065065a,0x41c0c47d9f383019,0x41074f1e02ec0668,0xa3c0659a6911f7c7,0xee83d9ae2bf673fe,0x379fa31ff726e48b,0x8184a151327fe852,0x60b8924cfdc12612,0x4cfbd024c2612482,0xd16ccf1582e72e0b,0x52382d960bd41631,0x70592c104105da41,0x51a67ce48301067,0xae0820a24cefe03c,0xc061313f88830992,0x834c34184c264a40,0x6536638ac0738f01,0xa8ff56580e7be032,0x5820834b05d7d96c,0x1050327ae0c04105,0x1452ce407996020b,0xa0bee9cd3ce656e1,0xa086e9a1c44169c9,0xdc060314523a9f52,0x9df5d96f7d79e7df,0x5d46f1365df5c60f,0xa92f39e0dac59e3c,0xefe02fb17620e9a6,0x73e0b3482cec1b5c,0x660ee9fd4a7839d,0xbe0c57839bfe0d45,0xf8365e0c5ffa92c1,0x41045041041c278,0xa0ba0834824e73e0,0xa0f208a08288a08a,0x2c4bc105d0410661,0xbc185393af8caf93,0x778a27d59705ef35] := by decide +kernel
theorem a22 : Q 176 [0x1451451451451451,0x5d145c45145c4517,0x43f81141c6f8228a,0x2822825305a4e0d2,0xfc1a2b82a870754d,0x9ac1258a28a2e223,0x145119228228ae8b,0x88a28a231690e282,0x28ae8a2311d29c5c,0x4511826934b70511,0x44628a0920d22824,0x82282490f568f8ac,0x874af21a9fc86cb1,0xb39ac864b145e45c,0x4474a7145e71170a,0xd228a2e22e22314,0x517527c5045c4514,0x5c45a3f8a08a0e8a,0x3822e20e045e41d4,0xeb4a2da2fbba689f,0x4ea35f35d24b2662,0x693e29312268efa1,0xf15124c4fc146924,0x9ed1291209249ec9,0x2412490412416536,0x878ac1744705a9dc,0x17a82c6ae0ba4b82,0xc9628a2ba2ba1b2d,0x8a28a2c141145171,0xe4515d81b1411457,0x450d88f02e2e2288,0xc14417dd34305115,0xd14504104505022b,0xe7c19a94dc6cff71,0xd23dc6a6f71eb133,0x5ea4ba43ca3fd1df,0x43e2cec47050da53,0xb143628a0a36760a,0x4499de2d4ed20499,0xde2e64e0cee76ebf,0x7e7a94f062bc1d0,0xdf06a67c1eb831a3,0xe0e8dfa92c514514,0x5145168ce28b88a2,0x88c5145118b8df14,0x5145171145141897,0x8228a282057cb831,0xb068be0b3dc1a178,0x2a5f07519f9ac1d6,0x8af490e9a2790e9a,0x23d203a40743fa4b,0x643a6c643c33b8e8,0x6ee301d0bc078677,0x1d09c8797f9190c0,0x70b01cc5c8643d1c,0x8c070b0190df1e43,0xa9e5fc06eb7c3fe6,0xdc741f0184c07417] := by decide +kernel
theorem a23 : Q 184 [0xd36a5f527a8f9b0d,0x45cd84d874afd0fe,0x7b9a5bbeb9a93a87,0xc4e134261384d873,0x76389d1be1bebccd,0xe5bfb4741fef4be6,0xe17e149c2fbfd9d8,0xfdfdc30bb1e1e9f4,0xe109c3c314574515,0xd14580a208a2ba2b,0xa2ba2ba2e22e30d0,0x5105115d1451458e,0x8a08a28a083c8228,0x2a2ee08b2225346a,0xe8b4fd13e3eacb3,0x4d6892c514514514,0x5171145171145c41,0x145145169fe28a28,0xa2d3dd4062a77822,0x828b069ce0b4dc13,0xdf82cb075c6b0496,0x8a28a34e736134d4,0x4da6fa25b45171b8,0xe151a8d13514647d,0x395c6680ec66a26a,0xd1a9c2938b7c2fb,0x7cc7d8dc781f8618,0x787d334266d35c51,0x45145c4574515dc2,0x8228a28ae8bc8b88,0xb85045645745118a,0x288c1241141971ec,0x1445c41cb305d141,0xd4a2e91590cf6f4e,0xb4ea9335d24b1451,0x45171145e45770a0,0x8a28a28bc8b88aee,0x14114514462f2288,0xc1241141d15f045b,0x71051c6d32b05116,0xd7734e0ea6374b4b,0xc867afa75a751c79,0xae925c92688d88d8,0xea9264a3a8d8ea8b,0x1bea24652a2c91cb,0x359235228d84a708,0xad567a7d5e708e1e,0x1a67c24b4511da28,0xd28c289a89a1344b,0x68a23ba658513426,0xbb4512d8ee5a2f9b,0x3af35135068d4fd8,0xa79b4bebfdd69999,0xb09b4c7875342613] := by decide +kernel
theorem a24 : Q 192 [0x12cb,0x5cfae3d32d6fe5f6,0x5f6c7296dc6e3a71,0x2f8979526e3f6597,0x4723a5c77d79dbcd,0x5e5df98f41b8f03f,0xea4fda6999d8fd77,0x7e63fa693d7d09fb,0x5b7924163b20a28a,0x83294a76a029106,0x52a0355780c45342,0xb4ab755afd596878,0xeaa5e89726911b22,0x3458ea9248ab1f05,0x8ec145168ff01064,0xb01aa7c062d522d0,0xad2abf579a1dfaa9,0x3a25c5b0bb1c2d5f,0xd214555a7d59f049,0xd56f072c0a476acb,0xad81c4a2c915aa9c,0xfee4bcc9d491db93,0x51f249724958fd14,0x74d524d5774a3bca,0x8a8eea1aa526d59d,0x4596aa3ac91a696d,0x23522a129c22b54f,0x9fbf579c358786a2,0xf092c5145abf8a28,0xa1b16aee293b1608,0xa28a1b1450d82283,0x3bc582282286c126,0xb61b0457eb82286f,0x904959e2ea7e08ab,0x304576f924ea5371,0x9f5dc7ab8f5718e9,0xe1750fd4968a34cb,0x56f44dab3a26a2fb,0x45675b3512d9a8fb,0x8b369f6935666bf3,0xcd35daf96f29e6c5,0x79e7aafe5bde79b1,0xcfe5bf57e9555ea9,0xfbd69dcb551d6596,0x59e2ea7eb9cb3ada,0xc8dcb3b3bc5e9de9,0xdcd1e5cf8dcb3c8e,0x3de376cfc7d9d9fa,0xa2d262b5479f3d27,0x53749ea931cbea4b] := by decide +kernel
theorem a25 : Q 200 [0x82,0x820d20bb819482e,0xc04104159a353f05,0xdca2cf90718082e8,0x34c2622088e03b1c,0xb388834e372ce6a6,0x23290194d26d5f01,0xa0dc0761749ea032,0x380c96ebaeba237,0x4d75175d75671afc,0x4d45177911a34a2e,0x9ab3444689b2b419,0x4f36d5741a0bec1e,0x6bcdea83258a28a2,0x8ae8ae8a2c141745,0x318a28ae8ae8a2c1,0x41745318ae8ae8a2,0xe20820ba298c5c45,0xc41941a41d18705d,0x16d0718ef746368b,0x53d1413a3ad3a8ff,0xcd68ea633198cc66,0x331dacd81d93198c,0xc663b59cebbecc66,0x354e794f77b76db8,0xd7ff1bf7c5ff529e,0x6da8f9e740fea4bc,0xdea3f7358a2f228a,0x28bca141145745e4,0x5745c45c45e51a2e,0x20a22f228a2f22a1,0x41145141ce782282,0x8114152a2e5afbca,0x2b69a05e5658fbcd,0x7292c51451451451,0x5d145c60a08a28a2,0x8a08a2833b04504a,0x60d73c11582ad706,0xbde0b2c7ce6b0496,0x28bc8a2ba28a28a8,0x504514514516bce2,0x8a2c1411451459e3,0x8a0ea0a2c1ae3822,0xb0559e0b2c7be6b0,0x496a579c551246a4,0x8d156292490aabbf,0x3bf06d6b08e81408,0x2b14f56ff0ad58e8,0xfcf3c3d7d5d7c4b] := by decide +kernel
theorem a26 : Q 208 [0xebaebb8ba6,0xba8baebb8f26ba8b,0xbc88d1a51765b37a,0x38a2684e361315a0,0xd10fab2ecce6b099,0x2dd75d76578ba6ba,0x8baebb8f26ba8bbc,0x88d1a5176590ba38,0xa2684ca61315a0ec,0xbfab2c92e6b09edb,0xe493dd11b1d46c75,0x493246c751b1d511,0x29194a4652a29748,0x1d4b966b2451a914,0x6c25384563343fea,0xf38491f0d95e125b,0xaebaecaf174d7517,0x5d771e4d75177911,0xa34a2ecb64f47144,0xd0994c262b41a1df,0x565d91cd613258a2,0x8a28a2bb8e141145,0x145179e755fc5045,0x14511e363f145c41,0x241145171c4b60eb,0x1b822e20e34116d0,0x7528ba5ade43427d,0x3ad2cb2179ae925b,0xaebaee25b74d7517,0x5d771e4d45177911,0xa34a2ecab34712da,0x2684ca613e63a0d0,0x8f63d484e6b0992c,0x9ca6345c9616aef8,0x5254c692093bd7b4,0x63c1d8f796948291,0xd2c5eb4b03820e24,0xa64b59c1683f2752,0x752483e4d89c925f,0x3c88f1c793799790,0xde38f26a32f3888c,0xda6911cab39717ef,0xca6ea53b1eabf0cf,0x61fb1ea40f35ea4b] := by decide +kernel
theorem a27 : Q 216 [0x489d8f69dc,0x33596596f5ac71ed,0x65967493de271249,0x38dcb3c8e7ffe476,0xcff7da0653718ae0,0x68bf81db9e07aa4c,0x99fa92e493dd11b1,0xd51d46c93246c751,0xb11b112b994a94a8,0xb1cfff5a49eb3fbd,0x1a696d1a8d454253,0x84563345beaf386d,0xbf0931e1d5248664,0xa46c39685d646748,0x9da15a146e5a146e,0x5e403d0a01c36d7,0xcb0cce76cf46e264,0x8fa126d8f892755e,0xe87686109e8743a1,0xd09a680fdb5fdadc,0xd84d1de95e136125,0xbdabc066d89ebaf0,0xd61cd84d874ae6da,0x9c6749784073df19,0x80c6683b4fda5cdd,0x1c326f91fc2fe7b4,0x7d8fdc57c2bb8610,0x9d0e109c36871451,0x45145745c45770a0,0x8a28a2e228bc8bce,0x141145145e451182,0x48228384608a0cba,0x46e0a22e20ea5174,0x8ac8689fa5974ea4,0xbf35d24b75d75dc5,0xd35d45d75dc7935d,0x45de4468d28bb2c8,0xbd1c5134271b098a,0xd06897d5964af358,0x4c96ebaebb8ba6ba,0x8bbb7775dc7935d4,0x5de4468d28bb2c89,0xd1c5134271b098ad,0x767fd5964a73584,0xc97249a2363a8d8e,0xa92648d8ea363aa2,0x25732948ca5458ec,0x5a97487d648a3522,0x8d863708ac6688fd,0x5e70d9de124fc24b] := by decide +kernel
theorem a28 : Q 224 [0x5145145c,0x4574515dc28388a2,0x8a2ba2f22e22e141,0x15915d144628a092,0x8a2e22e20cb8f60,0xe071141cf0fa5174,0x8ac868e7a75a5965,0xf35d3a8a28a2a14,0x1145145145179428,0x228a28a2e20c0450,0x6022830114154a2e,0x9ecf90f7cf4eb4f6,0xfe1ef3d3db79098a,0x3a6a92135e7558f8,0xa3aa22693ea53ecf,0x9d233d53d44c99d1,0x28948a4bd1994db0,0xf92f19ab9f58fb5f,0x1993dc676bf19e93,0xc9885d92d8544eb8,0xb92093bd781d866b,0x6b8782a5d8f6b020,0xe27524560b46b92f,0x3275249de4dadc92,0x58ae8ae8ae8a28ae,0x8a2c05104515d15d,0x1711718e9a5b15d0,0x5115d145145aefc7,0x4d14115d145041e4,0x1141525f04591129,0xa370745afe8a33f5,0x659a6b4497249ee9,0x1135493246c46c45,0x444a94a8b495d1b8,0xf6b2352351b094e1,0x158cedffe379c24e,0x786daf0e4dd14699,0x7d689a89a886d1f5,0xe11cd44d47d3d9b4,0xfb49ab3355669be3,0x29d8c57867b7bd8d,0xe79b26ff8f26e4e9,0x968b6ca124e271ed,0x6d29f596c91db624,0xa648ac168c726dde,0x4ea4935c9b63924b] := by decide +kernel
theorem a29 : Q 232 [0x8,0xa28a2134190d119a,0x26a26a0efee8a243,0xaf7d6bd135135068,0xcae5219a03354689,0xa835180e55e690c0,0x76346a668cc67acb,0x85734266a0c51451,0x4515d17115dc2822,0x8a28b88a2f22f385,0x4514511e22f2288,0xf1a5382482283811,0x41975dfc1445c41d,0x4a2e91590d60f4b2,0xe9d4aae6ba4962f2,0x2ba2f228a28a2f28,0x504515d171179c4b,0x62f28d1710511791,0x45179e4542d3fc11,0x79145067fe08a0a0,0x45054a8b96eef28a,0xd5fe8ff959654735,0xca4b14514462ba28,0x8c5c451491411457,0x45c45118b88a2316,0xb4e28228b88a2304,0xd267ee0a2288c5c4,0x511834933ef06914,0x4609208a0924345b,0x67c5643bb790d5ee,0x436594fcd643258a,0x28a28bce38504514,0x5171145c45e70a08,0xa28a09208a0e0450,0x65d7370651710752,0x8ba77643bb3d2cba,0x7529b9ae925f3c88,0xf1c79b8bf32f375f,0xc71b1ff359fa7bcb,0xce223babdd3e911c,0xb27797195e3faa2d,0xb2fbbba3dcff5659,0x4bcd7a92f0aa6c2e,0xca0a4e275cdc5c0e,0x4b23b6251648ac16,0x8f726e5e4bcc9d49,0x293924b489d8f69d,0xcb5c3d65967dac75,0x8dd654efcb3a4cfd,0xf1389249d8e59e47,0x1ef23b6d9e2fac6d,0xb1e2b577a3bee4f7,0x1fd5e651f28bea4b] := by decide +kernel
theorem a30 : R 240 7 (p [0x5e45745179145179,0x150a08a2ba2f22ba,0x2e28d17105117914,0x5179150a08a28a0e,0x73c1141408bc82a5,0x45cb7cf9456d3497,0xcbac4cd7292c1741,0x74105104140c4418,0x82e82e82e838cc6,0x631105d04152220c,0x6680e3018ab7148,0x89a5336f8e6b69fd,0x493c4d9669acd25a,0x288ec268a34a30a2,0x6a2684d468a34cb0,0xa26a2684e872d2fc,0xda079a89a8346a7e,0xa4cda7db1a38af36,0x187370e29cd099a1,0x314514517115dc45,0xc457712de1411451,0x45c45e45c45e70a0,0x8a2f2288c5e4511e,0x37bf049045065d2b,0xf051171065d7b705,0x117107528ba45643,0x48fd3ad3a95dcd74,0x92dd75d77174b66b,0xa8baebb8f26ba8bb,0xc88ef5e8d28bb2de,0x9d1c5134268b098a,0xd06917d59656f358,0x4c97249ee88d8e9a,0x8d8e9a5b524c91b1,0xd46c75444a465291,0x949b9a7514ba56ea,0x5cb359228d48a361,0x29c22b19a43f579c,0x256786f3f092dd75,0xd76578ba6ba5b45d,0x75dc7935d45de446,0x8d379745d96f1e8e,0x289a132984c56834,0x83eacbbc39ac264b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (A (s a15) (s a16)) (A (s a17) (s a18))) (A (A (s a19) (s a20)) (A (s a21) (s a22)))) (A (A (A (s a23) (s a24)) (A (s a25) (s a26))) (A (A (s a27) (s a28)) (A (s a29) (s a30))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 247 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x1,0x145146946144d44d,0x9a25b451a6584d3,0x513426896e5219a0,0x335134268d4fd427,0xa6572b36134270a0,0xf84d05d471b518ad,0xf7c57f5658279ad4,0x64b51eb8e37b1188,0xd03f12d88f12da03,0xe34e37b1188cfff1,0xd188cfdf13ef3e7a,0x713dfbdd4ef67ae2,0x3bd9e790cf1c877b,0xa7870b807a4efced,0xe995cae932fd5165,0x3e2b207157d75d75,0x4735ebaa28a28d2,0x8c21344d44d09a25,0xb451a6584d351342,0x6896e5219a033513,0x4268d4fd3af36934,0x2749d384ce7e1327,0x9a8ca6a315bef8a,0x3eacb02f35a8c96a,0x3d4d3407e9cb9b09,0xc79a5b84d2dc2680,0xcd38737f8623cd37,0x784dbcd84d199b38,0xce0fc066bf080cd5,0xc660384d3cd1e01e,0x133f33784cbe1327,0x9ea5328f158ff89,0xfeaf331f31702701,0xfd750998784c5660,0xe5fe5ee132ef09a8,0xc26a32e709eb3af8,0x1f3af81f5de5bf5c,0xe2b9a715ceb96ba8,0xc56132cfae72c7a5,0xf2bf2b72afc2f96f,0x9d7b8faf72a75194,0xfe1feb5de52ea328,0xfc2f2879a7d547aa,0x8c9fc9dd0716e4de,0x8326725f4192ba0d,0xf7d06fbe49e83d62,0xde5bd0738f4ce48e,0x47f3aefbe46efbf2,0xde83c17b87c27a67,0x22f7dfd2f9df2277,0xdf21f8b72179df20,0xf7df207c4fd62dee,0x3df7c7feedf5b87b,0x9f7dfd5f7c7dc7bc,0x79c77c75c73c71c6,0xfc6dc6bc69c67c65,0xc63c61c5fc5df4de,0x71c5bc59c57c55c5,0x3e5bc51c4fc4df09,0xc4bc49c47c45c43c,0x41c3fc3dc3bc39c3,0x7cd61ae19e18e17e,0x16facefd2f857853,0xcd384fd2f9ac25c2,0x3f11f5a5f087d570,0x7f9a7b9f9df07706,0xf067bb796fa5fd66,0x9cd60be0ae09e08e,0x7fad7b81b8179ac,0x9c07c05f500f007] := by decide +kernel
theorem a1 : Q 8 [0x228a28d,0x28c289a89a1344b6,0x8a34cb0a2896e872,0x90cd019a89a1346a,0x7ea4cda4d09d2bbe,0x6c2684e1e1a8ca6a,0x315bef8bfeacb097,0x35a8c96a3d5d2dba,0x5b75d2dbaee2e9ae,0xa2ebb5376578aebf,0x3a33573dd37775d9,0x5e3c9aea25ba1f2b,0x1e8aa3a2eca8be8e,0x27be89a138d84d71,0xc2659e46e2efab2c,0x23cd613d56fc477b,0x5b71196ef6235afb,0xd88d69c464311b0d,0x67c4733bd88e677b,0x80761acbb0c86b1e,0xf8fc385f4572184e,0xf67af7bb1f9990e1,0x7c86a2f7b21c2f90,0xef679e43367d4a65,0x8e2ba67587a6722f,0xa67d41fcd7a92d5f,0xe921abbd25b21d2a,0xdeacf480d57e901d,0x2f8eaaf4cac874c2,0x3c2faa7ccfd3a301,0xaa380e670be8ae03,0x990cd7c070be038,0x7fa5701a8790c070,0xbe033c70180cd5f5,0x2995f8ae77d4fe77,0xc89f565cef83bea4,0xb4514506890d119a,0x26a2684d195a0d4d,0xd14486a5ea4e89a8,0x9a1344b68351f948,0x6a2e680d43d1a9a0,0xc0689e690cd0990e,0x1d075be68ccd098,0xcf41d075befbe532,0xb715bef90feacb06,0xf35befbfbbefeaeb,0xaed4dd2dbaecaef6,0xe80dd45d76a6ecad,0xd76f6a0e9feea2ef,0x307f7b3d74506433,0x5fe6f6890d1a9a0c,0x8688e8ded101c5bc,0x6cabc5716e9ef16e,0x42fab2c19cd716e4,0xb96521d34cb0cbef,0xee52dfb280cda658,0x4df427296fd96921,0xc203f42643807019,0xf97c3e1fb4fb0fa,0x13a53bf529d7b8ae,0x77c5bebdd9734e6b,0xaf7d7525c07a73a6,0xfa6ba67a63e2cb69,0x7e96e95e94e93e92,0xe91fcb80fe5a43a3,0xfa3bc07ccf968df0,0x1fcb80f46749a2ff,0x2ea70be8afcb85fe,0x5c2fa27a23a1f84e,0x17e01f97c3e1a139,0xdf9db9d799f99bea,0x532a7159078b3a1b,0xa17eba82f82bea4b] := by decide +kernel
theorem a2 : Q 16 [0xd3407eb97b939a69,0x6eb1e134066b47b2,0x3c2c3e6c358e6b8f,0xc268cd69e101aafc,0x28301c03b8bb878c,0xc070a57a53c3fb70,0x76ff8501e109c308,0x4e16f7d4a65de2b2,0x571cfd5e61de1ced,0xdedcfa92dd2dba5b,0x76a6e96f16df74b6,0x884dd2dbae96dd77,0x174d2dd63a2ebaee,0x3c9a8a2ef2234694,0x5d9527d1c5134b61,0x3d4271b098ad0638,0xfab2c37cd61325a2,0x8a28d28c28a25b2d,0xa28d32c289a89a13,0x44b6136d79486680,0xcd44d09a35309b67,0xfa92e6d2684e9807,0x9d6f9b09a1385b1,0xc26d7ea38da8c56f,0xbe37fab2c35cd6a3,0x25a8f574b6e96dd2,0xdd4daddd2de33374,0xb6696dabda9dd2db,0xaebaecaf174d7512,0xd96dd771e4d75177,0x911a34a2eca91e8e,0x289a13d42653098a,0xd0636fab2c33cd61,0x3b57c71bd88c46d3,0xf888f47896e66d2e,0xd1f8d38b0d878d0e,0x87cb61761d3888ef,0x700e2383fbdc03cc,0xda1df1e17c877ba7,0x968df488cfde909f,0x2f86cfecef484c47,0xc366f667a4e1f529,0xd7796fd338cfd77e,0xb5dfa8579af525f2,0xcbfc96f9e595d93f,0x1e591f997961d4d8,0x73380fe1b0e67284,0xf9d1b0d878d0e870,0x1ec3979c586f8ea9,0xea5ea0f2c07cb8ca,0x6ffaa2eb9d8feb9c,0x5648e32f5cecb0a7,0x35ea4b34d63762f6,0x2736161f361ac734,0xb7c3a4784d99f379,0x6c2f01e684c2709b,0x1eb2f0ccfc21399,0xfa57e1b07a93a7fc,0x3cb8427cb60784fb,0xe184dbe109c39bd4,0xa734e2b23f18fd5e,0x734e13f34ebffa92,0xdd5f774b6ebaebab,0xde89a8a2ebb53765,0x6c399b0e66884dd3,0x7775d61b0cd0984d,0x177961a34e8d174d,0x80f46734f9cd3752,0x9cebaf3ceb96bceb,0x8c3eacba5f35ea4b] := by decide +kernel
theorem a3 : R 24 6 (p [0x3a5b2dbaee,0x2e9aea2ebaee3c9a,0xea2ebb537657ce8f,0x97b736b1d17af442,0x6e96f95bf455fd17,0x6580f47144d0994c,0x2661e137a72771ef,0xd59623e6b0992dda,0x9ba5bc4b6f3ef2ee,0x96cd2dbc7bc3ba5b,0x4426e96dd2d96dd7,0x6578ba5b35d2da2e,0xbaee3c9aea2e96f9,0x11a34a2eca9ce8e2,0x89a13d427a84c568,0x31e7d59622e6b099,0x2dd75d95d4ef6e80,0xdd45d75d76a6ecae,0xf6caec6eea2ef37b,0x44868a0dde60fef7,0xe8a0c874ae884d,0xda990d37d1bda203,0x8b7299838ae2dc9b,0xe2dddff5658879ae,0x2dc96e96dd2d88dd,0xddd2dfbc374b68a0,0xdd2dbaecadd95d4c,0x46efae5eea2ecadd,0x7446c9ec5eea2ef2,0x235af46956f45d95,0xd29ae888d1f507aa,0xd165fe2b41933ea,0xcb10735a0c978e37,0xb11e25b737727c69,0xc6f62311b4fe223d,0x1e2edec4ebdf4e22,0x3bd88e0fef6eceeb,0xeeae4356721dee94,0xbfa4474fedd3dd1e,0x90988dcfe9397d51,0x65ee2b25f1dfd597,0xaea1fe6bd496e96d,0xd2dbb5374b66f0dd,0x2da21374b6eba5b7,0x5dc4b6e6e6ba8bae,0xbb8f26a28bbc88d1,0xa517654b74712da2,0x684f50994c262b41,0x8ebeba87b9ac264b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 30 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x3bc738df1ae33,0xc638bf16e2bc53cc,0x7a9e27c4b88f10e1,0xfc3bcd70df91c338,0x5f0ae13c2383f06e,0xbc13ea5303e2b02,0xe03f56580735ea4b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085311443111553536 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_128707__k13

open PEqualNP.Outside.V_meta_128707__k13 in
theorem PEqualNP.Outside.V_meta_128707__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085311443111553536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085311443111553536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h9 : b ≤ 9
  · apply ExactFront.close9u3
    exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
  ·
    apply ExactFront.close10u2
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩

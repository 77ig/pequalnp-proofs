import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127599__k13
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
  | w :: ws, m => match Nat.beq m 0 with | true => [] | false => match Nat.beq (Nat.land m 1) 1 with | true => w :: maskWords ws (Nat.shiftRight m 1) | false => maskWords ws (Nat.shiftRight m 1)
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
def target : Nat := 17242012787963546176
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
def insertWordF (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => match Nat.ble w h with | true => w :: h :: t | false => h :: insertWordF w t
theorem insertWordF_eq (w : Nat) (l : List Nat) : insertWordF w l = insertWord w l := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [insertWordF, insertWord]
    cases hb : Nat.ble w h with
    | true =>
      have hle : w ≤ h := Nat.le_of_ble_eq_true hb
      simp [hle]
    | false =>
      have hnle : ¬(w ≤ h) := fun hle => by have := Nat.ble_eq_true_of_le hle; simp [hb] at this
      simp [hnle, ih]
def childFilter (a b : Nat) (ka kb : Bool) : List Nat → List Nat
  | [] => []
  | v :: vs =>
    match (ka || !Nat.beq v a) && (kb || !Nat.beq v b) with
    | true => v :: childFilter a b ka kb vs
    | false => childFilter a b ka kb vs
theorem childFilter_eq (a b : Nat) (ka kb : Bool) (l : List Nat) :
    childFilter a b ka kb l = l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)) := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    have h1 : (ka || !Nat.beq v a) = ((v != a) || ka) := by
      have : (v != a) = !Nat.beq v a := rfl
      rw [this, Bool.or_comm]
    have h2 : (kb || !Nat.beq v b) = ((v != b) || kb) := by
      have : (v != b) = !Nat.beq v b := rfl
      rw [this, Bool.or_comm]
    simp only [childFilter, List.filter_cons, h1, h2]
    cases ((v != a) || ka) && ((v != b) || kb) <;> simp [ih]
def childF (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWordF w (childFilter a b ka kb l)
theorem childF_eq (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    childF l w a b ka kb = child l w a b ka kb := by
  simp [childF, child, insertWordF_eq, childFilter_eq]
def containsNat (z : Nat) : List Nat → Bool
  | [] => false
  | v :: vs => match Nat.beq z v with | true => true | false => containsNat z vs
theorem containsNat_eq (z : Nat) (l : List Nat) : containsNat z l = l.contains z := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    have hbeq : (z == v) = Nat.beq z v := rfl
    simp only [containsNat, List.contains_cons, hbeq]
    cases Nat.beq z v <;> simp [ih]
def allowedF (d : Nat) (l : List Nat) (z : Nat) : Bool :=
  match Nat.beq z 0 with
  | true => false
  | false => match Nat.beq z d with
    | true => false
    | false => !containsNat z l
theorem allowedF_eq (d : Nat) (l : List Nat) (z : Nat) : allowedF d l z = allowed d l z := by
  have h0 : (z != 0) = !Nat.beq z 0 := rfl
  have hd : (z != d) = !Nat.beq z d := rfl
  simp only [allowedF, allowed, h0, hd, containsNat_eq]
  cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
private theorem mem_insertWord {z x : Nat} {l : List Nat} (h : x ∈ insertWord z l) : x = z ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord] at h; exact Or.inl h
  | cons a t ih =>
    simp only [insertWord] at h
    split at h
    · cases List.mem_cons.mp h with
      | inl e => exact Or.inl e
      | inr m => exact Or.inr m
    · cases List.mem_cons.mp h with
      | inl e => exact Or.inr (e ▸ List.mem_cons_self ..)
      | inr m =>
        cases ih m with
        | inl e => exact Or.inl e
        | inr mt => exact Or.inr (List.mem_cons_of_mem _ mt)
theorem insertWord_strictAsc {z : Nat} {l : List Nat} (hl : isStrictAsc l = true) (hni : z ∉ l) :
    isStrictAsc (insertWord z l) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [insertWord]
    split
    · rename_i hle
      have hne : z ≠ a := fun e => hni (e ▸ List.mem_cons_self ..)
      have hlt : z < a := Nat.lt_of_le_of_ne hle hne
      apply isStrictAsc_cons_of_lt_all _ hl
      intro x hx
      cases List.mem_cons.mp hx with
      | inl e => subst e; exact hlt
      | inr m => exact Nat.lt_trans hlt (isStrictAsc_lt_all hl x m)
    · rename_i hnle
      have hlt : a < z := Nat.lt_of_not_le hnle
      have ht_ni : z ∉ t := fun m => hni (List.mem_cons_of_mem _ m)
      apply isStrictAsc_cons_of_lt_all _ (ih (isStrictAsc_tail hl) ht_ni)
      intro x hx
      cases mem_insertWord hx with
      | inl e => subst e; exact hlt
      | inr m => exact isStrictAsc_lt_all hl x m
theorem filter_strictAsc (p : Nat → Bool) {l : List Nat} (hl : isStrictAsc l = true) :
    isStrictAsc (l.filter p) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    split
    · apply isStrictAsc_cons_of_lt_all _ (ih (isStrictAsc_tail hl))
      intro x hx
      exact isStrictAsc_lt_all hl x (List.mem_filter.mp hx).1
    · exact ih (isStrictAsc_tail hl)
theorem child_strictAsc {ws : List Nat} {z a b : Nat} {ka kb : Bool}
    (hl : isStrictAsc ws = true) (hz : z ∉ ws) : isStrictAsc (child ws z a b ka kb) = true :=
  insertWord_strictAsc (filter_strictAsc _ hl) (fun hm => hz (List.mem_filter.mp hm).1)
theorem allowed_not_mem {d z : Nat} {l : List Nat} (h : allowed d l z = true) : z ∉ l := by
  simp only [allowed, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hm
  have hc : l.contains z = true := List.contains_iff_mem.mpr hm
  rw [hc] at h
  cases h.2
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
def bitAt (w r : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem bitAt_eq (w r : Nat) : bitAt w r = w.testBit r := by
  simp [bitAt, Nat.testBit]; rfl
def successiveDropsF (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => Nat.add (match bitAt out r && !bitAt out q with | true => 1 | false => 0) (successiveDropsF out q rest)
theorem successiveDropsF_eq (out r : Nat) (xs : List Nat) : successiveDropsF out r xs = successiveDrops out r xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons q rest ih =>
    simp only [successiveDropsF, successiveDrops, bitAt_eq, ih]
    cases out.testBit r && !out.testBit q <;> rfl
def rowLeBF : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | w :: ws, r, q => (!bitAt w r || bitAt w q) && rowLeBF ws r q
def chainBF (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => bitAt d r
  | q :: xs => bitAt d r && rowLeBF ws r q && chainBF d ws q xs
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
theorem rowLeBF_eq (ws : List Nat) (r q : Nat) : rowLeBF ws r q = rowLeB ws r q := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [rowLeBF, rowLeB, bitAt_eq, ih]
theorem chainBF_eq (d : Nat) (ws : List Nat) (r : Nat) (xs : List Nat) : chainBF d ws r xs = chainB d ws r xs := by
  induction xs generalizing r with
  | nil => simp only [chainBF, chainB, bitAt_eq]
  | cons q xs ih => simp only [chainBF, chainB, bitAt_eq, rowLeBF_eq, ih]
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
def rowsF (w : Nat) : Nat := Nat.mul rowGrid (Nat.land w full)
def colsF (w : Nat) : Nat := Nat.mul (Nat.land (Nat.mul diagonalGrid (Nat.land w full)) rowGrid) full
theorem rowsF_eq (w : Nat) : rowsF w = rows w := rfl
theorem colsF_eq (w : Nat) : colsF w = cols w := rfl
def variesF (scope w : Nat) : Bool :=
  let yes := Nat.land scope w
  match Nat.beq yes 0 with
  | true => false
  | false => match Nat.beq yes scope with | true => false | false => true
private theorem variesF_eq (scope w : Nat) : variesF scope w = varies scope w := by
  have h0 : (Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0 := rfl
  have hs : (Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope := rfl
  simp only [variesF, varies]
  change (match Nat.beq (Nat.land scope w) 0 with | true => false | false => match Nat.beq (Nat.land scope w) scope with | true => false | false => true) = ((Nat.land scope w != 0) && (Nat.land scope w != scope))
  rw [h0, hs]
  cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def sensorEdgeF (a b : Nat × Nat) : Bool :=
  let shared := Nat.land a.2 b.2
  variesF shared a.1 || variesF shared b.1
private theorem sensorEdgeF_eq (a b : Nat × Nat) : sensorEdgeF a b = sensorEdge a b := by
  simp only [sensorEdgeF, sensorEdge, variesF_eq]; rfl
def polarityPartF (m : Nat) (pos : Bool) : Nat :=
  match pos with | true => Nat.land m target | false => Nat.xor m (Nat.land m target)
private theorem polarityPartF_eq (m : Nat) (pos : Bool) : polarityPartF m pos = polarityPart m pos := by
  cases pos <;> rfl
def bothSignsF (w m : Nat) : Bool :=
  variesF (polarityPartF m true) w || variesF (polarityPartF m false) w
private theorem bothSignsF_eq (w m : Nat) : bothSignsF w m = bothSigns w m := by
  simp only [bothSignsF, bothSigns, variesF_eq, polarityPartF_eq]
def allEdgeF (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: bs => sensorEdgeF a b && allEdgeF a bs
private theorem allEdgeF_eq (a : Nat × Nat) (bs : List (Nat × Nat)) : allEdgeF a bs = allEdge a bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [allEdgeF, allEdge, sensorEdgeF_eq, ih]
def allPairsF : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => allEdgeF a rest && allPairsF rest
private theorem allPairsF_eq (xs : List (Nat × Nat)) : allPairsF xs = allPairs xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [allPairsF, allPairs, allEdgeF_eq, ih]
def allBinatePairsF : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => bothSignsF a.1 a.2 && allEdgeF a rest && allBinatePairsF rest
private theorem allBinatePairsF_eq (xs : List (Nat × Nat)) : allBinatePairsF xs = allBinatePairs xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [allBinatePairsF, allBinatePairs, bothSignsF_eq, allEdgeF_eq, ih]
def collapse66 (x : Nat) : Nat :=
  let a := Nat.lor x (Nat.shiftRight x 66)
  let b := Nat.lor a (Nat.shiftRight a 132)
  let c := Nat.lor b (Nat.shiftRight b 264)
  let d := Nat.lor c (Nat.shiftRight c 528)
  let e := Nat.lor d (Nat.shiftRight d 1056)
  Nat.lor e (Nat.shiftRight e 2112)
private theorem collapse66_eq (x : Nat) : collapse66 x = collapse 66 6 x := rfl
private theorem lor_comm (a b : Nat) : a ||| b = b ||| a :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or, Bool.or_comm]
private theorem lor_assoc (a b c : Nat) : (a ||| b) ||| c = a ||| (b ||| c) :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or, Bool.or_assoc]
private theorem lor_left_comm (a b c : Nat) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [← lor_assoc, lor_comm a b, lor_assoc]
def orAll : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 ||| orAll ps
private theorem except_eq_orAll {i : Nat} {ds : List (Nat × Nat)} (h : ∀ p ∈ ds, p.1 ≠ i) :
    except i ds = orAll ds := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    have hne : (p.1 == i) = false := beq_false_of_ne (h p (List.mem_cons_self ..))
    simp only [except, orAll, hne, Bool.false_eq_true, ite_false]
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
def DifValid (ds : List (Nat × Nat)) : Prop := ∀ p ∈ ds, p.2 = rows p.1 ^^^ cols p.1
theorem difTable_valid (ws : List Nat) : DifValid (difTable ws) := by
  induction ws with
  | nil => intro p hp; cases hp
  | cons w ws ih =>
    intro p hp
    cases List.mem_cons.mp hp with
    | inl e => subst e; rfl
    | inr m => exact ih p m
def skipLt (w : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => match Nat.blt p.1 w with | true => skipLt w ps | false => p :: ps
private theorem skipLt_valid (w : Nat) {ps : List (Nat × Nat)} (h : DifValid ps) : DifValid (skipLt w ps) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    simp only [skipLt]
    split
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    · exact h
def mergeSplitMask : List (Nat × Nat) → List Nat → Nat → Nat × List (Nat × Nat)
  | _, [], _ => (0, [])
  | pds, w :: ws, m =>
    match skipLt w pds with
    | (pw, pd) :: ps =>
      match Nat.beq pw w with
      | true =>
        let r := mergeSplitMask ps ws (Nat.shiftRight m 1)
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, pd) :: r.2) | false => (Nat.lor r.1 pd, r.2)
      | false =>
        let d := Nat.xor (rows w) (cols w)
        let r := mergeSplitMask ((pw, pd) :: ps) ws (Nat.shiftRight m 1)
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2)
    | [] =>
      let d := Nat.xor (rows w) (cols w)
      let r := mergeSplitMask [] ws (Nat.shiftRight m 1)
      match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2)
private theorem mergeSplitMask_step {pds : List (Nat × Nat)} (hp : DifValid pds) (w : Nat) (ws : List Nat) (m : Nat) :
    ∃ pds', DifValid pds' ∧
      mergeSplitMask pds (w :: ws) m =
        let r := mergeSplitMask pds' ws (Nat.shiftRight m 1)
        let d := rows w ^^^ cols w
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2) := by
  have hsv := skipLt_valid w hp
  cases hsk : skipLt w pds with
  | nil => exact ⟨[], (fun _ h => nomatch h), by simp [mergeSplitMask, hsk]⟩
  | cons p ps =>
    rcases p with ⟨pw, pd⟩
    cases heq : Nat.beq pw w with
    | true =>
      have hpw : pw = w := Nat.eq_of_beq_eq_true heq
      have hpd : pd = rows w ^^^ cols w := by
        rw [← hpw]; exact hsv (pw, pd) (hsk ▸ List.mem_cons_self ..)
      exact ⟨ps, (fun q hq => hsv q (hsk ▸ List.mem_cons_of_mem _ hq)), by simp [mergeSplitMask, hsk, heq, hpd]⟩
    | false =>
      exact ⟨(pw, pd) :: ps, (hsk ▸ hsv), by simp [mergeSplitMask, hsk, heq]⟩
private theorem maskWords_zero (ws : List Nat) : maskWords ws 0 = [] := by
  cases ws <;> rfl
private theorem mergeSplitMask_spec {ws : List Nat} (hnd : ws.Nodup) :
    ∀ {pds : List (Nat × Nat)} (_hp : DifValid pds) (m : Nat),
      let r := mergeSplitMask pds ws m
      r.2.map Prod.fst = maskWords ws m ∧
      r.1 ||| orAll r.2 = orAll (difTable ws) ∧
      ∀ i ∈ maskWords ws m, r.1 ||| except i r.2 = except i (difTable ws) := by
  induction ws with
  | nil =>
    intro pds _ m
    exact ⟨rfl, by simp [mergeSplitMask, orAll, difTable], fun _ hi => nomatch hi⟩
  | cons w ws ih =>
    intro pds hp m
    obtain ⟨hw_ni, hnd_ws⟩ := List.nodup_cons.mp hnd
    obtain ⟨pds', hp', hstep⟩ := mergeSplitMask_step hp w ws m
    obtain ⟨ih_map, ih_or, ih_ex⟩ := ih hnd_ws hp' (Nat.shiftRight m 1)
    let r' := mergeSplitMask pds' ws (Nat.shiftRight m 1)
    let d := rows w ^^^ cols w
    rw [hstep]
    change
      let r := match Nat.beq (Nat.land m 1) 1 with | true => (r'.1, (w, d) :: r'.2) | false => (Nat.lor r'.1 d, r'.2)
      r.2.map Prod.fst = maskWords (w :: ws) m ∧
      r.1 ||| orAll r.2 = orAll (difTable (w :: ws)) ∧
      ∀ i ∈ maskWords (w :: ws) m, r.1 ||| except i r.2 = except i (difTable (w :: ws))
    cases hbit : Nat.beq (Nat.land m 1) 1 with
    | true =>
      have hm0 : Nat.beq m 0 = false := by
        cases hm : Nat.beq m 0 with
        | false => rfl
        | true => have h0 : m = 0 := Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
      simp only [maskWords, hm0, hbit, List.map_cons, orAll, difTable]
      refine ⟨congrArg (w :: ·) ih_map, ?_, ?_⟩
      · rw [lor_left_comm, ih_or]
      · intro i hi
        cases List.mem_cons.mp hi with
        | inl ei =>
          subst i
          simp only [except, beq_self_eq_true, ite_true]
          have hni_r : ∀ p ∈ r'.2, p.1 ≠ w := fun p hp' hpw =>
            hw_ni (maskWords_sub w (ih_map ▸ List.mem_map.mpr ⟨p, hp', hpw⟩))
          have hni_d : ∀ p ∈ difTable ws, p.1 ≠ w := fun p hp' hpw => by
            rw [difTable_eq] at hp'
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp'
            exact hw_ni (hpw ▸ hu)
          rw [except_eq_orAll hni_r, except_eq_orAll hni_d, ih_or]
        | inr mi =>
          have hne : w ≠ i := fun h => hw_ni (h ▸ maskWords_sub i mi)
          have hbf : (w == i) = false := beq_false_of_ne hne
          simp only [except, hbf, Bool.false_eq_true, ite_false]
          rw [lor_left_comm, ih_ex i mi]
    | false =>
      simp only [difTable, orAll]
      have hmw : maskWords (w :: ws) m = maskWords ws (Nat.shiftRight m 1) := by
        simp only [maskWords]
        cases hm0 : Nat.beq m 0 with
        | true =>
          have h0 : m = 0 := Nat.eq_of_beq_eq_true hm0
          subst h0
          exact (maskWords_zero ws).symm
        | false => simp only [hbit]
      rw [hmw]
      refine ⟨ih_map, ?_, ?_⟩
      · change (r'.1 ||| d) ||| orAll r'.2 = d ||| orAll (difTable ws)
        rw [lor_comm r'.1 d, lor_assoc, ih_or]
      · intro i mi
        have hne : w ≠ i := fun h => hw_ni (h ▸ maskWords_sub i mi)
        have hbf : (w == i) = false := beq_false_of_ne hne
        simp only [except, hbf, Bool.false_eq_true, ite_false]
        change (r'.1 ||| d) ||| except i r'.2 = d ||| except i (difTable ws)
        rw [lor_comm r'.1 d, lor_assoc, ih_ex i mi]
def sensFrom (pt out : Nat) : List (Nat × Nat) → Nat × List (Nat × Nat)
  | [] => (0, [])
  | (w, d) :: rest =>
    let (suf, acc) := sensFrom pt (Nat.lor out d) rest
    let ex := Nat.lor out suf
    (Nat.lor d suf, (w, Nat.land (collapse66 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
private theorem sensFrom_spec {ins ds : List (Nat × Nat)} (hnd : (ins.map Prod.fst).Nodup) :
    ∀ {out : Nat} (_h : ∀ p ∈ ins, out ||| except p.1 ins = except p.1 ds),
      (sensFrom pairTargets out ins).1 = orAll ins ∧
      (sensFrom pairTargets out ins).2 = sensList ds (ins.map Prod.fst) := by
  induction ins with
  | nil => intro out _; exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨w, d⟩
    intro out h
    obtain ⟨hw_ni, hnd_r⟩ := List.nodup_cons.mp hnd
    have hrest : ∀ q ∈ rest, (out ||| d) ||| except q.1 rest = except q.1 ds := by
      intro q hq
      have hne : w ≠ q.1 := fun heq => hw_ni (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hbf : (w == q.1) = false := beq_false_of_ne hne
      have h1 := h q (List.mem_cons_of_mem _ hq)
      simp only [except, hbf, Bool.false_eq_true, ite_false] at h1
      rw [lor_assoc, h1]
    obtain ⟨ih1, ih2⟩ := ih hnd_r hrest
    have hni_r : ∀ q ∈ rest, q.1 ≠ w := fun q hq heq => hw_ni (List.mem_map.mpr ⟨q, hq, heq⟩)
    have hex_w : out ||| orAll rest = except w ds := by
      have h0 := h (w, d) (List.mem_cons_self ..)
      simp only [except, beq_self_eq_true, ite_true] at h0
      rw [← except_eq_orAll hni_r, h0]
    simp only [sensFrom, orAll, sensList, List.map_cons]
    change (d ||| (sensFrom pairTargets (out ||| d) rest).1 = d ||| orAll rest) ∧
      ((w, collapse66 (pairTargets ^^^ (pairTargets &&& (out ||| (sensFrom pairTargets (out ||| d) rest).1))) &&& full) :: (sensFrom pairTargets (out ||| d) rest).2 = (w, sensitive ds w) :: sensList ds (rest.map Prod.fst))
    rw [ih1, ih2, hex_w, collapse66_eq]
    exact ⟨rfl, rfl⟩
def matrixCliqueF (pt : Nat) (pds : List (Nat × Nat)) (ws : List Nat) (mask budget : Nat) : Bool :=
  let (out, ins) := mergeSplitMask pds ws mask
  Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length) && allPairsF (sensFrom pt out ins).2
def binateCliqueF (pt : Nat) (pds : List (Nat × Nat)) (ws : List Nat) (mask budget : Nat) : Bool :=
  let (out, ins) := mergeSplitMask pds ws mask
  match ins with
  | [] => false
  | _ :: _ => Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length) && allBinatePairsF (sensFrom pt out ins).2
private theorem matrixCliqueF_eq {pds : List (Nat × Nat)} (hp : DifValid pds) {ws : List Nat} (hnd : isStrictAsc ws = true) (mask budget : Nat) :
    matrixCliqueF pairTargets pds ws mask budget = matrixCliqueM ws mask budget := by
  have nd := isStrictAsc_nodup hnd
  obtain ⟨hmap, _, hex⟩ := mergeSplitMask_spec nd hp mask
  have hnd_ins : ((mergeSplitMask pds ws mask).2.map Prod.fst).Nodup := by
    rw [hmap]; exact isStrictAsc_nodup (maskWords_strictAsc hnd)
  have hall : ∀ p ∈ (mergeSplitMask pds ws mask).2,
      (mergeSplitMask pds ws mask).1 ||| except p.1 (mergeSplitMask pds ws mask).2 = except p.1 (difTable ws) := by
    intro p hp'
    exact hex p.1 (hmap ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
  obtain ⟨_, hsens⟩ := sensFrom_spec hnd_ins hall
  have hlen : (mergeSplitMask pds ws mask).2.length = (maskWords ws mask).length := by
    rw [← hmap, List.length_map]
  simp only [matrixCliqueF, matrixCliqueM, hnd, Bool.true_and, allPairsF_eq, hlen, hsens, hmap]
  rfl
private theorem binateCliqueF_eq {pds : List (Nat × Nat)} (hp : DifValid pds) {ws : List Nat} (hnd : isStrictAsc ws = true) (mask budget : Nat) :
    binateCliqueF pairTargets pds ws mask budget = binateCliqueM ws mask budget := by
  have nd := isStrictAsc_nodup hnd
  obtain ⟨hmap, _, hex⟩ := mergeSplitMask_spec nd hp mask
  have hnd_ins : ((mergeSplitMask pds ws mask).2.map Prod.fst).Nodup := by
    rw [hmap]; exact isStrictAsc_nodup (maskWords_strictAsc hnd)
  have hall : ∀ p ∈ (mergeSplitMask pds ws mask).2,
      (mergeSplitMask pds ws mask).1 ||| except p.1 (mergeSplitMask pds ws mask).2 = except p.1 (difTable ws) := by
    intro p hp'
    exact hex p.1 (hmap ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
  obtain ⟨_, hsens⟩ := sensFrom_spec hnd_ins hall
  have hlen : (mergeSplitMask pds ws mask).2.length = (maskWords ws mask).length := by
    rw [← hmap, List.length_map]
  simp only [binateCliqueF, binateCliqueM, hnd, Bool.and_true, allBinatePairsF_eq]
  cases hins : (mergeSplitMask pds ws mask).2 with
  | nil =>
    have hmw : maskWords ws mask = [] := by rw [← hmap, hins]; rfl
    simp [hmw]
  | cons a rest =>
    have hmw : maskWords ws mask = a.1 :: rest.map Prod.fst := by rw [← hmap, hins]; rfl
    have hlen' : (a :: rest).length = (a.1 :: rest.map Prod.fst).length := by simp
    rw [hins] at hsens
    simp only [hmw, List.isEmpty_cons, Bool.not_false, Bool.true_and]
    rw [hsens, hlen']
    rfl
theorem matrixCliqueF_sound {pds : List (Nat × Nat)} {s : State} {mask : Nat}
    (hp : DifValid pds) (hnd : isStrictAsc s.words = true) (pass : matrixCliqueF pairTargets pds s.words mask s.bin = true) : ¬Possible full target s :=
  matrixCliqueM_sound (matrixCliqueF_eq hp hnd mask s.bin ▸ pass)
theorem binateCliqueF_sound {pds : List (Nat × Nat)} {s : State} {mask : Nat}
    (hp : DifValid pds) (hnd : isStrictAsc s.words = true) (pass : binateCliqueF pairTargets pds s.words mask s.bin = true) : ¬Possible full target s :=
  binateCliqueM_sound (binateCliqueF_eq hp hnd mask s.bin ▸ pass)
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 8 u).words 39 (rootState 8 u).bin = true := by
      change Matrix.binateCliqueM roots 39 8 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 16) (xs := [20, 22, 23]) run (by decide +kernel)
    have two : successiveDrops target 16 [20, 22, 23] = 2 := by decide +kernel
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
def gateOutF (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  match conj with | true => Nat.land (Nat.land a b) d | false => Nat.land (Nat.lor a b) d
theorem gateOutF_eq (d : Nat) (conj : Bool) (a b : Nat) : gateOutF d conj a b = gateOut d conj a b := by
  cases conj <;> rfl
def inverterF (d a : Nat) : Nat := Nat.xor d (Nat.land d a)
theorem inverterF_eq (d a : Nat) : inverterF d a = inverter d a := rfl
def failureMaskF (mono : Bool) (pos neg : Nat) : Nat :=
  match mono with | true => Nat.xor pos (Nat.land pos neg) | false => Nat.xor pos neg
theorem failureMaskF_eq (mono : Bool) (pos neg : Nat) : failureMaskF mono pos neg = failureMask mono pos neg := by
  cases mono <;> rfl
def maskF (mode : Bool) (w : Nat) : Nat := failureMaskF mode (Matrix.rowsF w) (Matrix.colsF w)
theorem maskF_eq (mode : Bool) (w : Nat) : maskF mode w = mask mode w := failureMaskF_eq mode _ _
def bankF (mode : Bool) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, maskF mode w) :: bankF mode ws
theorem bankF_eq (mode : Bool) (ws : List Nat) : bankF mode ws = bank mode ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [bankF, bank, maskF_eq, ih]
def restCombine (a b : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | p :: ps =>
    match Nat.beq p.1 a with
    | true => restCombine a b ps
    | false => match Nat.beq p.1 b with
      | true => restCombine a b ps
      | false =>
        let (cnt, msk) := restCombine a b ps
        (Nat.add cnt 1, Nat.lor p.2 msk)
theorem restCombine_eq (a b : Nat) (ds : List (Nat × Nat)) :
    restCombine a b ds = ((rest ds a b).length, combine (rest ds a b)) := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    have ha : (p.1 != a) = !Nat.beq p.1 a := rfl
    have hb : (p.1 != b) = !Nat.beq p.1 b := rfl
    simp only [rest] at ih
    simp only [restCombine, rest, List.filter_cons, ha, hb]
    cases Nat.beq p.1 a with
    | true => simpa using ih
    | false =>
      cases Nat.beq p.1 b with
      | true => simpa using ih
      | false =>
        simp only [Bool.not_false, Bool.and_self, ite_true, List.length_cons, combine, List.foldr_cons]
        rw [ih]
        rfl
def reserveF (pred : Bool) (x : Nat) := match pred with | true => x | false => 0
theorem reserveF_eq (pred : Bool) (x : Nat) : reserveF pred x = reserve pred x := by cases pred <;> rfl
def countF (n : Nat) (a b : Nat) (ka kb : Bool) :=
  Nat.add (Nat.add (Nat.add n 1) (ka && (!Nat.beq a b || kb)).toNat) (kb && !Nat.beq a b).toNat
theorem countF_eq (n a b : Nat) (ka kb : Bool) : countF n a b ka kb = count n a b ka kb := rfl
def flagsMaskF (base zmask amask bmask : Nat) (ka kb : Bool) :=
  Nat.lor (Nat.lor (Nat.lor base zmask) (reserveF ka amask)) (reserveF kb bmask)
theorem flagsMaskF_eq (base zmask amask bmask : Nat) (ka kb : Bool) :
    flagsMaskF base zmask amask bmask ka kb = flagsMask base zmask amask bmask ka kb := by
  simp only [flagsMaskF, flagsMask, reserveF_eq]; rfl
def bothFlagsF : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
def oneFlagsF : List (Bool × Bool) := [(false,false),(true,true)]
theorem bothFlagsF_eq : bothFlagsF = bothFlags := rfl
theorem oneFlagsF_eq : oneFlagsF = oneFlags := rfl
def flagsAuxF (st : Nat) (ws : List Nat) (bin inv tlen base zm : Nat) (a b : Nat × Nat) (z : Nat) (nd : Bool) : List (Bool × Bool) → List State
  | [] => []
  | k :: ks =>
    match nd && Nat.blt (Nat.add bin 1) (countF tlen a.1 b.1 k.1 k.2) with
    | true => flagsAuxF st ws bin inv tlen base zm a b z nd ks
    | false =>
      match Nat.beq (Nat.land st (flagsMaskF base zm a.2 b.2 k.1 k.2)) st with
      | false => flagsAuxF st ws bin inv tlen base zm a b z nd ks
      | true => ⟨childF ws z a.1 b.1 k.1 k.2, bin, inv⟩ :: flagsAuxF st ws bin inv tlen base zm a b z nd ks
theorem flagsAuxF_eq (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat) (pairs : List (Bool × Bool)) :
    flagsAuxF Matrix.sparseTarget ws bin inv (rest ds a.1 b.1).length (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a b z (isStrictAsc ws) pairs =
    flags ws bin inv ds a b z pairs := by
  induction pairs with
  | nil => rfl
  | cons k ks ih =>
    simp only [flagsAuxF, flags, List.filterMap_cons, countF_eq, flagsMaskF_eq, childF_eq] at ih ⊢
    cases h1 : (isStrictAsc ws && Nat.blt (bin + 1) (count (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
    | true => simpa [h1] using ih
    | false =>
      have hne : ((Matrix.sparseTarget &&& flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2) != Matrix.sparseTarget) =
          !Nat.beq (Nat.land Matrix.sparseTarget (flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2)) Matrix.sparseTarget := rfl
      cases h2 : Nat.beq (Nat.land Matrix.sparseTarget (flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2)) Matrix.sparseTarget with
      | false =>
        simp only [h2, hne, Bool.not_false, ite_true]
        exact ih
      | true =>
        simp only [h2, hne, Bool.not_true]
        exact congrArg _ ih
def flagsF (st : Nat) (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (nd : Bool) (pairs : List (Bool × Bool)) : List State :=
  let (tlen, base) := restCombine a.1 b.1 ds
  let zm := maskF (Nat.beq inv 0) z
  flagsAuxF st ws bin inv tlen base zm a b z nd pairs
theorem flagsF_eq (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat) (pairs : List (Bool × Bool)) :
    flagsF Matrix.sparseTarget ws bin inv ds a b z (isStrictAsc ws) pairs = flags ws bin inv ds a b z pairs := by
  simp only [flagsF, restCombine_eq, maskF_eq]
  exact flagsAuxF_eq ws bin inv ds a b z pairs
private theorem flagsAuxF_strictAsc {st : Nat} {ws : List Nat} {bin inv tlen base zm : Nat} {a b : Nat × Nat} {z : Nat} {nd : Bool} {pairs : List (Bool × Bool)}
    (hord : isStrictAsc ws = true) (hz : z ∉ ws) : ∀ t ∈ flagsAuxF st ws bin inv tlen base zm a b z nd pairs, isStrictAsc t.words = true := by
  induction pairs with
  | nil => intro t ht; cases ht
  | cons k ks ih =>
    intro t ht
    simp only [flagsAuxF] at ht
    split at ht
    · exact ih t ht
    · split at ht
      · exact ih t ht
      · cases List.mem_cons.mp ht with
        | inl e => subst e; simpa [childF_eq] using child_strictAsc hord hz
        | inr m => exact ih t m
def unaryLoop (st : Nat) (ws : List Nat) (bin u : Nat) (nd : Bool) (ds : List (Nat × Nat)) : List (Nat × Nat) → List State
  | [] => []
  | a :: rest =>
    let z := inverterF full a.1
    let cur := match allowedF full ws z with | true => flagsF st ws bin u ds a a z nd oneFlagsF | false => []
    cur ++ unaryLoop st ws bin u nd ds rest
theorem unaryLoop_eq (ws : List Nat) (bin u : Nat) (ds : List (Nat × Nat)) (xs : List (Nat × Nat)) :
    unaryLoop Matrix.sparseTarget ws bin u (isStrictAsc ws) ds xs =
    xs.flatMap (fun a => let z := inverter full a.1; if allowed full ws z then flags ws bin u ds a a z oneFlags else []) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    show (match allowedF full ws (inverterF full a.1) with
      | true => flagsF Matrix.sparseTarget ws bin u ds a a (inverterF full a.1) (isStrictAsc ws) oneFlagsF
      | false => []) ++ unaryLoop Matrix.sparseTarget ws bin u (isStrictAsc ws) ds rest =
      (if allowed full ws (inverter full a.1) then flags ws bin u ds a a (inverter full a.1) oneFlags else []) ++
      rest.flatMap (fun a => let z := inverter full a.1; if allowed full ws z then flags ws bin u ds a a z oneFlags else [])
    rw [inverterF_eq, allowedF_eq, oneFlagsF_eq, flagsF_eq, ih]
    cases allowed full ws (inverter full a.1) <;> rfl
private theorem unaryLoop_strictAsc {st : Nat} {ws : List Nat} {bin u : Nat} {nd : Bool} {ds xs : List (Nat × Nat)}
    (hord : isStrictAsc ws = true) : ∀ t ∈ unaryLoop st ws bin u nd ds xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht
    simp only [unaryLoop, List.mem_append] at ht
    cases ht with
    | inl h1 =>
      cases hal : allowedF full ws (inverterF full a.1) with
      | false => simp [hal] at h1
      | true =>
        simp only [hal] at h1
        rw [allowedF_eq] at hal
        exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h1
    | inr h2 => exact ih t h2
def binInner (st : Nat) (ws : List Nat) (b1 inv : Nat) (nd : Bool) (ds : List (Nat × Nat)) (a : Nat × Nat) : List (Nat × Nat) → List State
  | [] => []
  | b :: rest =>
    match Nat.blt b.1 a.1 with
    | false => binInner st ws b1 inv nd ds a rest
    | true =>
      let z0 := gateOutF full false a.1 b.1
      let c0 := match allowedF full ws z0 with | true => flagsF st ws b1 inv ds a b z0 nd bothFlagsF | false => []
      let z1 := gateOutF full true a.1 b.1
      let c1 := match allowedF full ws z1 with | true => flagsF st ws b1 inv ds a b z1 nd bothFlagsF | false => []
      c0 ++ c1 ++ binInner st ws b1 inv nd ds a rest
theorem binInner_eq (ws : List Nat) (b1 inv : Nat) (ds : List (Nat × Nat)) (a : Nat × Nat) (xs : List (Nat × Nat)) :
    binInner Matrix.sparseTarget ws b1 inv (isStrictAsc ws) ds a xs =
    xs.flatMap (fun b => if b.1 < a.1 then keepFlags.flatMap (fun op => let z := gateOut full op a.1 b.1; if allowed full ws z then flags ws b1 inv ds a b z bothFlags else []) else []) := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    simp only [binInner, List.flatMap_cons, ih]
    cases hlt : Nat.blt b.1 a.1 with
    | false =>
      have hnlt : ¬(b.1 < a.1) := fun h => Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
      simp [hnlt]
    | true =>
      have hlt' : b.1 < a.1 := blt_lt hlt
      dsimp only
      simp only [hlt', ite_true, keepFlags, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        gateOutF_eq, allowedF_eq, bothFlagsF_eq, flagsF_eq]
      cases allowed full ws (gateOut full false a.1 b.1) <;> cases allowed full ws (gateOut full true a.1 b.1) <;> simp [List.append_assoc]
private theorem binInner_strictAsc {st : Nat} {ws : List Nat} {b1 inv : Nat} {nd : Bool} {ds xs : List (Nat × Nat)} {a : Nat × Nat}
    (hord : isStrictAsc ws = true) : ∀ t ∈ binInner st ws b1 inv nd ds a xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons b rest ih =>
    intro t ht
    simp only [binInner] at ht
    cases hlt : Nat.blt b.1 a.1 with
    | false => simp only [hlt] at ht; exact ih t ht
    | true =>
      simp only [hlt, List.mem_append] at ht
      rcases ht with (h0 | h1) | h2
      · cases hal : allowedF full ws (gateOutF full false a.1 b.1) with
        | false => simp [hal] at h0
        | true =>
          simp only [hal] at h0
          rw [allowedF_eq] at hal
          exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h0
      · cases hal : allowedF full ws (gateOutF full true a.1 b.1) with
        | false => simp [hal] at h1
        | true =>
          simp only [hal] at h1
          rw [allowedF_eq] at hal
          exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h1
      · exact ih t h2
def binOuter (st : Nat) (ws : List Nat) (b1 inv : Nat) (nd : Bool) (ds : List (Nat × Nat)) : List (Nat × Nat) → List State
  | [] => []
  | a :: rest => binInner st ws b1 inv nd ds a ds ++ binOuter st ws b1 inv nd ds rest
theorem binOuter_eq (ws : List Nat) (b1 inv : Nat) (ds : List (Nat × Nat)) (xs : List (Nat × Nat)) :
    binOuter Matrix.sparseTarget ws b1 inv (isStrictAsc ws) ds xs =
    xs.flatMap (fun a => ds.flatMap (fun b => if b.1 < a.1 then keepFlags.flatMap (fun op => let z := gateOut full op a.1 b.1; if allowed full ws z then flags ws b1 inv ds a b z bothFlags else []) else [])) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [binOuter, List.flatMap_cons, binInner_eq, ih]
private theorem binOuter_strictAsc {st : Nat} {ws : List Nat} {b1 inv : Nat} {nd : Bool} {ds xs : List (Nat × Nat)}
    (hord : isStrictAsc ws = true) : ∀ t ∈ binOuter st ws b1 inv nd ds xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht
    simp only [binOuter, List.mem_append] at ht
    cases ht with
    | inl h1 => exact binInner_strictAsc hord t h1
    | inr h2 => exact ih t h2
def childrenF (s : State) : List State :=
  let st := Matrix.sparseTarget
  let nd := isStrictAsc s.words
  (match s.inv with
   | 0 => []
   | u+1 =>
     let ds := bankF (Nat.beq u 0) s.words
     unaryLoop st s.words s.bin u nd ds ds) ++
  (match s.bin with
   | 0 => []
   | b1+1 =>
     let ds := bankF (Nat.beq s.inv 0) s.words
     binOuter st s.words b1 s.inv nd ds ds)
theorem childrenF_eq (s : State) : childrenF s = children s := by
  simp only [childrenF, children]
  congr 1
  · cases hs : s.inv with
    | zero => rfl
    | succ u =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, bankF_eq]
      exact unaryLoop_eq s.words s.bin u (bank (u == 0) s.words) (bank (u == 0) s.words)
  · cases hs : s.bin with
    | zero => rfl
    | succ b1 =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, bankF_eq]
      exact binOuter_eq s.words b1 s.inv (bank (s.inv == 0) s.words) (bank (s.inv == 0) s.words)
theorem completeF {s : State} (pos : Possible full target s) :
    doneAt target s = true ∨ ∃ t ∈ childrenF s, Possible full target t := by
  rw [childrenF_eq]
  exact complete pos
theorem childrenF_strictAsc {s : State} (hord : isStrictAsc s.words = true) :
    ∀ t ∈ childrenF s, isStrictAsc t.words = true := by
  intro t ht
  simp only [childrenF, List.mem_append] at ht
  cases ht with
  | inl h1 =>
    cases hs : s.inv with
    | zero => simp [hs] at h1
    | succ u => simp only [hs] at h1; exact unaryLoop_strictAsc hord t h1
  | inr h2 =>
    cases hs : s.bin with
    | zero => simp [hs] at h2
    | succ b1 => simp only [hs] at h2; exact binOuter_strictAsc hord t h2
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def pAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: ws => pAux (Nat.lor (Nat.shiftLeft acc 64) w) ws
def p (ws : List Nat) : Nat := pAux 0 ws
inductive T8 where
  | z
  | l (v : Nat)
  | n (a0 a1 a2 a3 a4 a5 a6 a7 : T8)
def T8.get : T8 → Nat → Nat
  | T8.z, _ => 0
  | T8.l v, _ => v
  | T8.n a0 a1 a2 a3 a4 a5 a6 a7, i =>
    let j := Nat.shiftRight i 3
    match Nat.beq (Nat.land i 4) 0 with
    | true =>
      match Nat.beq (Nat.land i 2) 0 with
      | true => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a0 j | false => T8.get a1 j
      | false => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a2 j | false => T8.get a3 j
    | false =>
      match Nat.beq (Nat.land i 2) 0 with
      | true => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a4 j | false => T8.get a5 j
      | false => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a6 j | false => T8.get a7 j
abbrev Z := T8.z
abbrev L := T8.l
abbrev N := T8.n
structure Codebook where
  lengths : List Nat
  symbols : T8
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => Nat.land v 63 :: extractRows k (Nat.shiftRight v 6)
def packedHint (pt : Nat) (pds : List (Nat × Nat)) (s : State) (code : Nat) : Bool :=
  let tag := Nat.land code 3
  match Nat.beq tag 1 with
  | true => Matrix.matrixCliqueF pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
    match Nat.beq tag 3 with
    | true => Matrix.binateCliqueF pt pds s.words (Nat.shiftRight code 2) s.bin
    | false =>
      let p2 := Nat.shiftLeft 1 s.inv
      let rs := extractRows (Nat.add p2 p2) (Nat.shiftRight code 2)
      chainBF full s.words (rs.headD 0) rs.tail && Nat.ble p2 (successiveDropsF target (rs.headD 0) rs.tail)
theorem packedHint_sound {pds : List (Nat × Nat)} {s : State} {code : Nat} (hv : Matrix.DifValid pds) (hnd : isStrictAsc s.words = true) (pass : packedHint Matrix.pairTargets pds s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  dsimp only at pass
  split at pass
  · exact Matrix.matrixCliqueF_sound hv hnd pass
  · split at pass
    · exact Matrix.binateCliqueF_sound hv hnd pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have hp2 : Nat.shiftLeft 1 s.inv = 2^s.inv := by
        change 1 <<< s.inv = 2^s.inv
        simp [Nat.shiftLeft_eq]
      rw [chainBF_eq, hp2] at chain
      rw [successiveDropsF_eq, hp2] at high
      have lo := ble_le high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      exact Nat.not_lt.mpr (Nat.le_trans le lo) hi
def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && eqListNat as bs
  | _, _ => false
theorem eqListNat_eq {xs ys : List Nat} (h : eqListNat xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [eqListNat] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [eqListNat] at h
    | cons b bs =>
      simp only [eqListNat, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih h.2]
def eqOptState (o : Option State) (t : State) : Bool :=
  match o with
  | none => false
  | some s => Nat.beq s.bin t.bin && Nat.beq s.inv t.inv && eqListNat s.words t.words
theorem eqOptState_eq {o : Option State} {t : State} (h : eqOptState o t = true) : o = some t := by
  cases o with
  | none => simp [eqOptState] at h
  | some s =>
    simp only [eqOptState, Bool.and_eq_true] at h
    have hb := Nat.eq_of_beq_eq_true h.1.1
    have hu := Nat.eq_of_beq_eq_true h.1.2
    have hw := eqListNat_eq h.2
    cases s; cases t; simp_all
def edgesAux (pt : Nat) (pds : List (Nat × Nat)) (syms : T8) (next : Nat → Option State) (split ebits emask : Nat) : List State → Nat → Option Nat
  | [], s => some s
  | t :: ts, s =>
    match Nat.beq (Nat.land s 1) 0 with
    | true =>
      match packedHint pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
      | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
      | false => none
    | false =>
      match Nat.beq (Nat.land s 2) 0 with
      | true =>
        match packedHint pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
        | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
        | false => none
      | false =>
        match Nat.beq (Nat.land s 4) 0 with
        | true =>
          match packedHint pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
          | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
          | false => none
        | false =>
          let r := Nat.shiftRight s 3
          let code := Nat.land r emask
          let tail := Nat.shiftRight r ebits
          match Nat.blt code split with
          | true =>
            match eqOptState (next code) t with
            | true => edgesAux pt pds syms next split ebits emask ts tail
            | false => none
          | false =>
            match packedHint pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
            | true => edgesAux pt pds syms next split ebits emask ts tail
            | false => none
theorem edgesAux_sound {pds syms next split ebits emask ts s rest}
    (hv : Matrix.DifValid pds) (hord : ∀ t ∈ ts, isStrictAsc t.words = true)
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edgesAux Matrix.pairTargets pds syms next split ebits emask ts s = some rest) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    have ht_ord : isStrictAsc t.words = true := hord t (List.mem_cons_self ..)
    have hts_ord : ∀ z ∈ ts, isStrictAsc z.words = true := fun z hz => hord z (List.mem_cons_of_mem _ hz)
    simp only [edgesAux] at ok
    split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact packedHint_sound hv ht_ord hcut
        | inr tail => exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h => subst h; exact packedHint_sound hv ht_ord hcut
          | inr tail => exact ih hts_ord ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h => subst h; exact packedHint_sound hv ht_ord hcut
            | inr tail => exact ih hts_ord ok _ tail
          · cases ok
        · split at ok
          · split at ok
            · rename_i hfound
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact later _ _ (eqOptState_eq hfound)
              | inr tail => exact ih hts_ord ok _ tail
            · cases ok
          · split at ok
            · rename_i hcut
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact packedHint_sound hv ht_ord hcut
              | inr tail => exact ih hts_ord ok _ tail
            · cases ok
theorem rowOK_sound {pds syms next split ebits emask s code rest} (hv : Matrix.DifValid pds) (hnd_s : isStrictAsc s.words = true) (past : ∀ i t, next i = some t → ¬Possible full target t) (hnd : doneAt target s = false) (ok : edgesAux Matrix.pairTargets pds syms next split ebits emask (Fused.childrenF s) code = some rest) : ¬Possible full target s := by
  intro run
  rcases Fused.completeF run with terminal | ⟨t,mem,r⟩
  · rw [terminal] at hnd; cases hnd
  · exact edgesAux_sound hv (Fused.childrenF_strictAsc hnd_s) past ok t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : T8) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => match Nat.beq v 0 with | true => [] | false => T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: extras dictionary k (Nat.shiftRight v 9)
def insertAll : List Nat → List Nat → List Nat
  | [], acc => acc
  | w :: ws, acc => insertWordF w (insertAll ws acc)
def decodeState (dict : T8) (total code : Nat) : State :=
  let u := Nat.land code 7
  let xs := maskWords roots (Nat.land (Nat.shiftRight code 3) 63) ++ extras dict 5 (Nat.shiftRight code 9)
  ⟨insertAll xs [],Nat.sub total u,u⟩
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
def fieldsAt (pages : T8) (width i : Nat) :=
  let word := T8.get pages (Nat.shiftRight i 4)
  Nat.land (Nat.shiftRight word (Nat.mul width (Nat.land i 15))) (Nat.sub (Nat.shiftLeft 1 width) 1)
def pageBank (dict : T8) (total n width : Nat) (pages : T8) (i : Nat) : Option State :=
  match Nat.blt i n with | true => some (decodeState dict total (fieldsAt pages width i)) | false => none
def chunkAux (pt : Nat) (syms : T8) (bank next : Nat → Option State) (split ebits emask : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      match doneAt target s with
      | true => false
      | false =>
        match isStrictAsc s.words with
        | false => false
        | true =>
          match edgesAux pt (Matrix.difTable s.words) syms next split ebits emask (Fused.childrenF s) code with
          | none => false
          | some rest => chunkAux pt syms bank next split ebits emask (start+1) len rest
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) (start len code : Nat) : Bool :=
  chunkAux Matrix.pairTargets book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem chunkAuxSafe {syms bank next split ebits emask len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunkAux Matrix.pairTargets syms bank next split ebits emask start len code = true) : SafeN bank start len := by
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
        rw [hnd] at pass
        dsimp only at pass
        cases hord : isStrictAsc t.words with
        | false => simp [hord] at pass
        | true =>
          rw [hord] at pass
          dsimp only at pass
          cases he : edgesAux Matrix.pairTargets (Matrix.difTable t.words) syms next split ebits emask (Fused.childrenF t) code with
          | none => simp [he] at pass
          | some rest =>
            rw [he] at pass
            dsimp only at pass
            intro i lo hi z get
            by_cases eq : i=start
            · subst i
              rw [e] at get
              exact Option.some.inj get ▸ rowOK_sound (Matrix.difTable_valid t.words) hord later hnd he
            · exact ih pass _ (by omega) (by omega) _ get
theorem chunkSafe {book bank next split ebits len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next split ebits start len code = true) : SafeN bank start len :=
  chunkAuxSafe later pass
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  cases h : Nat.blt i n with
  | true =>
    have hlt := blt_lt h
    exact safe i (by omega) (by omega) _ get
  | false => simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def B : Codebook := ⟨[], (N (N (N (L 0xb) (L 0x2480040) (L 0x21b) (L 0x719440) (L 0x74e388) (L 0x179a480) Z Z) (N (L 0xf) (L 0x127) (L 0xa7) (L 0x181) (L 0x2384518) (L 0x279a4a4) Z Z) (N (L 0x143) (L 0xa5) (L 0x5b) (L 0x285) (L 0xb7) (L 0x135) Z Z) (N (L 0x53) (L 0x238a480) (L 0xb1) (L 0x248a384) (L 0x4400a4) (L 0x718c60) Z Z) (N (L 0x334c718) (L 0x117) (L 0xad) (L 0xb9) (L 0x334c518) (L 0x174e348) Z Z) (N (L 0x1440080) (L 0x65) (L 0x1779c60) (L 0x25c6348) (L 0x173) (L 0x2384218) Z Z) (N (L 0xc60824) (L 0x440024) (L 0x1f79c60) (L 0x518440) (L 0x481) (L 0x35b4d24) Z Z) (N (L 0x49) (L 0x249) (L 0x2718480) (L 0x6d) (L 0xf38440) Z Z Z)) (N (N (L 0x13) (L 0x37) (L 0xca0824) (L 0x74e384) (L 0xd38c60) (L 0x17db4c0) Z Z) (N (L 0x1b) (L 0x91) (L 0xc5) (L 0x221) (L 0x238a440) (L 0x2cb4544) Z Z) (N (L 0x1759440) (L 0xfbe798) (L 0x1248a0) (L 0x2c9) (L 0xc7) (L 0x185) Z Z) (N (L 0xa3) (L 0x51) (L 0x2cb6584) (L 0x119) (L 0x824184) (L 0x718d64) Z Z) (N (L 0x213) (L 0xd24040) (L 0xe3) (L 0x229) (L 0x34b4d24) (L 0x1759c48) Z Z) (N (L 0x89) (L 0x115) (L 0x1f59440) (L 0x25c6388) (L 0x199) (L 0x2498718) Z Z) (N (L 0x87) (L 0xc9) (L 0x1fbe798) (L 0x584124) (L 0x82388) (L 0x3759440) Z Z) (N (L 0x10f) (L 0x9f) (L 0x6b) (L 0x1c9) (L 0x14400a4) Z Z Z)) (N (N (L 0x7) (L 0x145) (L 0x174c32c) (L 0xc38a2c) (L 0xdb64c0) (L 0x1ca0824) Z Z) (N (L 0x33) (L 0x2c1) (L 0x34c718) (L 0x245) (L 0x279a4b4) (L 0x3344518) Z Z) (N (L 0x10b) (L 0x25) (L 0x28a384) (L 0x448288) (L 0xcb) (L 0x1a9) Z Z) (N (L 0x243) (L 0x151) (L 0xb5) (L 0x418288) (L 0xd24184) (L 0x759440) Z Z) (N (L 0x2586388) (L 0x4d) (L 0x11f) (L 0x71a480) (L 0x39) (L 0x1c60880) Z Z) (N (L 0xc3) (L 0x2384124) (L 0x2759440) (L 0x2d) (L 0x1c3) (L 0x24a4d24) Z Z) (N (L 0x440080) (L 0x124860) (L 0x25c734c) (L 0x718040) (L 0x28a380) Z Z Z) (N (L 0x129) (L 0x2380040) (L 0xbb) (L 0x225) (L 0x1559448) Z Z Z)) (N (N (L 0x23) (L 0x161) (L 0x2388248) (L 0x145974c) (L 0x1718440) (L 0x1db6ca0) Z Z) (N (L 0x63) (L 0x2f) (L 0xd24144) (L 0x25b4d24) (L 0x279a4c0) (L 0x1d) Z Z) (N (L 0x718440) (L 0xdb6480) (L 0x183) (L 0xf18440) (L 0xd9) (L 0x261) Z Z) (N (L 0x4b) (L 0x211) (L 0x13b) (L 0xf38c60) (L 0xf39c60) (L 0xc38f2c) Z Z) (N (L 0x403) (L 0xa1) (L 0x41874c) (L 0xdb6488) (L 0x71) (L 0x1c608a0) Z Z) (N (L 0x149) (L 0x824144) (L 0x55) (L 0xe9) (L 0x215) (L 0x259a480) Z Z) (N (L 0x8b) (L 0x418248) (L 0x35c6388) (L 0x718288) (L 0x34e380) Z Z Z) (N (L 0x111) (L 0x19) (L 0x14b) (L 0x291) (L 0x1758440) Z Z Z)) (N (N (L 0x43) (L 0x12b) (L 0xab) (L 0x2482388) (L 0x174e388) (L 0x248234c) Z Z) (N (L 0x27) (L 0xc1) (L 0x10d) (L 0x25b6ca0) (L 0x34f5d64) (L 0x3f) Z Z) (N (L 0x113) (L 0xd) (L 0x263) (L 0xf38ca0) (L 0x12f) (L 0x2a9) Z Z) (N (L 0x279a480) (L 0x125) (L 0x165) (L 0x258634c) (L 0xf59440) (L 0xc60880) Z Z) (N (L 0x1544124) (L 0x69) (L 0x74c32c) (L 0xdb6ca0) (L 0x77) (L 0x1d79c48) Z Z) (N (L 0x85) (L 0x95) (L 0x147) (L 0x155) (L 0x231) (L 0x259a488) Z Z) (N (L 0x2388218) (L 0x35c734c) (L 0x738c60) (L 0x79a480) (L 0x480024) Z Z Z) (N (L 0x133) (L 0x8d) (L 0x189) (L 0x411) (L 0x1759480) Z Z Z)) (N (N (L 0x103) (L 0x15) (L 0x22b) (L 0x2718440) (L 0x1db6584) (L 0x24b4d64) Z Z) (N (L 0x17) (L 0x209) (L 0x34d758) (L 0x67) (L 0x35c6348) (L 0x9d) Z Z) (N (L 0x20b) (L 0x163) (L 0x186388) (L 0x1759448) (L 0x171) (L 0x421) Z Z) (N (L 0x47) (L 0x718480) (L 0x233) (L 0x279a440) (L 0x2584124) (L 0xda6480) Z Z) (N (L 0x1c60824) (L 0x2348218) (L 0x59) (L 0x2384144) (L 0xcd) (L 0x1db5c60) Z Z) (N (L 0x105) (L 0x9b) (L 0x251) (L 0x159) (L 0x269) (L 0x25a4d24) Z Z) (N (L 0x11b) (L 0x2a1) (L 0x1559440) (L 0x24b4d24) (L 0x488248) Z Z Z) (N (L 0x141) (L 0x34c334c) (L 0x191) (L 0x501) (L 0x17594c0) Z Z Z)) (N (N (L 0x203) (L 0x281) (L 0x241) (L 0x27bcf38) (L 0x1f79440) (L 0x2798440) Z Z) (N (L 0x2b) (L 0x2586348) (L 0x174c324) (L 0x75) (L 0x4f) (L 0xd5) Z Z) (N (L 0x1f) (L 0xe1) (L 0x174e384) (L 0x1db6480) (L 0x1a1) (L 0x544180) Z Z) (N (L 0x223) (L 0x1440024) (L 0x480040) (L 0x2c8a384) (L 0x279aca0) (L 0xf18480) Z Z) (N (L 0x93) (L 0x289) (L 0xd1) (L 0x239a480) (L 0xd3) (L 0x2318480) Z Z) (N (L 0x207) (L 0x73) (L 0x32ca38) (L 0x1c1) (L 0x301) (L 0x2718544) Z Z) (N (L 0x234c718) (L 0x97) (L 0x1d79c60) (L 0x334c324) (L 0x79a4c0) Z Z Z) (N (L 0x45) (L 0x205) (L 0x24b) (L 0x34e384) (L 0x1759c60) Z Z Z)) (N (N (L 0x83) (L 0x8f) (L 0xdb6584) (L 0x2cb4d24) (L 0x2380024) (L 0x279a488) Z Z) (N (L 0x123) (L 0x283) (L 0x37db4c0) (L 0x153) (L 0xaf) (L 0xe5) Z Z) (N (L 0x107) (L 0x121) (L 0x99) (L 0x1df74c0) (L 0x218440) (L 0x718124) Z Z) (N (L 0x109) (L 0x61) (L 0xd24080) (L 0x57) (L 0x2ca0824) (L 0xf3aca0) Z Z) (N (L 0x3b) (L 0xb3) (L 0x14d) (L 0x24c334c) (L 0x137) (L 0x2359440) Z Z) (N (L 0x544124) (L 0x169) (L 0x718248) (L 0x1d1) (L 0x311) (L 0x2798718) Z Z) (N (L 0xa9) (L 0x131) (L 0x2344124) (L 0x35) (L 0xca8a2c) Z Z Z) (N (L 0x29) (L 0x31) (L 0x253) (L 0x544184) (L 0x175a480) Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xaa00aa00aa00aa00) (L 0xfefcfefcf0f0f0f0) (L 0xffffffff44444444) (L 0xececececa0a0a0a0) Z Z Z Z) (N (L 0xffffffffffff0000) (L 0x444444444c4c4c4c) (L 0xfffffafafffff0f0) (L 0x131313135f5f5f5f) Z Z Z Z) (N (L 0xc0c0c0c0c0c0c0c0) (L 0xcccc0000cccc0000) (L 0x5555555555555f5f) (L 0xaf05af05af05af05) Z Z Z Z) (N (L 0xcfcfcfcfcfcfcfcf) (L 0x10301030f0f0f0f) (L 0xaaaaaaaaaaaaa0a0) Z Z Z Z Z) (N (L 0xffccffcc00000000) (L 0xbbbbbbbbb3b3b3b3) (L 0xffffffff0f0f0f0f) Z Z Z Z Z) (N (L 0x303030303030303) (L 0x50f050f050f050f) (L 0x3030f0f03030f0f) Z Z Z Z Z) (N (L 0xa8a8a8a8a8a8a8a8) (L 0x3333333330303030) (L 0x5555555555550000) Z Z Z Z Z) (N (L 0xfffffaf0fffffaf0) (L 0xdddddddddddddddd) (L 0xafafafaf00000000) Z Z Z Z Z)) (N (N (L 0xfffffffff0f0f0f0) (L 0x55555555ffffffff) (L 0xf0f) (L 0xeeeeeaeaeeeeeaea) Z Z Z Z) (N (L 0xfcfcfcfcf0f0f0f0) (L 0xb8b8b8b8b8b8b8b8) (L 0xfffffefcfffff0f0) (L 0x151515153f3f3f3f) Z Z Z Z) (N (L 0xcccccccc00000000) (L 0xeecceecce0c0e0c0) (L 0x5555555577777777) (L 0xaf0faf0faf0f0000) Z Z Z Z) (N (L 0xeeeeeeeeeeeeeeee) (L 0xaaaaaaaaaa00aa00) (L 0xc8c8c8c8c0c0c0c0) Z Z Z Z Z) (N (L 0xeecceecc00000000) (L 0xccccc0c0ccccc0c0) (L 0x5555505055555050) Z Z Z Z Z) (N (L 0x555555555f5f5f5f) (L 0x1515151515151515) (L 0xf0f0f0f0f0fffff) Z Z Z Z Z) (N (L 0xeeeeeeeeeaeaeaea) (L 0xaaaa8888aaaa8888) (L 0x5555555555555050) Z Z Z Z Z) (N (L 0x4444444440404040) (L 0xe0e0e0e0e0e0e0e0) (L 0xafafafaf0f0f0f0f) Z Z Z Z Z)) (N (N (L 0xfffff0f0fffff0f0) (L 0xe0c0e0c0e0c0e0c0) (L 0x1f3f1f3f1f3f1f3f) (L 0xfbfbfbfbf0f0f0f0) Z Z Z Z) (N (L 0x4444444444444444) (L 0xbbbbbbbbb0b0b0b0) (L 0xaaaaaaaa) (L 0x1537153715371537) Z Z Z Z) (N (L 0xeecceecceecceecc) (L 0xffff000000000000) (L 0x5555777755557777) (L 0xafaf0000afaf0000) Z Z Z Z) (N (L 0x3030303030303030) (L 0xbb33bb33bb33bb33) (L 0xcfcfcfcfc0c0c0c0) Z Z Z Z Z) (N (L 0x8888888880808080) (L 0xf0f0f0f0fffff0f0) (L 0xbb00bb00bb00bb00) Z Z Z Z Z) (N (L 0xfffff0f0) (L 0x5757575757575757) (L 0x111111111f1f1f1f) Z Z Z Z Z) (N (L 0x474747474f4f4f4f) (L 0xaaaaaaaa88888888) (L 0x555555555555ffff) Z Z Z Z Z) (N (L 0xeaeaeaeaeaeaeaea) (L 0xeac0eac0eac0eac0) (L 0xb030b030b030b030) Z Z Z Z Z)) (N (N (L 0xf0f0f0f0f0f0f0f) (L 0xffccffccff00ff00) (L 0x8888888800000000) (L 0xffffffff0000ffff) Z Z Z Z) (N (L 0xaaaaaaaa00000000) (L 0xbbbbbbbbbfbfbfbf) (L 0x505050505050505) (L 0x5f5f50505f5f5050) Z Z Z Z) (N (L 0x7777777777777777) (L 0xffffaaaaffff0000) (L 0x575757575f5f5f5f) (L 0xafafafaf05050505) Z Z Z Z) (N (L 0xfcfcfcfc00000000) (L 0xffff0000) (L 0xf0f0f0f0f0f00000) Z Z Z Z Z) (N (L 0xf8f8f8f8f8f8f8f8) (L 0xfafafafafafafafa) (L 0xff44ff44ff44ff44) Z Z Z Z Z) (N (L 0x333333333f3f3f3f) (L 0x5f5f5f5f5f5f5f5f) (L 0x113311331f3f1f3f) Z Z Z Z Z) (N (L 0x777777777f7f7f7f) (L 0xaaaaaaaaaaaa0000) (L 0x5555575755555757) Z Z Z Z Z) (N (L 0xf0f0f0f000000000) (L 0xeecceecceac0eac0) (L 0xbbbbbababbbbbaba) Z Z Z Z Z)) (N (N (L 0x5555555555555555) (L 0xff00ff00ff00ff) (L 0xc8c8c8c8c8c8c8c8) (L 0xfffffffffffffaf0) Z Z Z Z) (N (L 0xbbbbbbbbbbbbbbbb) (L 0xfafafafaf0f0f0f0) (L 0x50505050f0f0f0f) (L 0x5f5f5f5f50505050) Z Z Z Z) (N (L 0xffffffff) (L 0xffffccccffffcccc) (L 0x7777777770707070) (L 0xafafafafafafaaaa) Z Z Z Z) (N (L 0x3f3f3f3f3f3f3f3f) (L 0x707070707070707) (L 0xf0f0f0f0f0f0ffff) Z Z Z Z Z) (N (L 0xfaf0faf0faf0faf0) (L 0xffffffff0f0f0000) (L 0xffff0f0fffff0000) Z Z Z Z Z) (N (L 0x5050505050505050) (L 0xaa88aa88aa00aa00) (L 0x153f153f153f153f) Z Z Z Z Z) (N (L 0xa0a0a0a0a0a0a0a0) (L 0xab03ab03af0faf0f) (L 0x55555f5f55555f5f) Z Z Z Z Z) (N (L 0xfefcfefcfaf0faf0) (L 0xeeeeeeeee0e0e0e0) (L 0xbbbbbbbb33333333) Z Z Z Z Z)) (N (N (L 0x8888888888888888) (L 0xf0f00000f0f0000) (L 0xccccccccccccc0c0) (L 0x50f050f050f0000) Z Z Z Z) (N (L 0xccccccccc0c0c0c0) (L 0xbbbbbbbb00000000) (L 0xc0c0c0c0c0c0c0c) (L 0x5f5f5f5f5f5f5050) Z Z Z Z) (N (L 0xaaaaaaaaa0a0a0a0) (L 0xfffffefcfffffaf0) (L 0x777777777f7f7070) (L 0xbbbbbbbbbfbfb0b0) Z Z Z Z) (N (L 0xffccffccffccffcc) (L 0x5555555550505050) (L 0xfcfcf0f0fcfcf0f0) Z Z Z Z Z) (N (L 0xffffffff55555555) (L 0xffffffff50505050) (L 0xffff5050ffff5050) Z Z Z Z Z) (N (L 0xffffffffaa00aa00) (L 0xffffffffaaaaaaaa) (L 0x1f1f1f1f1f1f1f1f) Z Z Z Z Z) (N (L 0xb8b8b8b8b0b0b0b0) (L 0xaf0faf0faf0faf0f) (L 0xaaaaa0a0aaaaa0a0) Z Z Z Z Z) (N (L 0xfffff0f000000000) (L 0xf4f4f4f4f4f4f4f4) (L 0xbbbbbbbbbabababa) Z Z Z Z Z)) (N (N (L 0x3333333333333333) (L 0xf0f0f0f00000000) (L 0xcfcfcfcfcfcfc0c0) (L 0xf0f0f0f0f0f0a00) Z Z Z Z) (N (L 0x30303030f0f0f0f) (L 0xffff0000ffff) (L 0x3333303033333030) (L 0xaf00af00af00aa00) Z Z Z Z) (N (L 0xffffaa00ffffaa00) (L 0xffffffffcccccccc) (L 0x8f8f8f8f8f8f8f8f) (L 0xff50ff50ff50ff50) Z Z Z Z) (N (L 0xfffffcfcfffff0f0) (L 0x55ff55ff55ff55ff) (L 0xfffffcfcfffffcfc) Z Z Z Z Z) (N (L 0xb0b0b0b0b0b0b0b0) (L 0xffffffffc0c0c0c0) (L 0xffffffffffffaa00) Z Z Z Z Z) (N (L 0xf0f0f0f) (L 0xffff) (L 0x333333333f3f3030) Z Z Z Z Z) (N (L 0xeecceeccaa00aa00) (L 0xbabababababababa) (L 0xaaaaa8a8aaaaa8a8) Z Z Z Z Z) (N (L 0xffffffffff00ff00) (L 0xffffccccffff0000) (L 0xeac8eac8eac8eac8) Z Z Z Z Z)) (N (N (L 0xfffffffffffff0f0) (L 0x1111111111111111) (L 0xffffc0c0ffffc0c0) (L 0x1111151511111515) Z Z Z Z) (N (L 0xfcfcfcfcfcfcfcfc) (L 0xa8a8a8a8a0a0a0a0) (L 0x33333f3f33333f3f) (L 0xaf00af00af00af00) Z Z Z Z) (N (L 0xaa88aa88aa88aa88) (L 0xfffffffffaf0faf0) (L 0xaa00aa00ffffaa00) Z Z Z Z Z) (N (L 0xf0f0f0f0f0f0000) (L 0x7070707070707070) (L 0xffffffff00000f0f) Z Z Z Z Z) (N (L 0xafafafafafafafaf) (L 0xf0f00000f0f) (L 0x1030103050f050f) Z Z Z Z Z) (N (L 0x1133113311331133) (L 0x1111111115151515) (L 0x373737373f3f3f3f) Z Z Z Z Z) (N (L 0xff55ff55ff55ff55) (L 0xcccccccc44444444) (L 0xaf0faf0faf0faa00) Z Z Z Z Z) (N (L 0x5577557755775577) (L 0xfffff0f0f0f0f0f0) (L 0xeaeaeaeac0c0c0c0) Z Z Z Z Z)))
def p9u3d0 := pageBank E 12 1 9 (L 0x1fb)
def p9u3d1 := pageBank E 11 16 16 (L (p [0x137b05fb19fb077b,0x3bb0dfb2bfa2afa,0x9f7a8bba09fa09da,0xffa0fea0bfa0bf2]))
def p9u3d2 := pageBank E 10 91 24 (N (L (p [0x5bfa180bf20017,0xfa142bf91409f914,0x9d9140ff9240b72,0x80bf2980bf20c0b,0x72145bf21417f214,0x9f11409d1000bf9])) (L (p [0x1c2bf91c09f9240f,0x6a080fea300fea0c,0xf6a040faa340fea,0x1c09e9000ff9240b,0x7a080bfa300bf200,0x4dfa0c0b7a040bb2])) (L (p [0x409ba1809fa0051,0xfa102bf924095a30,0x9da04099a1809da,0xa009da102bd90009,0xf9080ffa0c0f7a04,0xfba180fea001bfa])) (L (p [0x182afa5516fa089f,0x7a309f7a01897a04,0x9f3a189f7a248b3a,0x88bba308bba0c8b,0x3a188bba24097a08,0x9da3009fa0c095a])) (L (p [0xbfba080dfb0c0d,0x7b040db30029fa24,0x2a7a082afa302afa,0xc2b7a00b97a042b,0xba182bfa0117fa0c,0x2a7a54b87a042aba])) (L (p [0xdf7a005ffa24187b,0x818fb0085fa0011,0x7b0c197b00d17a24,0x33b0803bb0c033b])) Z Z)
def p9u3d3 := pageBank E 9 188 33 (N (N (L (p [0x80a,0xbf9060505dc8902,0x812e2101409d10c0,0xa04a88a2d0274450,0x5813e24814095198,0xa04e88a0b027440,0x4816f200080bf90,0x605bc800102ec4,0xb7f2000017f9])) (L (p [0x818,0x4f3d040127ce8062,0x67410189f7a040,0xc4f99120c228e820,0x61157400208b3a0c,0x18459d040622ee83,0x3116740000417a0,0x86fbc920c021e8,0x206011b4010809f9])) Z Z Z Z Z Z) (N (L (p [0x180a,0x4f8800b027e4902,0x812b2601409d1040,0xa04c88c050274400,0x5813b3401409d108,0xa07fc802603fe43,0x281ef208140fb10,0x14fc9226029c8,0x4016e400a00bf1])) (L (p [0x63bd12010a8e8200,0x8557418042b3a000,0x25c9d04060abe830,0x3056f408182bb200,0x2815fc8009459e80,0xa8acf4018c2a7a0,0xc02151d02152e0e8,0x303054f408182ab2])) Z Z Z Z Z Z) (N (L (p [0xc0c,0x5b9000205fe8001,0x82ef4000417b2000,0xdfc86050ade400,0x2972f208142bb100,0x5a15fc800b0afe49,0x2812f2101409d93,0xa04f8860502564,0x1028136200b409d9])) (L (p [0x10,0x19d8001344e8004,0x97e740008bfba000,0x65f9d000617fe800,0x31a2f410040db30c,0x2069980062fec80,0x1053f4000c297a0,0x214d900080a9e8,0x306054f40000577a])) Z Z Z Z Z Z) (N (L (p [0x340e,0x4f4800203fe4001,0x81ef200040fb9000,0xc07f4800517fe490,0x6014e410300af200,0x12263d000802de83,0x6016e448040b320,0x80205d9060102cc8,0xa3f210180bf2])) (L (p [0x9dbd000c379e800,0x60bdf40024847a00,0x4427d0000415e80,0x4030f6000c857a0,0x1868bd0000505e8,0x9be7400045fba])) Z Z Z Z Z Z) (L (p [0x1a,0x4fc920c039a8206,0x1dd401080fe9001,0x7b5060c03da890,0x81e5410040faa0c,0x20795040d03fa83,0x681ed468040fa22,0x40e04b4840702724,0xc03813d2081c09a9])) (L (p [0x802,0x7dd060103ce8203,0x1fd418180f6a040,0xc07d1000206fe800,0x1836f4003403b20c,0xe15bc82070aee46,0x3857d200342bf90,0xe8bfc840702764,0x10381372301c09e9])) (L (p [0x2418,0x42d004202764900,0x8123408180992002,0x804ec98040ab6410,0x20573230102bd9a0,0x815ec800417f640,0x4812f2000809d90,0x1804fc8001026e4,0x3013f2001c5ff9])) (L (p [0x10,0x4ad060c02568900,0x812741004099a0c0,0x2048d04060276830,0x3012b4081809b200,0x2804fc98040abe43,0x2056b20010b9790,0x40815dc8c040afe4,0x14057f20010415a])))
def p9u3d4 := pageBank E 8 153 40 (N (N (L (p [0x3008140f31000008,0x29f900000c297900,0x429b100401409,0x5120282c09d13028,0x2c09510028104151,0x9130140851000020,0xb790048040b3100,0x10040bb10018040b,0x3100000817f90000,0xc177900000417b1])) (L (p [0x1018bfb2001818,0xbf320000505ff900,0x50d17900100429,0xb200180429320040,0x42a3a000004573a,0x18c033a000001,0x313a000018577a20,0x8182ab23008182b,0x320018502b790008,0x502bb1000854563a])) Z Z Z Z Z Z) (N (L (p [0x20601408d1004014,0x959306014095190,0x814093120081409,0x9130081409112030,0x1409d13030140951,0x102c09d900182c,0x95900082c09b100,0x2810415990601408,0x5190081409110008,0x2c09912008140fb1])) (L (p [0x31047a,0x20847a000274,0x33a000005053a00,0x280033a000020bf,0x3a0002800d7a0008,0x185fb2000818d132])) Z Z Z Z Z Z) (L (p [0x8145fb1004004,0xb3200002c5ff900,0x100417b200180417,0x320000081bf90000,0xc1b7900003403b1,0x14577900018c,0xb793008142b3100,0x814b93100182c2b,0x7900082c2bb10000,0x1441799060140871])) (L (p [0x3068040f2200001c,0x416990601c086920,0x601c08c990081c09,0x2920081c09892068,0x1c09c9d0081c09a1,0x10040fb9001804,0xf390010180fe900,0x18180f690008180f,0xa10060145ef10000,0x1505790040300a72])) (L (p [0x1834033200001c,0x577930081c2b3930,0x301c2b6910301c2b,0xa10018342b790068,0x42bb120081c0999,0x20301c09c910301c,0x9a100103409d900,0x680409b10040300e,0x6a0019080f690040,0x40f2a2068040fa2])) (L (p [0x60105ed9000810,0x5f990030105fd900,0x417900483008,0x7900103008d90048,0x409390010040999,0x101809d9000818,0x9b100081c5fb900,0x301c5fe92008180f,0xa23008180f220000,0x345ff900103403b2])) (L (p [0x105009d9001850,0x95900085009b130,0x60102a5900001057,0x5900018c09593008,0x102b19000810b939,0x3030102b59103010,0x2bb100a0102bf800,0x274095900490808,0x59000810411a0008,0x5009911030102b91])) (L (p [0x318042a3a000260,0x2a3a003054567a30,0x8182a322008189f,0x320040308a3a0060,0x10de790049080879,0x110808d9004030,0x85a001908095900,0x4413a000810df,0x39004004091a2008,0x1809923008180912])))
def p9u3d5 := pageBank E 7 54 47 (N (L (p [0x1028ae62,0xc60102cc40000,0x13005988000002c5,0x7790060105856620,0x2018050214400004,0xa20988080081409,0x1100401058132200,0xc020b02444008140,0x820888000100429b,0x1000030085262000,0x100102cc40000802,0xbd8800018041731])) (L (p [0xd008bf62,0x20715ce40001,0x80e2bb4e010301c2,0xb2100000068aef20,0xc1a010acc600818,0xe04c08020680409,0x9100001038825303,0x4020702604010040,0xc07d0803008180f2,0x10000102a0a62000,0x20b17ec4000081a,0x1d8800018340331])) (L (p [0x2060a8ac64,0x1042021640100,0x42804c8803008500,0x91100001020ae320,0xc6010246400001,0x30049c8000301057,0x59c0206020562200,0xc28040ad60008500,0x815d80004e804091,0x900206020bf22000,0x1104e4010040c,0x4c88010301c5fa1])) (L (p [0x2800,0x20699000008505fb,0x1000010a1a262000,0x20615cc80000028,0x2bbc803008502b31])) Z Z Z Z)
def p9u3d6 := pageBank E 6 7 47 (L (p [0x21415cc4008180,0x82b888000a010575,0x8c02140205620004,0xc0715c840003402,0x2b988000082c5731]))
def p9u3d7 := pageBank E 5 1 37 (L 0x10a0105710)
def p10u2d0 := pageBank E 12 1 9 (L 0x1fa)
def p10u2d1 := pageBank E 11 26 16 (N (L (p [0x7fa077aa3faabfa,0x3dfa03fa03ba23fa,0x21fa6bfac9fa0dfa,0x35fa09f90ff90bf9])) (L (p [0xa7fa13fa,0x137a7ffa79fa05fa,0x25faaffa19faddfa])) Z Z Z Z Z Z)
def p10u2d2 := pageBank E 10 208 26 (N (N (L (p [0x1e02fe40,0x40bf10102ee4040b,0xb13802ee4440bf91,0x2fe5900bf90516,0xfe4005bf90602fe4,0x680bf91a02fc4141,0x7f90005fe5e40bf9])) (L (p [0x900ce8f,0x3ba0200ee84803,0xba5700ee83003ba2,0xe00ee80c03ba0300,0xce94403ba5500ee8,0x5c033a2500ee84c0,0x3ba1300ea824237a])) Z Z Z Z Z Z) (N (L (p [0xd03fe40,0x1bf95302fe4240b,0xf90902de4fc0bf93,0xc02fe4080bf91202,0xfe55c0bf90c02fe4,0x980bf90302fe40c0,0xb795102fe5540bf9])) (L (p [0x4f7e80,0xe5fa032ade80043,0xfa020f7e80c3d7a0,0xc7e80031f20900,0xde8fc03ba0200fe8,0x4803fa0300de8780,0x3ba5300ee82403ba])) Z Z Z Z Z Z) (N (L (p [0x3c03fe40,0x80ff91203fa4300f,0xf96e03fe40c0ff90,0x303de4780fe90103,0xfe4040fb91003fa4,0xd40ff96403fe4003,0x7f90603fe4180fe9])) (L (p [0x329de82,0x4077a03067e80c7d,0x7a0801de800117a3,0xf01de808077a0309,0x5e95c077a03065e9,0xb8077a03315ea7c0,0x77a035b5e80ca37a])) Z Z Z Z Z Z) (N (L (p [0x1e027e40,0x409f901026e44409,0xf911027644009f93,0x5027e41809f91a02,0x7e4111df919027e4,0x33f928027e4005,0x1f90903de4fc0ff9])) (L (p [0x227e80,0x15fa000576800e7,0xfa09065e82418fa0,0x9061e80819fa0206,0x3e950197a002a5e9,0x3419fa0026fe824d,0xd7a6e067c80011fa])) Z Z Z Z Z Z) (N (L (p [0x247e54,0xc09f909027e42409,0x793f027e40809f90,0x2027644809f95702,0x7e43009f96e027e4,0x108ff903025e5440,0x9f955027e4108d79])) (L (p [0x407e80,0xe9fa094e5e82013,0x7a093a5e800b5fa0,0x8015e8081dfa0207,0x7a8001dea020b7e8,0x2dfa09015e8242,0x57a02097e800ff7a])) Z Z Z Z Z Z) (L (p [0x427e80,0xc0dfa03035e8040d,0xf201036e8040db21,0x1037a8900dfa0012,0x7e81829f9000a7e4,0x835fa1a097a80c3,0x57a1a00ee800f5fa])) (L (p [0x1008fa80,0x53f9091ade8086b,0xfa121afe80c6b7a0,0x367e424c97a6406,0x7e99003ba0042fa8,0x119f909035e8f00,0xdfa02037e8300dfa])) (L (p [0x208fe80,0xcffa11067e80c23,0x7a00445e87823ea1,0x100fe84403ba001d,0xfe8003bf9000e7e8,0x821fa02087680c2,0x17a1000ee80063fa])))
def p10u2d3 := pageBank E 9 664 35 (N (N (L (p [0x902fd2000,0xc05fe401020bfc80,0xc17f9000182ef2,0x1e05fa400020bf,0x88000417b9000082,0xf6200a405ee40020,0xbf4801f817f9000,0x302fd2047902fe40,0xcf205bcbc8040bb1])) (L (p [0x7017d2000,0x22f7e400005efc84,0x8080b790909016f2,0x41202fe400fe05b,0xc801100bf9000501,0x7f2000a02f642418,0x53c810300af9002,0xa016f2004d02fe40,0xf005f4848980a79])) (L (p [0x190081372320,0x6027a4000419fc80,0x833d9000c84bd2,0x30cde4003201d,0xc800640de9091401,0x2f20428027640050,0x47fc800a08d79000,0x48a2f2003f147e40,0x428fc800a173f9])) (L (p [0x85372000,0x10a6c4002860fc80,0xfbfa000506bd4,0xa0d7280c3412b,0x50106803ba030d00,0x674007a00ee80000,0xaefc8000891f9000,0x9123d20003245e40,0x248dc8020009d9])) (L (p [0x1100774261,0x200ea80c26019d00,0x10c03ba00008c372,0x121300ca8082601d,0x50988803aa030980,0x654264300ea84c30,0x1d10980461a9000,0x885bf41211061e80,0xce0c7d0000181fa])) (L (p [0x20503b94040,0xe11fa808640ef501,0x3859e9000405af4,0xe0b7e8001c16f,0x50000855f900000a,0xbf20009075a80000,0x6dfd00024157a000,0x143f4000007fe40,0x120aad0007c155a])) Z Z) (N (L (p [0x30d016f2340,0x102ec400f405fc80,0x17f9020d017e2,0x341202f84983405f,0x8818680b71020282,0xff2002605fe40c0a,0xbbc8081417b1001,0xc02f72000905de40,0x780bfc8000817f9])) (L (p [0x6a8f72000,0xd00fc4001a01dc80,0x3403b10008037d2,0xd13fe4000027f,0xc800340de9004001,0x7f2129c02de42012,0x5bc800256379002,0xd017e2100202de40,0x81c05fc810380be9])) (L (p [0x60211ff2060,0x6025e4180846bc80,0x81809f1010301372,0x206026c4440c04f,0x48881809c9004b81,0xbf2041a027646824,0x4f48d00409b9003,0xd013b20404477640,0x4088edc8106409d9])) (L (p [0x3177f2000,0x212768004801dd00,0xbbf90203053f2,0x6060a5e4040c14d,0x88009029f9000318,0x3f200090a5e40078,0x14fc8000829f9000,0x6053f200030a7e40,0x614bc8000429f1])) (L (p [0x331006753e0,0x300ce80ca2019d00,0x27803ba003900764,0x65500ce8014e019,0xd0105c033a170900,0x674122500ce800b0,0x1dd01094039a250,0x900774003900ce80,0x269dc8104c03ba])) (L (p [0x2c,0xff20009555e40010,0x74bd000256779000,0x403af40002197e80,0x42cfc800201d6a])) Z Z) (N (L (p [0x1c0b772000,0x916de4007e2dfc80,0x85bf900060b7f2,0x6616fe400cc2d7,0xc8000c5b7900530b,0x6f2000116ee401ae,0x2ddc810180bf9030,0x3016f2020602ec40,0x4805fc810680bf9])) (L (p [0x240301fd2002,0x403fa4000c1bf481,0x340ff9030681ef2,0x1a0103ec4000c07f,0x4800241b79001e03,0x7f2000206fe40024,0xdf4800349df9000,0x6833f2000306fe40,0x60dbc800781be9])) (L (p [0x1100813b2220,0x102664003804fc81,0x4009d9100081372,0x31027e4402204e,0x4848d40979021a81,0x3b20635025640000,0x28fc848180979020,0x3013f20406027643,0xc04fc8021009f9])) (L (p [0x90081a64780,0x1036c8080206d917,0x40db2030081b64,0x601034c85c02069,0x9128040db2000c00,0x7641211035a80822,0x6f5018440d6a110,0x81b4400060efa40,0x84806ed120040db2])) (L (p [0x3980764120,0xc008e80818015d00,0x150033a002680774,0x800ee80ca6019,0xd0480c033a031f00,0x674100300ce80010,0x19d0100c033a030,0x900674ae0300ce80,0xc18019d1700c033a])) Z Z Z) (N (L (p [0x1d817e2001,0xc02fe4082005fc81,0x400bd90308016f2,0x200102ec4402205f,0x4b20300bf1640081,0x762008502fa40000,0x2dfc800985bf9003,0x3017f2006602be40,0x14c05bc808145bb1])) (L (p [0x86f72000,0x3bfe4080c07fc81,0x8180f79010301f62,0x6fe4240c07b,0x49e0180fe9020301,0xfd2180603fa40108,0x7f4818180fe9030,0x301ed2020603f840,0x40c07d4808180fa1])) (L (p [0x5500813722e0,0x1024e40408469c92,0x8040999130081372,0x2601026a400ec01d,0xc8104409d9030881,0x2b22201026e40076,0x4fc848440959003,0x3813b2220c027644,0x40847ec8f04409c9])) (L (p [0x80101af4040,0xe037a8000423fd04,0x8080d7a0206019f4,0x63e035e8001006b,0xd0100c0d7a030601,0xaf40003425e80cc4,0x6b5010040df2030,0x81ae40401036e83,0x206d9018040d3a])) (L (p [0x4000774129,0xc00ce82012019d04,0x8033a020700774,0x40e00ea8001c01d,0x50105803b2000b00,0x764120200ce82424,0x19d0104803ba003,0xf80674000a00ee80,0x1401cd000dc03ba])) Z Z Z) (N (L (p [0x250081762260,0x102ec44c0205d084,0x8e00b39021c01772,0x261c6e40c70059,0xc800040bb1090881,0x6f2041102fe400ce,0x5fc818440b79004,0x4016f23c1102fa44,0x40205f8888040bb1])) (L (p [0x170081e724a0,0x103ee44c0207d480,0x16c03b9000e01fd2,0x41003fa4082007e,0x4818400f69100081,0xf52003103fa4246a,0x7bc890d40fe9000,0x106ff200020df640,0x241bf48000c3779])) (L (p [0x3f0081372040,0x102764480204fc8f,0x409b9530081372,0x1201026e42402049,0xc8100409b9020081,0x3322401026e55c02,0x4dc8600409b92e0,0x81372020423ee40,0xc02049ca880409b9])) (L (p [0x10a7b2000,0x314de4000229dc80,0x386bea00050d7b4,0x60fe8001035b,0xd00024d97900011b,0x3f20012367e40006,0x6cbc8021419ea004,0x2807540009465e40,0x188cfc8000519b9])) (L (p [0x1862f4000,0x207e4000418f900,0xc3172000c103e2,0xe00fa8008801d,0xd0002803fa000500,0x7b400001bfe80010,0x1bd1f80c033a030,0x9006f4002100ee80,0x83c01dd01878033a])) Z Z Z) (N (L (p [0xc0081762060,0x102ce54c0205d884,0x8040bb1090081662,0x780102ec4080205d,0x8890040bb1570081,0x7625c0102ec49802,0x5d8818040bb1030,0x81662a20102ec55,0x40205d88b8040b31])) (L (p [0x30f01ed2001,0x803fa4003007f09f,0x8040fb9020081ff2,0x240103fa40c0207b,0xc8f0040fa9090081,0xe72780103ee40802,0x7dc890040fa90c0,0x81f725c0103ee40,0xc0207dc818040f39])) (L (p [0xc0211df200a,0x5025e4000404ec80,0x2009790201812b2,0x60c025e400e404f,0xc810108d590c0211,0xaf20047235e400ca,0x4bc8008409f9020,0xf013b20018027e40,0x3004f8848040979])) (L (p [0x1872f4040,0x308568003801dd01,0x4003ba020800734,0x61000ce8000431f,0xd0000c637a00008c,0x764000035fe40038,0x11f50804403aa000,0x88c7d400101dfa80,0x201df48000853f9])) (L (p [0x801830f4000,0x8061e808060c3d00,0x224197a0000226f4,0x3615e8000690b,0xc8000d6f7a00042d,0xaf400035ade40000,0xa9fc8000127f9000,0x19caf4000210be80,0x621bd0000831fa])) Z Z Z) (N (L (p [0x1a8af2065,0x102de4013c05fc81,0x9540b790010817f2,0x41e02fe40c3c05b,0xc800600bf1090081,0x6e27e0102ec40802,0x5f8890040bf1030,0x816e23c0102ec42,0x402059c810040bb9])) (L (p [0x501fd2000,0xa03f242418073c81,0x300ef9002681ff2,0x5efe40c7c07b,0xc800200f793f0181,0xef2040303de40c24,0x7b4818300f796e0,0x181ef2000347de40,0x4207f4810780fe9])) (L (p [0x209013b2007,0xf025e4008804fc80,0x2809d90039813f2,0x120c025e42418047,0xc848300879020601,0x3b2040c023e40818,0x46caa0300979002,0xa012f29a0c027640,0x9a04ec802e819f9])) (L (p [0x18eef4001,0xe1dfa800006afc80,0x243b790001077f2,0xc0efe400061db,0xc800783be9000087,0x7f200010eee40020,0x16fd0000838fa080,0x1042b40002057680,0x8200ee5010402dda])) (L (p [0x19d2f4000,0x8063e824060c3d00,0xd337a000421ad4,0x84cde800065ab,0xd00000117a000183,0xad400030b5e80010,0x12bd000003f7a000,0x1912f40003055680,0x673bd00020197a])) Z Z Z) (N (L (p [0x213015f2000,0x802fe40ca605bc84,0x80c0b79000028bf2,0x63e02de4200605b,0xc800200b793f0181,0x6f2040302de40c24,0x5bcab80c0b79030,0x6016f24c0302de40,0xcc405bccf80c0b79])) (L (p [0x142e5f2002,0x8067e4000628bc80,0xa1a779001434372,0x2800ee400b407f,0xc840080f79020701,0xfd2041603fe4002c,0x7fc80008e3f9090,0x101ef2121203da40,0x82407f4801100fe9])) (L (p [0x3a013f2000,0x107e424e804bc80,0x2441790002082f2,0x105e400b404f,0xc8003809e9000b01,0x3f2100202564081c,0x4ec8103809c9000,0x7013920416027642,0x40404ac848480979])) (L (p [0x44032f4002,0x108fa8002218f500,0x4431e21e0880754,0x3dfe82422019,0xd0104403ba003380,0x7745c1100ee80c22,0x19d00220033a170,0x880674261100ea80,0xf601dd0000877fa])) (L (p [0x5143b4000,0xa07f6400000fec80,0x125f90804830f4,0xe067a824040c3,0xd04008187a020703,0x1d40009061e808a8,0xc3d04934187a000,0x1031f4009a067a80,0x188dfc800011bf9])) Z Z Z))
def p10u2d4 := pageBank E 8 894 44 (N (N (L (p [0x1a90173900000,0x417b1000007017e,0x9000104017e90001,0x4017c9000184017,0x69000800417a1000,0x11f817d900019f81,0x759003f00417b100,0x101817e90001818,0x1769000081817a10,0x9017e9023c80,0x40bb1033c8040b31])) (L (p [0x2e018040b3126018,0x40b3103310040b3,0x19f018040b310328,0x8040b31004f0040b,0xb1032a8040b31005,0x38040b31020b8040,0xb3117090040b3109,0x128040b31002c004,0xbb102128040b912,0x5090040bb1001c80,0x40b3102098040bb1])) (L (p [0x103418f900018,0xf81b7900000201b7,0x9000100c1b790001,0x8481b6900018349d,0x7900018341979000,0x841be900010781,0xbe900018781b6900,0x103547b90001835,0x4739000003403b10,0x103403f1000183,0x40371000103403b9])) (L (p [0x18840f6900010,0x600fe900018600f6,0x900010600fe10001,0x8600f6100220040f,0xa900050040fe9000,0x50040fc900000dc0,0xfe93f018040f3903,0x90040f690010804,0xfa9020f0040fa90,0x30f0040f29080100,0x40f3902070040fa9])) (L (p [0x2008108d1900009,0x1c8d390032804093,0x909128040919002c,0x40999250900409,0x9902098040999001,0x100409b913090040,0x9a90021804099909,0x980409290209804,0x989131100409a91,0x3218040989130c00,0x409a100049d80339])) (L (p [0x10183be900018,0x183b6900008183ba,0x102120040d920001,0x18bbd90000818bb,0xb10001090039a000,0x8bbd90000004b,0xbb9020081829b103,0x81829310001090,0x29d9001200429b10,0x1018c1d9000081,0x8c1b100040082979])) (L (p [0x4804d33900010,0x4d3990009004d3b,0x9000108802ba0005,0x4c03aa000504c03,0x8a0001888033a030,0x9848032a00218480,0x3aa000000507b900,0x100461b90009004,0x61a9000180461390,0x994803aa000014,0x803aa020988802aa])) Z) (N (L (p [0x1804177100010,0x417b9000600417b,0x1000180417390004,0x8041731001e00417,0xb1000100417b1000,0x900417a100170041,0x7b1004080417b100,0x180417b10001804,0x1731000b80417310,0x1280417b1000980,0x417a1000129017b9])) (L (p [0x3f8040b3100050,0x40bb100050040b9,0x1001b8040bb1003c,0x40ba109130040a,0x3102130040ab1000,0x40040bb103298040,0xb3109018040b3103,0x1f0040b310801804,0xb3100040040b310,0x2018040b31030900,0x40b3157018040b31])) (L (p [0x2068040fb103068,0x40f3100010180fe,0x900018180f690000,0x8180fa100040081b,0x7900010381be9000,0x897f900000009,0x7f900048081b7900,0x48481b690001048,0x1be900000281be90,0x281bc9000103,0x49cf9000030c1bf9])) (L (p [0x97df900001,0xb40fe900048280f6,0x900001400fe90004,0x8280f49000f8280f,0x4900051400fc9000,0x19680f7900018580,0xf7900040480f6900,0x19100f690001828,0xf4900040300e790,0xd7b79000000,0xd797900010840ee9])) (L (p [0x3f804093900050,0x40999001b80409b,0x9003980409b10906,0x40839020600408,0x99002a0040939002,0x6804099900528040,0x9390001004099900,0x400409390201804,0x919003900409b10,0x538040939020b80,0x4091917090040939])) (L (p [0x3310040d22020b8,0x40d32002c0040db,0x202128040d92001c,0x8040d320000818d3,0xb1000106003b2000,0x1860033200000048,0x1b109088040d2202,0x88040da22e08804,0xda203088040d221,0x7088040d22000886,0x3a200048183b69])) (L (p [0x18dc033a00019,0xcc03320004030023,0xa0000224033a0001,0x80521390001adc03,0x32000000553b9000,0x527b100019c80,0x332000b838032a00,0xb828033a000b828,0x31a00000f403ba0,0x5094039a000031,0x4033a001c848033a])) Z) (N (L (p [0x4848176900010,0x4817e9000002817e,0x9000002817c90001,0x3016f9000120416,0xf900018f81779000,0x201779000100c1,0x7790001848176900,0x18301779004080c,0x1779000008417e90,0x107817e9000187,0x81769000100417f1])) (L (p [0x2a0040b3100268,0x40bb100040040b3,0x903060040b310040,0x40bb1094e0040b,0x3108048040b31080,0x10040b3102070040,0xbb102070040ba100,0x70040ba10001004,0xbdb10000004bdb10,0x9010040b31090900,0x40b3102090040bb1])) (L (p [0x2008180fa12e008,0x180fa103008180fa,0x103008180f211700,0x8180f2125008180f,0xa1000c0040fa1002,0xd8040da102120180,0xfc924008180fa100,0x10900fc90012004,0xfa9000101837e90,0x101837c9000181,0x83769000081837a1])) (L (p [0xc84803a900018,0x64033900010640de,0x900010640dc90001,0x8640d69000c8040d,0xa100000a04179000,0x194517900000a0b,0x5f10000020517900,0x1403003b10004038,0xf6900040580f790,0x70580fe9000000,0x8c3f90000038e3e9])) (L (p [0x20f004099900400,0x40999000000441b,0x9000480441390000,0x8104139000000441,0x39000700409a9000,0xb00409b108010040,0x9190207004099902,0x700409890007004,0x989020b00409910,0x9010040919090900,0x4093902090040999])) (L (p [0x1a3b900040,0x380d6a000101859e,0x90000020477a0000,0x869f9000181921,0x6902060040cb2030,0x60040d3208010040,0xd3202070040da200,0x100447b20901004,0xd32031f0040d320,0x40040d32020180,0x40d322e018040d32])) (L (p [0xf828031a00050,0x4a192001e828039,0xa00050041f990000,0x41f99000000525,0xb100000051bb9000,0x1a64033200042180,0x32a0004264033200,0x20033a0001838,0x32a000185803320,0x4048033a000007,0xc033a0001828031a])) Z) (N (L (p [0x50680be100050,0x680bc102130680af,0x1030d0480b612601,0x8680b71000109816,0xf9001300c1779020,0x81417b100130041,0x7b10300814173100,0x10e017b900018e0,0x1739000400817790,0x103817e9000000,0x875f900048081779])) (L (p [0x18840b7900010,0x600bf100018600b7,0x100070040be10022,0x40bb100050040b,0xf100050040bd1000,0xdc0bf100040040,0xb713f018040b3103,0x90040b710010804,0xbb1020f0040bb10,0x30f0040b31090600,0x40a3102060040ab1])) (L (p [0x1018e3e909010,0x180f6902060180ee,0x9031f0180f690004,0x180f6902018180f,0x6903060180f69000,0x1a100f6900018191,0xf6902008180fe103,0x8180f610200818,0xfa90c008180fa10,0x3008180f29090081,0x80f213c008180fa1])) (L (p [0x1f409d900050,0x6809c9020d004099,0x9003d00409990200,0x8111d99000026c09,0xd9020c8040999020,0xc81809c919008180,0x9a100000642df900,0x400833590001064,0x1dc900010642dd90,0x100c3359000106,0x403b900010640399])) (L (p [0x1858095900040,0x3008790201830085,0x902060108c590000,0x4179000119408,0x5900328300879000,0x108408d900010600,0x9d9000106009d100,0x441790007004,0x9c9002200409b90,0x500409d900000d,0xc09f9001080409b9])) (L (p [0x80043ba900000,0xc43be9000005853f,0x9000400853590001,0x5853d9000100c53,0x59000100453b9000,0x1004539900018045,0x33900000d41fd900,0x193f90000038,0xd9e900000019bf90,0x20d979000000,0x199790000001a9f9])) (L (p [0x4038033a00010,0x459b90004038032,0xa0205038038a0207,0x447a2020700459,0xa900001f003aa000,0x4058033200070580,0x3a2000100455b100,0x455b10004838,0x32a0004828033a0,0x4a1b2000000,0x41fb90004828031a])) Z) (N (L (p [0x530040b3100001,0x9871b9000019870b,0x900001685bf10000,0x205b7900060045b,0xb102008180bb1030,0x8180b3100010900,0xbd900120040bb100,0x1f40bf9020d004,0xbb1030d0040b310,0x3d0040bb1000000,0x817f9000000c1779])) (L (p [0x42180b6900000,0x21657900019680b7,0x100000200b790001,0x8380b6900040480b,0x79000007c0b79000,0x19100b7900018280,0xb5900040300a7900,0x2240b7900019e0,0xb6900040980a790,0x1b080b71000002,0x1457900010840af9])) (L (p [0x103837c900010,0x5837d9000100c375,0x9000100437b90001,0x43799000900437,0xa900018043739000,0x8eff9000000ce,0xf7900001dc03b102,0x8180fb10300818,0xf3100000081bf90,0xc1b79080101,0x80f69000108c0fe9])) (L (p [0x2e0081809b101030,0x108fb10300818093,0x1170081809310103,0x108d31250081809,0x91000c00409b1003,0xb0040db102088180,0x9c90308818094911,0x81809a10908818,0x94911030108fc91,0x1008180981000125,0xc0dd90000a5c0db1])) (L (p [0x1b409f900048,0x2809590006010407,0x9000003040790007,0x3009c9090103008,0x5908010300859020,0x703008c900048300,0x879022a030085909,0x268300859004d030,0x9c90004ae818790,0x528300879000103,0x8d900018380949])) (L (p [0x1028039a02080,0x38038a0208058039,0x20001870033a0201,0x840031a000100463,0xb200018046332000,0x8d7f9000000cd,0x7790000004d7b100,0xe04403aa0008804,0x63a20000044d7e90,0x7077ea000004,0xd5e900000703be9])) (L (p [0xd277900000,0x881f9000000c817,0x9000106081f10001,0x86081710000000f9,0xea00000041ff9000,0xf828035a00050041,0xfd900000041fd900,0x1910033a0001828,0x35a000000c6f7a0,0x108402ba000188,0x4033a00048055539])) Z) (N (L (p [0x10700af908010,0x400b5900010280bd,0x902080380bc90001,0x40bdd900018700b,0x7902018400b59000,0xe0040bb102080040,0xbb102080040b9103,0x80040b31000e044,0xbe900080ec0be10,0x428040ba1003300,0x40bb100330040ab1])) (L (p [0x901be900000,0x21637900040380b7,0x900010c80bf10004,0x380b6902050380b,0xc902190380be1000,0x103875e90000020b,0xd7900048380b6900,0x1b40bf10004828,0xb7900000141ff80,0x48280b59000f82,0x80b5900050141fd8])) (L (p [0x8010400f4900010,0x280fc902080580fc,0x900018700f690201,0x8400f49000e0040f,0xa902080040fa9020,0x80040f8903080040,0xf2900010c40fe900,0x18c40f6900008c4,0xfa100050d40fc90,0x3040fe9000005,0x837f900040083759])) (L (p [0x18417908010,0x180959020701809c,0x9000108c09d90901,0x180959020601808,0xd9000101809d9020,0x1818095902030108,0xd590032818097902,0x81809d10200818,0x9990c0081809b10,0x9008180931020081,0x809b102008180991])) (L (p [0x2891e900000,0x2891c90001848916,0x9000100491b90001,0x8049139000035441,0x7900040380959000,0x10c809d900040380,0x949020708c09c902,0x1903809c90004058,0x959000705809d90,0x705809c9000000,0x8415900048380949])) (L (p [0x48043b3900010,0x43bb900170043bb,0x900018043b39000b,0x8043b3900098043b,0xa9000004055f9000,0x20155a00000081,0xfd9000104065ca00,0x104059c90004040,0x2d5a000104055d90,0x18402d5a000107,0x2ba0801040031a])) (L (p [0x4838186a00040,0x38186a0004a68186,0xa000003161e90004,0x8311a79000000d23,0x7900000212379000,0xc5579000000cd,0xb7a000000c1f5900,0xd25790004218,0x186a0000020187a0,0xd9179000000,0xd697900000216b79])) Z) (N (L (p [0x18040b3100108,0x440be900088600be,0x100001ec0bf10908,0x8040b3102088040b,0xb100338040bb12e0,0x88040bb103088040,0xb3100440040b3117,0x88040b311308804,0xba1003d8040bb10,0x10ec0bf100018e,0xc0b71000f0ec0be1])) (L (p [0x18401b6900080,0x3403a1000000095e,0x900010344fd90000,0x1384ff900018344f,0x59000689c03b1000,0x244f7900000084,0xfd9000009c19f900,0xc4f59000009c,0x3b900010340de90,0x18340d69000680,0x40da1000009c0de9])) (L (p [0x18051f39020b8,0x40f3917090040f2,0x9002c0040fb90212,0x8040f9925090040f,0xa9001c8040f39020,0x98040fa900110040,0xfa903098040f2900,0x116c03b9000196c,0x33900002ec03b90,0x4cb7a9000805,0x80fe900010700ee9])) (L (p [0x2e08804099911008,0x108f991708804091,0x913088040989003d,0x8040999000107008,0xd9000e00409b9020,0x8004099900010c40,0x9d900008c409b100,0xe04409c91008804,0x98900088c409c90,0xd4417900070d,0x409c900040d40959])) (L (p [0x100429b100170,0x429b1000180429b,0x100018042931000b,0x8042931001280429,0xb10001050c1d9000,0x850c1b100000015,0x7f900000681fe900,0xf828354a0005068,0x1fc900000681fc90,0x1828354a00001f,0x403ba00000055db9])) (L (p [0x2fc31e200088,0x6081e1001084403a,0xa00000015bf90011,0x4403aa00000055b,0xb9000008477ea000,0x8d5f9000000cd,0x5790000078d5e900,0x583bf90004830,0x3a7900000843be90,0x603be9000006,0x3be1000f0043ba9])) (L (p [0x5859f900050,0x382dca00190382de,0x2000705859e90000,0x205579000003855,0xf9000003855e9000,0x893f900000012,0x9f900000241f7900,0x2929d90004828,0x1f59000007c1f590,0x1401fd9000002,0x41f5900002841fd9])) Z) (N (L (p [0x110040bb113090,0x40ba103098040b3,0x100218040bb10909,0x8040b2102098040b,0xa113110040ba1030,0x98040b2113218040,0xba100000e0f1a900,0x489870390001098,0x70b900040e00b390,0x1300c7139000480,0x40b3100010040bb1])) (L (p [0x683003b100018,0x3403390004834033,0x1001e03403b10001,0x3403b1000903403,0xa1000693803b1001,0x703403b100018340,0x3b10001834033100,0xb83403310012834,0x3b1000983403a10,0x701be9000104,0x1be900010401bc9])) (L (p [0x20b0040fb100010,0x4e3b909010040f3,0x909090040f290209,0x40fa900050040f,0xa900050040f89001,0xb8040fa902060040,0xeb900268040fb903,0x1f0040f390004004,0xf3902018040f390,0x3090040f29030600,0x40f392e018040f39])) (L (p [0x11d8039900091,0xd803b9000885809d,0x9020880409990308,0x804091900010ec09,0xd909088300859003,0x383008d900003000,0x9d9001084409c900,0x886009c90008860,0x9c11e0880409890,0x1ec09d9090880,0x4091900338040999])) (L (p [0x103829e900000,0x92bf90004808297,0x9000103028f90001,0x8f82979000002029,0x79000100c2979000,0x1830297900019882,0x969000100429f100,0x180429710001004,0x29b9000600429b10,0x18042939000480,0x42931001e00429b1])) (L (p [0x2084c03aa00208,0x4c038a000404c032,0xa0309888032a0011,0x10c03aa000980507,0xa9020986003a2030,0x9860032200218600,0x3a2000980481a102,0x980461a90011004,0x61a9030980461290,0xc00461a1000004,0x455f9000000195f9])) (L (p [0x8e1f,0x9000002059790000,0x899f900040281d,0x4a00010381fc9000,0x4038476a00010386,0x9e900040c81d6a00,0x102865ca0001038,0xe1e9000403859690,0x102859c9000108,0xc59e9000103899e9])) Z))
def p10u2d5 := pageBank E 7 549 51 (N (N (L (p [0x30082e6,0x20020041005d2400,0x8140be4800001,0x4075c90000030e0,0x2ed20008061005d2,0x4000070020bd0800,0x20800417a1000410,0x82f02000c20010,0x5c840011f8020bc8,0x80033f0041711000,0x4010302f42000c02,0x605c84000008480,0xbe480001200417a1])) (L (p [0x31381a9,0x200004e010368400,0x8480de4800012,0x3403a100100a070,0x169200081c0507f2,0x40c81c05b0800,0x2050c80bc1000008,0x70ead20000040a1,0xd7240000240a0fbc,0x9050141f58000,0x1f0283eb0000006,0x6d02dc400000c0a0,0xfac0000001f00be1])) (L (p [0x3d0081f5,0x200284a0103e2401,0xc848020794800211,0x40ea9000622008,0x1e52000004132dea,0x400000c265b94800,0x40280f49001010,0xb01e92000004103,0xf240018402c07a4,0x80020e0040ea9200,0x4100081e12000814,0x103e24208058020,0x7c080030e0040f29])) (L (p [0x5c03008526,0x2000cc4010a48400,0x105c02149880002c,0x429b1000425008,0x5322000072010a4c,0x40010042860c8800,0xf8681f49000003,0xd03e92000000015,0x5ee400007c1448a4,0x8000018289149000,0x678827200201c,0x2302524001038680,0x4e40008190380949])) (L (p [0x2260076,0x20020140e00c2800,0x1038020fc4800807,0x4472200040e008,0xd34200201c01164a,0x4001028022cc4800,0x20088c59a100040e,0x2600742000010011,0x54c4000038022ad0,0x80000100493b1000,0xa5362000012,0x107ce4000000ea0,0x1dc8000050052991])) Z Z Z) (N (L (p [0x63e0082e6,0x20000100105cc400,0x100c020b98800309,0x41721005c03008,0x2e620204060105cc,0x400105c020b98801,0x7090041721000058,0x82f6200084a010,0x5e44012848020bd0,0x80001c8041731000,0x4130082f42000044,0x105e8400184c020,0xb9080000100417b1])) (L (p [0x192ad,0x20000004a00e8400,0x89c276c800001,0x9384f5900040d138,0x72200009c2700ec,0x40018344e0188800,0x109c18d9000000,0x409eb2000006270,0x65640000084e01cc,0x80001383003b1000,0x3138063200081a,0x103684001834020,0x69080000109c0dc9])) (L (p [0x10160081e6,0x20000046100ec400,0x380271d4800001,0x2f803b100120a008,0x1e520000025003e8,0x4004828020784801,0xf050040f09001401,0x2801f0200f414010,0x3e24004048020794,0x8003050040f09000,0x6370081e52000006,0xbc00cc400b828020,0x7948017050040f09])) (L (p [0x18008774,0x2000802062ee4400,0x8025dcc800212,0x42991000401031,0x83220000100e0a5a,0x40000001c95f4800,0x20600428b100060c,0x85262002004010,0xa4c40010380214d0,0x8000010052bb1001,0x2020085262000c7c,0x10a4c4000020021,0x4988002018042931])) (L (p [0x2051c39,0x20000000e57da400,0x20142ca4800004,0x8c5969000008071,0x32d20000040a2672,0x40000382c0fe4800,0x505859c900000a,0x70ab920000640e1,0x57840000001049bc,0x800004a841e59000,0x9062c0d200003e,0x107d6400000c020,0xfac8000040045939])) Z Z Z) (N (L (p [0xa0583f9,0x101205da400,0xc140ba4800001,0x884176900040c008,0x2d62000c180105cc,0x4004008020b98800,0x20700417a1000002,0x8eb62002404010,0x5cc4004848020b90,0x80020900417a1000,0xa0082f42000014,0x105e040000dc020,0xbd080024080416b1])) (L (p [0x4a12068074,0x20000720d00cc400,0x104c1a01d0800011,0x3403a1000613068,0x6420020041006d2,0x4000008140de4800,0x104097c9000003,0xe036d2000806100,0x6d240000701a01d0,0x80020803403a1000,0x4100680702000c20,0xd00c84000000044,0xaf480000000895c9])) (L (p [0x4030c8063,0x2002004190352400,0x83223e4800201,0x8640d49000419008,0x1b42000832010360,0x4001864020690800,0x20c379000003,0x3681ed2007c14010,0x3d24001910020794,0x8003050040f49000,0x31b81ed2000842,0x103aa4001884020,0x7948008070040f29])) (L (p [0x33af,0x200001006165a400,0x1034bc800807,0x40d22000401030,0xb3420000100111cc,0x80000080234d8800,0x3008192121000401,0x31a722000004012,0x6c400000c024098,0x8009008183b21000,0x401030774200b802,0x60ee840018040c1,0xd908017008183b21])) (L (p [0x40381f49000,0x8070d2d2000010,0xa19528000008640,0xfe4800004038e169])) Z Z Z) (N (L (p [0x8200e008170,0x2000820012f64400,0x1870020598840308,0x40b1100001c1d8,0x17c20008480102e4,0x40001f40205d8801,0xf050680b4100060a,0xd0168200084c010,0x5ac401300c020b98,0x8000040381769000,0x90502ed2000000,0xb07fa0000024140,0xba480000f8281749])) (L (p [0x412068074,0x20000140d00e8400,0x281a01c080001b,0x83403a100040d270,0x5620001860d00ec,0x40018f81a0198800,0x40340331000403,0x680662000c240d0,0xc840018349c0198,0x802e018340331000,0x4170680662005c24,0xd00c840001601a0,0x1d88002128340391])) (L (p [0xb82201030130,0x288040c0423e0570,0x88040c048080110c,0x409810004014b8,0x1b220000fa010266,0x400026c0204cc800,0x4d81809c9083201,0x301302000000024,0x3d64000020320ea4,0x8000040642d59000,0x30c85ab2002004,0x1900c640010641c0,0x1c480020c8580391])) (L (p [0x20083f3,0x2000820011662400,0x40402c0189000208,0x45591000002009,0xaf620000060135cc,0x4000000386af4800,0xe0043ba9000001,0x18877420000002a1,0x4fe00000202c29ac,0x8000010a853d8000,0x30b0a6b2002004,0x114c64001058022,0x9c88002018045319])) Z Z Z Z) (N (L (p [0x8213008174,0x20104260102e0400,0x404c020590861311,0x40b21004443008,0x1742000006383c4a,0x40000204c381c800,0x40040b31004411,0x817420000423b0,0x2f840000201405ac,0x8000010141fd8000,0x4101901782000838,0x102ac4801040020,0x5888002050040b91])) (L (p [0x9050369,0x200003e0a06d2400,0x1436e4800004,0x481b69000003050,0x36920000062106da,0x40000081a01d8800,0x1834033100040d,0x600562000c1a0c0,0xcc40040081a0198,0x80020703403a1000,0x22580762000000,0x4b00ec40048081a0,0x1988009090340321])) (L (p [0x1030826,0x2400802060244420,0x70040c04c0800200,0x88c0991240401030,0x1222000802060264,0x42018040c0488841,0x7008180911080206,0x211a22019402060,0x24c402c0040c04c8,0x80020c0040991000,0x4760081b22104402,0x6026043088040c0,0x4809211008180901])) (L (p [0x41008c31,0x2000c4401184a400,0x10600230d080030c,0x461210000000c3,0x2fc2000000bf2078,0x4000000426af4800,0x108043ba9000022,0x87752000000080,0x7d640000082070e4,0x80000104099c9000,0x8080aab2000004,0x1024f2400000c202,0xaac800004028031a])) Z Z Z Z) (N (L (p [0x2e0e008164,0x2005c140102cc400,0xb82802058880001e,0x8040bb1001425008,0x172200018a0102cc,0x401c848020598800,0x2110040ab1001413,0x81742002826010,0x2e04001888020598,0x8613090040b21008,0x6120081742004ca4,0x102e84000148020,0x5d08413110040aa1])) (L (p [0xbb0081b4,0x21090020603e0400,0x10900207c4800801,0x183749000002118,0x6f92000806060dd2,0x40010040c1bd0800,0x2008183781000601,0x306e42000802060,0x3e840018040c0790,0x8000040381b69000,0x412ef2000000,0xe25fa4000024140,0xdb48000000006de9])) (L (p [0x82622008111,0x2010426010262401,0x110c0204c484130c,0x40981008618008,0x1302000000d200ce,0x40108440204c4802,0x208804098900041c,0x81132000802310,0x264400e0440204c4,0x8011008c40981001,0xe0301292000010,0x2302564000008680,0x4ec040c008180891])) (L (p [0xa008c31,0x2000c2401184a400,0x4c02acd4800009,0x804b3a9011441098,0x614010426012ce2,0x400004c0259c4800,0x32084c030a000022,0xa0f520000a4180,0xe880000600283d0,0x80020980481a1000,0x61300902420000a4,0x1186a4001088023,0x5480002080461a9])) Z Z Z Z) (N (L (p [0x120e008164,0x20024140102cc400,0x40a0fd8000905,0x40b11003e0a008,0x162200f4140102e4,0x40050040a0fc8000,0x8430040b21000008,0xaca62000c1c010,0x2c84004048020598,0x80000f8040b31000,0x60a0081622000c6e,0x102cc40019e0020,0x5908008130040a31])) (L (p [0x4011181f4,0x20008020638e8490,0x10040c0790863e00,0x8180f21001001030,0x1e42100c020603c8,0x6e018040c0790800,0x3008191f21082e01,0x301e42016002060,0x3e842128040c07c0,0x8039008180f21000,0x4180081f42000c30,0x103c8400116c020,0x6d080032d8040d21])) (L (p [0x120a008123,0x200001801100e400,0x183802048480030b,0x4091100000000b,0x1e72005c1c010242,0x400b82802048c800,0x44139000465,0x8103200007a010,0x266400108802044c,0x800a098040989008,0x6120081312000026,0x1104a4009948020,0x4c48000290040989])) (L (p [0x170083e7,0x20000ac0a00c6800,0xb828020f8c80000b,0x8041f1900000000a,0xa37200004a0107e6,0x40000e414018d000,0x58d3900000a,0x9a732000026010,0x7ea400f828260185,0xa098041f89000,0x130083f12000c14,0x1300c28000048028,0x3d480000500461a9])) Z Z Z Z) (N (L (p [0x10283fe,0x7c140102d4400,0x50040a0fe8000322,0x40b3100060a008,0x16a20000063702dc,0x4001084020558800,0x3108040b3100100c,0x81462000112010,0x2cc4004038020598,0x8008070040b21081,0x40e008170200081c,0x11d6840001f0020,0x5d0800004004bd31])) (L (p [0x806100081e1,0x20008023103e8400,0x1804620790800004,0x3837490000080b0,0x6eb2000006160dd6,0x4004008021b8c800,0x2070043789000416,0x86f22000806010,0xdc64000008ee01d8,0x8000019dc0331000,0x81181ed2103002,0x603a843060040c0,0x7909002008180f21])) (L (p [0x640e0b0138,0x200241c0c0212400,0x403818042480094d,0x300849000000002,0xe2f20000007c0272,0x400108402044c800,0x2e0033900100e,0x8123200201c010,0x24242070044604c0,0x80003e0040989001,0x16008122200382c,0x102604000008022,0x8c8009070040909])) (L (p [0xa00aa33,0x20024140107c6400,0x7c020f8c800000,0x9401f9100003d008,0x3f320000147500e6,0x4000024020f8c800,0x508041f99000075,0x83f32000006014,0x8cc4000020029198,0x8000018045531000,0x30083e32000006,0x1494c400000c02b,0x4988000018052731])) Z Z Z Z))
def p10u2d6 := pageBank E 6 177 53 (N (N (L (p [0x4,0x48020b908000c14,0x105c04000637008,0x2e42001705004172,0x1000b828020b8080,0x7a0105e840072,0x120082e420003110,0x417210000020140,0xba480000040b07f2,0x2004100082e0200,0x205004178100010,0x40023ac08000c380,0x105c840806100082,0xe020002120041781])) (L (p [0x4,0x40022a888000820,0x124e04000008150,0xa6b000000112453c,0x8000000c5429ac00,0x202c0114c440004,0x1150a7200008008,0x1859210000020023,0x498800201c010a48,0x400000e00a574200,0x8070d0094808070,0x446048081038023,0x40260000a4180081,0x3020000040d00958])) Z Z Z Z Z Z) (N (L (p [0x200a0fac0002014,0x102c44000401028,0x3f2000000482c1f6,0x800000000033f400,0x24140b07d200000,0x1f0583e900000000,0x2867c8000000c160,0xfa4000201c0105c8,0x400120a0082e4200,0x82c1fa000048,0x28020b808007c140,0x105c04007a0a0082,0xf02000a0082c1f80])) (L (p [0x5c14758c800002e,0x7507c64000039008,0x3e32001f098041f0,0x9000184c020f8480,0x7c1401184240006,0xa008c212008a098,0x4b309000184c025,0x9848000030015668,0x4000052009034200,0x8a20804610900019,0x402308480000101,0x24d240000080083,0xe320002081300381])) Z Z Z Z Z Z) (N (L (p [0xf,0x8040a0f88000f402,0x507e40000601028,0x3e200017008141f3,0x2b0280205888b,0x828020507c40004a,0x10283f200039050,0x40b1100098040a0,0xfd00f828260102c0,0x42826010283f0006,0xa098040b0100098,0x40a59d045104260,0x102c050426010296,0x7000641098040b01])) (L (p [0x20640fa48000010,0xa38524000000073,0x5ad2000004028994,0x90000038540fe400,0x201c0107c240010,0xe008d2420000070,0x55f290004028022,0xc848002002231648,0x400100e260064200,0x205130038100000,0x2002499880025420,0x1078640000000b9d,0x67200002b0041f19])) Z Z Z Z Z Z) (N (L (p [0x1,0x9c0206c08000c4e,0x103404000424068,0x7020008070141f4,0x800040286405a080,0x8640507f000000,0x8050ea920000010,0xe81fc8000f8040a0,0xfa80000c020507d4,0x20140e008160204,0xe008141f8000040,0x38023a9080008140,0x11d6040012010283,0xe60120a008141f10])) (L 0x392d69) Z Z Z Z Z Z) (L (p [0x1,0x8881a01908000010,0xa06d24000008081,0x2e92100208034030,0x100010281a01c080,0x8204b00e040006,0x1c06806420403080,0x3403010000020044,0xaa48000000021b72,0x40000020192a9200,0x112803a100000,0x89401c080000064,0xa00c8400064e1380,0x6220003138300311])) (L (p [0x4,0x381a01908000010,0x4b00cc400000e258,0x742000905034032,0x100000006c01d080,0x24140d00c04003e,0xa06806020000050,0xd80381001e8281a0,0x1c080020240d00c8,0x400060a068060200,0x31b8340321000b8,0x281a01908005c140,0xd00c0400003d0680,0x7420039090340321])) (L (p [0x1c,0x8280207848000010,0x1030d2400100a008,0x1e1210100b0040f0,0x10001040c201c080,0x201c010dc240010,0x160086e220008008,0x8c0f210000020461,0xba48400802060dc0,0x40004011186f0204,0x300818370100000,0x1236b480000120,0xa1b5240000000f8d,0xa9200000000c6d49])) (L (p [0x807,0x40c04808002002,0x23024440004011a0,0x1320009b00818098,0x100000010e16ac80,0x48700c640010,0x19070061200080c8,0x58031100000090e0,0x6a480000101911d2,0x40000020c8d39010,0x20c8040d0100010,0x640223c08100c320,0x1034040000083080,0x6620056050040f09])))
def p10u2d7 := pageBank E 5 59 53 (N (L (p [0x3e33a40000000,0x319d20001201058,0x3e4000000000467a,0x905004160f8000,0x7c020b07c00007a,0x10583f000000050,0x467800001804160,0xf800005c020b07c8,0xac0a0082e022e,0xa0082c1f0000000,0x20160fa400000000,0x219f2000100a0082,0xe0200020082c1f80])) (L (p [0x86c01c08000806,0x4a00c04001032028,0x3e800000040e81f4,0x808070040a0f8000,0x2014011d4040004,0x11d03f000056008,0x141f10001c8040a0,0xf880f84c020507c0,0xc26010283e0114,0x1300814b30003098,0x40a598000020020,0x507c40000000048c,0xed00000048286748])) (L (p [0x4,0x640223808000832,0x11a600001010308,0x60200080088c370,0x100000246c019080,0x24143600c040000,0x1f1b0060200001e8,0xd80381000000c6c0,0x180800002e3600c8,0x400ac0a068060200,0x17050d8030100040,0x281a018080020204,0xb00c04000000040d,0xa920008011280301])) (L (p [0x1c014b4840010,0xa26006020008080,0x493010000020922,0x9a400020022a14c4,0x401248a70000,0x7258094808070,0x468048000020023,0x4024400000080c8d,0x2900002438040d01])) Z Z Z Z)
def p10u2d8 := pageBank E 4 17 43 (N (L (p [0x1c014b012002,0x32011a40001586c,0x18080040d803011,0x11d03e00001201,0x19c8048280233800,0xf8046700003d00,0x8cf0000060119c00,0x5c023390560082,0xc1f002e0a008ce00,0x819d2040041,0x60f8000010046780])) (L 0x8009245300) Z Z Z Z Z Z)
def p10u2d9 := pageBank E 3 2 34 (L (p [0xa,0xc0119c0040046700]))
namespace Cp9u3d7
def R := chunk B p9u3d7 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d7 i n := chunkSafe noNext ok
theorem a0 : R 0 1 0x18b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d7
namespace Cp9u3d6
def R := chunk B p9u3d6 p9u3d7 1 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe Cp9u3d7.safe ok
theorem a0 : R 0 7 (p [0x153007c5,0x803803803c8fe753]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d6
namespace Cp9u3d5
def R := chunk B p9u3d5 p9u3d6 7 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem a0 : Q 0 [0xe2cd07566820d340,0x346800101ad9a09a,0x69a0d36249206406,0xb669a0aacd34d364] := by decide +kernel
theorem a1 : Q 8 [0x48a2c00e06c1,0x7e924ab912056593,0xf65960410df0720,0x70262c01cd00003,0x64b6040db6c36040] := by decide +kernel
theorem a2 : Q 16 [0x2400e80c868,0x3b1a09a69a69a69b,0x96531b80d819b03f,0x3c682c334d34d34d] := by decide +kernel
theorem a3 : Q 24 [0xcc680b80,0x7c8e00bc017001e2,0x1f8079a0c8081fc] := by decide +kernel
theorem a4 : Q 32 [0x805,0xe03e04e03e03e0af,0x5b91480c8243724b,0x3b038b86830d197] := by decide +kernel
theorem a5 : Q 40 [0xffd685ecbe,0xf3f7d03002407166,0x9a09a68211a69a00,0x7e4d00bc10410af1,0x96c357a6c80fe4d3,0x2ae460edb402f027] := by decide +kernel
theorem a6 : R 48 6 (p [0x3df47bc6de19ec,0x60ed63374469a683,0x6a6f302f01711f03,0x7f601b813c03701f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 54 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x2,0x2324924b0322492c,0x5249251245144a29,0x38e08915805e289,0x1904361b12017056,0x4ce4902b2c993765,0x9605905d05228a48,0x5d48e36b2592692,0x59242a401f22402e,0x916d6590ab249e42,0x8b96585498a00e2a,0x45136b62c801f058,0x696c410514500710,0x5445105445926ce8,0x201e0c6f0381c08a,0xe0e070ac1c2e49,0x8228a28208ac1861] := by decide +kernel
theorem a1 : Q 8 [0x6cee0a8,0x5828a85145160a28,0xac9e281851451407,0xcdad8b009c1a20a2,0xa280f8828900a28,0x1b3a08138381c0e0,0x4501f07038560e16,0x3781145c0834822b,0x1583a5002a304aaa,0x82a80182a81a1,0x40dc58b0006ced0,0x40d028a2a02aa10a,0x854fb00001949541,0x1000570400c10c90] := by decide +kernel
theorem a2 : Q 16 [0xdc58,0xb001f806ced040d0,0x28a281ba02aa2814,0x42a7d9b00fe7609,0xb05140dc5045598a,0x28b1d70514514514,0xf5c1001145140540,0x19d0002f0005400,0x324364249240a892,0x491112491492ca06,0x92490c800bf49249,0x8d2430970d91144,0x20c909709de4920,0x36491d7207d8b23a,0xc58dc88a20514534,0x77e0a0a1452ff027] := by decide +kernel
theorem a3 : Q 24 [0x15c6002020036186,0x102b8432b810471,0x8654d0684120015d,0x400540000002136,0x47d8104f536c8d9,0x30331a68206db4d8,0x11f62c9de4d8115c,0xc303b6c0e03f140d,0xb023cef0381c0e17,0x38560e05d1d8228,0xac5037145172aa82,0x8209a36f00b0d00,0x500d000a28a05010] := by decide +kernel
theorem a4 : Q 32 [0x2008298,0x107f186570082718,0x670b2c94822c0ef,0x1448c8248232e16e,0x6d147e6c5c9a6d81,0x7f59605fc281b6d,0xb1b81c0ecc92f560,0x8381c0e07704d74d,0x447341372aa820ba,0xe837820cc5c00ce0,0xbe00a0020c25cfd8,0x26a37c80c0417c10,0x4d447d85c0820822,0xb00104107043b086,0x5560413c61950105,0x810085968002b843,0xb920104834100112] := by decide +kernel
theorem a5 : Q 40 [0x349329,0xb605d5329825f039,0x9036db3292481930,0x4fe51fc08e6a17e6,0xdef40212e20c3035,0xb34d097fd90f81f9,0x7f90384782ab34d3,0x4d9017e29c52e714,0xdc564f14a5c5087,0x37e7a4811e2c3597,0x2482c165828a10e2,0xc15d7051459b3a08,0x4783e3c0e0702284,0x38381c0e158b9262,0x8a08a08ac560822b] := by decide +kernel
theorem a6 : Q 48 [0xd91,0xc041428a15e11e69,0x6e0a85828a851451,0x451429c5828a28a1,0xf85374c15e05354,0x9051450a7820150a,0x28bb3a08578381c0,0xe0450a7070ac1c0e,0x45045045628208a,0xc1045608ac560290,0x4920024411378432,0xab60427c61950105,0x5028cb2d24809bc,0x36c02b842f8a3e3d] := by decide +kernel
theorem a7 : Q 56 [0x269a69a6,0xa9bc4f8a65e298c5,0x64f150dc50870005,0x43a304110005f849,0x3208ab81436804,0x4c27648048208841,0x1202260001003402,0x26020bf900120821,0xa6898404d8044c44,0x440222000000105b,0xe829b04002dc0a6c,0xb7141360a298c50,0x45598a28b05828a5,0xee28a28228228ac5] := by decide +kernel
theorem a8 : Q 64 [0x1b040c,0xf86c0cf04d828a63,0x14115662c160a2c7,0x58a28a08a28a08a0,0x8a29eb9a36f00018,0xe0d818e5b04d828a,0x63141156628a2c75,0x8a2c1451451458d8,0x228a08b20e984371,0x13885f0d3c7b21a7,0xc9249259249044a4,0x90143a61c5c44e21,0x7c43737d07653753,0x748f0b72ff32708f] := by decide +kernel
theorem a9 : Q 72 [0x58669a69a69a1aef,0x314b9c5318aa6e28,0x38a52f10404083d,0xd0492003bd24837d,0x298b9307b8738143,0x5f16e681de1ce102,0xc25c62f809b2021,0xce08268e3e045c08,0x208208208208306d,0xc40df01ae0510106,0x12e7ec13489e1b20,0x21ae082694fec2e0,0x4104104115820820,0x9b8b9260cf1431c5] := by decide +kernel
theorem a10 : Q 80 [0x6e2e010f1,0x41b043c1360a298c,0x5045598a28a4ef20,0xb05428228ac50450,0x453641070087f8ba,0x460883a80530f076,0x3441d8bcabc33c81,0xd4bf504d34d34d34,0xd0e75a714cbc5318,0xa52e2a178be80407,0xfc180a0fcf1a1fff,0xb48f0c753700f207] := by decide +kernel
theorem a11 : Q 88 [0xc0820d9,0x3082026c93404d06,0x8ef08f830180c201,0x456080408fc880a,0xa808461044003,0x8b84004022a8210,0x5a01130847244209,0x442088211341058,0x1404da27b0222ea6,0x591b2698dc683b6d,0x3689e1b72f79a43a,0x6c3020ed8110fc2e] := by decide +kernel
theorem a12 : Q 96 [0x4d051c4fd213793d,0x66c13f3473eb62c0,0x486089789baaf897,0xd6e4911924b00464,0x92093c5249122cc8,0xa212492446114892,0x232412491408a206,0x834022f5823f005e,0x133c1117024f212e,0x492406c923ae40fb,0x164963add62c75c8,0x8814580444480450,0x20a37001008208fc] := by decide +kernel
theorem a13 : Q 104 [0xdc58b05bc506,0xa02a068145167402,0x145152484dcd82de,0x9b051459c504559,0x8a28a4ef20a2c428,0xa28228ac0228a089,0x7e9a5c8106c5a41a,0x9924b2d2a4aca90,0x22beb2c991475965,0x96072b8001501041,0x1000c2ae100104aa,0xb3b08200833d78b8,0x6c809b01050268af,0xe13f041141041041,0x4020ed0bbc00402,0xb022ae39e0eacd04,0x104104114f041741] := by decide +kernel
theorem a14 : Q 112 [0x202ee82486c0a0a,0x200246ce951d44d0,0x2be1771ea02ee025,0x9664200a08289649,0x607607d6091f9a17,0xe082782adf9a9c03,0x81d8114004026e02,0x4e28229a08208208,0x20fa0edb040e04d9,0xc1f59b130411c14c,0xfde838b8688ffacb,0x9c33dd9c5bf504d3,0x4108d344ffd629b3,0x8a6315d3c516717d] := by decide +kernel
theorem a15 : Q 120 [0x302,0x31781f41f5e2cefc,0x13a705e7bd1b7041,0xc0e071a44e682682,0x6820820820fafd64,0xee77eb33a759bfbb,0xafee2ff0e7fd6b4e,0xe1ef3f7d905fe491,0xc9e7ae2d3c7d78f3,0xf7d1df071c7ae797,0x3957bbb90fea022a,0x74a8e90dd36f36c7,0xa06410086c04a821,0x96497aa002ee3042,0x3920104834124112] := by decide +kernel
theorem a16 : Q 128 [0x124ab5,0x9e7bdc2ae5b39e07,0x7cdb481596553d96,0x4092b8381d9d518a,0x7c0ca7ce6e837baf,0xef065de6db1470ef,0x718c7d8e62c1fdae,0x7fad8bc81ff7ac19,0x7f44fc39ca5c61e4,0x31e30e009b820c2,0x5cfd9b2030118704,0x13511f0ef8b90208,0x20804104112f985f,0xc1808244e6fade67,0x7e69d39af307d07d] := by decide +kernel
theorem a17 : Q 136 [0x3f3d2,0xae40eeeeece40e40,0xfa8269a69a0a5df5,0xc593f15d3c529714,0xa5c5f411a758642c,0x628a33e80a86810a,0x28a9240d6cd1a7fd,0x90f8b7a97903ea09,0xa69a0d360c3bcc51,0x9f1459c542f14a5c,0x5f6490192021cf5c,0x7178a3f1b7bd9144,0x32fb625705e608af,0x87b9cc107f05b7bd] := by decide +kernel
theorem a18 : Q 144 [0x91490383,0x86d8177069e147d7,0xa905968afc22f849,0xc12afc6df9a9d2ca,0x1bb6c090c136717a,0x6084f83eef52490d,0x7adeef71b3997997,0xe63fdea580300dee,0x6de4cf350df36f7b,0x6bfdf4a9cd9ccbc,0x9bec60e37f671e23,0xe20f2ae34fa8d79b,0xa234d37d72714d9c,0x532f164fc519f17d] := by decide +kernel
theorem a19 : R 152 1 (p [0x290208a9d,0x1b3ae9a26fce0e3d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 153 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x11188c,0x4623254427114cc4,0x6496503f92492ca2,0x9124920a44924a24,0x8a2923ae48aef249,0x2c440b2492496223,0x92640dc0dc0dc962,0x21b09891194999c2,0x612c920349203705,0x68523a948a4902b4,0x23b45a47529165df,0xd2db32e817a47329,0x164262ecca4726fa,0x44115830822b0614,0x901ba4b877b4b331,0x22b00e24524a6637,0x822454822c04f144,0x8932088b802f1203,0x7492c9ace348e01a,0x4522560da4772914,0xb13807680fa4700d,0x2203cd924e0da477,0x29125c6486c900f2,0x436cb205e230275d,0xb2eb2eb2230180fb,0xacbacab3bacaeed7,0x4076b2ee2acf8803,0xe2c84c26026f8000,0x1925423ce6c00390,0x124a8479cd8006b5,0x25423c84c050a449,0xb910a451d857b02,0x2e0ccf0381a723b,0x248078381c0ab91,0x7038060db8803e0,0x55c8da132700c124,0x9e49441b41841861] := by decide +kernel
theorem a1 : Q 8 [0x36b62c905,0x8deecceb0e830575,0xcf017459a5b10414,0x514415114415181c,0x744e4ac392db2413,0xc97bf2403c971801,0x10aaa0be02095661,0x9c2200442a020aa5,0x42211088182a9508,0x87d84533b894509f,0x6214a86422155417,0xc22110aa9fb97847,0x5a254aaa02a15002,0xaa542a000826401,0x82a802b8403682aa,0x82faaaaed5b55655,0x555e5501aacb57a6,0xe9e6d5565d95413f,0x901f2cf2933ba490,0x3b4a9501acbe4925,0xb6952a03597d6a48,0x1d6e95220309e44a,0xc0348e4086d42a18,0x4580aea0e8022c24,0x904f401271264249,0x25025507124c0d93,0x1120304aa1124af3,0x824824a5495ca28a,0x28ca8aa08eaa28a2,0x8cb281faaaa28c28,0x84d545d68a4d1661] := by decide +kernel
theorem a2 : Q 16 [0x2f0e0,0x20900a0021c124a2,0xc2e7808b00ee0000,0x14c088415302200,0xac08008241200440,0x4db617270040944,0xc010254249241fc1,0x209e712492020492,0x492e304f2492f7e0,0x9e495c924b8c95c9,0x24837820accd0873,0x53fc184d04d04dc4,0x164d241fcd258309,0xa0e26826ba0b24a7,0xf8369a49209b8933,0x334966e26e38b0b9,0xb8834d26ba6e26e2,0x6e38833ec2bd8107,0x7070381a723b0248,0x378381c0ab910703,0x81b71067c0aba526,0x6781249574a0830d,0x20db6834d3119248,0x8c89192491192488,0x2b229b2ad0eab6fa,0xa83540fc5721ecbb,0xfc9118a492482232,0x48a232086c5561d5,0x83755b6a82fbedd1,0xc0dfd9137e492492,0xa21388e52481b924,0xa1bb5c4429249286,0xed711c807240d86c,0x245581b9093306d5] := by decide +kernel
theorem a3 : Q 24 [0xb033c0,0x45849218e0024e2,0x4c80124838925a3e,0x888279261209049,0xb400552489490458,0x17ea0e8022c2490b,0x7401271264249242,0xbd025507124c0dc2,0x5120304aa482495e,0x7040049252a4ae64,0x92231192c44053e9,0x2488ca13f2592c96,0x15571a49092c25e2,0x32188c213123ae23,0x1d711160a4167705,0x990c88a213f24925,0x9285449244622884,0xe40a892231191112,0x231191492ca15148,0x3218425d5de125c2,0x4b84762b25c24b85,0x9bc9708eeafed258,0x6d9bc3611e1b9986,0xe10984c778e24b91,0xd72491188c805924,0x88c4641c93244623,0x37036240dc44981,0xb88a2152692648eb,0x922bbc924b1102c9,0x24925888e4990370,0x361b08f9258886c2,0x6240dc44999c88a2,0x92592406033b800,0x455098541c80000,0x479dd85564030004,0x79dd8441d6a03908,0x92100436c821b01b] := by decide +kernel
theorem a4 : Q 32 [0x2519de289406292,0x84aa412ab40b8050,0x4aa002082006c92a,0x92a083097019fb04,0xd78786c52500aa23,0xe8026a7fec09a22e,0x802a83b204e04020,0x836800820a54154c,0xd83dc0430221ea60,0x841c2195ca4c0873,0x8c32b90b04846550,0x2cee24a28140a0e4,0xae09bf92b933360f,0x79330ee734846570,0x36892e1b0043fc21,0x95d80401c086f8c3,0x2a19e02fc1282400,0x83c003fd00877200,0x1de005421dc90002,0x822202a0c004002,0x560976d83df6c9e0,0x43bf2a0db95076c4,0xe079ca8203ca822b,0x1d824836e21af950,0x6dcadab2e0e2431c,0x9e490b7279249059,0x790590407b073e8,0x706fa83e07038177,0x24f43adb435c1c0e,0xb41c0bb8b9be0192,0xaee486c125eb41c7,0x4209369215e4929f,0xe4e395541741b41b,0x4175267749207695,0x2a03597c924b6d2a,0x5406b2fad49038ed,0x2a440613c8958069,0x1cb2aa83486d6861] := by decide +kernel
theorem a5 : Q 40 [0xd905924145,0x1641648e3a272561,0xc96d9218e4b8c971,0x93e9b5b16416782c,0x16ffdd8d0617eb9e,0x8b15734b620828a2,0x8af882a22882a22c,0x9047de64aff92db2,0x42dc97bf25c648a7,0xece822ce0c6f0381,0xc08a2be0e070ac1c,0x2e498228a28208ac,0x1861117bbfc54dc2,0xbc23f1617c547f11,0x47d857b022ae0a87,0xe061c883b604914f,0x7032e441c0e0700,0xc1971b5e441b7114,0x7c4e01921b251049,0x6db41b41876906f,0x34ccb80179892a90,0x8ca8086044fd6044,0xbc6195c804327181,0x1f189c95c00792b9,0x7bb6c6e047795044,0x795cc92f604105d5,0x9893e541772aea6c,0x1cec37820bb95060,0x5f2a0e137357668e,0xcd4ff347609a0b20,0xba0b20bb9dce92db,0x7f43999cd58fc4b0,0x4979d04979dd84bc,0x1c0e741c0bab3127,0xcceac1070381b732,0x9ae9a22e682e9b8,0xe55505d05d05d05d] := by decide +kernel
theorem a6 : Q 48 [0x44649223224,0x649244624619244c,0x8914d9568755dfd5,0x41aaaae2be9b28b4,0xa2900c3c1122b0bb,0xc51232086c36618f,0xd06f9b783dc590f9,0x61e092446492492,0x7985870db01de1d,0x1e38f7a90bb82b26,0x724815964c9bb2cb,0x2c82e829145d687,0x75b7c39c25d6708e,0xea0ddd5242eea471,0xb592c93492c92152,0x167930bfe667cd0f,0x837c21e11f20f6a9,0xbba45b59642ac92,0x790a2e596152628a,0xf8a91444bdafed95,0x7b435c1fdd1ed6dd,0xbec89bf249249510,0x9c4729240dc9250d,0xdae221492494376b,0x88eb54839e472911,0xcc84986fcf48deec,0xceb0e830cf45a2f5] := by decide +kernel
theorem a7 : Q 56 [0x583,0x9e01208b0924c600,0x24e24c809541248e,0x3920e4480c12ac26,0x124b479295257290,0x24824da4801f6000,0xa9f022080a981100,0x1108241201bf100,0x1c85cc1af0055c07,0xd80005d84505c844,0x1c84505c8440088,0xe491b709501b1c8e,0x505c80d9234e395c,0x9229e082b3346fcd,0x5d8309a09a09b882,0xc9a48db9a4b06134,0x1341c4d7416495d8,0x369a49a49b892a1e,0x6e388cf9b89a4b37,0x1371371c451cd74d,0xc7615ec08d783816,0x7220ed812469c1c0,0xcb91070381b7119f,0xc0cb950702483293,0xc836920b20da0db6,0xe9200465c2195530,0x8605d58117f1865,0x728020a37b816f18,0x1cce4aec03c95d99,0x9241879009249148,0x6491091448a23b58,0x71da0c41c27c7707,0xe4b6df1deb20c3c5,0x249248065c2c3863,0x701fe2f9e333e517] := by decide +kernel
theorem a8 : Q 64 [0x12107c92482c9,0x24758b2490514514,0x7fc0a9339b6bf2c8,0xfc98c36e8e1b74f1,0xb7f4dd34840e0e67,0x35c763f1cf5cf5cf,0x15736414482a3051,0x47fc502bee0a01cd,0xb5c964725d3c9319,0x2f7e4bdf9229fb3a,0x9038381c08af022,0x8ff8381c2b070a28,0x22822ac78208ae13,0xeedf17a71c781e2c,0x2f8b1fe228e00942,0xaac4c0c12ac8fb84,0x40088540f78c12a1,0x1088440ef8492a11,0x885742927854a84,0xdfcce498442aac4c,0x2211088572b084c2,0xa95540542a00f38c,0x12a15000413200eb,0x8490c39e8601e007,0xbe003ce0043b9003,0x1801508772400090,0x8880acc26412b02,0x3b003be1103ae000,0x4843b0eb088e7931,0x80072821d80eafc0,0x6c2239088e490d92,0xaee49238e8760368,0x9b50ec06c9c494ff] := by decide +kernel
theorem a9 : Q 72 [0x16117,0xf2c0045849263001,0x2712642413482492,0x2707124c0d827904,0xab0924924124ccc1,0x252a480d824c9210,0xfc8a490972402491,0x4121dae38ed8fc7,0xbd55c9707e4ba571,0xdeb210fc92493039,0x8bd70c7e079e5f3c,0x6674a2f2430d2bc9,0x2333c88a32197492,0x4217924a4bb5c444,0x9212e49622149258,0x8e415870399ccc92,0x246492421f8a4908,0x3e012208d57a6ad1,0x7aae9eac4e43dd1d,0xf7ec843f24922324,0x910117e191c3a783,0x1c747842ebd9083e,0x4921064909724064,0x92026820ba016476,0xb8e3ba4f1df55725,0xc2392d8fd67ac908,0x3e48649018649249,0x20a40e81cc1cc2e3,0x81d7908f18fc6ff5] := by decide +kernel
theorem a10 : Q 80 [0x25258a24963c4,0x974525095410589d,0xc044de8209208133,0xa4950b944ae824aa,0x4bb34d8eb9fb3455,0x8f10962c869b1d78,0xd749bc0341c68b02,0xe0eac1364648269a,0x4be6834d43b34dc4,0xd34d24f34d04d34d,0x34174d3576083097,0x1928e6cc6ba2430,0x126700136f781349,0x7c20704093b02082,0x820a541cc820820,0xc25c067ec1354fe0,0x34762226c2570013,0x577b0369009a49e0,0xec0138104100820d,0xa0a54110820a84b4,0x8488088041008d41,0x490401052542a41,0x52552a624939127,0x8711189494255049,0xc82402182247408,0xfd60b9445e972858,0x48ea0e09c68b0924,0xc60120e3496c7249,0x255dc981b84c2498,0x1b24968f24923724,0x124929fe69389249,0x244e692092692693,0x8924aec5847f8022,0xc249318009389321,0x2491b840e84888a2,0x4064c0d938904924,0x90732489412495e7] := by decide +kernel
theorem a11 : Q 88 [0x6c,0x8e020a14529f2872,0xaffdbd3923843a0c,0xd2dc150b05150a28,0xa28a294b8b051451,0x49ff0a4def32591c,0x931920fe4b6cdd31,0x4f814a9e51d71d06,0x47e8b5cfd4d52414,0x514a5e0805428a29,0x33c5f92c8e4b6c93,0x192e325efc9f7674,0x129f070381c08a52,0xe0e158381c08a08a,0x8ac5041158208ac,0x1158ac97e3ff15c7,0x23781e2a3f8c23e3,0xa9bf3d2428716147,0xfeec68322f3980ba,0x2cd65c920b05960a,0x293f8b0575c14516,0x12bbcc95ff25b649,0x8c9399201e4b8f67,0x4128707c781c0e04,0x527f070381c2b172,0x4c5141141158ac10,0x45649f38f8bd3913,0xc0f184fc401f151f] := by decide +kernel
theorem a12 : Q 96 [0x128c,0x1f12812aa4a6cd02,0x5565a03c04a8350c,0x10599011c0105249,0x952a4b17fad2a952,0xb2a49659d5957536,0x954812f759655225,0xdeb2473291642796,0xa41b400885558980,0x825592e70880110a,0x808b7c2542211088,0x18b3c254221f6115,0x854509f6214a84d,0xf088555898442215,0x53f72f08e842a955,0x40542a0045ae12a1,0x5000413200c58e10,0x2bf0806d040b7e24,0x5ae02c2311231a09,0x5584624050414994,0x942550436495025d,0x8b3f438b1f9781c0,0xe05dc93d0eb6d318,0x381c0eb41771737c,0x325a3c90d824bd6,0x824bd69256e4824d,0xa4aec9c41741b417,0x41b45857e8022c24,0x931a009389321249,0x5ba00e2495779095,0x2504f21120936824,0x82a9252aa4886404,0x4020b08c0455e820,0x94954940854e9254,0x2a5147a25255254f] := by decide +kernel
theorem a13 : Q 104 [0x24924148924b,0x2412491400255a5d,0x579f9555e509f84c,0x7cb7f592544c7e49,0x2495192ca2952492,0x4961b5c4452a484b,0x9258889249623a0a,0x5100e664b2492420,0xc5f4925920d09724,0x84d801008eda5c76,0xf6eeb5572584b92d,0xf9cb3f5909724920,0x36491d7207d8b24a,0x2c75c8eb02814c1f,0xd7cb4b86e061ba7f,0xd98795beb23ae49,0x2492c440b2492496,0x223926481b0d987c,0x92c4449119606c36,0x4c0dc96504920392,0x800002908d213423,0xc84611003ec0442a,0x82000a42208411aa,0x508a674a114412ff,0x760768bdb8c870,0x887d844220769260,0x92c00001da498287,0x6938188418380076,0xc4e10ec06d1a8760,0x968d43b04b34bdc1,0x2c088c0208052222,0xa008299c00c1c010,0x208b04ac12977c] := by decide +kernel
theorem a14 : Q 112 [0x161bfa008b09,0x24ddd0049c499092,0x4dbd007124abbc84,0xa259111089249049,0xb5204925720a54cb,0xc6c6cfa697022b40,0x800d8b2c003022b3,0x20a12e99020c1b32,0xa2226ca2f9329997,0xd6a54ca58f52e367,0x50e754a92596659c,0xcba6be9548134f59,0x6652a67eb2ccae72,0xccab73399492a994,0xb2cca552b2a552a9,0x268eb3295c994dc,0xe95c3b4ce652ac9a,0xbc3bacebe8779665,0x407e0732ca6f3208,0x31edc425820faf17,0xd90104d59e90804,0x134f04135678134d,0x1f3038008041371c,0x2133707566824820,0x82082082082090c1,0x5d93d7a1b0cfcd8,0x77337ad844c05248,0x8609978119de0804,0x291110600290140,0x7c02900889202202,0x4ac12ec00029092,0xa822003171820060,0x864833eb65e7e955,0x70a704764b9d5327] := by decide +kernel
theorem a15 : Q 120 [0xa8c12aa8002,0x3b708018e5c20684,0x10659fd9f5b30be9,0x38987b82fabea076,0xe06412a802820863,0x67ccff95ff18c10e,0xfc75ebd9b1cbec09,0xd3a99646c9a6371a,0xedb0273e0bdb8a3,0xbe087382fcf36397,0xc99ec1f34874d860,0x41db0271f85c097b,0x83eb057fc91c75c1,0xdf055ff6bb1cb96,0xf0381c0e170381c2,0xb05d1d8a70e28228,0xac514104104d3fd7,0x8b3f98cc7886be2a,0xff6fa6e2e038f141,0x77fad7fe17c8fc33,0xcdff5350150340a2,0x9c3a010a919ffac9,0x67f255fc9319218e,0x49bb93e9b0e3c136,0xa29c38a08ab3145,0x1563e4160a850451,0x58a08a08a66feb25,0x7fc92372699c936f] := by decide +kernel
theorem a16 : Q 128 [0x40f5d0082,0x55041219adf2dfe5,0x7fce9e0b6f36d7a6,0xd4c10223e53d6fe1,0x7d068341ea6a02a0,0x2a010a2a4db6b725,0x6fc957f25b64b6c9,0x6d93e8002a021184,0x11000c74e1001008,0xaa0841667d6cc43b,0x2aae231f710f8675,0x66fd24aa652c79eb,0x32954ab2954aa409,0xcfacca5724034ae1,0xda673a9554c9c958,0x687796654cfe599,0x67dccc00edc211c9,0x1082411082208f3d,0x3f3a1ef420f8f1d0,0x3b74105814062ffc,0xbffa17f0f3821ff8,0xefd28ba078f123bf,0x12584622475eb32,0x1611890141052659,0x9111410536495495] := by decide +kernel
theorem a17 : Q 136 [0x104014,0x901b05f2dfe5ffd7,0xae0ac3e71f4a2f95,0x6b6fb02ee0702b33,0xb020a1723dfd816a,0x705a9c15ff7a75c7,0x5a1c1d76a9320ac,0xb3299481596553d9,0x640aa7838165dd5d,0xd57fda5d6dd71dd6,0x877754f70463df0d,0x4f1ceb7ebfeb8eb0,0xf63d4d3df3413413,0x4134154f15d7c134,0x5345141159a688cd,0x34d356669ab334d5,0x378e75ff6976c75c,0x76c7a8f6c7537c75,0xf5c0010010c904,0x30410ec64935bf7e,0x779f49b1fa4d062b,0x418ef540f5d04924,0x335be5bfd0bf98fc,0x1637d19e945c2a30,0x400011eb84004103,0x42095ccadfb329ec,0xc2fa4dd3db6db57d] := by decide +kernel
theorem a18 : Q 144 [0x20c25c067ecd86c,0x5096015505d004d4,0xffc09a81e80393dd,0x270408208290208,0x295055265f248ac9,0x218a192490971092,0x44245211dbbf92f5,0x5d955725e9792db7,0xd577f4920501d659,0x3296592392a7deb2,0xcb2c0bad6eefade6,0xdaef36bf67d67d00,0x31ff8400413200,0x412a316104196b76,0x7d67d6aeedaef36b,0xf57d9249210501e4,0x9248343e792420c0,0x60049750e4bf5bcd,0xb5c96d7e4b79fbeb,0x39a682682682682,0x7fe2c6c5345599a2,0x9a29a69a69a69a6a,0xcd667efebf5ccdb5,0xdb1dafdb1d46b3d5,0x67ac90fbe43e7924,0x922928fe35bcf5c8,0xbf944f1e7efb21f3,0xc9212e4363723c3c,0x92400c929b242583,0x4d8eb8e7f5fadd71,0xfeebbf775b9390f5] := by decide +kernel
theorem a19 : Q 152 [0x12488c,0x88c824924890fe48,0x248216e2af355b6a,0xfaa9abc079cc4ddc,0x72227c92484b0496,0xb3924901d0972425,0x830125c0417d90de,0xddeddd749eeb6df7,0x5a0ddd76889f933d,0x4fe605d9361b022e,0xd909f6c090c16a70,0x7d7fb3982cce090f,0x6bb444f9933e0326,0xd814475920fec2ed,0xb03e8269e4de7304,0x4bc16dec6e0703b3,0x24b55820e070390f,0xcd75f34135d04d04,0x104175d43759a8cd,0x1e0702e7359893ac,0xd06eeb3160c4271f,0xb8e794ff5ca3b33f,0xef58a217a0f81eb6,0xccfc99dc682e0830,0x97109cd9013620f8,0x209aebf93dc5c810,0x41041041354dccdc,0xc1cd25f3547cd40f] := by decide +kernel
theorem a20 : Q 160 [0x134d341a83e7ce,0x2a438a70e294b8a8,0xee2a2bece828fe0e,0x70381151dc1c0e0,0x56785f1e04517022,0xb041a4151fbf7c6a,0x3e99e9ff151fc547,0xf1d4dad8b117c237,0xfeec68337f5cf45e,0xa68828828a8ae20a,0x24028a020bbcc946,0x725b649bb92f7e4b,0x8c9f7674145f0703,0x81c08a8ae0e070ac,0x1c2c6f0228b81069,0x4562b074a81ee4f,0x8a9b9b7987e308f8,0xa8fe3ac911922459,0x924889f109244245,0x12b1521cb29f2fae,0x5a2f83783757d512,0x3a0304014924d7bf,0x9adf1b3e8bf05e79,0xe6bd000440402288,0x6447082a020822,0x85e1059979b2db64,0xd7c9dce627ee357d] := by decide +kernel
theorem a21 : Q 168 [0x92,0xac95f913f1cb9a,0x41f85df24fec5bc0,0xe0703929c5141c0e,0xccc22a438a08a2b0,0x4504104115fb50f8,0xb3fb23b23e32af8f,0xb6fa924f82b2cea4,0x815876b23765902e,0x820c2b2aabbaba83,0x7e77e759b1fba837,0x754924faa9f8d2cc,0xac92592c2e47f806,0x21e21ed72bfa0d8f,0xf20f6a924fa4cb59,0x642acb0ad0a2e590,0xa8ee28aeb59555b6,0xf3b7db55fdb6e9f6,0xb6edf4148f180bfb,0x6a788f2ef2a76f74,0x6fd5049714548740,0x54340854bda3f256,0xfc967f2591c95872,0x519c9f41ade48f42,0x73df38f29f47f45f] := by decide +kernel
theorem a22 : Q 176 [0x225f8800580,0x225174e3ea33d1d,0xfa667ccce945c000,0x498e022a80064af,0x800804511420aac,0xc90d95bf659fc07d,0x318f58757d802638,0x3d7076e087c0c3a4,0xbf112fc48004acc2,0x82089e6bd4db475,0xe885f38d7a804014,0x10110404baf7f2df,0xe67fcc8e0ac3ef57,0xb1192232292488c8,0x249224a7920892f1,0x5f55f555bf559fd9,0x1d91e55d61f63702,0x93c0eccba2820e07,0x392dcd599a09ae8,0x26820820bab3219c,0xfb4bb63ae3acda1d,0x67abbae9018a6d81,0x754ca247ec0e676c,0x93d812182d4e097b,0x9579cc117f0487b5] := by decide +kernel
theorem a23 : R 184 4 (p [0x492232232,0xa64924892de48a4,0x8268ade3aab7ea97,0x3aa64f4ae3b43ac3,0x8002498c90010c90,0xa50c104308c76935,0xbf3cf69749ae3a4d,0x61c5743e3bd52d01,0x9208a49b05f35be2,0xffc730465f28ba51,0x79244bf9245088e4,0x9212e21248848a68,0x611dd0f8ed0678e6,0x3e3ba571db6f88f5]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 188 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x88,0xc45108f88c4622d0,0xf02f1140388c88c4,0x6445190446491190,0x49245119036203fc,0x5603d577f55a7d54,0x1aa0ce8b957027d6,0x231188c46231188c,0x21388c88a212f248,0x8c89156491190492,0x4415914d9580f55f,0x5d579f5506a81fa2,0xf87d921a28847a28,0xa28dcd101a28a21b,0x4794514650d80d1c,0xd86c37ca20ee1b71,0xbebc2da7e16db858,0x2fb8e17c07fd017d,0xc0000c92a11e7360,0x1c80925423ce6c0,0x3201a5423c84c04,0x8ca485c88603df5c,0xd6d3e6b419ac15cd,0x6dce5300f05843ec,0x2bd8107f066781c0,0xd391d81241dc1c0e,0x55c88381c0306dd,0x682ae46d09938064,0xe279251061a603f0,0x3c66d3e334182781,0xb8cdb9c6600e3345,0xaaa837aaaaa13541,0x9d9dd529aaca6d5c,0xdaaaaa1356170b05,0xfa55655653743917,0x5656a84d509d20b2,0x9ab0b6536a84c170,0xfe0b959ac15d5647,0x4f059adafc17a36,0x6160ba184c2608e1,0x309c3f84f4607e9b,0x6af0984f7613b584,0xd3722f0bddcaf461,0x370f4d84c0de5755,0xf2ba1e8d9640bd96,0x44604fb365d45b2d,0x5eed0d921b2c88cd,0x603eeb2edad909ba,0x9b64262365d29bb4,0x35ef0176426ed0d9,0x9d0dc3f66537686,0x6b9594c03d9958cd,0x1633d18cc01c67a3] := by decide +kernel
theorem a1 : Q 8 [0x5f700003,0x24a8479cd8007202,0x49508f39b000d6a4,0xa84790980a148921,0x722148a227f07e6b,0x64f35a0cd620e6b3,0x994d160b18fd857b,0x230e0e061c883b6,0x4917f07032e441c,0xe07032e941b75a4,0xb13e06524364e06d,0x610618603f03c66,0xd3e334187f86b8cd,0x1633458cf5d857b0,0x22ee0ccf0381a723,0xb0248b78381c0ab9,0x107038060db88b3e,0x55c8da132700c12,0x49e49441b4184186,0x1137518cec633418,0x7b8678cdb9c668b1,0x98afe773a4b7f7d0,0xe77439dfcddcfc4b,0x476b351e561b582,0x2325cd7e55d51edb,0xab8381a72a0b395,0x5d598a7e6760410,0x5d598a3e541772ae,0xa6c1773330e082ee,0x54113fca8253cc9b,0x1e68ecd13734760,0xba68cc175980f05d,0x1dd0c1759a182e88,0xf5d84bf6d0e127b2,0xfc088fe54129e541,0x7700f6d0e2994c45,0xc1c0d395059ca82e,0x8cd7bf1af43a104f,0x6094c6621f9504a7,0x9529c2c177327b9c,0x73db4c10592f4795,0x29c2c1358cc41f2b,0xb239ec3fcf60b3d,0x87b9ec167bd99ec6,0x60bacc2c12982c21,0xc129b30b05d35d0e,0x1843be18671e1258,0x73c2dee4bd1c3031,0xddb0c24b8497bb84,0x264bb5c2131dc8f9,0x4c96d325e8e29c37,0xe10992f47084f46e,0x1e3b85a61aed395b,0x4c33da72b677698e,0xf06330c719d0c97a,0x3041c4104d0bf376,0x60c268ec1b4d1182,0x16e68cc164104d3d,0x8579a4b06134760d,0x2688c1a4d74164d0,0x4d2582533467db0a,0x706934660d233c19,0xae82533decc1299a,0xb3d82cf66b04166,0x8ccf6dde68cc668b,0x347633c19a3319b7,0x39a3b19e0cd1988f,0x668cc668b346623,0xc19a331984fa28a2,0x8847c28d28a28a28,0xc28d2884ba28cb2b,0x2884dd72afba22b8,0x536d3e9b7f74da0c,0x1bc11dd9e55c0bf5] := by decide +kernel
theorem a2 : Q 16 [0x55521f555,0x5426a90b907aa535,0x594dab9b5555426a,0xc2e1663a55655653,0x7439175656a84d50,0x982c81d564d6ca6d,0x50982e56ac2ca7a3,0x35d5394c7fd98582,0xce653a194efbe9a5,0xd9e9a4763ee3b6bf,0xa42623b44783a427,0x4d23b058f78ef774,0x84c47488d37484c7,0x748ef774c2c663cf,0x488d374b2382dafe,0x9859ac1623c182ea,0x9c663be3bc188f06,0x3315f4921b705685,0x23a948a4902b423b,0x1cf48ea522c8dfa5,0xb665d1a748e6522c,0x84c5d9948e5f7488,0x22b06104560c2ebc,0xfbafeeea0c4bc3bf,0x1a27490dba4b877b,0x4b33122b00e24524,0xa61c7822454822c3,0x3f14489320830f05,0xde61d7ceff9e7f20,0xf09385fb73c90c23,0x9f24838f201da464,0x906be492c4610985,0x2492588e90c92588,0xe521908312288ed4,0x63b69f1da0c47c39,0xc772ae4b45bbac46,0x231188c462311842,0x71148d322288dfc9,0x2232246232488c82,0x49226448a6ca90d5,0x51aaf3eaa0d58185,0xb9cd945a436e9259,0x3586bd2380691489,0x583691dca452c4e0,0x1da32e91c034880f,0x3649383691dca449,0x17f243648b7921b1,0x577994e9bca6db29,0x88b857c6bb2c8d38,0x8c67d76cbacbac88,0xc0632eeb2eb2cfee,0xb2bbb5d01dacbb8b,0x3fe22cf8b213098a,0x3bebaf7bcf88786f,0x853cafaf7a0d7bf5] := by decide +kernel
theorem a3 : Q 24 [0x211a11cb47ea,0x542352afda11a4f6,0xdd2b2daf0ad12f08,0xe1a3f4a88d369245,0x7e954ae5994ae118,0xaeafd52925532695,0xbaccaa708d52a1dd,0x339611a8de35aa4d,0x2af423c236536876,0x23c1e119a54f8a7d,0xef08d94de1188da,0xfd201a4a5452eac7,0xd2b9635a5708d729,0x2951acd6634aa572,0xcca5708ca737e816,0xa552a551acf651eb,0x32817846a946b35d,0x53a35cac8f9a68d7,0x8d70b23a059ae1fc,0xf650e8d78d653bef,0x43b35e0f1acf64ff,0x8d68178466bc1e35,0x9adafd14514497e1,0x4594514514612774,0x5945146124f45556,0x14597db22b4db6fa,0x6ed9d36eae43ecdf,0x44f2aeecfac46228,0x92fc46232188a459,0x9c46446232228c2,0x6f8a492232092424,0x78048806111baa73,0x54e6ab6faaeaea90,0xbb73cab8fbeb2430,0x93bc92137c451d24,0x9095e492c4610989,0x2425c92c442924b1,0x1cb0399548ee85c7,0x6dbe3b75720f8192,0xe55c964ce23d5144,0x97d14514495d101a,0x28a21b44068a2886,0xc8fd15790da203e4,0x645e737ef85bafc,0x2e19e16638d785f1,0xeff618493c9648e4,0xb84970e3092c3647,0xe4b84970bc38ee12,0x586c961bc6678e24,0x4e3bc59fce6fdf23,0xedbe40f038a795f8,0xa77571e7d7615ec0,0x91b830e441c0dbb6,0x4922f051c88381c,0xe051c7779106dc4,0x89f038064f24a209,0x2092d1e0d349cdfb,0xc66dbe337571ff81,0x8cdb9c66dce3315f] := by decide +kernel
theorem a4 : Q 32 [0xf1e000115426,0x15072000011e7761,0x55900c0011e77611,0x71c820184490802,0xc86ccffd66b7af35,0xc5b9ae066b107198,0x6382c63d54daa9b0,0x9c67aa135536aed7,0xaa13a4d5e9ddb2d6,0xecdad55555695596,0xb76594db5bc0d509,0xaaa8ecd3d5655653,0x6a84cd1d58075594,0xdab2b1199f88e06a,0xe8dd337a6d6aaa65,0xeaaaa84d53276775,0x4c7d56536ae6d555,0x509ab0b8598e9559,0x5594dd0e45d595aa,0x135427482ca662ea,0xb29b54260b87f05c,0xacd7a3561661e0b3,0x5b5f82f46cc2c163,0x1e007d800333c088,0x202a604400044209,0x480bfc400721730,0xbbc02d7460ebf6a2,0xfd20d14b85fa2c07,0xd80005d84505c844,0x1c84505c8440088,0xe492f709501b1c8e,0x505c80d925ce395c,0x9259e57ef335baf9,0xadb66b31857b8c10,0x566697f9abb06134,0x13413710593492f7,0x34960c268268389a,0xe82c92bb06d34934,0x93712589cdc712df,0x37134966e26e26e3,0x89639ae9b895bd6f,0xf6e2fca3e07db0a7,0xeda0f615ec097783,0x8167220ed8124b9c,0x1c0cb91070381b71,0x2dfc0cb950702483,0x293c836920b20da0,0xdb6957d0b8cdb7c6,0x683287818cd16336,0xe719ebb0af604b5c,0x1627c0c391076c09,0x259e0e065c88381c,0xe01832e36bc8836,0xe258f89c0324364a,0x20920db683683095,0x3a8c676319a0c9fe,0x633398cc01c668b] := by decide +kernel
theorem a5 : Q 40 [0x6c7dfa1,0xc7cfcbc0e0702ee4,0x9e875b69ef8381c0,0xeb4177184fc0325e,0x9c90d824bd6824bd,0x69278e4824da4aec,0x9c41741b41741b4e,0x7fd63371728f2071,0x98878cda5c587ae8,0x22c2493cf401271,0x2642493c7401c492,0xd1f212a4a09e4224,0x126d04905524a54e,0x5fd67b7173db4b9e,0xca1cf61fe7b3bf91,0x7de492492a21388e,0x52481b924a1bb5c4,0x429249286ed711d6,0xa9073c8e52239909,0x30e3e0fc16c9e0b4,0x182e060b3982c03c,0xa610e994ccb19ea5,0x4ca565b5a659f5a6,0x8f52e3b750e65d6b,0x74aca13492a9964e,0xbd2cb32eb5ba5732,0xe9d3a552a9548139,0xf5994ae652a9ffd2,0xb87699ccbb434aaa,0x133975a1dd0ef328,0x1799471f99453ccb,0x243ccb29b4514519,0x5154e1d545145194,0xdfe555545184dbd1,0x55175a29346978f4,0xdbd7a6e33d3716ed,0xeecde1de08e65fac,0x92a26ff249254452,0xa492492c465098a5,0x4909724b1112492c,0x474008555349abd2,0xf5f4c5bc30325873,0xc26ee63fac309b7b,0xd3c24b849708ec56,0x4b8497092e17871d,0xdebda1b3670d92c3,0x6f0f41e1b1de23bc,0x4d3fd723ef5f0381,0xc5386fc53b4b98be,0xb23ae492492c440b,0x2492496223926481,0xb0d9b3c92c44488c,0xa4c0d8242a4b268f,0xeb05bd782e2dda70,0x36986bb4cd7cc3f5] := by decide +kernel
theorem a6 : Q 48 [0xa8555447,0xab2bc238573a154,0xc8540542aa80913c,0x20a80a8082007282,0x86e104ae6669d9a,0x6765b5d997741bab,0xa0d06aea908c768a,0xe9227a595a72490f,0xd2db329511a6f248,0x1d994ae46ac2343b,0xcb08c1ccaa456f9e,0x2b6d76978b715bab,0xacd062b4188f5555,0x4475557a7550fd56,0x55e5501aacabcf20,0x3559550bf901aacb,0x57dadb7cfa1b6bd0,0xda5db70cedb6dc2f,0xd041599a86e68268,0x2688c154d04d250b,0xcd04d04d64154d04,0x9b9826926b24f268,0x268ec4669a6e26e2,0x688cd6669df3fb6d,0xaed2f16fdb41f6d0,0x7db418cf50022155,0x4ffc0412aca13844,0x88540482e12a11,0x88440c7de12a110,0xfb08a842a284fb10,0xa542fbb283ecc67b,0x31fe0321f12f06f0,0x885553ff088442ac,0xaf08e11d08552aa8,0xa85400903c2542a,0x8264018f9c207,0xae100da0c99bb3eb,0x65c5d99772972171,0x270675754105e248,0x1e02c231123f7412,0xab08c480a0829329,0x284aa086c92a04b8,0xedf38be697c41e08,0x8fe4075553ff5555,0xdaa7eeab2aaaaf2a,0x80d565f1d374f369,0xefaacaa79fc80f96,0x793aff5d0de5e86d,0x2e633188b82fc2fd] := by decide +kernel
theorem a7 : Q 56 [0x492,0x247c92496226c6e4,0x92425bad21e49622,0x1913f2492c44031,0x194d86c35984b75c,0xffbadf3fd7eb75d0,0xbbaf03dd6a321ea9,0x24ca59675439948a,0x4902b3d96552a902,0xb2572a9534dcb329,0x167760c24b75efdd,0xe5f77d6a3a1759be,0xbb2436546150a855,0xb3ea7c2b9d0aa642,0x2a84c2a02aa8091f,0xc20880064770801c,0xa08228ce104197bf,0x65efd96d765c5e2f,0xdb7de7da7d5d5249,0x1fd2cad3926a9492,0x566b3295c920766,0x52b9526ac2343bc8,0x159943ba6d62bd4f,0x15b6bb8bbd78adb7,0xd66d3e2bd447aa21,0x345144270a2ca28a,0x28a30a34a28a32ca,0xca37a2d0f2b28c6e,0x14dea9bd536daee2,0xef5f53edbef3ed3e,0x2b4779277566eacd,0xd59ba8df24f8aced,0x59db8bacfefbe8be,0xfbeb37df84f598ad,0x66b359ace13f57bf,0x7177af8bf6dfc977,0x9fc97d57bf504135,0x19cd04d04d1182a9,0xa0c6cd04d04dc5f7,0xd17c135906934125,0x85c1349359279241,0xb4d1d88cd34d34d6,0x4d6593e7ffb6daee,0x2ef5fdb6dfedb4ff,0x6ec633d555511c76,0xa88d56555551daa2,0x345755955f74baab,0x2aacc76235594dba,0xd6edaed6fabf1ff1,0x6f8eeeae8341a6f5] := by decide +kernel
theorem a8 : Q 64 [0x150aa2a2e11,0xa8442a1c9c22943,0xc4a0008255950708,0x80064e7095088082,0x542299e12a036950,0x367d65b6c9d795f,0x9cc55dc6aaaaaa3b,0x5446aaa13ddaaad3,0x4ba9beab2aa6db3e,0x97556554ff6171db,0x23b65d6b751b5ba0,0xce9e0757e7314f45,0xa6f5cee74969efa1,0xc9de6b93e2582b3d,0x824bceec9ce0e07,0x39d05d59a6fe655,0x608381c0db993531,0xcd04d74174dc4174,0x17417417567a9cf9,0xa795b9cd6628eb34,0x1820c25c0626b9b0,0xd88d11890a67a009,0xac2f813531d00730,0x7a04e0810410414a,0x82a93593cd9a7397,0x34734abcd80f352f,0xc05614b7000540d0,0x8942328002a02095,0x880067525422060,0x9508820a5442a84d,0x951b3636669d9819,0x4f9cdd80f54868a2,0x8a32a2ca57a28a28,0xa30a4fa2aaa8a32a,0x2aaa91e8b28b30da,0xee7ed6f9f6bf5bcd,0xfbde6fafefacb223,0x11acd25d97597596,0xb77ff11acd975975,0x94a78da4dd49ba93,0x7526eace13df3fd7,0xebdd77efc177d76b,0x7d5adf586149f759,0x2c97092e19af59a4,0xb92dc9c964b84970,0x8edd75a43bac96eb,0x9af59bad664b1dac,0xef3deffd7ebadf7e,0xfbcf7d7bcf5190f5] := by decide +kernel
theorem a9 : Q 72 [0x659,0x56f11ab3dcd97597,0x591180d57dd65d65,0xd84f66e76ba03b59,0xc54df1c5e1c46ea6,0xd368351af7ead2ed,0x2e837575ef41af7e,0xa6d6f45478aae9ae,0x8ce86e7ae5de30ea,0x5e68828828aa7e20,0xa24099e91e4aa792,0x85e49e7925ce48bf,0x92a4fb3a0aa38381,0xc0e04553f0703856,0xe16378114114106,0x904115a63a43e28b,0xe78e6cf896fe2a6f,0x8a8fec2bd8152f07,0x381a723b024a938,0x381c0ab91070381b,0x7151fc0aba526678,0x1249574a0830d20d,0xb6834d297ea319d8,0xc66833bf35f19b73,0x8cd1633d51451454,0x5d144968b3bb6b74,0x5145125a7ba2caa8,0xa2ea2caa4b459459,0x4b725be390e8ff57,0xe33e33e8fed9dfdd,0xfdd37a8542a8a8b8,0x442a15657b0708e7,0x422955400150104c,0x8000c9de12a00e50,0x4a85535c20950c90,0xd97bf6699d9f5fec,0xe6efeefeaea924a1,0xe96d994888f77856,0xa14920566b4a95c9,0x2076952b9526ac23,0x48e4092d42a18457,0xa9e2b7cf3b735715,0xd0bacd462b5188f5] := by decide +kernel
theorem a10 : Q 80 [0x22d788060025cf48,0xfe913d207a26fc38,0xe96fc0a615c70005,0xbf01246554d2000b,0x4e0249511a6c2200,0x19d0950881925422,0x8548872b088d462,0x3d44683407377119,0x33ba8b11eb244629,0x249205af924895fe,0x4821b155b75545d5,0x44754ffdf64be36e,0x11e22d7890408e10,0x411287a59f487e8f,0xdd12be1af4b4eaaa,0xaab24eaacfaacaab,0x2eaab4f36abbaaca,0xbcf2035550984d53,0xf9679679f6e7e86d,0xaf4379775f75fa6f,0x69f85fa92bf82b2c,0x994815876b237659,0x2e838165d58f753,0xdcfbcdbd6649ee8d,0x3baade9257f553f1,0xa5995924b64854a8,0xeb2c3e4efc8ef8f9,0xcbfc91f0cfe56749,0x5fd265acb2156592,0x4c5172c8553f170a,0x934e749fb55ded3d,0xf2f723fb465ed55f] := by decide +kernel
theorem a11 : R 88 3 (p [0x2aaaaa8ed511aeba,0xaa84d36aab4d2eac,0x7aacabcd2eaacaab,0xbf88ed91db23b6b7,0x21b5bb6ba0fbd7cd,0xfb6fbcfb4fa6f501,0x508808a2004b9e02,0x288002a020956536,0x11000cb0e12a1101,0x140228aab84a8855,0x9a5700d921b2f7e,0xccd3b266e60e731d,0x780f5759245af924,0x92403b8848220228,0x3b5d71da2ba0b9bf,0x8ec9dc7639e235c7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 91 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x4da6d2fc7be01d,0x363ce6ee75e9b1df,0x4bf4db03e0cb9c75,0xd3675e9b807c1973,0xc2e869b4071cf617,0x3af4bf3af607d52d,0xe5fcf3d03d29d6dc,0xf5d25ce5d45f54da,0x6c71d2fc6fd5dd36,0x36e6ee75e9b4bf85,0x8d7b03a6cebd3675,0xe9b577c1973c2ceb,0xd3634ec2ed6e97e7,0x5ec1e5ced3e98f2f,0xe79e71eb5e8344f4,0x1a0d45f555519f55,0x55426a8cb9b7aa31,0xeab29b5736aaaa84,0xd585c2c61e955955,0x94dd0d83d595aa13,0x5427482ca62feab2,0x9b54260b57705cac,0xd7a356162ee0b359,0xdb82f46cc2c162de,0x2cfeb52740f52738,0xf0f70bf05f017098,0x4c57c2613577098a,0xb9f7a6ce9c2613dd,0x84ed6134db07c2f7,0x72bd18a784d36131,0x4795bd3caf0627e2,0x6feb5174a75175af,0x81c0c15c03c4bf5a,0x6945fa691d8938ec,0xede90988ed11e0e9,0x9d348ec1623e3bd,0xdd21311d2234dd21,0x31dd23bddd30b198,0x8bd2234dd267e0b3,0xb7a6166b0588f060,0xb79f198878ef0623,0xc18cc41c3fdf5d8d,0xd6dd8dd061ef0304,0xf4584c261de1309e,0xec39c37cfbe86130,0x984f772b0d7b584d,0x3613dd84f4619e13,0x4dc2f472ba1bd3d0,0xc31ce69cea2e7aea,0x2e89e17f033df64f,0xb7d59642bd96446,0x14fb365d09f64e9d,0xda1b212ecb223358,0x47bacbb6b6426ea6,0xd90988d974a6ed0c,0xb9c21d909bb43642,0x743407d994dda19a,0xe565307f66563307,0x719e8c660de33d18,0x33c87a6fa4ba6fa0,0xc17c15c13cf7c261,0x30470984f7607ea3,0xe13a181b84c27bb9,0x5817dac269b09eec,0x276b33fa184d01d4,0x7ccfc09e5603fa35,0x74cf51739751741,0x80b807a2d93c01f5] := by decide +kernel
theorem a1 : Q 8 [0x2,0x28a28957c28d28a2,0x8a28c28d258e8a28,0xcb2b252e8bae5651,0x15c29b2d74d92ba6,0xc71c67c57d17c3bc,0x2bc11e231144abe2,0x311889bfa87c4533,0x1191188c88a3202b,0xf92488c82492228f,0x9206c42778a967aa,0x49ea8f7aa37ea8cb,0x89387385381f814c,0x258e00057e024650,0x2a70124a846909,0x8006742542206495,0x882152211192388,0xc79c4636e31e2ae2,0x30df7427c4656e8a,0x255e8a28a37344a9,0xd14510da3ca28a32,0x86c0650e886c37ca,0x24de1b23f2178594,0xfc2c6be1630e23e1,0xae11e05ecb252e23,0x28fb9b2eb2eb2230,0x1943bacbacbac9bb,0xdced7406e80f1267,0xc5dc4ddc8bc81cb9,0xc75c5fc53c45c33c,0xb9c21cb9c9ff615e,0xc093b8381c0d391d,0x81249bc1c0e055c8,0x8381c0db8933e055,0xd29333c0920aa486,0xc18692271ff198e7,0x8cc69c5dc51c6621,0xe330771992faa9b5,0x537bb2575426aa6d,0x509aa49e3b967577,0x62324756d6aaaaaa,0x47f4aacaaca6cebc,0x8dd509aaad34ba45,0xeab29b542678f4ba,0xab30b542644e3b65,0x363bd1b243e3ba19,0xd7ea75ed3e2ce26e,0x1fe730675070984c,0x26132178afdddac2,0x675e41fbb0984f77,0xbb6a720709a6d372,0xcfbb6a709a6d363f,0xf15e75f15e3eed4f,0x2be96f2be98febf5,0xbeba73c87a6790f5] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 16 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x261307,0xf0984f760ee58e13,0x6f14f0984f772b0,0x67b584d3613dd84e,0xd61cf4305f099638,0x73d0e560afa304f0,0x472bf03f2bf03702,0xf02701f01700f007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d9
def R := chunk B p10u2d9 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d9 i n := chunkSafe noNext ok
theorem a0 : R 0 2 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d9 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d9
namespace Cp10u2d8
def R := chunk B p10u2d8 p10u2d9 2 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d8 i n := chunkSafe Cp10u2d9.safe ok
theorem a0 : Q 0 [0x3c01fe629ff,0x300f00f007007007] := by decide +kernel
theorem a1 : Q 8 [0x700f00700,0x700700700700f14f] := by decide +kernel
theorem a2 : R 16 1 0x7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d8
namespace Cp10u2d7
def R := chunk B p10u2d7 p10u2d8 17 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem a0 : Q 0 [0x1f53,0x9185b81bd4c0bc09,0xc09ea603e01e02e0,0x2e00e01e01f8b007] := by decide +kernel
theorem a1 : Q 8 [0xb8e3,0xc8e4608e02e38f53,0xa981b80782b82b80,0x3d4e4606e05e16f5,0x31c700fc58278078,0x1385b85b85b82381,0x3e2c0fc13c01e472,0x304701f0b703f1c7] := by decide +kernel
theorem a2 : Q 16 [0x54c2dea616f5,0x300f01705701704f] := by decide +kernel
theorem a3 : Q 24 [0xce00ff305f01,0x705f05f05f007027] := by decide +kernel
theorem a4 : Q 32 [0x67f9d6e46,0x6f5b02f06f06f01,0xf067067067017067] := by decide +kernel
theorem a5 : Q 40 [0xee0ee00e0ce,0xce0ce0ae0ce09e0,0xce0df2304706f03f] := by decide +kernel
theorem a6 : Q 48 [0x10e,0x2e10e10e00e0fe0,0xfe0ef8b077077017] := by decide +kernel
theorem a7 : R 56 3 0x3f8067087 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 59 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0x1e03e,0x3f8b00701700f00,0xf317007317d2391a] := by decide +kernel
theorem a1 : Q 8 [0x3c03e48c81e47239,0x35607e081c0dd280,0x5e881d2027207523] := by decide +kernel
theorem a2 : Q 16 [0xfb0d8607ec35,0x5eac1dc03c03d037,0x837803b0f5607e06,0xe4aec3f9eaf560ce,0x1eb6462f202f807,0xc02f91c8e4726ac1,0x5c0bcc5c13c17c01,0xf57ab05702725704,0xfd5fcd25f57ab047] := by decide +kernel
theorem a3 : Q 24 [0x4b80f,0x80784b84be2f1600,0xe03e0de11e11e02e,0xc35583bead56ab06,0x731701f05fc58438,0xfeaf57ab057d5ea,0xf560fe10e02eab55,0x83fead56ab047317] := by decide +kernel
theorem a4 : Q 32 [0xaf,0xd5c8c2dc2df56c3d,0x5c8c2bc27f57230a,0x70a7d5b0f572309f] := by decide +kernel
theorem a5 : Q 40 [0x25f5618fab0,0xb7d592b82beaf561,0x8f8bc582784b85f8,0x57ead8607ec3d585,0xf81b817863863b0d,0x8604e17ec32070bf] := by decide +kernel
theorem a6 : Q 48 [0x1ab6186b86f86,0xfe2c33c35c35c33c,0x25c1bc25f178b05f] := by decide +kernel
theorem a7 : Q 56 [0x181d230410502,0x1be1de1ce1de1df8,0xb0d70e70e70cf017] := by decide +kernel
theorem a8 : Q 64 [0x10f107,0x10f0ff017a987bea,0x987b88387fe04104,0x1c1ee0820a523123] := by decide +kernel
theorem a9 : Q 72 [0x55311f10f11710f1,0x1f11710711f41fe2,0x2e83ff54ea7530f7] := by decide +kernel
theorem a10 : Q 80 [0x12f428e23e23f,0xaa640f53a989f903,0x89bac84bc49d2207] := by decide +kernel
theorem a11 : Q 88 [0x23,0xe22e847d0af8af87,0xfd4ea627f53137a9,0xc8d2ac19c47d6d85,0x5c47c77ea625f53a,0x98a78ab87fd4ea62,0x9f531271474ab047] := by decide +kernel
theorem a12 : Q 96 [0x16710f16710,0x71670ff9187b8878,0xaf8478878ab84388,0x7d4ea629eab07f10,0xfa9d4ea627eab077] := by decide +kernel
theorem a13 : Q 104 [0x1038b788788f8b7,0x8b7a0ff167167167] := by decide +kernel
theorem a14 : Q 112 [0x30e2fe,0x31e31e2ee02e30e2,0xfe2fe2ef5316f12f] := by decide +kernel
theorem a15 : Q 120 [0x2fe32e32f8b1771d,0xf1df18717f1df17f] := by decide +kernel
theorem a16 : Q 128 [0x2b6,0x32e34e33e31e2fe3,0x3e33e2ef8b19718f] := by decide +kernel
theorem a17 : Q 136 [0x1c71b71c74,0x35e36e37e37e35e0,0x2eab618db8db8d7c] := by decide +kernel
theorem a18 : Q 144 [0x13f5,0x3a98e38df84be2c1] := by decide +kernel
theorem a19 : Q 152 [0xd8488,0x2fc2dc2bea7530a7] := by decide +kernel
theorem a20 : Q 160 [0x1073e0b381c,0xf1cf41fe38f220c7] := by decide +kernel
theorem a21 : Q 168 [0x1de001cf10,0xfd5e2c37c75c67e4] := by decide +kernel
theorem a22 : R 176 1 0x1d71a7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22))))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 177 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x178,0x13a81701f04d34d3,0x4d3640405c03cd34,0xd901c8d055669b8d,0x34d341c680383ab3,0x4d34d34d10d35003,0x82801cd34d351ba4] := by decide +kernel
theorem a1 : Q 8 [0x2ab34d34d90,0xfc0bc0fdb1c09c0,0xddb1c07f00baad56,0x1e9326e5100baca,0xb8174a405566e00f] := by decide +kernel
theorem a2 : Q 16 [0xd6cdd8d04,0xf0576070413cd34d,0x34d341559a8dc994,0xa023ecabd02fb480,0x8239a69b2035b34d] := by decide +kernel
theorem a3 : Q 24 [0x10410,0x7f041041901559a0,0x1e0ff15609eab558,0x3baac1bd57202ab3,0x5560c341607c69a6,0xed013f033e05fdb6] := by decide +kernel
theorem a4 : Q 32 [0x6b,0x603e0d6c1041ff02,0xe0afc13fb480ff5,0xb0270af5809e2af2,0xad560ee0ce0aeab5,0x5e6076e7d24ec29d,0x209fc04f9652e558,0x4be40bf9608f6e78,0x1755e965087d9406,0xfd815f6ca9a0c341] := by decide +kernel
theorem a5 : Q 40 [0xd7037,0x9dcec33d69e773b0,0x879dd4e77f364f9d,0xcec31c1fc0fe01fc,0x55855aac1dd56ab5,0x5c93b0bf051a8dd5,0x85b8205e16f5b027] := by decide +kernel
theorem a6 : Q 48 [0x492491566,0x82682ab04d816f00,0xfe01fa0af0e70e70,0x3765cec2fd69e773,0xb0a79dd4fe73b9d8,0x6f81fad92c13e9b1,0xe40d703f8ab55aac,0x25d56ab55c93b0cf] := by decide +kernel
theorem a7 : Q 56 [0x2b603f,0x5b01f052ac05d560,0x1fb003a46c9248ab] := by decide +kernel
theorem a8 : Q 64 [0x190320,0x7bc807e1fe1ff53a,0x987781bb738383dc,0xbc3deb75b0270ef] := by decide +kernel
theorem a9 : Q 72 [0x8,0x41d25588fe117cab,0x607da05e410f4924,0xc89083823e40261,0xc00010200a492064] := by decide +kernel
theorem a10 : Q 80 [0x2127495627f84,0xdf2ad81f6817904b,0xf255a047424eab4b,0x2acd49255a4ab912] := by decide +kernel
theorem a11 : Q 88 [0x924c0e981e,0x4428e92067167d85,0x7d81f303ed817e41,0x574902b8a3a60714,0xf49240c8851c13f2] := by decide +kernel
theorem a12 : Q 96 [0x24,0x903224956957207b,0x83fa4923640f74ab,0x451d56ab12755ea,0xc1de49d8b7a40de1,0x24ab4ab012492040] := by decide +kernel
theorem a13 : Q 104 [0x2,0x49655b55b9107be4,0x82bc63c63c3be773,0xb16f1675a7c58a7f,0xcc4fe76b4e14f3b9,0xd87be041d5baded8,0x27e41870f7558afa,0xad56ab13755eac25,0xe49d8bf8afd6eb61,0x1e2ee30e1df3b9d8,0xbf8abad3cef16c9e,0x2ef3bf9b27897ced,0x69c21e773b492064] := by decide +kernel
theorem a14 : Q 112 [0x9,0x24925224923640f7,0xb7052590d7a19f9,0x6beb632e34e33e3,0x2e924981c0492064] := by decide +kernel
theorem a15 : Q 120 [0x6de77,0x24558df8dfb2d973,0xb922ac6de010020a] := by decide +kernel
theorem a16 : Q 128 [0x419f839f073c6,0x5c71c3fc63c39c3f,0xc61ea7530d70ffa5,0xd2c6fe762ff4ba5c,0xee9619f4ba5c5200,0xff1b79d8b7d2d973,0xb6585fb2e9600080] := by decide +kernel
theorem a17 : Q 136 [0x55669a3e,0xe69a08ffaacd347d,0xcd34d34dc6e119aa,0xf79a0a1ef34d370,0x8cd374835f077c73,0xc79c79ea634e3ae3,0x8f00ef8efc6c71d7] := by decide +kernel
theorem a18 : Q 144 [0x2490180c840ea,0xb0701ff0081d5781,0x619039a69a68fb9a,0x683b0ff8f782ab34,0xd34d1f734d047fcd] := by decide +kernel
theorem a19 : Q 152 [0x48bcd3485,0xcd3526711390fe59,0x63485f2c84669b8d,0xd846b25a107aac1c,0x87fcd49107aaf02c,0x320f34d347dcd360] := by decide +kernel
theorem a20 : Q 160 [0x624f61c61b0c,0x91c8bd264dd9224f,0x598708f902c361e2,0x4722726725f508e4,0xae09a69a69a69a43,0xe68249e48e69a690,0xb9a682c322f22723,0xf23704d34d34d21f] := by decide +kernel
theorem a21 : Q 168 [0x28728f6070,0x4a1cd34d34d34161,0xe46e4cac89ff661e,0x847d8127f34d34d3,0x49dc9bc99c8fc9dd,0x12f91b937a257237] := by decide +kernel
theorem a22 : Q 176 [0x161b0c91cadf,0x30ca1d86c32af61a,0xaca9c63483d560b0,0xc1607d8d376c50f8,0xa7f14bec0fcf6d8d] := by decide +kernel
theorem a23 : Q 184 [0x2b7c4be5,0xceb12f82c3cc3619,0x5794fb0d865be51f,0xbe7981d22d7c4bfa,0x8fd6598659f96452,0xec32c7c5e2bfdb22,0xa7d8a3f0c6a37e79,0x208256e01041041] := by decide +kernel
theorem a24 : Q 192 [0xd00d20,0x75597f97b93397f9,0x7792f97b97792bec,0xc3d987b6d81f9e04,0xadf020825cf8b5f6] := by decide +kernel
theorem a25 : Q 200 [0x9dd6db2c5,0xae62e4eeb1ec361b,0xd8659ec36198798,0xb91bb0d8661ec361,0xb0cb1e22d86395b9,0x3bc277cc38c361b0,0xcabd86c33070603f,0x3c682c334d34d34d] := by decide +kernel
theorem a26 : Q 208 [0x264e69a69a69a42e,0xec68269a69a69a6,0xc85fe4ef217b937c,0x90bbd427745ce63f,0xc7c8dd86c330761,0xb0d865bec385b0df] := by decide +kernel
theorem a27 : Q 216 [0x18d376db611ec6,0x8f7e1ef33f33723f,0x33f32f2375599391,0x783ab32722733732,0xf04d34d34d34d21f] := by decide +kernel
theorem a28 : Q 224 [0x3b634d076d8d,0x4d34d34d34d0763,0x60269a69a69a1107,0x6360269a69a69a91] := by decide +kernel
theorem a29 : Q 232 [0x68f8cbc1c683b02,0x820820820820eac,0xd32704134d34d34d] := by decide +kernel
theorem a30 : Q 240 [0x1a7e32f,0x55aacc9c1f9e3416,0x19a69a69a69a3833,0xfc6e367ccd1c1337] := by decide +kernel
theorem a31 : Q 248 [0xab5592383b1,0xa09a69a69a69a11a,0xb99fc069e67eab55,0x9ab9a799b9abe32f] := by decide +kernel
theorem a32 : Q 256 [0x367377,0x37746be46eab6183,0x31b79b39339b7ec4,0xbe6cf8d7c18ab24f] := by decide +kernel
theorem a33 : Q 264 [0x98a,0x3cdfe6cc0f0dfca1,0xf45a2ac9fc1d0148,0xd489a68011b78277] := by decide +kernel
theorem a34 : Q 272 [0x36af6dabdb68,0x47387db15f9b795b,0x9b7c559bfaaf56ab,0x61aacabd870a9c02,0xc334d34d34d86ffa,0x629fd8e1f6db14be] := by decide +kernel
theorem a35 : Q 280 [0x36734f34738f3,0x8ff9e35f8b6df307,0xe78d86dfb62e7dab,0xdb6d5edb1b7e0410,0x76d8b5f1b7aace1d,0x57ab55b0d5659ec3] := by decide +kernel
theorem a36 : Q 288 [0x1240c39030e480,0x180c36f3573472ff] := by decide +kernel
theorem a37 : Q 296 [0x30,0xd8672e77e76e74e7,0x6e73e75ec3397075,0x559cb9d3ea8e7c13,0x4d341a09cb9a6b17,0x9a69a68361c79bbc] := by decide +kernel
theorem a38 : Q 304 [0x9f3eac,0xd361efc821ebc3bf,0x9203cf3b73df3c73,0xb761b0cf5cf3cf1c,0xe9cf3d1cf9e3a39f] := by decide +kernel
theorem a39 : Q 312 [0x4d3e704d3,0x4d46a86e04d34d34,0xd5303769b43e73e7] := by decide +kernel
theorem a40 : Q 320 [0x2b6015b7341056,0xdc1c5e07170161c3,0x4d00e2cd04d34d46,0x9a69b8104d40a80e] := by decide +kernel
theorem a41 : Q 328 [0x6e34105,0x208269ff9fb9d39,0xffe2cd3f7c59cf9f,0x7826e2e020e2e1a0,0xeaf5672e0b0e434d] := by decide +kernel
theorem a42 : Q 336 [0x4161c34104d34d3,0x4d50d3ff00fdcedd,0x1d01f167de75f8d] := by decide +kernel
theorem a43 : Q 344 [0x196074c,0xe0503e1a09a69a6,0x9aa6d920903b020e] := by decide +kernel
theorem a44 : Q 352 [0x132,0xc7affe90ec32dbe3,0x76d01581d36d92cb,0x3b207a9b6055796] := by decide +kernel
theorem a45 : Q 360 [0x606,0x59be9b02164811b6,0xc0eaf30f6d86af30,0xf6cb237658ddb6c0,0xb0f2c0e936496076] := by decide +kernel
theorem a46 : Q 368 [0x3ff3,0xcf3f7db02083907f,0x1e7a0f9cfa0bedb0,0x2c3db020838fdf1e,0x3edb6c0e2f2db6c0,0x838ddb60410762f2] := by decide +kernel
theorem a47 : Q 376 [0x4b02805814,0x2c0a012122db499,0x25b6618392192076] := by decide +kernel
theorem a48 : Q 384 [0xc30cb,0xc680ab0186000ab0,0x186304b6076c83e7,0x6e109d09d05cebc2] := by decide +kernel
theorem a49 : Q 392 [0x209a69a0d80b0,0x3e34d06b66ec09a6,0x9a0d3660000ab14b] := by decide +kernel
theorem a50 : Q 400 [0x8d4370,0x50dd0bc142f06b60,0x820820804180aacd] := by decide +kernel
theorem a51 : Q 408 [0x134d37034d06,0xe800fa21b8885e12] := by decide +kernel
theorem a52 : Q 416 [0x8682c,0xe68269a6c34d364,0x413660082082dcf,0x8d04134d361869a6,0x9a68269a6cc0d34d] := by decide +kernel
theorem a53 : Q 424 [0x4d24888f5b43f40,0x7f7f67fe88ecde86,0xe88edcf8df7f67ee,0x68ecde87e87f5b34,0xfbc134d34d34d34d] := by decide +kernel
theorem a54 : Q 432 [0x4d,0x34dc0d34d45f9dce,0xd15d1bd1bd13d19d,0x568be8ae8ae89eab] := by decide +kernel
theorem a55 : Q 440 [0x123d63e077d6d2,0x1ee9d6bd15cd9d1f,0xd9bd1ff23ba2782a,0xb34134d34d34d981] := by decide +kernel
theorem a56 : Q 448 [0x3,0x2091e007fb73e,0x2d21cd47f49746f4,0x9748ee8cec355a2f,0xfab5e91e6de1eedb] := by decide +kernel
theorem a57 : Q 456 [0x1929f6db423e,0xda24f93f83b1b013,0x4d34d34d35104d34,0xd82404d34d800041] := by decide +kernel
theorem a58 : Q 464 [0xca3d503d2dd2,0xbdd7c134d364c0d3,0x414af34134d34d36,0x49b661e8a24fecc3] := by decide +kernel
theorem a59 : Q 472 [0x1,0x935f6db423ed133d,0x8792dcd4bfc847de,0x7ea63a5388bfa98e,0xaae660710f90491,0x86f3f52fd27c41fd] := by decide +kernel
theorem a60 : Q 480 [0x199,0x37f213f79fa9ce9a,0xe26fea7382ab9981,0xc4be412461bcfd4d,0xf4cf127f6267ecc3] := by decide +kernel
theorem a61 : Q 488 [0x13b,0xf250f16779faa0e7,0xe2bfea8382c3933,0x3a7f8abc8249186,0x9ef92778a7bcfd4e,0xf37f147f724b03b6] := by decide +kernel
theorem a62 : Q 496 [0x244f78b,0x1e9046c496481896,0x61a4ab891e0a77e1,0xab61a6fb0d573b16,0xf481b1248d89206c] := by decide +kernel
theorem a63 : Q 504 [0x66f9a,0x47832cdd63e6f98c,0x3a47aad56a0e08d5,0xaad39d56ab9d8bfc,0x90493571258f5075,0x8f82ee0829feb7ce,0x9145e49163e4517] := by decide +kernel
theorem a64 : Q 512 [0xa5e5dea4e92c,0xc1eb247f4947e249,0x655a55b8a3f5b351,0xdf2af02abd36d276,0x91e0a18fca1eb2af,0x2abd5b9b681793b] := by decide +kernel
theorem a65 : Q 520 [0x7e7921,0xfd5af55753f1af6d,0xaabaac69fdfda0fa,0x9bb37aa7aa7a17a0,0xbaa3a9f9aba9ba97,0xa9faaf293a9be32f] := by decide +kernel
theorem a66 : Q 528 [0x2,0xad363aaf84a3e92f,0x221088c51702692,0x6fc01b70511c1] := by decide +kernel
theorem a67 : Q 536 [0x5774009149151c,0x408a9179e4091012,0x9f84acf14dc19fab,0x7c8a5eacf159d293,0x91b855c0abe1578b] := by decide +kernel
theorem a68 : R 544 5 (p [0x820aa,0xeaff00f3ac3aa784,0x27a6f5afaf757f57,0x71df57f1075e4577]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))) (A (A (A (s a25) (s a26)) (A (s a27) (s a28))) (A (A (s a29) (s a30)) (A (s a31) (A (s a32) (s a33))))))) (A (A (A (A (A (s a34) (s a35)) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41)))) (A (A (A (s a42) (s a43)) (A (s a44) (s a45))) (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50)))))) (A (A (A (A (s a51) (s a52)) (A (s a53) (s a54))) (A (A (s a55) (s a56)) (A (s a57) (A (s a58) (s a59))))) (A (A (A (s a60) (s a61)) (A (s a62) (s a63))) (A (A (s a64) (s a65)) (A (s a66) (A (s a67) (s a68))))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 549 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x696c4145828,0xa2809c4151145145,0x14dd805e5bd85140,0x4e2822e498385145,0x14514514dc2807c0,0x1f0d9d8a28a01714,0x5145144145476741,0xf83819a7e07022,0x805c1c2b07038114,0x11400e2cd3c50411,0x5834c208ac566a00,0x78a851400e2e1561,0x7486c8d48c534b69,0x2145428b85145164] := by decide +kernel
theorem a1 : Q 8 [0x696,0xc0160a28a07f1458,0x2a22c93674104383,0x1bc0e0702281fc1c,0xe158385c9304514,0x504115830c29322e,0x880be96027ac5b9a,0x3e42434b62e02b81,0x1c0ee06f53470339,0xa28a28a28a280fc5,0x90d02f815c0a28a0,0x37145140b2242340,0x4f5808e03fcb24b0,0xa037c92796493c28,0xa2e9653721005f05] := by decide +kernel
theorem a2 : Q 16 [0x6d9,0xd0417f818de07607,0x607037f2db24f617,0x6063781db3a107c0,0xcbb020d7cb6c93c6,0x96cd2d8b81145c68,0xa28a28a28a28a2c8,0xff341ee283bcb60,0xe734506f8a0d7145,0x1450538a28a280dc,0x51451404e28a08f1,0x5d6ebd9d0419e083,0x1f022bc0e0450538,0x381c2e498228a282,0x8ac1158acdc0bf0,0x5b82bc5c28a0a714,0x5145c93170a28228,0xa28bb3a0827c104b,0xe0703811411e0e07,0xac1c2e498228a28,0x30c26d6c58010e2c] := by decide +kernel
theorem a3 : Q 24 [0xd15565b145145145,0x145160a88a2c15d7,0x21b2304d15057d0a,0x803f014230af820a,0xab83811583812dc,0x8c10669e08208208,0x321a5b0ab9b90a28,0xa2a14514542a4c51,0x402e28a28a28aeb0,0x4107b82ee073a0e0,0x426e084bf0381ce9,0xb84609a69a082e83,0xc208a28208a0e04,0x560e076498381c0c,0x9829e683dc28f238,0xde0417e13f163782,0x6e28a1271420e0ef,0x67811c501f82dc0,0x5e09f93609782127,0x703a504b60e7074,0x6c1c0c707025b08f,0xc6c22e082be2ae5b,0x41087820c6c1861] := by decide +kernel
theorem a4 : Q 32 [0x1a5b164077,0xc02bc0bbc85b05b2,0xd96c1ce5b2d96c2d,0xe0b73b9dc2da3201,0x42ae04ee16cd801a,0xe2242340c4167514,0x7c964243628e2820,0xd0b3814515f628a0,0x502c86ed5b14582c] := by decide +kernel
theorem a5 : Q 40 [0x5df020cc,0xb0212fc19fc18f1b,0x4c8c8177ad849c0d,0xf033eb01be16f16c,0xb616f5916cb611f2,0xde2d96f461c4a1f4,0x91670cba418f4b01,0xbf2ca54b16c30f96,0x5969a3c6c22eb29a,0x3e8abca1e68e5bd2,0xca17f015f028829a,0x8041c0b0407fc869,0xb02ee0435134d341,0xee21a89a21a89b24] := by decide +kernel
theorem a6 : Q 48 [0x1b0b,0xb031bc0ed9d0dbec,0x835f96d9266cec50,0xd7e428a28a851451,0x50a9314514514515,0xd66d6c58010e2c34,0xb600b0514503f8a2,0xc15116481a73640a,0x7c03bc0d3d6e40a3,0xc037c86d6e409fc0,0x33c36b66c813786c] := by decide +kernel
theorem a7 : Q 56 [0x9249240dfc9249,0x115241a16e496492,0x40a49038f2052486,0x692cf1c8c3ad2cd1,0xe1b01a2c92492481,0xbf85ba5ca59a0514,0xd0db81616cd0d788,0x6c55c5c2a0dba154] := by decide +kernel
theorem a8 : Q 64 [0x1a,0x4903af2003cdc83a,0xe90a28a2a4f6145d,0x85145045145003c8,0x839f12145921a1cf,0x523150a0873522d8,0xa85150a28a07f145,0x1643522d8a90a931,0x45c28a28a0b38515,0xa28b21b5b164043,0xc161a5b104145140,0xfe20a88a20a88b24] := by decide +kernel
theorem a9 : Q 72 [0x4a3,0x5e948d6592493156,0x493c85172cb0a931,0x6362a45182222083,0xe71ef82002f4e001,0xf3080080bd38007c,0xe3de100007da0800,0x28a9f69314540514,0x811086811824004,0x8e1022a092653b7,0x496a27edb28abe91,0xe492362ae0a17513,0xc3ae01f367685cff,0x8a2e428a2e145145,0x14500b8b85145145] := by decide +kernel
theorem a10 : Q 80 [0x1a5b45b1442e1e74,0x47107881f46c3fe,0x83ee68a28a28a28a,0x28a280fe4343de83,0xce90a2e145c93145,0x1451451406f20354,0xf92077c1a1df1451,0x4582bac51600128d,0x7a5235964924f2c9,0x2790a2e5926b0a93,0x16362a4514946bd2,0x5238dac9649a4946,0xbd291ac96492ad80,0x946bd291c6d65926,0x9249e5924f2145cb,0x2c2a4c58d8a9f6fb] := by decide +kernel
theorem a11 : Q 88 [0x2,0x217924c22f71c904,0x1f201dc45f187d23,0xf24103c806f113c,0x61e40ffc10f819e3,0xf207de019c141ef,0x94b904805fa5b8e4,0x81e7900afb3a2885,0xd64b321efc812dc6,0xc1db6d54fdb013e4] := by decide +kernel
theorem a12 : Q 96 [0x696f2,0x145145145c28aa44,0xa35e948d65924931,0x56493c85172cb0a9,0x316362a451369790,0xa2e42a4c5428a2e1,0x45521a23fc85c854,0x98a28a2e145d21a9,0x52c5152152628a85,0x145141645428a28a,0x28a6c918716086c9,0x4b91015f70516415,0xb11880a29a23714,0x51457d8a2a145800] := by decide +kernel
theorem a13 : Q 104 [0x2424748b6b2c855,0x924f2145cb2c2a4c,0x503f8a9144d92aff,0x46e0d820a2882c1,0x60aeb820a2bec0af,0xb1643459228e2c82,0xa228169828a2c82c,0x162220a29a6e46c6,0xbcd91e469a8d34dc,0x69aa436462a4946b,0xd25238dac9649a49,0x6c921556e4364792] := by decide +kernel
theorem a14 : Q 112 [0x68,0x97f2172152628a85,0x145c28aa4015000c,0x1000012ba0801925,0x59f9b2d0da508800,0x127e09500019509,0x5840c92ac9a92a36,0x1180fb0049e00000,0x8506a5148241,0xe00424f5848ea286,0xc360820819625780,0x24f00001015212,0x382b26724815964c,0x9bb2cb02c82e8291,0x45242475238dac96,0x49a496490a9021e4] := by decide +kernel
theorem a15 : Q 120 [0x73a2c,0x7481157a40b20a2d,0x831b11f82082ce07,0x60410412f202854f,0x902c8229fc2bf045,0x6e0831bc0e064345,0x5e854e8542a14514,0x5145140fe28b8514,0x11e2c86a429f1521,0x52628b85145059c2,0x8a8514591213782b,0x267248111acb264d,0xd9640bb94b2a484d,0xe852e28f592c9349,0x2143e490a813f202,0x846287481133e40b,0x20897f09fc113b82,0x825f03b48909bd2,0x133acb2156493c85,0x172c850478a9d6eb] := by decide +kernel
theorem a16 : Q 128 [0x490b5d52c5fe96,0x652c934924b24d21,0x52067c80a408b3f2,0x59a5e17b822ef04,0x10418f81c0c89216,0xba492491bb259236,0x4490b5d48e369649,0xa49649205fc89265,0x2c9249665242a05b,0xc82cf523c2e716f8,0x2bd216ba42cf5926,0xb2156428b9658549,0x8a0a7152289a5b54,0xb428b1c51410e09f] := by decide +kernel
theorem a17 : Q 136 [0x9216ba45b5924964,0x9037c049245b187a,0xc92183a48241af00,0xd2de485145150a28,0xb85154892c9649a4,0x2a42c9b2db2c2e59,0x489249249a490bb2,0xcb242c892492690a,0x92592c9348591216,0xb82b248159959326,0xecb2c0b20ba0a451] := by decide +kernel
theorem a18 : Q 144 [0x249659648b7224,0xca4247490ab2c924,0x8d59648d91249259,0x659207fc88549ac9,0x649a491ab2c91b21,0xa347590b5f0cfd24,0x32f596430734dcb2,0xc689bcd07b9a9145,0x2424745b19bac964,0x9a492c9079d2077c,0x832f48b7916c64e2,0xcf2de2d96c63e2a7,0x2dcec1cf862f8b72,0x24964b24d2492364] := by decide +kernel
theorem a19 : Q 152 [0x24ca40acb248,0x64e0ac99c85d9658,0x1641158291446ef9,0x220748b632704b6,0x5b18f8bdcb7238de,0xc2e72de49e2dc8f0,0x22df8ab822bf2dce,0xc23f2459c6dfb0d9,0xc11038381c0e04b6,0x35f070385de0e91c,0x6f023578abc6f020,0x8adc18dcd3c22e0e,0x9651a7820a408c5d,0x2059050b9e960820,0xb3b20410421fb2a9,0x32902b2cca4861f9,0x64ce5232de596059,0x6360a5554ca4860,0xe0ac99cca4816564,0x6ecb2c0b20ba0a55,0x5492690c1d241259,0x21520db808549ac9,0x649a492596592364] := by decide +kernel
theorem a20 : Q 160 [0xebd,0x48d07fc40e14709f,0xa4874f92d1b492c9,0x2439f4872f22437f,0x4a46b2c9219be51b,0xc85ff948cb71bcb2,0xd4b1c7c55e372348,0xa2921c3a91c6d649,0x2c9241f74827f225,0x1af4a46b2c926924,0xf2c927924c5172cb,0xa9316362a451490,0x91d24a4637f592d1,0xaf49646a41379065,0xe09a91a0c8f0ddc1,0x1b38208212fc0e06,0x4197c8e46840e127] := by decide +kernel
theorem a21 : Q 168 [0x932902,0xb2c921db82b26721,0x7659605904560a45,0x1492490edd25238d,0xac9659248b726cb6,0x590efd65a96f9646,0x9b8d3524721dfed9,0x65876fb65a762e0a,0xbec9489249249c8d,0x659248d48b722492,0x4b6cb240c88d8d7a,0xc968d7a48d596490,0x322490ebc74eb258,0x70e92c841e9053e4] := by decide +kernel
theorem a22 : Q 176 [0x9291229291258dd1,0x23248913644922da,0xc94495722987cf07,0xbf0b707afb3a3cf5,0x92cc8f1f22d83b6d,0xaaffb690d2da8a38,0xa3cf468f1d2428a8,0x51724c5160a28b22,0x43bf4b211e4903b2,0xd3b746ac84784681,0x732ca861c877fb6,0xcced85d960afe4a4] := by decide +kernel
theorem a23 : Q 184 [0xd52083c79,0x2ce6c51f41648a4,0x80d9041641321527,0x582bac5904160a8,0x8a2bee48929124a4,0x48a5a28fa24628f2,0x48a3a203d6e4d944,0x87cf96076d1479b6,0x910f7e2c0e8a4524,0x2d8fff6d26c3f793,0x4a0e070334b14792,0x28f269769a3c83ef,0xda403d7932201a62,0x1959228f34444d95] := by decide +kernel
theorem a24 : Q 192 [0x117,0xc822a59b2083df2d,0x8c7e52e52ea4f4ba,0x5ca5c65c8a386fcb,0x71470b7cc9903c00,0x2243bf820a93a022,0x82248a9044a28b0e,0xde2891904160b128,0xa4822c30f08212bd,0x2e411974b2dd2d25,0x144838d618384109,0x3d450d34d34d9297,0x2202bee0a2c828b1,0x1880a28180811c20,0x46082486c83cf901] := by decide +kernel
theorem a25 : Q 200 [0xa29038e0891586,0x8f1448c821a69a6a,0x5a082245619f8891,0x821b244a4922442c,0x9391232090b72251,0x481c70448ac2478a,0x246410d86c5208a4,0x11619bc51234b904,0x65d2cb74b9065f04,0x5f02ef00a5ba9044,0xa28b0c9e28919041,0x60b082f141f3c85b] := by decide +kernel
theorem a26 : Q 208 [0x1410448ac38,0x7112304364894822,0x5322e0891586ff14,0x48c61e413e7187ad,0xc61f692105e4c8e4,0xb3269628f209323,0xb2b22117e906ef16,0x8a48240cf90bc85e,0x22795fe4c81f7ff1,0xffc59c6df9361b0d,0x87938b3e4c32f93c,0x988be41303018609,0xb38f811b3cd34b18,0x7d230f34d2ec18f8,0x427117c8252e9729,0x707ee5b1afca5ca5,0xd49e974b94b8cb94,0xb0e396e961879932,0xf909c44f2bfc990,0x7effe3ef8b38d3f2,0x79361dcd879361dc,0xf27167c985ff2793] := by decide +kernel
theorem a27 : Q 216 [0x3511bc5,0x428a2919c5c93c2e,0x9701841023840888,0x24920ebe08bdc703,0x4f1c669be9b2461c,0x58043f1451299c70,0x448ac3a78a2448bf,0x208e322790ffd22f,0xa2e461e4839f8447,0x21b915c89f2461e0,0x22390fe41cbc21bc] := by decide +kernel
theorem a28 : Q 224 [0x12,0x12fe4964924263c8,0x4af9090f098e096e,0x2129e16c0d212fe4,0x9e39212de4920923,0xae41493e288eb148,0xff00a692bd979129,0xc51493f90ac8a28a,0x28a2ec28a291dc5c,0x2822bc09bb125c90,0xe46f34b628a28a48,0xf145148fe2ece824,0x970703818de04524,0x78381c2b070a4771,0x41141148ce0822b3,0x490e5b14523f8a28,0xa477140a2cb85c93] := by decide +kernel
theorem a29 : Q 232 [0x694fca6f05,0x14514a2e28a4ff16,0xaeb15211a297ac5,0x2728fe59258528be,0x5924f24c564f7c92,0x628b854846962879,0x41f2c92c293ff2cb,0x2cb24c564f7428a2,0x8bb1ba13be137c90,0xe2a277e84e7909af,0xb731acb273c9058,0x2bac51452678a291,0xfc5141a4df65935c,0x1c28a4cf070a2b14,0x514514514523b838,0x5498a083212fe491,0x1924924364824346] := by decide +kernel
theorem a30 : Q 240 [0x18d659acb1,0x70228229a28a28a2,0x8a28a28a28a5cf34,0xb8e296fd965b734b,0x5e68a5a714514514,0x52bb8a2945c52678,0xa28a2fa48f1452af,0xece8259f04b2f81c,0x8af02295dc1c0e1,0x724c5141141158ac,0x104566e2c7961caf,0xe2e1452bb8a28a2e,0x498228a28a08a28b,0xb3a095bc12b3e070,0x38114abe0e070385,0x62e498a2822822b1,0x5a4c8bb229facb14,0xbf32e3dfb43596cb,0xc537293943e155ca,0x9ea3de5473451451,0x4514514a3e28a507] := by decide +kernel
theorem a31 : Q 248 [0x81d98fc,0x14098dc1c08ac1c4,0xa705960820831b04,0x10413597918dcd15,0xa28a28a2927d0a2,0x8a28a2923c514104,0xb8e0bb81c0e74130,0x782607c08ef038dc,0x2334d04d05d74105,0xd04514104507022b,0x703b24c1c0e0410,0x718bcd2e3989ea7e,0x3c61f04c2e68258f,0x3078a297fcbbe296,0xfcb3e52714a3e4df,0x2c3ea4972b7ec607,0x4bfe0c67f038165,0x96dc1de307038b2e,0xb2cbefe32f7b2fe,0x6095fc18de0412f3,0x820765df04d8cfe0,0x96bc1c08ac1c4d7,0x4bae0820831bc08,0x20ed9d04b1f81f1e,0x760703812d3e5b6] := by decide +kernel
theorem a32 : Q 256 [0xd,0x8a3a06486995e0a2,0x8a28aeb82a228b05,0x759b5306416193cd,0x65c920b0575c1451,0x4514514c8fb3a099,0x3c1f1e07038114c8,0xe0e07038562e498a,0x2822822b158208ac,0xddbe785161a2b0d9,0x628a28a28a28a2c1,0x45145160aeb36a60,0xa04dc63f1495e497] := by decide +kernel
theorem a33 : Q 264 [0x4063f1498,0xf242e7c34d866781,0x190d86cb0d34b8e6,0xc3497f0d34d86b2d,0x97242df94de199f4,0x65c65b2d96cb2dbb,0x2d9665f8cbf196e1,0x6e76341616bc9ce5,0xb82831b92dcb6908,0xd039195d451f6cb4] := by decide +kernel
theorem a34 : Q 272 [0xda465c99152,0x604c2ecb93699637,0xe7a4860f36199f02,0xc0503813039a3f1,0x9fe69b199f17fca9,0xf0d1eb153c165e65,0xb2ccbeb265b2d965,0xf765b2cd0fa697e7,0xa30e919fd2c54fd5,0xdf5925996677cb2c,0xb78d68f7f8cbde99,0x666fc5e8ab8d2177,0xc52778b0baff3d14] := by decide +kernel
theorem a35 : Q 280 [0x6c8f020fcc51,0x4d6e696cd158628a,0x28a28a28a28a28a6,0xaf145145374c6b70,0x29aa4828a29abe08,0x5428a2ece826b70,0x70381c08a6af070a,0xc1c0e04504504562,0x8208ac1045608ac5,0x66a734fc90c5e557,0x86a734bc90c4e54f,0x869f34bc861f2a3c] := by decide +kernel
theorem a36 : Q 288 [0x646,0xf7148de6e34def85,0x145045141158a282,0x28a28a28a467002a,0x8000046ef088de6e,0x86ef905145045720,0xa28305045145148c,0xe29b3b36b9b3c143,0xcdce6df345150a28,0xa6c7028a50734dae,0x8514d7e05140a28a,0x4ffd9d04d9e6c707,0x381c08a6bf070ac,0x1c0e158228a28208,0xac1045608ac564f7] := by decide +kernel
theorem a37 : Q 296 [0x31e1cd3af,0x827373bf8334f34e,0xee08ae50e76f1451,0x4eae73f3979bdcd9,0xe29b1ce3e70f24bd,0x2bf6ce827370703b,0x3813a7edb6d8d9d,0x9a08a08a2822b14d,0x1451451451451451,0x453b39a75f14eae2,0x9d3e28e68bab1453,0x938a28a747145145,0x14535f8a28a71714,0x53838a48fa57ece8,0x273f045781c0e045,0x3938381c08a08a08,0xac5041158208ac11,0x58acdc7373978b85,0x14e4e28a08a2822b,0x145045145145d9d0,0x4e3e0e07038114e2,0xe0e070ac1c08a08a,0x8ac5041158ac104,0x57484f6741387838,0x1c0e0453838381c2,0xb07026ff14114114,0x104562b04115b213] := by decide +kernel
theorem a38 : Q 304 [0xd5,0x514e8e00a28a29b,0xb6c28a0d175628a2,0x8a28a28145145145,0x7da14514d04d0602,0x7973778a497073a7,0x970663c783811582,0xcee020820c06104,0x1063608208269e3c,0xd9dc145164145160,0xa28a28a48f828a28,0xa08275f073a0e070,0x276f070381c09a09,0xa0ba6820ba082e82,0xeba08a2822838115,0x8208381c0e041041] := by decide +kernel
theorem a39 : Q 312 [0xdd0eee05374c7,0x6f06a879742c90ec,0xe6c352869a75f820,0x351a69a6cee0a757,0x6d75053c7a85b52,0x2454ee08146d16c0] := by decide +kernel
theorem a40 : Q 320 [0x6d2,0xe4120160b2c1453d,0x38b0575c028a2c16,0x6ce827af07c781c0,0xe0453d38381c0e15,0x8b92628a08a08ac5,0x78104566c55f020d,0x6c514c9e6cecd155,0x628a28a28a28a28a,0x28a28a28a64737e7,0xa4864f161acb9241,0x60b2c1453238b057,0x5c145161e7e1a787,0x6e73cfe877f06df] := by decide +kernel
theorem a41 : Q 328 [0x7e70300020,0x3e39b7e03efe40,0xf7e6df0008d9f5c0,0x1007b736bc0696c,0xb67b7429b3cf5e7c,0xf3e3e9379efcd145,0x170a28a29b1c5145,0x14504545b04104b6,0xc6c1076041f1826,0x9edcb790a28a28a2,0x9afc5145c28a7a7c,0x29b187d3410f5e2c] := by decide +kernel
theorem a42 : Q 336 [0x6a01e1ffe,0x41451453f7c828a2,0x8a28a28a51714d1a,0x647f7029a14120a2,0x8a7ef80402a140a2,0xece827f7070381c0,0x8a7ef070ac1c0e04,0x5045045628208ac1,0x4560822b15a4120,0x950508b202502412,0x4600600a81a0931,0xf5c22d89de18007e,0x73ef80803e79b9e0] := by decide +kernel
theorem a43 : Q 344 [0x84741f8000,0x481f08aae0042381,0x804a80004102e115,0x3d07f90407a0dc0a,0x4052044408078046,0xd41014fc0023682f,0x280ffe114df,0x6745413e064d0a01,0xf404b71b064c26d8,0xa5f8d2dc2de4139f,0xfcfee2949d03e817,0xd1b4078a29a28a28,0xa28a28a28a2947c5] := by decide +kernel
theorem a44 : Q 352 [0x73a867041485f,0x90184185b0636083,0x202140412b3826a1,0x7e0a85828a851451,0x4514e2e2e028a295,0x7f0a2a13cda9a050,0x228a29c3d0ae64f3,0x5968542a150a28a2,0x8bb0a29c1c5c28a8,0x4f14514c8e08a0e4,0x2e40b20ec0ed8104,0xdfe0e04115e07674,0x142b8381c0e04542,0x78381c0e17022822,0x82cb208ad9098208,0xac115a0bc16f40cb,0x2909102209e0416] := by decide +kernel
theorem a45 : Q 360 [0x1a5bc8,0x5828a2a1453a38aa,0x614544be14da5c04,0x1050a28a73f2cf82,0x8290df2030c4478,0x288704190150104b,0x2e09b2380828e6e5,0x8f04104514e5e587,0x437c887f050ee57f,0x350df05150b05428,0xa28a28a727160a28,0xa295df0a696e020a,0x4338a29c7cade857] := by decide +kernel
theorem a46 : Q 368 [0x428a79731f8b23,0x8082b033b65c991d,0x9cb9e6c34d3522be,0x2351a69a69a69d7c,0xd869a69a5c7c69a5,0xb85b151ffcf6e757,0x2dfa2bc15216eb9e,0x86f2dc2d96d14e5b,0x9dc889f51965b2db,0xb2d0a78f9d8a6371,0x596696e0a8e9e5a7] := by decide +kernel
theorem a47 : Q 376 [0x47f96e0290,0x1e7bf3bfa3dcd477,0xc050a29ddd1ce6c8,0xe020a34d3b7983d1,0x5e09a69a0a88df05,0x19e083202a020981,0xc1457820c40b8a5f,0xf46fe80a05e42dd7,0x3c12d96d14e88f9d,0x828d7910fe5b0603,0x23050ee5b0637236,0x596cbeecbd919e0a,0x5c1c0e07025b463,0x8381c88707028bfa,0xd828b706375b041f,0x1c6cbde083e30418,0xa44fc80c20c43f8,0x20c0a020979c1069] := by decide +kernel
theorem a48 : Q 384 [0x3610247e4c8,0xc061008d06d009b2,0xa5b82ad5b0e0892f,0x493c48fb2e6cea45,0xf03268521fa16c19,0x309b6c696e6c9173,0x8f8b0d487c905160,0xa28a717808145145,0x8a41e23fcd481f3,0xe79e1cc5e9072da3,0xbd440b9f1cefe627] := by decide +kernel
theorem a49 : Q 392 [0xec05204,0x4410282243c195cd,0xc34c11c7e0161a02,0x804828a29c5c415d,0x605420150a2bac0a,0x28007606012a0001,0x38f8013ee003b00,0x4100104fb000a71,0x7083ed04fb08575e,0xd14892fd30304db6,0x8c4938981da0433,0x2e6d90d926e86541,0xc303b21b68f7ac25] := by decide +kernel
theorem a50 : Q 400 [0x5b4179f5e76,0x32c00948115f004,0x2385243338104820,0x49fc1125e032c042,0x3800208001111b41,0x4d1c009274538429,0x6146c22d997c4120,0x4200221808049249,0x2465c9002d814da5,0xc82402c165828a89,0x7160aeb805160b00,0x1d80910244917081] := by decide +kernel
theorem a51 : Q 408 [0x6c61f4d0447,0x38b360a24fe4c882,0x20308ca0db4a3010,0x2200423801580050,0x8dfd028804a834,0x7e0a52c4991c0a35,0xe00a0cad2f0d8001,0x8e8201502909908,0x1919e10c12a1633,0xf808470004100296,0x146c009374638429,0x6146c22d99df0429,0x610cae0517e8054b,0xcb68f781676832c4] := by decide +kernel
theorem a52 : Q 416 [0x924,0x9149808248cc88c9,0x24b3002098467c02,0x86076d948e47b080,0x8848120e200108e,0x11f9e1e7cd901a9c,0x23fd07e7df3cf809,0x4780b7b6c07cd28f,0xf3d223dd06f00004,0x4209022204604778,0x8005425661641187] := by decide +kernel
theorem a53 : Q 424 [0x8a9966820d4d3,0x2c1f1820820826a5,0xfd2658a2cb5c5145,0x145145c93170a28a,0x94f14dd4b69674af,0xc4bbea92de68a281,0x45152af0d4b38145,0x8d8a2a53e0a28a2c,0x1b3a0a57d2ae0e07,0x3811529e0acf038,0x560e163693045145,0x41a410456005408,0xa4029210212496,0x4924966925980104] := by decide +kernel
theorem a54 : Q 432 [0x1,0xb137e09b0514c628,0xa08ab3145163df05,0x145428228a2a67d4,0x65c4a16e44dbc924,0x4d7a69e482265d2e,0xf244d7c922924824,0x898f4b7a69d08987,0x4b7c9249e34cfc92,0x41244bfa59cdd596,0xcb4bfa15257d32fa,0xe4c7a8f7a61cd428,0xa28a28a28a2a55c5] := by decide +kernel
theorem a55 : Q 440 [0x100802aa409d7015,0x905112820802a640,0x5b10056002097435,0x3af225f31b316e61,0x45628a28b2182c17,0x414514504514d933,0xcec4c04014100554,0x8139e02b20a244e3,0xa86a73cb65b170b9,0x37e6a71e7628a9bf] := by decide +kernel
theorem a56 : Q 448 [0x3716a17029a8514,0x51541e05140aa8a2,0xac68aa17d4d14515,0x41e28a28b3bf1451,0x45150a28a2b14514,0x514d42a469aa0706,0x9a0d5545854fba4e,0x38ab166a81c5c58a,0x9fff99a9f7345163,0xde28a9ef14516362,0x8a2a4c5163de2a4d,0xd628a9e714514515,0xe09df14d4ef826ce,0xc5141156628a28ac,0x1485428228ac1145] := by decide +kernel
theorem a57 : Q 456 [0x1b145e09b05318,0x29ffd218cd153eea,0x57045345527fa68a,0x28a2acc51541e28a,0x28a2a1451529e28a,0x28a29b148e2826c1,0x4531822acc51454f,0x7c82c150a08a2b14,0x11411428fcd3546e,0x28b1b005028a298f,0xa68ab314534514d,0x14d8a2f14d828a63,0x1451458f7c828210,0xa28229b144e09b05,0x14c62822acc51454,0xf3c82c145150a282,0x28ac114114d50f82,0x84668a08ab314514,0x1d85141169141145] := by decide +kernel
theorem a58 : Q 464 [0x2b611,0xbab51f8a8d075681,0x51be2e0c01b262e0,0xa2837170d9950e2e,0xca8734c629b8b93b,0x80e045d013626682,0x2a9fc18a5f06aee6,0x9aa0790d86a34135,0xd34134134d9dcec1,0x14552790d42e95f8,0xa773626a6fc5c7be,0x4517a99e47bcd142,0x97c5145523a8fd0a,0x9bf4aba89d43e9df] := by decide +kernel
theorem a59 : Q 472 [0x5,0x48604d53fa02a069,0xa1020a42aa7d52e1,0x4ee9770a9fc58537,0x8142a5f1614ce96f,0xa8f345c5c0a5f34,0x20a87151b8b814ae,0x2836773b0a4f4b38] := by decide +kernel
theorem a60 : Q 480 [0x6b2c4095,0x6e05362adc1360a2,0x98c5045598a28aaa,0x7905828a28a28228,0xac50450450290804,0x155e12b67c86aabc,0x51451455538a28a2,0x8aa1a10a05145553,0x814575815f6a2492,0x14104120950194,0x82412b814104a880,0x4b24014104a8800] := by decide +kernel
theorem a61 : Q 488 [0x3625f364ff82,0x2a7de4ce9cf35973,0xb30a2b145153de2,0x8aa0b0550d563cd3,0xa2b1451454f38b0,0x582a86cccb166145,0x628a28b21828828a,0x9314514502910008,0x2afd40203557e0e3,0x1830b60a557e34b7,0xb65b55f8a2aadc5] := by decide +kernel
theorem a62 : Q 496 [0x2010055482,0x25e02b20a225001d,0x80804024acfb67c8,0x680850051454f381,0x4214514549a88200,0x76000820000fb412,0x4c002a79c2085318,0x45140d5678a28a28,0xa9e7145154345819,0x700aa8b05960a28a,0x2816230510514536,0x63633e68b12f991a,0x6a81cd354361aa4d,0xa33fa25f26f9a43a,0x6136041076071785] := by decide +kernel
theorem a63 : Q 504 [0x36db6676c0,0x8ac100e1543f8dc6,0xb2c105605bc5c80d,0x89796f285c534b60,0xe1451451541e28a2,0x8228228a29a054e0,0x4040233e84896520,0x8a44233e80581480] := by decide +kernel
theorem a64 : Q 512 [0xc78d58fc593820e,0x36658fcc28ac5145,0x16430582e828a931,0x450459b44f60562e,0xa6cb2364d31a683b,0x6d3689e587ac1e69,0xe9b0caff041db02,0xae717657f9a63c6a,0xbbe2bdc1051aaef9,0xa6145628a28aadf1,0x54160aa0a6c57382,0x6c145318a08ab314,0x5155bf20b0514114,0x5608a08bb02ad75b,0x6423436d91a09bb6] := by decide +kernel
theorem a65 : Q 520 [0xc99e68e0103b040,0x20a581899a6820e0,0x567ea3f045041009,0xa302ee070268269a,0x82082082082b479,0xb44f60568ea6cb3f,0x2d83b02ea897c9a6,0x51be9183b6d3689e,0xc0ccb2364d81bb6d,0x3689e897c9be690e,0xc30381d81517e31e,0x897c59ba34b71972,0x2cbd44e2a1415979,0xa63c6c2dab1f0281] := by decide +kernel
theorem a66 : Q 528 [0x1a6594da27b02b,0x4742c9a6170a0edb,0x4da27a25f26f9a43,0xa6c3020ed8152be1,0x76db02b47d96469a,0xe071b8d376db6d1,0x3c5b5b7ec0ad9f03,0xb03b020edb02a4fc,0x97fda6ca6c63d817,0x50b269850283b6db,0x6d13c0ad7d4cb646,0xc9a6371a0edb4da2,0x7996b579a43b4876,0x1b038115ec0a91f0,0xb8c78d65c5a7820a] := by decide +kernel
theorem a67 : Q 536 [0xd365368,0x9ec0ba85934c2e14,0x1db65bfcc0c53e62,0xdc4d69e0cee42ecb,0x2dc4be4df277207a,0x2cdc113b2dac9e46,0x96fc60d4c16598f,0x1b166ecbc0a074d9,0x4d8c7b02ea164d30,0xa05076db44a26965,0xbb853425a80c5920,0x828cf820a00a8982,0xa04100826aa1c11,0x502083a6ca6d13d8,0x1750b26985c283b6,0xda6d3689e0744be4,0xdf34874d84ef03b6] := by decide +kernel
theorem a68 : Q 544 [0x1b6c0ae3f2ef,0xd76fb02b9fc0ec08,0x20eca77c997cbbfc,0x5bca6f4c7a99c5db,0x2edf02b97c0ec0e0,0x41db60575f931fb6,0x5c3c4bf0381c0e07,0x49bc1c0e5ab83347,0xd8b8f7c4bc165ae9,0xe4ce5b8f7820820c,0xd973f8b6b9793618,0x1076d81533e4c3ed,0x3689ec0ae3f44bd7,0xf34874d8020eca5,0xfc6e899b2aef12f8,0xb7f041513897cc2a] := by decide +kernel
theorem a69 : Q 552 [0xd2dc65c5e7a89c59,0xb69b0ae25f269b0d,0x8176778ddb6596d8,0xc60e0703b02eacca,0xc0e041db6db44cdc,0xe076592c0e041db,0x600e076141a09a0e,0x62628229a082082,0xecb8f3702b77c0e,0x7322820e076f626,0x6a9fcd04d58b9a68,0x20820af1f6d96d96,0xdfb60642ea25e5b0,0x703a77a46cbdb6d3,0x65365b3ed817516c,0xb734d3bc5b65edb6] := by decide +kernel
theorem a70 : Q 560 [0x6b2e0802513e,0x2c800ee4024df20,0x4020a27103ae6,0xd920b6041181c82c,0xa1955b2f7f6c86d,0x90ca820b2c60762d,0x32f2f5d206306405,0x32f600c80ed20184,0x3180540cb0263579,0xe0e31830b60a567e] := by decide +kernel
theorem a71 : Q 568 [0x1820,0x10cae1815b3a13b0,0x99f4800846021004,0x3210441089a0b24b,0x280cb24a266e492,0x548002a021184110,0xcb470800804550,0x420b04400885633f,0x64f1a10955400104,0xa8032cfc21ab083a,0xd08844c242312021,0x526812a90d92540,0x3b8200104179e20] := by decide +kernel
theorem a72 : Q 576 [0x2011308472,0x4420904420882113,0x410c0a0205135847,0x202824be79020320,0x92f9d0d92095c0a0,0x8040000770003b80,0xc0965041a4022602,0x11c9108241108220,0x844d0416050002a0,0x820000aa095640,0xcb6f084ee96878d0] := by decide +kernel
theorem a73 : Q 584 [0xc601ccb900d04802,0xa15304088420b6bc,0x8b7f100564000104,0xa2219043218289a0,0x82c900025bb8c900,0x10c8463d49a18208,0x8f21da4bf743648,0x25702820108144d6,0x49c892fde4080280,0x4b24c2497de010b0,0x280497df964b0280] := by decide +kernel
theorem a74 : Q 592 [0x1825590,0xa8012fbc20a81976,0xe1060bb01d04d7a0,0xc170baf4b78607b0,0x1c05ff8586070210,0x3131b02b9f4152e1,0x34e90c0b78b0a418,0x21821950702b9741,0x7ff8b09200054608,0x2a15002498415032,0xe3c2028416000550,0x4c80a8012fdc20a8,0x1970e10c5d4d0450] := by decide +kernel
theorem a75 : Q 600 [0xc270016c60146,0x1c25432c00a80024,0x800030bd2400d1b0,0x82ba2ae951a3dea8,0x8002d80184e140cb,0x6c8c105214c9f0d,0x2de428a85150a28a,0x28a28a64714575e0,0x950808d60583e010,0x900b200e40040001,0x5dfaa7c28135,0xea97354068153810] := by decide +kernel
theorem a76 : Q 608 [0x2009,0x58186e2082210014,0x40200c3f5202dc02,0x4a9c806c9c918703,0xcc583c5a5c311c30,0xbe961c7100900623,0x854c9016c4023725,0x4c412e8c3e4e4464,0x9240249240a888c9,0x26f822888a9c9230,0xe0798b078b4b861f,0x8613c51c37e9251d,0x8d3aec3739873d06,0x696f2145c2ba8588,0x5040a28a28ab0b85] := by decide +kernel
theorem a77 : Q 616 [0x332dcd647b2be471,0xbc0b19d94e2c6f32,0x7c5145643b1be4ee,0x2b17d89e010f2779,0xb67416338381d81c,0xb1ff49df6cb1a5b,0x34517c781145c68a,0x28a28a28a281458c,0x973591e2b21cb668,0xac7f15562b1dc514,0x562b8a28b5c71451,0x4514515f6281feb8,0xe28aebd9d058de0e,0x45781c08ac57070,0x38593be04517020b,0xec1158ac1d29b98c,0xec5f170a2b15c514,0x5163785c28a08145,0x9a313cd6278a0d6c,0x51411458d8a28ac5,0x8851451669f85045] := by decide +kernel
theorem a78 : Q 624 [0x1a05828,0xac7782c14516006e,0xd5b145868aab1451,0x45145145160aeb16,0x14510d918268a99,0x8f8142366383932f,0xc1c08ac191825bc0,0x820804104105686b,0x2fcd150a28a2e428,0xa2e1451451451451,0x70a082c8f07039d0,0x702c9f070381c6e2,0xbf0269b8106905d7,0x41d28228a08a0e04,0x5608a0e07038020c] := by decide +kernel
theorem a79 : Q 632 [0x66b,0xb33e32bc1accf8ca,0x706d6cd8c9f00331,0xd01192e69b00869a,0xc8f10d12034d00d2,0xd8b190e001597e04] := by decide +kernel
theorem a80 : Q 640 [0x359de0,0xa145c851459a0a28,0xb81141c2e14d8ab8,0x268b99cecdf00f9b,0x3b345558a28a28a2,0x8a28a28a851402e2,0x8a28b9467380079b,0x8d673e1451451637,0x8114514516514102,0x8a0079a337e1acdf,0x9d835b1450451636,0x28a2b82a1459a7e1,0x41145159ae6c65b8] := by decide +kernel
theorem a81 : Q 648 [0x3650f9a3,0xe05350a2c228ad0f,0x20a28a2a1650e6b,0x49c568f8ad178c39,0xb18734515a1e28ad,0x71451627e28a28a,0x2a228adf628acff1,0x458d8a2c6f4adffe,0xe32ecf737bc5fd9c,0xfa33dc506b3dc1ad,0x8a28228a2d22cd10,0xa08a2b1411451756,0xfeb7fab3bcdde1d7,0x418020802019de20] := by decide +kernel
theorem a82 : Q 656 [0xd9d05a6e0e070,0x38115a5e0e070ac1,0xc2c9df0228b81941,0x15822b1583a59410,0x4180104d8cbc55ea,0x7e6a81cd6939b17f,0x3715e0d6c87fb8cb,0xa85da3f17f93b824,0x3fdea9ff68bd8de4,0xee09b01a6faf317d,0x1541e2b43c59078b,0x5c704d34d80d3486,0xa3175153de2b41c5,0xbcb8b27704d34d34,0xd21a8c5d454f38ac,0xff164ee2d8fcd42a,0x469ad27026069a8d] := by decide +kernel
theorem a83 : Q 664 [0x269a6834df5e62fa,0x298c56a38b20f158,0xee0c69f6348643d5,0x48e73fbcbb1bc1ad,0xe21fee32ea2f39bd,0x8dd8cfb10f2ef197,0x69f9cbf3bec5f04d,0x34d06faf317d14c6,0x29c9c5b1b8ac5735,0xa7e28268a2822acc,0x51459a2141145628,0xa2822831a7c4321e,0xaa2738fb4de5fe09,0xa69a69a0df5e62fa,0x298c538b8ad2f17d] := by decide +kernel
theorem a84 : Q 672 [0x359d,0xaafe90ff6a773c3c,0x83d96ed67ad90ff7,0x197537b57e2fecaf,0x6abd6c87fb8cba99,0xceff17f6a7835bd1,0x9721d4fd4be76f8b,0xfb27de7efa633b3c,0x83d92e0820820137,0xdf7f66c4cd3af9b2,0xf3591e0aad5643f,0xdfaa4f3abc83d90e,0xfbefa633a7fac7f] := by decide +kernel
theorem a85 : Q 680 [0x12577e49240a4,0x49c9205209954224,0xc5999cd679efedb6,0xa9f6bbb8d9aed779,0x43ccd5f02b55e7bf,0xb6daa5cf3ee36b7b,0x5beb6286a785479a,0xa0a28a28ad470051,0x4502a8bbcdfd50e7,0x97963e0bd98e8d4f,0x3f4c678ff641ecbf] := by decide +kernel
theorem a86 : Q 688 [0x6b6,0x1c5428b90a28a28a,0x28a28a28b8549e16,0x4924444924911882,0x104012b011001200,0x2080400256610401,0x88c104984088102,0x38482088c1004d7f,0x2610401088c1000,0xc90440030ad200,0x248a088a104908d7,0xa9918148a6100804] := by decide +kernel
theorem a87 : Q 696 [0x1adc7145145,0x15b7e28a28af0145,0x342140a28adbf006,0x28a856cf82d8013,0x6dc001b5e0040365,0xc40daf41b1e1b4e0,0xd9f00008001b0e,0x2034b65b0526c3a6,0xcbd4df363c514d14,0x5145145145145145] := by decide +kernel
theorem a88 : Q 704 [0x6c105820a2b75c41,0x60905145806ce82d,0xdf070381c08add70,0x7038560e164ef811,0x45c0822b04562b04,0x1d282a3d718eaaf6,0xe3d53d0609a69a69,0xa690d462ea2aa9c5,0x6df8b17f164ee6c0,0x28b05164ef241454,0x98b00ca3a1bd0ff3,0xdf6cf6e7877cd6e7,0x8a28a28a2a4c0b04,0x80521008371c2404] := by decide +kernel
theorem a89 : Q 712 [0x381fe7a29f14f,0xd5bfe817103a0fe7,0x14f8a7eb5376fb87,0xfd06defd14f8a7ea,0xd8f407b79e2fe0a6,0x1bcfdf4c68070f7b,0x6d86c32190fd6c39,0xffc3cedb05578864,0x3d556e7f78bfb77c,0x134d34d34d37d798,0xbe8a6314fde2c83c,0x56eb9b14782c8ddf] := by decide +kernel
theorem a90 : Q 720 [0x10071bc8057,0x7e40000804dff100,0x89e50f14f8a7d0de,0x87f85f717887c017,0x9f0000126fb84e27,0x6f7dd1e29edb6d7a,0xfdc6e1f70fe81bc,0xee176d3b0de77476,0xdb67d05ee3707831,0x779bfc5dd57e8271,0xbd85dc0edeff629,0xf14f6cba07c41edb] := by decide +kernel
theorem a91 : Q 728 [0x69a6,0xe15d523591b01069,0xad2734d371b8d364,0x65b070ad1f364796,0x68b9a5bc85145598,0xa28a28a2b43c5145,0xc2e14da58b90b857,0x50b01028ad071451,0x70b8535c7f90a2e1,0x5d428205159fe28b,0x85c2b83c16d42db6,0xde481c0f20f4453c,0x36c38dc211c45ee3] := by decide +kernel
theorem a92 : Q 736 [0x36962410,0x5154151160828a20,0xb21ae4f145145045,0x150b048316e50e84,0x211c0841005821,0x1400760201009391,0xc086808500514567,0xf81420301450eb14,0x50076000820000fb,0x4124c002b3fc2082,0x555143acd7238a28,0xa28a2b3fc5170145] := by decide +kernel
theorem a93 : Q 744 [0x9a69,0xb010d462ea2d0fc5,0x318ae5f15cae6c82,0xa2c820a2c9de0b0,0x575c82414572b815,0xf6282a3d4e6acf72,0x3d5fd0668b147105,0x2ab051451541451,0x5140b04c947aab1,0xce6e3f11fa0cda58,0xb90a2e15d428a0a1,0x45498a28a2ac28a2,0x82a3a1bd0de87f6c,0xf72788dcd8c3e124] := by decide +kernel
theorem a94 : Q 752 [0x269a68469,0xa43518ba8aadf15d,0x5e2c9dc5b1fece82,0xea7070381c08ae9f,0x7038560e164ef81,0x145c08ac57a594d7,0x4bc0414e8f428ae6,0xf2b7a15c1ceba3c1,0x539de4061063a1c,0x173f820c80a80825,0x6704135cef0542c1,0x45428a28a28ae671,0x451452af8a2a13f6,0x7417378381c0e045,0x7338381c2b070228,0x22822b141158ac11,0x58ac26816e610010,0x4ac123104110804] := by decide +kernel
theorem a95 : Q 760 [0x13b1d,0x651eaee757bba1c4,0xff2ffcedfcc3db02,0xa307576bbb3c173f,0x82277065fe92401d,0xee21e899bd3c26fd,0xea4ec779fa6373bf,0xa267f7251eaaef39,0xbafc4be8335d7f90,0xa2e15d42c141028a,0xeaf145c2e14175be,0x2190f5573b9bdd4f,0x2ff04d34df5e62fa,0x298c57338ae9f17d] := by decide +kernel
theorem a96 : Q 768 [0x128f,0x558fbc3ce629f419,0xaf0fc85170aea160,0xa08145498a28ab0b,0x8536970105214546,0x4f053bde4061063c,0x1c177f820c80a808,0x3e304135def0542c,0x145428a28a28a931,0x4582a828a2991c51,0x5675be51d8d61ee9,0x77778a5e5fe924c3,0x4c35947b5cb072d9,0xcf0a3f20d45de6fe,0xaff747c5dc50f177] := by decide +kernel
theorem a97 : Q 776 [0x6db02f47,0x596ca68a1b8d076d,0xb6d21934c0c061db,0x2d3fc2ed8d79f82,0xad1779bfacbe2ee,0x867163d85d3c5d65,0x1eaf37593bc1c57f,0x2ffcf2fcc3db02a3,0x75793bc7c177f82,0x2b7065ff930d3cfd,0x31fa85f157b6d3c5,0xde7e98ddefe8a9fd] := by decide +kernel
theorem a98 : Q 784 [0x1,0x246c59e7bdc63168,0x4f9f0fa41e9251a7,0x8d3aca3dae5abd2c,0xe785ffb54f4f5928,0xf57bfad3d11e2f7d,0x767bbc69f6db02a3,0x757b7bd9c144382,0x2ef0754b28f57afa,0xcdd0fe2e7a73bd3d,0x651eaf5779fa1dc5,0xbf4e7482056f710f,0x44cde9e16bef53d3,0xde7e98d0dfe8b3fd] := by decide +kernel
theorem a99 : Q 792 [0x49e7e98fd44,0xf8c5fd48d8b3cf7b,0x8c629cf3e5f483c0,0x905ea89ae9a1df8,0x3ea6da491ab3cf7b,0xa262f4f0edf36cd2,0xde505145145150a2,0xb51c5c30b85491a9,0x679ef718c5aebe7c,0x7e907ed94db60503,0x14176076d9265205,0x65924f870564ce42,0xecb2c0d208ac1c91] := by decide +kernel
theorem a100 : Q 800 [0x24015,0xbdc43d1337a7868f,0x9b690052dee21e89,0x9bd3cfafd20f4900,0x56f710f44cde9e12,0x3e6da4986ab59e7b,0xdcb6f2d9cf0cdf36,0xd24c34ab4b3cf7b9,0x6ce5b39e7d3e907b,0x81fdacfc4d15fe8c,0xbdb69246acf3dee8,0x98b5cfc327cdb703,0xa6182f4f61aad56c,0x378bfaf32dfa5b7c,0xf96d14e5b18ffadb] := by decide +kernel
theorem a101 : Q 808 [0x3,0x81d86c37bbb0d56a,0xb61bcbfd7996fd2d,0xbfbcb68c72d8d7fd,0x6de55ecabdb6c0a8,0xc1d676fe70517e0c,0x5fc1803bddfe7b28,0xf57ffbf7d16e357a,0x73bfde37fc18a7c2,0xd96dfdef6f067721,0x76596e25f26f93b8,0xfe7897c7efcecb6f,0x2791825bf183532d,0xf8c17ebc59c69f23,0xf3e49240fc792491,0xece268e5b91ef926,0xf91e3f267926f112,0xf93787dfa4ca40ac,0xb249f2f964ce42ec,0xb2c0d208ac1c91d3,0x2db02ea9a65277b0,0x399db6c92352cf3d,0xee318a73cfb7d20f] := by decide +kernel
theorem a102 : Q 816 [0x924986ab6,0x9651ed72e5cb673d,0x2fd17f4940dd16e,0x5eb2592692c92cd,0xe74a04f126520565,0x924fa7cb2673a8b6,0x5bc99cb02c831b07,0x24524b6f9d6d6d71,0xf2e1e4673c37fc8,0x34e07cb6a4380bad,0xfd1be37741e55eca,0xbdb6d815183acee0,0x60a35c18bf8301f8,0xbc6ff82a16cb6f9,0xf7bfe9dba8b712f9,0x225f1eafa4ecb6f3,0x7c096c1c5b49e807,0xc59c6dee07c0820f,0xcf6d81d418a7bfdd,0xf9e0a33c11b38283] := by decide +kernel
theorem a103 : Q 824 [0x1c0ed676abf,0xbfb5dfa41e10e3af,0x6dc21e470b60e6fb,0x8ad5f83fa4b683bc,0x19d6f710f2ede0ae,0x73c3a7cdb83bb0e2,0x9f14fd60df04f1cf,0xa0e0ce43fdc65d75,0xf0478bfc17e0ae5b,0x477cd04f3e3c11e0,0x7e924a34f947b5cb,0xa7a59cf0e3f6a92d,0x9bde9aae96f710f2,0xe7d1ffd3d037d20f] := by decide +kernel
theorem a104 : Q 832 [0x109700c,0x80e65c8068a3883e,0xf924924911124824,0x9244632c079fb42f,0x31a4bc7cfec8f3f6,0x85f08f4938f7fd82,0x3cfda1798fd48f8f,0x5c18bbcdfeefebcf,0x48b8f3ec2e0a79fb,0xe98d21e3c76dedb0,0x2b47cb2d01c0adb6] := by decide +kernel
theorem a105 : Q 840 [0x4221167c3,0x882416006c51f416,0x48d3706c820b2098,0x515a5f1414590416,0xa28b003628fa0b2,0x469bc82036410590,0x4c28ad2f82c15d62,0xc820b05758a2bee0,0x25ab4a35aaa1fa,0x5ebc51ce6880f08f,0x1a4da00841ffc8f3,0xf685f09749b8fdfd] := by decide +kernel
theorem a106 : Q 848 [0x8a3cf,0xda1798d27e417f40,0x71b8002080007610,0x4aaa00847be7c213,0xb0c3f4236a9640f5,0x4822cf971209058,0x1e86d8898e9871,0xaf601e86d8898e98,0x71af4da589041455,0x544510514416450,0x450459f1e24120b0,0x82020470904104] := by decide +kernel
theorem a107 : Q 856 [0x30016a90697,0xee8e7916b5c005ea,0x6da5f7a39e71af40,0xc005aa41a5f3a84f,0xe45ad6484fc93492,0x2224920422584720,0x28091411450e8028,0x2443459f6e241058,0x289610448acfaf1,0x2086c014120d2178,0xb3e9c4707c10b700] := by decide +kernel
theorem a108 : Q 864 [0xd04a5c00a,0xb30301f129700936,0xd00c9c01c6e15304,0x1082480b8804824,0x200885fa094b801,0xa660600e252e08c3,0xcdb4d1e01938038d,0xc2a6081108416d79,0x1fee2015df900104,0xa230e42701c6e000,0x820008d8a5843b54,0x84bbfbc213b0c47,0x4236a9641f924924,0x4448fe7924911a58,0x4aa7249205444649,0x2580429e48fcf824,0x88a888a988881118,0x2400429e009f8e20] := by decide +kernel
theorem a109 : Q 872 [0x18b7287180b18,0x6a28ec683867c31d,0x170bf094763ca3af,0xfd167385bc18b70c,0x7c739438d47cd45a,0x27e968225a06e238,0x7e090af80205bd5b,0x9858a08941958b40,0xbc485fc1216f5b80,0x42beb62c902770bc] := by decide +kernel
theorem a110 : Q 880 [0x111f667882,0xf8607c1117f486db,0x603c41ce644f88bc,0x514f8a7d0de87f10,0xf87f911e20e8b124,0x87f850f700442410,0x5710010ef08fcf21,0xce73f61be0087781,0xc7012a000828278,0x50d7873e904706df,0x86f9a5e4903f86bc] := by decide +kernel
theorem a111 : R 888 6 (p [0x6c61f0923,0x8bc40a9004424108,0x71000146bb803d34,0xdf9e9241fdc4f241,0x7788b8f4453c36c,0x449c43bc8bee3004,0x49c0867808040050,0x6f887c0457833cf7,0xf6db60bc39dc711f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27)))))) (A (A (A (A (s a28) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41))))) (A (A (A (s a42) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48)))) (A (A (s a49) (A (s a50) (s a51))) (A (A (s a52) (s a53)) (A (s a54) (s a55))))))) (A (A (A (A (A (s a56) (A (s a57) (s a58))) (A (A (s a59) (s a60)) (A (s a61) (s a62)))) (A (A (s a63) (A (s a64) (s a65))) (A (A (s a66) (s a67)) (A (s a68) (s a69))))) (A (A (A (s a70) (A (s a71) (s a72))) (A (A (s a73) (s a74)) (A (s a75) (s a76)))) (A (A (s a77) (A (s a78) (s a79))) (A (A (s a80) (s a81)) (A (s a82) (s a83)))))) (A (A (A (A (s a84) (A (s a85) (s a86))) (A (A (s a87) (s a88)) (A (s a89) (s a90)))) (A (A (s a91) (A (s a92) (s a93))) (A (A (s a94) (s a95)) (A (s a96) (s a97))))) (A (A (A (s a98) (A (s a99) (s a100))) (A (A (s a101) (s a102)) (A (s a103) (s a104)))) (A (A (s a105) (A (s a106) (s a107))) (A (A (s a108) (s a109)) (A (s a110) (s a111))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 894 11
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x2662b037c0d703,0x3d760638af102ff1,0x2df102bc0a7c6dc,0x6d027f1b5776809f,0x8812ee13806f8e20,0x47e2ecbbb2fb0af6,0x4087066781c0d39,0x5d812407f0703815,0x7224e0700c1b7101,0xdf138060924ccc94,0x41b4184186149269,0x201bd6019c05fcb2,0x492c480af964900f,0x2c03b404f5900f5a,0x89249e49d2ca2ec0,0x23f2c4d892403f13,0x6249240371094412,0x700c1c4924924aa4,0x92493b0af60402f0,0x702e87e076c09201,0x38381c0e07036e20,0xfe0700c1d682482,0x4802e4ba1e4834c2,0xdb684c5e1ae1822,0x93a3e2e007c45c02,0xe4d4143efe913090,0x4a2492400784c243,0x6892612092497193,0x90d924f2082b334,0xf35760b2682682,0x6826920039a23059,0x341341c4d0490183,0x692bb04d24904d74,0x1b4d371371c41861] := by decide +kernel
theorem a1 : Q 8 [0x1b02,0xffb020bb8381c8c3,0xb03cb04dc1d33070,0x381c0e807c199aec,0xc7c0e9983cb05be,0x660b382e37b83ee3,0xbf2c1743c1743c10,0x619984c1861040ec,0x15f0704812fc0e06,0xd4302681de0e401a,0x738de0f2f8601808,0x2e8782202090f6d8,0x9d8199e076c2b055,0xf030ec0aa09388b0,0x205b8195426db617,0x962f2c4d89c09209,0xe664492452492492,0x412ac251249240af,0x1094491094499202,0x9e2828e496c904ff,0x9609b8a0978a4f20,0x93a24924924924f2,0x4a24924920879207,0xf81ce053924aa4a2,0x3fe6c9240572492,0x7925100ff364804e,0x486c90d86d249a04,0x7d258117cb2492c4,0x821f9644a01e01da,0xe5facb00ed595403,0xc493c93a597615eb,0x746c1041c199e070,0x3b5bad04903fc1c0,0xeb41c0e3ad071c03,0xb41c723684c9c030,0x4924904186d741c1,0x861041599a07b9ab,0xb04d03bc1159a09a,0xe82c9a481ce6826e,0x20da68389ae82c92,0xda6e24cccd2495d,0x9203371c401f3713,0x4dc4dc71371c5d97] := by decide +kernel
theorem a2 : Q 16 [0x2f0c1149c4a7,0x57c1d740e3835e89,0x48b136d89d8199ec,0xec2b075f6ca039e,0x22c0837e06556136,0xd85c9b8c5241cfc8,0x924924944924836e,0x4924920d3e4480c9,0x2492492512032497,0x192493c92486c105,0x666838e6b84e09a0,0x9b8820df9ae82c9a,0x4836e68268389b88,0x369ae82c920da692,0x4b84e0da4b84e480,0xcd371371c41b6d37,0x1c5d97d857b020d7,0x8333c0e069caec09,0x20d38381c0ab9127,0x38060db880ee4e0,0x1824933325106d06,0x106187604d051c11,0x5e07034e47604187,0x417fc08ef034e44,0x5613070392608ad6,0x606fe055c88ac262,0xe498228ae3b8a882,0x2b06106184124904,0x4241c0da203b0268,0x1ae2028e101d8060,0xe00ab3220c93033e,0x2828fb032f2399e0,0x45063c999cc8830e,0x492482ee0af880ab,0xa209f8808b820e07,0xb819e2010e880ce4,0x80be2008e8805f24] := by decide +kernel
theorem a3 : Q 24 [0x152c9c143efe4a84,0x825120344924843f,0x98486c944c24124,0x9210392486c98486,0xc105666844e688c1,0x64d5d82682682692,0x10f9a23059341341,0xc4d049085c164906,0xd349241371c40773,0x4dc4dc4dc4186115,0x2c9c1410c948901c,0x241291249210bc26,0x121b2742490d8279,0x2492416660d924de,0xc13c92912490dc26,0x121bd857b0210783,0x33c0e069c8ec0921,0x38381c0ab910703,0x8060db880ef81572,0x3684c9c030492792,0x5106d0610618648e,0xb92445c88c97b84e,0x924911901ef92488,0xc92490371172490c,0x924888d2480f3c92,0x423490972494190c,0xb9c901ff841f7181,0x866601bdcda4d814,0x5e06f7361583de26,0xc01df90034c4b00d,0x1716db48eb92488c,0x4603cf003bf240dc,0x46404c9110de6e23,0x206c981b81b88c81,0xb04921b71921b81b] := by decide +kernel
theorem a4 : Q 32 [0x380e00,0x649508f39b000e,0x40480035a92a11e7,0x360201a4490b901b,0x48a3b39bfb2af021,0x2be0702ee21daf8b,0xed68381c0eb41770,0xed85bc924125e01,0x8389709c9049b495,0xd938e0180f00c079,0xb01c070000324a84,0x79cd800720249508,0xf39b000d6a014291,0x242e44291445e182,0x28289ceafbe2e127,0xbd3e11fc00be0ae3,0x1726897dfc9249c8,0x9249242472712492,0x4bfde4924e249249,0x2436492013924921,0xb041599a1279a09a,0x9ae1382c9b88243,0x349091cd04d07135,0xd05937106d25c270,0x4d24d74908dc9709,0xc1b4d371371c401f,0x37135d37106db4dc,0x7117208fe4112264,0x11624908de13090d,0x92480f120db1224e,0xe669492490437098,0x86c92490d924802,0xe48a117ae1822939,0x47c5d044f09083e4] := by decide +kernel
theorem a5 : Q 40 [0x24e,0x3a4970d64fbd4a0,0x9dc06137a4900f2c,0x91caa44079b48927,0xed249d0a449249,0x99930a451000097c,0xc92a11701dfc700,0x339be92a11701d,0xea7000ce6fa4a845,0xc070980a1488a138,0xee2148a200000c13,0x3809581100081102,0x470811904900012,0xf8005ec640018408,0x81022308110a0926,0xe6fe412cf8be486,0xe50d0b7e04257490,0xd4c4970c70c24922,0x701c0000bd8c80,0xe0380001904a810,0x238408a82480380e,0x2f632000e4049,0x2a11e736001ad495,0x8f39b0100d22485,0xc80da4510025f000,0x324a8479cd80024,0x1ad49508f39b01,0xd22485c80da451] := by decide +kernel
theorem a6 : Q 48 [0x128da6524d291acb,0x24ca01a403cb201e,0x4480d7614ba6700e,0xd249cb00d08f1203,0x26664a45149c0749,0x2e1ac8b48e01a452,0x48079695239548a5,0x89c03b429748e01a,0x44079b249c0348e0,0x1a44970dc9bd9333,0x26f60380e0000649,0x508f39b000e40492,0xa11e736001ad4950,0x8f213014291242e4,0x4291442402417616,0x49c0749289142247,0x51232389e348927,0x1d24970ef696862,0x45601c48a49c0749,0x2e1a59d5f8915958,0x915208b051e10413,0xbc827ce56e24e03a,0x4970ef6b3abe91c0,0x348a4900f2d2a472,0xa914b138076850eb,0x9c035c80c26f249c,0x1b48ee5224b86e48,0x6c999921b49c0749,0x2e1ace348e01a452,0x48064ac1b48ee522,0x962700ed09fd2380,0x69101e6c92706d23,0xb94892e1b921b266,0x6486f67a1f6d5e07,0x36e05dc147da143,0xed68381d68381770,0xed09fc9241d8070,0x824da4b84e492e13,0x938e0180f00c079b] := by decide +kernel
theorem a7 : Q 56 [0x1c4f15c0725c0f2,0x4317e1c22a3c3bd8,0xa4b89e4924921879,0x2892892492492493,0x4b84eebb92892486,0xe4937b24364a249,0x214f9203249bd86f,0x364c2480f925d0f2,0x6f7b3a485fea4112,0xcc85af208b6042c7,0x9a6950393bd83a03,0xc488d4cc430a9e4,0x134d2ec037c1726b,0x268b84c0bfe40b3c,0x2bf88b8a4824019c,0x2f70bbf5ec2e748b,0x816fc1492498486e,0x84c90f20849215b,0xc26121b261309848,0x6c92405f8285ae82,0xcf90448990444924,0x855f098486c925c7,0x1224e01c24364930,0x90dc1090d93090d9,0x2480af3615e0b1f3,0x20857e15b8381c0e,0xcce641242af0703a,0xd0702eeb41b5d723,0xf5a4c02e03049249,0x41b41b6d013c1d2,0xca2854f208493208,0x4924c02f098486c9,0x2517098486e41212,0x4853e09e49423710,0x5529129122933144,0xa22e2ca250971be4] := by decide +kernel
theorem a8 : Q 64 [0x28b90ae03c8270f,0x281170415ea71721,0x450d7e0b05758aa4,0x10515170582bae69,0x4515c0702b8ee2aa,0x45e1a2e132441abc,0x45c818b8092701d2,0x4970ef6966624560,0x1c48a49699170448,0xa9045834f8a27a7c,0x9904f9cadc172794,0x82482139124867f0,0x98486c926410925c,0x7098486e69492430,0xf04f24ae52701d24,0xb86b22d238069149,0x20192b06d23b948a,0x589c03b433748e01,0xa44079b249c1b48e,0xe5224b86e486c999,0x921b143779042499,0x42492436f84c243,0x7892604784c24372,0x9092430704f248a,0x4d2dd87ca4249272,0x24072121b2492492,0x6047c4ba89649848,0x6c95248486c92669,0x4924367254923143,0x5f2435755aec525d,0x91869e4868e4c8c9,0x2433f24925d2406b,0xb0cdc92432f24926,0x170192492492486,0x4e4aec95d92e9218,0xf92e13922324361b] := by decide +kernel
theorem a9 : Q 72 [0x908,0x5e994213a420f882,0xeb00d64994030188,0x1e900f2c807912bb,0x26dd6a6492700ddc,0x84789019204b9291,0x44105666880e687f,0xe0b2687ee0b26826,0x826921f79a230593,0x5d059341c4d0490f,0x9c1b490c9c1b4d24,0x904dc7101dc1b4dc,0x5d371c408f371061,0x859643df1187ae1e,0x7b2eb2eb22301878,0xeeb2eb2e47bac877,0xf6ba03b59c408fb5,0x9741dd074920e7c1,0x5a148ea5229240ad,0x8edc474aea52ac8,0x75e903b32e871e2e,0xcca47380e9104560,0xc208ac185241cfa4,0xb877b4b33122b00e,0x24524a68bdc0083a,0x75208b070e4a8a38,0x8f01af8110885422,0x3908e55c370edc22,0x95a405550ebc2a00,0xe9f04a854000397,0x4100324ab2e27a4a,0x8d8069073e925935,0x9cd74fbc0341cba4,0x4ac0348e01a45224,0x9c03b437f249c034,0x8e01a449735c90d9,0x20d3921b6590e3c4,0x61c3aed975975911,0x80c37f759759723d,0xd65776ba03b59771,0x723f101df1642613] := by decide +kernel
theorem a10 : Q 80 [0x132994034c,0xe75339975c8f4ca4,0xca40b223cb248487,0xcb26721765960590,0x4560a9654ca65911,0x1d08d084e0aed339,0xd4ca4ca11a05665d,0xc994847fcb26720d,0x1f6596059040bf05,0x2aaa653280699059,0x5d89be99cea65265,0x9135d2133c159339,0x9a5211df2c99ca47,0xb2cb02c820df8295,0x553284c7425fa12d,0xd2e5acb2257699ce,0xa01eb53292603c22,0xfa113f5a807ad403,0x249cb2c480c902bc,0x948a2257894e24f8,0xc497123c487b447,0xfb447711bc467b40,0x6207da030cfc2afb,0x407680ed0fbc3c70,0x6dc0a7001c079bcd,0xeceec6e05dcc8381,0xdb08be0b2e839d07,0x12082ee115c1c0e0,0x4d74dc4d05dc2305,0xdc23d2ca994ca4ca,0x40acb24034ce7533,0x9975c8f4ca422782,0xcbb933913b2cb02c,0x8368291459644471,0x1887e21bb2eb91ec,0xbac88c06207bacba,0xc865f6ba03b59771,0x723f1027f1642613] := by decide +kernel
theorem a11 : Q 88 [0xd9,0xd118b1fb0b0e6e07,0x3a0bb99d85670702,0xee65d15fc1ce8395,0x6082ee15dc1c084a,0xf8d709cdc4135d34,0xef3417417732ce8,0x61d856fdb9781159,0xf24c1c0db9f7f270,0x36e0183ad06dc032,0x4906dc0307036e01,0x921239210f824da4,0x81ce4fb80603cda6,0x5948159649097f96,0x4ce4846855fcea67,0x3a99cea6647b2cb0,0x2c833305228a01a1,0x31c1c5339d4ce753,0x2996520565932846,0x84b7cea673a99cea,0x645d965816411582,0x9144557153c49f59,0xb2eb2223bac88c51,0x7143d9759759135c,0x35f15ba217bd0ecb,0xab30f7d6606facd9,0x984d211a0180cd5,0x908f248068469911,0xb91f96423c89072c,0xb3a0db9d4ce75338,0xd119a06b9a914532,0x8547131c49f14fc5,0x375d8a5e99cea109,0xf0a4f68a3e994851,0x7403018a0eb5ab21,0x33d2125f2c843fc8,0x3570afc2b7c841fc,0xb080e1eb838e0678,0x1e914410450f345,0x7059119a09a09bc,0xb123cd04d7416576,0x27f9a0886e682ab5,0xd826bbcb13dd7627,0x79a20beac134d0fd,0xcd5db84e0639a6ba,0x689ce6ba6aec1861] := by decide +kernel
theorem a12 : Q 96 [0x13299485bf0569,0x522c84f24ca65205,0x6952393284699cee,0x15e7522c84c5da54,0x8e5a5061642608ac,0x148a2994ca11a641,0x5da673a994994815,0xa559242dbe593395,0x2f659605906360a4,0x51490b7e9329329d,0x87179d4d2c48ac03,0x49201a4a69624948,0x914b0b3fa2449912,0x322441079010414a,0x404116bf20599018,0x4d04d071aee045df,0x36030bb0f85d7045,0xcf92406104199cd2,0x8208b8f8191216fd,0xd0b6e90b5eb4a9,0x1c900d00c95a5488,0xf379201a01eb491,0x65f5a9101e6c9274,0xa91cb4a486c079b2,0x40ff25228ec2bc2d,0x3e641167c1c0e076,0x67320922cb8381d6,0x838901eb41b5d723,0xf5a4c08f81249c0c,0xa0da0db683a59761,0x5bcdc0bb99073a0b,0xb99d8dc0ba93163f,0x320e05dccbaf538a,0x82ee8d8381737f3,0x26accd59826ba6ac,0xcd59e65909ed856f,0xcab5dec0bab24c1d,0x81b56676d81161d0,0x3967c5f65b2272d9,0x49e113e03df5491] := by decide +kernel
theorem a13 : Q 104 [0x183c0000c92a11e,0x7360720201a44003,0x5a92a11e7360248a,0xe422485c80da451d,0x94826904cb0222fc,0xd34b94821309934a,0x97232a942de92520,0x89201a4a41125845,0x78a2449d306e2446,0xe62474d2c11224c2,0x624a411201a44c82,0x249259c7122b00e2,0x456113e289190426,0x133615e181d48225,0x9917fe41164ec383,0xa030c488d4cc43c0,0x8b4f34d286ef209a,0x6976047e0aec3a7e,0x7f4260c0f20bef14,0x167e4045c517fd48,0x2244c822249245ef,0x8912700e121b0712,0x48b2f098486c9904,0x26121b249043e6c2,0xbd8117dc1c0c3910,0x69c43d81245ef070,0x32e441a74a0e05dc,0xb38b91fa506dd2d,0xae83921b7e043648,0x6c9e706c1b4186d0,0x9836dae5f830e965] := by decide +kernel
theorem a14 : Q 112 [0x124b269619b,0xe245601c48a4a412,0x411616de28919046,0x5c2dc490cce92c98,0xcbe9671c48ac0389,0x14925338e0891904,0x584978a2442cf904,0x71c04fe0cae94826,0x4f2c98c9f2098647,0x16bf96247cc9cc9b,0xfdf93d93c98c7f20,0x8ea3cc983cfcbc98,0x26f264dc7935c8dc,0xe4f26fbfa4924b38,0xe245601c48a4a412,0x4116121e289d7208,0x2c166031be4154a9,0x5965862fcb022b3c,0xcb0cff7e5964e399,0x32412f092292492c,0x98c4e9671a430fa5,0x122b2aa28b08ee10,0x41cba8a38c1df073,0xdf7f172794822264,0x109c892446f84c24,0x36492a410925c709,0x8486e69492461704,0xf24af52520892ce3,0x8915807122899045,0x84678a246410984c] := by decide +kernel
theorem a15 : Q 120 [0x1201a4,0x30fa5122b2b12496,0x757d4822c2678410,0x74e4a8a3abe0f783,0xaef8ba48901a5998,0x915807122940eafc,0x112292594d2c488c,0xac48ac263c512320,0x82c162904904492c,0xa696244656245612,0xfe2891904751e72e,0x24ca4333a492254c,0xe389118071229282,0x367822452154ccc4,0x88ce03c48ac25bc5,0x1232082c1600e038,0x1925423ce6c0e,0x40e4040348a5423c,0xe6c0035a92a11e42,0x60248ae422485c88,0x5228a4a41241124b,0x29a5891195891584,0xaf8a246411c7014f,0x89224069671c48ac,0x38914a0757e0891,0x4855338e2446183e,0x2456129e28919041,0x60b121467f59c691,0xc33ba4524865759c,0x631bb8d23bd488c3,0xefbfa585c2df8ade,0x24fa477a910e7dfe,0xf145ce348e097d22,0x2b8c5758a0a38aeb] := by decide +kernel
theorem a16 : Q 128 [0xd4,0xf902177c82259319,0x3c1761f2631fc822,0xc0e175f9627bcc9c,0xc9bd3f93e1def64c,0x145c48e4f00e6b9e,0x4f87a028b9c3b98e,0x1dee0373751e64c1,0xffe5e4c16f909f8d,0x3fb0d2fb02177838,0x1873c2e0d39c17d8,0x1761c68f07030e94,0x1a74a0e07022e7ae,0xc4efd2837bd2dede,0x9fe1def028b71bee,0x7c3bdeb982e1b830,0xdec1f706677b059c,0x18468700018dc004,0xb14a1d88400108d2,0x62c78841c876211d,0xbd3e027446c1c9cd,0xf0ca118259a10ec1,0x2f32cbd4f80c6fb2,0xae54ad164b022c3,0xcd86911c9cb64eaf,0xc057c248a4ca4902,0xb4291d4a4524862f,0x568523a948a5b66,0x5d15fd239948b213,0x2760da47729106d0,0x6106d06149290449,0xc5ea41124b0aef1,0x448ae1ded2ccc48a,0xdcc48e5a58a245d4,0x79cb89329240acca,0x473291492189f2d2,0xa472a914b6ccba26,0xfa573295643b7e1e,0x4f3291cbb4882e1b,0x837b06660ded3292,0x4861f05665239948,0xa4902cacc8ed1696,0xd99744d74ae652ac,0x875e2ecca47380e9,0x1045608ac115822b] := by decide +kernel
theorem a17 : Q 136 [0x90d6e925c3591691,0xd7b48a490cbf95ef,0x4a91caa452cfcfe1,0x79d76297a475ed23,0x7b7a7f8793bde45a,0x475ed23c370df877,0xbe1ccf877b490d7e,0x92e1ded6891492d0,0x448a822456149c44,0x885bf04063e48938,0xe925c35a948ea52,0x203cda4900f2c91c,0xaa44079b4b138076,0x8a3eb2a910184c92,0x7247729124926664,0xc2914524333a5208,0x92e18d6e96662456,0x701e24525322e089,0x1585178a24459044,0x5c061e0caf20809a,0x9434970405ea7d81,0x3450f80c061e1e1a,0x9c11a5e410180c20,0x820bfc80c20aa46a,0x4105ea7195f860ce,0x1c910a0f02ef80bb,0xc00869329240ad0a,0x475291492193c15a,0x148ea52296d99744,0xff48e6522c84c9d8,0x3691dca441b41841,0xb418765a4112191e,0x4116076046af891d,0x999a5d81177e69a5,0x7e7e4134d2ed00fc] := by decide +kernel
theorem a18 : Q 144 [0x124a,0x41124034b86a6662,0x446e624529045855,0xf8a2445904751e72,0xe252089280970448,0xa4b0aaf1448c826d,0x34b12232b1220c06,0x2485701d2ccc48ac,0xe03c48a490aa671c,0x488c37bc48c08b82,0x2456153e28919043,0x61b00a401bdc0423,0x4880000876915484,0x6909800674254234,0x84c0c92a11042a44,0x2914526532920568,0x523922924337e5a5,0x48b213c92db32eb9,0x1e91c916426ec3ed,0x2a4704ce81841841,0x9982914528a2486e,0xf1b7d2ce3891586b,0xf891494ce3822456,0x151e28910bde411c,0x7019f8377a45ce1c,0x910a7f02e70bbd17,0x19788b1b9c18fd5,0x2436fa4b22e2456b,0xdc48a494ceafc112,0x294822c29bc51223,0x6bc8222c6cf1b1f5] := by decide +kernel
theorem a19 : Q 152 [0x105666905e6dcc13,0x4960ca6826826924,0x139a09b08329a09a,0x920da486c90d9a4,0x9a49b8e268369b89,0xb89b8e240f9bb0af,0x5bbc60902e0b86f8,0x1c0ed6eb412480f0,0x70381d6838eb41c7,0xed071c8da4e019,0x24824836da0830da,0xe83820accd201cdb,0x9826ba0b268ffe08,0xacd04d247f734135,0xd05937106d341c49,0x6d2472724066e24,0xb86e6926e389b8e2,0x3879b89a6e2e1b8a,0xc7ef1f9c7dfb98fa,0xe2b1f3c5788f8f88,0xf7e3dbe36e36e368,0xf5f73b47771d3dc3,0x7c47a7c751c3f1c4,0x79f4926921e5d61e,0x3c787cb2492c48ef,0xf964900f2d6ac03b,0x4777580768edfad4,0x486c924914767751,0xc75f80e2491d5e40,0x713693090d920e24,0x91d3c92492652492,0x470707120324020c,0x83a3c920e7f2e724,0xb111cde49206c363,0x97c9258886c26249,0x206e4b1124727260,0x6e06c12bb0ac9436,0x48e0f0724dbb0af6,0x471f07038199ed8,0x124717070381c0e0,0x71c0db88e1f81c03,0x24707241241246ff] := by decide +kernel
theorem a20 : Q 160 [0x49241909070,0x36c80ed0d960268f,0xcfa407601c065991,0x702083311ae290d,0xfb119f5370df118e,0x917f05441148b72,0x49248a78447eb087,0xf219e420fe105f2c,0x205c8071f7c78f24,0x78783b38e7f351c7,0xc71f9b115fb02453,0x82e33e441db02ea3,0x90be0e70dc1c0e07,0x39c9f06e78170de,0xe63ebe05d47227dc,0x37225dd47b9fcc17,0x1bc199e4419982e8,0x782076447826b8cf,0x8220857901c0dba1,0xa4b80e04d1f3f0eb,0xf01221c104106678,0x100820c2590fe085,0xa109e0607036e068,0xec0268ffe0ec39b8,0x71bc1751c1041008,0x333070aea38aea3c,0x9b13a030c2510492,0x4914924984cb0944,0x924984cb09247bf2,0x6121b84924c21dc5,0x21bc96592433ba8e,0x42f8a42bfa2a2427,0x8a492492486c9449,0x2492492483726520,0x9dd072512480f1fd,0xc7b72492477f2436,0x3ab8e5e4a24924fa,0x38b9238b921b4926,0x884749620ff2c924,0xb1241be591280780,0x76e01dae83acb4b6,0x84d601da890d9389] := by decide +kernel
theorem a21 : Q 168 [0x2e1493f43124a1b1,0x24926e8024920da4,0x82482c9249249248,0xdfe03ec00a844024,0xbd0400088440e504,0x2215009249c204d,0xa115cb2112406172,0x392491bff615ec09,0x23e48b83816703b6,0x49243c1c0e075a0,0xe06dc4907c0e541c,0x492493c820da0db6,0x8ede2c8f0201f980,0x47f920923bc01796,0x2804b2c924024924,0x904f209248f72492,0x4904f209249248e7,0x2413c92b9041599a,0x47f9abb045668268,0x26e20f8cd248f737,0x106d341341c4dc41,0xb495d8369249a49b,0x892e1b9b8e246f9b,0x89b89b89b8ec2bd8,0x123bc1c0b391076c,0x92473838197220e,0x7036e246fe065ca,0x8381241949e41b49,0x5906d06db7604d2,0x1bc115e061c883b6,0x48b7048afc0c23b,0xdde44125e0703926,0xcab3b5e44115acc,0x7efc2e498a3a38a8,0x822822b15822b061] := by decide +kernel
theorem a22 : Q 176 [0x6283c5277f604528,0x1c1743e0a893fe0d,0xaea793ee492493de,0xa13af2136e4d392f,0xf04049f925e48f92,0x48ba1c7c71f39828,0x464f7e5a2849cfc0,0xe06d9013499f0744,0xe3782e17c40a0702,0xcc06104106660829,0x32925b649244e3e5,0xa548b213c9205c27,0x5a54ae40ad2a5db3,0x2be6560666a9a70,0xae178aa6c0930196,0x128920da49248a49,0x24c26584a2492492,0x4b7c101289249279,0xc5277c99d924eb93,0x9e2bf3e4e38a8933,0xb249249265251249,0xbf24924926bc9972,0x59c9265279249249,0x2652792490f24901,0x9238b9238b9cf615,0xeb73c2e0936e0e07,0x3b5bad04926bc1d,0x68381c0e3ad071ca,0xda0e3ad04904906d,0x24106db5cbf05906,0xd06db4105666934e,0x6933e08acd04d709,0xc184d04d24997371,0x6d341c4d258309a,0x9b892e879a49a4b,0x2492737124dc4dc7,0x11c3cd259b89a6e2,0x6e38ba1e2b263c98,0x725ff125def62bc5,0xe17c496f259f1b49,0x5fc6dc6dc4957c49,0x37c4907743f1c494,0xfc71251f11c3df77] := by decide +kernel
theorem a23 : Q 184 [0x10566694ce52f,0x9a52b826826826ba,0xb26925279a09a09,0xa0e26ba0b38b91e4,0xda0da4926926e389,0x20e69a6e20db69ae,0x9b8e251b9ae9b8ec,0x2bd81291c1bde061,0xc8834ed8124a3f07,0x32e441c0e0700c1,0x971b5e441b7128df,0x13806486c9449a49,0x6db7220da0c22b8,0x3f8100d6ca2f2413,0x143e2b85e2a0496,0xc925024924924928,0x9d02492494092412,0x1b25724924942e08,0x2b334a2f35c27045,0x66826826e20c6cd2,0x4a2737106d341c4d,0x4dc41b49709c1b4,0xd24d24dc49999b89,0xb89a6e26e26e26e3,0x8903fb0af604a1f0,0x5c37c0c391076c09,0x250b838197220e07,0x38060cb8daf220d,0xb8903f89c0324364,0xa20920db6836830e,0xc09a4ef838167220,0xed8127dc111e059c,0x88381c08ad664c7e,0x65ca83811419457,0xd822b14164115822,0xb1582492a120e06d,0x901c09a4c3c10020,0xe80ca300c1c81041] := by decide +kernel
theorem a24 : Q 192 [0x3615e2b5f,0x420959e5638381c0,0xed0e84124abf0703,0xad07036e2553e841,0x25eb41b712490490,0x6d26d041b6d1ddc1,0x6dd857b0255b839,0x260b391076c09255,0x78395065c88381c0,0xdb8954f81972a0e0,0x49e41849e41b4905,0x906d05506db52882,0xa5051208446a0824,0x1200a5250a940a4a,0x810a43052285054c,0x46a1122a7c240c52,0x508a971014042007,0xd8002ec151e00002,0x100053788110014c,0xe200394091f80148,0xe0150e0029fd5795,0xc14ee007d8e40e42,0x184a8000410e40e,0x49297c204922e006,0xf944814800728208,0x8002ec0a50429000,0x541295c2002ee981,0x5d04c822555037b0,0x1f600053785d8412,0xa1100040003924a4,0xf095088e47280609,0x243c00df29524a3f] := by decide +kernel
theorem a25 : Q 200 [0x82b334b773,0x4b6f06134137104d,0xc4164d24b4f34960,0xc26826ba0b249cc1,0xb4d24d24dc49d4dc,0x71257cdc4d259b89,0xb89b8e23d79ae9b8,0x8a096ce5af96af09,0x25024925a7932139,0x124aec906d34924d,0xc4925c3724934934,0x9249249572612492,0x48f4f89041599a5a,0x39a59f8309a09a09,0xb882c9a4966e692c,0x184d04d07135d059,0x24e60da6926926e2,0x4ea6e38929e6e26b,0xa3b371371c479f35,0xd371c4b17041599a,0x5979b73059375059,0x3413413492c9cd11,0x82c9ae82c9a09a0e,0x24dcc1b4d2c7c970,0xdcd24d24d75d371c,0x494737135d371c4b,0x17371371c481f015,0x5536001c960e8264,0x1108aa1300ae74,0x10088540c56b8402,0x2295dc0ae9908a54,0x2282542c3cb801f6,0xbb8112c3c04a8,0x2c1e00a40015b,0xf000567956f02402,0xe40f1e015fe002bd,0xd5815c15de172390,0x1f639039e4201840,0x1040024ac70812,0x17203448f0e03ec0,0x57384402b7d0400,0x884505c8088e402,0x4abf081255784572,0x34030b91ca2477f] := by decide +kernel
theorem a26 : Q 208 [0x69a5d39ab3061341,0x341599ab305934be,0xf34be7061352609a,0x9ab305917a608ac,0xd14d14d598ba9ab3,0x59931e6accd259ab,0x335666acd663f79a,0xe9ab334924d869a8,0x934137190dc8904d,0x261a4b041b4d04d0,0x71ae820da69a4c39,0xb0d34d347e7c6826,0x78a5d3980eab5dc,0x612ffcd5d8a696c,0xe5fb9b8a91f8cbef,0x2492f7e177e4ea8b,0x9f90b77c8e656792,0x56396be5339252fe,0xa517934e4bf9ce16,0x8fa900e47f8fbf8b,0x2f0412f9cd2f7cd0,0x4d04d5982c9bcb2e,0x5cd25830aee1bf34,0x13412dbcd04d25f2,0xcbd75d979e6c8cd2,0xd5cd295e466b84e6,0x92cd259a5e382cc2,0x69b735d8fae69b73,0x3524cbbf36028d37,0x171f21a09b89a0e5,0x58269a5db9b5334d,0x267cd34d709cd371,0x869a69a3ff9a69a6,0xe269b7304d041056,0x6696ce09abb80c26,0x8209b8a05904d061,0xa09a0a2e1e407239,0xe07504125dc18082,0x823e3e04117962f,0x2e128925770184d2,0x4d24937144b86e29,0x30939c25eef24924,0x9c490d1319792492,0x492492de4c249249,0x1eff125d78a5d392,0x5cff2cb9714e65c7,0x8a4970e4fa5b8e1c,0x9399304f92492496,0x9e496fe4fa49cc92,0xafc9249249293c9f,0x49289c997259c939,0x921b24b3727d247f,0x723dc7b726d24b27] := by decide +kernel
theorem a27 : Q 216 [0x7d,0x831fc22000820110,0x88082e4044724f26,0x3798be1143b54024,0xc170876394172112,0x41bec2bd8131dc1a,0x724c167220ed8124,0xc6f069ca832e441c,0xe06dc494fca830e,0x2ecbe541d6820327,0x906127906d241641,0xb6d741c1541b6d55,0x5775d5569319d949,0xb2aaaad3c98becaa,0xcab4ab6929eab2ab,0x97e03e5972ff966d,0x741c104d04135770,0x184d04137140b208,0x31028c37901ca978,0x1703c105e1706020,0x820f8f022820bb0f,0x140144a10c1fd0c,0x3920926de0205c40,0x4105005020985f20,0x30a00d26830d25e0,0x4c57009a0c313c13,0x11d00418a4a08261,0xfa8082e1ba044229,0x261b985f10251249,0x31027925124c2436,0x49260b827136924c,0x62e4928124924935,0xe4a9282792492480,0xfc952406f615e309,0xf420983e0e0703b4,0x3a1049305c1c0eb4,0x1c486f5a0db8929f,0xa105d1d824824836,0x920836da0836d213] := by decide +kernel
theorem a28 : Q 224 [0x5dc08,0x998e02e604400208,0x2090186e20024ec0,0x65801f6000bb8113,0x2fc05cc088000110,0x82090173e2000adf,0x8a6f84eb8043380,0x65b8002099088011,0x8aee097412ec001,0x10657985e5cb8402,0x2176bb329d04bb08,0x9c7c986c228ae590,0xbe8193e940105105,0xca11171e82092081,0x39e96271c2e5109e,0x9720192e001c8000,0xe60442e604408008,0x20900a20020a28a2,0x80fb0000bb082542,0x200e422800072496,0xfe12a11039417211,0x249bf011452a4991,0xe02aabbae02a0190,0xe826404422a84c00,0xc7f410088542226,0x69908a542206309c,0x2082542c423801f6,0x4ce0440c0254000,0xc878005208018ee6,0x33c00c1f002e483f] := by decide +kernel
theorem a29 : Q 232 [0x19de005422,0x29057ba08001108a,0xee09714899aecca7,0x410088545215313c,0xbd70864cce708a5d,0xb211454f85da5db3,0x2b871dd72c89f55,0x5337d55692bdd978,0x5d95555699999aec,0xaacab4aa623979ea,0xb2a999ebb6605789,0x9d999912e00064f8,0x1d884043b1080096,0x294931921d88474c,0x528648763542303b,0xce81da1d825a1da1,0xda064fa810522422,0x2efd209201a58060,0x9ef59221fd000010,0x400722410010176e,0x200e3bc088202a60,0x4400aa0a98e1780e,0xa3c90c9248648622,0x3492192f24962224,0x924b25888373924b,0x2188830534833382,0x906d000820820004,0x8c08a012b023017,0x5e200213ce010ee0,0x7d844509f611000,0x65b845193e13ec2,0x200443ec52e9c254,0x3ac3ec3ed04fb0eb,0x149df0fb4fb1486f] := by decide +kernel
theorem a30 : Q 240 [0x349c0345c0468,0x3c08800088412044,0x480c07100057b845,0x3fc281ce720233cd,0x1f345e005205ff95,0xde53b940e01a1e08,0x30200a32fe408034,0xe53026aed0d8e658,0x7840a8fd4104105d,0xf00d20820aa4105,0xc37003ec000d0781,0x1040000884120811,0x80bf71001c85cc27,0xfc480cff003ec010,0x400071de04410153,0x22001109017de20,0x1f613ee13ee0116,0xe00065ba080a401d,0x84230990880110a8,0x25f3840220cefa4c,0xdf41521320c21145,0x2457800cb700101,0x520001282408c05e,0xfc00af70b9524229,0xc0542a110a801040,0x221100032bd04022,0x15c67b8452a11031,0x8ae105504a859c9f] := by decide +kernel
theorem a31 : Q 248 [0x92,0x446492cb6b88c8e6,0xf812492596d71191,0x8c48155440a8942,0xb111140468ecfe00,0x8ed298023b084c1b,0x8ec604d2f0b6c8,0x2e18e1c90d379249,0x24a884e23949240d,0x86dc8f0a4924a1b7,0x41e23ad520e791ca,0x44730364c9249243,0x2dae4b2380e0e924,0x9086dfbf92c80e3a,0x41cf2206c73951cc,0x25884c00c8e6fc92,0x4865b5c96407481b,0x92421b7efe4b20d2,0xe7910738063984b,0x10364c06d076767f,0x661e05d11b98f926,0x9a5f81db5a0e05d,0xc5e5fc030703ad24,0x905d7417700c1c4a,0xec9c495d92093682,0x830200a331e4401,0xa7298d009b88d9d8,0x7c9005f9f041743c,0x140b201a4104170d,0xc154822110400034,0x9e044d1f013ee044,0x22120303c40015,0xfe1150f0a0f008d7] := by decide +kernel
theorem a32 : Q 256 [0x44c0,0xa4046a7c00054010,0x2900880250a195,0x404d150044c002e6,0x841c1000520100,0xa4202900c426824,0x520100520417b0,0x29008892102026c0,0xa554d8541c81,0xa8e00029e5f1f0a8,0x38e40040301a01e5,0x406f940303b24208,0x192434de492c18f6,0xb88e52492495cdfd,0xdc473b3ea4924ae6,0xfdae239d9f520659,0xca4438ef2116492,0x4924b22331a7f249,0x24b2492c92598010,0x4921a6f2497b9233,0x9492492cd2496492,0x59a0020924737e49,0x24911044921924bd,0xc90c901004084136] := by decide +kernel
theorem a33 : Q 264 [0x161b9f,0xb72cd1612498f136,0xe24d25def24925db,0x724981b24984920d,0xa48249249b7e4924,0xe24926922c371d02,0x2c24931920938932,0x1249b7e01c492e4f,0x9249209e512492a9,0x2648eb924d64b9c3,0x6de492490490d979,0x1192490d8f92481b,0x11435be436be49ac,0xb0da745e5786cfc9,0x1d7037223206e0e6,0x4903724124903649,0xb0f09849acf24864,0x903722224925ce12,0xe4908924924a09af,0xf2392e8c97385e27,0x101908a4191d7248,0x6cbc46232e704920,0x6c371e7c82491188,0xc81b24d7790361b8,0x1b81b1cc24070364,0x9abf01056669b1e6,0xc39a2305934d7f04,0xd04d04d24d773446,0xef7c50e0b2682682,0x6838937301920306,0xd24934937175c8f3,0x7135d371371c4d57,0x34d371d857b026b7,0x9ace0e07034ed812,0x4d5f071c0e070381,0xc0db89aaf81d2933,0x30192492486c1069] := by decide +kernel
theorem a34 : Q 272 [0x5383c,0x115c2f04824e24a0,0x4927038391249368,0x524a93112093682,0x4c01f72006ff8888,0x1739050000150100,0x201500def402504,0x480474e021dc90,0xe58802ee400df78,0xc3104282a6030586,0xf7edcb345849263d,0x8934977bc9249379,0xf48492606e130924,0x1b4d271249249257,0x669a49a480fb0022,0x150bb08540008857,0x972fc044a0180884,0x40e49379c20391ca,0x21350937312a2480,0xc201884901b4924d,0x249e7f5034b2ca84,0x8a592412b90377d0,0x41202926efea2b85,0xf892493192492f9f,0x920e249807c92492,0x492490d924924938,0x924920924824c01f,0x72006eb80bb90300,0x4200d80a80b9,0x800373c4c0dc7084] := by decide +kernel
theorem a35 : Q 280 [0x4,0x86334939dce1f08e,0xcf04925248524ec7,0x43d1494092712492,0x4939bd024924938d,0xc924944b209e4224,0x924d5f24925724a5,0x41d7f91a29d6e012,0x49cbf91a0924ccc0,0x270a5120324931ac,0x49a4e249a4926e11,0x9399d8526770eaf0,0x4524984926324127,0x126121b8486c9249,0x4824e389b4925c9,0xf90984844824da49,0x3c8248248b0ea73a,0x7c570bf1a2c24931,0x924920e34977bc92,0x49727e13036492e4,0xfc24184b24931924,0x9249a4e26938924a,0xec124d24d271241b,0x5c2f14e972606747,0x9d0ee178a49cfefc,0xf8a73bea290c90d9,0x26339bcc64924927,0x339249389cbe4327,0x524e2f727ce17243,0x6486c9395c90d926,0x32490192e139389b,0x7e6ab9249c9e4e24,0x9c8e4e249c0e2927,0x1fad4524924e3724,0x925c2724924924e2,0xf049249248279249,0x4aa493692492b92,0x71629c4e4e2c9c5b,0xc5f9b93e29c3e29,0x24924b93e4924924,0xccc924925c9f727c,0xe172492792492497,0xdee6493cb93ee5f,0x92030d924920326d] := by decide +kernel
theorem a36 : Q 288 [0x224783c891e1f26,0x4120566424825702,0x82095100091e0e92,0x40ecca572492db00,0xc769038ecca57225,0x665720372ff2e410,0xdae573cc8e03c924,0x925442711ca49037,0x2494376b88852492,0x50ddae23ad520e79,0x1ca4473212643458,0x9a009277f9b0edf4,0x80301fc828a74ba0,0xe145389e4154940,0xafb0850451582282,0xa9152a2b85ee1780,0x4924ec7219d1e71f,0xa06b7810ef716272,0x1ddf8b727e414ee7,0x8e4f8155241dbe49,0xdae8124a075f9d5e,0x7539d0e80449b8e6,0xb3a383d2a8ed7069,0x8c934e9f61b0e385,0xf120415812565121,0x1231a09558462470,0xbd0412727e44a4a1,0x2ed20a95c34a9495] := by decide +kernel
theorem a37 : Q 296 [0x14965ba8f32,0x4933136a04f2492,0x4927cfc249709841,0x2492492e4fa04f24,0xa84a929249f2ea20,0xdfb8a7c7b7eeedb8,0xa492dbf73e1dbf71,0x493dfcf771492492,0x5936bb6e63249249,0x3dbc9807c925c9f7,0x27ce1724924f6726,0x1f2406492c976dc,0x925927af92030d92,0x4924803b801eae02,0xa600158018c2a601,0x21e9e240880bb010,0xa981100f2f90010,0x4a2401f7200bb111,0x177206000003d5c,0x21006c00b9801e8e,0x21e7e020200d8829,0xe9fa1e8e08bb4249,0x319209389249279b,0xe0492495d9249e4e,0x49309249249049b4,0x9241245879f84011,0x612498c200938932,0x1249e6e8038924f1,0xf9013ca908279049,0x209549049b415c92,0xaa4901b01f6003c,0xbc00820000072820,0x180390093c9c2049,0xe3e1720344c4ae11,0x450491e0e825563c,0x5c44904240504121,0xa5412a868a801c07] := by decide +kernel
theorem a38 : Q 304 [0xfb0,0x2ec0a42a8200008,0x2e406072290a927e,0xf840938dc20180da,0x6493180df280a49f,0xcfcb076a2924927e,0xf8389b492497cdc9,0x2493c9c924924924,0xe2f2492576482482,0x4924e24924922927,0xeb8193d4524924c6,0x124c18e4924a240,0x6092492413c82552,0x4926257c4da49215,0x4a54910924924de,0xc9249c03003ec044,0x2afb845d04030007,0x19c0442a8fcf0800,0xfb0884453e3c2029,0xc4e124c22a515d9f,0x8a280442aac22e1,0x108855c67795c23a,0x10aa542202a15015,0xa423f1c20a800209,0x90063e1c218b0806,0xd040fcf5123f1c0d,0x1231a0b9ca46fdd0,0x61ace4f8c230d494,0x23efc44144161024,0xce4172803ddd0387,0xf059e7f00c60046e,0xba2407d83edc0002,0x800001ca080609e,0x4faf3e9c20180882,0x4f9f08224c611450] := by decide +kernel
theorem a39 : Q 312 [0xdb4d96d6c,0xd0e0509fc0ec0aed,0x6666c63c0ec0e289,0x934c4e241db6d909,0x7d0e423d087c0e06,0xdc0bb927a1d6da63,0x70381771797f00c,0x93dbc90d824bd682,0x4bd6927339209369,0x3a93882e83682e83,0x68388283fb85e09a,0x9a09a83b822b341,0x41bc9807c9e4d7d8,0x389afb07106dc4c6,0x49cbe49a4e24be7e,0x4bbde6926accdc4d,0x34d599b89a6e3b20,0xcfa1c82fa0af81c0,0xdb81c93d0eb6d318,0x381c0eb41c712edb,0x921b0497ad05d1d9,0x272b92093692482e,0x820ba0da2c413d04,0x7c81fe345849263d,0x81c49a4bbde4924a,0x6e4c0d9249ece4c,0xdc2612492727924,0x93a9a4e249203249,0x49275349c4d24d2,0x7640bf439027407f,0x381c0bb927a1d6d,0xa63070381d682ee2,0xf2fe019280b921b0,0x497ad0497ad2500f,0x249d49c41741b417,0x41b76401f63ffcff,0x7c0ba23731f24c1c,0xedad0702ee2f2fe,0x18381d692482eba,0xbb817700c95d938,0x9272392093682e83,0x6801f6000e3383fb,0xc040001000055000,0xfe738fd447ebc01b] := by decide +kernel
theorem a40 : Q 320 [0x1a1c,0x89f98e2689ba25ee,0xdba24fa10511f25c,0xf0ac125e417c1b4,0x77b222e883e050d7,0xc0e381b75a0e0703,0x908f0507fc7539d0,0xe6f782827a04e6ef,0x9b9e6c38208209ff,0xe887c441f6348739,0x7cb3183b9687fa10,0xe6b85ef9bba8fcb6,0xfdddb780c25f2f96,0x87bc6fde20aee17f,0x2d03f559bcb35fdc,0x2fc0a1de6b85ebb7,0x51f00cd619a7fbed,0xb5b34381439f03b0,0x3aacce9b6ca6c63d,0x81750b26985c283b,0x6c0a437e020a1af9,0x209ab3d0104c60e,0x50cf04135679bf7,0x80c25820c25e050c,0x7809d3ee17920aac,0xd04104d2f0410417,0x4106d041db212f34,0x3b20bfcbc0ec0bab,0x24f4d0e07039601c,0xd8c7b02ea3dfe4d3,0x1cffb5076d811096,0x9b348402098c104,0xd41df038142fcf77,0x100e050b739dc1,0xd4d70bc904104104,0x1041d90afd6e429f,0x9781c0e07dc93270,0x381d6836e2f2f927,0xef9263071d6838eb,0x4939bc9049b49f49,0x35dc1b41b41b41b4,0x1808381d0104c781,0x4135678980c25e0,0x4c70180920926838,0x1c082eec03041041] := by decide +kernel
theorem a41 : Q 328 [0xda6,0x866879781d817566,0x74cb29b18f605d4c,0xb934d3bd4b076da6,0xd13d21d21cea3a34,0xf34872928cae1b6b,0x70281646db219504,0x145fc6071d5e8654,0x9584a63c0d901467,0xcd05d4788cbc0014,0x8c7828415187d117,0xf045da12498c9049,0xc49275b090d9249c,0x9f89275d992493e7,0xe426124928924126,0xd049049da6ca6c63,0xd81754d0ec8bb838,0x1c0ec0bab00dbf79,0x34ce17e9183b6d35,0xbb18c9c0e0760516,0xf5927b4cb29a1d8c,0x60e0703b02eada8b,0x26985c283b6d9c7f,0xd1342be262e07039,0x9705167457d157d,0xae87222e887e050d,0xfc0e05dd01f8a7c7,0x8aeb04979d370497,0x906714e971411502,0xf17515660ba0bb3e,0xba0a00fb642bf72,0xd14fd81451f03b02,0xeedad041cb00f6c8,0x53ec090d1fce7a38,0x381c747ed4d8fdb6] := by decide +kernel
theorem a42 : Q 336 [0x6c8,0xf3a58115a591cf00,0xdcb2c003852b32b1,0x8f2c81076cca54e4,0xa94aa4aa652c2b59,0x2aca6d248141dd66,0x52b925925594ab26,0xac2343bcb320bb81,0xcce659477c008855,0x5898082559477c22,0x2a110aaa8eb87cd,0xc2473c25594d8444,0xa110320de12a110e,0x3384542153adc271,0xdc429506a380fb10,0x471c054c002b003,0x1854c02044099808,0x54c08c88c38801f,0x6f20020944803ec0,0x99888c803b6f2000,0x8e3808001046fd,0x1b708008bf880362,0xc46fc04011612498,0xc040127126404924,0xe4f189b4038924fa,0xf8a06c13ca908279,0x24124825524126d0,0x572480d82b92406c,0x7d801108db8082a,0x43ac0088e7931808,0x2a406ebb80d84422,0x29049c9e152251cf,0x27d384506c7248e5,0x7221e5d075c80ded,0x3689a195c0a35eb6,0x992194d0cd08228d,0x81756645932928ca,0x8a86545076c95c25] := by decide +kernel
theorem a43 : Q 344 [0x6,0xc63d8115a1921700,0xd996001821cb241f,0x9020859445254054,0x88540490b84a84,0x4008855589808255,0x9477c2211088190b,0xf095088e422a10a9,0x2172214a8bd8442a,0xac4c22110ab8cef2,0xb84742154aaa02a1,0x5002483c2542a000,0x82640190b7081d9e,0x100da00054609565,0x1df002a150123ee1,0x2a110a8540c85784,0xa8443ec3ed1e0e15,0x1427d875a541a6e1,0x50aab130a8542abb,0x481c2b91ff0aa559,0xa8542a0048f784a,0x85400104ab206429,0xc20763840d974104,0x7dd248f780b7a104,0xaac23481410481cb,0x3212a821b24a812e,0x990ca6c6308605d5,0x260509f432264ca4,0xa32a090483b64ae1,0x2aa52a99783e1ef4,0xa823b4ce659cca55,0x989a652591e75994,0xce4ab28eba40a0fe,0xb2c8ebf597396581] := by decide +kernel
theorem a44 : Q 352 [0x44a,0x2722492fc9904924,0xae92432c03482570,0x282010411f741611,0xa491ef4b387e1205,0x20903966521b2025,0x4924f31c4d24923a,0x7538074a496d924,0x6f91e7490286bacc,0xac8ed75965c820e5,0x4a091fc492370161,0x188944d611890141,0x526525095410d92,0x5409405400885404,0x12a1100221556260,0x2095653611088440,0xc86784a844721150,0x85490b910a5406d2,0x48be249078cb08e2,0x513412ba40500924,0x4f264101925400a8,0x110a80825400110,0xaab130104c808844,0xc86384110ab8cef,0x2b84742154aaae17,0x84214ae0121f0001,0xd850003b02094003,0xb008812c12b10136] := by decide +kernel
theorem a45 : Q 360 [0x8044e401c679,0x80002a8044,0x1c401b4940880a80,0x110a808254220044,0x2aac4c0412aca6c2,0x211088190ff09508,0x8e422a10a9217221,0x4a80d80040201003,0x1854c8118110127f,0x15302320467c401,0xdb7900104a20093b,0x80110a8082a4382e,0x442abb898082a5,0xf3f82bc386e11088,0x8cba1ee152250bb,0x719de5708e4e0615,0x54aae17837dd38ee,0x215dbc4e9762f7a6,0x865363184302ea9,0x302873a191320caa,0x928ca824120e4aec,0x95c0371289ac2309,0x452a492ba002c230,0xa03f901410526525,0x95410d925409600,0x630108e0104a018c,0x4020108e0d64420,0x9044208800251134,0x7de26000846937a4,0xce35128940486f8c,0x908c520fcf08a258,0x74df42922f4305a8,0x25a743b3f846921f] := by decide +kernel
theorem a46 : Q 368 [0x698219,0x4d91ff0865702ea9,0x3028a3a191fdf038,0x34aa4232ae178d4d,0xb7c95d92b806c00a,0x8c12aca51e150a85,0x52cf4afc2b92a70a,0xa5590a801249e12a,0x1503227e103bdc20,0x6d7a0004b3c00154,0xa7c0400002000002,0xa80011373bbc280d,0xa73b9d2c75006c2a,0x15552bf0a857252e,0x154ab202a1500249,0x1c2542a000aa0990,0x644bc2095ba55e8,0x1b4e82aaa50eaaae,0x33aa92faacaaaab4,0xaaf2bb2ab30f7ab4,0xbb6e8d3a24eab2ab,0x93f7379fd76f2bb3,0x739b254f264a7d29,0x7834b86c0840a41e,0x36086541c0a23e81,0xdce0d9f480442aac,0x4c00104ab2947808,0x8442ae33a50e11d0,0x8552aa8540092570,0x950a819117081dbe,0x1075a10089843b82,0x440084101fc8022,0x1e200e33c1110127,0x7800821482a60444] := by decide +kernel
theorem a47 : Q 376 [0x288208448c63209,0x5584624050414994,0x9425504364950250,0xa85400150108c254,0x22150a8542aa98c5,0x2154c8552aca6c22,0xa84c00322de12a11,0x1008aa08548852b,0x998944c658462201,0x48fc21202820a4c,0xa4a12a821b24a812,0x8542a150aab1303b,0xaa1185400150108,0xc254220019167095,0x88080455042a442,0x95cca4954ca5926f,0x5994ae4aa652a902,0x8afacca5724034ae,0x71fd329566264ac0,0x343bcb328d4fc0aa,0xaaaaa51e3b544693,0x3aacaa13555a6946,0xbd157559579a4f17,0x555f62677f8ec463,0xb652d7da60865363,0x1a195c0baa404606,0xd193a8f14872928c,0xab85e83b0e0ec0d3,0xfc95c25015002a15,0x104a84400a85554,0x81c05504ab305784,0x42a1503229e12a11,0xe3385da3c3c2ae1,0x7e4d38ee2e69517b] := by decide +kernel
theorem a48 : Q 384 [0x1a932c5,0x428a8514517d7993,0xe9263252df24e648,0x43e4b6cd49962a42,0xa4c5170145141670,0xb851451486a326c6,0x49bce4a60e49cc90,0x85c9729c07d80005,0xd842a5422001c808,0x94a80d3611000e49,0x4c1c254220728a27,0x954aa480c2e40611,0x25501b003ec002f6,0x1142a6044000210,0x2204097388110391,0x280a1f0052000b2,0x880025de052b200,0xa82bb0852025ff,0x4a5ee9c6f5484c82,0x21a4170de901f600,0x12ef0854a844001,0x12b908800724a5be,0x12a11e736072895c,0x8449e406006f924a,0x17e4105666a5ce6a,0xec134134135d0593,0x494b7cd04d04d071,0x35d059241b4d24d2,0x4dc49019b8e269a6,0xe26e389b8e240f9b,0x8e2ecb8442a02a00,0x82540442aab97e1,0x1088719c22a10aa5,0x55000412acbbae00,0xc8bb841c2f083ad0] := by decide +kernel
theorem a49 : Q 392 [0x10,0x5666a74e6826a73e,0x8acd04dc4164d25,0x39734137106d341c,0x4d7416495d826e24,0xcccd249b41b4dc4d,0xc7134dc4dc71371c,0x4d741b6662b4e3d3,0x874dfd762bc5377c,0x6378a6de9b3e36e3,0x6a6bf8dabb74fedc,0x53574d1edc7175df,0x101ddd3fc6d741c5,0x4d3c900b89e4a009,0x24dec92534744838,0x926d84c442249249,0x743f240932492488,0xc9130f9249118850,0x1462c61060dff099,0xf839845e8b924924,0x4c5e49197223a481,0xc4f0a30f7f87c1c2,0x66e0df7097fe4c1f,0xf9259249029244cb,0xe40a490cde393c73,0x383f4a8e97bfe97c,0x1d3274c7e94bdef6,0xfbc9248cb92262e,0x3cc41ae215f11d3,0x84bbc41af93079cd,0x4c3d54c14290c876,0x337bd2e739844e83] := by decide +kernel
theorem a50 : Q 400 [0x5505dc2f00b,0x89e4a00924dec925,0x40f44838926d8a4a,0x484492e87e049249,0xdec09a9eb8381c0,0xd391d814fbc1c08e,0xf034e441c0e0456b,0x34e3f02ae94580df,0x228aae941061a41,0x158ac1a690492442,0x41c0da2038135387,0x109101c0e00ab34b,0x20819407153d7d,0x93ff91ccf022a7ee,0x4dee6453ef249253,0xe7113cf113b74e9d,0x37f11cf724269eac,0x8020f73dc0040ed3,0xe7c121da4f1f0381,0xb5004d4e7c1c870d,0xc6f07978440820d2,0x8282069591c2f2c,0x513624999e04904a,0xb322492292492492,0x956128924a6de21,0x2240492027be2a7a,0xe496c94f3f962a78,0xe293e96d1249253b,0xf249249549449249,0x2494ebd3974d9c92,0x5524364bdce49249,0x2a921b2490df2484,0xef7393cf3b0af5b,0xa360a76e0e0703b5,0xbad0494ebc1c0eb4,0x1c0e3ad071d6838e,0x96d741c999e04927,0x20c34836da0d3a5] := by decide +kernel
theorem a51 : Q 408 [0x2a8be802e279280,0x24924a8ae8038926,0xd84c946891209368,0x24924ab249641248,0x144f920821c410e3,0x50830a23824bc23f,0x459b9289e90a28a2,0xa4f0a08ad6145145,0x4514521a8c9d495,0xfc931924939211b,0x928301f6000a2380,0x82a422001c808254,0x220004a87e12a251,0xcf2090d812a2493c,0xa5443caa490d8ae0,0xf822939437509d41,0x700bc0ae178a496c,0x924924924950bc92,0x4924924924948924,0x27249e4105666a8,0x6e6826826b84e08a,0xcdc418d9a4a85e68,0x268389b88369b883,0x692e13826926e24a,0x83e4a81e0da69a23,0x371c401f37137137,0x106d170aa1389892,0x44d892541f109266,0x7812492552490182,0x4c06100924017249] := by decide +kernel
theorem a52 : Q 416 [0x1b3a0a,0x99e0e070381154c7,0x70381c2b1548fc0,0x8a08a08ac11582a8,0x22b21a8f1d4e4f81,0xe24a7e2a5fe2ee39,0xa6800d354b7911a6,0xc35115c5f707e007,0x150629c4e2a90e2a,0x2c580dcdada95f21,0xff763419c7ea3fa,0x2dcf7340a2a93f22,0x14582a3ebcc9f496,0xd9271b92a3b92e32,0x5ee7ad9aa5b8aa57,0x8b5b154a7707cd14,0x5527c5163628aa4b,0x8a28a28a2ca28afb,0x1458d8a2a91e4379,0x3dc27717ce2f385d,0xc2751bf5711dc277,0x4fdd4f1548725d4f,0x2547fe18ae27ba1e,0x2b89e2924924a8ee,0x4924924dec924925,0xd0f709d46f249279,0x249249249e4364db,0xc92e1b933324064c,0xcf20a33c10ffbb1a,0xd45f24fd16a139b,0x8d519f0a28a28b1b,0xc08a28b28a081486,0xf2792e2f92a2b926,0x32493725c472541f] := by decide +kernel
theorem a53 : Q 424 [0x20aa2,0xe0e073a0e0552707,0x381c6a96f813413,0x410690417566e2fe,0xb0039d2ee3facc98,0xf59b88eb34e3c114,0x504507022b045070,0x381c0135e4f35c5f,0x26066ea6930e6b88,0xe6a70f953f355175,0x4de471bc0a9dea97,0x831b355271451550,0xf53dd4af154e7519,0xc299e432190ff7ab,0x8be7479d0e51792f,0xfab88ea1ba6ffb67,0x4153bc1c0ec0e055,0x7ca53ec090c1fd8,0x3a9cff0304977060,0xff05377c696cd145,0xf1e0450453451451,0x45145140a43793c9,0xd49d4931924b792e,0x23929b7aa3e6aa2e,0x2aa1e5b345541e76,0x68aa7f8a28aa6f8a,0x28aa4f8a28a28a28,0xafb145531fd79fbe,0x9cde63289c967f5c,0xd750bd367d9d054f,0x707022bc0e045537,0xc1c0e15497c08a08,0xa082fb0411590d47,0x8ea733c0f1257f18,0x97f14d7cdca77a9c,0xe2e145537c514516,0x37811451410290de,0x4f25c5f254d724e5,0x724957260ff25357] := by decide +kernel
theorem a54 : Q 432 [0x105551c04f3,0xf5b663273dc7ea78,0xe008112d88041e30,0x9e6bd4db46344e3e,0x4dc6bd344145154f,0xf82c14582a3ebcc9,0xf496d92632555725,0xc64a77e6ed5bc2c2,0x190f57a5ceaf26dd,0x169db9a2aac51451,0x45145145828b00a2,0xbafd7993e92f7b92,0x63249af25c64a75e,0x6c8c13414aa7a89e,0x43fdd8cea7269c24,0xf41a74e0a11aa9e0,0xa4aa383811583230,0x4b78104100820e05,0x904d793cd717ce9f,0x819a4cf9ba9ae239,0xa9cf9aaa39a5b428,0xa28b90a28b851451,0x70bebcc9f4931924,0xcb9212392db25397] := by decide +kernel
theorem a55 : Q 440 [0x1577559e2a7f3d,0x21fedb677b941ee3,0x501d577adc54de42,0x1feec6833bbd56f4,0x5a7feab3d6e2a5f0,0x87fbb1a0cee7281d,0x16aaf9b5bd15278e,0x2f90e007419dbe4f,0xba2d3ef1154f0e1f,0xbc8effb9dae4f7ba,0xbeec7a7cf04547de,0x7efadb3193cee34f,0x7cd36010d3551710,0xd12017df7f62b6c5,0x898a4ef8ae3153d7,0x34b65b8a87c21fef,0xd6d9d8e4ebb8d3cf] := by decide +kernel
theorem a56 : Q 448 [0x565c0015,0xa71904acf8006102,0x20256610401088c1,0x20007210ee006,0x88000e0bc0200a98,0xa0a9811100565c0,0xc92a110004972,0x3563c0035a92a11,0x39491557203242e,0x4379b08e54362392,0xe2480408e1041128,0xd6a9068c69cf7c8b,0x5aa4e4ba55359649,0x24f2cb2498a2e656,0x42c6c5c2a4c86a3b,0x75b4c6bb73ded0a5,0xed418002a0609508,0x800019cdf09508aa,0xfe38006737c25422,0xa84c0cac202328a2,0xa5442a84f380eae0,0xe6fe012a56432a90,0x3861a9d305386894,0x353b6cac3ece6fec,0xabc0e0702ee21ed6,0x8381c0eb417700c9,0x241749781d998497,0x9c9049b41b49c6d,0x723c1b6d06db557f] := by decide +kernel
theorem a57 : Q 456 [0x15e7003ffea8577c,0x2e47203ec7200403,0xb91c800208004ab,0x8e102472037ca240,0x7d8002bae020b908,0x803908254220004a,0xb7e12a03639e4201,0x801be491c80df2b9,0x2406082b3355cf57,0x1cd04d04d04dc416,0x4d255bf341341341,0xc4d7416497ffed04,0x924d24970df13713,0x7134dc4dc7137135,0xdc5c8f35d3710200,0x204708201022946a,0xc69ca74787a39e45,0xa569c08041282200,0x412a51ab1a41a56,0xdd153e0a2d382f24,0x92488c80c9259248,0x8e1028c58c20c40c,0x2b5e0a9705160098,0x41008115ea21a6da,0x3c1d74f38d2b2e00,0xacb819255d4d844,0xcea4a8440033,0xa92a110124554e03,0xc20854c21308e555] := by decide +kernel
theorem a58 : Q 464 [0x36741595c1c,0xe07022ac9e0e070,0xac1c2ac4f8114114,0x1045608ac1158208,0xac86a3c753cde078,0x954f8b88f8ac6fb0,0xaf60564707039260,0xd391d812563f0703,0xa5055c88381c0db8,0xac6f81574a4ac3f8,0x124364f3a504186d,0x6db41441a699219,0x249162f902c2e146,0x3508311c783cbc2c,0xe153a2cd58bc514,0x5145589c514521a8,0xc9d497ffc93c9c95,0x7fc9805c9729cd80,0x5160a2ac4f241454,0x9c15d64351936325,0xca724f1f255f7251,0x64ac3e6ac2e28a28,0xb05758a2a4e092bd,0x464bdfe4be0e4c64,0xe4c4ae4ac1e4853e,0x3ec00b038010400,0xe504030072012,0xaff840957dc2e406,0xe5fa09554901b003,0xec0017615ef01530,0x2200084088015d71,0x573c4002100802] := by decide +kernel
theorem a59 : Q 472 [0x1243,0x24922324599e49e3,0x904903cc7a1b63d0,0x63057385aee3924f,0x1c8b4bc924122cbf,0x10c10c7a1b615d7,0x56f859ee3d9d156,0x8f592ccaccf902cb,0xf183815b2c5fb605,0x460ea0ea7a7c0c12,0xb5c10b1c1419acb4,0xcb65ad1eb2facae4,0x321eaae79e8e5678,0x57e835a1d67fde35,0x9dd2cde68a28a28a,0x28a28a2b82ee0b92,0xe0b93a92ae392563,0x9215b9283356674b,0x2fa428a28ab27ac2,0x8a28a28a2faf327d,0x255bf24c64957e48,0x55e4b6cd703e6816,0x57908643b1a0cf3f,0x2add16b239b04160,0x828ab27882c120a2,0xc151f5e64fa4b6c9,0x319255792e32563f] := by decide +kernel
theorem a60 : Q 480 [0x2934b761d0c89,0x249409e712ea2492,0x492570704e25d44b,0x24c4010492e87a04,0xf249389c4b2480dc,0x8c55bfc95bdd56bb,0x1556292b77eadd15,0x26492b7392492492,0x4adbe4baf9fbcbe4,0x80c9255ff0d92492,0x4938f24b84ee13a8,0xde4924adae4aedc2,0x725d26e64ba4dcd6,0x978cbd2451d8d06a,0xf7c0cb0f45ad9f24,0x3249168f90490387,0xe1e47106f870fc1e,0xae0b070bfdd5f924,0x5b1e45a9e4816878,0x3d0e0b8705c36c2b,0xce0aff0bddc7245b,0x1e49210f9a49208b,0x3fc90382e1c171a8,0x4185afc15ee177a2,0xe49087c9208b3bad,0x6e1c170e0b8d420c,0x3ffe16af0b9d16b5,0x3e1166f8e0bb82f6,0x341abbe577a2d69f] := by decide +kernel
theorem a61 : Q 488 [0xd9,0x2972202bee0a2c82,0xa16230517d7993e9,0x2db24c64ae7e49cc,0x90c3cd5d3c514515,0xf628a8516021a8c9,0xb19323b92f839263,0x2573724307713c57,0x1c9703c95d1f877,0xb17862934b89e892,0x4924ae7e4924924a,0xa4a2492492b9b92b,0xb24964946f613249,0x583c90d924d24a24,0xb86f7b24954986f6,0x486c36000fb0fb08,0x254069b08800071d,0xc25c9c25422000fb,0x156ff0950880fb45,0x54aa2a90e13ed26,0x2b21c97003ec001c,0x770b9780a9000084,0x12b02dee200172a,0x3f84a20b93a402c2,0x30905cac23095682,0xa20870d6743c2db,0x86952006c07d8000,0x5d8412a110004172,0x375dc0039256e70,0x950881cf282e4064,0xa8ee172032406036,0x3ec2e3e00010400,0xe5040300724f2,0xb8bae1e172030095,0xc1c254209554901b] := by decide +kernel
theorem a62 : Q 496 [0x92725d2,0x553f1a5995924b6c,0x90b5b58878879c5f,0xc7c3c8ce7834fc83,0x36a792529c87fbd4,0xf7f39adde1a3bf5e,0x6b2f21451451549f,0x170b85f5e64fa49f,0xbe49cc95b9c90cfc,0x96da4e4ba5535964,0x924c5596493145cb,0x216362e1526faba8,0xed7d5ed31aece768,0x66f6a0cda5e428b9,0xa93150a2a92e2e1,0x70a4351936324f6f,0x24e64adbe4865e4c,0x9ae6aebf90b90a93,0x145145523f0b8521,0xa8c9b1927b392732,0x56d7243272610735,0x2a58a2a42a4c5150,0xa28a282ce14515f6,0x28a4351936324f5f,0x2575724e64863e4e,0xa6c8e27e8210c876,0x3419faeba39cc317] := by decide +kernel
theorem a63 : Q 504 [0x8e4b8900811c20,0x82251a7d5d445e8c,0x68e79169f5790972,0x4924902edeba7851,0x8d41cc20c1f6e171,0xf0ddd166c8051641,0x45523e0b04805145,0x15f64351936325ed,0x724faf257172436f,0x25cf790972492092,0x48eb91d624920aa4,0x7c100abbf90d47ce,0xbcbdafc9f4fcae1e,0xbbba2cd5dbc51451,0x451548f14521a8c9,0xb19322f927cf92b8,0x393023930839a2c8,0xe078b20a88a05a60,0xa28b20b0588a1451,0x486a326c64bdae49,0xf2e4aece49cc90d9,0xcd37235c9736a790,0x351a6a96e6e371a2,0xb8beab801c53e3c5,0xe98ab7f8a1af8a83,0x36a6cb4a5790ff76,0x33f9ce6b7b86ae83] := by decide +kernel
theorem a64 : Q 512 [0x497ef,0x497e759642acb249,0x8a2e590abe38bebc,0xedf6d31af3e73b43,0xc7b7d357dfc85c85,0x498a2a145157bfc2,0xe1486a326c64a02e,0x49cc95f5c90efc98,0x41f67415f3c1c0e0,0x7022af8e0e070385,0x62af7f811411486a,0x3c75403e078af2f8,0xaf6f8bb8e082b335,0x7af357a706134134,0x13710593495e7cd2,0x58309a09a0e26ba0,0xb249cc1b4d24d24d,0xc49d4dc715e5cdc4,0xdc4dc711e7cdc712,0xc5d465d6f08a3b1a,0xcfef39ae5e8b5e3,0xe492392f24120420,0x1c5f08307e78e98,0x5c9c22d42fe2392e,0x4030002819d58d4,0x89e8fc7473c8b503,0x3c924922324a9c92,0x488c4280a3163083,0x7df85e1c1cf868b] := by decide +kernel
theorem a65 : Q 520 [0xe75,0x867481613d205905,0x32c1f1aebe0820b2,0xac0820826a8cdd5,0x47819ba9a59f9a1,0xff9a8305308f902c,0x82c1fe617c1615c1,0x4158135466ea81f,0xc0cd609cdd4d0fdc,0xd771cd613d308e85,0x42a145145145154c,0x714515f628bbd799,0x3e92632581f24b37,0x243ef27d35260fc5,0x485498a2e1451416,0x70b851457d8a4351,0x9363250372583724,0xe6487ce4a0c10566,0x6b05e6b04e0c2682,0x6826e20b2692c0f9,0xa4b061341341c4d7,0x41649398369a49a4,0x9b893a9b8e2e479b,0x89b892cdc4d1192c,0xdc4dc71207cdc714,0x97ef056593290223,0x5876b23765902e82,0xeeae90d02f71fd67,0xd3743df75dc7492f,0xde9817603d2ccac9,0x24c03ec90a97cfc4,0x3c43dae409d7af39,0xe0f5f3b8e0a11b00,0xe902bf3e40b20afb,0xf97ff057f7041056,0x4d519baa03f0335,0x7a7375343cf35dc7] := by decide +kernel
theorem a66 : Q 528 [0xa40b10f90,0x2cd2f315e0b14e08,0x2082b026a8cdd508,0x7819a5b79ba9a21b,0x9baa4988f4924823,0x76596356d710f30f,0xf906717a7842fdaa,0x4988f553f1a59949,0x659253bd621e21ed,0x720be5b39cf084f9,0xfaf4932966564965,0x99485539d621e21e,0xd730ee5af9cf083f,0xa4bf621d54f313ec,0x4ba8f561bd0572d5,0xf5105dfaf4988f49,0x88759649a156428b,0x9642a9be2e1527eb,0xcedf6d31969e73b4,0x40fb7dd987fd9877,0x61bf0381b702ee49,0xed68381c0eb41771,0x797f00c924125e06,0xd25eccc24a9ae482,0x4da4aec9c41741b4,0x1b6d3596a9681619,0xc5154cf04321d8d0,0x4f60bcb47101ddc7] := by decide +kernel
theorem a67 : Q 536 [0x6b2f2428,0xa28a85154ff170b8,0x5f5e64fa498c9399,0x2c6f9223792db492,0xcc6bac90a8559e7b,0xddee319304fe119f,0x36f65b642ecb205e,0x60fa098c93983e82,0x22f82db4924924d2,0x485d965b0ab28f6b,0x98cfc6324e78457c,0xe53a4ca40acb2498,0xbf05659322ecb204,0x560e061d9975e4f7,0x5c5f427e078bddee,0xb18eeb88e9249269,0xa924b317eb21565,0x1e7d5f3eaf8c64bd,0xdf844fc834988f05,0x64902b0ed6651bb2,0xc81741c0b2eeae90,0xd09771fd67d37444,0x777549311ea96c5b,0xa5994b32924b2c93,0x42a53dd621e21ed7,0x211e5bb9cf087fb5] := by decide +kernel
theorem a68 : Q 544 [0x92492cb2c95,0x1f59e7bddee31975,0xe73c257e6da15269,0x6651d6490356591a,0xb7b887bdc6314e78,0x4a7cdb3593f59937,0x59311e9322eb31de,0xb234dcb235517371,0xabf7fbefa4342be2,0x65d3f4c56f127fd6,0xda4992f4cb649d2c,0xc8fac924b64b2fa5,0x43d621e21ef7214e,0x5cf9cf092f9b6c8b,0xa4cbc996c87b10ec,0xbccb65b20e5b65b0,0x8e5b598fff5e7cbf,0x79663e5972fcbf79,0x6247fadb492598f7,0x592491ab10f10f7b,0x8c629cf090f9b783,0x1df90db2cc73ed92,0xa8e5b176c0bcc1f4,0x131971e730456707,0xd05b692623d265ac,0x925964a83adeef77,0xb8c65c39cf08ffbd] := by decide +kernel
theorem a69 : Q 552 [0x932902b2c,0x9263df2cb2645d96,0x408ac1c0c3b32ebc,0x9eeb8be873c0f139,0xbacabbae2380c778,0x203b013a01c821,0x1834203b04149ea8,0x6fb8fe93e9a4c58f,0x59bc0e9341e0c77e,0xc36d855b2a9fb02e,0x1f82f238286b977e,0x730458705c3f05c3,0xf4994815964931ce,0xacb2645d96408ac,0x1c0b2ea8ddd50cf7,0x1ff1e9ba2bfba834,0x924931ce92a9f8d2,0xccacb248b6b28f6b,0x994fc863976e73c2,0xbbe41a1526966564,0x904b2cb2356d710f,0x6b8c629cf098f906,0x925965916d679ef7,0x7b8c7cb39e12ff36,0xd265264bd242acb2,0x490356591ab6b887,0xb5c6314e784b7c83] := by decide +kernel
theorem a70 : Q 560 [0x24ca40acb2,0x4991fcb26726596c,0xbcb26418d8381676,0x65d51bbaa28f035d,0x9cdd66bdd711d24c,0x97a4954d9a74b32b,0x24b6352a4eb6b887,0x88791172fbfa7851,0x7c83645c135234da,0x9e667c1661c10410,0x5604dd4d8d3d10f7,0x1fcd2f9cdd4d143c,0xd41b22f53052cfe4,0x3819f5441cbdfd45,0x741a4ca40acb249,0x90f05659322ecb20,0x4560e0597546eea8,0x7fb8ff8c37ee89fe,0xea0d99fc8159fd26,0x5b21e0b2d96c83b1,0x5ecba9f8f16c1665,0xd6627d9753c0d4c1,0x625cb6cb617c86a3,0xe5ebcb663f9687bf,0x2cbd7e589efaa0f6,0x661c159fc1c0e070,0x2cb65fc1c0e07314,0xf53f1e05977f982c,0xb7831b07c6082c2b,0xb82ea35deacb3b2b,0xebb2f3d76277ea83,0x4148163fd205905,0x313f4b0410590502,0xa04d519baa1df03,0x37534bc7344e7375] := by decide +kernel
theorem a71 : Q 568 [0x92,0x49249d4d659248d4,0x5b59479dcfdae45d,0xf9673c2afe729d24,0x921b65902b41cf88,0x79c7fcd039bd3c2a,0xbe41a35c974b32b2,0x48d5964015b5dae2,0x1e899bd3c2a7e41a,0x4933fecf7a599c75,0x925b2d0e953f5bdc,0x43c43c89f981fd3c,0x2a3e6db3fe996967,0x759fd53754bc87fb,0xb1a26e603b3ee29f,0xa0d24cf7accdfac9,0x25b2499e74cefac4,0x3c43dae44bd9d739,0xe14df20d2669d2a9,0xacb249927cbc7964,0xc5bd4d97e3cb291c,0x6ea7a96ce790d46b,0xbd514f449d76735d,0x8a5faa0d24ce3a65,0xb37eb2496c9259bd,0x2a5e9621e21ed722,0x3e5ff9cf336f9c47] := by decide +kernel
theorem a72 : Q 576 [0x6d84d9a47134a,0xe074ce07e136134,0xa0a8c1d417a5da3f,0x68dc1311c1173c1d,0x7690343f2644034c,0x40891c0f9a2386c0,0xa8c1d417a5d18f81,0x83a8261f822e3a49,0x89148089636210d,0x1123bdc43cf7be89,0x8bd3c2dfef524996,0xb2412ad67bdf486f,0xbdc6330dce785b7d,0xea99a2f689e0687d,0xe7ebdee6330bfd16,0xbfdd9d685d64b32d,0x7e4cb0702b65dbf,0x6c0a8c1d41891d18,0x78182613822d3828,0x335969c0fcd0ba99,0xe4321d8e34745fcc,0x1f167ddc735a0f49,0xa2a145154c7428a,0x2817d7993e9320b9,0x26324c172459727d] := by decide +kernel
theorem a73 : Q 584 [0x3641,0x5904c28aa63c42a,0x4e0a2082c14582a3,0xebcc9f4980bc9319,0x2637922f792d37ec,0x2bd8169dc1c0c392,0x60d391d8125a6f07,0x30e94157220e05d,0xc0db8a97fa5059d2,0xda4b9ef810d921b2,0x79c1b06d061b41b6,0xd051069a6484b924,0x72de6924824533e4,0x9010c10c6a1ed708,0xdb8319da6745c84b,0x924904923ae09249,0x60aa63c8eb820b1d,0x7ebcf9f7980bf931,0xf262fb4bee3d857b,0x2d3383818724c1a,0x710f6049697c1c0c,0x3a5069d283817703,0x6e2a5fe941b74b6b,0xa0e4aeef810d921b,0x279c1b06d061b5d0,0x706db5cbf0614908,0x92422452ce07c4e0,0x7895b0e07a695f28,0xf6b9e97c8d3bb0e7,0x3c2f3ed7641268bf,0x2c0e05381fb0c0a8,0xc1d41891d19f8182,0x62b822ef83aa689e,0x2c0e5841228f57a5,0xda4f465cc4f175f5] := by decide +kernel
theorem a74 : Q 592 [0x4049848208bd,0x4434db4635d3ce34,0xd4380d4380001925,0x422000922035c80c,0x35a92a11012457,0x211242e423950d80,0xa8002a0209508801,0x10a80aa095642200,0x198cf095088a4284,0x45124254429501b,0x49949205659548a4,0x934fe0ac91caa452,0xdb32eb18eb2a9127,0x659548820a20da0a,0x395550884598bf10,0x482ccf3dee80bf18,0xc97bbf38f34ff212,0xe492481a1792070f,0xc3c8e1c3f106f847,0x1c190e303a2e425c,0x92488c924904683e,0x40f31e8f436c18c1,0x8fe2ffb8cd703f4d,0x20533d484321d8de,0xd746fcc7717dda77] := by decide +kernel
theorem a75 : Q 600 [0x9249048a00e1f8,0xf436c18c1cc3abe9,0xc3f92354f249240c,0x77c424110114f7df,0x5b68fbc4cc9fe98c,0x6ee3f7d11a9f100c,0x4e1faf536d23de,0x8e79c6bd11a9f120,0xc2082279af536d44,0xd74f38d7b2232492,0x924462924898e79,0x2082c55e6afaab6d,0x589f3d318bdc66c9,0x4b91015f70516414,0x588c145f5e64fa4b,0x6c93192d4b927324,0x61701f6000176104,0xa8440011e505c80c,0x39258df0950881,0xca0b90892aab84aa,0xa4fa036a08a08b31,0xae24120b33cf7b9b,0x78c64c13f9c79a8f] := by decide +kernel
theorem a76 : Q 608 [0x24464924,0x12491112491324f2,0x4f1885ba5aaf357d,0x55b6aa40ebb398cb,0xee3504822456647c,0x45a5e085b99e7bdc,0xdbc8ff997e73ce3c,0xd63c92412322f248,0xb63c007a20670db1,0x13065b8f465771c8,0x8c9248249118a492,0x2643e4820b1579ab,0xeaadb5627cc12e32,0x7b8e49249248d5fc,0x8d17c81e63d1e8f4,0x18c195e323b8e45b,0x1e492412488cf1c2,0x5c12491a27641e4f,0x1ca5c2dc4c5fd79a,0xefdf5b6bb6add766,0x538c7ee3504822cc,0x7b890482ccf3dee6,0xde319273ce3cd578,0x124c20822f541,0xee9b6a26ba79c6bd] := by decide +kernel
theorem a77 : Q 616 [0x41108,0x11c2082279af5405,0xe8c68e79c6bd9249,0x2410401c3f1a87fd,0xc18c1cc3abe9c3f9,0x2353f24924122804,0x66e3508306307311,0xb3a781d41221122b,0x328e2410599e7bdc,0xdbc6324e79c79ad7,0x91492490354f2491,0x327f2410d355f552,0x1aadb5626fbe98cf,0xee351482353f1664,0xdc4821b37b8879b7,0xa262f4f38f359e94,0x100891d1649c0216,0xc4cf3dee7bdf18cc,0xc739e19bf7b24462,0x9249206a7e492264,0xbe4821b15f5521aa,0xdb5626fbe98ccee3] := by decide +kernel
theorem a78 : Q 624 [0x35e,0xe8018009c3f4f23a,0x7fdd248e8e79d5f4,0xe1fc92353f249248,0x77109044045077a,0x8ed0691fb8fe3be9,0x8ed1623781c46a7c,0x418009c3f4f23a7f,0xdd246eba79d5f4e1,0xf881a9f0201800d7,0x7cd06096a9069adf,0x4917ae9e45ad446a,0x7c403001387e9e47,0x4ffba483d1cf3abe,0x9c3f01aef0220040,0x8e10082251ad520d,0x244e9ae7c8b5aa4d,0x6fc432d484825561,0x1880a0848a4a0441,0x54ec04a02a00440,0x825422000a80825,0x594d8440440cca78,0x4a8440474a0228b8,0x5e12a21542695c1b] := by decide +kernel
theorem a79 : Q 632 [0xd04a5c134b8,0x165dc4a5c1b4d282,0xa306c60a0f26d8b8,0x2667828b05b2f01b,0x27002216bf010548,0x705c008899aedb1f,0x1054be7f057870d,0xc221101a3f659c2a,0x44a176e33bcae11c,0x9b62e2e6e1784c9d,0x38ee215dbc4e9779,0x3bd8d0e8a2d87a28,0xa28cbe355b074514,0x51951561ef99a28b,0x46ecafa2aa2e4fa2,0x98fbcfe8bcaee13d,0xcd26524815923a94,0x8a49355f9648e552,0x296d997595759548,0x93b2477291041441,0xb41872aac92392f2,0x49249240351a8418,0x898e9845a781c06b,0xfc08801023840208,0x946b5483492fa39e,0x45ad440d4f81000d,0x7fcd30016aa33748,0x3492bae9e45ad440,0x35ef34c005ea70f,0xd36d249eba79c6bd] := by decide +kernel
theorem a80 : Q 640 [0x9329240ac91d4a,0x45249ac7cb2472ae,0xa6d2296d99759af5,0x9548af1eb67e48ee,0x5220820ccc1872aa,0xc922322224464464,0x81aff924899a7924,0x21e256dc4f575548,0x6aa0d54a1dc77398,0xd6e8bda08d5f8991,0xc0c40b31c0f026c2,0x64415183a82f4ba4,0xff0304cf7046af07,0x59223245b1e492c9,0x20924667e4466924,0x120d410c20c366e1,0x27706778d4e8bd04,0xa5c132381665c4a5,0xc02697699105460d,0x8c141e4e06099ce0,0xa2c16cfc06cdc008,0x85afc04152110022,0x266bb6adc0412af9,0xfa6c22110880d27b,0x31e12a250bb719c2,0x295b717312a2e178,0x4cdd2a215da5de4c,0x634fc922d8f2092,0x5921920a64926661,0xe4843e69a4b4eb4b,0x82f4a0db276c3e93,0x37c69745c8b63c92,0x482493c72972491a,0x4765fe4f1ca5c2dc,0x4cbfd79aefdf5b6b,0xb6c7d7666b8d1ee3] := by decide +kernel
theorem a81 : Q 648 [0x1246,0xf5e46dde4920919e,0x76ebc382e1c171a8,0x4186f3c372e36ba2,0xdbc78cefc21feec6,0x834addb8f45b77ed,0xdbc8db7c0dd790c8,0x76341a55edd39cc6,0xcf00373e036ce023,0x41c0004420902212,0xb20675c400372e11,0x4ff1b8f39eadc3a8,0x9683353f16671c45,0xa9e08ab3cdee21e6,0xde4a9cd1fe9e71e6,0xd7d465eadcda28ec,0x6834a7cd176dfd16,0xdaba82250448accd,0xf88dbbc11b6fadcc,0xa3d63c83c94bb6ce,0x73c8bcda7a49b5f4,0x936aeda7ad122b00,0xd24b41122a0cac59,0x9b71169f82368f00] := by decide +kernel
theorem a82 : Q 656 [0x5200,0x248aa422001e80,0x922ca544611000ce,0x84a8440c92a11042,0xa443958400155404,0x12aca3be000a8084,0x612a11000cd0384a,0x8440412b28215211,0x4a89429046a7e610,0x4117aa0f75017a89,0xae9e71af4003d012,0x4595488c000043b4,0x8aa423484c0033a1,0x2a110324a84410a9,0x10e5619249241248,0xcffc9248b63aaef1,0x567347a3f61b612c,0xf069386f9c6ef719,0xb2389fa05ade10c8,0x76341a58edf79cc6,0xe70037ce000e3bc0,0x8b6fe02a40004420,0x9025640cfb88005a,0xbc2e62ade00d5bdf,0x91488c88c9035ef2,0x49133df246f5c46f,0x1dbb757d5486ab6d,0x54afdb9f398dbee3] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19)))))) (A (A (A (A (s a20) (s a21)) (A (s a22) (A (s a23) (s a24)))) (A (A (s a25) (s a26)) (A (s a27) (A (s a28) (s a29))))) (A (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (s a38) (A (s a39) (s a40))))))) (A (A (A (A (A (s a41) (s a42)) (A (s a43) (A (s a44) (s a45)))) (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50))))) (A (A (A (s a51) (s a52)) (A (s a53) (A (s a54) (s a55)))) (A (A (s a56) (A (s a57) (s a58))) (A (s a59) (A (s a60) (s a61)))))) (A (A (A (A (s a62) (s a63)) (A (s a64) (A (s a65) (s a66)))) (A (A (s a67) (s a68)) (A (s a69) (A (s a70) (s a71))))) (A (A (A (s a72) (s a73)) (A (s a74) (A (s a75) (s a76)))) (A (A (s a77) (A (s a78) (s a79))) (A (s a80) (A (s a81) (s a82))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 664 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x6d997d,0xb6c33e0517806094,0xf069c177067ca619,0x7db629838105e358,0x26bc6b05dc6b2986,0x3f604f6094c66187,0xc6b04a78d6530bf8,0x2ee64a7433d9ec10,0x592f478d78d70d49,0xcf7b33d82cf7b33d,0x82cf7b33d8cf1acd,0x72baf3dec2ee0b0b,0x782c2cfb3e42be03,0x35a6c2ae430a7df9,0xc160b0582c28e0b0,0x59acd66b4d82e561,0x3fd1f82c160b0594,0xc26e6b35a6c16130,0x97d7bc160b35e8cd,0x72bd982cd759f05e,0x8cd72b95820e2082,0x6849cd04d458369b,0xb30593466090c104,0xd3d847cd04d19825,0x335d0593466094cd,0x4d04d19f6c22e09,0x4cd741299a3304a6,0x33bb79ef6609a333,0xdd73cd74f610f3de,0xcc1299a3319e8cd1,0x98cc03e68ccd198c,0xf4608388209a1073,0x4460b26ecc134960,0xda68ec1218209a7b,0x7f9a23059341349,0x6094cd1d82533413,0x447dbc4f82c9a094,0xcd19f6c1ee0c268c,0xc18467a33d83bc16,0x4f6094cd699eeb9e,0x7b05825334663307,0x39a3319e8cd199a4,0xb19e8e186ccf0c24,0xb06f92f77084c960,0xd784760cf86125b4,0xc18e4bddc21325c2,0x3b2992e125eeef0f,0xa9f84264b86a4e33,0x8746d345c21369c3,0x5270594c67a3458c,0xf464bd1820e20826,0x82fcdd9826a2c1b4,0xd19820b735d05904,0x134f60af34134660,0x94cd19825335d059,0x341341299a33ed82,0x9c1299a3304a6330,0x4f9ae82c8ce867b0,0x4a668ccf75cf3dec,0xc1299ef667b359a3,0x319a2cd199a3319e,0xcd198cf4792fb41,0x2e5399823c10f5e7,0x3fda077b4678303,0x784ca65319819c0b,0xe33298cca6334d94,0xc2633298cca60571,0x9813c08e03f298cd,0x36530980debdf5e7,0x2980bc675cfbc7d6,0x7c04f2b19807c67a,0x319e8f4608388209,0xa01737660b268269,0x2c1b4d1d82430413,0x4f600f34460b2682,0x692c1299a3b04a66,0x82688c1299a09a33,0xed801c184d198308,0xcf467b3582533dec,0xc135a67bae79ec16,0x94cd198cd1668cc,0xd258cf4668cc6783] := by decide +kernel
theorem a1 : Q 8 [0xdadc35fccec08d5,0xc1c0c38060d38879,0x9ccec09ec69e0e06,0x1d2834e94f66bc53,0x4a6331a3e959098,0x2537687a529d49c1,0xc0bae8253198c5f4,0xa094f4a53a939ec4,0x2f81699eda67b05e,0x69825306129d49c1,0x2994c0ae0c2cb233,0xf6686c8cdc4632f1,0x93b2edad909bacb3,0x43668623358c7dd6,0x5db5b213a1d7bdd6,0x44789f6686ed33ca,0x63177699ec84e875,0xef10794ddb59ae56,0x5365db58cf4743af,0x78cc09e336426137,0x5d1878ac60f55775,0x662ff76abeb37567,0x4cf74862b298bdd6,0x6eace99eed0d66ed,0x33d674cf76875571,0x9ace99e530dfacca,0x63309bbb43ed845f,0xb60f759f6e99fdb0,0x23f6f5768743af78,0xbbc5ce2df16b8b3c,0x58e2bfa678ade99e,0x2afc4f8a9c53e297,0x147d33e86287a67d,0xc40e1d7a6789fc3,0xf43a6789dc4de0a,0x701f801e875efaf7,0xb2c899d9644625fd,0x9b2ed45d9ac7bb43,0x644aecb22335893d,0xd65db5b2137536c8,0x4cd6c8cca6ed0e99,0xe247d994dda19ae5,0x6530bfb32b19d45c,0x67a319827c67a3e1,0x9223f3dd95cf6237,0xc33ecc93dbbc3117,0xe19d164decf7b3e1,0x90cf67b3d9ec44e7,0xb3d9edd3d9af6621,0xf3db4cf6d33d82cf,0x6d33d9ecf67b10b9,0xedd3db27b107d55c,0x40e7b699ef667b69,0xeceede7b0e79acf6,0xd33db4cf60b3db4c,0xf7877d9a2cf6d33d,0xd79cf6d3d9ea7b69,0xbb6b3decf661ff3d,0x82f6759f3decc478,0x3daddb07df32087b,0xc3ce0e061c03069c,0x43db339904f61df0,0x7030e69834e69e67,0x14c1c0e04a6330eb,0xe94129e94a752704,0xa63345e959098253,0x7687a529d49cf61c,0xf359eda67b699ec1,0x67b69825306129d4,0x9c12994c05e0c296,0xb5d24ca01a54b583,0x8e91c6b48a49946b,0x48d79695239548a6,0x4d7434ca58f78d65,0x30dfa471ad226b95,0x9ecd7b30dba671ac,0xa61af3d9ef1adda1,0xe35a44472b3dd73c,0xf75cf3dd73cf75cf] := by decide +kernel
theorem a2 : Q 16 [0x20917c104d,0x22b82c88cd25837b,0x3476090c104ddd38,0xebcd04d741676644,0xf34960c268ec184d,0x4d04d7412239a32,0x7aab8b1c184dd983,0xeceedf867d9826b,0xba0f21fecc86e6a2,0xe975cfc33ecc1d4d,0xc3b9a4bd9835cdaf,0x3ecc0fe692cd25ec,0xd166ecc47833476e,0xe0cdd9ecc86994ca,0x65328d699ccba8b4,0x8b213ccbb4348b21,0x349949205911e852,0x3a948a490e9f2d2a,0x472a914b6ccba2bf,0x52e654acd75c9d83,0x691dca441b41841b,0x41876747642fdb62,0x139bb334a6c11188,0xefdf99db61cf8381,0x25e6417732e907c1,0x11e67604105d598b,0xff420bb9905dd4bb,0x76fc33820bb838e0,0xbb882e0857f326a2,0xcd259bb33466681d,0xcd1de65921a65329,0x94ca35a641676640,0xf4ce65d45a4cb240,0x74921ff82b329166,0xb1f997536924397c,0xb4a91caa452db32e,0x8abd2b994ab2257e,0x1ecca47069d220a2,0xc1067820b7048699,0x43f743ef43e7492d,0xd3ac8b48e35a4532,0x993decd339a6ed0d,0x226b95e0594c7be9,0x164268d68d68066b,0xc3774367d294ea4e,0x9135caf2a5385a44,0xd72b4b1ef1aca62a,0x748e35a44d72b3d9,0xef34d23816913da2,0xcf6d33d819cf6d31,0xeb8f3c78e6b1df9a,0xc76e3af1d38e7dc6,0x3e3794fd1cbe13c,0xd66b1c78e1ca6e33,0x5caca637f35cacd6,0x6b298d3ca631f17b,0x8a7cd72b29fa6b95,0x893f17e2270ef94d,0xc66b9594c28e6b95,0x847dc60ff06382bc,0xbe00ff76776d8dc,0xbb990497a50477a,0x5db61bb82cba0c3a,0x1069d0ec0820bb99,0x5d598a5f4a0bba5,0x76d67b041770dbc1,0x69e94105e94d199a,0x4b3466692c185db5,0xe1188f060d2ea6f0,0x8c47aa6532932924,0xad0a4752914ca65,0x1ad3399751691642,0x7997686916426924,0x367059774291d4a4,0x52db32e8a3d23994,0x8b2133decd348e05,0xa441298308253061] := by decide +kernel
theorem a3 : Q 24 [0x4,0x1c4104d2b39b5e70,0x6d34760d268268cc,0x1a838209a7b2af9a,0x3304a668ec1a4d04,0xd198253341346609,0x4cd1df6effe0d268,0xcfb655704d198253,0x3dd79c1299ec167b,0x59a7b34667bcfb9,0xa3319953cd199a3b,0x19e0cd1988f079f7,0xb4a8e53a8394fca6,0xf877297da527d6d0,0x9947ed2994c66517,0x2878cca633b594c2,0x633298cca6332994,0x1c676b27fea9ca61,0x31993dc9de4e729e,0x1dca64df26b933f3,0xef2b19d73c67a931,0xc664c719e8d32ca4,0x902b4291d4a45248,0x7df9695239548a65,0x32846897f9d4ce95,0xdb5a45985e55d4da,0x459ed7a5b665d177,0xa4732916427c3d99,0x48eaf3a441cfb830,0x8392f0614ca651ad,0xfdc119a6742ea2d,0x22c84f52ed0d22c8,0x4d32ca4902b423bd,0x8fa4752916486994,0xca11a1f3e7533a57,0x6d69164279575369,0x1642696d99745ce9,0x1cca4590993b3291,0xd7b4883683083683,0xb2c92dc95e3c7c5,0x97516c84dd253b21,0x365911919c8becba,0x8b217a2d9c2fbbab,0x3777203dddc46cbb,0x6ba33f1878b7d909,0xbbab213133ddbc47,0xf6ba8bd6be17f32e,0x177675c5178d99f1,0x4be36674ca6508d,0x320ecd33997493e9,0x1642799768691642,0x6932996520568523,0xa948a490eff2d2a4,0x72a914b6ccba3374,0x8e6522c84ecafb32,0x91c16f4883507061,0x6660c2908d246b3,0x59ab12d238769149,0x235a11a644743cb4,0xa91caa4524234ce0,0x708c562d748e11a4,0x447bb3d839a691c0,0xb48e74129e95db5a,0x45985e55d4da4598,0x59a8b34966823cd2,0x5a65125c7ee3c74c,0xa6491e487d991fd3,0x3916ea2d2203cde2,0x3b94c8de91675488,0xce8d691acd645759,0x16427b17a476a911,0xffdf9d24876f9695,0x239548a586af865e,0x307167a476a9112f,0xddbc46e1ef0f3e45,0xa47059d221274584,0x1c1be0bf043805f5] := by decide +kernel
theorem a4 : Q 32 [0x838,0x823304dce69b7cd3,0x6b8309a09a230693,0x4660b208cc1199a7,0xb3679a4b06134134,0x460d233c19ae82c9,0xbdb0466692fb7787,0x4a6333638348ccd,0x77b74cf04a633d2b,0x9ece6094cd3d9a23,0x3d82cd199ef53466,0x332cb9a3334464bb,0x59a3b19e0cd199a3,0x31993dcd74469b34,0x663bd1d79f135f9a,0xdcd5f557353e2733,0x4fe3db34bf6f55d9,0xfb668f343f6ce63,0x3bdff6c67db1999f,0xfb64319eb557398c,0xcc7fdbaf3f6ccefd,0xb2ffd79f5ed977cb,0x1e587ed9cfb7787e,0xd99bfb7af6c9de55,0x7273f6e99fdb333a,0xaad63d555532faa1,0x3a4cae64f6406caa,0xaaaa84d509d20b32,0x3b20b6555426ac2e,0x954a663f55954a66,0x375426cc2e866b05,0xb30b05c2d929937d,0x2317a492313a019a,0xe11aa71ad10d248,0xd68968d781c23549,0xaf078d68169225a3,0x59bdb0708d538d68,0x168d68d67b058cf1,0xad02cd19a35e1192,0xed68766bc1e359a3,0x3c6b11a6d02c77a3,0x3900523900573c2,0x34b0ab9e11005201,0x6002c2211412a111,0x482f06290034c02c,0xf75e708161a60160,0xbacf846909a0588f,0x61105cac02c02cf,0x60b19a058699eeb9,0xe7bae79eeb9e7bae,0x7d34d91e9a47661f,0x30b8ecc1f488ed11,0xa6e909d348ec1660,0x71dd2230588d3748,0x4f075ef1dd23ba61,0x6332ffd2234dd213,0x5c2e9859ac16332,0xb78ee9a93c2c469b,0x1997dc107104134b,0xde6de3c1b4d04d11,0x8349a33066608269,0xecbce68cc1299a09,0xa230693466094cd0,0x4d1982533467db2e,0xf82688c1a4d19825,0x33dde3c1299a7b34,0x467b059a333de4bc,0xd1d8cf4668cc4783,0x346668cc665d7dc3,0xda5cf29d77cb8e5b,0xf2dbdbcbf2d7da13,0x19d77ca65319969c,0xb3e33298ced65309,0x8cca633298ccb2e5,0x8f2c394c676b29c2,0xc665319d73c676b2,0xbf95dc6656fdc38c,0xe86332638cc98e73] := by decide +kernel
theorem a5 : Q 40 [0x76000582c0ec2,0x2821d84400016076,0x291de0c2211412a1,0x1000ec5211149a6b,0x7095108058a5043b,0xd3088ef7629a616,0x8460a69511a6c434,0xd49cd2e381da1d9a,0x53f1483e3f274714,0x8a41efeb5f59f08d,0x2133db9ebc728f4e,0x23c1846a8f6f700f,0x3e016002c160f1e1,0x147670b5088001cd,0xc2211412a1100220,0xe0e6df35784a8d2b,0x839832b82cc9e823,0xf9acc2e352f796f,0xc1cd6a56729bd349,0xe5e9a47678f11dec,0x47597a4274d23baf,0x39cbc77bba42759f,0xd4788e911d23ba47,0x7bba4f0e6d7353d2,0x23a477bbaab9dfeb,0x3e777313d73c4660,0xf8d88cb5fb3d1d21,0x30988ebce52f4846,0x3b3b7a491d9d08d4,0x2094c77846a94923,0x93a25a8703846a91,0x1e0f08d529225a64,0xd34fac2354e11aa5,0x1cd326d2f08d1d7f,0x8d6a696dd08f08d,0xd2d7a1d88f078466,0x947f08c478343b1d,0x9d5c522916d38314,0x8058e45a3bc18469,0x9ab4478308d2130,0x560002f61104a63,0xb56844000e3e1108,0xa095088011003071,0xc9500317b003042b,0x453dc1b41b41b41b,0x4523915e71c8000a,0xf3845040b088a452,0x160bacf846909a3,0x5805a0588f061105,0xf29c02c02c720b08,0x82ce61105defd1ac,0x2d2a6b2184417bf,0xf00220167b34784a,0x869805805a08161a,0x67b2d3805a059eca,0x2e74fe4e8e0b39f8,0x2ce6f557397f2733,0x939c7cd7eaef8ae0,0xb0582ce60bcb79ac,0x166b38b82fd0582c,0x172b059bfcd9e687,0x59ae160bdf382ce,0x60b3239ac166b303,0x82fd2f3967c16733,0x5fa55f287aaad63d,0x5387aa13555a4e0e,0xc80d955509aa1355,0x5a4166ff65565505,0xcad58594e166f737,0x7aa1366d4e9ba552,0x99b1d566d4eac2cd,0x60b66160b64a6507] := by decide +kernel
theorem a6 : Q 48 [0x1c801108b70a8,0x5422bc2250ec06c0,0x880582cc6150a80,0x8f68766bbff86984,0x4221505c2c2a002c,0xf68a708762100b05,0xa27c2a884c02c02d,0x195a699ef14e816c,0xc2c12c17a33d82cd,0x68166bbe78259ec6,0x61a6900d246b4897,0x4b2daae767fd2a92,0x35a359acc69658d6,0x53ccfa05e652a8d6,0x8d691ed11eb1ad02,0xf328168d66bcc7a3,0x5e29a35a059ae567,0xb46b40b35e0f1ad0,0x2f1ad02c0e400884,0x438542a2aae1043b,0x1b00220160b3185,0x4170b0a80821d9ae,0xffe1a611088542a0,0x2cf687f08762100,0xb05dd7c02c02d195,0xa358059eca60167b,0x43b840b35e0d02c3,0x4e186ccf0c24b437,0xa19c97bb84264b42,0xfc23bb618496d342,0xb92f77787d4fc213,0x25c23b6992e125ee,0xe10992e1a938cd09,0xf0b4ee0f2b69cae1,0xa9382da633a192f4,0x63342392c041f800,0x16106e00a554d854,0x1c905e0360005805,0x82cc600a417830aa,0xc8166b4138698058,0x5802905e0c2a08c,0xf205869805805a35,0x9af468d79529c2d1,0xac02cf6102c34c12,0x9b4e17877bda07da,0x681769a03f661b40,0x3dacfffc870de6cf,0xee0369b4da6d33f7,0xb4da6d3b59f9f54e,0xd39582cd6d369b4d,0xa6d3b59f7f54ed30,0x994cfae6b69b4c17,0x43a182e866b9582e,0xb3ed3d1ecda74d23,0xb7d9d1c77647a426,0x23a447647a4274d2,0x3b3cf8ecf2f484c4,0x676f1588ec8f484c,0x7748ef774d63f135,0xfd2234dd35d7e7a7,0x4d63cc5fc88ec8fc,0xeb8973c7764711d9,0x1f12a38a45207629,0x148eeb3e11a42609,0xf3c52a911e0c2348,0x4c0a4534802908a0,0xa9088001cfc22114,0x12a1100221504dce,0x12a251330aa0a915,0x6f06bbe295483507] := by decide +kernel
theorem a7 : Q 56 [0x390aa70a8011,0xa9f0105480d8542,0xa004402c16630105,0x49af061a6016ac2c,0x220b959ec16a9754,0x785502cd7a895509,0x8442207749ed4ce1,0x522500b05a61c229,0xa60167b00b40b108,0x2ea4e8161a7b2a1f,0x14f29ff4394eea6f,0xc0e059ca82ee01e2,0x9e29e8714ca66307,0x381672a538582e8,0xce99f8d7a129e8f4,0x253d182333da99f2,0xa5305d19d33f3253,0xa19ed2fe7b69824b,0xc5305925daf2a538,0x59ed1ce7b0593d82,0xca70b3dea7b1982e,0x825305d6536094e9,0xa93a97d4aea4f29c,0xd48ea3f51ba8bd4,0x4f68cd43ea17d6d2,0x194f465331a83cc6,0xa074ff8cca63329a,0x7dc674cf4f790ca7,0xaa6dd2ee95f818ce,0xf0e53318cef0e534,0xf3a37d1ae8a719a7,0x7d3ae88fd50fe84f,0x19d33c667d719d33,0xc669cf0390002c27,0x1c555c0a42a82d40,0x6c000b00b05a6fc0,0x14854170b4102cd7,0x9ef0d300b00b0016,0x290a9ed36e102c34,0xc02c1694f46b00b3,0xda33c2059aeb3e1a,0x6993da6bc34c17a3,0x40b0d3a9bf29a705,0xda1ec0f75fe417bb,0xa9ba67d32f734c7f,0x20b0582c160bdd82,0xe1775f319ac166bd,0xb782c160b4c382f7,0x60b09a5fd2ee0b35,0x82f6fe8c7059af31,0xe0b959aed78a7318,0x2e572b3582c0e400,0x96f0a844259c0415,0x203600542a1100b0,0x598c041526bc1869,0x85402c221100f695,0xf0a9129ed2ae1540,0xb35d67c02c1694f4,0x6b00b3d805a05884,0x1752740b0d34928e,0x928524fd2076652b,0x9d5ca4a146b35a4d,0xd2db329535c2f1ac,0xa74cf40b50a85204,0x67b3295c6b40b46b,0x46bca94e167b5994,0xb35c2f1ad02c175,0xa70b40b40b05a4bf,0x40e4a49cf74ff3dc,0xd23e917d039290f,0x2799e90725547fea,0x490cf67b3db4cf66,0x347b98cf67b3d9ec,0xf6c9ed53d8cd1de4,0x33dea7b699eda67b,0x3d9ed1ce8df46b9e,0xcf6c9ec167b199ec,0xa67b467edfd18e7b,0x699eda67bc539ed9,0x69dacf60b3198cf6,0xb359eef1e7b19a1,0xdd08e7b199ef667b,0x199af067b45fb30b] := by decide +kernel
theorem a8 : Q 64 [0x150a8542a1,0x5561611542796be1,0x54ab3a84550980a8,0x110a8555412a110,0x221554c60209565,0x3611088440ca2f09,0x5088e42280615242,0xe4429501b496aeb4,0xf5a3a4a54b3f59ba,0xcbd2cad3846affd5,0x10d252a31ab5cc69,0x6d994aac9d63f846,0xabf21ad54aa54815,0x13acca5708d52932,0xea504978c79986d6,0x9558bac3d21eb241,0xd02f6a8760ba09fd,0xf08d94da583d3527,0xa8542aac2c2a255,0x6161556b1e016154,0xab30b08ab9b01500,0x4a15032b4a542200,0x942aa98c0412acd5,0x7c22251281ad4950,0x88b980de842a492a,0xf62d4ae01a4ca952,0x565b5a652caff495,0x9426925532c98d2c,0xb32eaadd2b994ab2,0xaf74aa5520542eb3,0x295cca55263d2b87,0x6994ab2aef47fada,0xa1decffa05e6520b,0xf32094d5555ceaaa,0xac2d556fd55d556b,0xaacfaae6d55416a9,0xad5661743bfbab0b,0x5617482ca6a0f559,0x85ab2b05a6fc1663,0x35a4dd585a3dc166,0xbf41685766160b3f,0x781480111480290a,0xa0a912801114d263,0xad282a4477ef128,0x442200a42a0a81c2,0xa44a0161114a3bb0,0xad26344b149ec205,0x825a671ad52ca6c4,0xaacad521a6150a80,0xa80110a808254221,0x50a855585845509e,0x5678552acd67c22a,0x84c0088555318569,0x412ace0c22110881,0x93fe12a1100b08a6,0x9854f6102c42950d,0x36596686cab1f73e,0xcaafd97556ecd63d,0xd6555ece0d94d88c,0xd6334f7b2ed0d94d,0xbac9af6de6b8594e,0xffecd0d985d0cc68,0xef3594f33e6bbffb,0xa6b76866b413ba33] := by decide +kernel
theorem a9 : Q 72 [0x534d91e9a4,0x76c271db07e911da,0x234dd213a691d82d,0x82e3ba4465311a6e,0x9098ee91dd30b19b,0x3e911a6e909e0eb,0xde0ba6166bae788f,0x60b958cf07431d8,0xef478319975f0615,0x540088540412a110,0x221554c60209565,0x36110a85422a84c2,0xaab01c52154c8552,0xaca6c22acac22110,0x3297c254222a6e11,0x5085740e1551c429,0x518770a85422ac2c,0x2aa98c02c2a97fe1,0x54ab2bf708ab9b0a,0xaa00442a025a784a,0x8442a1508aa130aa,0xa631485532154ab2,0x9b08aba844220652,0xb84a844721150854,0x90b910a545ed5555,0xaa7ab13573c4f955,0x7deab2be75efaf5d,0x5d5555509aab8f5c,0x3aab575a3aaca6d5,0xc87aa1354274f2a8,0x7527aaca6d509f29,0xa7e736947aa7ab13,0x493f203d79b33b3a,0xa0fd03e150a84550,0x98455098aab8572f,0x3c2a956536115426,0x2a155422150104a,0x8440088555318082,0x5594d84422110329,0xfc254222d0e11508,0x569fe14cc4295081,0x70a85555738542a1,0x5aabaf1c2b977e15,0x4ab29b0150a80aab,0xb012cdc25422aca,0xc00a855556f80825,0x59218442a1503291,0xc25422138e12ce92,0x7e1548f85a8437a5,0x4203d509aabb731c,0x4d509aa135d7ae9e,0xebeb9f5426b9781a,0xb58f66169b5555c7,0xab0b556feaacfd65,0xeab30b5616aab4aa,0xcaacab1d5a553ea7,0x751faacaa91745ba,0x25d10e8676506e02,0xe1c00885bf855541,0xec10c0088af3d55,0xcc600a42b5575bba,0x877b9fcf78c3b84,0x42200a42dbd4dea3,0x70876211557b03dd,0x7c222947762aaf55,0x75b3a818c53e81c2,0x2bd56bc12eaae85f,0x4907d079ad0ef3ff,0x59f18a75656b51b3] := by decide +kernel
theorem a10 : Q 80 [0x123ae492c,0x46467bc82491188c,0x81b90488c9649096,0x77c81b0de6e4a4db,0x1181b0dc27984921,0xb21a8c17a82d060b,0x67382cc60b2bb843,0xd1608388209acdf3,0x4134136f1e0da68c,0xc1998209a7b66b9a,0x9a09a3304a668cc,0x1299a09a09a33edb,0x33c13466094cd198,0x2533dde3c134f668,0xccf6cc73db2fc129,0x9a23119a3319807c,0xd198cf0792fb596e,0x5399b2bd94f5e7b5,0x93f68cf59984ca65,0x319b25d91e33298c,0xca6334d94c263329,0x8cca633643b1fd8e,0xe5319a6ca7527af3,0xd71ca633ae7b1be1,0x653a938cc67a3c18,0xcc1cf5c719e0f072,0x475c92319e4464bd,0xc045924911904924,0x464623c9206e0043,0x4316308308b70c2,0x7073083837e48649,0x24446924627c9242,0x34909724941b9c97,0x392317e162b8a9f8,0xa411da8c777cf1dd,0xf5d15fd671db07c7,0x77cfd9835e475c92,0x44623189f00b240d,0xc46404c9110de6e2,0x3206c961fc81b88c,0x81b04921be7d7982,0xfd05b6c166305b05,0xc167307f831c1056,0x66b11cd1182c9b73,0x4d04d04d2587e68,0x8c164d04d04d0712,0x586e0b248369a49a,0x49b8e269b890d47d,0xbb1a29e07db607f6,0xce7db07bf6d0723a,0xe492231197380592,0x40dc46221bcdc809,0x92231190364b0de4,0x81b94121b81b81b8,0x4263926f64f3086a,0x305d8c1757705a27,0xc16c2f059cc1de8b] := by decide +kernel
theorem a11 : Q 88 [0x14800,0xb00036dc0412a1,0x1a4260000aec2544,0xa26601095173a6de,0xe08a446a311ea234,0x1a41e06232d7ecd1,0x623d70bcb144d892,0x667812402ac25124,0x914924924904ab09,0x44925abe21224043,0x519ef53dea7b419e,0xcc67b2d39ed167b6,0x4bb75c56e7925b25,0xb8fcb15b7e2d3fdb,0x6e2a24924b6bc924,0x925525124924925b,0x3ed876ab924aa486,0xc9693924924aa486,0xc90df3ebcfdf7d6d,0xa3dcc65e72cf847d,0xc6cd7647ec2bd6e8,0xd82da7070381dadd,0x6824b67c1c0eb41c,0xe3ad071d6838e96,0xd266781241241061,0xa4106db6bae43518,0xcf519dd9d1cf0319,0x965c668b19b21c10,0x5666b65cd04d6c78,0x22b34135760b2692,0xd8734137106d341c,0x4d7416495d826e24,0xcccd24d7496779b8,0xe269b89ae9b890d4,0x7dbb1a37e07db2c7,0xf6c22fdb41f6d8ff,0x3315b5fdaeed6f5d,0x8af16b3d3dc578b5,0x7daaf8db8dad4fc6,0xd5db47edc5a8f8b4,0x1f1c6c8f8e2d3f21,0xdc7f5a97a35e065d,0xf2c3eb517667b1de,0xb62b4dc9ad92d2f2,0x6b7c3169df331492,0x4925a4e493332492,0x492492492666bb68,0xf924921b2492490d,0x80c926bbf7b2490d,0xccf364351de3ec77,0x8f41a33d18f78f68,0xbecd1778fae38b85,0x6878989244d8925a,0xe2124ccf0249248,0xc1241a4021a8cf7,0x633da0cf6cff3d98,0xcf657f3da2cf6cc7] := by decide +kernel
theorem a12 : Q 96 [0xa78c292a9024,0x2245264651071384,0x94a9f82728f6b907,0x9c1f8c74b39e0e3e,0xd52f1a6524d2a9ac,0xb24ca01a403cb2c8,0x6480ee6e1f4c924,0xe659c89999389019,0xd4653d4a6e07299,0x8ebce732986fca68,0x3451c4ba28a28d59,0xd1713a28a28a39b9,0x515514510d86c06e,0x1f44361b01a333bd,0x90d470bd61683859,0x8eb3f5c70dba2d55,0x5c2eaaaaabb355c1,0xeab29b5486aaaaab,0xba556556536acad,0x554160b29b81d565,0x36a84e175ef0582c,0xa70bd1aaacaea4fb,0x3d9b30b05e8e175e,0xf29a4be17b026b73,0xc1c0e069c8ec0b79,0xc1c08ef034e441c0,0xe0456b36bfe055d2,0x8ad37c08a0aa2bac,0x1869c6a5fae35f14,0x1a49ea9f8973f145,0xe2cb7049244241c0,0xda2038135aee2122,0x381c0156601c06a,0x8cda979a833dc0cd,0xd4d2e39a8b3595f9,0xbfe2b73f66fbc8e6,0x78115bde0cce0a8b,0x79c92496ef88dc71,0x1b4ed976b788d2f2,0x44687b3de02190c8,0x7fbd6c7aa0d23e91,0x72f796fc24e8b66f,0xb29c103b6efe0908,0x5b7f81c0da8026b6,0x3c1c870ea7e0f2f0,0x881041a5034e0593,0x5466d8cd41a43e06,0x696dcd459ba9ac9f] := by decide +kernel
theorem a13 : Q 104 [0x91d,0x724757c924124924,0xdc81b1240dc9212,0xea784ba7e080974b,0x90d460bd41757705,0xe33c1694f05ba3c3,0x9f8e7a69b23d348e,0xdd0ee7f1dd223b44,0x783a4274d23b05b9,0xdc77488c16234dd2,0x131dd23ba466e6fa,0x4469ba6a4e0bc67c,0x2e93582c17987c18,0xcc77831de8f0623c,0x18ce86000e4f0324,0xa845909800019d49,0x5088006752542202,0x4550425442c84ddd,0x5d21ba834a3d53cc,0x5fd37516eb91c00e,0x4f0007338c800304,0xac02047082010228,0x86886ac6aaee927e,0x8e79169c7e001000,0x39104201a2000397,0xe0020841412b0395,0xd28d58d20d40d189,0xd6a6a2d38dc07278,0x1925422000900,0x6b5254220729154,0x909501be737ebccd,0x7e9aeaee6b49b9ac,0xe653719adc5ecb2e,0x4705b20b71fb8df9,0x7597537c84c160b0,0x582dc5e0b059ad93,0x5a6e99f7f70584c1,0x60b0582dda67b26b,0x4d82c260b059acd7,0x2ba19ac35fa31982,0xcd783d1d7bc17bb7,0x6170b92231191191,0x49222884e23248bc,0x7222884e23248bc7,0x222ebc4bc46448aa,0x28aaeaa90d541aae,0x175627cf4f5af85f] := by decide +kernel
theorem a14 : Q 112 [0x547c5a6b934df,0x25f0fc384547877b,0x17862924924bdfc9,0x449449249249249a,0x69ef6472512497bb,0x93732490d928924b,0xa5c901924dec379b,0x26126bbf7b2486a3,0xd9d8f541a6bcc7b3,0x7b7ecce7b30ffd51,0xf97b382e660b7afd,0x6beb3fcbd5ef7757,0x4df39b0582c160b7,0xa782c166b059ad37,0x99fbfb82e560b058,0x2c16f4779fbcdc16,0x6b4d82c260b05ba3,0xe566b059af070bbc,0x7b45c166bacfeb3f,0x674305dc1e4965b5,0xc9206de4f2222491,0x188ca1391dff2091,0x192c926777c88c86,0xe76f790c9453118e,0xaf82692d2a3a75a5,0x74ea96f81d265f0,0xfba2e48eb924b9c8,0x8c9738f2f9248f27,0x9209248ef7924773,0xbb3e48240430431a,0x841874384b3832b8,0x7bd1723c7e48f179,0x6def23c3d18f0792,0x3ae06e40d86e4839,0x92492092484bb7e1,0x30981ba73d39c174,0xe705ea0b4182dcfe,0xb327879d1723ae4,0x8eff88c8ef790492,0x231181b8244606e4,0x90976bc25d8f1181,0xb0d8e613037ebcc1,0x7e82db60b73b82cc,0x60b323877dc7b0af,0x3bbf320bb9ddbe0e,0x703b339904976b8,0x381c0eb41b7175fe,0x641775a4ba9c0649,0x20920da0da083690,0xd4633d466e6f4afc,0xc6663f19875c668,0x3d857b02ecf07039,0x260d391d8125d8e0,0xe074a0ab91070381,0xb7175fe055d292e9,0xfc0921b079243608,0x30da0da0c3684c86,0xa319d8c66834abc0,0xc6663719a2c66eb7] := by decide +kernel
theorem a15 : Q 120 [0x491d7249,0x567901f924924124,0x88c91f8f234bc3e1,0xc10c7ec58c20c271,0xc1cc3d7c46e8b88c,0x451c4bc46231188c,0x46acf6f788a66232,0x2311911911960807,0xc924464124913efe,0x481b12b71521aa43,0x56a5eaa0d54cfd51,0xce622f4589017000,0x100f90001ffe200d,0x80186200270c299c,0xdc30958200e946ac,0x6906932e8e69eaf8,0x6745ad6475c924b9,0xc92c444924124903,0x7258892faf90361b,0x109693c0a92f7ff5,0xe60bf416db05a6fc,0x167305bd3c44ee34,0x51c4ba28a28d59d1,0x7ffa28a28a39b0da,0x3ca28a3286c06fa7,0x44361be519986f04,0xea385e09e17aff85,0x98eb3e7310fa2e47,0x5c7fbc9249049249,0x37206c49036486d,0xfdefe79249612fdf,0x82025eee435182ec,0x60b3982ef4e0b4c3,0x82de8e217458a4d2,0xecaf9084924e4480,0xc424364924924bf7,0xf12ea25984928424,0x99988486f1232a49,0x2fd721a8cf7633dd,0xd9cf697f3d9ccf6f,0x3f3d883cf7ad4c57,0xe792fc761dcc525d,0xa9befd86292fb724,0x97d792492e9203b9,0xbe9c924925f3e4ba,0x9c064924924aed76,0xd1f24925f2e4ba4d,0xcc97497c790d4755,0x7b1a6dd2ef55739d,0x55de6f557103ea83] := by decide +kernel
theorem a16 : Q 128 [0x44fe26,0xf12f01c49e23f117,0x887a4ed883c3fe1e,0xf680ed01c25df5ee,0xd7b407680db0ed57,0x61fdb06f81ffaf3f,0x7d50798cd0e7317b,0x8a7fd6deceec6e05,0xdcc8381db43bc165,0xd07039d24105dd0e,0x707038dc4d04d741,0x7708c17708d66a35,0x9d8d40f03ed9cd66,0x43598a5d66834ca6,0x5265205659201a67,0x32ec37d339d4ca50,0xd7059772c9927659,0x36838165db8fbba,0xbbaa7fe0633bdfba,0x28f7761ecb30cf11,0xc31e17ecbacbb55f,0x64460384bbacbacb,0xe7ed7406e80f16a7,0xe2ee355f21a8e99f,0xaa7de0667f39d33c,0x50f4cfd5285ba654,0x2bd2853c27d65806,0x9328060384ba403c,0xb2c8064dcc9b73a8,0x64939d5806e92d4,0x727120321a8ca7a9,0x4e11e534f399dce6,0x5313f94f0fe082b3,0x3610e6c1fc164d83,0xb82c9a09a09a4c1b,0xcd1182c9ae82c9a0,0x9a0e24c19c1b497c,0xb8369a49a49b8e2d,0x3f371371c6c8e6e2,0x6e2e90d47dbb1a77,0xe07db82ff6ccdfdb,0x13bf6ed2ecb30571,0x1c13e08ecbacbac8,0x8c0703f759759759,0xaafc0ded7406e80f,0x1817e24351d33f54,0xebc0e04e73a6789b,0xe99f69792475c75c,0x92c45d7897124925,0x59e49622202f2491,0xd725888afcf91d68,0x882b4de0545a6bf3,0x52fad7e35f941f29,0xa7e7a7cbd9c47e8b] := by decide +kernel
theorem a17 : Q 136 [0x8fbc7b,0xe25eb365d65d6619,0xe238dbc6bd9762ee,0xcbacbf3c56ef8dd8,0x5bacdafeb3756705,0x7d75d486a4faa79a,0xffa630f16fea8348,0x46806033565908d2,0x1a11a644755fcb2,0xc8464839659d06dc,0xea673a9935aee6e3,0x4462b518af529c0c,0x57a9adce62b16b8a,0xd069951e78abc4be,0x3bf1d7b9c73d33a3,0x8eec6fd24f3aa15e,0x946dd00c071a75a2,0xdeb5a92893e59650,0xc77e3bb9ddbf9650,0xa76cbb5bd88fa10f,0x4f2190c8643d755,0x23a8fcd5e731838b,0x3f541820c6bcd8d3,0x82c88cd04d04db0b,0xc47cd04d74166e71,0x9f34134185fb0ee6,0x9aed85e32f738c7,0x9b533613e6aecdb9,0x9a6c1dcd5d9a2335,0xd3630faa8eaafaa8,0xde07557353d55f5a,0xab8b1f541a653280,0x699ccbb17f4ce753,0x2932902c88f2c928,0x8be5964c8bb2c811,0x5838165d21ba4376,0xa5ea2f81e2737457,0xeea0f67477177da2,0xde6eccd20e776887,0x8381c0bb99762ce0,0xe7586082ee05dd15,0xf071ad8f34d5d9b8,0x826ba0ba0bab351a,0xcf5513c0cd3e7359,0x8bfd67aacd06994c,0xb30cf42350af06e6,0x99cea6526508d02b,0x3ab32ea5107cb2c9,0x97dbecb205ace0e0,0x597486e90ddd543f,0x334b9cdd15bbbaa,0x65455d453d451d2b,0xbacb226e699cea0,0x1e7500d24c07a1de,0xa1afad403d6a0192,0x4e5912d5f2712032,0x1a8ca7a94f52998c,0xd1e73298a9ca7577] := by decide +kernel
theorem a18 : Q 144 [0x2653294,0x8bc15965522c84d3,0x2994815876b2a914,0x234ce770ad22c8bb,0x2caa441158395061,0x6426eeae90ddbb3a,0xa1ea9f8f4dd19fbb,0xaa65328469906e69,0x9cea652652056595,0x49489f2cb26697b2,0xc818d838165d21bb,0xd3777553fc0cdce7,0x37466eeea92917a4,0xca4cab2bc95d2cca,0x1958914900d25865,0x6248448a5a41f112,0x2245b4e224710f10,0xf6baecf94ee6df39,0xe197ed4104148404,0x190fe40b220309a0,0x9a0e35dc0c93e036,0x57d2470647e20208,0x80c20a19504191b9,0xaa337536ecea6f81,0x9a6d73753464e6ea,0x948bd00d489d290f,0xacb2a91403403256,0x5954880f36806807,0xad2640e9101924e5,0x954892d9f272a486,0xc079bf5e653f4a77,0xc72998cd9e73298c,0x7ca7eec2bd217cc8,0x320f070381d99cc8,0x24c81c1c0e075a48,0xf5a0db8b4ff324b,0xf7f0248248368368,0x2a83690d4633b18c,0xf82ea67818ccd8e3,0x318b8ced2e996520,0x56592514fcb2c994,0x2351ffcea673a99c,0xea66a7b2c8199838,0x165d51bbabbaa97e,0x75e739ba2ef7506,0x806a2ae0e299cea6,0x73a994cb2902b0ed,0x64846a28f9d4ce75,0x339d4c8bb2c81158,0x38165dd5d21bbaa9,0x5e0789cdd173ba83] := by decide +kernel
theorem a19 : Q 152 [0x911922,0x3119119049223114,0x7371188c88891188,0xc922873c81b928e6,0x232581584c5546ae,0xaad5dd5957aa6305,0x9cc6de8b49949205,0x659548a494a7c159,0x239548a5b665d86f,0xacaa449d96552208,0x28836830baa376c6,0xeec3d59f0319defd,0xd45bb2a791188c46,0x492412228e6e2324,0x44370488c46228c4,0x54a7e23248a1af24,0x1098aa8d5c13ab82,0x7575fea98c177bf1,0xb3a2e4965c8fc92c,0x9297911122311942,0x724928f90488c962,0x32a0f21928a62324,0x9a42f23fde09a4b4,0xa8e9d69d6941aa9e,0x749c3c6be8b923a,0xe4a83c88c9255be6,0x92494bc920924925,0xf26f92483e48086,0x862c62f4e2f4e15,0x3e0e0e35745c8eb9,0x28f88c9248244623,0x240dc1223036486e,0x4ff26788c9219499,0x3c81b8213037ebc,0xc17e82f1fe0bc7f8,0x2cc60b37f8d3dc7b,0xaf60650e0e061c9,0x3069c8ec09327f07,0x30e94157220e05d,0xc0db8b4ff4a0b38d,0x57f4a4bfbf03c921,0xb07924360da0c368,0x36830da1321a8c67,0x6319de9d52f03199,0xbdc6634719c9de59,0x723f2cb0c9be1969,0x49cb2c21b933c32d,0x32c32c36b96d69fc,0xa1b7f3cbc86ed86b,0xae4351e0f5c1de9d,0x51f03c19bbe4be8b] := by decide +kernel
theorem a20 : Q 160 [0x4,0x932f92488a22492e,0x724b11b9cc9c4924,0x92c98fc87e23f25c,0xe4965cee73171397,0x189e1b6f93e7d79d,0x55fdf5b755731d55,0xce5f557f475ee388,0xc46231188c454c3e,0x2322324911444924,0x12491445e4820b15,0x21aa4357d55b6a98,0xf9398e9dc604c1e5,0xff2f700097780919,0x400324a8465cf2df,0xd10f095088192,0x5422dbf09b6e037e,0xbcfdf7d6dab5cc67,0x27398e7dc7efb118,0x8c451cdc46231181,0xb88c88c924891964,0x914924493122828a,0xa90d5e6babeaadb5,0x4c671f3980f8df23,0xae4925ce49622249,0x110d892481b92c44,0x987fc90370371110,0x96d7c0a932d7f5e6,0xbf416db0598c167,0x305cb3c71ee388c4,0x6446492412231152,0xc788c9110d89248a,0x1ef241098abcd5f5,0x5f556daa6305e5bc,0x70ee30257e000064,0x950880024406001a,0xd4950880922b9089,0x212a037ebccd7e9a,0xeaee6b319ace6537,0x19ae56f24b249249,0x62224924a2492496,0x23a1df2492c44426,0x55734bce9f696dd,0x263059ce9f46eee3] := by decide +kernel
theorem a21 : Q 168 [0x9119249049241223,0x1188c464b110ac46,0x491453e48272e2af,0x357d57d55b6a98eb,0xce731f7b8e22884e,0x228cd1e231188a31,0x181b8889bfc46228,0xc464924136f91188,0xc75c443311924514,0x792082c5755486ae,0xaaa0d531f2731f3a,0x2c09377024dbc480,0x1904ac088000090,0x4ac08e1041128d6a,0xb5483463473c8b5a,0xc451924464124904,0x88c46231192c442b,0x11924513f9208dd7,0x8abcd5f55f556daa,0x633a79cc7aee388c,0x46221bcdc454d9e2,0x31146492412ff911,0x88c75c444afe2324,0x8a26f241058afaa9,0xd5f556daa63e4e6,0x3cf71a28bae6be8c,0xd5d1451451997a33,0x797ba28a32bae45,0xf12f45d6eb727a2d,0xcf75fbefa43f5b6a,0xe7899d1fa63c771c,0x46231188cb9c454d,0x3e23223114649049,0x2412491489e48216,0xe2beabeabeabeaa6,0x339f9cc77ee388c4,0x519a3c462311b9cc,0xfe22a66f1188c462,0x32228c825df24904,0x9245127923bdc46e,0x3c5486a90d5f556d,0xaaadf39b9cc76ee3] := by decide +kernel
theorem a22 : Q 176 [0x13c79bbcb,0xdc013bf194a0012e,0xf0124275e001a2de,0x12a00e724a86ef84,0x2a1f50fa87dc5ea1,0xf8c759bacbcece73,0x213d8bea1f50f029,0x8676e0013af01230,0x8004b9c0480033a1,0x2a110324a84410a9,0x1088d4623d446835,0x93d53c47d3751623,0xd5144268a28a30a3,0x4a28a28a32df851a,0x51451965662ce886,0xe5e51b614da8d37a,0xa6d06b1faa7e0fa6,0x41f45813a7004e7c,0x88012e702044018,0x40272e321825444a,0x35aa41a9c7a58ba3,0x9e45ad6446488c46,0x232412488c45196f,0xc88c824462322322,0x8afc88d59edef114,0xcc464952b3971551,0xabaaa835670eaac3,0xcebe7320ba2e2311,0x92446448c88a2138,0x8c46232188c92489,0x1864913224536575,0x5486a90d541ab54f,0x15f4d9c2fc911924,0x9223249249223208,0x8c9221229b2a8b57,0x38eaeaaa0d5ecf94,0xfadeceb1188c4437,0x9b88a66231188c92,0x4826ef2231188c46,0x4b110ac46491455e,0x4820b15d5521abaa,0xa8354c7c9cc7ee8b] := by decide +kernel
theorem a23 : Q 184 [0x92592c464b2,0x490488c4649263f2,0x91192c864ba85f1,0x1924b3493e4ab7c1,0x3496951d3ad3ad3a,0xadbe0749e1c88e8b,0x9284f249623218f1,0x7904922311b9cc9e,0x432a0f7398bc8244,0x64b2192c92478cbc,0x973ab3dbde4b93a0,0xfc465ceacf250e5f,0x973e5c62f90d4755,0x7d7541d55e82f557,0x5b3d55cefe43f45c,0xb2d03e596178bc32,0xd36e796586a0f407,0x865a6586586591fc,0x63e5ab3dbde59ffd,0xce670b15e9cea3ac,0xfebaa0e7ef3efacf,0x9ddc86e8b4994920,0x5648ea52292530fc,0xb2472a914b6ccbb1,0x7f5954893b247529,0x1041441b4185d51b,0xb637506b5f818cce,0x6ea2dd9f38004c1c,0x48522903b13cf03,0xb10a461000ce84a8,0x440c92a11042a442,0x23d447c2711a0d6a,0xf54f11f4dd4588f5,0x9249bbc924b2190c,0x1dc9b7c25c840ee4,0x2a11dc864900ee21,0x208808a0ef38e3bd,0x476835a7c0c76731,0xdec7c47c278611dc,0xf7e5ee4b849708ee,0x925c23b8bbc223a6,0x2f0bbe311ce9c76,0x4b1192f5d7541ad1,0xea9e76fe990bd17a,0xdb5c013070009eb8,0xc8013cf000022020,0x4708041110d671d6,0xa906967e8e7916b5] := by decide +kernel
theorem a24 : Q 192 [0x11188a3487,0x88c45513e2322311,0x91146413bf92488c,0x8889248a3af24a3f,0x89477a37aa435486,0xaeaaa0d55d3d19ce,0x648745a28d0dd145,0x146ace8cf5d14514,0x5199fca8dbdd5451,0x465ab7c95e39e8d5,0x9ee76f7733a333bd,0x90d4759fd7541af1,0xd73f59f3991fd169,0x2a2fa4a8af44f512,0x2925a0d39f8a0891,0x5a38e23c1e08def9,0x887887ac7907972e,0x7b739e45ea23a4ca,0x4902b24752914929,0x9be59239548b2134,0xb6ccbb1bf59548c0,0x7de5f923b9488208,0x3330617546ed8dd4,0x1aefe067af39ba8b,0x7687f1188a334792,0x231190488c462356,0x7a1bc45331188c88,0xa3209e7c92451b79,0x23ac46f3c5755486,0xa90d541aab8f3cff,0x4c8ce8b924997c82,0x486425c88a207724,0x924b250635f2559e,0x496509e1a07880c8,0x4520d23bd477c1f1,0xda0d70f54f1d9e5c,0x77a917d1724997c9,0x2559e03249241248,0x8c91a79248f17800,0x218c9b8d420c2dfc,0x1e3c6a45745a2884,0xd145146146945145,0x14664f0a34a28a32,0xcacc67d10dcbca36,0xc29b51a6f54da0d6,0xef54fc1ea3c89e8b] := by decide +kernel
theorem a25 : Q 200 [0x223119,0x1192232412231147,0x371188cab3c44331,0x192231190492451f,0xf923ac4e5c5546ad,0xa7d5d55abbaac07a,0xf39cc97e8b029000,0x124552110009bf8,0x922ca5423484c00,0x33a12a110324a844,0x10a91088d4623b18,0x8d06bff8188ce6ea,0x2c474bf92228c824,0x92231188c8077248,0x8c46451f79209259,0x2856220c5736ea90,0xd541ab54f5696e3b,0xe992dd171188c45d,0x789788a66231188c,0x4518eb888a57c464,0x92413df9248a3df2,0x410d8aeaaeaa90d5,0x41ab137df4c95e8b,0xa578091640000,0x44b48aa4973b7088,0x67425422064950,0x8821522111f3dc46,0x4311a0d7df54f11f,0x4dd4588e94e93299,0x4902b24752914929,0xa7e5965522c84d2d,0xb3a91ccbb55f48d9,0x5f665655220ccc10,0x690617546eeaedd9,0xd79f033e79cdd24f,0xbbac9118a4462311,0xa4fd21e22a8bf118,0x8c88a3209e3c9245,0x1e7923c7c46ffc57,0xd5486a90d56daabb,0x73e3f4c92ee39252,0x7e4911a2bc924924,0x12492232491df923,0xc3e48f176fbc6f7d,0x25c10c7ec58c20c2,0xebc1efc523c91e8b] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 208 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x2595,0xe5e59653af942709,0xd39cfc32d2039659,0x427284e1699cbc32,0xd2d394272b73c32c,0x3294ce3e5299c3ca,0x13699bfcac16d329,0xc2dce4351c07eb01,0xe8380f3771d781c0,0x7897827a2d964dbc,0x16c82cd9cd7f9759,0x35a6d90982c160b0,0x59ab82c166b64d69,0xb0584e86f5e0b058,0x2c16eb47b26b4d82,0xc260b059ae574319,0x82cd69b05e8e86f5,0xe4351c43d8e21dcd,0xc73e0624e7388745,0xc439a7a289a3a28a,0x21347368a2f1e899,0xfa28a2884d195a28,0xcae545545109cade,0xbd109a28b4da66b3,0x3745a72b8c732f44,0x26d3699ae574378f,0x78f21a8df9f57e74,0x1bf3993bf398c47c,0xe608f43f5df698f9,0x4e6662e61ef4f698,0x3db29e5ff684ca65,0x31997b9778cca633,0x298cd3653098cca6,0x33298ccb9cb7cb5c,0xa6334d94db9de9cb,0x3ca63378f19a6cb1,0xcafc67a3c190d47a,0xd8f5418e3c0c43c4,0x1c0bd1656e55f0c3,0x4f0c24b2a725eee,0x10992ca7e11ddb0c,0x24b6994b92f77084,0xc9708eca64b8497b,0xb947c5f84264b85b,0x9c6651f0b4ca1e10,0x9b4e16e705bc78cf,0x478321a8e75ec73a,0xe831bf81ceb93fce,0xb9cc09c07c9dc9bc,0x99df9c97df9e064a,0xe49e48e47e46e45e,0x44fac2c86fcefcef,0xcf1eefce6321f319,0xb907c67bf3c67c5,0xf90390df9f57e78f,0x77e78f780f1ff1f7,0x1ef7e78cf8bf7e78,0xf71e71df1d7818e7,0xc0df9cc638e37e36,0xfa8d78d3c67ea33e,0x32fa9f8318f80f18,0x717f177a6f16fc19,0xcc59c57e77f575f2,0x1c07c07ceb8ab8a7,0xceb9ce03e5fe77e0,0x3e77c8701facebc0,0x7cebe43c078a389f,0x89bc07cefc5fc07e,0xbd379ce03c4bc49,0xc47e77c45fa1f510,0xf1079d739cefea1f,0xe1ee1de1ce1bf19e,0x1ae19e18e17e16e1,0x5e8ba1d0fc43ea14,0xe438cf8cf9df09f0,0x9708f087887d1f8c,0xf8f78878bf8cf8f7,0x9df8cf88707f8870,0x7706f0678cf8f788,0x7d633e3dc17e4bc1,0x5c13e21d1608f43e,0x7e06f19fa817a2c,0x9c07c05c03c01f5] := by decide +kernel
theorem a1 : Q 8 [0x1109a2b,0xe8abfa2aee8a28a,0x346e8ab7a2884d10,0x9b4e31d10982e868,0xcad195a32b47372b,0x9541d14ef56168ca,0xd1465699ad11d169,0xb4c16897bb4c86a3,0x7e7d5f9f57e77377,0xe7318ab9cc27d16a,0xceabeaaf2b54f95a,0xa3a9fa9ba97a93ca,0xe56a3ea2ea1f2b95,0xcadb9d35d27d0fe5,0x67ce72e6af2b2ef2,0x97f5e7efbeb6c87c,0xc629e7309771cb2d,0xae596594972c36b9,0x4263b9659659541e,0x109dae9865961861,0xb5ca13750de569c3,0xdae54ff05ca3325,0xd29b11e0e6bd4735,0xf639af4190bc0e75,0xce735e4308f45a21,0x344268a213451451,0x851a514426884d19,0x5a213653dd109a28,0xa28a77c213b5d28a,0x28cb2b285e8b4e50,0x5a25385371be9bd5,0x37aa6f33c83e0701,0xf2fe10f9bf2caf2f,0x2a73ca139658537e,0x196901ca1394272c,0xb0b4d35e196995a7,0x2b95b9ca6dce99e9,0x8f284e1961b5daca,0x692f2b4cf5e505b4,0xca70b7390d4701f6,0x380f96780f9671ff,0x81c078a383fa2d96,0x52fd9a1b296e234a,0xf4a765d65d4db213,0x6686cd0c466b49f7,0x597597536c84e86f,0x5e23a5f6686eb479,0x4d25d909d0cf3ca6,0xe9add4d9ae56332e,0x719ba9b19e8e86f5,0xe4351c43eb10f24e,0x3ef0313f39c4383b,0xc43ea91e90e8fe8e,0xe8de8ce8be8aee3e,0xd1e89f4be88e87e8,0x6e85ed1f4368fa1a,0x139e39c7b4799bb4,0x7a0f96f96b947b47,0xa0ba0790d47aea3d,0xf0313739837833ea,0x837270da03b4db1d,0xa67ff05f18e1b69d,0xadc9cfdcfbef6d36,0x9b4da67ced369b4e,0xd6d395c639ef82da,0x6d369b4da67aed3b,0x5b4c2679e78ed369,0x9bfcac16d37a72cf,0x6982d37b33bf21a8,0xe9bec7aa0c79c77e,0x9bce74de76e0ae8b] := by decide +kernel
theorem a2 : Q 16 [0x26,0x1366f66755782709,0xb2f84c2613ddb0fb,0xb84d77d73d65f76,0x13b5bcba5fa3f84d,0x1de5cdbcd1cc7e0,0x9f5d7521ea832677,0xf18fe986fa2d109,0xa2134776884e18c7,0x4426cb2ba2134510,0x9a21309a28c28d28,0xa28a28aa7ca8aa8a,0x28cb2b296e8b63ca,0xca3338536434d90d,0x37aa6f525f818c39,0xcc35d168a3bb4514,0x6572b25a23b45145,0x146568eed109eede,0xbe5455451451dda2,0x1396111a3ba2d384,0x168cb6b85b9d54da,0x30b31725c33a8e19,0xf586741bf3c0e19f,0x517f39867a2d109a,0x2c9eb0eaae884d10,0x9b23b1fc63b1ba21,0x362f62747368a2c3,0xe8cad146572b60f4,0x571d6fd145145154,0x79515514519537d2,0xbd1bd13ff3a739f3,0x6744c3ca9c864321,0x90f5d754192b9278,0xbb9cc31d170c2c2f,0xc24b60f8427bb1d,0xdee1849746ea7e4b,0x84976b842718ec0e,0x3b8497092e125dae,0x15ff4a7467860be3,0x1e125dae99d7de31,0xd7bcd7de3de9c965,0x3e3b2ffd9e0f551d,0x37ebaa0c91e074de,0x2df4dfa85fa2d109,0xa2134426884d195a,0x2136579d109a2884,0xd145146109eee945,0x1451454de5455451,0x46595945f94372f2,0x8db0a6c869b21a6d,0xbbd368323f81e0ce,0x616e8ba695df5d75,0xcfa691dae3adf8ee,0x96563ed74d23b56f,0x52f1dd22364469ba,0x426b6eb5e3ba4774,0xba8af488d37484cf,0xbe974cfc469b5a75,0x9f3071d88cbfc77a,0x3d547aebaa0c8de0,0x62ce730af45ebaa2,0x1344268ba784debd,0x109a32b47376e8d1,0x9a28acba28a28de,0xd16563ed68a28a2a,0x4f2a2aa28a3280d9,0x71f56f603651b6da,0x190c8643a1eb4341,0x917c0c57ce743a1f] := by decide +kernel
theorem a3 : R 24 2 (p [0x1,0x10984d1451461469,0x451451455fe54554,0x5109a21347768b3f,0xcb6b4426aa6d185a,0x28cb2b291e8b93ca,0xca35df0a6d469bd5,0x37aa6d064ef03d4f,0x39877a2d109a2134,0x6568ac3c3a344274,0xb3ba213442613451,0x451851a575d14426,0x884d1dda2aef2dad,0x109aa9b44268a32c,0xaca43a21b95946d8,0x537aa6c869bd5368,0x326f81e0ce61ce8b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 26 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0xcf0c70bf3470b,0x70af0a709f09708f,0x873473476d707f0,0x7706f06730f3476d,0x734776f05f05704f,0x34704703f03702f0,0x2701f21a8f5d7541,0x80bc0c03ce600e8b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17242012787963546176 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127599__k13

open PEqualNP.Outside.V_meta_127599__k13 in
theorem PEqualNP.Outside.V_meta_127599__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17242012787963546176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17242012787963546176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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

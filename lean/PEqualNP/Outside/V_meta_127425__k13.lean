import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127425__k13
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
def target : Nat := 18446613011357469647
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
    have cert : Matrix.binateCliqueM (rootState 8 u).words 58 (rootState 8 u).bin = true := by
      change Matrix.binateCliqueM roots 58 8 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [4, 6, 14]) run (by decide +kernel)
    have two : successiveDrops target 0 [4, 6, 14] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], (N (N (N (L 0xb) (L 0x25) (L 0xeb) (L 0x1ae2820) Z Z Z Z) (N (L 0xe18400) (L 0xe1c504) (L 0xd2ca00) (L 0x4f) Z Z Z Z) (N (L 0x93) (L 0x153) (L 0x323) (L 0x575c60) Z Z Z Z) (N (L 0x1b) (L 0x1474c20) (L 0x1ae8a08) (L 0xe1a4d0) Z Z Z Z) (N (L 0x213) (L 0x383) (L 0xe18504) (L 0x1a6d70c) Z Z Z Z) (N (L 0xd75440) (L 0x5b) (L 0x1c75440) (L 0x4d) Z Z Z Z) (N (L 0xcb) (L 0x97) (L 0x1a49418) (L 0x575544) Z Z Z Z) (N (L 0x49) (L 0x12b) (L 0x8d) (L 0x1a6c50c) Z Z Z Z)) (N (N (L 0x13) (L 0x3b) (L 0x2a3) (L 0x1ce0c20) Z Z Z Z) (N (L 0x183) (L 0x1aeaa88) (L 0x14c0400) (L 0xf3) Z Z Z Z) (N (L 0x8b) (L 0x4020c0) (L 0x160a820) (L 0x5c5544) Z Z Z Z) (N (L 0x143) (L 0x15) (L 0x2a88400) (L 0x156cc20) Z Z Z Z) (N (L 0x123) (L 0xd75544) (L 0x1408a20) (L 0x1a6d71c) Z Z Z Z) (N (L 0x292ca08) (L 0x147) (L 0x2a18400) (L 0x59) Z Z Z Z) (N (L 0x6b) (L 0xc20a0c) (L 0x1e7d618) (L 0xa8a040) Z Z Z Z) (N (L 0x73) (L 0x1a41418) (L 0xa1) (L 0x1e7d70c) Z Z Z Z)) (N (N (L 0x43) (L 0xe3cd24) (L 0x4c1440) (L 0x20c1464) Z Z Z Z) (N (L 0xc3) (L 0xa08400) (L 0x1c7450c) (L 0x111) Z Z Z Z) (N (L 0x10b) (L 0x187) (L 0x1a7) (L 0xa18440) Z Z Z Z) (N (L 0x1574c20) (L 0x1eeaa88) (L 0xd) (L 0x1574408) Z Z Z Z) (N (L 0x107) (L 0x1418400) (L 0x1608400) (L 0x1aeaa98) Z Z Z Z) (N (L 0x283) (L 0x1649a60) (L 0x51) (L 0x8f) Z Z Z Z) (N (L 0x1c3) (L 0xb3) (L 0x1ee8e18) (L 0xd6d544) Z Z Z Z) (N (L 0x1a3) (L 0x2924d74) (L 0x475c60) (L 0x2104574) Z Z Z Z)) (N (N (L 0x23) (L 0x89) (L 0x171c500) (L 0x24d9648) Z Z Z Z) (N (L 0x53) (L 0x2a8a0c0) (L 0x2000418) (L 0x16b) Z Z Z Z) (N (L 0xa3) (L 0x163) (L 0xa0a040) (L 0xa2cd24) Z Z Z Z) (N (L 0xc20a08) (L 0xf) (L 0xc5) (L 0x15c4504) Z Z Z Z) (N (L 0x2a8a000) (L 0x1c74504) (L 0x1608a00) (L 0x282ca08) Z Z Z Z) (N (L 0x1608a20) (L 0x2e9a4d0) (L 0x293) (L 0x95) Z Z Z Z) (N (L 0x193) (L 0x117) (L 0x24d1464) (L 0xd6da60) Z Z Z Z) (N (L 0xab) (L 0x91) (L 0xa18d24) (L 0x24c1440) Z Z Z Z)) (N (N (L 0x83) (L 0xc7) (L 0x1d3) (L 0x29aea08) Z Z Z Z) (N (L 0x63) (L 0xe18d24) (L 0x31) (L 0x1c7) Z Z Z Z) (N (L 0x1618400) (L 0x402088) (L 0xa0c504) (L 0xa8a000) Z Z Z Z) (N (L 0x27) (L 0x29) (L 0x343) (L 0x160a000) Z Z Z Z) (N (L 0xd2ca08) (L 0xe19648) (L 0x1608c20) (L 0x28e1a40) Z Z Z Z) (N (L 0x223) (L 0x171c400) (L 0xe18424) (L 0xc1) Z Z Z Z) (N (L 0xa18400) (L 0x14c2088) (L 0x2a8a020) (L 0xdc1440) Z Z Z Z) (N (L 0x1c60a08) (L 0xa08440) (L 0xa228c0) (L 0x2820a08) Z Z Z Z)) (N (N (L 0x103) (L 0xa0a000) (L 0x1574d24) (L 0x2a9a4d0) Z Z Z Z) (N (L 0x2b) (L 0x14b) (L 0x37) (L 0x1cb) Z Z Z Z) (N (L 0x303) (L 0x1c75544) (L 0x1418c20) (L 0xae9a48) Z Z Z Z) (N (L 0x47) (L 0x419648) (L 0xa0e104) (L 0x1618504) Z Z Z Z) (N (L 0x87) (L 0x57) (L 0x1618420) (L 0x2e99608) Z Z Z Z) (N (L 0x403) (L 0x1e7d71c) (L 0xe184c0) (L 0x133) Z Z Z Z) (N (L 0x20c1440) (L 0x1618c20) (L 0x2f) (L 0x1574400) Z Z Z Z) (N (L 0x1474d24) (L 0x151c504) (L 0xce1c60) (L 0x2e99618) Z Z Z Z)) (N (N (L 0x7) (L 0x1c61a48) (L 0x29aea88) (L 0x2ae9a48) Z Z Z Z) (N (L 0x33) (L 0x1575c60) (L 0x109) (L 0x4c9648) Z Z Z Z) (N (L 0x113) (L 0x1efae98) (L 0x1475c60) (L 0xae9a60) Z Z Z Z) (N (L 0x171c504) (L 0xd3ce18) (L 0xa1c504) (L 0x1a00418) Z Z Z Z) (N (L 0x24d1440) (L 0x67) (L 0x1718400) (L 0x1f) Z Z Z Z) (N (L 0x243) (L 0x65) (L 0xe3c504) (L 0x1e3) Z Z Z Z) (N (L 0x18b) (L 0x1649a20) (L 0x35) (L 0x1574504) Z Z Z Z) (N (L 0x45) (L 0x85) (L 0xd2ca18) Z Z Z Z Z)) (N (N (L 0x203) (L 0xe3) (L 0x400a08) (L 0x19) Z Z Z Z) (N (L 0x4b) (L 0x1c74d24) (L 0x2c3) (L 0x575440) Z Z Z Z) (N (L 0x1a49618) (L 0xe18440) (L 0x1a41474) (L 0xc22a88) Z Z Z Z) (N (L 0x17) (L 0xe19440) (L 0xd24a00) (L 0x1a61c74) Z Z Z Z) (N (L 0xd3) (L 0xa7) (L 0x1c74400) (L 0x2d) Z Z Z Z) (N (L 0x20b) (L 0x313) (L 0x14c0408) (L 0x4c1464) Z Z Z Z) (N (L 0xd75c60) (L 0x127) (L 0x69) (L 0x16dae98) Z Z Z Z) (N (L 0x207) (L 0xc9) (L 0x170c504) Z Z Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xaa00aa00aa00aa00) (L 0xffff0000ffff3333) (L 0xfffffffff0f03030) (L 0xff00000fff) Z Z Z Z) (N (L 0xff00ff00ff00ff) (L 0xfffffffffcfcfcfc) (L 0xcccccccccc00cc00) (L 0xabafabafabafabaf) Z Z Z Z) (N (L 0x33333333) (L 0xcccccc00cccccc00) (L 0xffffff00ff00ff00) (L 0xff33ff33f333f333) Z Z Z Z) (N (L 0xffffffff) (L 0xfffffffff000f000) (L 0xcc000000cc) (L 0xffffff33f0f0f030) Z Z Z Z) (N (L 0xcccccccccfcfcfcf) (L 0xfcfcfcfcf0f0f0f0) (L 0xaa00bbffaa00bbff) Z Z Z Z Z) (N (L 0xf000f000f000f000) (L 0xffccffccffccffcc) (L 0xff003300f0003000) Z Z Z Z Z) (N (L 0xcc00cc00cc00cc) (L 0xaa00aaffaa00aaff) (L 0xffff0033ffff0033) Z Z Z Z Z) (N (L 0x33ff030f33ff) (L 0xffff0000cccc0000) (L 0xffffffff0f0f0f0f) Z Z Z Z Z)) (N (N (L 0xfffffffff0f0f0f0) (L 0x3030303) (L 0xffffffffffffcc00) (L 0xf000f030f030f) Z Z Z Z) (N (L 0xffff3333f0f03030) (L 0x30f33ff030f33ff) (L 0xeeaaeeaaeeaaeeaa) (L 0xcccccccc88888888) Z Z Z Z) (N (L 0xaaffaaffaaffaaff) (L 0xff00ff00ff33ff33) (L 0xffffff00ffffff0f) (L 0xff33ff33ff3fff3f) Z Z Z Z) (N (L 0xff000000ff) (L 0xffffffffff000000) (L 0xff0f0f0fff) Z Z Z Z Z) (N (L 0x333300003333) (L 0xff003300ff003300) (L 0xaa22aa22aa22aa22) Z Z Z Z Z) (N (L 0xf0f03030f0f03030) (L 0xffffaaaaaaaaaaaa) (L 0xff00ff00ff0fff0f) Z Z Z Z Z) (N (L 0x303030303030303) (L 0xaaaaaa00aaaaaa00) (L 0xffff00ff000000ff) Z Z Z Z Z) (N (L 0xff000000ff0000) (L 0xffff3333ffff0000) (L 0xffffffffc0c0c0c0) Z Z Z Z Z)) (N (N (L 0xcc00cc00cc00cc00) (L 0x3333333300000000) (L 0x1133113311331133) (L 0x3f003f003f003f) Z Z Z Z) (N (L 0xf0f0f0f) (L 0xcc88cc88cc88cc88) (L 0xeecceecceecceecc) (L 0xfcfcfcfcfcf0fcf0) Z Z Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xfff0fff0fff0fff0) (L 0xffffff33ff00ff00) (L 0xffc0ffc0ffc0ffc0) Z Z Z Z) (N (L 0xffffccccffffcccc) (L 0xff00ff00) (L 0x3300ff003300ff) Z Z Z Z Z) (N (L 0x30f030f030f030f) (L 0xff00ff0000000000) (L 0xcc00cc00ff33ff33) Z Z Z Z Z) (N (L 0xffffcc00fcf0cc00) (L 0xffffffff00ff0000) (L 0xff33ff3300000000) Z Z Z Z Z) (N (L 0xffff0000ff000000) (L 0xccc0cc00ccc0cc00) (L 0xffff0303ffff0303) Z Z Z Z Z) (N (L 0xff00ff00cc00cc00) (L 0xffff3333ffff3f3f) (L 0xffffffffcccc0000) Z Z Z Z Z)) (N (N (L 0x3333333333333333) (L 0x5555555555555555) (L 0xa800a800a800a800) (L 0x3030303030f030f) Z Z Z Z) (N (L 0xffff0000ffff) (L 0xccccccccc0c0c0c0) (L 0xf0f0f0f000000000) (L 0xff00ff00aa00aa00) Z Z Z Z) (N (L 0x33ff33ff33ff33ff) (L 0xffff3333ffff3030) (L 0x3333) (L 0xfff0fff0fcf0fcf0) Z Z Z Z) (N (L 0xcccc0000cccc) (L 0xf00ff000f00ff) (L 0x333f33ff333f33ff) Z Z Z Z Z) (N (L 0xffffcc00ffffcc00) (L 0xfff0fff0f0f0f0f0) (L 0xcc00cccccc00cccc) Z Z Z Z Z) (N (L 0xfcfcfcfcfcfcfcfc) (L 0xf0f0f0f0) (L 0xff33ff33f030f030) Z Z Z Z Z) (N (L 0xfc00fc00fc00fc00) (L 0xcccc0000cccc0c0c) (L 0xffff030fffff030f) Z Z Z Z Z) (N (L 0xfff0ff00fff0ff00) (L 0xffffbbbbaaaaaaaa) (L 0xfffffffffc00fc00) Z Z Z Z Z)) (N (N (L 0xffff3333ffff3333) (L 0xf3f3f3f3f0f0f0f0) (L 0xaa0faaffaa0faaff) (L 0x333f333f333f333f) Z Z Z Z) (N (L 0xff33ff33ff33ff33) (L 0xee00ee00ee00ee00) (L 0xffaaffaaff00ff00) (L 0xff0fff0fff0fff0f) Z Z Z Z) (N (L 0xfcf0fcf0fcf0fcf0) (L 0xffffff00fff0ff00) (L 0x33ff) (L 0xfff33333fff33333) Z Z Z Z) (N (L 0xffff0000ffff0f0f) (L 0xaaaaaaffaaaaaaff) (L 0xa8a0a8a0a8a0a8a0) Z Z Z Z Z) (N (L 0xffffaa00aa00aa00) (L 0xffffffff00ff00ff) (L 0xcccccc00ccc0cc00) Z Z Z Z Z) (N (L 0xffffaa00ffffaa00) (L 0xff000f00ff) (L 0xff33ff33ff30ff30) Z Z Z Z Z) (N (L 0xfcf0cc00fcf0cc00) (L 0xf3f33333f3f33333) (L 0xffff3333fcf03030) Z Z Z Z Z) (N (L 0xffffbb33aa00aa00) (L 0xffffcc00cc00cc00) (L 0xfffffffffff0fff0) Z Z Z Z Z)) (N (N (L 0xffffffffffff0000) (L 0xff00ff00f000f000) (L 0xaaaaaaaa00000000) (L 0xaa00aa00a800a800) Z Z Z Z) (N (L 0xffff000000000000) (L 0xff00ff33ff00ff33) (L 0xffff000033330000) (L 0xff330000ff330000) Z Z Z Z) (N (L 0xff000000ff000000) (L 0x55ff55ff55ff55ff) (L 0x3f3f3f3f) (L 0xffff333333333333) Z Z Z Z) (N (L 0xffff333300000000) (L 0xc0c0c0c0c0c0c0c0) (L 0xaa00aa22aa00aa22) Z Z Z Z Z) (N (L 0x3333333330303030) (L 0xffffffffaaaaaaaa) (L 0xccccccccccc0ccc0) Z Z Z Z Z) (N (L 0xffff) (L 0xf000f000f000f) (L 0xffccff00ffccff00) Z Z Z Z Z) (N (L 0xffffffffcc00cc00) (L 0xff00ff00fc00fc00) (L 0xffffff33fff0ff30) Z Z Z Z Z) (N (L 0xfffffffff0f00000) (L 0xffffff0000000000) (L 0xffffffffffffcccc) Z Z Z Z Z)) (N (N (L 0xffff0000f0f00000) (L 0xffff3333f3f33333) (L 0xab03ab03ab03ab03) (L 0xaa00aa00ab03ab03) Z Z Z Z) (N (L 0xffffff00ffffff00) (L 0x30f030f) (L 0xffff0000aaaa0000) (L 0xff333333ff333333) Z Z Z Z) (N (L 0xf0f00000f0f00000) (L 0xffffccccfcfccccc) (L 0xcccccccc) (L 0xffffccccff00cc00) Z Z Z Z) (N (L 0xffff0000aa000000) (L 0xcccccccc00000000) (L 0xaa00aaffaa0faaff) Z Z Z Z Z) (N (L 0xaaaaaaaaaa00aa00) (L 0x33003300330033) (L 0xcccccccccccc0000) Z Z Z Z Z) (N (L 0xffff0000) (L 0x333333ff333333ff) (L 0xfff3fff3f0f0f0f0) Z Z Z Z Z) (N (L 0x33ff000033ff) (L 0xff00ff00ff000000) (L 0xffffff33ffffff33) Z Z Z Z Z) (N (L 0xcccc0f0fcfcf) (L 0xffffff00f0f0f000) (L 0xf000f) Z Z Z Z Z)) (N (N (L 0xffffffffcccccccc) (L 0xfffff3f3f0f0f0f0) (L 0xccc0ccc0ccc0ccc0) (L 0xab0fbbffab0fbbff) Z Z Z Z) (N (L 0xffffffffaa00aa00) (L 0xbb33bb33bb33bb33) (L 0xfffff0f0f0f0f0f0) (L 0xff33ff3333333333) Z Z Z Z) (N (L 0xffffffff0000ffff) (L 0xffffffff33333333) (L 0xff00ffff) (L 0xffffff00fffff000) Z Z Z Z) (N (L 0xffffffffff00ff00) (L 0xeeeeeeeeeeeeeeee) (L 0xaa00bb33aa00bb33) Z Z Z Z Z) (N (L 0xcccc0000cccc0000) (L 0x333333333f3f3f3f) (L 0xfcf00000fcf00000) Z Z Z Z Z) (N (L 0xff00ffffff00ffff) (L 0x5500550055005500) (L 0xffff0000f3f30303) Z Z Z Z Z) (N (L 0xfffffffffcf0fcf0) (L 0xfff00000fff00000) (L 0xfffffff0f0f0f0f0) Z Z Z Z Z) (N (L 0xffaaffaaffaaffaa) (L 0xffffffff000000ff) (L 0xff000000f0) Z Z Z Z Z)))
def p9u3d0 := pageBank E 12 1 9 (L 0x1fb)
def p9u3d1 := pageBank E 11 16 16 (L (p [0xdfb05db11fb1ffb,0x7fb03f333fa32fa,0x19fa197a13fa13ba,0x27da09fa09ea89f2]))
def p9u3d2 := pageBank E 10 99 25 (N (L (p [0x809,0xfc86027a81013956,0x9ea1e04f505027,0xa80813c43409ea08,0x9f480027e43113e,0x40889d21044f90f2,0x27c81913e400e1f2])) (L (p [0xb9,0xed0f09f68184fb40,0x427d22609ec9304e,0x643013f40809da10,0x4f5002c7e80017f,0x40c09ea0204f9000,0x6fe82067f21019f9])) (L (p [0x1e09,0xdd001d7e81827740,0x413b20031fd00097,0xc84833f21813ba04,0x9cd0804eeb28277,0x42475ba1231dd120,0x4ec8304fb42027da])) (L (p [0x1e0c,0xbd03067e80833e40,0x61fa001cfd02065,0x684032f460197a06,0xcbd01065c98032f,0x430397a0c09fd020,0x4f684027f400cbfa])) (L (p [0x619,0xfd010cfc8016ff40,0xd9da0097fd0f0cb,0xe8c8bdf40c32fa02,0x1979192dbe8c9b1b,0x4652efa0c0cbd020,0x67684033f40031fa])) (L (p [0x40f,0xed800d7e8300ff60,0x807db0015ed800a7,0xe83007e60803d310,0x1f98300ecc015be,0x41832fa04196d080,0xcbe87867f4005ffa])) (L (p [0x1,0x77e8002fb40023fa])) Z)
def p9u3d3 := pageBank E 9 192 34 (N (N (L (p [0x20404e8,0x4004809e10014027,0xa4001809f9000202,0x76400000bf900030,0x27a4000409f10000,0x6fe4103c89d20c0,0x3227c8100c89d200,0x15227480018e1f20,0x2387480020e1f2])) (L (p [0x1001067c,0x8006003f20601066,0xc8000861da000052,0x7a800c007ba00020,0xe768002039ea0003,0xe7a8000439f2041,0x8061684060187a04,0x306568c00c197a0,0x150656810041952])) Z Z Z Z Z Z) (N (L (p [0x504fe,0x4001075f9020404e,0xc4004809f1040f02,0x728101409ca00580,0x2fa8300409e20401,0x2708280409e2040,0xd02728680409a200,0x418fa4301013e90,0x40404f24281013e9])) (L (p [0x150cb6,0x808645ef206010ca,0xc87864b6ba000c05,0xf64003023f900020,0xc368002030fa040f,0x6568300c197a040,0x306768006007fa00,0x1506768005019f90,0xc01065c8100419d2])) Z Z Z Z Z Z) (N (L (p [0x580cbe,0x4001433f9000417f,0xe4181033e902040c,0xfc4003433f900043,0x6764000023f90404,0x6764006009f9060,0x4067a4081019f100,0x30027e4301013f90,0x40404f64401013e9])) (L (p [0x32b6c,0x8103c32da001a0cf,0xe400085eda000817,0xbe8300c32fa04030,0xcb68000c5ffa0c01,0xcbc8100432d2100,0x10cbc800045ff206,0x10cec8003cb7ba0,0x1a0cbe418645efa])) Z Z Z Z Z Z) (N (L (p [0x260918e6,0x4904c13910004177,0xe400080bda000802,0xfa8300c09ea04030,0x2728001407ea0015,0x2728300409f2040,0x102748400409e200,0x500fc8180409a20,0x206f68003403b2])) (L (p [0xf05f6,0x8000835da0003177,0xe8000c17da000011,0xf68001829fa00020,0xa76800045df20001,0x5f48000423f20c0,0x300ecc100c039300,0x10a6c80018adf20,0x22b7480020adf2])) Z Z Z Z Z Z) (L (p [0x1409f6,0x4300427d2100109f,0x48180427920c1304,0xf64404c13d91e130,0x4e64184c13990213,0x4e44004c63d9001,0x209f44304c139910,0x1304e6402e41399c,0xa1304e6498247599])) (L (p [0x90e7e,0x4004819f100000d7,0xe40024179904091d,0x66801ac13ba00300,0x4ee41024639a0c12,0x4ec810481392101,0x204ec8019425b200,0x121d6c8004c5dd90,0x130d764300c27da])) (L (p [0x35fe,0x8300c13ba040304e,0x68000c75ba001504,0xe68300413b204010,0x4e48400413b20002,0x18f68000463b2000,0x6097c8000825d200,0x8097c8102419d91,0x9067e4006013f9])) (L (p [0x1001065c,0x8c00419720601064,0xc810c0195a00a406,0x5a9800c193a040c0,0xe5684030396a060c,0xe5a808303972000,0x9177e4002417d900,0x908fe4103c139a0,0x6507ee8000875da])))
def p9u3d4 := pageBank E 8 160 41 (N (N (L (p [0x8,0x2404e0800a120278,0x40060a013d200105,0x9c900000a14f48,0x21402684000010,0x17b200300c09e900,0x80604e480000501,0xfa400600813e2001,0x409d100000a01f,0x8800601026840000,0x1037b200003403b1])) (L (p [0x345bdc8c021917ac,0x801a0c96d7200006,0x16d9000030117c8,0x1e0c05d64003060,0x2fb200106006da00,0x460cec80041406,0x7640000c053f2000,0x83017d100041811f,0x880041800b480080,0xc005e46018041932])) Z Z Z Z Z Z) (N (L (p [0x1004,0x809c8a0020404e8,0x400609013e200104,0x809d100202404f08,0x5097c4000050,0x139420280409c210,0x340204c100040418,0xf24001020c742202,0x81013c930040809d,0x88020404e04a010,0x20274200304809e1])) (L (p [0x340bec800014177e,0x40000a02fb200180,0x45db2000c020bc90,0xc010a6c8002008,0x532400300cadb200,0x80656c900041a0c,0xb64002018bdb4001,0x45ed20020022f7,0x91806010cac84030,0x865240018045fb2])) Z Z Z Z Z Z) (L (p [0x14,0x219f880020417fc,0x4601020674200680,0x433b100000a6cec8,0x108fc40020c0,0x11b220181019c900,0x600604f488020406,0x74401800813e2300,0x81019a100c00604d,0x480040504f640080,0x2827d260081013b1])) (L (p [0x4048,0x2609c880ca1209e4,0x4012098eb2200000,0x15da000c082ef48,0x40501f28000028,0x57940008105df100,0x80a01e900100500,0xf88c030081344201,0x804098200140601d,0x100040d00e480050,0x1867d20018105fe9])) (L (p [0xd612d9000030096c,0x4003098bbb200305,0x27d900000023ec8,0x21317744c03008,0x4f24000850279130,0xc2609cc98021304,0xe450010982722000,0x84c639100182413e,0x880101209f4406b0,0x98273260904c1391])) (L (p [0x2411f880041804b6,0x40080c025f200102,0x439d90020121cf48,0x41206744008090,0x33e200006025f100,0x241cf88000020d,0x7640091d02f32000,0x2531b900086009c,0xc80123105e640120,0x482f220010487592])) (L (p [0xc00c,0x20c9908060c0e52,0x8015060729420083,0x39524004181cb10,0xc020c0e48800f048,0x2f320000e817d900,0xc120bcc80002304,0xe640010482f22000,0x82423b10000620be,0xc80040118e480000,0x90bbe200004817d1])) (L (p [0x100c,0x20cc900300300ec,0x80010a033620000c,0x17d900006014dc8,0x1c05f64002018,0x739400005439ca00,0x281cf48004010e,0x74800800873c4001,0x80439a21060060c2,0xd083001061490180,0x830e42018041912])))
def p9u3d5 := pageBank E 7 63 47 (N (L (p [0xa0081384,0x8020418e040002,0x80809e4c05008101,0x3810040509013820,0x4050a72403004,0x2804d08020085009,0x8100005008534200,0x5764000080,0xa03e48000101403d,0x100c030081342008,0x601026040001406,0x1d0800010340391])) (L (p [0x6b0904f22,0x1ff640000,0x1403e5000000280,0x3d200601020bb420,0x80a0300e080280c,0x219d0803008105f,0xa100418018119200,0x8300102346018040,0x80cc08180180409a,0x10000005027b2000,0x40509744000200a,0x12f0800000107fc9])) (L (p [0x10e02fa2,0x806010e6080000,0x4281cd0c18018041,0x8128060106072040,0x23105e4400008,0x3012688000406024,0xf10000209073a200,0x10120e784000487,0x40bc88000004931b,0x1000021804b22000,0x2813177600180426,0x2ec8806008502791])) (L (p [0x214176c40000,0x4280bc8802018045,0xe92000180182db20,0x280c05f6000008,0x30146c8000c00416,0xd10001800845e200,0xc020c05e44010600,0x6014900200850199,0x1000180085362000,0x61c05f240000046,0x1ce48000105039c9])) Z Z Z Z)
def p9u3d6 := pageBank E 6 22 47 (N (L (p [0x4010a07302,0x42813176400000,0x63fe4800000047,0xfd10000a01807050,0x6006010220400000,0x1412e8800008107f,0xc100004048ff9002,0x8020404e04000282,0x404e08000002829c,0x9004050085302000,0xa01f240000014,0x1e88020280c0381])) (L (p [0x602,0x80b6c01801804169,0x1002140602f20008,0x30010a2440005038,0xbe4003008701781])) Z Z Z Z Z Z)
def p9u3d7 := pageBank E 5 8 41 (L (p [0xc0,0x4280b4804281c05,0xe00003008ff02102,0x247f800048083fe,0x141ff2000a0,0x8530200500c0381]))
def p9u3d8 := pageBank E 4 1 28 (L 0x8507f80)
def p10u2d0 := pageBank E 12 1 9 (L 0x1fa)
def p10u2d1 := pageBank E 11 27 17 (N (L (p [0x16fd,0x7fe85ff451fa1bf,0xd14fe94ff407fa69,0xfd00fe807e481fa5,0xefd167e983f409f9])) (L (p [0x77e81bf4c7fa20,0xfd467e80bf405da5,0xffd047ea1bf4cdfa])) Z Z Z Z Z Z)
def p10u2d2 := pageBank E 10 179 26 (N (N (L (p [0x58027e45,0x809f90f027e45c09,0xf928027e41409f90,0x2fe4a409f95302,0x7e40c09f903027a4,0x409f901027c5000,0x9f90d027e4001bf9])) (L (p [0x46ee80,0x11ffa00667e80195,0xfa0e0b7e8182dfa0,0x2d7e8082dda080b,0x7e83cfdfa0f077e8,0x181ffa0f31fe8801,0xfba0207fe8081fda])) Z Z Z Z Z Z) (N (L (p [0x2307680,0x9bfa0026ee98003,0xf20e027e41809f96,0x3027e48009f98c02,0x7e40809f90202765,0x7c09f908027e6180,0x9f966027e41087f9])) (L (p [0x2267692,0x405da02073681805,0xda20017680817d90,0x30f6820f3fa081d,0xfe80077fa08073e8,0x1811fa20047e8081,0x1da0808fe40023f9])) Z Z Z Z Z Z) (N (L (p [0x8207e80,0x97fa022f7680175,0xfa0069fe97803f20,0x6167e80093fa0216,0x768b02fda001a7e8,0x69ba5316768b00,0x3f200197e418c1fa])) (L (p [0x63bfe80,0x14ffa00327680067,0xfa0044fe8004ff20,0x6107e8000ffa0003,0xde8008dfa00267e8,0x17f90203f68080,0xf5a022376af405da])) Z Z Z Z Z Z) (N (L (p [0x200fc80,0x803d25f00fc82003,0xf21000fc83c03f21,0x700fc8a003f21b00,0xfc8b403f20300fc8,0xc03b26900fca2c0,0x3f206207e80881da])) (L (p [0x12,0x3ba004876800d5f2])) Z Z Z Z Z Z) (L (p [0xafe85,0x407da000af680115,0xfa0634fe808d3da0,0x33fe41803fa0200,0xf682003fa6600fc8,0x21fa0300ee8380,0x3f20600fc98c03f2])) (L (p [0xe01fe81,0x807fa2001ee80807,0xfa0201f682007fa3,0x601fe8006dfa1601,0xee83c07fa1701fe8,0xa007fa1b01fa8900,0x7fa00127e8a407ba])) (L (p [0x1b077e81,0x837fa200dfe80837,0xda080dfa86c2dfa0,0x117e41853fa0214,0xf6800b3fa0814fe8,0x18a7fa0229f6800f,0x1fa00447e800ddf9])) (L (p [0xf2ffe82,0x1ffa6607fe800a3,0xfa0f397c83c35f90,0xd7e4082fda001f,0x7e8202ffa001e7e8,0x851da08147e8017,0x7fa00577e8017dfa])))
def p10u2d3 := pageBank E 9 426 34 (N (N (L (p [0x1a01026c,0x400381bf9000606f,0xe4003557f9002006,0xee400081bf900020,0x6f6400201bf90000,0x5bfe400342db9000,0xd517c4003453b900,0xd01fa4003403f10,0xd00ee4003403b1])) (L (p [0x226f6,0x800189bba000226e,0x68318003f2046000,0xf48013403b200910,0x26e4024009d9006a,0x27c40001adf90c7,0x7027e4019009d900,0x687e400cc09f90,0x89027a4009c09f1])) (L (p [0x3801f6,0x800902bda000311f,0x6400182bda00001c,0x768003c2bda00155,0x4768005451da001b,0xaf2800553bd2001,0x511f64000047d900,0x6457e8000915da0,0x633fe40008cfd9])) (L (p [0x20ef6,0x400083b590002557,0x64000843d900006a,0x768001877fa00081,0x9fe800204ff20002,0x1df6801e423f9003,0xb08fe4002083f900,0x8297e4003822f90,0x608fe4008023f9])) Z Z Z Z) (N (L (p [0xa01027c,0x4001403f10601027,0x84180409b1060102,0x684014003f10c400,0x27e4110009d90005,0x207e4012c09e90c0,0xd027e4103409d900,0xd21fe4033809f90,0x506fe4000c09e9])) (L (p [0x34426c,0x801e059da00000af,0x6800b0ddd90c2c00,0xfc8012403f2042c0,0xf49605c03d20034,0xec8001865f9000,0x219764005c65d900,0x59fe4014c65d90,0x1197c400189bfa])) (L (p [0x401b01ea,0x8106c07ca361601e,0xa8000c45e9008201,0xfe8109007da00361,0x27e8000c6ff90002,0x1276800006ff90c2,0x901ee810a4079a00,0x5901ee800542fda0,0x11fe4305407da])) (L (p [0x45703d2,0x80009b1da0002537,0x2800097fd9000234,0x7640008edda00023,0xb66801240fda0049,0x3d68000885d9000,0x219f6800084fd200,0x705f64001c17590,0xbd05f64013017d9])) Z Z Z Z) (N (L (p [0xc01027e,0x4100409d90010027,0xe4001403f9060102,0x6a4700409f10c010,0x27c4100409f10401,0x2744400409f1200,0x1027c4081087f11e,0x1027c4b80409f15,0x1027c5680409f1])) (L (p [0x61fe,0x4117803d200ba00f,0xc8000085f9000716,0x768001c595a00490,0xbf6800f859da003c,0x16768001869fa000,0x5e7e8000869da00,0x61a6e802f069ba0,0x21a6680054699a])) (L (p [0xc0201f6,0x90008079a040305f,0x64000c23f9003607,0x3e8705807ba0c160,0x1ee8016807ba0416,0x1e68000c35f9041,0x701f6800f807fa00,0x1afe810a007da3,0x60e01fa8306c07ea])) (L (p [0x6,0x5f6800184ff20057,0x3da80000d1f9000,0xefe400003b7900,0x10fe40008abda0,0x22bf2811540f5a])) Z Z Z Z) (N (L (p [0x6fe,0x4700c09e90c03027,0xa5000c09a9040302,0x7a4100c09c96c030,0x27a4181087e92c03,0x26a4780c09e92e0,0x3027a5200c09e90a,0x3027a4001407e95,0x203026a4a80c09c9])) (L (p [0x2e0300ec,0x9400c03b2360300e,0x89200c03b25a0300,0xec8a80c039204690,0xf480004cff10c8b,0xfc8122c03d2000,0x141fc4010023f900,0x625fe8000897da0,0x5e05f6400012df9])) (L (p [0x2908fe,0x4014c17d9000062f,0xe40018ddf9000237,0x7640000fbfa0c770,0x1ee800cc07ba0003,0x13ec8308007ba000,0x305fe4101c07da04,0x701d681118079a0,0x44c01f28103806da])) Z Z Z Z Z) (N (L (p [0x5317e,0x4001455d900050b7,0xe430a409f9042902,0x764016409f900051,0x4fe401e009f90005,0x29fe4022009e90c0,0x3027e4100c09d910,0x3027a5400c09e90,0x501fe4005409d9])) (L (p [0x1117c,0x410b403d2102d00f,0xc800405bf20c0300,0xfc8100c03d200360,0xfc8780c03b20015,0xf48700c03b20c0,0x300ec8100c03b204,0x300e48400c03b26,0xc0300ec8800c03b2])) (L (p [0x4dfe,0x4000129f9001b357,0xc80001affa041b07,0x368406c1cea0c1b0,0xb5e8106c2dda101b,0xb7a8003845f9000,0x6117e4008045f900,0x211764005845f90,0x277e400009db9])) Z Z Z Z Z) (N (L (p [0x521fe,0x401600bf9002a027,0x6400143df900050f,0x3e400141df900060,0x2fe40014c7f90020,0x2fe4001519f9000,0x202fe400080bd900,0x52ffe400200bf90,0x5437e401980bf9])) (L (p [0x101000bc,0x8103c03d2005100f,0xc8000435f1041700,0xf4800f803f210170,0xfc800f003b20428,0xf4840a003f200b,0xb00fc802f803f236,0xe00fc8306c03f20,0x41b00f48406c03e2])) (L (p [0x20d7e,0x4000835d9005f0d7,0xe4002035f900660d,0x7e4020035f900300,0xd6e4000133f9005d,0xd7c4005c17d9001,0x708fe4000879da00,0x39fe80000b9f90,0x2808fe400095dda])) Z Z Z Z Z) (N (L (p [0x8e027e,0x4705809f90c16027,0xe4016809f9041602,0x76400019ff9400f0,0x26e4103c09d90051,0x27a4105c09d9003,0xe027e400f009f900,0x3afe410a009d90,0x2fe4101409d9])) (L (p [0x920200f4,0x8103802d20c0200f,0x48100417d1006100,0xf4841e403f2103b0,0xec800ec03b2100e,0xbc8302003f2040,0x800f48400423f100,0x108fc4007c03f20,0xc1000bc8104002d2])) (L (p [0x40f0736,0x900081f9a040f05f,0x64003cc3da000f08,0xfe40080a3ba00022,0x8f680000dff9040f,0x3974801f835f9040,0xf0d76401c835f100,0xe0d7e4001835f90,0x630d7e4008035b9])) Z Z Z Z Z) (N (L (p [0xc20027e,0x4001c09f90007025,0xe400004df9040702,0x764101c095904460,0x276400084dd9040e,0x2364300809d9400,0x202764018409d900,0x8d026e4023c09f90,0x7a027e4011409d9])) (L (p [0x58fe,0x4000423f900000ff,0xe8001820fa000208,0x368002020fa0c030,0xee8100c039a0010,0x1ee800004bf200a,0x700fc8019003d200,0x105fc4101c03d20,0x40700d48113003d2])) (L (p [0x208f6,0x4016022f9004108f,0xe4000083f9005208,0xfe40000a5f9040e0,0xb36840382cfa0016,0x8fe402e01fda000,0xf327680000fffa00,0xf05fe40008ffda0,0x40f03d68103cfcda])) Z Z Z Z Z))
def p10u2d4 := pageBank E 8 467 42 (N (N (L (p [0x40d51,0x74400003403b1000,0x40d14e640001641b,0xb900040d01f24001,0x3403d100040d00e,0x640000401bb9001c,0xd00ec400303403b,0x1001aab00ec40010,0x3403b100040d00e4,0x400403403b100200,0xd00ec400680c03a1])) (L (p [0xf40302,0x7a402280c09c9382,0xc03026a460b00c09,0xa900b403026a420b,0xc0989082e03027,0x2401f00c09e90000,0x35027a40001d407e,0x9010403027a42120,0xc09c9006c24027a,0x420280c09c9000a0,0x321fa401500c09c9])) (L (p [0x60108,0xec400f80c03b2182,0x300ac820800c02,0x92082e0300e4801f,0xc03b200003500e,0xc821400c03926c1c,0x300e8860d80c03a,0x208360300e080018,0x445a101040300ec,0x821200c0392006c2,0x400ec80018046fb1])) (L (p [0x1d01,0xfe40000740779000,0x2101fa400000857,0xda00042b03d68001,0xcd1c900043301e,0x6800100c4f92000e,0x305f6400380c175,0x900980305f240010,0x7407d900041d01d6,0x40012a8079900042,0x101f2400010407f9])) Z Z Z Z) (N (L (p [0x181a0102,0x6c42068040991001,0xa0121ec400283403,0xb100060102684000,0x2bc1bd900000d13e,0xc400000159f90004,0x706d6400000959d,0x900040d236640010,0x381ad900400206e6,0x40000096fd900005,0xa06ee40010342d99])) (L (p [0x100501,0xfa40000142bd9000,0x206f640001f409,0xe918ee03026a4019,0x80c09a9000627026,0x8461000c09a90000,0x3137a420380c09c,0x9080e03025242230,0xc09890004031372,0x420700c08c918040,0x30272600100c0989])) (L (p [0x41016,0xb480040405af2000,0x6010d6c400305403,0xd200003800f48007,0x854039200000111f,0x440001f403b20000,0x2501ec800180417b,0x1080e0300e482038,0xc031208980300e0,0x820700c029218040,0x300e482018041791])) (L (p [0x802e,0xfc40000c0bbb1000,0x1d0bd6400005c43,0xd900003c05f64000,0x139f90000022e7,0x6400000937d90000,0x6a117c400103844d,0x9000416117640000,0x89dd9000006276e,0x40000089d9900004,0xe4f6c400300c4fb2])) Z Z Z Z) (N (L (p [0xb4060102,0x68450180409a1000,0xa0300e8550180409,0x81000c5000fc4001,0x14003d1000010287,0xc400101481d9000c,0x4b027a400112c09c,0x900000525fa40000,0x348bd900040506f6,0x400300c09e900040,0x30272400001407e9])) (L (p [0x530,0xf640000151bb9000,0x547de4001014c5,0xd900001e15764000,0x7854d900008102f,0x640028382d790000,0x5a02fe40010142dd,0x900040514f640001,0x640bf90000006afe,0x400001511e908500,0x30272400101407d9])) (L (p [0x2e0105,0xf4400b80423f1000,0x43c00e480001cc03,0xb20000012e6c4014,0x423f10000014a7,0xc400006c4bf20836,0xe00b4880d83802e,0x2001c01117c40030,0x445f10004011174,0x400013803b100000,0x507c401680423f1])) (L (p [0x2037,0xee4000008dfd9000,0xb80d7640011f834,0xd90004720d744000,0x165f90000640d7,0x6400101c35590000,0x26076400103834d,0x90040020d6640001,0x8435d90004800d36,0x40010c0359900000,0x24cf6400117435d1])) Z Z Z Z) (N (L (p [0x3c060102,0x68400280c03e1180,0x601026c420180409,0x9120060102686801,0x80409a1000a0300e,0xc4e0180409a11806,0x10268420180409a,0x1080601026076018,0x409a14006010268,0x430081087a15c060,0x10268640180409a1])) (L (p [0x9002,0xf640001a80bf1000,0x53276400001467,0x7900000544fa4000,0x144ff1000000057,0xe40000140f790000,0x20576400001415d,0x9000000057640010,0x140f590004052376,0x40010143cd900040,0x5073640100080bd9])) (L (p [0x760108,0xec400410403f1001,0x5200ec400700422,0xf1000c0108fc4001,0x423d100820108f,0xc400010403f100a4,0x108ec400014803b,0x100041f00b480040,0x7c02f200200108bc,0x4000004dff100040,0x10d744000000e3f1])) (L (p [0x710,0xd6400000185d9000,0x411dfe40000cc23,0xf900002708fc4000,0x23822f9000002297,0x6400705822f90000,0x410b5e400000135f,0x900000f0ede40000,0x935d900007f05f6,0x400781c175900000,0x24976400103c3b59])) Z Z Z Z) (N (L (p [0x85a0102,0x7440080b409f1080,0xa010274400280487,0xf100540102744002,0x87803f1000a1e00b,0xc400283803f1000c,0x500fc400101403f,0x100040500f440040,0x1403f100200500fc,0x40028a803d118060,0x10278420180409c1])) (L (p [0x81c1602,0x36401014409a9000,0x4510272400005c4d,0xd9000073027a4000,0x80bd900000a027,0x640000148bd90000,0x5475e400024c0bb,0x900004802f640001,0xf00bf10126050f2e,0x40240143cd900f80,0x50f3c40002440bb9])) (L (p [0x40134,0x7440011d80392009,0x20700f4802481c03,0x5200040121744000,0x84ad2000e0105f,0x4400380417510098,0x105f4400107403d,0x100041d00d440010,0x8403d100000812bc,0x80030ec03b200043,0xb00e4803c80423f1])) (L (p [0x236,0xf6400101cdb59000,0x260f64000008f7,0xd900000269764001,0x1d98d92000007217,0x6400001c85590000,0x5505f6402a81c175,0x900ae0705d240002,0x9817c900001d03d6,0x40012483b5900041,0xd3a56400001c43d9])) Z Z Z Z) (N (L (p [0x80e0102,0x5440010044dd1081,0xc010234460100409,0xd1003e01027c4608,0x408f1082001023,0x4403d00409f1008a,0x10274402880409e,0x1082e010274401f0,0x409f1007801026c,0x40001d403f108500,0x10274400001403f1])) (L (p [0x43,0xfc400313403b2000,0x44d00e4800309c09,0xf100000023fe4000,0x11c0f790000002a7,0xe40000088fd90004,0x4703d64000009a3d,0x9000007137640000,0x1c4d590000022a76,0x40000095bd900043,0x30276400109c09d1])) (L (p [0xcd11,0xe6400032447d1000,0x258f640000083e,0xda0000080fbe8000,0x4022f900001f01e,0xe800304006ba0004,0x1001a6800007403f,0x100001d00dc40000,0x8403f100045500e4,0x800115c03c208aa0,0x700c4822b81c0342])) (L (p [0x189d900009,0x20ede4000074e979])) Z Z Z Z) (N (L (p [0x182a0302,0x72401c00c09c9004,0x8150272400285407,0xc900001f027e4003,0x4008f9000410023,0x6400101403d90000,0x1002fe460180409a,0x9080601026240080,0xc09a9000a0300ea,0x400009409f100000,0x1137c420380409d1])) (L (p [0x11,0xf6400000485f1009,0x21700f4801f0b003,0xd200782c00e48003,0xd003b200043400e,0x4800001c65d90000,0x7195640000f865d,0x900003c197640001,0xe065d9000c01197c,0x400100465d1002e0,0x1197440002cc03f1])) (L (p [0x1711,0xf6400000c9fd9000,0x38127680000546f,0xd9000c0311f64000,0x9047d900000027f,0x6400005435d90000,0xa811f640002d02bd,0x900009d11f440000,0x1847d900000f11f6,0x40000a047d900001,0xb11f240002d047d9])) Z Z Z Z Z) (N (L (p [0xa1e01,0xfa400287806e9000,0xa0e01fa400301407,0xe900400501ea4001,0x1407e900040501f,0x2401b01407e9000a,0x6201ea40028a807c,0x9000a1601ea40120,0x140769185203026a,0x421480c098900b20,0x3026a40028a407a9])) (L (p [0x85a0300,0xe480080b407b2182,0xa0300e4801c00c03,0x9200481500e48001,0x804479100040133f,0x4400300507f10004,0x141f4402f00417d,0x10000014b7c40000,0x5c85d900002c2e76,0x40000d04799000c3,0x4426c80010d10992])) (L (p [0x51,0xfe4207058069a002,0xe0305f640000086b,0xda000000257e420d,0x83806ca08361601e,0x2800700c45e9000c,0x3117a401000c45a,0x90004031172400b0,0xc45a90000034afe,0x400100c6fd900003,0x61bfe40000086fd9])) Z Z Z Z Z))
def p10u2d5 := pageBank E 7 266 48 (N (N (L (p [0x101407c90000,0x6914039100202834,0x3910060180409a1,0x20180409810000,0x280c03a100001034,0x4f9100000001b3d9,0x103403910000,0x10401a9900000094,0x1bb1000578340391,0x20383403110020,0x7034029100208034,0x2910020680c0381])) (L (p [0x111c07c90021,0x581c09490022381c,0x7490000380c4dc9,0x380c4d490000,0x115007c90021980c,0x9890020189c0981,0x40e0b00c08890000,0xb80c4dc9000010d4,0x9c90000500c09c9,0x291407c90002,0x401407c904802878,0x6c9000028cc0729])) (L (p [0x2c0,0xf59000001fc3b59,0x964d90000,0x1200bad1000010c0,0xbb91000011393d91,0x873d90000,0x101c7359000011ec,0x7c9000000ac17d9])) Z Z Z Z Z) (N (L (p [0x20280c03a10020,0x280c03810360280c,0x3a10100280c03a1,0x51500c03810240,0x280c0321c1501804,0x981038018040981,0x240a80409810050,0xa80c03810000007c,0xa1f100003040a0f1,0x1040a0d10000,0x2881d900001014,0x97c9000000281bd9])) (L (p [0x101467590000,0x10144fd100000080,0x15d900000028c5d9,0x1f055d10004,0x9878549900000028,0x3cd90003e07854d1,0x15d90000,0x282dd900202838,0x2c590000002853d9,0x2807d90060,0x189c09a100000150,0x7e9000010ac09c9])) Z Z Z Z Z Z) (N (L (p [0x41701804098103e0,0x180409a10001a804,0x9a10003a80c03a1,0x820180409a14240,0x1804098103612004,0x9a142d018040981,0x101680c09a14050,0x1804098100501804,0x87a102a018040981,0x50f00c03a10050,0xf00c02a10050700c,0x3a10060280c03a1])) (L (p [0x18049f910001,0xc09003920000a804,0x6f91006018044791,0x1200447910000,0xb80485d100016004,0xb9910001f00465d1,0x1e00465910000,0x190ff100000009,0xfd10000002953d9,0x2d815d90000,0x280f5900000028,0x8dd9000000281cd9])) Z Z Z Z Z Z) (N (L (p [0x4280180409810020,0x280c03910080280c,0x3a10003e80409a1,0x1280c09a10000,0x18044da140701804,0x981407018040901,0x2018044d8140e0,0x18040881c0201804,0x98101f0180409a1,0xc100180408a14100,0x1804088107a01804,0x9a1045018040981])) (L (p [0x2080c03b10000,0x28c03b10020f80c,0x292017018041791,0x10d403920000,0x495b10000d894,0x7a241b0700c0282,0xe0180445a10060,0x180445a100201804,0x4581000018052bb1,0x2018046f910001,0xb0046fb10000000d,0x43b1002080b40692])) Z Z Z Z Z Z) (N (L (p [0x480287802d10001,0xe8143cf100000094,0xbf10000002803f1,0x102803d10000,0x282803d100000028,0x3d10020281c0351,0x20287802d10020,0x283802d10000287c,0x3710020801402d1,0xf0a803d10000,0xf0a802d100040814,0x3d10020280c03c1])) (L (p [0xa80435910000,0x300447d100007804,0x47910000e80c03b1,0xe80c03310001,0x80c03a1000010ac,0x3920021581c0312,0x201804d1810000,0x1094069200701804,0x1791007018041711,0x4c0180417810020,0xe80c03910020e80c,0x3110021080c0381])) Z Z Z Z Z Z) (N (L (p [0x111c03d10022,0x381c035100003804,0x4dd1000038044d51,0x115003d10000,0x12b4039100001094,0x8d10020f80408d1,0xb8044dd10003,0x980409a100001014,0x3d1002080b408d1,0x500409d10000,0x291403d100024014,0x3d1000000f40bf1])) (L (p [0x8e3d10000,0xe85c03510000b884,0x3d10001e0041791,0x539b10000,0x1004b99100000001,0xbb10000106c4ad2,0x406c4ae20000,0x9445f100207004,0x44d1000011380391,0x941d10000,0x80b422f10000000c,0xe3b1000000049fd1])) Z Z Z Z Z Z) (N (L (p [0x20285807890020,0x28a407890002c814,0x7a90001c09009c9,0x1c01407c90001,0x20142b490000107c,0x8d90000002803d9,0x143f790000,0x10400ad90000f80c,0x9a90060800c08a9,0x20800c08890020,0x280c038900008014,0x7a90000015003f1])) (L (p [0x203804db110000,0x11ec03d100003804,0x85d1000038048551,0x98fd10002,0xa804179105503804,0x1711057038041741,0xe81c03510020,0xe9d0035100003884,0x3d1000038840351,0x208ec03b10000,0x9422f100001148,0x3910000f80422f1])) Z Z Z Z Z Z) (N (L (p [0x280c4fa10000,0x2807e900001028,0x7c90000282807c9,0x2807c90020,0x281c074900202918,0x7890020287806c9,0x20283806c90200,0x1014078900202988,0x7890000f0a807c9,0xf0a806c90004,0x81407c900507058,0x7290002d01407a9])) (L (p [0x1581c17590000,0xe81c075900003884,0x7c9000038840749,0xe85c07590000,0xb88407c9000000d4,0x17d90000000895d9,0x20700c44c90020,0xb00c458900000090,0x9fd9000000e06fd9,0x7c22f90000,0x107c069a0000e9d0,0x37100001004db91])) Z Z Z Z Z Z))
def p10u2d6 := pageBank E 6 114 52 (N (L (p [0x4050380c0301040,0x50f00c0281040507,0xc028100050f80c,0x32104100280c028,0x1001e1500c038100,0x1e1500c028100810,0x280c038100381200,0x4098100380280c03,0x8100000107ca0d10,0x2897c90000,0x2807c90000050,0x34039100020280c0,0x3810000010941a91])) (L (p [0x21280c0881041,0xf018040881001701,0x8044d8100021a804,0x98104101680c088,0x1000a01804098100,0x52280c038100480,0x280c038100001e81,0x407a190050f00c02,0x81003d0287806a10,0x1281407a10000,0x500c03a10002050,0xc038100050500c0,0x38100000500c0381])) (L (p [0x10940ad1000,0x802802d1000202,0x87c0251000005078,0x2d100001e87854d,0x100000002803d100,0x500c03c100000,0x500c039100002a00,0xc03a100021580409,0x8100022380c03810,0x42b0380409010447,0x380c03010007018,0x44d810007018044,0xd0100022a00c0381])) (L (p [0x507806c9000,0x50580789040507,0x5806090000050a4,0x7890000002d407c,0x900000004014d900,0x10143e5900020,0xf80c088900000500,0xc038900000287c07,0x2900020801406890,0x240f40ad10000,0x5b02803910000050,0x1c03510000010f40,0xad100000503802d1])) (L (p [0xb10b91000,0x294bc9000000,0x286759000000028,0x4fd10000050382c5,0x90000000ac4dc900,0x1581c4d4900000,0xd44dc90000052a,0x4078900000501c07,0x4900000511807890,0x503806c90002,0x28cc07090002028,0xc4f810000100280,0x7890000051880789])) (L (p [0x158041791002,0xb038041711001d03,0x80c031100071080c,0x38100071080c030,0x1001d0b80c031100,0x171080c038100001,0xa804179100000100,0x4959100000000191,0xb100020d89406820,0x1280c45a1040e,0x180444810000120,0x49f9100001c0046,0xf910000000554391])) (L (p [0xac3b59000,0xac43c9000015,0x81c4349000000074,0x6b590000000d443c,0x900000012817d800,0xdc9fd800000,0x93f9100000101,0xd3f1100005801c03,0x510000000090b910,0x109444d10000,0x54e3910000010,0x473910002038047,0x31100023d80c0381])) (L (p [0xe41,0x7d80000038e41758])))
def p10u2d7 := pageBank E 5 37 47 (N (L (p [0xa0f804a2,0x3d05344000a,0xc0226c082b038044,0xd01000350089b021,0x207a0501a040501c,0x601808021e81406,0x810140e018050200,0x84a0501a04080280,0x60140c050f80c020,0x10141e01805020f4,0x3c2a01a04002d406,0x1c08000500c0381])) (L (p [0x11c82f20,0x1c023905c40000a,0xc4201c082b038840,0x3010003510807020,0x24a05e4001094,0x62240800008dc9f,0x900000a1980e1200,0x140313e04050382,0xc0304800000283e5,0x9000100500d12008,0xa1f01824000294a,0x1c08000009414d1])) (L (p [0x74735,0x800000108e790000,0xe211cd20000003a,0x4aac0000008495c8])) Z Z Z Z Z)
def p10u2d8 := pageBank E 4 7 40 (L (p [0x10804,0x7380710804730001,0x804958000507c06,0x90128280681a0f8,0xc020101e8280681]))
namespace Cp9u3d8
def R := chunk B p9u3d8 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d8 i n := chunkSafe noNext ok
theorem a0 : R 0 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d8
namespace Cp9u3d7
def R := chunk B p9u3d7 p9u3d8 1 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d7 i n := chunkSafe Cp9u3d8.safe ok
theorem a0 : Q 0 [0x700e01c03807] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d7
namespace Cp9u3d6
def R := chunk B p9u3d6 p9u3d7 8 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe Cp9u3d7.safe ok
theorem a0 : Q 0 [0x4e07c0b80f04e07c,0x781701e01c03807] := by decide +kernel
theorem a1 : Q 8 [0x1b82f02e0b,0xca382f5180fa5827] := by decide +kernel
theorem a2 : R 16 6 (p [0x3f07e0fc,0x1b83f06e05c17837]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d6
namespace Cp9u3d5
def R := chunk B p9u3d5 p9u3d6 22 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem a0 : Q 0 [0x807c12410082,0x8208202e03d01700,0x1c07800fb69803e0,0x4a801c1030208006] := by decide +kernel
theorem a1 : Q 8 [0x4cf08f9306e3b0,0x1e0024600dc905e0,0x9c1f837007c17924,0x827240fe9a603f89] := by decide +kernel
theorem a2 : Q 16 [0x415c2b8242ba8f,0x40ae335da09e13c0,0xd9124924847db03f] := by decide +kernel
theorem a3 : Q 24 [0x16,0x49052e4092490de1,0x9f60be6dc37c2c66,0x9c9785f1ce19e16,0xbb1df6c2fd0736e8,0xa8c0fd2cdb82e3c1] := by decide +kernel
theorem a4 : Q 32 [0xc913b644a24129,0x200000041dc3b877] := by decide +kernel
theorem a5 : Q 40 [0x421c33887454,0x61fe9601c3f824e2,0x410412437f4643a2,0x7b1e8eed46a384e8,0xa8f644ed80000010] := by decide +kernel
theorem a6 : Q 48 [0x14e04389f14e8a,0x270ae25f86489724,0x3f89f044b88741bc,0x47ac89076243f88f] := by decide +kernel
theorem a7 : R 56 7 (p [0xee0cc4e83292,0x9f74e8b8f4bfc34,0x453a15e2bc4f9ef1,0x1e84b8af491248a7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 63 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x9095,0x2980e25424905f20,0x17c0980904105e85,0x2e02e828a280fc2,0xa0c5249400f8934c,0x93a2c4e409e402e,0x4c1003931400da01,0x3aac0146a0148030,0x514078a28207c180,0x5c180c060b011411,0x411407820b208208,0x2082c83aa2c105d0,0x8108c001,0x70000003a88000,0x288000eaca050041] := by decide +kernel
theorem a1 : Q 8 [0x92,0x192490c924998925,0x924925b249189219,0x249202f924321c26,0x42412592085f0452,0x49648a4a2c914916,0x145145145049242,0x789090496a038950,0x9242bc811f244880,0x8215d0a48b85218b,0x80a28a0ff0170a08,0x4f0604706030182c,0x451602283f04105,0x904104105904125a,0x40dc20108c200248,0x240bc13a049240fe] := by decide +kernel
theorem a2 : Q 16 [0x1,0x2492127872e13f80,0xee4b97801c004800,0x9009003b82492412,0x870000077014400,0x10a800814010422,0xf5059d4378048243,0x39217c2b80020800,0x12027894013202d,0x4ab20020ce8280,0x872a811c03680ce0,0x8a35002110a28a28,0xa283f24925924924,0x9209249249249249] := by decide +kernel
theorem a3 : Q 24 [0x9,0x34c08d361b30f122,0xef3493480300412,0x28b580e9230f9202,0x49284934c0e272d0,0x9c84bc2648249092,0x4124984c801da482,0x3e4900368044b88f,0x145a051a8050a050,0x60a28a28a2a25040,0x7f4b617c21f64c3,0x78cf2e7c0dc3f929,0x3c7793c98671d827] := by decide +kernel
theorem a4 : Q 32 [0x12490,0x45fe14f8916e0926,0x162bd64c98852410,0x2dd56853826c78af,0x4538a4922922922,0x8aa3145045401170,0x22822b2283230412,0x451450591712c514,0x1227d225019b0f42,0x5c5518788f032003] := by decide +kernel
theorem a5 : Q 40 [0x4,0x4a2f71e9019e28ae,0x9e0fe18e80285175,0x64c057f9209208a4,0x8cf18f0104164105,0x41c08208292249,0x4917920929040a0b,0x6201092d4a4b25b6,0x5b52b6145d858492,0xc262008201d5020,0x940ed965b6270252,0x42fc916f81396c48,0xbf24910b15f2304c] := by decide +kernel
theorem a6 : Q 48 [0x7381ae1b45,0xe8c2d878efb60e1d,0xb8f4546c3c37db1b,0xfabb1e1b09f4b476,0xd30d7c09503717f8,0xaf48f023ca5c460d,0x7040c08233cff8a8,0x8aa315db8a0fc5a5,0x800641b48bd28d47,0x78e5d5cc95ff8678,0xb85d35e0c7060245] := by decide +kernel
theorem a7 : Q 56 [0x6d203a4064db4af,0x9162b6d0aca94b6d,0x6ac847b6594916db,0x495f34cecc3fe0b3,0x4c28a2e82fb249ea,0x8208778e75917e1,0xefa1627c6787793b,0x8df160247781af93,0xd7fa30b1985775e8,0x200ac7ff40f24c5c,0x4faa7ee3e37d0252] := by decide +kernel
theorem a8 : Q 64 [0x1248a4cd34d36d,0x96db6901d27b0192,0x6d24da49a6766926,0x9a604107493df644,0x9d59659248259240,0xad0140e9b4d24989,0x2498493a6cb3a16d,0x87fcd34da7bb64b6] := by decide +kernel
theorem a9 : Q 72 [0x2000449d21f,0x54bd0ff91a1f4880,0x5a011f553405b68,0x85406a05d42d714,0x2a028a43c55b1170,0x7220f88bed24d34d,0x4822cd4cd3038164,0x180c32492424ec96,0x4490fcb2db621e83,0xd5b86c83c1744120,0xe0c060301908b3d0,0x451602282088c1f7,0x1041041641041641] := by decide +kernel
theorem a10 : Q 80 [0x4,0x9f937405d4524984,0x8a28a2a02ea2a02d,0xa28a920920846890,0x4a096494b16c4812,0x21259097c1255313,0x89449389c4e04ec4,0x9f120948944a4812,0x892d92b524a09223,0xf321898840a45243,0x12dee9269a9d490e,0x49a12fd342083010,0x4192485241625f90,0xfea5f2bd0fe4511f] := by decide +kernel
theorem a11 : Q 88 [0x164249848310041,0x410810412814912,0x8244a4112874c959,0x57a592453d2af28e,0x90cd878589fa42e6,0x1e4dd12902516d24,0x114f4496d62712b2,0x88f93f09225024a,0x3924d4c9b8000b40,0x14200000a7947002] := by decide +kernel
theorem a12 : Q 96 [0x14090980,0x3370620402820442,0x820924924924924,0x90c4249219249248,0xb0924120924924b0,0x4164036ef7493433,0x6a48724d34d0c061,0x5704106430c920b0,0x924184ccb020a241,0x70381059db244ec,0xb61a157436d9dd92,0x4962afa3be51c0ef,0xae68039292090252,0xc82d5041258a4a9d,0x325296d3ab4cb274,0x159d872741041076] := by decide +kernel
theorem a13 : Q 104 [0x12ce8,0xfad97a4751cf7471,0x5f5bb51c6e1699d1,0x85e981901f58bbdc,0x1b0e0eef90389325,0x15fdda8e379385a3,0xb0727bb8de7f49a,0x2a32be0820824821,0x47eb15978aa3167b,0x8a88aa3025011248,0x4a044001b64890,0x3337d90d353b6a76] := by decide +kernel
theorem a14 : Q 112 [0x130f85149261228,0xa296f889145828a0,0x900bb97f4616c3f2,0x7db04e0e4d151b0f,0x3df6d565dc127120,0x820824a288aa314f,0x6296f1696280fc59,0xe63a351ee7b6fbce,0x8a48b3e98f91d51d,0xb7e4f36f48af5e2f,0x7e1fc0e93c59249,0x2496724af9237614,0x64a4725464d6f451] := by decide +kernel
theorem a15 : Q 120 [0x935e497736e88af,0x34fc304d7a28a8cf,0x629ccff0c9499a70,0x4cf8a48a2928b245,0x149145046428a5bc,0x1141145052409492,0x4a529675657b4819,0x1820c028a48a0b30,0xa80b36529c48184,0x32e5ff2936d20f74,0x5dc19746163330e9,0xdc17ac8940ed2071,0x262e27863e44fc83] := by decide +kernel
theorem a16 : Q 128 [0x4cd31,0x2283892192493058,0x8b218f924931273,0xc9271269e4661d23,0xae08a81cf467d0d2,0xed9638e891a01963,0x6f917f5b6c0df809,0x64d200006bd1c748,0xa6de9578b71da441,0xbfc5a4d57e2d578b,0x49eed5bd8f49f0d1] := by decide +kernel
theorem a17 : Q 136 [0x925124924924924,0xb189f5a0f3fe03e1,0xa289249209249459,0x24854d29459645b4,0xb6cb22d9df58e3ac,0xb4936921289c21bf,0x8091a5db2241184a,0x325b6d81df00636f,0x7b32fb63ae8d79df,0x74edbfa62fce7a07] := by decide +kernel
theorem a18 : Q 144 [0x6da44b482f29,0x7c3adf29729711d9,0x61821b2c4e9b6776,0xd4e3cf3bd1acf35d,0xd3e374523ceb4efc,0x8eacee9c779148c1,0xfc5d5fc5c1fc5e2f,0x57bb41fab01f0d19,0x2418f3890145e8a8,0xc15fe080c1a5c44f,0x3c4513d8c701f0d1] := by decide +kernel
theorem a19 : Q 152 [0x1b65a944e086cb,0x69b67763ee2e488b,0x8b36848332040041,0x3df1039038106438,0xebead2643c6f9f7e,0x1a20cc4e82480a2f,0x36fbb043609ef060,0xbc44fb80d2641c27,0xd2d1da4c894343df,0x669d47023ca5c4,0x787c3e1c17a5d2d1] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 160 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x251a81a80,0x1e81404a391c801,0x280b46a2f2aae5d,0x758d47205e472b90,0x9803842a028a0000,0x4600c02940012e7a,0x29ab9a56f573cbde,0x91050ca1e5350fb9,0xae7b5b94d1922529,0x725320049002b9e,0x94d43d5bc168f05,0xadc1298203da49a9,0x9a60459a6a6605dc,0xe05906490c91929,0xa87ab7ab1feccb7b,0x32cecc0c0b400820,0x27a748a7a757,0x34fdef3e3b403128,0x1289901680046b20,0x250b21048ebf7ba0,0x37a751bb7379f1db,0xa03001020201da29,0xa405e7c101bd3a8c,0x1a582fde0bcf8203] := by decide +kernel
theorem a1 : Q 8 [0x1a84feb684b,0xeb6e2ce36f36ebc8,0x4c23c276eba84d5c,0x75c55d706e309aa0,0xae8b0874592d65d1,0x64b07f4592f56517,0x83399cc967325f20,0xee8bc1a2d1783c1a,0xa7345a2f95555450,0x6f1416450419c504,0x5258308a08aa9a68,0x2282692c1258a682,0xf8aa8a2aaa82b8a2,0xb388b88a7314516d,0x55d62b228a2da2aa,0x28a2c0612092c984,0x306205d125931396,0x272c08e4817c04c5,0x98a68703a43a99a,0x43a9dee9210f5334,0xa7520e843d4cd29c,0x9e081fe74102706,0x420807c21c865321,0xd2faebd2ed059813,0xe655cc6ebb986bb6,0x77a59ebb1dd69ba6,0x9ee866371a06f8d0,0x1f36435c921ac504,0x7141645040fc5258,0x308a08a08aa9a682,0x292cd398a08a681b,0x8aa8a2aaa80b8a2f,0xa2f2292c5655418a,0x28a28a4b15517939,0x8a28a05e28228204,0xe2a2c1558a08b882,0xc8a69a09a7304562,0x9a284cd01f145155,0x5405c5398aa8bcaa,0xe29cc554514509,0x8aa8a8b155171155] := by decide +kernel
theorem a2 : Q 16 [0x24864924924,0xcc492c9249249218,0xc492492031e1217e,0x25aaaf68ec76a9f6,0x84b92c7604e89209,0x2c90c70492452516,0x4924c028a28a3b50,0x737266e4cd08f355,0x5cd1d9a03e492492,0x492492492492496c,0x92490bf24055703b,0xa9e02dc0cc95ef0,0x403c9249249242fc,0x9244249249249029,0x24924804105a7f57,0xcac3f215fcaab9cd,0xa7d5007000d400b7,0x102ad108e400023,0x55a0e639039e42bc,0xbca2c039a2c042a,0xb422c5155a117ce0,0xc55790352429f800,0x2017248218048009,0x482412004f82402,0x412021c0378b40b4,0x10c0062b410c6a02,0x9f8940514a0862d0,0x3301053a1d8218b6,0xd09716824b03340a,0xb412ed07f50820ce,0x5d41228538b0534,0x6a48399a39001ab9,0xc0966920a371a49a,0x68479a6927334d36,0x1a69a683bc34d05f] := by decide +kernel
theorem a3 : Q 24 [0x4,0x2e2891445c43e0a6,0xac494733504d0bb2,0x3704f2b4d24504dc,0x69269a3324d3585c,0xd34d869b0d359a69,0xa1aec7e18ff0a0de,0xc9241b8d34d93706,0x9a6a34270906e34d,0x41a0ab41359c68a,0x9ac839d04d65f14,0x41c5043fc5d410f7,0x14117d0591413413,0x79045629a29acd61,0x734117915514514d,0x62aa28a2ea2aa2aa,0x130af15517d15515,0x5545358aaaa03143,0xbc50591410e71516,0x86f8a08b882c8aa,0x9a68269cc1159a08,0xa133435c55451551,0x4e62aaa8aa8bc8a7,0x315514514262aa2a,0xa2aa2aa2aa492492,0x496c92492492d938,0x9249242ab81d8c98,0xc981992bdf914833,0xc940945b25024924,0x94031d2caaf877b2,0x7b2614e33cbdf813,0xd2a52c9241039a5f,0x283ec9ec98a33caa,0xf97bc92492492412,0x492492481d81d81d,0x809f0aae48ec0bd1] := by decide +kernel
theorem a4 : Q 32 [0x21334d313097,0x6da6829e4c00db8,0x921924e2497a42c5,0x1c09bc52f6249938,0x87a492433532022,0x83202cbe4c218320,0x2c892c9a0a793a2a,0xd02ee272c27e4897,0xc04c5098a130fe28,0xa388289f9a49ccd3,0x4904a9f837924924,0xd352669a6893c429,0xa688f804d419a283,0x50156a68258a28a6,0xaa692931370abc28,0xa25e49a6920de4d2,0x4e649b89399a6a4c,0xd3449c1a8d098a68,0x371a68a0d34dc98a,0xe78d14d14d54dc1,0x382dec9bda145145,0x849a8d361a0b2f93,0x8668aac34164494,0xd3447c934d341bc9,0x26a349351a292064,0x6c199220e4a103bd,0xc1049060301c29,0x304d240491308bb1,0xfe04119824960821,0xfe082492d0233008,0x282de030e0410410,0xe79a1041018008aa,0x9214fc02010502b9,0xc0c22932020c8092,0x21ec7f81241043dc,0x124106020821bf01] := by decide +kernel
theorem a5 : Q 40 [0x496c92d,0x927324b6496c9459,0x28b39924325160a2,0xd524924924984924,0x184924924a2c9049,0x2492482c8249201b,0x4960951d4496e424,0x9274537274697249,0x4a2754d94cee52c9,0x30c78bf9ba482bf2,0x48d2f2424180b578,0x80b93e17d9011341,0x8702ee0a16007020,0x8201055a082ce041,0x41ce820b2f9ac0e,0x4824a2c904560704,0xa9fc159249349140,0x18f18704514516f8,0x8515514022b228aa,0x8a054050591412c5,0x14514dd59249208a,0xa6e0939822eac917,0x1a6b049458070bf8,0xbb8228a2de05428b,0x38a28170a28aa8a0,0x514554508bc28a28,0xa28ab8bb14927512,0x5b25125b25253724,0x5249492092156752,0xcc852a4961675950,0xb04c0a12901041b6,0x420c06190c859160,0x36c84180c3057c18,0x2ab3915514164509,0x8b01b41641741641,0x841641041841660a,0xe020832104967380,0xc90a2c580c06420c,0x5d928b05828ab8a,0xb22f20820820ba0,0xb20820da4b05d059] := by decide +kernel
theorem a6 : Q 48 [0xda49a99a60459a69,0x873c17702c830190,0xc9a46541d06a9ea8,0xcd98576659d98192,0x4a035e071f569310,0x70df6e4d3024e8b1,0x390dfc834e4c1065,0xc98a021b054dc4dd,0x61c10ff07b649301,0x649261320074906d,0xe023b0756ab58704,0x3dc10d83db05100d,0xa06fc6dc0146a014,0x803051467c5145ff,0x566a26a4cd617343,0x668ecded8235e0c1,0xa706030182c04504,0x504519f041641041,0x4105907545820ba,0x2dea0e24ea9ea86d,0x50575696aa200000,0x1021180021974,0x1b4a6ea168068660,0x8ed3eb8000032ea2,0xa20003ab2814,0x10459f56135184d,0xdfc261b55a7c2773] := by decide +kernel
theorem a7 : Q 56 [0x901,0x4180cf418c836c2,0x58208301808ae036,0xc398a28b0545f208,0x208ac11583682c8a,0xf360822b0750497e,0x903b23fecc2cc32b,0x6611f7158ac570b2,0x6b158f7c2aaaa9ac,0x56ab2cb2ce6c9060,0x9a4044d2123be071,0xc1409a01c0820804,0x1568209781041073,0xa0e7521e70804230,0x80092090eb8dfac1,0xbca6f91d0b11719e,0x1de57f490a9254a0,0x86df0ef34be4728c,0x43c6783795fc1249,0x1afc3bec0f0fe336,0xbf06f6b7464254a6,0x3895092475e41a7,0xc0980904360b038a,0x3aa782330419c16b,0x704060823ae8502e,0x2e828a28cfe1473,0xc518f50735135266,0x8ccd6bf3417cd6b7] := by decide +kernel
theorem a8 : Q 64 [0xf48dd922f6616619,0x5b308ac56c9ad935,0x8ae165554d62b227,0x559659cde6d9676d,0xbd80cd36321d0e35,0xe80cd348704c535e,0x45c358ac89f4c6bc,0x13458a28ba490cf4,0xd69b9ec87121fc5d,0x95fa42febbebaebc,0x53613358acd6efa1,0x35427ea6f37ee29b,0x5555427efa492c92,0x1924b2486492c921,0xc159243248643249,0x2492492d8c492492,0x4930924924984924,0xc840e21243248649,0x2c925928b248608a,0xc925928b2492592c,0x92492486212490c9,0x249260bc92492490,0x492490411ff0096c,0xb64b2d90cb76d25b,0x2d90c86432dcb490,0xc86432dfb490c97e,0x92e186578d788711,0x709719c4b88bd0ed,0x24d3532145c934d3,0x5301074641924861,0x1f7924060bc180cf,0x4180db083c134180,0xc873258269b01159,0xa0da6a2c56b2e082,0x822b158f782c824,0xb15acb820836822b] := by decide +kernel
theorem a9 : Q 72 [0x1499,0xc505914114116106,0x114164554d341158,0xa09b082e8a68a2f3,0xa8aaaa48e28ace22,0x8aa8a28a6b098a28,0xb08aa8a28aab24be,0x2c296596492049f8,0x95f28be5bfc46e1b,0x557c1b48a5016568,0xa0669b404360a8b,0x9ed6fc122f04360c,0xaf8288249e0c0603,0x1908b3d04504504,0x504111820820b208,0x2c82086d45cf6c6e,0xa86d524755c7d547,0x6f49c439a69b435a,0xd4ec4e59627223f2,0x74237c4ed36c43fb,0x6c08aa9388701170,0x30d7818452603248,0x9318ff024820917,0x824820c0410485e0,0x2490c92192492492,0x4924e231ec939924,0xb24e64b597249649,0x2c921c398ac92492,0x49261cc939924924,0xc24926435c8291f8,0xa08a4b0496282282,0xc8a0b26822b14966,0x9cc504534d3d8228,0xa28a28ac5c45258a,0xa8a8b15521ac78b8,0xa2c5145545545155] := by decide +kernel
theorem a10 : Q 80 [0x96592d,0x8a4904b38be527ce,0x2f881d49d49f5cd0,0xd52a6cb5293ab6c,0xb211ed9628752690,0x947c2a4ee2f1b527,0x52786e6e80d2534d,0x1d36d2390152705,0x49dc5e3608ff82a4,0xe0d2c1018d40b42c,0x9d0000235912c00b,0x20a2123a037549dc,0x5e36e8fbb2a4eedc,0xd248a1f48f2c89fd,0x2c2e585cb6285170,0xb8a93a939ae0dcd6,0x3dea4ea4e6b44264,0xef8870eda49a6a75,0x30ed24d36a4864df,0xa12be9a438270107,0x4873b2486432190e,0xdb7b24d36321d4ef,0x487a49a6ce90cdd0,0xd7a6c1335c041d0d,0x60b324867a6b4dc8,0x6420e449e09bd45d,0x6fc8fdafc99d73d1] := by decide +kernel
theorem a11 : Q 88 [0x5,0x2e72df045c8d099a,0x924d80926834d19,0x834d617372d51a13,0x34d07237134d04d1,0x59a69a57fb604278,0xdc516d24d2c522d7,0xc59f96c5163a0996,0xd79d04d04d16f1ac,0xd39e35a2da09a356,0x99af62b90993be3,0x72c135a9a69a57eb,0x9c13d8a4962915be,0x996754ab12da4b4c,0x95a5b48d58269721,0x3c0e59d56e0704c1,0x673bb109b8e59dcb,0x6db6caec32b67acb,0xdb6db2957c2ecaeb,0xb75297d71d5964a3,0xddb7167627044938,0x138b7b143e2716e1,0x57c19c8dc178ce5c,0xf238a7d1289249c4,0xe49201244ff8a9f0,0xcf46f107b1f8cf5c,0xd22922dac5229fd7,0xbcb258e296372cad,0x2da09a2d9a138271,0x9a2de09fa9b45bc1,0x3e71b9658dc13376,0x984c9df604e409c,0x9246c36a614bc19,0xc8d8233973c03c33] := by decide +kernel
theorem a12 : Q 96 [0x24,0x824824112b18b825,0x252e31fc03d0bc33,0x42df3eba00f4923,0x17d32c92d32cb039,0x64083b1c5dfddfcd,0x6a335913aa15e6bb,0x984c01c0b4008200,0x48c3d00d24d2,0x93a21f0ef0874889,0x40944c80b4002359,0x128590814b4c8e9,0x83ba032d751baa4e,0x1ce0fee80c00408a,0x3b453492025fe08,0xcb3d460a938242e,0x86f8203c4e19644,0xe21e1b2cb17be248,0x6346e12493a46d12,0x5be98d16df650ac5,0x3fa173adb16bedb1,0x5becee24d1a64497,0x7920952f256dc5ec,0xb7cb3e02912b14b1,0x48d592c130ad4894,0x917b977a0894113d,0x32565b74828922c7] := by decide +kernel
theorem a13 : Q 104 [0x164000054c04,0x8a4546d0cd1eef63,0xb5a3249149e98cfa,0x647e3319dcd19092,0x610e02493b124c8f,0x26026404cfc119f,0x4e3608cc11982d1e,0x80e4753848a2816,0xd141208b16e89b1c,0xe69ecd9373683cda,0x1735124924921924,0x9248849249243249,0x16124924b2412592,0x492092082cea33e9,0xc6d1666e8b19a2e3,0xfd581a5965924924,0xb2dbe5de5b7c46e2,0xe13fae69154a9b2,0xc93ab6ca9cb6cb2d,0x318bcd4d30997c2b,0xb5b78d87f84bc373,0x751494d26c603a69,0xa48099382bb5b78d,0x8245e087b83db051] := by decide +kernel
theorem a14 : Q 112 [0x137782,0x8a28a6ae2a14114d,0xbc514924505d51fa,0xcd8d9ac6e6a4cd56,0xf35135266ce6be10,0xb88a29ab842e2452,0xd8a492328fd66c6c,0xd63737266a4cd44d,0x499386d92d86489c,0x3a6345b7d94ab04f,0x2cb0396d8c3f6d9d,0xdb1c6bda5d0c0669,0xe773a43dee34f80,0xcd0d1f3b37a299fe,0xd67ac997ef663bd8,0x2c31f1591459ecf7,0xd307927b3d340209,0x248208248a018b79,0x90a05028a64e28ab,0x54284c5070a28289,0x14514bff0b817451,0x5524924924b64920,0x924924b649389250,0x34f03303311b2466,0x4dcd2200001011ed,0xcd0cd46d1ec5887,0x5734824092646902,0x564234908f1a3e47,0x46f0cd8fc77b4691] := by decide +kernel
theorem a15 : Q 120 [0x92516492,0x4924e24924924e3c,0x935f0b0e3764c6c9,0x5bf2561c949a2892,0x9122924a48e5ce3d,0x637fc8ef5e5b7cb7,0xeb0f93c93489249c,0x3924924924837f24,0x9249459248a4924a,0x9f8a6ae4924a2c0a,0x551face6c6e7354,0xf39a8ce6ffe8a289,0x44a4a524a24b64b9,0xba486ddedde8de8d,0xa97aa7e56f48a495,0x3a659242ad8acb03,0x34f96581056defac,0xd71bf56fe6fc77ea,0xb7ba882e6e28a48a,0x4a2c5145113feb36,0x39cda373553cd8df,0x3679cd47484c2de8,0x14a4ddcd9c284920,0x907760a8e371b072,0x60ab7c4642c5909d,0x435f80e4c1ddc6e,0x360cc382adf118a3] := by decide +kernel
theorem a16 : Q 128 [0x4f3,0xf0a2924c2451453a,0x702c14f1c514592a,0x289a93346669ecd3,0xbf355fcd0373b73a,0xf405d49261228a74,0xe80a80b68a92289a,0x933585cd3d9b9337,0xb6680faa525365a9,0x494591cfac72eb2d,0x22da17cf85167784,0xf677c9c31df4a313,0xb26809c7c07d60e2,0xe45fa60c938321e0,0xa87cc59249249243,0x24924939f2492493,0x87737377249186ec,0x28c98d92a9e4c2c9,0x56f440608a4a39f8,0x6ff11f5f4d8dd53d,0x26a1e892492490c9,0x2492442486492492,0x8b240a492492c904,0x924904dbc904ebeb,0x39c6d1711e8b54f4,0x5ab7c0e064924924,0x938b649249249249,0x6c239724e1c90892,0x4d9c91a5ddcbbb21,0xc6d61d53c870b451] := by decide +kernel
theorem a17 : Q 136 [0x112,0x2a04a079275e83e8,0xadb9ed5688000028,0x4000105d03cfdd22,0x914934b6e8f625e3,0xb489280e7fe09fb8,0xa48a2928b2452451,0x45040a29d3822822,0x822a289a7b3449cd,0x3ef378600000000c,0x23014a2a6023e748,0xa85a4514fdec76b4,0x6000008d64000164,0x142d428bae828e,0xa2ea4c263374f6cb,0xe3b77460d4c10601,0x450282c8a2b6ba26,0xc6f9a89a7b3447cd,0x3df355ff2c308f24,0x308c9251279e76e8,0x64a1ebc4642cb9c6,0x732715ff027922ed,0x96c893afd327118a,0x32df19c3dc57fcab] := by decide +kernel
theorem a18 : Q 144 [0x112,0x8945b49425125b25,0x496457ca3ca3d1b,0x993cade91249480f,0x127bbe9adfc3fa4d,0x43d1c4a23924928f,0xfea679e9227a3d31,0x4743750f0454111f,0x1fbe45149f4cf627,0xe85ea1e4cd312282,0x4838921924e14116,0x4921e3c901819bd3,0x50fc14182a1e4a4,0xc5437d0542f34939,0x9a69269a49cc9271,0xbea24b668069a7de,0xa14d34f7f1b0826,0x8b91a69df8b8d145,0x3704c5ce92913892,0x52092480f927b779,0x6df2dfa4c779148a,0x2502516d24120b92,0xb124a3ff40edc259,0x9f2396dc4dc7791] := by decide +kernel
theorem a19 : Q 152 [0x49249249,0x24b24906128b2492,0x4945920924925164,0x82c824920104c0fd,0x673199ce5dce6a0e,0x7329b30344a3b826,0x204a048d3d717714,0x5f56a0f11c8e4492,0x4924964924928ee0,0x924924a2c9246a29,0x24a9f81492516050,0x2a3eb39a8b9cd41c,0xe60339d2d1449249,0x24904a379308e4d0,0xf92a0e494c93d819,0xe96175e87692690e,0xa61467d490f4b915,0xe332d96e963ba144,0xfd109f4f71f3cd01,0x4f5f3a0832190c9,0x2190807506124830,0x145f84804502c168,0x194a817507c16d70,0x5020e04107260a24,0x10703817702e8118,0x230064801188c0c,0x100124111c24170b,0x528cf4a34b3b97bf,0x4c53c774a87e12e1,0xb6d1207c45f98b89,0x32efe9cc5c55c50f] := by decide +kernel
theorem a20 : Q 160 [0x12,0x492894492b2492f9,0x6d5edde5de517d58,0xef22914ea4819967,0x654b4cb253a0523d,0x6581056cefaa6e8e,0xefd5da9b8efd45d4,0x4940928b24904924,0x11127c1041041175,0x68eec55d8aa2e2ea,0xc5ed82892924a749,0xf0921d0410296472,0x39778f62ee3bc8a4,0x45497260291e4824,0x82483121e02082c8,0x2010410410414546,0x286c516f14062d2c,0x924124924924a24a,0x3f927b24f648ec92,0x9a3d924353f24924,0x92492492da9fcc49,0x2492490c924b6430,0x8de4924924924324,0xb62dc492490c9458,0xc490c92190d79c12,0x259ea3b8049c09f5,0x8cd45d41c0653451] := by decide +kernel
theorem a21 : Q 168 [0x531c1897e0c0,0x6030582cf4114580,0x82082c82082e820b,0x20d2e97c37ff55c7,0xd5a5ab4b55149211,0x2d4a5a949244e537,0xc96f9478670778a6,0x91d89c490c9d92dc,0x904927124359dc10,0xcb2d8947f59686b5,0x81056db1db677675,0x52929b2d4a4b6c92,0xbd64a75969a6d0bf,0xbc28b57c37b578ee,0x193fa512548b24fc,0x80b93838b8678670,0x7160b9382e9f3164,0x92925e6af7633517,0x6070194d10410760,0x610403324af48105,0x23c1c0cc2a9ba2a3,0x14662b038a0314a6,0x80d2be243830149,0x144667b1870194d1] := by decide +kernel
theorem a22 : Q 176 [0x58a4b4c,0x9d5296d2d32c9d05,0x37d6581041dbd537,0x427ddfa65e1b557f,0x436ea22c24906131,0x4100ea8104a045,0xd5a0fac38a64e286,0xc51d8bdb0514e749,0x740724f1af4d74c7,0xdb4c89d137e2479f,0xf9c3c1a7899f12fc,0x14d706267830180c,0x160b3d0451602082,0x82c82082a7e0e3a,0x820b203019f7a8d5,0x2475415d5a5aa880,0x208001263849148,0xa455cd06fb63b488,0x94013202d002c9d0,0x2c844bf0a5a6074,0x36ea28c2ddb9f6c7,0x6ea204059020201d,0x103a480f6c1eda29,0x307b60caf83db051] := by decide +kernel
theorem a23 : Q 184 [0x9,0x529204c4b52b2492,0xca6f93ff22be34f8,0xaaf973d229049042,0x34482504b24a5c9f,0xf92df28f0ce64f5c,0xd229ce2c4b5693e9,0x9378efa7ba87a22c,0xda120cc814810537,0xc1070301ce8aa6e8,0x9fbb14cfc50d8a9d,0xe2ae78203da49a69,0xa90459a99a60702c,0x8301864924859977,0x43f88f54cdd98576,0x65bd98182826ba4f,0x701a4c664ce0de53,0x4648817503929902,0x499133f0414053bc,0x101a1bc2c119820c,0xe094c10192920812,0x9ce820825b579279,0x6df12b8e38ef2291] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 192 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0xe425f9ab7d5c7cea,0x11fcea135426e3d6,0x61f989b6c66dbd79,0xd4c610e631dead5f,0xcc4f989f3138983f,0xf31305fcdb633e79,0x3182c2713e7e6130,0x584e27cfce260ee6,0x37982c1bc560ceaa,0xaab20beae0d955aa,0xcaa9b64f60b69acd,0x959b57b3fb55957c,0x6d3057058ac1609e,0x2b9982c11c16abcc,0x1607eab57aaf3555,0x57c6abcd5c1aaf35,0x536abcc6a2516895,0x3a254e8944b28000,0x8d640001640002f0,0x805c28840eb07bba,0x37583ee77375b3d9,0xfdbbdd44476b11db,0x2c34d22311b5388e,0x5969a6911da06f4d,0x3488c09dd7403ed8,0x6595b67caca6c1ec,0xdf73b9b3fb77cad1,0xd2e941574b2dd0c6,0x74bbdd24d4c85d98,0x1d34d4cc0e070200,0xe0c9248cb3fb2536,0xf66fedbc7b2d9ec,0xb3fb288944a001a8,0x6eb202d12c158e,0x5738b8c4a2db4059,0xd0b90a21014ca,0x663b998d9bcc7733,0x1b67b4dbbcc688a0,0x5e282c8a08138a08,0xae8308a08aa9a682,0x6822b15d37914115,0x5145e75155155145,0x15d1595407c51451,0x45545b4a65360f66,0xf05bc782db3c16f6,0xe0b2982c07a80beb,0x6baf5b403f1007c6,0xdd5c7cf3684c578f,0x3ab8f557909ab8ea,0xaaa0301c53a8df77,0x37dc77c4f8edf603] := by decide +kernel
theorem a1 : Q 8 [0x3445cd398,0xaa9a28879bc8a20e,0x68a69ac554d54554,0xd05b2eb6cb1596db,0x156668a6b0d961fe,0xcb0f715a6682cd39,0x9a0b058ccd6d9cfe,0x6682c161de682cd0,0x59cfe6698c163335,0xb6682cd34d619a0b,0x34166aa6f2682cd0,0x598c27cd5416f334,0xd6682cd059a0b058,0x739aab0de6682c16,0x32516490c925924,0x32496490c5a490c9,0x2190c924924b6492,0x31249249248c4924,0x8639309249104b47,0x768eed1d84b8ced6,0x5725b77833a25b7c,0xf2d92c86432dc349,0x6da3cb6432190cb7,0x2d24b0df2196e50d,0x72585f92e10af961,0x75b2bbac763b64f0,0x8f19b4bb7782fa38,0x8788719c8b84bd0c,0x25e876926a6690a2,0xc1d34d3067838164,0x180c9248cbcbb2c0,0xe3b6875466c86d9b,0x2f64f6490c921924,0x924a2c92437c9246,0x2496490c93992da5,0xc925c64939924b25,0x9249248c49249cc9,0x849248820ed81db7,0x936de4db6336dbdf,0xd6dbbda68e21fad2,0xf887b41660d79a60,0xcf35178e70d64b69,0xfc4384bc4b374d34,0xf79371a16e6c359b,0x2486b90d63b60769,0xe4da79308719b4d9,0x5da6dded30574586,0x3a2c968b2585fa2c,0x97ab28b399cc968b,0x39f216e8b45aa730,0xa745a2f95755476c,0xe3b64f8983fc4d9,0x5fe63b0474492492,0x1928b24945924857,0x924804921927324e,0x6492492483492592,0x8b24e64b69725164,0x9cc924e6730a7245,0x39f2492051451db0,0x3b6d93db613edb19,0xb6d95eb6dde0b03f] := by decide +kernel
theorem a2 : Q 16 [0x3,0x10f10c15710e12f4,0x3097a190dbbdd24d,0x4cd21d083a69a61d,0xf070234e0c064924,0x6476cead56d0e20e,0x336436cb3fb28e97,0x4b19dacb74321763,0xba1da49a990e8660,0x74d35330381c0b20,0xc9248c9ed917f3db,0x43aa336436c8ed96,0x7fd2faebd2ed0598,0x79e61df98dd7730d,0x76cef4b3d763bad3,0x74d3dd0cc6e3471f,0x1a33e6c86b924358,0xbbeada68b4d261fe,0x336986da63b69b3f,0x8a3ae282c8a08e78,0xa4b0611411411553,0x4d045259a7314114,0xd1c7155145555197,0x145f45e45258acaa,0x37e28a28a292c554,0x5e4e628a2cec0e25,0xec9e0b1982defc16,0xde0b7b70580c51b,0x71411411af151608,0xd38a08b882c8a69a,0x9a73045629a284c,0xd19f1451555465c5,0x398aa8bcaa30e29c,0xc5545145098aa8a8,0xb15517115515fd58,0x93b4382c3bc161b0,0x5f6c0128d40d4018,0xf40a0251c8e40081,0x405a351795572eba,0xc6a3902f2395c84c,0x61c2150145157d59,0x8d26630198c66630,0xd82c76638d705660,0xeac5ad8a7316b60b,0x2ab1b8bad6e260b2,0xaeac5ad827317d05,0xccc164e62fe68228,0x22ea0b22822fa08b,0xb8a2de0b268268b3,0x822b3457cd155345,0x5cd05822b1751551,0x4517d1551555453c,0x5545d45545555797,0x155d7062fa2aa2aa,0x2aa2aaa8a38aafa9,0xb05160a4c5345044,0xfc5d41558a08be82,0x7b155044dd975b05,0x66282c1458ba82e2,0x60b4d16d5e29cc14,0x58be9cfe60b4d669,0x36582cb12f05b6cb,0x127658ab36598c55,0x9b2c47c5d45598a2,0x8be8ab315662aa2e,0xa2acc559acf262ab,0xab578be8ab315515,0x515559bcc559fbe3] := by decide +kernel
theorem a3 : Q 24 [0x462,0x3b658447488c4623,0x965a69a4476eb4d3,0x488d9d5d75db4c32,0xb46561b3db9ba6c8,0x5c36caf2b6cf54aa,0x524b1db2cb582b41,0x3c1386569dd0aa53,0xaeed9646ac135969,0x16c1b61761947b0d,0xcdd8649ed37bf61b,0x6798d114a1c50591,0x4116106114114164,0x554d341158b09a13,0x14114d142788aaaa,0x4ce28a2aa28a28a2,0xc22aa2b22aaebac5,0x1436c2e7b7370592,0x382defc164fe0b6c,0xf0580f1277c5df49,0xbfd77d75d7884cd6,0x2bf427e84d526709,0xfb8faaaa13f7d0db,0xb9edafe6647e1b6,0x579986df689ac97c,0xd6d3fee6c564ae2b,0xf457ea6c579bf4f6,0x6b99b0c93da6b315,0xfa2b61b4cf7ef8c1,0x648ec3f98ae66f32,0x3f35ccc56f335ccc,0x560b05b0da646e0b,0x798ac562b998ae67,0x3322f15ccc573369,0xf227c190fe0da5f0,0x6d2e42ee320f6af6,0xafc1b4be0dc7c81f,0xf783f9fcdc7c7ffe,0x783c1bcde63eef37,0x98b0184824b2610c,0x1881744964c4e589,0xcb0eb9236f013142,0x62808f783ab05262,0x2e3304360b3fe870,0x3a43a99a43a9dee9,0x210f5334a7520e84,0x3d4cd29c3ce08e7e,0x7411af064208c7c2,0x1c8653216436cb1b,0x89fb438878cd967f] := by decide +kernel
theorem a4 : Q 32 [0xb6f9e5b,0x2590c865b84865b6,0x8f2d90c86432dcb4,0x90c86432d96fd243,0x2596392e184addd6,0x5ceeb19f4e363319,0xb4bdcc068925b24b,0x6496c92592432496,0x9ac925928b24924,0x86492c8649221249,0x2490c925cfc92492,0x490492490490412a,0xfd467a8cfa71b459,0xfa2c668b78f01a2,0x8268b6b144bc8b84,0xbdea25a4953a659d,0x45a5a6594b81cb2c,0xe641d9d74a9fd01,0xfa33e9c6fd20f546,0x7edcf101edb16fc7,0x3f9a692e2d7da1b3,0x63990e1b34d0d78b,0x70d86b364a6a2cd6,0xd1f21acd653f3d84,0x335b478cc66d38db,0x4c81c663369dcd86,0x8b0cb3f6d8b1e033,0x4ccc9712f680cd0d,0x7a4b8e7059a1af49,0x722c514545f30d70,0xd7259e9ad363319b,0x4e36d31ff058cda7,0x736180d8633c4aff,0x174adfd2aff5df5d,0x2a709ba6b159add3,0x594fba6b57dc7d4d,0xe2aaa6b5589d89e0,0x5e37331f76276279,0x9dcdf60358aa742a,0x9d0aa742a954d296,0xd964234b6cb22875,0x89dd65a45b4252f0,0xb0bc2d7e4be44e1b,0x65785b3dd4753a90,0x55d4c874319d4ef7,0x49218669a9074d4c,0xd3038126f0603249,0x2321b6585cf6d7e4,0xae43ec86d96cf651] := by decide +kernel
theorem a5 : Q 40 [0x9,0x2d925b2492493972,0x4924908e3c92d925,0xb24e6492c93990da,0x3c925e399ac92492,0x49271cc939924924,0xe449389d8263319b,0x6c66db8dd6c93eb6,0x33addccc68a49247,0xfaf796751bfa2da,0x39a58dc9234d9d60,0x9a09ae4e78dcb04d,0x5b8dce9ac84dd7b1,0xce84dd68a2c38db0,0xc66c33d87b8ed87a,0x331a229bb8a09b78,0xa08a430496282282,0xc9a09a08ac5219a7,0x314134d9c1145148,0x62a2d535f1451551,0x45145358ba8a4315,0x5175458aa8aa8cc6,0x7d38d82c91c16330,0x58cc16f1e0b01e26,0xaf8ba69fe9a3faef,0xae84dd358afd099a,0xdd35abee3ee3eaa6,0xb33757d4da6d76bb,0x6b78dccc8fc3bc1f,0xe67737da29258a46,0x7f81cb3aa1413496,0x72ceae504d0a134,0x8bc133599ba5ca2f,0xb96756a28b9dd88,0x4dc60301b0d26c31,0x9b0c8dc1613ec38d,0x73181fea65fadaeb,0xd6d327c4c7f1b757,0x1f3cda131584edd5,0xc7aabce2e34d84d5,0xc755550180cbdd46,0xfb6277d91787383b,0xbec07887927a5c6b,0xd8c5e187cd3dc7b8,0x6bc60f9864371fcd,0xb61c6f30f10e34d9,0x75b84bc438c369c6,0xf18c86dff987986c,0xbe9e6dc61b4dadf3,0xe1acc733c636196,0x7c65cd1878c71878,0x27197186cb59b2cb,0xff18e30e30d865ef,0xd70d7186c32ef86,0xb61bec92d925b248,0x6496c921925bc6b2,0x4b6496cb64925b24,0x9249089249249271,0x249249389249c4ec,0x57f2f4e519cbd321,0x9138cc6643b980d1] := by decide +kernel
theorem a6 : Q 48 [0x24945924a,0xf92492432496492,0x105c93992492cb64,0x9cce67de4834f5c9,0x24921928b39a0792,0x49a49249a77e4924,0x324e62537d04a8fd,0x75b8dd6dcdeb6c9f,0x5b49d6d9bd10196c,0xb65b2da0390cffc8,0x65b94fdcb65b399f,0x79ce5099cce6432d,0x9acb643399db9ce5,0x35eefd6e3f1b71f6,0xbf68764f71f49a28,0xa2dac5248f9f41be,0x59209a2d9a139273,0xdf45bc1321b73a2d,0xa469ebac13413cec,0xb8dcb2c69ab6ddfa,0xd871b61c6d86d7ed,0xec9ec366f31a228,0xa28279e28278e282,0x2822ca0baaa6cd04,0xd3bf04d3b7345345,0x94d098a2aa28a28a,0x2fa296d568f14554,0x545a2c514594521a,0x8fd71b8d82dcdc17,0x9305b37acd159a4d,0x2c4945b4b2c96098,0x52a44a482250449b,0xb92b1aba41449197,0xe3afc03c93c4be22,0xe12fae69d49d4430,0x6659d52ac522daa7,0x4cb52a54ea397d32,0xc70ea504dbd12f3b,0x9a7a77038cfc187,0x3b9d74c9fd3a7f40,0x662f1b10f08ff6e6,0x9022aa4a2da07020,0xe09e061149901d20,0x24cbde0490490413,0x4704180c04104c7c,0x539f140661f1b149,0x5c510717b639128b,0x6d1a8b53321588b4,0x168b4095440038f,0x144000590ad16a0,0x5040e203c4067b8d,0xe233c4f6acc3e373] := by decide +kernel
theorem a7 : Q 56 [0x45b4ea58a497fa65,0x92c516c15512f04c,0x86d1e8b7b1952356,0x9ad8a09e072cb02,0xad94728ec351b0e,0x36c373759e4d86cd,0xe634494b7152bf41,0x529cd24e669a49a6,0x9273c490d1a13249,0x35234d46f14d3515,0xf026a4f9a29a6a1f,0x8b8d17626e745151,0x4597d3659ed9625e,0xcb49765b07a2da48,0xf492487c8ff96c52,0x3ba2da09a09a2de3,0x59a73c4341348d46,0xf5b15ce372c135ae,0x34d4375cec704d14,0x586d6ec33d8938ed,0x86880251a800233a,0x757406ba8d472023,0x501c894de60fd17c,0x4ab9c5c62500d457,0xb91ca35046a2898,0xd266344c659e633d,0x88f8ecc7a3901141,0x889e0c4470602ec9,0x4573b36030125c25,0x832424b361a87f0d,0x437341c4de410456,0x820ba0da2b75820,0x8ac1741c51456693,0x2ff19accf6b3c9ac,0xd9fda60ae5b2d92c,0x86432dc2f9e5b2d9,0x6c86432196e5a50b,0xd07c86434072dca7,0xce43259e792e521b,0xaf76ebddc6e36d0e,0xc9ed2ecde8a249cc,0x925928b2496490c9,0x2583e925b2492492,0x1924b219248884e4,0x9249249ff9220dc9,0x2492412492413c72,0x413ab43ebbb8dc6d,0x16d7e8b68745b37a,0x28a2dac5628b60c9,0x3a2de21a2da4952e,0xa17e884f9677d490,0x5d63f7596072cb02,0xadbd47df5c6fa7e,0xb5fb43e4fd60f751] := by decide +kernel
theorem a8 : Q 64 [0x2d96cb6,0x5b21a2c865b4f7c4,0xb65b39a7796f92d9,0xce6432dcb3b0990,0xce7c84e535a3eb71,0xf5db8fb0bead81dc,0x7d14510139c00009,0x94a0b600e40e4738,0xb64300082bca5073,0x165c845a0a50734,0x7d6db01b6d85db6c,0xedb299ac07c80e5,0x96d66d95985d9799,0x6d9dca2b95d96de5,0x5f5de5d65db51f5f,0x2c67ab607e594f36,0x8cec3600003200a0,0xa9416c00072105c8,0x2d8000aa8aa50730,0x5c51682941cd1f5,0xb6c66db6176db03b,0x6ca6a9ef917f45b4,0xeac516f7a8978868,0xb79d9524a9d32cea,0x7524b75923d6581c,0xb2c082b6f527eeed,0x27d3f5afd263bf58,0x3dd45528b694d96a,0x508d16e97cf54a5b,0x65a9423a533d16d2,0x5fe8710f10d16d2b,0xd648759d48cfa444,0xf52ea7530a6fc289,0x8bf4c4fc770b07c4,0xe928966a53499dca,0x52612e69a6898e4c,0x4907124324947f8,0xeaf24888f240535c,0x144c3fa609ec1558,0x2c1e25946a351689,0x641f8953a2512894,0x472a67ac98e80,0x2c80094e123b85,0x1051d45d45d49983,0xf4dd3d89b8edd60f] := by decide +kernel
theorem a9 : Q 72 [0x6a,0xab920928b2411553,0xc917124382b24922,0x8392a3822a428aa3,0xe28aa8b811591455,0x45145c28a0b22e74,0x5151519a33343668,0xb39a0334a682694f,0xd1cd16d16d3b8a9b,0xe3982a5f886b1492,0xc0e5949d5a90aa3e,0xb62b5c2e5b1f536b,0x5c28aaad763b1477,0x66b5d9ac362be3b3,0x5a2922da2da4ee07,0x25696d25174b0396,0xc54a90aaad8ac70b,0x96c56b851594cec7,0x626b019ed266b019,0xacf60b1d9aca7880,0xe9a5d761861a69b5,0xcaf109c30c34c34a,0xa13f5378fb8c2cc2,0xcc30e6d145473319,0x8a78ef36539586e4,0x410642092e320c9,0xb22c0603210602e,0xc94582c155141667,0x20820820ba0b2082,0xba0b2aa27b4982c,0x66a9ed579754a6c9,0xec92d925b2516496,0xc92d90da3c92def4,0x92d925b2d9249249,0x24e4492492496c90,0x9ce4924924895124,0x840921a8790e51c8,0x63321b0ba2d81c86,0x53451db680cd9d21,0xeca0fa27be9a4b8b,0x7059a33b192e2dc1,0x45d8c94545c92584,0x315fac063315b0be,0xad81c57a3f51f512,0x4e64924924a2c921,0x925b249507149399,0x2496cb649cce69de,0x48e49249248649cc,0xe69fe49239349241,0xa490c9398e4df412,0x8faeb633adb0bd6d,0x81eb603ad94c0603] := by decide +kernel
theorem a10 : Q 80 [0x1016,0x408a03a29a02b6e0,0xa97a3f9ff8268e09,0x378234e0ac382b5e,0xc5a706030182c16,0x7a08a08a082082c8,0x20820b1f820b2a3e,0x9de8de7dea933aa3,0x2eaacfaaaffaacbe,0xb6eb6ac7e2b0f8db,0xaf3cda131584edd7,0x5555ff9c5c69b09a,0xb8eaaea8a28a4df7,0x737d86fb63b7da28,0xb68b68b69dc8b4ee,0x21a2de77d492d32c,0xea752557594fd658,0x1cb42b020adbdd5f,0xbbb018cfd617d58e,0xfdd1ba8d32ba7175,0x9861a6195cef1577,0x8618698559e954ff,0x7d537c7da6165976,0x18736c6e8eec0633,0x6371de6ca72b4616,0xe3a29ce16c12dc64,0x121c2582cf22c060,0x3210602abf0582c1,0x54bc51602082082c,0x820820b20b2082ae,0xad1dd80c66ab0bab,0xab54a6ca293a892d,0xa44a24b64a4aee4c,0x2494814b3a967429,0x524122545c2c1310,0x2595bf28f0cf06c1,0x1de29a2da7524a97,0x559f455fc94aea49,0x69924a8eb293ad8a,0xe70396755b81ce82,0xce773bea3ea20319,0xfa7b16f1dfba3751] := by decide +kernel
theorem a11 : Q 88 [0x8c01804230,0x4bfe95dd2fba4b,0xf472f837d01ba496,0x292fbe996754ab12,0xda4b4c95a5b48d58,0x2697213c0e59d56e,0x704c1673bb109b8,0xd5bd43d86a3618cd,0x8651eb3c9b0ee663,0x441416bf2f7aaba5,0xb9bb9438ebaeb817,0xc912948392990024,0x5a75015e70553d2b,0xd07c136f0473c15c,0xf0409f6926a66981,0x1669a99817703816,0x41924324653fd27d,0x3d535f6577d91bf,0x6407c55d71416450,0x573c504504574184,0x554d341341158a09,0xae8368aa8a28a734,0x58aaaab3e28acea2,0x8a28a2baacac5645,0x14509f22ba2aa030,0x1a4ba4c16330593f,0x82c1bc16530580c0,0x10400016bd2e3a5,0x3f491e8d5d13b8db,0x863a597128026405,0xa005909405908b4e,0x14756fdd53748740,0x774d3c6bc2fdd58f] := by decide +kernel
theorem a12 : R 96 3 (p [0x45b752,0x4953a64a57524b4c,0x94a5b497bd65c759,0xd5ce072ceab7039d,0x56e773beeafd499d,0x7f4fd2971ef1dfac,0x1eea34b7bd2ebb0c,0x30d34dada3f15ff8,0x6186986995af3fbe,0xadfe3ee30b2cb30c,0x39b6374dfdd9d397,0x386d95f36d9f2b46,0xae0208321049673,0x80c90a2c580c0642,0xc05d928b0582adb,0x8a0b22f20820820b,0xa0b20820da4b05d0,0x5957569aed0e73e3,0x35436a8ed567f651]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 99 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x3a74,0xee90fe213c5d217f,0x483fd77d4dba40e6,0x3417318ffe2fb74e,0x9fd99b4cf1fd3b77,0x4e9cc6631f731b0c,0x7bcc6c37d98c79fd,0x59fb8fbe3c5c7eac,0xd663bf8f2fd4dfa9,0xb45114fe9a439ec2,0x1c7690e64e7fe7fe,0x7fe74e3ae76e39e7,0x6e74f3b1c7417417,0x1bf3c74371b74174,0x3f1aff9fccedcffe,0x667fe76ff31a7f9c,0xecedf77eb8dc6d43,0xcf5ce7cd9d43ce1d,0x1442633e133ffc53,0x613c465cd631e6bc,0x4d69bc461c26fb31,0x8bf98f161accd78b,0xc5df1e584df6137,0xd82c5bcc7f335bee,0x662ce137db0c166b,0x99adf613899ac16,0xc315f05bccd6fb35,0xbedf62ae03018a7c,0x6d3fc37c1fc0fd3f,0xee67fe28e7fe74e2,0x7e76e26e76e74f3b,0x12f4173a74373c73,0xb73a7127f1a1bfcc,0xedcffe66fb3b7f98,0x8ffce6733117198c,0xfa71b50f0d7198cd,0x43ee6034503c43d3,0x69bcd883e6e579b9,0x587fbec3dff7fbcd,0xcaf36fce1df33998,0x73bee66fbcdbcde7,0xe3cde6c3665e7b3d,0x70df0d70d9b7bf79,0xf3a4fa22b0cf5555,0x590c75706c85faac,0xaa9b642dc16d359b,0x2b33c767f6ab2af8,0xda615e0b1582c29c,0x57330584f82d5798,0x2c25d53c755e6aaa,0xaf8d579ab8355e6a,0xa6d579847eac21ce,0x7c1fc666fe1b37f3,0x973b7077c1e0f067,0x5e0df833af71833f,0xcc17cf1cebf0675f,0xcb057f9fcfe609ff,0x379823e0f07cb79b,0x8de63b31f1d9b381,0xf8cdb9cdbdb7d01c,0xdd19d817b8dc6e3,0x75813a6c07d36eb8,0x980bf2dd7e3fda6d,0xd71389807ccdf600,0xf13f1bcd36e379b8,0xca653327387b9dcd,0x27cf9ce5d01d27d1] := by decide +kernel
theorem a1 : Q 8 [0x1,0xa8945a254e8953a2,0x512ca00023590000,0x59000bbc22cf0a20,0xa3a62ee953ba43e3,0x3e28ee88786783bb,0xa05e23b588ed961a,0x691188cefc472cb4,0xd3488ed2ffa69a44,0x65ceeba58f6d30ca,0xcc3e5653e42e3ae3,0x2e27e18e0df2b027,0xd2e941574b2dd0c7,0x743bdd24d4c85d98,0x1d34d4cc0e070257,0xe0c9248c983b252e,0x41e39e31e26ec883,0xb217ec80f8944a00,0x1a805feb202d12c1,0x58e572ebac5a2db4,0x59000d0b90a20a1,0x4792b98cbdcc63fe,0x6317f3187bb4c17c,0xc602e29778a0b228,0x25ce2822ba0c2282,0x2aa69a09a08ac574,0xde45045545179d45,0x5552b71451457456,0x552df14514515d15,0x527f2471f71bf058,0xb782c3bc1614e0b2,0xd705807ea59fadba,0xda58f895fe36ebcf,0x3684c578f3aeaa95,0xbf213571d71549dc,0x8fc7bc6ddf62cefb,0xe709f04f7d957bb,0xe374a9f17de27ff8,0xa0bbb2b4d94ffb33,0x64a5fd4377536132,0x8fc5df59f5df4a1d,0xd7584c264fe2b359,0x3b84cd64deecefd5,0x7dc7d4de6c99f171,0xfaaaa4bf8b8fd4df,0xa9b47760319ccc36,0x11e3b9994d05c95c,0xffce9cedf0676e74,0xe49e9b4174172473,0xc743723f41723741,0x73b7f99db9ffa1f9,0x17becedfe644efb4,0x3f99a3eb018cd43c,0xcbf5663ea1e53451] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 16 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x9d87f71b8dc6,0xeb0ee9b0de9b75c4,0xc33f2dd7e3fda6dd,0x7138985f99bec2bc,0x4fc6f34db8d36f30,0x9e11c1f83705e09d,0x381f02e03d03807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R := chunk B p10u2d8 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d8 i n := chunkSafe noNext ok
theorem a0 : R 0 7 0xbc1782f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk B p10u2d7 p10u2d8 7 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem a0 : Q 0 [0xb81701e03c03807] := by decide +kernel
theorem a1 : Q 8 [0xf00fb0401c007] := by decide +kernel
theorem a2 : Q 16 [0x3e07c0f817] := by decide +kernel
theorem a3 : Q 24 [0xb18370,0xff6305e1ff037c0b,0xd027b18270fe487f] := by decide +kernel
theorem a4 : R 32 5 0x58c1b82fb1827 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 37 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0xc007,0x8240380700e4924a] := by decide +kernel
theorem a1 : Q 8 [0x13c01f08e,0xfc1b82740bc1392,0x1c903f80be92007] := by decide +kernel
theorem a2 : Q 16 [0x239207c2b8170aef,0x7c1b84f03e8303e0,0xfc1784f59e55d387] := by decide +kernel
theorem a3 : Q 24 [0x920,0x4e06e49209d1382f,0xd8c2fa44cc7b1807] := by decide +kernel
theorem a4 : Q 32 [0xdf80070cf804f103,0x7807983384fdb007] := by decide +kernel
theorem a5 : Q 40 [0x8,0x706e1fc1787f04e1,0xdc0f87702e01caba] := by decide +kernel
theorem a6 : Q 48 [0x27c,0x97427c4b8770ae2,0x3d04f0ee11c4383f] := by decide +kernel
theorem a7 : Q 56 [0xf8af15e0,0x78a713e29c4b897] := by decide +kernel
theorem a8 : Q 64 [0x209e0,0x5783f17e2dc5f8b7] := by decide +kernel
theorem a9 : Q 72 [0x2af2411e2fc5,0xb8af81be2419d05f] := by decide +kernel
theorem a10 : Q 80 [0x49,0x571ae55e49225719,0xfc344cf8cf2467a2,0x60c724ab8c72af24] := by decide +kernel
theorem a11 : Q 88 [0x45de3bc7fc5de39,0xc7ba5df10ef990e7,0xcbbf0dfcbbc6f8d7] := by decide +kernel
theorem a12 : Q 96 [0x55c048,0x15700919e4957921,0x255c7f9255c7b807] := by decide +kernel
theorem a13 : Q 104 [0x17792783bc8fc43,0x9c8baef21e86f907,0x21e35c838c7055c0] := by decide +kernel
theorem a14 : R 112 2 0x938ff23e49c7b917 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14)))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 114 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x180001230,0x1892492401f12493,0x80000830010c0624,0x38800048d80c00] := by decide +kernel
theorem a1 : Q 8 [0xf800f000802e003,0xf6d3007e04a801e0,0x8181040030000000] := by decide +kernel
theorem a2 : Q 16 [0x807e0820820,0xc80ca41900dc1041,0xea4106017e2613,0xb6005e4844938f3f,0x60009c09c00fa017] := by decide +kernel
theorem a3 : Q 24 [0x13e084,0xb84784383f81b83b,0x83782f8090606e81,0x9c17c9057809e08e,0x6041418392076db,0x6a76da603f037db2] := by decide +kernel
theorem a4 : Q 32 [0x306f921afa461,0x9eab04f5e460820a,0xc1041281dc15c31,0xd5617f0104f002dd,0x5615fa406f0410a7] := by decide +kernel
theorem a5 : Q 40 [0xefc1c,0xf639b07382082082,0x890758c105000830,0xff4c1603f8b06f8] := by decide +kernel
theorem a6 : Q 48 [0x308b887ed3083ed9,0x492037ed83ff404a,0x81ee0cfb6c4c276d,0xb07b86f82fec0958,0xf3e020e819f2404a] := by decide +kernel
theorem a7 : Q 56 [0x78a3e592c8,0x9076583ff444c0a7,0xc4920e81de27f249,0x22117901fc4dc4bf,0x6821f309388fe04a] := by decide +kernel
theorem a8 : Q 64 [0x16718f07718717,0xf06f16f1819c5dc0,0xb7920be201572415,0xe0b3c15f80820827,0x8208ab804714f418] := by decide +kernel
theorem a9 : Q 72 [0x2ce34,0xe16e2be34f01e15e,0x48bf9df9214e0000,0x27d4dc65d4dc0012,0xe2ce11e2ce061ec6,0x2ee32e33ea6f853c,0x51c21d7bc65c207f] := by decide +kernel
theorem a10 : Q 80 [0xd230e,0xfa99eb8208208250,0xab800fc492806f93,0x906b80b8a9867815,0x70c72463e03c90bf] := by decide +kernel
theorem a11 : Q 88 [0x157418,0x10978cba0c0423e,0x9eb8ab88b83a03d,0x7c32f2087c9b0ab8,0x107000db2c912822,0x68605ff60ff27138,0x1c916fc1ee0902f] := by decide +kernel
theorem a12 : Q 96 [0x73c21b71d7039,0xe48d7c1c71b7d36d,0xb0e3e435fb0270df,0x8d781b7046bc013f] := by decide +kernel
theorem a13 : Q 104 [0xfb8f78f38,0x544901f8efa037c,0x92db6db53891cf1c,0x704a2b8eb8dfaf7a] := by decide +kernel
theorem a14 : Q 112 [0x22703de0de43e42,0xe41e40f1001f0578,0x3ff2030104104f04,0x10407c0238f78381] := by decide +kernel
theorem a15 : Q 120 [0x210b8230208f,0x384fa23722f012e3,0xfe40e8308f1ff227,0x20f046e47ea6f631,0xf7c29e37e10ebde4,0x6e81fc8bc0ff8077] := by decide +kernel
theorem a16 : Q 128 [0x1ef27077923d,0x4d123a41ce49eba0,0xd75530cf003e031c,0x7fc05bc21f046041] := by decide +kernel
theorem a17 : Q 136 [0x7c012f449e4,0xc44a1272370847c1,0x84ae03e22e0e5093,0xc8de410fd2401f02,0xe43e4eda6217c09] := by decide +kernel
theorem a18 : Q 144 [0x10410,0x403e2ae897c7dc97,0xc7bc0f3ab1e428e2,0x7e912b930944a137] := by decide +kernel
theorem a19 : Q 152 [0x4de43e4ce085c9,0xbd13390790392492,0x4a1240703a441020,0x21ff1674810080a2] := by decide +kernel
theorem a20 : Q 160 [0x58c10410483b4cb6,0xc47e12277433e820,0x10423237197408bc,0x204beb0201138c3a] := by decide +kernel
theorem a21 : Q 168 [0x1,0x9a62978249262978,0x1947c0c0fdb3c928,0xf249049c48209208,0x208250e7b87b0410,0x41070320070919eb,0x82082082093fc857] := by decide +kernel
theorem a22 : Q 176 [0xa7f62a7c493b629,0xfdb007ec0958f3c1,0x28f258fd58ca3c9b,0x1d8ec608208250e0,0x82806d145461be03] := by decide +kernel
theorem a23 : Q 184 [0x1c10110,0x41b3ef443dc07c38,0x5af0b1cb3d163a27,0x5e57e1cfc324afc1,0x4104940104adcab,0xd12a7e1a297e80e5,0x5e97e53e8a280fc3] := by decide +kernel
theorem a24 : Q 192 [0x32d26307c12,0x489055fb06f52d15,0x1e0ffc03041c5df8,0xbfcb9c19a62f72ef,0x8242df9019a69049,0x2177c8962efdb4c8,0x9d8b9cb7f4da644e] := by decide +kernel
theorem a25 : Q 200 [0x1eb83890,0x4104104c7cf677e0,0x820820e2d7c0e85a,0xfa42603a167e9213,0x317fa262e75e26fc,0x3c5ee8987a224fc3] := by decide +kernel
theorem a26 : Q 208 [0x50d578bc5abf,0xe2cc9d56092a724c,0x9f14f800018004e3,0xcf026b1d8c140826,0x3e0820cd0f5f4924] := by decide +kernel
theorem a27 : Q 216 [0x4d8c00002d74354,0xcb3d2409523a99eb,0xe041250051eba492,0x465e00065eac6800,0x8141024fe8020924,0x95786cc9d1457743] := by decide +kernel
theorem a28 : Q 224 [0x3080bbc1d632,0xe7046963da485bf0,0x1da864c909240184] := by decide +kernel
theorem a29 : Q 232 [0x3d749604a48cfc,0x55c1838381eb8334,0x3d7c66f24926d32d,0xb24812a46ac6920a,0x4782b1e072db2da6] := by decide +kernel
theorem a30 : Q 240 [0xb14f8,0x581cb14b9a7928a3,0xf1a780d9f7a238e0,0x329a3d7491292347] := by decide +kernel
theorem a31 : Q 248 [0x40e4,0x81bf97b9b79c3e06,0xfe5de0cc6ee5ce0e,0x531b7890b7e16b9b,0x3e2cf35fc6cf8b1d,0x235f3572515fe357] := by decide +kernel
theorem a32 : Q 256 [0x48400000000,0x62518be38f4,0x4a30fc70e03e60e8,0x159237f2ff37738f] := by decide +kernel
theorem a33 : R 264 2 (p [0x1,0x2482084666e00000]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))) (A (A (A (s a25) (s a26)) (A (s a27) (s a28))) (A (A (s a29) (s a30)) (A (s a31) (A (s a32) (s a33)))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 266 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0xb82001a,0x8035527a89005e01,0x4100000110000,0x8000100013a8801a,0x80018800000008a2,0x7c01320005c00,0xb2001e02c8400746,0x40202888a03a29a4,0x8000003000003e04,0x4890000000751003,0x5010a80081650041] := by decide +kernel
theorem a1 : Q 8 [0x200101f800,0x7ea20000a2000,0x3ab2814010400040,0x32000c8000080002,0x801c0000000,0x20800e120920,0x101ba09441418018,0x2d40000de0448804] := by decide +kernel
theorem a2 : Q 16 [0x3a0400000610211,0x800201f01d180000,0x124000000040120,0x2120108460,0x805c0004600409,0xe000001800011c00,0x460018211800000,0x2000020000004012] := by decide +kernel
theorem a3 : Q 24 [0x124a00,0xcf26981274589c81,0xbe405f9244898904,0xa081de4496a01d4,0x37aac1028d40281,0x283051415c51410,0x670602f830180c16,0x2282282282b820b,0x2082082082c83aa2,0xc105d00000000000,0x10846000809c0000,0x4f510000510001d,0x595a8d5028020800,0x23590002] := by decide +kernel
theorem a4 : Q 32 [0x49264254,0x712a124847c2640,0x4c04c04108f42817,0x2e828a28b85000,0x214a000103,0xb843840007f40de0,0x924833e90952980e,0x25424907f9017f02,0x60241041fd0a05c0,0x5d05145057c2a0c5] := by decide +kernel
theorem a5 : Q 40 [0x202,0x28e27e2c045040ba,0x8b10228a28254059,0x44dc4bc11451278,0x8a08a28a08a28a2,0x8a28a288f88b8221,0xe20e287f87b8a1de,0x28738a1be28a2ea2,0x8ba8a28a286b8a28,0xa285b8a28a2a0c10,0xcf06063830180c16,0x2285f82282285b8,0x2c82082082c82cb2,0x82ea00853a122d0,0x15b409fc84929820,0x1fa4a05782093003,0x6853cd027e007124,0xc88f90009700008f] := by decide +kernel
theorem a6 : Q 48 [0x2c0457c104104104,0x6bc67c41c33d0609,0x5056603019011d78,0xc060bfe0ff92492,0x250e78e3e9831e6,0x837fa0db8d7cd30c,0xbcd055e0a3c1370f,0x79107001e7be4a41,0x15f0740c7060301d,0x19053c3be4910d3,0x820c0603067f4197,0x901044fc39e48095,0x223c580c244bc118,0xf0410410461c1401,0x55781041670bf82,0x2ee2e14514114516,0xf0450451459c504a,0x82be08ab8a78b050,0x59141145d4504514,0x50d71450bf145145] := by decide +kernel
theorem a7 : Q 56 [0x1018978971,0x60205d4914515062,0x8250228240eab145,0x1a8a08028a0c1451,0x45418a2c04112693,0x334987ff41f7924,0x807f20b0180c8083,0xa483df24887fc191,0x8b05141141141145,0x1415c504a80b208f,0xb8a3de28a7b828a0,0x8a08a28b3d145145,0x145141060236e08b,0x8110f064f419079c,0x19077c193d04104a] := by decide +kernel
theorem a8 : Q 64 [0x10041c99c,0xa830007fa0c97c9,0x5c93c123a0c11fca,0x8dd5644e04484c4,0xe3ee1ee8302ca9e,0x1ef008bc1044eab0,0x487390f8242e083d,0x5600290045145143,0x7c51410492420e4c,0x4e88380cc4e9225c,0x92481e0800e4c04c] := by decide +kernel
theorem a9 : Q 72 [0x10a9c925,0xc851c42a7558249,0xc04fc929f84e426e,0xdeaf625e294baac,0x5918b23bd8248a85,0x1451449c9140ba92,0x2a149150a08fd564,0x3e2947aaca1c47c0,0x4521700a4213faa,0xc9dc1808222e0820,0x8de460514526f10f] := by decide +kernel
theorem a10 : Q 80 [0x1613,0x150988a5c10461c,0x904020ee0c041241,0x408323264629248a,0x2822b24817524124,0x5048a832bfd2317f,0x4c55306131022ee,0x106a464c8d0248a8,0x51452b724502ea48,0xa2a0d0b88a48a850,0xd4f54c0b85040ba,0x8a28b3a146a0e485,0xc28a83c29287fd15,0x7806d055eab0051a,0x805200c145057145] := by decide +kernel
theorem a11 : Q 88 [0x9a20e025,0xcf812745a25c9c8b,0xde41c7260803e4c5,0x2177973c07407441,0x16fc837e842d79b2,0x40830184d0d11bc2,0x64859ea0208db920,0x80405c9050249280,0xd7804b1d568922f9,0x99141a704857824,0xa19f04853c93498b,0x1c9cb138a9d113c8,0x32e4c1003e12438a,0x409f049250b10c78] := by decide +kernel
theorem a12 : Q 96 [0x67e850,0x66eab04987830132,0x7524d20336863f34,0x31792494a264d8cb,0xc190167193e863f2,0x20e30f920260262,0xe28261e2a1451541,0x4514514514514514,0x5d66859e4e8ab00d,0xb81c4e189a1826f9,0x77c984c02f26082,0xc80a057e8c1c1041,0x1d7401d41041401b,0x4191241977820939,0x123c4b93917f8e78] := by decide +kernel
theorem a13 : Q 104 [0x19833e4901d94,0xc6ce6bf2063e9a49,0xb0209b38a0c228b8,0x590c828b20a08a29,0xab8a28a17e28a082,0x6bf90a28b85145c2,0xc357145142dc5c28,0x269eab4499fcc4ec,0xb19782645c125193,0x82645e49a4c69e4e,0x8b13b233790c7c99,0x20806f0921c5248b,0x9a3a33741031741a] := by decide +kernel
theorem a14 : Q 112 [0x209d78a05,0x1451451453a704e7,0xc1397428c05d0514,0x50df145418a09c79,0xc39bf8a051451451,0x66d8590592481af2,0x1abc074501d0dde4,0xa661012283a03810,0x7436f501209bb9b7,0x8a2802c005171145] := by decide +kernel
theorem a15 : Q 120 [0x878e8e9c541755,0x8a23e81008a73f84,0x40f55c0740410445,0xf028304efd1c78a2,0x8a2887a17083a141,0x1501c50453ff876e,0x8c0827ee28a8ddc,0x3fd1f79f39ef9eb9,0xe7835f419e39df9d,0xb83af081bfac40e6,0x2e1ee8304d7f077a] := by decide +kernel
theorem a16 : Q 128 [0xc,0x9390bc124914504,0x5849145145bd122c,0x845248608448a0d4,0xf6145c85028a28b3,0x8b90d05927c28208,0xafe36780c8113855,0xe124926cf81db0a7,0xa13a9092509babd8,0x978b907d56283232,0x75ec524914514512,0x7c09145418a48a09] := by decide +kernel
theorem a17 : Q 136 [0x8249229231f8,0x5909c0924a0f8208,0x230f813817412410,0x48287e71e2c92124,0x8a0c0703a1270f20,0x264910ff128dfc98,0x5b9a404e437d05fc,0x942fa9820c270bbe] := by decide +kernel
theorem a18 : Q 144 [0x164c0a1ba478,0x208208ebe1018410,0x4105233820c2493d,0x784a43a3f8e7c254,0xa6028be0e254251d,0xd1be41c7c0980989,0x4072879f25330809,0x88ce8bf229483944,0x57906ff092020928,0x174143f24905d3bf,0x84c901046df02410,0x4c249435f913f444,0x7d89da13893b7c09] := by decide +kernel
theorem a19 : Q 152 [0x221,0xef5b4396408ba4bb,0x49b2d4a150bb6d80,0x204230004,0x7e4ed89241c490c,0x9da9260c4c16483c,0xf212483113c5250a,0x2a03824c25838514,0x5048292e0c447060,0x30182c0450450453,0xff04164104104105,0x907545820c241497] := by decide +kernel
theorem a20 : Q 160 [0x2e001c3a,0x5b84af06fe929c00,0x6ee8015200dbc694,0x2434bb6030946480,0xa2ec83c35a90c30d,0x90a2ec83d89247fc,0x9c0fe93ea44321f7] := by decide +kernel
theorem a21 : Q 168 [0x6942406928c90d,0x851761a5090184a3,0x2436145db048612e,0x482d4a145db27380,0x75eb680c58471676,0x61802350b25fa592,0x9bf8e9c87f6da02,0x9af3267ccecc98e2,0xe9a686614514e7f0,0xa42e2c9ec927a925,0xf841211840049048,0xe5c83d257814138f] := by decide +kernel
theorem a22 : Q 176 [0x24a2e943,0xd60a7df208461040,0x468041208fbc97d2,0x499e924139d2d920,0x91f392ba499e8469,0x41d64efcb3bf24a2,0xe949d47f29f7c92d,0xd654e493e7be8d1c,0x93c25f6aaf4945c0,0x4108c20024804233,0xd72474a1e003cf09,0x2678400490408091,0xe391fa4941c20024,0x8257a58100efc8dd,0x9fe93dd3bc03b7] := by decide +kernel
theorem a23 : Q 184 [0x208460042,0x3080092090a2a251,0x6c9009250a092512,0x5b2504854108c208,0x8c0092090145408,0x4ff070146a0a141c,0x28a80e28a28b8243,0xd70d8517641e00d,0xa13dd5600a3500a4,0x1828a7fe28a28a3,0x4a3689612e030950,0x11a590cb253a3f72,0x67db4fbed8694240,0x6128c904b5228bb6] := by decide +kernel
theorem a24 : Q 192 [0x5801,0x284b000892890014,0x51411a8890981052,0x84610492fc20024,0x82482e51e9128b64,0x80492850492894df,0x25048540492029ae,0x224050459a44933c,0x20024821404903c9,0xfd124a04124ac98e,0x4a028094424a2400,0x5145045a22426041] := by decide +kernel
theorem a25 : Q 200 [0x1295e87e094,0x9032022924830138,0x95b0a4ac492a1323,0x4e04e90ec35ed0d,0xcafe49249e6c0c8c,0x9c09248a28248a29,0x5b8260b08a482094,0x92fc20108c200248,0x240fe55eb6d965b2,0xcb2d4e8ea427453f,0x821f6d86946480d2,0x49c6484d907ca5d6] := by decide +kernel
theorem a26 : Q 208 [0x4945d209061,0x8d24204924108d1,0xbc17ba482482c008,0x124a45b7bb6401d3,0x4d1691c4b25fa339,0x77e4b7ba49a99a61,0x183239a99a651705,0x17f025ce0c064875,0x34c8925f84804230,0x800820915cb7d000,0x40108c0011,0x6be253ff129244f1,0x26981274589c93de,0x4447264820279314] := by decide +kernel
theorem a27 : Q 216 [0xa9b83018a,0x5e0c060228b059e8,0x2282082c820b20b2,0x820820828a2886c,0x683476996103711,0x4617007107112494,0x125c0d2e59612e04,0x612ec96cb522a176,0xc83d86972c81184b,0xb25965a9150bb641,0xec34a32406128410,0xd923cc1f6492fd24,0x120c211a48202350,0x249208468fe0bfd2] := by decide +kernel
theorem a28 : Q 224 [0xda49a69,0xa90459a99a6f41c0,0xb20c061924a43921,0xda1d16d963da0a8f,0x813b0353c08a28a2,0x8a2a9f8a09176596,0xa60b16170270a81e,0xc29bc1599018b406,0x2d0f7909049412a4,0x52fca8e7b140a2a9,0xf8a28a28a28a0914,0xb40000010400828] := by decide +kernel
theorem a29 : Q 232 [0xda,0x49a69a90459a99a6,0x702c83018649248,0x4580c0555e200da0,0x820806d041041041,0x4082cab1aabece65,0xeb5f6683d9cd9ece,0x65eb5d51d07b3b18,0x20820def662ccb8a,0xa9e2a9f8a8317668,0xa2880c3683b17db6,0x996da06e228c2e00,0xe20e58bed903a2d4,0xcd06118b12c2e04e] := by decide +kernel
theorem a30 : Q 240 [0x48b0316c8482382,0x1fc241326cb2272,0xc0e40e5b22512812,0x802802b00425a43b,0x4c24b7b557924924,0x64781160a28aa9e,0x28a28a28bb4934d3,0x5208b35334c0e059,0x416619249214514,0x4061b41a3b6d32d0,0x3711461700710711] := by decide +kernel
theorem a31 : Q 248 [0x32c3928368a2a3,0x14701a3961d228a2,0xa30d89f80e070381,0xab386780ee3f6d32,0x57727457f90381a8,0xe063c01ca5c57704,0x104106206024c0e0,0x62ab78b031557c50,0xbf16e3c156706030,0x180c3d8b3d04555f,0x450450411182082,0xb20b2c820b29049,0x414080fe24a9400] := by decide +kernel
theorem a32 : Q 256 [0x5c74973d15bf4519,0x7f8c7e1a28adba32,0xff18fc34925c7489,0x4b4bfe472d7a28e8,0xc7dc35bf5b7062d7,0x830180c160a2822b,0x2282bb2082c82082,0x820b20ea8b04175,0x9b5f8b4e8a4c362b,0xe03a5abbe8b06d15,0x9f4455c074bcaef0,0x68acba21b14fa59,0x2b3eb2e09ec51452,0x45848a2ab78a0814,0x5c4114514114558f] := by decide +kernel
theorem a33 : Q 264 [0x5809,0x20c2602bfe082080,0x41041057dc1062f7,0xedb2315e886c69c0,0x7c388a2886c67c06,0x8edb65ef4b0f89da,0x6e228c2e0cbc01c,0x4765df5e7461bd11,0x7f01f0e645186f3d,0x8bb80f87977c1041,0x41041049451161b,0xc55d714f628b78bc,0x30da2a31ff44074b] := by decide +kernel
theorem a34 : Q 272 [0xcb31bec4a5cf,0x9a232968a8e06e0e,0xfc018a0930184af3,0xc80b3382cbe08208,0x2082082010416570,0x410410644993d8bd,0x186f4473c07c3db4,0xc991c9d189e228a3,0x71e00e52f099627,0x461f88a2a38c7f00,0x7297245c79b6cc6e,0x4c04368a8c14411b,0x704060d2d10da288,0xd780f8718bd89e40,0x587e030180cd3dd1,0x85e307892303c924] := by decide +kernel
theorem a35 : Q 280 [0x12492496c9,0x24904a58701b0884,0x42217654e3b07269,0x745151aecf6ab91c,0x8c1a98ba1228acfe,0x28285d88228a28a2,0xb47c0e070395f677,0x41c0f6da687f5a34,0x3c81c0e17257e20e,0x40e1fc1041064703,0x159fc5818acde2a0,0xc58182cee0c06030,0x187b04566f167a08,0xa08a0b20820b2082,0x82082ca51644c46,0xc551c0dc1e794b] := by decide +kernel
theorem a36 : Q 288 [0xd8e,0xb8e1b6af4515dd0d,0x16bfa1aaf178ba3f,0xc5e2dabd56a48d6f,0x16fc02500b6e04d0,0x357e884a7f2542af,0x922d7a11a9e02528,0xd3e0000353a88000,0x288000eac840a008,0x2000034fa880000b,0x1000188f66d7c2b4,0x6a81401041697420] := by decide +kernel
theorem a37 : Q 296 [0x952894812137ba4,0x9b9d79f605dc826e,0xfc2f6102a69c58c0,0x1634dce914a34daf,0x231da46c78104906,0xf688aa314f6295b8,0xadbe2d2d249b5f48,0xf2c92c2e5961553f,0x2cb0bb117638b679,0x292482081416a802,0x525a92d8ed7e492b,0x9e8b5ba28aec3743] := by decide +kernel
theorem a38 : Q 304 [0x584920c26200,0xa04128100001c3d4,0x4000144000590814,0x1020008902120b6b,0xde106d457a452ecb,0x1c7691ce0f49f8ba,0x3fc5aaf16e0e4928,0x98d2e0104104104a,0x4191a045880a292,0x815022a08549049,0x20abfd12099184a2,0x4dfe001680dfeaa6,0x80d623c0085400d4,0x568f0ad1aa150145] := by decide +kernel
theorem a39 : Q 312 [0x2c0490,0x6130171f04104107,0x504104104101c7c1,0xa9ec040591140745,0x34d430082482082e,0x2e28a28a28249400,0x916049d34c848238,0x7825416f64c40000,0x1a84100225ff] := by decide +kernel
theorem a40 : Q 320 [0x5990301d010416,0x1fc81041c8104001,0xcfc002d005a0008e,0x40059061712b9f81,0x32128b400b21280e,0x6f908c1e148e5ee4,0xf2020e80a1a2ca52,0x246074213b26bfd1,0xc5e62f1749f28fe6,0x2e2ad14510186d57,0xc3db4cb681b88a2a,0x38038ab94b149500] := by decide +kernel
theorem a41 : Q 328 [0x4d,0x2020e882777918fd,0x9225b6d32db40dc,0x45185c01c41cb178,0xa1fddbf6732fb3ad,0x741ecf69a1fd68ec,0xf367b3d9cad78839,0xb38edeecf2033406,0x687bc84964125914,0x8ebe492496c9249c,0x892492623c22490d,0x8f98dc994372a28e,0xabcabb2cf1da58a4,0xb14824b4cb04e7e9,0x2757c0cb37c8262f,0x72f58a4b4c9d52ba,0x93a7e8e8f9273f74,0x162759604105c9f6] := by decide +kernel
theorem a42 : Q 336 [0xdb6cf2f92d,0xb40dc45185c31f80,0x38530001a8000000,0xb100006f70a20cce,0x6a00025510b400d,0xee1e3e20002cbe10,0x285a811621016ef5,0x140ba010595d020,0x104140110fe00163,0x4eae914f0e94712e,0x3b48a512496b37c8,0xe1dc86fd57f9187f,0x58d274f48a77f4,0x8c4b8ed229449259,0xd1f2387711d57f91] := by decide +kernel
theorem a43 : Q 344 [0x6,0xd24d34c08b35334c,0xe05906492487692,0x69a6a41166a66981,0xc0b20c0619240000,0x23003a0208040000,0x224425e5c00836a2,0xbd2297669e3b4537,0x9fa4fc5d1fe2d575,0x3ef3e4920a264008,0x20820820825031e5,0xf2315e886ccbc065,0x388a2886cc9c07a3] := by decide +kernel
theorem a44 : Q 352 [0x34db6a660,0x4516492193613687,0x6408ba4d36cb5285,0xdb4934d35208b353,0x34c0e05906030c92,0x4861074d34db2c7b,0x4cefb6c0d8c5c2c8,0x64164145159bc516,0x6d941459249124b6,0xcb211ca56a56428b,0x9654cf6694ed4ed0,0xec81166996a70176] := by decide +kernel
theorem a45 : Q 360 [0xd36,0xc20a2c924324820b,0x26808323d7839020,0xabf820c04105d054,0x412bbbd7c0de9e06,0x3336729920bd3cc0,0x922e149848b85155,0xbe0a28a2c1459011,0x590663dab38d8104,0xf628308a28ba9164,0x320b26141150a2aa,0xf8a2ef74934da984,0x191cd4cd3420e05a,0x1c180c32490c9083,0x23981245848a28ac,0xfe28a28b05901159] := by decide +kernel
theorem a46 : Q 368 [0x49,0x91adb8c283016660,0x6480992294c7bfca,0x3db920ff245af129,0x8099238f6e2a1450,0x41045161145048ab,0x4e2c40bd3935fe49,0x2b3f534a129e9d02,0x72cbc48128869042,0x344e2412904824a5] := by decide +kernel
theorem a47 : Q 376 [0x9208241058461,0x65f7401094a006e2,0xbd1450fc06538fbe,0xaf3839f3df5d249,0x77c07cf461bc66f8,0xe85e532417c75811,0x454052451575e014,0x542c402045642e3c,0xbfbdfa318f4bf18f,0x33f2fe8bdba28c63,0xccfbdfe920b16fc6] := by decide +kernel
theorem a48 : Q 384 [0x51419,0x93fb833403b17bf7,0xa166d010667ff7f7,0x5204162704105f9,0xf0301ce8b3404180,0xa4082c3e0c05d041,0x602fee81066c264,0x185e3fbc894a41c9,0x4d8012307a920322,0x948394c0488c8fde,0xfcf24054a41ca602,0x4607808a80302ffe] := by decide +kernel
theorem a49 : Q 392 [0x1419,0x2fbf10667c2c8b,0x2fbf2004004165f,0x50185022c9817d78,0x820020b2b830184,0x142040327c03a303,0xf0de3348729a1100,0xc8effe8c0ba23347,0x729c8a4041ca407c,0x8c7f84c006d18af4,0x513c0653db4cb40d,0xc45151c44780394b] := by decide +kernel
theorem a50 : Q 400 [0x1,0x92048a813887a129,0x6141391781249396,0x189cb0292d4bdfb5,0x7a19dc094b5a1edc,0x1300000000000020,0xa50252026a70000,0x82000000a4019201,0xd0024800921290a0,0x9c6c0000413a8800,0x288000eac840a00,0x828a2886d25c07c3] := by decide +kernel
theorem a51 : Q 408 [0x5a02,0xc8002d020df20000,0x2d020bd6405b680b,0x2000ba85a8510904,0xa000046b2004c800,0xfbe137b8529414d2,0x1c369a77d76ef924,0x89248129257b4b52,0xb259b9d4d3832358,0x1880a48a2b6fc02a,0x1620814a4682482b,0x67482cdae12c9295,0x20920904812b24a5] := by decide +kernel
theorem a52 : Q 416 [0x4920846482504,0xb24a54825b04900a,0xfd04b24ad492492,0x4902524234904482,0x50482892b5241248,0x2412c92837492481,0x2924a0bd20846920,0x84682482494a9049,0x506e8904a0a0bd6] := by decide +kernel
theorem a53 : Q 424 [0xc060ab0426c961,0x52c902647820b248,0x2411209412c92952,0x90423482412c929,0x5209208468904a09,0x64a5000020ff0000,0x16448218c124122,0x41282096495b9049,0x4232502504b24a5] := by decide +kernel
theorem a54 : Q 432 [0x200,0xc924094812921161,0x2404a00004a0094,0x4014a00012596490,0x4232502521824952,0x92092a525b64120a,0x11d0c952920a25a9,0x592412c00004600c,0x211800084700002,0x3000023180423000] := by decide +kernel
theorem a55 : Q 440 [0x6f749308e6a66,0x6a7353353303817,0xe7c0b93832490ed2,0x4d34d4822cd4cd30,0x38164180c3249242,0x80282238fa82640,0xb0924184c401041,0x403aa0412812492,0x4984930904800000,0x200846004e1e30] := by decide +kernel
theorem a56 : Q 448 [0x952,0x9204a54abda5a959,0x24967575534a9490,0x57b4b52b24a04b3a,0x7aa9aa52c56d9211,0xd3295a95908c1992,0xb698e8f34d96292d,0xb25296d2db2c9d05,0x67564ee9243b0118,0x1181181180920065,0x4a00256a0fee139f,0x8580847000118030,0x846001b64b24860,0xe6eb6deed820745a,0x99a6a9c513f7b97e] := by decide +kernel
theorem a57 : Q 456 [0x252,0x3412415b3a250256,0x787096494aa46824,0x82b6744c04acefe1,0x2c92952092084648,0x2520824925fa0108,0xc2002c8280f77740,0x400000c108c01b6,0xd32d037114617007,0x10711dbddb2c0e8b,0x533418472389676f,0xdb6dee9269b53083,0x239a99b427c20e05,0xd9c180c324861921] := by decide +kernel
theorem a58 : R 464 3 (p [0x3692,0x69a6a41166a66981,0xc0b20c06192421c9,0x812800012880294,0x4cb4c2078f514]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (A (s a21) (s a22)) (A (s a23) (s a24))) (A (A (s a25) (s a26)) (A (s a27) (s a28)))))) (A (A (A (A (s a29) (A (s a30) (s a31))) (A (A (s a32) (s a33)) (A (s a34) (s a35)))) (A (A (A (s a36) (s a37)) (A (s a38) (s a39))) (A (A (s a40) (s a41)) (A (s a42) (s a43))))) (A (A (A (s a44) (A (s a45) (s a46))) (A (A (s a47) (s a48)) (A (s a49) (s a50)))) (A (A (A (s a51) (s a52)) (A (s a53) (s a54))) (A (A (s a55) (s a56)) (A (s a57) (s a58)))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 467 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x4babac4a001,0xa800975901cdb3b1,0x2ce456b975d62d16,0x80164003790b90a2,0x120000008f0010e8,0x1400b4046a000bca,0xab91a8e4217d4130,0x85405140128d40d4,0x3fa050128e4720,0x40a02d1a8bcaa39,0x2f2395c84c0ee10,0xa80a28000006f000,0xce81400007210280,0x128bcaab91aa1504,0x2b282605140000d4,0x2fa0500391c801,0x1a800b90390b9098,0x1c21554051401a8,0xd42a35000ae81407,0x2391c8e4040a0391,0xa8bcaa391c8bcaa0,0x71ca15014549248,0x9f81c134ce40474,0x92c0e09ae704d242,0x84d5c135ce385c13,0x5ce09a1551791456,0x407e037017ebc809,0xc03ea805c2600fe7,0x9e79098ac27cf3ca,0xa0074426a84f9555] := by decide +kernel
theorem a1 : Q 8 [0x507f8a,0x8a083dc5541558a,0x8a0ef05934d3413,0x4e608ac5345099a0,0xe7145155541be29c,0xc5545145098aa8aa,0x8aa8aa8aa8004a00,0xa7140000940e40,0x1c803940822b4483,0x980050a50000807e,0x4a04a0720041000,0x940002214a00,0x100dc0128128080,0x50a5000e400,0xd740a0000805e39,0x2de5d607201d46a,0xb509833c002d9400,0x9f5100350144000,0x75656a2d40a00820,0x720006381680a814,0x1400000000004a05,0xa010a50001bc0010,0x9d028005f800b71,0x2805780620014e00,0x8c520027d44008c0,0x25c021c2880205f0,0x1a03fd36b168205f,0xea02b813c03e010,0x40045018b86a0140,0x8bb480ad81930208,0x32104107020805c1] := by decide +kernel
theorem a2 : Q 16 [0x2ea36142,0x8eabc35c2d346a0d,0x1c81521b1a28331a,0x684bf1a69a69a68a,0x13f1416450426e29,0x2c184504504554d3,0x41149609cc504534,0x25e2aa28aa8a8b15,0x5545145e45258ac8,0xa28a28a4b1551754,0x58a2ab20a4928408,0xbc241fe81d810603,0x5da1314d8126208,0xf820843c19082093,0x9d04107b83210410,0x4149244829241242,0xacea492c0ef41728,0x2093820a4b992627,0x2d0124125e5a7228,0xa0c24125e9083102,0xee9e9a49a6826284,0xc500bc8d8508faaf,0xbee1c9a2f20d1c8,0x150a31bce3450663,0x4d0839b0d669a6e3,0x4d0739a68a117141,0x6450421e292c1845,0x4504554d3411496,0x69cc50453420e2aa,0x28aaaa0df145f45e,0x45258acaa8314514,0x514962aa2f273145] := by decide +kernel
theorem a3 : Q 24 [0x8aa8a26f355,0x626714534d344be0,0x9a69cc534d341159,0xa284cd342ee69a69,0xa0e734d34d34d34d,0x12bda24f718ba891,0xc47e68a688dc45e6,0x889d566887cdd4de,0x4d10bf27b36d3550,0x99b89bc9a69a69aa,0x9a2b34d34d343ee1,0xcf0b79a69a8334d3,0x4d418a20f1550591,0x411038a8b0556282,0x2822aa687fcd0454,0x59a7314d14d0fb8a,0xa8aa8aa8bcaa0071,0x5162aaaa0c514514,0x5458aa8bc9cc5155,0x143de2821e715504,0x3be2822822a20b26,0x826875c1158a68a6,0x8aa9a1cf15515514,0x5545145545545545,0x545155155540ee2a,0xa2aa1c70dfaa1b70,0xd7aa1a75433e1976,0x431e2b5430ea85fd,0x50bb85bd5542ceaa,0xaaaaaaa835400f03,0x75554d8a15f14114,0x10ab8a08b882c8a0,0x853c534d04d04562,0x84cde4554d145155,0x553628aa8bcaa077,0x14514262aa2aa28b,0x8e22e22ab20a4928,0x4fc9801d8106030,0x5da1314d812620a3,0x82084dc9c4b06420,0x1b41241041048281] := by decide +kernel
theorem a4 : Q 32 [0x60e2,0xff80c04771060c04,0x5ef11045de2e7060,0x24b8ab060b3c1764,0x31c1918a3c772860,0x89fc1444de22f044,0xe1e70d7823b0510,0x40ae0f700f824b05,0x60ba0855cd04115,0x5045045041171160,0x22a2c106022b55c0,0x444e0821df041041,0xb8208208208208,0xb7c5141141245560,0x2ca15580b22d7160,0x22cf2602ab04542e,0x3098277421f0410c,0xf92080401e482810,0x492582810429e682,0x939822824a2c038,0x4ce28b1c51432e05,0x4283bc5145545145,0x14514515f8141055,0x7851451550451646,0x4c8d0a68269a2b72,0x41399a2aa0de4d14,0x9351a69a687fc934,0x1bc926a349351b85,0x5e28a9c955a14dc4,0x9a8d14d3453e69a1,0x8f24d06f249a6a0d,0x1a1334934e668aa8,0xa6a17134d14b926a,0x3451e4aac5bde14d,0x473d82669a6875c9,0x14d351a1324d345c,0x69268a69a68a1f1a,0x8a27f2556277428,0xa69a09269cc904e6,0x8509837914934115,0x8290a1334d342fe4,0x9a0de49351a49a8d] := by decide +kernel
theorem a5 : Q 40 [0x9245045990d5c66e,0x89419313d7d40418,0xc07030526032404,0x69fa130180ec3470,0x41197920820a0409,0xe0924b04141c2487,0x18702e820bd7f4a,0x41908d7e0a08b090,0x49724208aac40bb2,0x42357060234f2602,0xab04542e309910cf,0xc10464e482082010,0x23920a04124960a0,0x417afa1714347559,0xa2c19fa46a09a171,0xbb1355a6ec72e450,0x4d34dc69a31f34d3,0x4d34d869a6a0e434,0xd628cdc50465e282,0x2aa0b22823271413,0x4114d15504562aa6,0x8a68c7c515515515,0x5155145145545555,0x1455554d8a13398a,0xa8aa8be8be8a2822,0x8bbc904555a34260,0xe2686848e28208ac,0x504115922a2c1045,0x628208c5d0b88208,0xac51438e48a0501f,0x922a149150a28a68,0x249a3b241a18a2a1,0x5102ea28a2e72556,0x2d747b2686847e20,0xf0f786fc94403fc0,0x6e4a0d224a0d057c,0x135504504115580a,0xc50411461f01645,0x452602a0abe1310,0x8dc10410436e4820,0x10139208ec105060,0x82813d820a248281] := by decide +kernel
theorem a6 : Q 48 [0x11bc8ce28245f,0x14122b8a08a08a09,0xa08a69cc2628269a,0x3af1551451516abc,0xbc554517d1551455,0x4514514515517939,0x8a28228b23264668,0x268aa82283793452,0x4934d34d0ffe049a,0x6a0c93413852278a,0x447261a6e24934d1,0x4d54d34d0c7e0482,0x6a0cd245259a690f,0xc514534d21b92682,0x412178a2909c920f,0x9a2aa69a09a2aa08,0xa69bc9a284cd1516,0x29a68e9cd34d0c3e,0x34934d1b79269a68,0x22aa28a4179881e2,0x9a2aa69a6901c182,0x92f1a7314136634d,0x668a69a685dcdc13,0x364350669b0d34d3,0x4d1ff8fdc51f78f9,0xcd147be68f5c79e6,0x8f1d5668a68efcde,0x4d1db9a6fa6f269a,0x68ebcd34d37d3474,0xe69a68e1cd343ee3,0x1f0b79a69a831b3a,0xcd34d350628e7c5,0x472e28238f14114,0x1141341155345345,0x453470e28b8e228,0xa28a28aaab9b1551,0x45f45d4515517939,0x8a28a37f14164504,0x6ee2b20c22822822,0xaa69a08ac9a36f14,0x114d1b38aa8a2aaa,0x859c517d15515514,0x5145645545555145] := by decide +kernel
theorem a7 : Q 56 [0x4a35035009de814,0x4a391c8010280b4,0x6a2f2aae5d758d47,0x205e472b90981dc2,0x1501451450411492,0xe4e1556691bf1248,0xbe8fbc5041158a08,0x22b24525820939c5,0x41158a0822b1451,0x438f81305f491412,0x4df15514d0491496,0x490bc8628228a28a,0x4c72479388ce4923,0xe71cf883c66e1bfc,0x9837f419283048a,0x4d70415602caa4cf,0x80fb0126383090e0,0x92e030182c045458,0x301147be082c8208,0x20820b20ea8b0410,0x4d54104554124545,0xe06114104525f822,0xc045270244f84923,0xd70411cb820821b7,0xc090487018410410,0x4904124b7257c049,0x4f0125ca46ee8306,0x249f80925c91e0c,0x2438243948301809,0x15e46090c84f4306,0x24171e782207197,0x86bc1061040be090,0xc1418205f1d8208a,0x42f1602c8b011bb8,0xa08a08a2c808a4b0,0x4106107c78e08208,0x69c1064061808209,0xa08220248a0103c5,0x23f8a28a19788514,0x554022b228a28a47,0x702a028aab145155] := by decide +kernel
theorem a8 : Q 64 [0xda8d92c39c,0x25030e46486db685,0x17da1af6469bb20f,0x480820c84125c841,0x80e3053418092e1c,0xc180c28b8bec1558,0x7315514117904960,0xb2ca0c1041641641,0x2582ccd51608229a,0x83051490f7a8010,0x4193030830580c98,0x180943e4c0941c14,0x4b0410f3839d0410,0x6020824ef0413411,0x5024b14114104516,0x4981041989fe0820,0x877f032030c04104,0x52878b7b261a4c34,0x570d345351ccd343,0xaf81a29209a83245,0x258268ac514d3420,0xe49a0904554514a0,0xe693fe634554d34d,0x3d8269b05771bc8a,0x9a69a08ae634d66,0x9a0d3439e69b21a4,0xf734d86c80820c84,0x166420c059908a68,0x30141c84180b309e,0xe2fb05567a2aa282,0xc8aa82c82c82c820,0xb33d059059059059] := by decide +kernel
theorem a9 : Q 72 [0x554414aceabc6d,0xa68e41a6a18dc69a,0x69a3bf34d371b3dc,0x6e34dc55ff4aafa5,0xda0b3153e655cc6f,0x3b99ebb1ddc9ba69,0xee35cc69a68edf1a,0x21736435c921ac0b,0xc82a3c29f94dd563,0xb4d1c815218d14d,0x34d1d79a69b859ee,0x371a68b092501cf8,0x26280c0603059098,0xa038988a5e082397,0x2410410081bc9843,0x6420c5290642482,0x81360a08b242482c,0xc908b102ec908a28,0xb0980a84c4527c08,0x238f24104100819c,0x905024828102ea0a,0x5f0a4eab00d1c834,0x6b81ac5481b85072,0x34d1c39a69b0d86b,0x361b24c4e5a42748,0x502ee14d0612092f,0x4f4188177428f9a4,0x9b013220d4a61314] := by decide +kernel
theorem a10 : Q 80 [0x68ac6945,0x34bcf8dc2c2efe14,0xd2ebe00da05c5875,0x58146a28d4029014,0x1828a3df14514512,0xd1a6020b4416e12c,0x484d2434d36490d7,0x24d8b9e34bb171f1,0xba2c83986946d101,0x84a808f2432d8a5e,0x87ae237db20f6c8b,0x7e5b72d7a11a2d3a,0x2cfac9079211965e,0xd68468b1eb161f25,0x5e4567b5025f3b4e,0xa54a53759d54e450,0x71e7a1a388bc28fb,0x20d4766d1280c35d,0x4d33ba4b94934359,0xb0d36490aff24da5,0xd8dd34db43b2d01d,0xa3dbf69365a927fa,0x113edb28eadb1294,0x4ea9b299dcb99263,0x4d86c2bbc921ae49,0xd634a34bb15bf1b,0xa68b6234a12c4818,0x4a324810f6428bb6] := by decide +kernel
theorem a11 : Q 88 [0x51d93139280bfd,0xd4d9493103c4cf0d,0x86b924323cd95724,0x35ed0ed2ec63fd34,0xda4db4b9659560ed,0x1edfb49b2d48a85d,0xb690114191b705fe,0xf236e0c05fef1ede,0x6c06024b86b0602e,0xc359a69a40787334,0x4be6822b37904960,0x8ac104174115824b,0x4560ba08af69768,0xc58b2f1655cc068,0x55f1921b414d31bc,0x58c5f1655c58c4fb,0xffc4afb0aaed67a,0x2b2abe967aec775b,0xb404c3f3185e655c,0xc60f174d3dd0cc2e,0x147ef851278b27b2,0x49e8d28d962c7ad3,0x4703094648151e6d,0x20a6981e2c5ff8b0,0x4e2c5f71f7891f61,0xa51a5374da7ba61a,0x51b2406128c90d87,0xce23fd84b40bb602,0xb70e603d88909a4,0x34d9b17be6c139a4] := by decide +kernel
theorem a12 : Q 96 [0x90114,0xcee0c337824b91b7,0x6030d15c06024b8,0x7306030d669a6ab0,0xe668adcd04de4125,0x82c820820824b059,0x9c9cc10649a20e02,0x667da4301c4e589c,0xb037b227922af809,0x843921914a647b79,0x31491982c0748490,0x497a420c40bba3db,0xe4071396c4e5888e,0x48a9e026441a94c2,0x62920b7b26f68590,0x524d46830d34cbe4,0xc399a0b229a0b20d,0xe4d34934d14f9a09,0x34d41a34266926a3,0x6404506d8f6f063d,0xbc1863dbc186c06d,0x86b06030c35830d5,0x4de4d8690de04cd1,0x4b9a08aed9d82c83,0xba0ba0b20c208ac,0x5683041061045726,0x9a684e9b6c887b3b,0x8a1e4cc28f889926,0xc657d34bebaf4bb4,0x16632bccab98dd77,0x30d76cef4b3d763b,0xad374d3dd0cc6e34,0x20f8d1439b21ae49,0xd7b193f6cb2da1d,0xb2c81da10e6cb53a,0x42417426fc11fdb6] := by decide +kernel
theorem a13 : Q 104 [0x124c4,0xe8ab44bba024824b,0xcb431f8208309049,0x7a420c40bba42692,0x6c04c5098a0a67f5,0x5a24a8e08268249a,0xa048de09cb124a1,0x327446704e58d828,0x22c24125930862c4,0xba26a28b0980a90,0x988a7e08245f2410,0x4100823c90502482,0x81041c0c0619fe42,0x629a134345370412,0x2b92082080410e4c,0x21839d07294839d2,0x4140eda5dac06676,0x6766d2e358a6cd21,0xd30ba8bccb76b217,0x63bb5170aa8a2aa2,0xc9ec927b01645829,0x228a2026926a0451,0x4cee48b0502ea48a,0x8524542922a176d9,0x65b43b1a4a4b4337,0x93a9d21da423025f,0x4252523264781396] := by decide +kernel
theorem a14 : Q 112 [0x37b85d3dc,0xecd3dce99ff421ea,0x1cd29c58f80b3087,0x9d99d94e74524bec,0x451778b3d1414f08,0x73d94cf760713086,0x4e2dcca52308f659,0x6c4a48949123c917,0x3e04e5a6347e9212,0x716e02687d242353,0x24d3030127458d27,0x22c3c84872648202,0x7c98a480820c8412,0x5c84180bb2116030,0x125c84180bb0afe2,0xc1559e8aa8a0b22a,0xa0b20b20820b3210,0x4960b20ba0b32020,0x83210497210602ec,0x84580c0497210602,0xec2bb8b05561cc55,0x4505917904960b20,0x820ba0b2092c1641,0x741664989cb40490,0x497b45a15bc50418,0x4824bd210748502e,0xe909a49b01314849,0xe291ebf23324c4e,0x58580c24125e8430,0x6205dd0d64e90a05,0xdc47f2458f049213,0x1482b80820c84125,0xc84180bb21160301,0x25c84180bb0c8e2c,0x148ef3d1457e282c,0x8a1270599082082c,0x82c824b05905d059] := by decide +kernel
theorem a15 : Q 120 [0x180924a02c24dcf,0x131c4926272c2c0,0x7424125e9083102e,0xe85c714d07484904,0x97a420c40bba1b7c,0xd24d8099106a5309,0x8a480820c84125c8,0x4180bb2114d06420,0x92e420c05d86d716,0xaac398aa8a0b22f,0x2092c16594182082,0xeb27b05904960b20,0xba0b305701041908,0x3210602ec9458099,0x9e030180bb0d9e2c,0xf4525fc1461e282e,0x8bc82c82c82082e8,0x36b2eb0416643082,0xe838ed9641e86af5,0xb7bb6f7129207130,0x86b533294ac5a706,0x464c21ad4cca52b1,0xb1c96e48c1f0272c,0xe90ea6141cd2164,0xd4fa9dee9210f533,0x4a7520c8e10f5334,0xa71afc1257e74117,0xf83210417f087219,0x4c841d0180c16484,0xc501c4c459f04125,0x392082080415e4c2,0x5839d07294838d6e,0x48281d09abcd4f81,0xd0c675336f749353,0x34a708c1d34d29c6,0x9f0493f8117b8329,0x4d2f243a9a6531d] := by decide +kernel
theorem a16 : Q 128 [0x1b6d2,0x4d4c21ea64ba9d81,0x564d087a992ea41d,0x3421ea1c9717dc1c,0x8af1ce4209ce10e,0x432590e96175e876,0x926a643a98657369,0x71ae333996e8642e,0xc77420e9a7ba8730,0x38115e7411583219,0xc92190c249409be,0x9250db686030879,0xd9a539dd85d0879d,0x9a538bde2e9eec66,0x9eec4557622aa2cf,0x455610e7b299eeda,0x5d0c05999d90e9b4,0xbb9174d33b34645e,0x65bbd90bb1dde8b8,0x5570aa8b2492182c,0x4d1e4aad0b21a49,0xa73351a6979c5341,0x64584824b36422c4,0xba6c84d349ae49a,0x69a0de49351a49a8,0xd90504190824b908,0x301908a6830125c3,0x5830185df160aa8a,0x8b15514517904960,0xb2ca0c1041098209,0x2c1666a8b04114dc,0xe28228268715160a,0xac5045c4164534d0,0x4d39822b14d14266,0x975c51455552678a,0x7315515515517954,0x19e29cc554514509,0x8aa8a8b155171155] := by decide +kernel
theorem a17 : Q 136 [0x91050158688,0xd1486ef93452c00,0x86c101a30b05f4e0,0x80c1418253481596,0x49206f7191c8e470,0x6c07027c83da354a,0x8b52b24eadb2ca2c,0x8479450ddf308d42,0x1b851461603813c2,0x8384a601bdd14526,0xbb0dc3fd068c1a02,0x3403486ef10021b0,0x5146160aec187f82,0x8305104dee0c3778,0x30180c160228b3d0,0x4504104104105904,0x111828a28a4d50da,0xa035506aa3202083,0x210497210602ec84,0xd041808ae1cc115c,0x599c8b0545cf418,0xe22981c14582c82,0x83882c828b05907,0x1059da1da4843d4c,0xd29d4e8703a10f53,0x34a7520e843d4cd2,0x9c5ff04578e608ac,0x19083cc21c865321] := by decide +kernel
theorem a18 : Q 144 [0x13a,0xb8301874f0603011,0x4582cf4114105905,0x9041641641041059,0x414514526a80d50,0xdaa83562be2c808a,0xe0301881744964cb,0x43dcc8638fc12526,0x480952405f427473,0x9fe074321674d29d,0x4c3bdd24d34a7530,0x9ec1d35334a708c1,0xc09c5c190836c36b,0x924a4394c86180bc,0x86022830e6e0c060,0x30f66c061ac180c9,0x4d34e5e6c34e1e68,0x268ac115822b0410,0x4562b04106d25820,0x8ac4b2bac4a25000,0x235901a8e44b689,0x63ba54e894012896,0x685000d08e0e2441,0x4db6860334d33b8e,0x4f853667669a22d9,0xd3dd3dde8b855459,0xe8bec93939c9e8a7,0x1f14114138b8a08a,0x8b8827b14d34e1e,0x9a08ac5345c4d38,0x38a2aa2aa28aa8ba,0xaae314e6a8a28aa8,0xaaaa28a2f2731711,0x5554dfe0a00dee11,0x4526fa70d80d0653] := by decide +kernel
theorem a19 : Q 152 [0x13c78,0x3018787060319045,0x160b3d0450416416,0x4104104164105145,0x149aa035436aa0d5,0x4765b2d48b2242e9,0xb38fdf9b334670e4,0xf107213fb4935334,0xc08b34d4cc0bb81c,0xb20c92192330381,0xa4d519b277f6506c,0x94e404106420c060,0x32114d0603210602,0xcc155f60b0554515,0x5641641059059041,0x5907d041640141d,0x5c228a2bb38f86d0,0x68c16880b222b603,0xa1dbf49202777051,0x45260aec10d82830,0x5182b30036e80c04,0x3a01a43a78914b0,0x10d828a293057609,0xc5c141828a3b79d9,0xc0a28a29d7c51451,0x45d9eccd7ef9b11f,0x34e1e6eccd419bb3] := by decide +kernel
theorem a20 : Q 160 [0x30353c08a28a28,0xa28a75f160dfb335,0xfbe69e7cd199a72f,0x35066c7dc1c01d5f,0x45149c49c061b41,0x94c080c206d4cd15,0xb8180e82e5240406,0x80d149831270436,0xa0c129c8a052980,0xac344068a43a7c9a,0x296021b04068c2c1,0x89382030506094c1,0xd34d36c923c7c462,0x3110180e06e20e68,0xc5c0ed4cd0167030,0x1d05d248080c101a,0x2930406086c14182,0x5354a8a9d4ac93ab,0x6cb28b211e5143c3,0xcda10dc28a30b018,0xe141c253492a74c,0xb2481172972cb3a8,0x140b20edec0e0693,0xf4f2ea80fd41fa53] := by decide +kernel
theorem a21 : Q 168 [0x2,0x49250e9967542925,0xa659d5ca09a17158,0x2694a5bc0b396756,0xb81d882ce7762137,0x1a890484410c7b7c,0x8e85e5d823bd0c7d,0xdb000004a0c40008,0x488f5e914a34bb47,0xb0476bb705701041,0x908301921645809e,0x9e03210602ec9597,0x58b3d160a7771416,0x45d597582c820820,0xb2c82082cb20ba0b,0x2ce6f6c81d068b53,0x30b14485d3671fbf,0x36668ce1d1e20e42,0x7f6926a66981166a,0x66a6605dc0e05906,0x43246767b3d9aa33,0x64e7eca0d98fbe1b,0x2d4a5533b7ed0f4f,0x3671fbf10f19cd9c,0x41c84fed0e8a6d10,0x48ecfa6ce6ce3f7e,0x21e338737883909f] := by decide +kernel
theorem a22 : Q 176 [0x6f72,0x514526bb0d9f1d06,0x8c1a023403486ef1,0x23b5e204360a28c2,0xc15d827bf05060a2,0x29f1c504504f7e28,0x22822e20b229a682,0x6822b14d17137914,0x515555e7e28aa8bc,0xaa07714514514262,0xaa2aa8b145d5162a,0xaa9b2020924824c8,0x282803058282c817,0x514514508504a141,0x4114526330d84fc0,0x70ff92240e4a6404,0x1212a021b04068c2,0xc1198213704060cb,0x9f43b6064875336a,0x487b4921d4cd3422,0xe90ef61edf4d0104,0x166439d90c322752,0x48b6a90487325296,0xd24b4cb3aa548558,0xf5eb62b9c0b39676,0x156e041641b73b9d] := by decide +kernel
theorem a23 : Q 184 [0xc85f050ae2e14,0x5145141641145427,0x822922a289aeb734,0xf66a26863cd019bc,0x34238353150a2822,0x9208a08a2a289aa3,0x34f66875cd44d019,0xb4bd907e8379905f,0x34d34f73b5c5c28b,0x5f64f6493d45115,0xa09d14456fc715bc,0x3c57c3881f0502e8,0xf160a2cf4505914,0x51450451453ef922,0xa289a80735134366,0x861cd019b4b809ff,0xcfee2c14476b8228,0xb3d160140a8a26a2,0x6a8cd3d9a17f3406,0x6a209fbc187e7060,0x30182c167a08a7df,0x4504105904105da,0xe082cc0e070351aa,0x7d7542cea80d5a58,0x1106d22a16,0x8f9e97608ed22924,0x91f3f0396c532925,0x81cb62b948509aa9,0x721303be172c135a,0x8a28aa84f04c279b] := by decide +kernel
theorem a24 : Q 192 [0x147383018,0x8df060301151ae2c,0x167a08a0b2082c82,0x820b20820c0e070,0x349aafa75519eaa0,0xd581820c0512e083,0x907e08327a0c9e83,0x2231c19117e09208,0xa8a2a31511436287,0x1c5018b4b160b014,0xf820820a23d0de8,0x373f7926f7451451,0x4513d86c3de1bf01,0x80d1e1c159901660,0x30180c06217f6924,0x90980a2dc1451518,0x27b0436e080c1a5a,0x2bd14fa227f4c7e7,0x9a225d11f34d3219,0xd08f905f102f0fff,0x23b5e4377a21c368,0xa28a8c3ce1af0180,0xd1a58b0180c074d3,0x4260287f05145460,0x86c10ef820306960,0xa07c1d0fce0c0603,0x8180cc80f84c0406,0x80d151821b0434e,0x80c1a5a1dc10603,0x1886fd10cf24071,0xfde4264051051454,0x6086c10cf8203051] := by decide +kernel
theorem a25 : Q 200 [0x92f4938a08a0a,0x47c505562822e209,0xecd34d04d3984c11,0x4d54d143aa28a2aa,0xaa09c51711795522,0xe28aa8a28a131751,0x45545e4e62e2284d,0x548780009402423f,0xc040600ffe836914,0x8a452ec4fe3b4880,0x2c47be483a28a8d7,0x67b55a2492432492,0x49249249251fe8f7,0x24138fee11088442,0x21760362771d820a,0x8e745149be9c362,0xf01a3268b446f83,0x32d258f20245010d,0x820346160be9c110,0x3820304060405903,0x446f8314060394b1,0xe8080c101a2a305f,0x4e086c155820380d,0x8ec62c144150a2a3,0x5c0b7b44d4779aa3,0x3436687fcd019b4b] := by decide +kernel
theorem a26 : Q 208 [0x1209058,0x211d04306f23a179,0x7628f1de47222a4a,0xba2a35d9ed568f6c,0x510010d5348a,0x4528d2ed06ef63b4,0x88168002b400224a,0x7a4524d2ed06c1a1,0xa4424fd26e06d928,0xe83f4525e8a2bb0d,0xd0d10200106e8a29,0x2745761ba1a38643,0x4a127eb6128ca518,0x6d905fa06e23123e,0x8a317728711da1d3,0x4f76d926eb6da50e,0x231568a317703711] := by decide +kernel
theorem a27 : Q 216 [0x82d10166449a78,0xb23de40533e0a28a,0x4c15d821b05560a2,0x4a001530058d,0x6d22931e9468072,0x31da441a9aa98b10,0x145008ac8408a858,0x37a26a4cd7d39a1b,0x3456e6a65cdeda49,0x629263f5ef2d8a3d,0xa0996d258dc95a5b,0x48266a3bd2e4278d,0xcb04d6b8dc13355c,0x1309a61c03b78023,0x25bd0be9495,0x497f48a75ba5da4,0x455e3b4881680001,0x2a88000008573b3a,0x45229d6e9768f62a,0x71da440a76f1154e,0x25dd175baecf68aa,0xd1000012deaa6800,0x21500054b38429d,0x7d042a2884d46134,0xaf84cf629f1d84d1] := by decide +kernel
theorem a28 : Q 224 [0x10524de452450f,0x822a79f170971716,0x2c21c5c58aab1716,0x2142e8a77d1457,0x61b55a236c068a0f,0xb4cb2d03713af11,0x45471771573b6a07,0x41153fe08a08a08,0xb01c0c0457014fb8,0x20820a7bc1041045,0x60822a79d3be2822,0x829d715167304505,0x33e0b28b16f69770,0x52ae0d0c54838b8a,0x73d38e28a2a1fc51,0x551794dfa6dc5145,0x145098a88a28baa2,0xc5c45540005a026b,0xd34e02240025004a,0x819ea2410d0ee122,0x9dee914bb41b16f8,0xed2205a00080250d,0xe1229148a5da0d8b,0x5c76911281280265,0x2809af002c02c823,0xfe219c2963a1b751,0x4616eaec59e3b751] := by decide +kernel
theorem a29 : Q 232 [0x309468a771,0x94bb29bd4cfb4d32,0xd14bf03711461717,0x7107111680018800,0x927e8012a90a0439,0x54ae0a25c20710da,0x2a3c51c5762ef1de,0x28800208000223d2,0x28369148a5d8b9c7,0x6914ea93d48e9d58,0xa74151fc0def53ab,0x1496993aa5767696,0x9967528ddd517828,0x8759d56e04144151,0x3e773a00004aa200,0xa20002c8041410,0x38a28a4f15de21b5,0x4778a205076503a2,0xa345767b55f6c580,0xc0603a29a480a7fc,0x145151820304360a,0xac1a582a17060314,0x1e0c063208a2c167,0xa08a082c82c82082,0xc820820820a28a2a,0x35406a86d555ab4b] := by decide +kernel
theorem a30 : Q 240 [0x2b3c11202cab1f45,0x5fc901da49014414,0x5151821b0464e080,0xc12992492490c924,0x924b64352b8ca1f2,0x492496496c924624,0x9249094724988bf2,0x44b51b5145476aee,0xd0d8c5c768142202,0xa082191c93cbbc1b,0x347791c88004a028,0x85a000a200205005,0x9081c514527886f1,0x5daa3bc51413492c,0x4b69dc0e58ab4b69,0x24bfa770396c52ad,0xf1557ac5622a2dd6,0xc56b8f6e286f7ab1,0x5ae3851551554fb1,0xd880a6f02d005a00,0xb200054fa9952e8,0x22bd293d229d6e91,0x4bb1838ed2204ca6,0x7405a00590940547,0xaca8742229c28ea9,0x1dd45145d5d8bfc7,0x6ea3340721169113,0xe8440151f828a30b,0x57608ec153f83db] := by decide +kernel
theorem a31 : Q 248 [0x4a251e800057,0x7ac80d4722d12a77,0x4a9d1681c80b4280,0x6f2172144243412,0x49141041155ae092,0x8a08b3214514542,0x84c5145070a28a08,0x289c2e228aae05d1,0x41640005a02b9d5b,0xe02240128004681d,0x4a2416d59e0048a7,0x7ba452ed06c6be3b,0x45302d0004002558,0xe0048a4522976836,0x3571dad189409401,0x3294057380165280,0x1640b7157e14a255,0x2c7436ea28c2dd5d,0x8d3c76e94f094406,0x44adf8a6d2480ab5,0xc14514982bb04360,0xaac1298301563a45,0x1443633701e8d192,0x4d019b455fe9a480,0x992494821b051461,0x608cbc1018253051] := by decide +kernel
theorem a32 : Q 256 [0x249,0x6d908f294acb5285,0x174ab292a9ecd4e8,0x6070a0e070315c29,0xe1587c2fe7da49a9,0x9a60459a6a6605dc,0xe05906491981c0d,0x26a8cd9597b28366,0x7202082cc84180c,0x59908a682b3f908,0x3210602cc59b8aaf,0xa7979e8b05545059,0x15564f60b20b20b2,0xcacbc16410416416,0x4164165980bfab27,0x6596616616613daa,0xb1f58bc2b0f66165,0x60eafaaa33d56555,0x7fb2cb2cb2cabdc1,0x1228a4df4e1b01a,0xd190280e0a01a4a,0x449300436080d185,0x82fa704060a0c101,0xa496592ce852a490,0x41241211249ebea1,0x494d968508d7a92d,0xb2d4a11a5b65a94a,0xef0617563e7a44ef,0x86490c3a9cec2f5f] := by decide +kernel
theorem a33 : Q 264 [0x49203b29b2,0xdbd090fcfa02b770,0x40703858233046ee,0x80c129ec082b6f1,0x41845170a2ea4590,0xc90542822a1453ef,0x8b03819ab6736066,0x8ccd5ab9a36f34a6,0x2ad7c50591411590,0x611411413d8aa9a6,0x822b159356ae2822,0x9a2fb88aaaa7d714,0x5155145145159155,0x15555d628aa83a69,0xa6da2491cfa40e40,0xe40c06338b278839,0xef54a94ad4ad4a4,0xeadb2ca58f211e51,0x446fcda15a7c3038,0x1c2c06338507094f,0x606c62e170b21920,0xa28a2a35c5bdc0cd,0x5a39b0334666ac7c,0xd419a535a6cb2950,0x228b249219018183,0x28f34660acfc1818,0x283061dfa6c34145,0x92480c0c1499a330,0x562e0a0c181830ef] := by decide +kernel
theorem a34 : Q 272 [0x46007,0x4002319042300201,0x6d22970e91433d4,0x345344b496292e1f,0x4cb3aa54132da481,0x56645b5696d23660,0x9aceae42781cb3aa,0xdc0821306dceec42,0x6e307228a4c36031,0xcf80ca720074c049,0x4c8086c101a30b04,0x608e5c101825314,0x1c202083a6101018,0x2034546086c11c78,0x20304a6b4c36828b,0x24921901818328f3,0x4660adfc18182830,0x61df202082cc8418,0xc05d908a682b7f9,0x83210602ec94567,0xd9e8b05545059175,0x6416416416416416,0x5904107106d05d05,0x96602e0cc7ef81c0,0xd26335af8dfc0653] := by decide +kernel
theorem a35 : Q 280 [0x61,0x669eadb48cfc787c,0x5db8a8c7e3c787c7,0xf3ed8611e5eba186,0x5e7ad905fa3f1e3c,0x3e2ebd146429e3c3,0xe3f9ec7979e28a24,0x828a8a26ae9cd44d,0x44d3d9af0f35fceb,0xc75df8a0aedc5057,0x5e28308a08a09aba,0x734d04d259a29a68,0x41d5155145555413,0x8a28bcab9b145655,0x418a28a28a2aa2f2,0x731455410503f973,0xe03498cc3642f019,0x4d6df019a048170d,0x80d72e88cc84e032,0x9c002dbf03964078,0xc06b8f44661b20f,0x94c91572f971e29e,0xcd24e669a6924344,0x8249b11a6a01c534,0xd471a6ad9cd14d34,0x262e34d35d145355] := by decide +kernel
theorem a36 : Q 288 [0x1248bf7,0xcbcf02010472021b,0x5146160a20915c1,0x1825316f7af62bf,0xbcd24dc8124d48d3,0x51de69a8e34d5a39,0xa29b8262e34d361a,0xe28a6abb442fc4be,0x75f7a2eb719a244f,0x194c1062c857c8a,0x293199ec88e0329e,0x465f38200a2822c,0x205428a84f02c845,0x16522a94115144d7,0x5b9a33357be69ecd,0x21f9a53c8211d60d,0xa30b19943d10194d,0x7aeb6c2a0fd3c3d7,0x8e8bc3e14efc7787,0xbf9e6b1a0dd228ae,0xfd1853bf1de1efe7] := by decide +kernel
theorem a37 : Q 296 [0x441223d1,0xda30b19923c0653,0xcc4f1a311f65a2c8,0x683381b803454709,0xf0070a60b0fd86e,0x82286c104561783,0x85f70308a08b3680,0x8ac19902c270583e,0x9020a21c104160b8,0x2082c0fc08321073,0xa08268208a483012,0x4504182b01c5150a,0x2a1fc5d88a0822b2,0x28a28a08a28abff1,0x45c16772522496f4,0x18039387929f1467,0x253f1570a60afdc5,0x82c81177ba289ec8,0xde0329d8c228a289,0xec8ce03d18a08808,0x3a612028828a2ef7,0x4360917c1018253] := by decide +kernel
theorem a38 : Q 304 [0x164383188e0c0603,0x582cf4114114104,0x1059041041041651,0x45151aa1b5499ea8,0xd5a5c40b21d18cf,0xa2886c98e03299a0,0x8a483a0248abef04,0x1c8563f8ac771450,0xd8a90a2a2dc51455,0x45170b0822b228a2,0x8a28a2b1bf0a282c,0x8bb1145408332132,0x633a2bd87e8badd1,0x1992dc0653922529,0x7253262f812229d,0x40586e080d144119,0x824af0406094e440,0x1ca6024a64043608,0xd18582030494e08,0xc129c8a0394c048,0x89fd2580b0bc101a,0x30b04660b15c1018,0x25304105205d5fba,0xf5d005d91480020a,0x25d02286d1518a03,0x14662925c5018a53] := by decide +kernel
theorem a39 : Q 312 [0xd041049,0x24124580a130a28a,0x28179428208a0a05,0xd1416412854134a9,0x9a752db25696d52,0xa94b6cb2c632a9d8,0xc32b58ec7d548ab6,0x2b62b1d24f769010,0x4190828b80c05d90,0x8a68301908301767,0x22fb058731551416,0x4594105964104175,0x9059041071d41741,0x6524b2c967429524,0x823da0920a04a24a,0x2e9d49d754d0e5a,0x952bab1496d96a54,0xae9ed2db2d4a1182,0xb3a95aee99d90ea7,0x3aec05c6d8007094,0x6d483b52a4d10911,0x8e080c1019aa3046,0x6086c12738253011,0x45144364df01e8c1,0x8c4f145140045025,0xa08a2a289aef7351,0x34f66935cd019a53] := by decide +kernel
theorem a40 : Q 320 [0x22ea1a2ab457689e,0xca7268cb7d156817,0x44049da02282c83a,0x420e9083a32ff485,0x78e92f427b108094,0xa6a2c0612092e031,0x2e892c9b2125499,0x20cd177e92742327,0xe21012947af9b058,0x82cc04556205d00,0xea0c910149428208,0x2bb7041401d41401,0x4a40dba1c0e9a99,0xa43847996fa49a99,0xa538470c31d95fa1,0xddd3632bc20aebf,0x291f06520b29e16,0x4bc90c9487298ec2,0xf5f49820b2bd5684,0x4d24d34d34d5d39,0xa6a06f22c24125c1,0x61a6aa6a06825237,0x5004a350c8d40653,0xa0501a8e47239010,0x280e46a2f2a89573,0x8b8c6a391c8bcab9,0xb1cae4269171ca15,0x145f593ecebcc2c,0x9766109c3cf3cf21,0x38427cf3cab9be42,0x6c8fe426c84f9659] := by decide +kernel
theorem a41 : Q 328 [0x9,0x258a4cc7d32cea95,0x6292d32ceab52342,0x6b04d294b781cb3a,0xadc0e0982ce77621,0x371a75249520cc94,0xaea49033252ba90a,0xb253d67572ecef03,0x96755b8106d25e77,0x3aebac92500892d9,0x2892d92492285901,0x564732ff14f2268c,0xf06f50c0030004a0,0x982b40100403403,0x4ef74fa741b06868,0xa6820808c2423092,0x405eba4fd60de65,0xbe47220319ea1e29,0xa4925810126fa879,0x57b17b172df19ec5,0xe8738b1a28a4d768,0xcf9e64e53002f3d0,0x6d1657a2bb468653] := by decide +kernel
theorem a42 : Q 336 [0x925,0x8a4d07d32d8a67fa,0xc4b692d325696d23,0x5609a5c84d9ef81c,0xb04d6a0838260b2a,0x97656924e96d53a6,0x4a52da5a6594aeb3,0xbd6299bebef592fe,0xb2d0830b32bd0a75,0x5aee041059cfb607,0xd80c24984cd1006d,0x160de97704028174,0x104105904140ba08,0x30d704a04002a600,0x1530108c0496f,0x4cdf48a51a667a19,0xdec768a60d4d6062,0x28040a2a59c5505,0x850306f44d499a33,0x34f66997cd66b9a5,0x3492c52667ebde59,0xd4f6f58a4b1b9675,0x5a8268d58266b4af,0xa5c84f1a79fcb3ab,0x5c6e099ace776213,0x71830924124e7213,0x1680c4ab82810702,0x8904104177020000,0x60108c0083691,0x50b4cc7403c3b453] := by decide +kernel
theorem a43 : Q 344 [0x4826920664b0,0x4c295249052a2520,0x4a482d325a90a551,0x256a6a3a4a6cb34f,0xd08d34dd24d2fdb2,0xd4a11b47e28e9d2d,0xadb25296ef6b263d,0x245a2fa6687c8753,0x9d683c4bf69b2c4e,0x489cb04f2d96693e,0x581cb6752b76d8a4,0x6a5349827a430dd3,0x4d1edf09d89bdbfb,0xe49249214826924b,0x459d0a5490411201,0x282412892b524962,0x969924b149a3f167,0x5209048289267fa4,0x9629345f4cb258e2,0x96992b4b691a1358,0x26b0396581c13076,0x984d9ee9258a4d0,0xfd32cea94273b58a,0x4b4c9721348d09ac,0x134b909e072ceab4,0x26eb041ceec426e3] := by decide +kernel
theorem a44 : Q 352 [0x4600c000836,0x914d5f4a3433c3b4,0x8a48b69359e2ce84,0x924134935bf4c829,0x52090482892b5248,0x24d674920a28f12c,0xd5f49056a0915925,0x12f492c526afe996,0x754ab12da4b4c95a,0x5b48d582697213c0,0xe59d56e0704c1670,0x4c26e34924d37882,0x4a60924134904f68,0x6bc1721355d04828,0x92d52c525964b3a1,0x4a92482952090482,0x892897a49044a409,0x41249a9fa6414a82,0x525aac42692156c,0x567562924d2fc6e5,0x9d58a585c94a5bc2,0xe59617622ecee2eb] := by decide +kernel
theorem a45 : Q 360 [0x60108c0090,0x4841b4d374a348a,0x19e1da2980230000,0x280866836914d,0x2f4a334768a69367,0xd2a526cba4a6c92a,0x52417312d4a5a909,0xb1e9209b0e90d920,0x200a500048a69,0x3a51a19a0dc1da29,0xc8cc86e249c48301,0x90166405913980e4,0x2f70280950190115,0x61058cf9a88aa314,0x36299dc56bf8a53d,0x92c2a592020a9ad0,0x371190bbd8ce19be,0x35de14e40456bf83,0x1aee0c0602ec7b79,0xa2b80c061ac180bb,0x2d34d3610cd4cb9a,0xb26ca0820820ba0,0xb2082084f905d059] := by decide +kernel
theorem a46 : Q 368 [0x371c104124,0x904980d0d015b7e2,0x8a28a05e45808b3d,0x16205d00b28504a1,0x4000018042300048,0xa0da6b7a51a19e1d,0xa298000180423000,0x914d4f4a341b433,0xc3b4530000250000,0x46b200019229b6e,0x9468668f70768a69,0x3a9244a04a4ea548,0x296752ce85ca4920,0x9b5e92434c829120,0x200460000460049,0x1367d229b4e946,0x8678768a60200460,0xc021180026cba45,0x351d228678768a60,0xc0211800008369a,0xce914a3433c3b453] := by decide +kernel
theorem a47 : Q 376 [0x6870,0x3a43a694ea77ba48,0x43f74da9841d3533,0x4a708c1c0a75c190,0x82dcf924a4394c84,0x96eb924924924a2c,0xe649249249249309,0x2483092492494592,0x924924904124906,0xd25826415c934da0,0xb202ff780e843060,0xa0e9083017539f02,0x922825944a251280,0x8e6406a3912db3,0xb12c774a9d1286df,0x81689a14e80180e1,0x271c288286830104,0x9241241828280305,0x8282c8a2c1454df8,0xa0ba8504a140168d,0x40d406e7a050168e,0x4720040a02d1a8aa,0x89572ebac6a39028,0xe572134db842a085,0x800092bf7012,0x4106d3bdd2297691,0x33f8ed14c26e3c25,0xf17087c5e2d570e7] := by decide +kernel
theorem a48 : Q 384 [0x240a,0x5301c140309141f1,0x28086c101a30b046,0x6080c15582539241,0x5cc4ed0507421828,0x177030180e908334,0x9540f0280950d041,0x808a48248a0c0456,0xf78b05153fe282c8,0xa08b3d160228a2f2,0x28a28a28bb4bb095,0xbde065b6f76cb207,0x68f6fd16a66062d4,0xc4fb8008aa8b84a0,0x1408b3480a981930,0x38190820e0414f7b,0x71e03ec0650c180c,0x941155067a09ce7a,0xcf61ac566c361a9,0xe734134104104104,0x560820da4b041160,0x3090497018817449,0x64c483a6424a9df8,0x1404a8de782c0416,0x6022b77e020b226a,0x2822c24906126c40,0x10410403aa041281] := by decide +kernel
theorem a49 : Q 392 [0x1188c08c4,0x6e1f0230324008c4,0x6f3f02302311bcfc,0x8c04901686c7e45,0x52a90231686c3aa5,0x52a902361384a370,0xb08ed6e1fb65869a,0x4462379f88e5969a,0x6911dae17707d348,0x8d83eebaa2fb6984,0x5a05ba8d44a0c0da,0x3502512812a880b,0x4363c051004061d5,0x6ba88b4160b8568b,0x503a1703b7ff03a1,0x90b319d4cdbdd24a,0x708e6a66074a7533,0x4c0bb9d0581f8151,0x3832996c90a4953a,0x6592408b94b902ea,0xcb3a8140b20edec0,0xe0693f5beea8cfd4,0x1fa5304050ba4514,0x98cc061b5594c002,0xec9bce8bbdd15d9e,0xd56530202c811407,0x45349016ef828a2a,0x30576086c15583db] := by decide +kernel
theorem a50 : Q 400 [0x252b5293a,0xb6cb2963c8479451,0x4cf3685c8f0ecf67,0xb38878ce141c31f7,0xd0b93dc8f81d0c85,0x9d36a61dee9269b5,0x309ec1d35334a708,0xe1b5838152f83210,0x6d86d72486194c86,0x180b800000460001,0x46920c4f0106d,0x229dee914bb3478e,0xd14c4a0099016801,0x642501642311c294,0x4aa3a1b7514616ea,0xecd0e3b75154d2f8,0xf54aa697c7aa52db,0x2423a5629b2fa1d0,0xe8553a1423a5c3eb,0x14e3fd0ec618bfe8,0x5528474b0fd6527a,0xcb491c0fb52f8fa5,0xd761861a69b5caf1,0x71bc30b8be1a6970,0xfcad86fefaa47c7d,0xc6165965bff0c29d,0xa656a98eb2e2754e,0x76195a773beac525,0xb64a52da5b6593a0,0xaceacea774921da0,0xae02083210619483,0x242c8b0180c32106,0x3191585f01f67a2,0xa8fc504504164164,0x1641841c41659041] := by decide +kernel
theorem a51 : Q 408 [0x8f04008c0b42,0x4861184231321950,0xfa9717d28d23b751,0x787c41e97f380001,0x180004100106d229,0xcde9468678768a62,0x5025195280b40092,0x24840a50b3ae27,0x7514616e8ce1777b,0xa534ea4ebaa68725,0x2bab1496d9295d3d,0xa5b65a942376d60a,0xcea56bba67642eda,0xf539d7602fa1c0e9,0xa986690b3bdd24d4,0xcd29c23074d34a73,0x99c162be054fe0c7,0x7397e486430ca63b,0x22814a603b0d101a,0x2914ef228a58086c,0x101a30b0624e080c,0x141825354a8a9d4a,0xc93ab6cb28b211e5,0x1472bcda10dc28a3,0xb0180e141c25348,0x2493a928b0423cac,0x7829bf393f6cf3f7,0xf6ce21e33c83d09f] := by decide +kernel
theorem a52 : Q 416 [0x124b6c8,0x4794a56423d4a066,0x423ca29ecda14611,0xdfa88ae20f09ee17,0xf3c80820c8419083,0x1764a2c06030180,0xbb0d62c15582aa28,0x38ce410596410417,0x5906d04164165905,0xd07112ca2512cb3b,0x1280008d6406a391,0x2da2582bd0a744a3,0x50daf12dacef12a7,0x7429d1280c7f0956,0xe1441496772db6db,0x2dadd85d975747da,0xcef95d0f0bb2ebab,0x1dfdc555fabacbb6,0xbacc15c04106420b,0xb2506420c1602ce7,0x80bb210603059e8b,0x8ce45637c1554e28,0x2eb20da0b20b2082,0xba0ea082c80058c,0x118000118a98084,0x6000953e9c7e914e,0x7f4a3433918ed14c,0x23182004605a12,0x4008c61184231021,0x952fa98bfd28d23b,0x75d6ef0f883d2fe7,0x58c011802a6021,0x180304a8f4e3748a,0x73ba450ce463b453] := by decide +kernel
theorem a53 : R 424 2 (p [0x36926a669811669,0xa998177038164190,0xc90c91981c0d26a8,0xcd974bb28364a600,0x820000c87012291,0x48a5da0d9b9c7691]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26)))))) (A (A (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32)))) (A (A (s a33) (A (s a34) (s a35))) (A (A (s a36) (s a37)) (A (s a38) (s a39))))) (A (A (A (s a40) (A (s a41) (s a42))) (A (A (s a43) (s a44)) (A (s a45) (s a46)))) (A (A (s a47) (A (s a48) (s a49))) (A (A (s a50) (s a51)) (A (s a52) (s a53)))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 426 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x920ae,0x3208a0cf4139cf41,0x8084e7b048f19359,0x60c06b73d0602638,0x23f0456a88de1cc5,0x6def0456abce0ac1,0x15aaf39c8ae2668a,0xcd6682e56cd059a0,0x8acd6d835b04562b,0x418208263159ec11,0x582730456084c115,0x9a22f34554d1444e,0x682c510f9aa8ac9a,0x29a031553416cb65,0x8acb10b8ab335565,0xb4cd14d05b2c41e6,0x82cd341613f99a0b,0x5839cd34166b7d9,0xa0b3416682cd54d5,0x41620734d3416682,0xcd059a0b35534166,0x82c161ff3416682c,0x3ee1ef05aa1e7058,0x77c3ae0bc1873d56,0xb5438ea82c37e1b,0x70d7acc17830d3d0,0xc16b305867c32e0b,0xc782c160ef0af83,0x7c160b9982c03e0b,0xc182d061874182c1,0x60b0582f060b4182,0xc03e3b0582cd0bf9,0xa29a285dcd398aab,0x34162aa6aa285bcd,0x358aa9acb658acba,0xd8ab334162accd05,0xb2da66b0d9616734,0xd34160b0af9b5b34,0x160b3416698c1600,0xf36b6682cd059a0b,0x34166aa6b0cd059a,0xb39fccd0582d066,0xaa73c19aa82de669,0xac16fb34160b70b9,0xa6b5536682d57985,0x5c29e0b541614709,0xf82c761375582c25,0xe1274553d82c23e1,0x1759843c76b3a182,0xc20e0b441fe0f705,0x82c160ef073837c1,0x63b05a20b00b81fc,0xe0b1d82d060b05,0x82cf60b4417f305a,0xc16fb05835cd067,0x9a2b15934554d141,0x8e69cc5559a29a13,0x15534162b2682d96,0xcb15975b156668a6,0x98d960bf35534566,0x82c160b734e62bf9,0x9a0b55e66f20b899,0xa0b34d059b5b3416,0xb34166b6cdad9a0,0xb34d34c6682cd399,0xa0b3426682cd0579,0xa2b15934554d1414,0xe682c5559a29a09f,0x15565825d96d3341,0x6cb658acbad8ab33,0x4534c6cb0479aa9a,0x2b34160b0439a0b5,0x5e6682cd059a682c,0xdad8ae66682c1607,0xf34d05aaf336b668,0x2cd34d319a0b3416,0x682cd059a0b03b81,0xbc0cf3be4f60be40,0xbedb02b813c16047,0x31aadb45b603f6d8,0xddb6db6d98d6663,0x6db6f96db8982c03,0xe033180bd36eb76d,0xc4db60276d82c03e,0xdb9998c02e00f003,0xb6cc60b31b6c160b] := by decide +kernel
theorem a1 : Q 8 [0x41bfc1582ac,0x64156320b2ae0c15,0x6332020832105990,0xb2ab0602c9cd362c,0x6023b908301660b,0xdc582ab3d1551416,0x4554164164104164,0x1641641641641646,0xee36f345355146ce,0x68a35f34162aacd1,0x4d4455596d359b2c,0x565d6d9743345659,0x8d9626f34d34160b,0xdf9b5b3416682cd,0x59adb0580dcd059,0xa2b34e6ae0cd058a,0xe66682cd159a1355,0x36682c5635736b66,0x82cd34d319a0b34e,0x6682cd099a0b8cc1,0x5c809a34f060d1c1,0x1dc558301461ec15,0x9c64169acc67f2b6,0xcfec169aaf38c82d,0x355e71b6d301fb2d,0xa6b306035b8c3060,0x2638c365b2d961b7,0x95b65847d960b4d9,0x6db06b60b4c10413,0x182d306b60b4c131,0x82d307d045345046,0x6e2aa08cbc54582a,0xb14117104f6cb041,0x69fa2a2c1698a08b,0x882d36582cb05b2c,0x64ecb0d7835b6584,0x5d962acd96db1516,0x2acd668314517159,0xf8c5598a8b59b7fc,0x559aaf3155155171,0x55362acd6631f151,0x62acc5c45598208a,0x68a08c5c54582ab1,0x5505d5e2822fa09e,0xd9608a082d3c5bfe,0x2822fa6b7d82d365,0x82cb10b835b15505,0xa6cb087b2c559b2c,0xc62a2c5598ab3155,0x14517d15662a2c55,0x98aa8aa82d3698c3,0xc5f4559c6456f382,0xb901341830704771,0x560c045ff05eecb0,0x5c6982d3598bbe32,0xb4d66dff0558cb2,0xe030169c61b3fb06,0x2d355e6cb8cb0cf,0xc61b2c1fecb05a6c,0xb04782d305a60820,0xb4c16982d305a60b,0x4c1698b9dd62df75,0xb9ae762d71678b1c,0x57e2b71578a9c53e,0x297558a3c50e27f8,0x9b0c07ed313bf2cf,0x6c375b4e67e369a6,0xd87cb137b0da6c36,0x9ccd87fb69b0c49e,0x23f107865d861670,0x7b82fda6d341b4da,0x6d369a0cd1339a29,0xa2897cd54512b9a7,0x3155668a684c554d,0x65b2c53416cb69b2,0xeb62accd14d31b2c,0x49e68acd6682c161,0x8f36b6682cd059a0,0xb35b60b0139b5b34,0x1669a698cd059a73,0x5706682d5799a0b3,0x553426aa6cd05aaf,0x334e6682cd099a0b] := by decide +kernel
theorem a2 : Q 16 [0x104514165515160,0xb22822e20b268228,0x22aa0b4c54582c8a,0x8b8822b73411553,0x416682c1ad9a0b34,0x554d6d8a8b155145,0x1711551516ae0c55,0x55798aa8aa8b8aa9,0xb15555e62a2c5545,0xc4556323f71f7c64,0x505c6416551dc859,0x4182ac6416551f3c,0x859460ae02082caa,0x92e420c05d908b0,0x119bc84125c84180,0xbb055e2897e7a287,0x7e7a2851c5059140,0xae092d91d82cb283,0x5905905d64f60b2,0xca2092c164174164,0x7be3d78479f0b23b,0x8506cc2c8f1e147d,0x1df8edd91d7b2de7,0x8556cc2ccae17bf8,0xd7c68e3171dc3436,0x616511838a9c44e1,0xd7f47617709f831d,0x94414e04f65bceca,0xd995b2e17041145,0x141641655c18a08b,0xed6e660b26822822,0xa2c1645541698a08,0xbe8229f341341608,0xac554d059a0b3455,0x4d058aa8aa8aa8aa,0xaa3a714515515515,0x162aa2aa2aa0b2c9,0xec5f455634e32282,0xe320ab190558c82c,0xaa9b82b80820c841,0x655c183016642c9e,0xc580c0557210602c,0xc14b8b0510fcf450,0x9b8a0b22811c1641,0x6410416416416416,0x4164164104514505,0x915160b20b3c8be8,0x2c9a08a08a8b0591,0x4115505a62fa08a3,0xcd04d05835b34166,0x8aa9a0b5473e2aa6,0x98c5458aa8a28aa8,0xaaaaf317d1551516,0x2aa2aa8bc18aaaaf,0x317d15517d55362a,0xaabce0e5e32282e3,0x20ab190496a8ee42,0xce6c175579c8593d,0xc80820c84125c841,0x67905d908b018092,0xe420c841760a1c58,0x2ab3d15514164554,0x12582c82082e82c8,0x2c92dbce0b20ba0b,0x2cb85c1598228a28,0x2c8bad6e260b2282,0xb2734d9a08a08ba,0x82c8a08be822ff15,0x50471e6826871c11,0x59a12734554d04f8,0xaa9a0b55e62aa2aa,0x28a2aa2aa2aa2aaa,0x8e1c5d4554165955,0x8be8aa8aa8aaaaf3] := by decide +kernel
theorem a3 : Q 24 [0xd0,0xe074b75321d36f74,0x925d4cd303a4ba59,0xa998123fba46fd68,0x38122f83259590db,0x28a30b018cd929b2,0x8364a62921c5c416,0x45048fe2da0b2282,0x2822aa684cd045d4,0xde4d04562822aa2e,0x22aa2e22aaa915c5,0x545d456451451455,0x45645571718aa8ba,0x8a0301a29305b97c,0x161b0580c1683059,0x4f123be2e91bfd67,0xd77d7426eaa1335b,0xb3bf5d571f71f715,0x71548aeafadf7c51,0x45149ccc360376fc,0xcd0733298a467141,0x14122f8ba82c8a08,0xa08a69a09bc8369a,0x8ac534514555522,0xb8ba8aa8a2ea2aa2,0x8a28a2da2a28a293,0x5aec161b05bedc1,0x68305a30562b0450,0x67a2b1df824b9e8a,0xd560c05d59f8e7a3,0x7780fb0125ca1830,0x1760b5c154555664,0x4f0559eb24470496,0xae0e7acfec1567ac,0x90fc17554dcf5921,0xb9b0d0fbc359a157,0x341159a077049608,0xac104174115824b0,0x4560ba08ac85e0b8,0x2b0567190496b31d,0xc21b3430558c82ea,0xa8c94573b82b1582,0x3ff060edc125c558,0x301761ec6df01809,0x2e50c180bb059e26,0x7822f0f7c1d85fc2,0x9e0cf05105781bc1,0x25828304105d0510,0x4960a0c174170b82,0x8aa8ac505915160,0xb22822e20b26822a,0xa0b4c50454582c8a,0x8b8822c73413416,0x8acd059a2aa682c,0x5541158ac84e2a2d,0x5c1822b15ccc5541,0x158b8aa9b04562b2,0xf8aa8aa8a28aa8a,0xa8a8b15517115534,0x82e28ac50582c8aa,0xaa40f0516cb7bc55,0x41640705915555e6,0xeac9ec51ff8aa8a,0xc50475e2a2c1558a,0x8b882c8a68d3cd0,0x4d39834314114266,0x8afc51455550f38a,0x7315515515517954,0xbe29cc554514509,0x8aa8a8b155171155] := by decide +kernel
theorem a4 : Q 32 [0x68,0x4abe557c0e864acb,0xaf5321674dbdd249,0x59d4cd303a4b8473,0x5330252774a1f846,0xe0499e0c869b5c8,0x646436ca28a4c063,0x36495eca0d929c76,0x22830a9e0c2a383,0x186c064a0c35830,0xd35c34d29f9b0d26,0x39a08ac1045608ac,0x10410767b359ba5d,0xf8e3359929d67b35,0x9a0d66f5714a6e2f,0xa0b22da094bc504a,0x4e2822822aa69ac5,0xd4de4d04d0456282,0x2aa2abe8aa8be8aa,0xaa4bf15517515564,0x9de2aa2b22ab8b8c,0x5545145145140603,0x45260b7ef82c060b,0xd82d060b29fa51f,0x64a2ecc250f66166,0x154d62b84570b91d,0x9855f4a0eafaa93f,0xd567d65965945145,0x260301bcc36f341b,0xcca7b6d0c0667669,0xb13df0a6cd33b34f,0x59277e98b3a7b855,0x71c2e155167b2415,0xc0e069315939c163,0x315925c56831594c,0x526f8a08ba824d71,0x412678a08a08a69b,0xc8369a4c704d0456,0x29a2aaa92fc5d451,0x55155145571718aa,0x8a6b545155145451,0x45260b5d82c91e0b,0xd82d060b44564b7,0x555559257aacaaca,0xa9b64f60b69acc94,0xecacd9fdaacaa9b6,0x9927c162b24b82c5,0x60b24782d57982e2,0x6f375baadff79aaa,0xaaabcde6aaaaf2db,0xfeaa6d579bcdd9e2,0xc06006d125060324,0xc301890e88ee08ce,0x2000a20a20a4c063,0x30436094c14183a3] := by decide +kernel
theorem a5 : Q 40 [0x455709450,0x1408bb480ad8193,0x38104114b4e280d,0x1498a031466286c5,0x558a0314b3e282c8,0xa0965c5045741845,0x4554d341341158a,0xe83c8a08aa8a28bc,0x8aa8ba8aaaa28a28,0xae8ac8a28a2a2c57,0x4554060345260b19,0x82c360b05b82c060,0xb8cfaa52534392a5,0x2536a508f24b6d4a,0x11e40ad4a7715dd6,0x9a952c258f851861,0x60319b23b85eff09,0x4c4a251a8d45a047,0x2dae33a14e8944a0,0x16811c7720000b2,0x2115bc290a0a3,0xa58775175460319b,0xa7b6476e94c0128d,0x4001d590128e4001,0x6405a358c8e572eb,0xac6a3902ea17214f,0x505056898d26632b,0xf98c06633d8ac766,0x329a4924577141d8,0xa2b7e492581c135c,0xe490aaad8ae4535a,0xb961762b94756c34,0x9b0d76c33d82c76c,0x33db0fb62c00da24,0xb0115c06032400db,0xb01314df147c626f,0xc52cd01441441440,0x6330496e086c1418,0x3a3d0caebd2830ab,0x9bd2c85d75e877ba,0x49a99a60742a7e9a,0x9981ce838126b832,0x19248c959d945149,0x80c66c86d941b253] := by decide +kernel
theorem a6 : Q 48 [0x4b6,0x1a9cd3e69706030d,0x1e0c343830115eae,0x39c83ccb4115e2e3,0x9c9a69b0d15f209a,0x2b04104562b2f782,0x822b04104115a28,0xacccfe8a2b35dacc,0x36b3a1acd1168d40,0x33ba337a06671,0xa8e4722d4131c8d4,0x8d15ab44601a5d,0xf08d411a8a26344c,0x6898d76633d841c7,0x66344532f8aa82c8,0xa0995c5045c41327,0x8a08aa9a64734134,0x1158b89bc8a68aa8,0xaa8bcaa28a2e22aa,0xa98fc51451551711,0x550180d14982dcbe,0xb0d82c1de0b0182,0xc06637317aa62730,0xfaa61754c1ea981c,0xbfe2b2fb8acbdea9,0x79d52efaaaaaa975,0xd5555561eeaaa457,0x45145467b0d839c1,0xbe0301a34b006a35,0x2e7a0501c8e40,0x10280e46a00bcaa,0x8540515144c69331,0x971cc6bb3186c163,0xb31a2296fc504504,0xb6e2ea0b22822822,0x9a6826f20f26822b,0x14d145155548ae2f,0x22aaac3dc5179155,0x145145155c514514,0x982d760b0d82cb5e,0xb4182d102502503,0x500208000000000b,0x3e0049148a49a01a,0x1a0d833c7691168,0x168945a01880d401,0x189409544008c4a2,0xd0a200965c5a0856,0xba81c437880d185e,0x203c4060c71de203] := by decide +kernel
theorem a7 : Q 56 [0x2de5c62d,0x1a8b4156135d622d,0x1a8005baa885a003,0x6f8954405a2d04c4,0xe115dc1267a745a8,0x1c4f3f8a28a4f15d,0xe27b0a38ef144f2e,0x78f96d94f0e77f76,0x5b4eee76fb6574e5,0xeeca707b4dee6bf3,0x47ba67732b987cb9,0xee96dcece1b45146,0x16035d84fc768a29,0x2493a0b38e492581,0xd8ae72485556c56a,0x28bb15ae275fcb0b,0xb15a9ad145266b5d,0x9ac360b1d9ad135a,0x2757e61a9c13a7aa,0x7479a83cc26b838c,0x64139f9cdc180c39,0x782ce20c37f83533,0x67c35bc3438266f0,0x4104c2e082082082,0x9c9ce3e8a28a8c0,0x6bb3d86c26eab47b,0x60e2e351a8b46a2d,0x4ac6403878d4012d,0xa70750dfeadc4001,0x440cce0026070814,0x15a0e28e28a2dafc,0x577886c25e3bc511,0x68d4003500deeaa6,0x80e45a69bbc7239d,0x4046a00726991c23,0x5046a2898cdce635,0x198c06630d847c76,0x634408c0001b7c6a,0xdae8d9e8003911a,0x350006a39e4d8e69,0x7fc23498e82099a6,0xb5536b11ca35144c,0x6d6f31aecc67b31a,0x21171d98d149248d,0x7f8d6fb146afc924,0x8d15f3924697dd6c,0x5738dc135ae58dd8,0xae5145869361aed8,0x67b0878ed868b0d1] := by decide +kernel
theorem a8 : Q 64 [0x9d490333aa5,0xcea11ac525a6754b,0xa952ba7df4b4cea9,0x73a84609f1d2b5dc,0xe8245fd4830fa1bf,0x514617eaec2ee3bf,0x4a7ea29022aa9020,0xec602cccee061160,0x38192027d780c070,0x20820820c0419053,0xfb8a8a2931576286,0xc5558a531511c8b4,0x6a2d1a8b52b19000,0x25514a0001440b6,0x2c840a0a507129,0xe28a2dafc577886d,0x51de2883f78946a2,0xd1a8953b2156e2e3,0x12807e7168025b4f,0xbea1f5d5b8800051,0x218009efc2b45a8,0x1415a0e28e28a2da,0xfc577886c2de3bc4,0xa629f3c504f8e282,0x2822aa0b22827bf3,0x41341158a68aa822,0xb155345145155155,0x1551551455455451,0x75458aa8aaaa28aa,0xaa9b45145260b0d8,0x2c2be0b0182ca60b,0x446ba8005ba9ddd0,0x273f40002308d3e8,0xd45b6cec6a2db67,0x6b105915e6d62097,0x69edc014c6e10a82,0x14268a2a309a2135,0xd84c361571d84d11,0xa8d4722d47af06a7,0x588d46ba8001dbd1,0xcdd0387800234ba0,0x197cc5e1137d045,0xbf45145145101aec,0xf61b0a78ed144016,0xca05a81435006a39,0x1028002aa06a35d,0x4f4eb1155588d50a,0x8214268a29309aec,0x26884c360b1d84d1] := by decide +kernel
theorem a9 : Q 72 [0x480820,0xdb21059908301829,0xa0db250512f21064,0x20c155f73735159c,0x67a2c15514164164,0x165d7582c82c82c8,0x2c82c820aa8a2930,0x58cd5447aa7b5506,0xa94c54438a0b2282,0x87f1411590611411,0x5534d04d04562b26,0xa1dc504554517dd4,0x55552eb8a28a2aa2,0x8a28ac8aa80c0703,0x4982c660b43782c3,0xe0b0182ca7ea19d,0x9659850becc2cc2a,0xa15d09f0a11e141f,0xb30aa507f55f5531,0xfaacb2ca0dd96598,0x1c0e0693018cd05e,0x827103a0e0653150,0x3e282c8a0a05c5b4,0x184504504554d341,0x16d06d341158a08a,0xa8a2aaaa6c5d4514,0x5555145b45645145,0x145545645d450180,0xd14982dcbe0b0d82,0xc060b4182c0604a0,0x4a00082000000002,0x940012291493480f,0x4bb41b83b5a30e80,0xe811819203100460,0x4602480118a40490,0x4ed36b1682eda8b9,0xe36f437ea28c2fd4,0x380d77e8efd298a,0xd01ea84cc6ca01d5,0x6586cb0d36c9ecc6,0x633198d86cb0cc6c,0x34d98cffe633182d,0xe6fb31b0cb8e6331,0x87fde6c355866361,0xf8cc6e355555e6f3,0x61a6d86fb79b85d2,0x4b25b10ad5b10a54,0x920823f3a081f3c2,0x4104467532391c8e,0x5de0d85fc77b4791] := by decide +kernel
theorem a10 : Q 80 [0x255d29e2829,0x4714149f8a08a08a,0x9a09a6a3bc5379e,0x4504554514557514,0x5d55758aa8a28a28,0xaa8a28a28a2aa8a2,0x8a4c16882cf60b0d,0xf82c060b298228b5,0x35533413403c9a2a,0xa09a29a81a01a699,0x1d1a6a15d1af2701,0xb2d26ecb51b2c66c,0xb0db2c36ecb01b2c,0xa7854978a92750d3,0x71a81a29aa9a01a6,0x97fcd409a89734d1,0x5542ba69a91f1454,0x6a28b2dadecb19b2,0xcf6cb45961af6580,0xd96531522e2ba9f4,0x34d5a1a2b34014d1,0xc9a697dcd17026a1,0x1f0ae8268ac5171a,0x8a2cb49b2c66cb3d,0xb2c42ecb45960365,0x94e4487a41c188ff,0x623dc194830115c,0xe41808ae1a8ef34d,0x86c26826822b0411,0x58acbde0820c22b4,0x1f8208208adb8edc,0x759a39d14566f5f5,0x9b9fd66dc759ba7c,0x146f8a2a35d233cd,0x15534d04d341159a,0x2aa09a2f269a68b8,0x8a6e069a5e7469a8,0x774680c06cb463b2,0xd1658cd961b65869,0xd96036594c4a251e,0x80350117eb2039d5,0xd639168960af42b9,0x75d62d1cea0082bc,0x86a01b9721441445,0x131a2dcc6898c666,0x30db4e8663298a8a,0xf1414538a0a27c50,0x4504504d04554d34,0x1158a68a08a28a2e,0x3a8a28a2eba8a2aa,0xae6c554514514554,0x6033da4c161b058,0xc1618f0580c1653] := by decide +kernel
theorem a11 : Q 88 [0xa28208a98715615,0x2be957c90f405f45,0x41158a0822b1410,0x45685741053ae282,0x8ac500514c6ea0b,0xea14d01a2a334066,0x8ccd0d9a1f734066,0x94d39e2aa29a09a0,0xa15d08df94504515,0x36e97f5929e90741,0x15e0197cf9e62f51,0x10e867481f451451,0x452603199ec3622f,0xf780c06894c54e3,0x820ab019682caa9b,0xf80a6dc189770602,0xec060b0588ff045d,0x418082082c820820,0x820b2ac15c060345,0x46a86d50f3aa0354,0xa609aa8208aa8208,0xaa8285c70308a08b,0x11560525f220082,0x8a7040041313820a,0x6980c2082811535,0xe280d1498a3314f6,0x2877c5018a534d3a,0x67e0299780a63e02,0xeca50fe85f060298,0x74bf8312ee0c0699,0x4830149fd4d22f11,0xee0d28d745f83017,0x6d04cae7c730f820,0x820d20a05d2de1b0,0x180d18580c662270,0xeb80c0603299a08a,0x1b45045045901d3,0x326041008261790,0x186022a59c501a2a,0x31466286c510f8a0,0x314a62a37c580b22,0xc050fe28228228b2,0xa08ae820c88cf07,0x2041307c80c30114,0x6280d1518a33143,0x62873c5018a53d2e,0x941565b2dd4c285f,0x8ce863ba1c95fc08,0xae4d4cc74d083539,0xa6a66070208264f0,0x649246406c80d151,0x80c66c86d955b253] := by decide +kernel
theorem a12 : Q 96 [0xb401283101a8,0x4a25510005a046,0xa200a29c2b45aa90,0x614e89503886f101,0xa30bc577880c4be3,0xbc4a639128d45a35,0x12cb6b4cc8562251,0xa81a81a895442d00,0x51000460a27c2b4,0x5a814103880f101a,0x293c577886c4ae3b,0xc4a60022aa00305b,0x8185022c90140e99,0x2083203054ff8a0,0x33da4c55d8a1b140,0x62aac52981281280,0x2080004a0010052,0x800648a452293ce8,0x668f7076b462d004,0x7ab7dc4a2d9464ea,0x350047a89404900,0x230230124342046a,0xda6d62d042b42d8a,0x7df145149e29dfc4,0x67e8ef1298940944,0xa000235900250255,0xa1406a39168953bb,0xd4e8940342e4284f,0x741475175adeea26,0x319ba7b1238eddd1,0xc80820c841d602ec,0x841829a0c06420bb,0x39060bec16722ab3,0x9155141059641741,0x65927782082082e8,0x2caa8a293058cd53,0xdaa237553dea94c2,0x69e709e213c53be6,0xb64d789ad3789ec2,0x66331e2c364d789a,0xd366373b84d369b0,0x982cc66b7d84c271,0x37db0d52739ac261,0x389becd6a9adf6ab,0xccd69b35bedf6ecf] := by decide +kernel
theorem a13 : Q 104 [0xd2ecb297,0xd652be1280329469,0x94167b16a62d4c59,0x4de90f34fed118a3,0x788c44063381b943,0x8531a51a5074da43,0xa61a51b2584a00ca,0x50a4fd3241cd2fb4,0x4623145f11018ce0,0x6e50e68c45338d29,0xb81d243a022bc04d,0xb4168022b40b0488,0xff9240406080c151,0x39a8820304360d0c,0x129aa508d52a2c84,0x79211d36b4234a5f,0x5b6423ca536dad53,0xa9a6d6a5523ad4cb,0x9447ba868f9b5308,0x6e146150fa2880c6,0x70d0e129aa6995a5,0x4baa0ad654e54aa6,0x9494aeb6c84794a5,0x65a94a3f59651434,0x3cda1a1c28c2ab45,0x1018ce10dc253014,0x9f2291d47e68d400,0x6ad46868a69a6a3b,0xcd341c2c87038d35,0x14596a1765a2cb5d,0xb2d1659ed9743659,0x4d46ea2f5544eab2,0xa1f55955aacaa9b6,0x4f6a1769acd959b7,0xfdf6caad3698c3de,0x60b1582d1ce2b059,0x9fc16aa6c16a0f79,0xa81d555e6aaaaf8d,0x571aaabcd5e5b7fd,0x54daafb79b85c000,0xd40950400000002,0x2bc051048a4524d2,0xed06d00c4ce3b453] := by decide +kernel
theorem a14 : Q 112 [0x2595d6251a8d4,0x5a0472dad3ba14e8,0x944b28005a046b20,0x235900124e11b,0x5c28547414751751,0x75ade0319ba7b197,0x8eddd1c168340d0a,0x9f05ba42a28ee9a2,0xcb02ea7367c92432,0x2aaf05105ade031,0x9827b05105560e8c,0x128d40d40553a75,0x3a0251c8d4008d40,0x5a353553e395cbae,0xb1a8e41a17213363,0x84694fd046a2898d,0x466354b98c66633d,0x8c9c766329aa5253,0x6a508f254a4b6d4a,0x11e496a65c922eb5,0x2950f8d7eb4d4a96,0x10dc28c30b018cc6,0x2e3b8518746a1a94,0xd2680c05dd84c6b7,0x9240551e0a20a8c0,0x63304f60aac14416,0xe78944a2d128b44a,0x9dd0a744a2500002,0x34ee400016a5001d,0x4e11abc28828ea2e,0xa2ea8c06337436ea,0xf1dbba3004a25035,0x150eb20251c8d40,0xb202d12c158e572,0xebac6a01bc85c851,0x51144c69331a9fc,0xc6033186da63b319,0x4c4babac4a2d12a9,0x5d758944a0000473,0x2000132000211a9c,0x28828ea9ddd45d49,0x80c66e86d9a1ba53] := by decide +kernel
theorem a15 : Q 120 [0x124b24814b3a,0x172b3a924105ca41,0x2d9d0c8e577e51e1,0x9e0d823bc8e29ec6,0xbc2500d032db43b1,0xab29a6d21da2a9c5,0xafc462b9e28ef633,0x81b8ab8530250250,0x390000b000024080,0x294004809148a56f,0xa4500d06e0ed2320,0x22ad5c18b4f0602e,0xc713830d15c06030,0xd60bb39061a69b25,0x3559c9a6ef341041,0x7416410410417416,0x51456693018cd661,0xb598cfd66b475994,0xc4a25000d4059fac,0x80b44b0563916da0,0x2c800685c8510511,0x44c6b2731a8cc633,0x3186da63b31a2966,0xe826924134965fa6,0x58c68f68c68c60ac,0xd18f18d86b274635,0x8e2969926d98e269,0x32d631a4db31a381,0xcb18d36f038c60b4,0xf18f18cc6fe758fa,0xc5d61e1358398d5f,0xeaf7577ab9d86adf,0x61a6d5ae7b31bedc,0x9e633198d86d3619,0x8cc7cb72798cc693,0x731b0cdce6331a2a,0xcf61acd866361f8c,0xc6e361acd86ac759,0xbcd869b61bed57ef,0xe712894098a9e801,0x1cb6b00096d02359,0x16405a154e92f0,0x8dbe1532986d6a91,0x2a8eaaddd45d6b78,0xc66ea23371dbba3] := by decide +kernel
theorem a16 : Q 128 [0x11a804554416,0xe1280502bc79202b,0x451f820820e80e74,0x1c2aefc5451498ab,0xb15114f62aac5298,0x12802d0170f80802,0x940000e400bb7590,0x2452cdd2294686,0x68370768a6000005,0xbfe0200a5000c801,0xc80394b04d120e61,0x22963e9469143341,0xb83b45302502502d,0x20801280000200,0xa500048a452c5d22,0x866837076b460000,0x405680000005d7,0xac82452c3d28d0cd,0x2283608ed14c4bcb,0xac0d79000a16a04b,0x680005bba3500055,0xab85a894042a0854,0x10a1319a2884d60e,0x135184c3634f1d84,0xca602e9c0940e401,0x32004a0000094011,0xc014a000000b2097,0x3e914aff4a343347,0xb83b4530b970230b,0x8f00648011ae1ed6,0x4616fe005bba486,0x5a78a52cfe9b5894,0x4b2a4854c237b859,0x6de1b451597abdd1,0x5180c663471da253] := by decide +kernel
theorem a17 : Q 136 [0x965b6db6,0x5b5bb0bb2ebcdb2b,0xb0bb2ebaabce2e3d,0x5d65db5d65368a29,0x37d8cd361b1cf8ed,0x3653025128940004,0x6b200722d09dc816,0xe51a8b45a254eec6,0x1723a7416e578f80,0x685c851052c75175,0xb5eea2635dba1b1c,0xb8eddd18005a2d16,0x816a056a001a8940,0x40a04b005542d46a,0x3512a745f56b8b8c,0x4a85416a284d1452,0x6135d84d10986c16,0x3b0994d2492a7487,0x3aa5c924b4cea972,0x48599d5ae55020e7,0x55b9604979d56fa8,0xfa93058cfd0daa3b,0xf51f5f6e00035017,0x9ebc7002005a05a0,0x7200b50a6aa8904b,0x4ab8002c824536bd,0x229769147b1bb8ed,0x14c00104000000a4,0xf4a78002c8245229,0x14bb48a3d8dbc76b,0x4639128d45a3512a,0x744ab1128d40d401,0x2a885a04a0288000,0xa51c2b45a8141038,0xa38a28b6bf15de21,0xb1b38ef1298b4002,0xd0230620179e0012,0x8954404b2a523a00,0xa4fc2b45aa905d4e,0x811a0710de28a30b,0xc5778a235f1de253] := by decide +kernel
theorem a18 : Q 144 [0x341c0da2,0x822822c9a02819a0,0x38104e9f01ce83a0,0x22b0bc501a2a3146,0x6280c50d8aab14a6,0x2b15c505916d0611,0x4161f8a08a08aa9a,0x2da6f26826822b14,0x115514517515554e,0x8e28b68aafac5f15,0x517d15d155145145,0x1450180d14982c66,0xb0182c360b5582c,0xa7b4a2e9bd9978fa,0x3ba652bcd0166676,0x3b9d99d170b8539f,0x8b24920ad82f8b7a,0x78af17197198af16,0x2b558adf3e34a34a,0xe9b4f74d84a18ae,0x65b65a239bc4630,0x3e2311018ce06e2a,0xe68e68469589f81d,0x243a02c47c040590,0x2280c07450dd2404,0x60b01c101a2a304,0x6086c1558253423,0x54aa545a959211a1,0x1c61fa11ea5529d5,0xb6a5dca2c8479450,0xe5f3684370affe14,0x515180c670aae129,0xc61bc645617c6415,0x6320ab1982b80820,0xc84167d0648593d8,0xb0180c84180b3184,0xe2c160a727141645,0x60f82082082c82c8,0x2082cb3fb0590591,0x5b05d81eab01d565,0x7feae0e66caacb27,0xb5fbaefd6beaaf65,0x51ecd0d56554dafb,0xd7ce9ff15a59c567,0xf738f969d579af7d,0x7aeaaaaaaaf8d545,0x555571e0d54daaf3] := by decide +kernel
theorem a19 : Q 152 [0x1a1c0ed4c,0x336f74935329c239,0x81d34a75330298fd,0x1dce827870648653,0x2d6590eca28c2c06,0x336476cb37d929aa,0x4476b42394b35d99,0xe847a9a6d6a954b3,0x1d97ea2a7530e49d,0x5b65945908f28a1d,0xfe6d0b2de10dc28a,0x30b018ce141c2531,0x1b7dc47adbebb488,0xd79eb7fa54bf488e,0x5b5d74baeba44705,0xf4c3e389ddf5a7d7,0x2386d151b91d1018,0xcc77e3b72394c08c,0x8c5a046a9023548,0x1181180324008c46,0x2480092097f08ed,0xe16a51a4374a34a2,0x3198edc774e8c4a,0x250caf02390811a9,0x5d6538944a04a264,0x5a04b6ac84a02dd,0xd64225dc2944aa3a,0x37436e80d185ba0,0x31d78edd29d32b64,0xfb25e995e21b7591,0xecb21e10dc39ba65,0x74b91e975d861869,0xa6d72b3de2b6f861,0x86986574b1fe56c7,0x74b7fbe9d9f1f51c,0x58df0b2ca2cb19e1,0x95c32b965b6db65b,0x5bb0bb2eab67b657,0x61765d7557dc4ebf,0xab2cbb6baca6d145,0x260319a6c363a71d,0xa6ca7b4a68196db6,0xf72c818b53269a2d,0x4cc7578c3788c51c,0x44063387b8ab8dcf] := by decide +kernel
theorem a20 : Q 160 [0x12cb6db6cb6b7,0x61765d79b65b5bb0,0xb4fdd975d55e7171,0xeaeb255776d7594d,0xa28a2fb19a6cf63e,0xf1da6ca600168b45,0xa05a814001a8e404,0xa004a231550b51a,0x8d46b2b7dd622fab,0x11aa1504284c068a,0x4c26bb0980c261b0,0x58ec265390104190,0x832105d92830580c,0x602ec84182c1558,0xe33915514105964,0x1741b5975820820b,0x20ba0eaaa28a4c16,0x3354f6a8ed569baa,0x5377c6ee38e29b72,0x7bb2bf59f5d75d6e,0x3709ae7f155bbb2b,0xf59f5df536eb4bd3,0x6d270986c269f74d,0x78acd679f099ad10,0x9c4fd2c7aa1bf737,0x8a6f171a6fd55545,0x568ffa9bf5360462,0x3032663a0046236f,0xb81181188dbee046,0x2480b42e3d52a95,0x48118b4345d52ada,0x5a1ea90234d38479,0x70b52c9fa51a5adf,0x4a203198f7c774e8,0xed961a597f488c46,0xdf711cb2d34d223b,0x5a0f4d2cffa44699,0xf75d3c7db4c32b64,0xbcad1451018cc7ae,0x3b9594c5a04b2831,0x1a8025128954400,0x16867ba88029970a,0xd16a741753a2d40e,0x21bc4068c2f15de2,0x31e78ef12989447,0x6b023d2c2cef0235,0x2d36b128940965ca,0x9405a00490012420,0x52859d673bac8f75,0x14616e8ce11dba53] := by decide +kernel
theorem a21 : Q 168 [0x9404100000000,0x9cf00041048a4522,0x9769141b2178ed68,0xd2492a74f73aa5c9,0x24b4873aa5c92356,0x75738f5e81073aad,0xcb039d56fa8fa930,0x18cfd0dacc77ea3e,0xe8c46231188ed72d,0xb4bb488c4623d575,0xf4bb488f5d7dc691,0x1ab8e27a7d69f5c8,0xe8a29372386c0633,0x2138edc8e5303512,0x8b400195e989e801,0xcf23908266a0351c,0xdaeb1a8953a6c2b1,0x12806a71c2e4728d,0x411a8a2636d798d1,0x31aecc67b20b8ecc,0x6539050419083210,0x5d90830534180c84,0x1761ac182c145e45,0x545d455450426082,0xe82cb2d4f0410410,0x5d05954068a4c163,0x35436a903d501aa5,0x3d5a8fadbadaca7c,0x588f8dbaf3cda131,0x5e3cebaaa9bfe717,0x1eae309ab8eb8aa8,0xa28a4df6bb7d86c8,0xe3b7da205a04a05,0xa004100350040135,0x1c00000136e02450,0xd229140341b1ff8,0xed14c4a251289400,0x46b20351c8b408e,0x54ee853a251a8e45,0xa0472dad3bb185c8,0xe9d1280685c850ab,0xe828ea2eb5bdd44c,0x63374f63f71dbba3] := by decide +kernel
theorem a22 : R 176 3 (p [0x4b2,0xdb6db2dadd85d979,0xe6d9457cbb3b9759,0x71f7197165db7165,0x368f8c668a8d361b,0x2278ed36531188ed,0x62311cb2d34d2231,0x1dac476cb4d3488e,0xde69a69118af9767,0x76d30cad19586d19,0x47f8c664471dcaca,0x65b2d96cb6432190,0xcb71e79692d96c97,0x832190cb72d24b39,0x90cb72a9bc964b15,0x9ce585d68baca68a,0x8f96337586c87e3b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 179 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x6b2,0x5f35cef99d8af96d,0xfa4ae2bf4c7eb6da,0xfdb7fb6db6db6db3,0x1fa636db6f96db9d,0x98e669b6ff6dc4db,0x6db05cce266319f6,0xd98c56636d8ac568,0xa28a4df7c93c06bb,0x7df0dbef8edf7ca6,0x1324709e213c48fc,0xd646e6b7de245e6b,0x4de244e133198f16,0x1accd6fbc7966b7d,0x98dafc26130590f9,0x8c27137db0c166b7,0xd84e266b7d84dc66,0xb7d82c39cd69b05b,0xcd145149bbfaeddf,0xc3604e3b77f29bbf,0xa242e41e40ee3898,0xff8fb8f78f3bec77,0xe263ae39fcb1c71b,0xf7d8dbc4e2635e34,0xe33e2ae22efb89be,0xc65d14514980d767,0xb0d80f8ed147918f,0xe677ab8f9d5c7cea,0x30e1317f09ebcc4f,0x5e5f3136db6f531a,0xcc27af2e3e6260b1,0x77e627cc4f905b6c,0x27137d98c1613e42,0x60b0180d149b3b80,0xd9dc06cee1b0171d,0xb3b80dd75509e2e8,0xb7aacfa9b7459fd7,0x4c663c5df59f7c6e,0xb5ffae98cc60b31f,0xa9b318afb0c55cc6,0xafede7ee3eabea6f,0x171a3ab7074980c6,0x6e0e7b5ff1db839e,0xdc1ca62b14f55555,0xc6c8a3aac89faaca,0xac82da6b3e5b2eb5,0x989bb2b367f6ab20,0xb12f998938ae760b,0x1588f82c560b1170,0x5aaf34db7faaf357,0xf6f3555555451452,0x60319aff887aff86,0xd7fd06bfe5315883,0xaaaaac87faae3673,0x6ab2ab20b69acd95,0x9f2d9e5acd9fdaac,0x82c560b0f77d8778,0xae260b1582c39c16,0xab8d579aaaaaaaae,0x371a28a293018cd7,0xfc36bfe535ff41af,0xf94c37c35c33c31c,0x2fc2dc2bc29c7613,0xeab09708f087441f,0xcf60ee0de0ceeee0,0xbe3b777a1affbbba,0xffa20ae09e08e07e,0x6e05efbe3b02701,0xf0175ff4403c01d7,0xfc76bfe835ff5ff5,0xff3daffa2bff2beb,0xfe835ff71f5ff65f] := by decide +kernel
theorem a1 : Q 8 [0x8be8afcebcb8f544,0xfe7544705a1f84f5,0x6df2f96dbd4c66ae,0x13d79e41657edb09,0xc4f989f313e67613,0x4d82e66137df33b3,0x182c27c84c168a28,0xa4d9dd76cee8b3b9,0xec1dc76cee534377,0x5f33b42f42741fe5,0x5db681e80e7fe7e,0xe633ef6df2db6eb6,0x99f3b6ff6633df4d,0xb7fb6f96dbe5f2db,0x6db31b0cc6db6db6,0xcaddb6631d76d98d,0xa6636d98da68a27a,0xe79e8a8c06333d86,0xc1bc76894ed63fb7,0x5e75b4f1f571da77,0xf89dbe36b6db76b5,0xfb1fe2d3c6d6db6d,0xb7136d9d7957b6cc,0x639edbc56626f8eb,0x8f8d67fb79ca3e29,0xbd5c78acd14615d6,0xdc06338573dc2ba2,0xce3b857d1baee21,0x3c5d3a7f4e7fd4db,0xa72feba6331e2eb4,0xff7cbf5d3198ca9c,0xc7ea6cc671ec31c7,0x31fab3f7c78b8fdc,0x7d59fa9bc5c68a2e,0xe93018cdc1cf60b,0xe3b70745c1f470ba,0xe138737f37764dbd,0x984d9d984d7d9856,0x7fb89b7fc3fb6797,0xbad9fda6dbfe1e5,0x9abb0da70b4ff7cb,0x6586b3f56653feac,0xc6fd66cb3fb65965,0x9fda28bbb9a7a288,0xc66eee1b777a1bb,0xb94f9347e75e7533,0xfe5c7a99b84ccbc2,0x7af2db6debcc4db6,0xd7e635984f5e6773,0xb05943b6c2713e62,0x6630584f909a6c16,0xf309bef97184c160,0x3019ed26ceebb677,0xdb3b80c11eb7d9d,0xca7c993f33bd5c7c,0xebcea63e13f427ab,0x6cc5f575f2db6dea,0x63f427a8acc3f99d,0x84e269b6ffe627cc,0xee760b6d84e27c98,0xc5623e13e4262b45,0x14526cee60ecee33,0x6773d81f8ed9dca6,0x5fe5ee0b54bbc165,0xce5be0b2d705a6cb,0x3cb1c16a82cafcad,0xcabd6654eb329f05,0xa6ca5ca3c16b3059,0x4382c17338982c6b,0xc87c69c160b0582d,0x360b27f27726f058,0x2c160b05a6c164ce,0x301a293018ccf61,0xb03702f0180c0653] := by decide +kernel
theorem a2 : Q 16 [0x72acfacef,0x589dae35557f59de,0x2e37daabdae3d553,0xf571cef5b537f149,0xfc6dd79417e6d099,0xb7e36ebaaa5dfce2,0xe3d5c613571d7155,0xf6030180d149bec0,0x6fb0d8638edf653b,0x6dd75b5d6e3c59c6,0xde5b7adbab8ed6bf,0xc59c6de79d5c7cc4,0xc16db09c4f9c55c7,0x5c536abcf14deae3,0xc557da28a8d9dc66,0xfb0dbed10bf1dbec,0xa72bad51d4fe575e,0xaa6f6b8d952f8451,0xdd4dcaeb96772db6,0xdaeb71bb0bb2ea81,0xf69e3cb6b761765d,0x4cff531f2e7f711f,0xfd5d16f644fdd95d,0xaeb7594da93a6d14,0x5260319a6cf616e3,0xb4d94d47d45ed6a1,0xea0e9fe9ef2bb5b1,0xfa77a73bad37e569,0x2f2bb5a23a039d39,0xb3caed65be4ae47e,0x3ee30f2b0ff4d70d,0xa28a30b018cc2bc7,0x6894dd771c717656,0xce6d37eba0b3ffc5,0xdf59f536eb5ffae8,0x4c260b15fa9b09c4,0xcd63de13555f5378,0xb8d3699fee3eabea,0x6f171ccd14526031,0x9ccc3614e3b99a33,0x329a63b5fc270e97,0xe96f0ced9e5c228e,0xca6e1cdfa95e94ec,0xa4fb30a4bb39b4db,0x30a1f9fb9dbc273f,0x9afb30997fa5afe,0x91b8f38bfb2cb2cb,0x2ca47a43a28a2a30,0x18ccf61b09f55a25,0x375dc71c5d95facb,0xaeb63f0998f177d6,0x7d77d4dbad7e1309,0x82cc66b7d84fd4d8,0x4e269b47ff55f71f,0x5378b8d36dffeabe,0xa6d579ccd14526ef,0xe339986c25c77332,0x9ccd1951de575ea8,0xdf6b8ed71caeb751,0x9e1cdcb2db6db2da,0xdd85d75b1fea7df6,0xcaec2ecaecfaeaaf,0xb8917eaeb2edaeba,0xd94da29b4515f701,0xaed361b08f1da6d1] := by decide +kernel
theorem a3 : R 24 3 (p [0x96773bb75b6563,0xf9da77bbea57bb2a,0x2fa17dac7f2ba6fe,0xecb6b8f571f2d65e,0xd71cac7eeb58f753,0x7ea6ff728eea6e56,0x2775ac3f3c97f9ac,0x2642fcba2b76d745,0x7e345151f8d1018c,0xfc61b0df1df8ca6a,0xff1396776f2e575b,0xaaef29c3ba9b95d7,0x2cee776aa7db2a73,0xba94eeca8ae84f6c,0xae9bbbb29a399397,0xb92f9239078c7ba2,0x9eedae883a28a28a,0x2880c667b0d86b8e,0xd1d1db6eae39deb6,0xbaf1671b7941fd5c,0x76b5feb6e2ce36f3,0xc82c5613207e7571,0xdb3b9dab7e29b15c,0xcf14ddb3b555c75c,0x557da28a4c06337d,0xa2fb0d8678edf653]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 27 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x6b8cf18e2fc5b8af,0x14e27c4b88f10e1f,0xc3b86f92e19c2fa5,0xf92e15c2784707e0,0xdc1782703e05d2fc,0xa74be03d14514980,0xc667b0d8071da253]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446613011357469647 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127425__k13

open PEqualNP.Outside.V_meta_127425__k13 in
theorem PEqualNP.Outside.V_meta_127425__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446613011357469647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446613011357469647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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

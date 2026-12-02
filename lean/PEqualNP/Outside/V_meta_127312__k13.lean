import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127312__k13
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
def target : Nat := 45093168192749548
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
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 8 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 7 u).words 41 (rootState 7 u).bin = true := by
      change Matrix.binateCliqueM roots 41 7 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 32) (xs := [48, 53, 61]) run (by decide +kernel)
    have two : successiveDrops target 32 [48, 53, 61] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 8 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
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
  let xs := maskWords roots ((code >>> 3) &&& 63) ++ extras dict 5 (code >>> 9)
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
def B : Codebook := ⟨[], #[0xb,0x7,0x13,0x23,0x27,0x17,0x4b,0x3dd7080,0x2b,0xf,0x47,0x43,0x103,0x10b,0x8b,0x53,0x93,0x33,0x113,0x20b,0x1b,0x83,0x87,0x107,0x3080008,0x328aa20,0x2a8b248,0x203,0x63,0x213,0x123,0xa3,0x3080020,0x3080014,0xa7,0x153,0xb3,0x223,0x3184114,0x2aa3860,0x97,0xab,0x14b,0x3490414,0x147,0xc1,0x143,0x207,0x127,0x61,0x2fb7dd4,0x57,0x181,0x1d638a0,0x65,0x38d7080,0x35,0x328aaa0,0x328aa28,0x8f,0x163,0x3dd7184,0x12b,0x1f3ef94,0x38a2a88,0x3dd7490,0xc3,0x31,0xc9,0x3fdf248,0x38a2a08,0x243,0x189,0x3fdf208,0x51,0x3fd7080,0x4f,0x9b,0x117,0x31d7490,0x34d7184,0x3861d14,0x104b288,0x1d57080,0xa1,0x2d,0x10f,0x1d55048,0x69,0x38a2a28,0x10638a0,0x283,0x4d,0x5b,0x3249054,0xcb,0x114418,0x41410c,0x1d14008,0x3861d34,0x45,0x133,0x28b,0x2f3df68,0x3adf248,0x1d14080,0x2f35d54,0xa5,0x2a3,0x3249020,0x193,0x1055d34,0x3249060,0x308001c,0x55,0xa9,0xd3,0x293,0x114490,0x414184,0xc5,0x403,0x1d20080,0x334d154,0x75,0x114430,0x414124,0x25,0x67,0x3a69d14,0x2b8f34c,0x2e9b658,0x3fd7008,0x2f,0x8d,0x149,0x338ea20,0x369aa20,0x37,0xe3,0x24b,0x2a08014,0x3008020,0x3659454,0xe5,0x18b,0x1a3,0x1d63080,0x3861048,0x3fdf288,0x2ba7964,0x2eb3c70,0x29,0x6b,0x1f5f248,0x2b0c114,0x2e18414,0x338eb24,0x3a69f3c,0x39,0x85,0x191,0x253,0x1f3efb4,0x328aa08,0x39d7080,0x3adf208,0x3cd7080,0x1a1,0x1d61048,0x2a8b048,0x369ae30,0x3965d34,0x3dd7008,0xd1,0x11b,0x3020008,0x3861d54,0x3dd7020,0x1d,0x1d20008,0x1f3eaa0,0x1f5f208,0x3080028,0x308aa20,0x3adf288,0x1f,0x59,0x99,0x2a35d54,0x3208014,0x3208020,0x119,0x185,0x1155458,0x145514c,0x1f3ef9c,0x2aa3080,0x2f3df5c,0x3008014,0x318411c,0x3fdf34c,0x3fdf658,0x15,0x95,0x141,0x145,0x183,0x2c3,0x311,0x1155d34,0x1d55008,0x1f5f008,0x3020014,0x3db6f1c,0x3dd7014,0x3fdf080,0x6d,0x10d,0x115,0x161,0x1d57008,0x1d63880,0x1d679a4,0x1d73cb0,0x1dd7080,0x2a21d54,0x2b8f248,0x2e9b248,0x2f3dd60,0x3014008,0x3082a20,0x3124114,0x3184108,0x318410c,0x3184120,0x3249014,0x334d120,0x3430414,0x3490408,0x3490418,0x3490420,0x3659420,0x3820008,0x3c71d34,0x3ddf208,0x3b,0xc7,0xcd,0xe1,0x301,0x309,0x830d4,0x114f38c,0x1155470,0x11679a4,0x1455164,0x145b698,0x1473cb0,0x1f3ea94,0x2a35d60,0x2a83060,0x2a8b208,0x2a8b24c,0x2a8b258,0x3080114,0x3080414,0x30d7184,0x30d7490,0x31d7080,0x338eb2c,0x34d7080,0x369ae38,0x3861054,0x3a69f1c,0x3d57080,0x3d97080,0x3db6f9c,0x3dd5d14,0x3dd7048,0x91,0x105,0x1c1,0x263,0x1410c,0x14418,0x114008,0x414008,0x1061d34,0x1155430,0x1455124,0x1455d34,0x1d57048,0x1d61008,0x1f3ea80,0x1f57080,0x1f5f048,0x1f5f080,0x2a83048,0x2aa38d4,0x2fdf248,0x3014020,0x3055d20,0x3055d34,0x3084114,0x3090414,0x310c114,0x3184124,0x324b080,0x330c114,0x33df618,0x3418414,0x3490430,0x3618414,0x36df30c,0x382aa88,0x3861008,0x38d7014,0x3965154,0x3965d14,0x3c71454,0x3c71d14,0x3dd7060,0x3dd7084,0x3dd7088,0x3dd7090,0x3ddf248,0x3f57008,0x3f57080,0x3f5f008,0x3fdf30c,0x3fdf618,0x71,0x73,0x89,0xb1,0x121,0x125,0x151,0x1c3,0x1c5,0x215,0x281,0x303,0x321,0x14124,0x14184,0x14430,0x14490,0x114020,0x114080,0x414020,0x414080,0x1d36f94,0x1d67184,0x1d73490,0x1f55048,0x1f57008,0x1f6b248,0x1f6b860,0x1fdf248,0x2a20014,0x2a29d54,0x2a8b260,0x2aa3dd4,0x2b24114,0x2b8f30c,0x2ba7184,0x2e30414,0x2e9b618,0x2eb3490,0x2f35d60,0x334f184,0x3860008,0x3863080,0x38d7054,0x3965d30,0x39d7184,0x3a6b248,0x3a6b860,0x3ad7080,0x3adf080,0x3c71d24,0x3cd7490,0x3db6a28,0x3dd5d20,0x3dd5d54,0x3dd7054,0x3dd7248,0x3fd7014,0x3fdf008]⟩
def E : Array Nat := #[0xa0a0a0a0a0a0a0a0,0xff00ff00ff00ff,0xffffffffff00ff00,0xffffffffa0a0a0a0,0x5f5f5f5f5f5f5f5f,0xffa0ffa0ffa0ffa0,0xffffffff,0xcccccccc00000000,0xffccffccffccffcc,0xffff0000ffff,0xffffffffcccccccc,0x3333333333333333,0xff00ff00000000,0x5f005f005f005f,0xff00ff0000000000,0xffff0000a0a00000,0xffffffffffff0000,0xcc00cc00cc00cc00,0xffff0000ff000000,0xff00ff,0xf0f0f0f0f0f0f0f,0x5555555555555555,0xffffff00ffffff00,0xff00ffffffffff,0xffffffffecececec,0xffffffffa0a00000,0xffffccccffffcccc,0x5f5f5f5f00000000,0xff00ff00a000a0,0xecececececececec,0xa000a000a000a0,0xa0a00000a0a00000,0xffffcccc00000000,0xffffffffffa0ffa0,0xff000000ff0000,0xccffccffccffccff,0xff000000ff000000,0xff00ff00a000a000,0xff5fff5fff00ff00,0xff00cc00ff00cc00,0x5f5f5f5f5f005f00,0xa000a000a000a000,0xffffff0000000000,0xcc80cc80cc80cc80,0xff5fff5fff5fff5f,0xffffffff00ff00ff,0xffffffffffccffcc,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xf000f000f000f0,0xcccccccc80808080,0xff00ff00ffffffff,0xffff00000000,0xff00ff5fff5fff,0xffffff00ffffff,0xaa00aa00aa00aa00,0xf000f000f000f000,0xffecffecffecffec,0xffff000000000000,0xffff0000ffffffff,0xff00ff00,0x5f005f005f005f00,0x5f5f00005f5f0000,0x5f5fffff5f5fffff,0xccffccffcccccccc,0xffffffffaaaaaaaa,0xfffffffff0f0f0f0,0x5f5f5f5f,0xcccccccc,0xffff00ffffff,0xffffffffffff,0x3300330033003300,0x33333333ffffffff,0x5f5fffff00000000,0x5fff5fff5fff5fff,0x8888888888888888,0xa0a0a0a000000000,0xaaaa0000aaaa0000,0xaaaaaaaa00000000,0xc0c0c0c0c0c0c0c0,0xcccc0000cccc0000,0xcccccccccc00cc00,0xeeeeeeeeeeeeeeee,0xf0f00000f0f00000,0xf0f0f0f000000000,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xff00ff00ff000000,0xff00ff00ffccffcc,0xff00ffffff00ff00,0xff5f0000ff5f0000,0xff5fff5f00000000,0xffa0ffa0a0a0a0a0,0xffaaffaaffaaffaa,0xffccccccffcccccc,0xfff0fff0fff0fff0,0xffff0000aaaa0000,0xffff0000f0f00000,0xffff00ffffff00ff,0xffffaaaaffffaaaa,0xffffcccccccccccc,0xfffff0f0fffff0f0,0xffffffff33333333,0xec00ec00ec00ec,0xff00ff00ec00ec,0xff00ff00ff0000,0xff33ff00ff33ff,0x3333333300000000,0x4c4c4c4c4c4c4c4c,0xa0ffa0ffa0ffa0ff,0xaaa0aaa0a0a0a0a0,0xafafafafafafafaf,0xccccccccffffffff,0xccffccff00000000,0xf0a0f0a0a0a0a0a0,0xf5f5f5f5f5f5f5f5,0xffaaffaaaaaaaaaa,0xfff0fff0f0f0f0f0,0xffffffff00cc00cc,0xffffffff5f005f00,0xffffffffa000a000,0xffff,0xff000000ff00,0xa000a0a0a0a0a0,0xaa00aaaaaaaaaa,0xf000f0f0f0f0f0,0xff00ff00ffffff,0xfff0fff0fff0fff,0x55ff55ff55ff55ff,0x5f5f5f5fffffffff,0x8080808080808080,0xa0a0a0a0ffffffff,0xa0ffa0ffa0a0a0a0,0xb3b3b3b3b3b3b3b3,0xcc00cc00cccccccc,0xccccccccffccffcc,0xeeeeeeee00000000,0xfcfcfcfc00000000,0xff4cff4cff4cff4c,0xff5fff00ff5fff00,0xffa0ff00ffa0ff00,0xffa0ffa0ff00ff00,0xffccff00ffccff00,0xffccffcc00000000,0xffccffccff00ff00,0xffff0000ffff00ff,0xffff00ffffff0000,0xffffccccffcccccc,0xffffff00ff00ff00,0xffffffffaa00aa00,0xffffffffaaaa0000,0xffffffffcc00cc00,0xffffffffcccc0000,0xffffffffececcccc,0xfffffffff000f000,0xfffffffff0f00000,0xffffffffff000000,0x33333333,0x33003300330033,0x5f005f00000000,0xff00ff00a00000,0x5f4c5f4c5f4c5f4c,0xa0a0ffffa0a0a0a0,0xa0eca0eca0eca0ec,0xa8a8a8a8a8a8a8a8,0xaaa0aaa0aaa0aaa0,0xaaaaa0a0aaaaa0a0,0xaaaaaaaaa0a0a0a0,0xe0e0e0e0e0e0e0e0,0xececccccececcccc,0xf0a0f0a0f0a0f0a0,0xf0f0a0a0f0f0a0a0,0xf0f0f0f0a0a0a0a0,0xff00ff00aa00aa00,0xff00ff00f000f000,0xffffa0a0ffffa0a0,0xffffffff00a000a0,0xff000000ff,0xff00ff00ff,0xffffffffff,0xffff0000ff00,0x4c004c004c004c,0x5f005f00ff00ff,0x5f00ff005f00ff,0xee00ee00ee00ee,0xfc00fc00fc00fc,0xff000000ff00ff,0xff00cc00ff00cc,0xff00ff00330033,0xff00ff00aa00aa,0xff00ff00cc00cc,0xff00ff00f000f0,0xff00ff0fff0fff,0xff00ff33ff33ff,0xff00ff55ff55ff,0xff00ffff00ff00,0xffffff00000000,0x3ff03ff03ff03ff,0xa0a0a0a0a0a0a0a,0xfff0fff00000000,0x11ff11ff11ff11ff,0x5050505050505050,0x55ff55ff00000000,0x5f5f5f5f4c4c4c4c,0xa0a0a0a0a0ffa0ff,0xaaaaaaaaaa00aa00,0xaaffaaff00000000,0xaaffaaffaaffaaff,0xcccccccc00cc00cc,0xccdfccdf00000000,0xccdfccdfccdfccdf,0xecececec00000000,0xee00ee00ee00ee00,0xf0f0f0f0f000f000,0xf0fff0ff00000000,0xf0fff0fff0fff0ff,0xfc00fc00fc00fc00,0xff00ff00cc00cc00,0xff00ff00ff5fff5f,0xff5fffffff00ff00,0xff80ff80ff80ff80,0xff88ff88ff88ff88,0xffaaff00ffaaff00,0xffaaffaa00000000,0xffaaffaaff00ff00,0xffc0ffc0ffc0ffc0,0xfff0ff00fff0ff00,0xfff0fff000000000,0xfff0fff0ff00ff00,0xffff0000ffaa0000,0xffff0000ffcc0000,0xffff0000fff00000,0xffff00ff00000000,0xffffffff004c004c,0xffffffff00ff0000,0xffffffff4c4c4c4c,0xffffffff80808080,0xffffffff88888888,0xffffffffc0c0c0c0,0xffffffffffaaffaa,0xfffffffffff0fff0,0xffffffffffffff00,0xa0ffa0ff,0x5f005fffffffff,0x7f007f007f007f,0xa000a000ff00ff,0xb300b300b300b3,0xff00ff00ec00cc,0xff00ffa0a0a0a0,0x13ff13ff13ff13ff,0x5f5f5f5f5f4c5f4c,0x5f5f5f5f5f5f0000,0x5f5f5f5f5fff5fff,0x5f5f5f5fff00ff00,0x5f5fffff5f00ff00,0x5f5fffff5f4cffcc,0x5f7f5f7f5f7f5f7f,0x5fff5fff00000000,0x5fff5fff5f005f00,0xa080a080a080a080,0xa0a000a0a0a000a0,0xa0a0a0a0a000a000,0xa0aaa0aaa0aaa0aa,0xa0b3a0b3a0b3a0b3,0xa0f0a0f0a0f0a0f0,0xa0ffa0ff00000000,0xaaaa00aaaaaa00aa,0xaaaaaaaaaaa0aaa0,0xcc5fcc5fcc5fcc5f,0xccdfccdfcccccccc,0xccecccecccecccec,0xccffccffccecccec,0xdfccdfccdfccdfcc,0xdfdfdfdfcccccccc,0xec00ec00ec00ec00,0xf0f000f0f0f000f0,0xf0f0f0f0f0a0f0a0,0xff5f0000ff000000,0xff5fff5fff4cff4c,0xffa0ffa000000000,0xffff0000ffa00000,0xffff00a0ffff00a0,0xffffffffffa0ff00]
def p8u4d0 := pageBank E 12 1 9 #[0x1fc]
def p8u4d1 := pageBank E 11 10 14 #[p [0x1ff,0x3d43fecefb55ec5,0xfb16eebdb67aedf3]]
def p8u4d2 := pageBank E 10 44 23 #[p [0x83386c03fa9,0x8077530156a600bd,0x4c016a9815e50c2d,0xf3b01fe5603bcac0,0xab95805f2b00b656,0xaf4ac0cf10001fa],p [0x80ba6203fe8,0x4077d08157a080b2,0x6203ee84075d0815,0x3a000bf430af6ea0,0x7ed540edaa82ab55,0x176aa02cd0c19eb],p [0x53f,0x6300f50005e98c0e,0xfb081fa6103b4c00,0x7fd0c157b082aa6a,0x3de94073d0c05bb]]
def p8u4d3 := pageBank E 9 64 32 #[p [0x83005c260080fe9,0x830058260080fa9,0x18302bca005829f2,0x18580ef218581572,0x185805b218582bd2,0xbd2b0540fd1,0x185819e2000007fa,0x3d2000005f9],p [0xc05ba000405d2,0x80ff9005429da,0x18540eda1854155a,0x1854059a003029ea,0x180419c3001419c2,0x18300eea08300fc2,0x8300ec21830156a,0x8301542183005aa],p [0x8080fd2000029fa,0x8080ed2001c28fa,0x1808153a08081552,0x10280f7910280e79,0x14059208080f92,0x829ba08080e92,0x101c28ba08081512,0x10280f3910280e39],p [0x429d3000c0bd3,0x18040ed300140fd2,0x140ed2000c0efa,0x40fd20028297a,0x1804155300141552,0x18280e7a08280f52,0x8280e5218040593,0x1405d218080eba]]
def p8u4d4 := pageBank E 8 33 38 #[p [0x4040a03c,0x45010280e1181407,0xa0e401804059200,0x20203f440083029c,0x2006050670b00830,0xec2c020c0550b00,0x83005824180203f0,0x5060080f81000030,0x2f48000140fd1000,0x300f480000405d1],p [0x60503b,0x48018040ed20020a,0xa548018141552c0,0x20a0394801814059,0x2c020203a4802808,0xfd1000010a74800,0x81c28d2c02020544,0xb010280e394040a0,0x3d45010280e51002,0x20a6490101c2892],0x1429d2]
def p8u4d5 := pageBank E 7 2 47 #[p [0x30080814,0x708a020501c2811]]
def p9u3d0 := pageBank E 12 1 9 #[0x1fb]
def p9u3d1 := pageBank E 11 22 14 #[p [0x4fec3f30,0xf6c3d33fe8efa57e,0x957a17e85baafeab,0xda67e99eab7eadf2],p [0x8fedf,0xfb1fed1fb5feeffb]]
def p9u3d2 := pageBank E 10 140 25 #[p [0x20c,0xf101067280833840,0xc2dfa0216e9003a7,0x68b00bf2442df21e,0x16f9030b7c8405be,0x42c2df22e16f9090,0xb7c8032be5d02dd2],p [0x60c,0xfd08067a85833d40,0xd9fa0067fd09067,0xa80123f40419d218,0x2fc91067a87833d,0x40c19ea186cf5670,0x67a8b833d43091ea],p [0x202,0xc924016e8000bf20,0xc2bfa0215e900387,0xc8a80bf2442bda1e,0x15ed030af684057b,0x42c2bda2e15ed090,0xaf68031fb5c02bd2],p [0x63,0xfd09016e8080be40,0x405da0202e900127,0xe8101ff20815f922,0x2dd08016e8580b7,0x4081bba5c02dd630,0x16e8080b6404059a],p [0x160a,0xbd0a1ade8482af42,0x8f77a020ab901055,0x68082aa44405fa1e,0x2dd03017e8180b7,0x42005fa040dfd000,0x6fe800bbf45c05ba],p [0x207,0x790103b68081da41,0xc8afae2077d11055,0xe8182bf4006bfa2e,0xabd003dfe8082ba,0x4280ff914077c8f0,0x55e8182af420157a],p [0x1007,0x7d0b03be800f3f41,0xc7bfa003dfd001a7,0xe8081fe4040fda02,0x7e90022fe801c7f,0x45c0efa78077d090,0x3be838f5f4d00efa],p [0x5,0xed1100f4c7807a60,0xc03d31001e98b00f,0x4c2007a65c03d312,0x1e98600f4c0817a,0x4000bd222077d0f0,0x3be8181ff40c0efa],p [0x7afd000c7,0xe8184ef60c29fa00,0x14fd0024fe8027bf,0x40165fa009ffd030,0xfcc0017e40c03db]]
def p9u3d3 := pageBank E 9 198 35 #[p [0x30083384080,0x10670804186ce133,0x80419c2170083384,0xc0106708041848e,0x14300419c2030085,0xba400033a7680000,0x1e90085805d1003,0xa00bb206130b5c80,0x6caf9019d02dd2],p [0xb0083384080,0x10674800026ce900,0x19c03d2090083384,0xc0106748000248e,0x90021803d2010283,0x3a20067017e40418,0x2e88184c196a030,0x833c40601067284,0x4020ce10780419c2],p [0x180bf2000,0x8017e400040dfc80,0x1bf9000080be2,0x101764000202e,0x8818042bd200019c,0x3e402150174400e0,0x2f88184c2b5a000,0x1b1fb406700af480,0xc020ce90400419c2],p [0x1053f2000,0xc7e40c040adc80,0x86bf9010102ba2,0x34016e4440202c,0x90400405920b0080,0xb240801016480404,0xdc9170040592630,0x80b24dc01016489,0x202c90004405f9],p [0x837a4002,0xe00f485c0202c900,0x18c03d2090080b24,0xc010164800dc01e,0x90081405d1001200,0x7a41e0203ae40078,0x2fc800d005f9010,0x101fe2020203f640,0x40407e8800088bf9],p [0x60082aa4020,0xa3dd4800047afc81,0x84c053a002480bf2,0x3016e8000003f,0xd0180405b2030080,0xb342201017483c02,0x2c90180405d2030,0x80b241001017481,0x202e9008081bd2],p [0x10501fa2780,0xa039e40414076880,0x6015790001ad6f4,0x49055e400b40ab,0xd018041572030082,0xab41e01055480c02,0xaa90400415520b0,0x82aa40801055480,0x41435a9048041552],p [0x60081da4020,0x71eb48d002076942,0x40ed2002c81df4,0x20722b49c402076,0x90002829f9000016,0xbf42201055480c02,0xae9000046bd2170,0x82aa400013df480,0xc14077c800d40ef9],p [0x1e007a40c0,0x103f48040e3de900,0x47bd2001a007a4,0x8400f48040a07e,0x8800140fd1000016,0x7f4000122f4800e2,0x1e9002200eea004,0x381dd42e0103b48f,0x20769048040ed2],p [0x817a2061,0x3039e80006077d00,0x111ea000021fd4,0x60103bc8000a07f,0x8818040eda000281,0xfb2220103b483c02,0x769018040fd2030,0x81da4100103b482,0xc020769020040ed2],p [0x2017a4000,0x10e748240205e900,0x180bd200008fba4,0x136f48002205e,0x90003c0bd2000181,0x7a4000802f480016,0x5e90001439d2000,0xb817a4000902f480,0xa3ee900014dbd2],p [0x853b4000,0x302f6800027ae900,0x431d20309806a6,0x6010a748000214e,0x90000493d20000a7,0xba40001227480002,0xb2e9000053fd2000,0x201ba60001077480,0xc0205e9058040bd2],p [0x6,0x46bd0004c297a000,0x1a4af400920a5e80,0x214f90000c0bf2]]
def p9u3d4 := pageBank E 8 112 42 #[p [0xc0101,0x64400201819d2000,0x20c0774400201419,0xd100020536744000,0x81491d10000005ef,0xe440083005d100ce,0x101744600830059,0x1010c01017443098,0x419420008060670,0x804300491c200000,0x300f4800000405d1],p [0x5901,0x6e40008088bd1000,0x2020a74400000431,0xd100005a016e4300,0x80815910002021af,0x440008083b920068,0x1016440008f8059,0x1002201017440018,0x405d10010010174,0x400200405d100020,0x206f440000041bd1],p [0x10e,0xf4800080889d1000,0x6010164800201805,0x9200080501744000,0x87005d100020506f,0x440009b405d10000,0x1077440120040bd,0x10000005dfe4f008,0x80e910078010174,0x46008080f9100680,0x10174404200405d1],p [0xb20103,0xb4800082829d1000,0x5a00f4800000147,0xd20c020a03b44000,0x8d40ed1f0020a039,0x4400086015510006,0x15ad48000924155,0x100b401055480002,0x8c15520008060554,0x8000808f5d10c260,0x10144800092405d1],p [0x8700,0xf0800000439d1000,0xc0503f4401a0040b,0xd100008402f44008,0x8140ed1001e0503b,0x440018140fd10010,0x503b440028f80fd,0x1000a071ef440000,0x1489d100005900f4,0x80388040bd101100,0x103b080438040ec2],p [0x8b00,0xf4800184c0b52000,0x514f4800009c0b,0xd200000551748000,0x1e00bd200008b02f,0x480018040bd10016,0x102f440000100bd,0x100120102f443098,0x40e5200080603b4,0x80008380fd100060,0x103b4800022003c2],p [0x60123,0x5480098042952000,0x69200d4804900429,0x520000cd00f48000,0x36c03d200010800f,0x4800001889d20000,0x40774800000453d,0x20002050a7440008,0x153dd100002700f4,0x800000545d200020,0x54ff440001e003d2]]
def p9u3d5 := pageBank E 7 20 39 #[p [0x13807a20f,0x503b440180444c,0x88000101dd100000,0xaefa2000017b7441,0x640202c882d00405,0x910005180ba21b60,0x101644000021de88,0x201805910040603,0xba2000015ef46018,0x1802c8800005efd1],p [0x711,0x3a2000cd02f44000,0xaf3e880000453d1]]
def p10u2d0 := pageBank E 12 1 9 #[0x1fa]
def p10u2d1 := pageBank E 11 34 16 #[p [0x73fac1fa25fa13fa,0x71fabdfaa1faaffa,0x3fa03f203da03d2,0xadfa99faa7fa05f9],p [0x1ffa07faabfa87fa,0x11fa17fa9ffa85fa,0x4bfa2ffaa9facdfa,0xa3fa37fa9dfac9fa],0x77fa23fa]
def p10u2d2 := pageBank E 10 221 26 #[p [0x57017e40,0x405f901017c40405,0xd901017455805f90,0x2197e40065f9d801,0x7e53005f953017e4,0x863f924017e4086,0x1f900187e74005f9],p [0x54017e59,0x805f951017e46c05,0xf94e017e59005f90,0x211fe40047f96301,0x7e4e405f960017e4,0x4805f909017e4e00,0x5f95e017e54005f9],p [0x5300f48e,0xc05f911017e43c05,0xf903017e55405f94,0x3017e42005f90b01,0x7e53c05f942017e4,0x81bf90006fe4b80,0x5f925017e45c05f9],p [0x900f480,0x455d20600f480507,0xd21e00f48040bd10,0x32b7e95803d20326,0x7e801ddfa006f7e8,0x499d20329fe8011,0x3fa006afe80153da],p [0x102f64e,0xc03d21100f483c03,0xd20300f482003d20,0xb00f48049bd20400,0xf489403d21700f49,0x4403d21b00f48044,0x1d2b000f484803d2],p [0x102fc44,0x403da0f00f680c03,0xda0800f682c03da4,0xf00f490803d20400,0xf685c03da4e00f49,0x9003d20900f68e00,0x3d25e00f481803da],p [0xf00fc80,0xc03f25500f490c03,0xd20800fc82c03f20,0x400fc85c03f25400,0xf499803d23900f49,0x8003d20900fc8180,0x3f25000f495c03d2],p [0x32f7e80,0x157da03287e801df,0xfa00717e80caffa0,0x457e801b3fa0052,0xfc80c03fa0b00fe8,0x9fa0900fe8000,0xdfa0002fe44403f2],p [0x537c80,0xc25fa0b097a80131,0xfa3b04fe84413fa0,0x487e8005ffa0304,0xfe82411ea1b04fa8,0x2425ea031c7e8012,0xdfa0040fe401c1fa],p [0x4cfe80,0x11ffa0010fe80c37,0xfa0b0dfa80051fa0,0x3277e8012ffa006f,0xfe80cc9fa0056768,0xc73fa004dfe8010,0x1f900727e80cc1fa],p [0x3217e80,0xc4bfa004efe89411,0xfa0b12fe800bfea0,0x1bfe40057fa030b,0xfe85c4b7a032a7e8,0x139fa0071fe80cc,0xdfa0053fc80ca3fa],p [0x315e80,0x15ffa00547c80c87,0xfa03047ea4411fa0,0x48fe801b5fa0305,0xfe82c11ea0b043e8,0xc9ffa0070fe800c,0x37a00577e8015bda],p [0x9debc,0x807fa036b7ebc407,0xfa03297e800a5fa2,0xf01fe80d9dfaf001,0xfe80c77fa1101fe8,0xc1ffa0307ee80c1,0xefa032afe801cbfa],p [0x12b,0xfa0032fa8008ff91,0x12c7e800b1fa7607,0xf6800edda7507fc8,0xebf20f0c7e4003,0x1f90309fe80c277a]]
def p10u2d3 := pageBank E 9 447 35 #[p [0x530080ba2000,0x5cfe4200431f480,0x1dc05f901010c7a2,0x72017e400480df,0xc9200405d100068c,0x3f20202187440006,0x30fc8010861f1000,0x8c3a200cf017e40,0x21202ece800405d1],p [0x1e0080ba2020,0x20ff4400021fe8b7,0x405d1560080ba2,0xd197e4040432e,0x88000c65f900218c,0xbb200011974401ae,0x2fc8041c05f1d80,0x80ba2024c017440,0x11202fc802a405d9],p [0x2e0080ba24a0,0x1017445c0202e8a8,0x80405d11b0080ba2,0x22001746c00202e,0x88080847d1000088,0xfa2c601017444802,0x2e88480405d1011,0x500ba20c01017441,0x80202c880a0c05d1],p [0x837b29c0,0x101745900202e89c,0x405d15e0080ba2,0xc0101664ec0202e,0x88880405d10f0080,0xba20601017442002,0x2e88580405d1012,0x680ba20801017440,0x4040de8800041bd1],p [0x101037e2000,0x106fc5500202e8b3,0x405d1390080ba2,0xc00101744180202d,0x8a800405d1570080,0xba22201017640c02,0x2ec8400405d94f0,0x80ba28401017441,0x202ec808081bd9],p [0x90900b52009,0x6017e400700dfc80,0x2ac05d9004500bf2,0xa5017c40000baf,0xc8001005f9000083,0x7f20006016e44402,0x2f88180405f1550,0x80ba28601017442,0x202f88200405f1],p [0x688ff200e,0xb017e4000623fc80,0x2047f9000588ff2,0xe9017e4022802e,0xc8042c05f1004d80,0xbf2003906fe4014c,0x2f88184805b9004,0xc00bf20090017e42,0x41002f4800241bf9],p [0x6880bd2002,0xe06fe4005c0d7c80,0x27405f90012837f2,0x5f017a4005602f,0xc8185c05b9004e00,0xbf200a7017c40132,0x2fc8023c05b9001,0x80bf200005e7e40,0x12e02fc802b005d9],p [0x30780972006,0x2015e4015002f880,0x181f900002fff2,0x1608017a400c202b,0xc802b405d900002f,0xbf20093017e40006,0x2fca08081be9002,0x80bd2000f06be40,0x60dfc801041be9],p [0x7a4065,0x300f48011201e900,0x35403d2004a80b72,0x65017a400226af,0xc80000d5f9003b00,0xbb20075017c40c26,0x2bc8004c0579002,0x900bf2000206fe40,0xdfc8183c05b9],p [0x1700817a2360,0x102f4400023fe889,0x40bd10900817a2,0xc0102f44040a3ee,0x8800b403d11e0081,0x7a2020536f440cac,0x1e90180499d2007,0x7007a400de00f480,0xc9fc8000d53da],p [0xc807a43c0,0x800f08103c01e900,0x44c03d2001d007a4,0x3c1200f08183c01e,0x9088040bd10f0081,0x7a2060102f442002,0x5e8858040bd1040,0x817a2000402f440,0x40a1ce88000439d1],p [0x3083a40c2,0xc00f48005801e91d,0x1803d20609007a4,0x120600f48000c2ae,0x9030041dd1000083,0xba2060141f4801da,0x1e90480507d2006,0xe807a41e1e00f480,0xc3c01e90035003d2],p [0x3008aba4160,0x11574800f201e909,0x455d209008aba4,0x125f44440c01e,0x90046003d2220300,0x7a4002200f480c0c,0x1e90302003d20b0,0x3007a4080600f480,0x806e90d81803d2],p [0x309007a4161,0x200f08013001e902,0x4803d23b04807a4,0x220900f48012001e,0x9000bc03d2030480,0x7a4120800f082402,0x4de90202403d21b0,0x4807841201107482,0x40304e90484803c2],p [0x4c807a4008,0xf00f48004201e901,0x86c03d20b0d80784,0x81b00f48005001e,0x90180441d20b0088,0x3a40004107480034,0x1e90006802d2004,0x6807a400aa00f080,0x240e881ac003d2],p [0x302007a4080,0x800f481010016905,0x81003d20002137a4,0x62500f48013a01e,0x91282003d20b1280,0x7a4005f00f080002,0x37e8800ac03d2030,0xb807a4081700f485,0xc4a01a90194403d2],p [0xb0400784160,0x800b480c024de900,0x23803d20000a0ba2,0x81000d48002001a,0x90209803d2001300,0x7a4440400f481066,0x1e9000cc03d2190,0x2007a4220400b481,0x1e01e90203c02d2],p [0xf201807a4065,0x200f4800a401e917,0x80c03d20300c1ba4,0x440300f480c7601e,0x90880c03d2030780,0x7a4060f00e480c1e,0x1690182003d2910,0x4007a4009100f480,0x1b401e90182c03d2],p [0xb00817b2000,0x402f6400021cec84,0x8040bd9004a807a4,0x6500f08000247e,0x88896003d2002c00,0x7a4005d07f480000,0x5de90780431d1000,0x863a2061300f480,0xc2601a90004c0352],p [0x70807a4006,0x100d48015c01e901,0x90803d20327007a4,0x9700f4801be01e,0x90199003d2031c00,0x7a4009600f480002,0x81e88038003d2032,0xf007a40004037680,0x20eec818040bd9],p [0x328007a400e,0xf00f4801c401e901,0x95c03d20045007a4,0xd900f480c0205f,0x8858040bf1000201,0x7e200010e7c42402,0x5f88000431d9030,0x9806b406ce00f4bc,0x601e90193c03d2],p [0x32a807a400e,0x500f4800c401a900,0x2bc03d20321807a4,0x65400f48013801e,0x90038c03d2033300,0x7a4063900f480136,0x1e90000501d1007,0x2007a4066000f480,0x806f9000041df1],p [0x32ff2000,0x355f680000c6fc80,0xd4bf20002007a4,0x600f4800000ef,0xc8000c0bf9000581,0x7f200000e7e40012,0x5fc800040bd1000,0x863e2061300dc80,0xdac01e97880c03d2],p [0x2d3f2000,0x315be80006a7f900,0xc42fa0005885d4,0x3146e800006bf,0xc8000d59da0001a0,0x3f20000647e40006,0xa6f9000248ff9000,0x9826f40009146a80,0x3fd0000d03f9],p [0x19d7e4000,0x30c7e40000c1fc80,0xcc57a0001abf74,0x3547c80000c2f,0xc8000187f9000198,0x6f40003576e80006,0xaded0000cbfea000,0x18dff200081bfe40,0x1637fc800018bf9],p [0x1a53d4000,0x3237e40d2813b501,0x84c8d79000184ef4,0x3745e800070cf,0x90000dcf7a001784,0xef40003735e80007,0x15ed0000ccbea000,0x191ff200032c6e80,0x260fbd0000cedda],p [0x59fe400227ffc80,0xfff900079bfa4,0x37f48001e73e,0x900000e7d2003b06,0x3b200750c7c4001e,0x7eec8003cfbf1000,0xc1fbb200003f7640,0x307df880000fbf1]]
def p10u2d4 := pageBank E 8 412 43 #[p [0xae7a22,0x20218f04200404,0x31e8803b80405d10,0xc01010c722000231,0xff4402900202e88,0x3900405d1082400,0x80ba200480106f44,0x30900202c8801200,0x43fd10001068c3a2,0x6011874400000,0x202e8806780405d1],p [0xb100809a20,0x2340101544001802,0x2c8808780405c10,0x30087fa2001601,0xff440000081fe88,0x90043fd1000900,0x87fa202140101744,0x1b8020de880031b,0x805910001068cba2,0x60119744035c0,0x202e8804480405d1],p [0xc0101037226,0xc0c0101644001840,0x2c8861600405917,0x4060080b2201da01,0x174403740202c88,0x6a00405d13c0800,0x80b82103c0101744,0x78020de8860f00,0x405910000009a3a2,0x8020ff4400041,0xa1fe8805880405d1],p [0x790080ba20,0x22a06f44008802,0x2e8830300405910,0x40300ba2000c01,0x6f4400b00202e88,0x6090040591120600,0x80b22000c2a01644,0x88180202c8a20300,0x405910c080080b22,0x2c0c010164420180,0x202c880020180591],p [0xaa0080b820,0x20d11f4403ac02,0x2e8800180447d10,0x80088fa2001601,0x11f4403a40202e88,0x41405d1061200,0x80b2201300101744,0x20480202e8804800,0x405d112080080b82,0x1012010174400240,0x20de889090040581],p [0x9d0080ba20,0x4a0106f44017c02,0x2e0801580405d10,0x6170080b22013201,0x1744023c0202c88,0x1080405d1081b00,0x80ba20000015e744,0x58044002e8800208,0x5d1001a0080ba2,0x34010134400044,0xde880468040591],p [0x80800809a22,0xc08010174400109a,0x2e8804980405d10,0x30080ba3040202,0x6f0401040202e08,0x4280405d1000f00,0x835a200080106f44,0xc020de8802080,0x41bc1008500837a2,0x1a2010170400b80,0x20de880170041ad1],p [0x837a20,0xc1e0101644183c02,0x24880000057fd11,0x6080080b82011c01,0x164420400202a88,0x80040551083300,0x80ba200660101744,0xc8100202e8800200,0x43bd1000101077a2,0x10ef4488100,0x20268840400405d1],p [0x610080aa20,0x15f744000002,0x1dec804b80405d10,0x960080ba2007001,0x6f4400100c02cc8,0x4a8040591006500,0x80b8200220135744,0x26ae8800017,0x405d106130080aa2,0x26010154401480,0x202e880008081bd1],p [0x3780ba20,0x7301744000026,0xdbc80018ac04b90,0x4988ef2000000,0xefe400100202e88,0x310040551000000,0xb03a20000010efc4,0x2700202e8804d80,0x405d1003900837a2,0x806016c402280,0x202e8800000575d1],p [0x2e005a20,0x62d00f44002c5a,0x1e880000105bd10,0x2d806a2005a12,0xf4400245a01e88,0xc8040bd100040f,0x17a2003c010e744,0xe80205e8800201,0x4dbd100ec00817a2,0x1160102f4400000,0x601e9000000593d1],p [0x2f00817a22,0x4100102f04001012,0x5e8800480439d13,0x6090081782001201,0x1ff4400040aa2e88,0x9090040bc1002200,0x817a200080602f44,0x18021ce8800201,0x47dd100010e0fba2,0xf00102f4404440,0x205e8800017003d1],p [0x13807a20,0x40e74400ac02,0x5e8800205c0bd10,0x2100817a20c3601,0x2f44586c0205e08,0x206c0bd1002800,0x817a20006011ff44,0x2c023fe8800001,0x7fd1000046007a2,0x2c240102f0400102,0x405e891048040bd1],p [0x1902017a20,0x220402b4400101e,0x5e8800203c0ad10,0x302017a2000808,0x2f4400101005688,0x58100bd1002700,0x817a202240102f44,0x805e8800880,0x438d1000f00871a2,0x6010e74400200,0x21c68801380439d1],p [0xbeba20,0x8060f748007802,0xee88000005f9d10,0x61300816a2000601,0x14f4400040a29e88,0x453d1000102,0xb33a200000166744,0x58200205e0800000,0x439d1000408016a2,0x82602f4400880,0x805e880020cc0bd1],p [0x3a0083ba20,0x220107744000c02,0xee880040041dd10,0xb0083ba2000801,0x77440000080ee88,0x83941d1000000,0xa83a200360107744,0x48020ee8800480,0x41dd10001072dba2,0x1a6010774400000,0x2f5e8800f00431d1],p [0x40d81ba40,0xc2800e48000044,0x20e9000581841d20,0xd01ba400001a,0x334800100c2ce90,0x20e80dd2000403,0x4ba400080903748,0x245801e100001e,0x40dd200220083ba2,0x8060774400180,0x2a0e880160041dd1],p [0xc0ba20,0x240125f44002402,0x4be88000005e9d11,0x6060400784000810,0x354800002006a90,0x20184d92000003,0x9b2400080619f48,0x640806e9000881,0xcd2000403023a4,0x80604348002c0,0x806e9001081803d2],p [0x913007240,0x123300f08881012,0x169040482002c20,0x91400704005e01,0x1074800101220e90,0xd02403d2001a04,0x805a400120120744,0x240301e8840484,0x803c2007904807a4,0x24240115608000c0,0x24be8800580497d1],p [0xb0d005a40,0x2361a00b48026834,0x16900000111bd20,0xae3a20006aa,0xf08000c0240e88,0x580481d1000002,0x103a200000125744,0x24a68800804,0x8035200090091fa2,0x260900d4800240,0x282e880080240352],p [0x220ba20,0x65f00f08000c02,0x37e880040046fd10,0xb008dfa2000001,0x62f44000002b4e88,0x18ac02d2000415,0x805a400062100b48,0x2c420161000208,0x402d200031400724,0x82800f4800000,0x26be8800186802d2],p [0x2208006a40,0x442600e48006420,0x1a9000803c03520,0x400863a210200f,0x948000c2001a90,0x18980392001004,0x6a4004c0800f48,0x2040100129041302,0x2d232040400584,0x161000d4858101,0x16100000111dd2],p [0x373806a40,0x5e1300d48000c02,0xfde88001c6403520,0x2209806a4000665,0xf08000c0247e88,0x19600392001307,0x806a40000032ef48,0xc0218e8800000,0x585d1000000adfa2,0x6014174400100,0x236e880000046dd1],p [0xb2fa20,0x407764000002,0x29ec800009c03d90,0xacfa2002201,0x3ff440000027fe88,0x17431d1000007,0x9f3a20000183e744,0x7ce88001a5,0x3c200030091ba2,0xd281300d08184c0,0x246a8800184c0352],p [0x300817a20,0x160102f44002402,0x5e88001ba003520,0xb07a2000662,0xd48000c0280e88,0x591d1000002,0x3be200000163744,0x229f8800009,0xc03f1000373006a4,0x161f44000cc,0x201a9000180503d1],p [0x37863a2000073,0xc7440000066fe90,0xce7d2000009,0x862f2000000627e4,0x67eec800000,0xcfbf100000201ba4,0x10774400000,0x29fc80000004ff9]]
def p10u2d5 := pageBank E 7 178 50 #[p [0xc01,0x34644000000043bd,0x1000162010eb4400,0x20180591000008,0x120ff44000020243,0xfd1002424010fe04,0x43b80404d10010,0xc0218e440770300,0x40591000008310ff,0x4400003290059100,0x10e4010134400639,0x4059100100c240,0x1644000020903fd1],p [0x440806,0x124400403020059,0x100100c080124400,0xb020180591001882,0x101604000032140,0x59100840c0101644,0x40d8180591002c,0xc20016440000d01,0x8059100003406012,0x44004030b0059100,0x1074060164400403,0x780591000010013,0x470400002004d1d1],p [0x88d,0x164400049804475,0x1202424010160400,0x4030480591001012,0x601644009160040,0x5810000f20601644,0x30a81b910000,0xc01356456060400,0x4058100000c010ee,0x4400408018051100,0x20060144400403,0xcc0591006408060,0x1644000020183b91],p [0x20401001,0x11472040400404c,0x1001010010eb4400,0xb080040551581010,0x101304000022380,0x5910000200106d44,0x98041b51000c,0x5601012440041080,0x404d1000000200ef,0x440000000543d100,0x2c34010134409a0d,0x404d1000034015,0xb440000d0041ad1],p [0x65b,0xd4400000010b75,0x10000082d0974400,0x2d8480351000012,0x5c00b44000020245,0xbd10000125b00d44,0x91684803810000,0x8ec02b440000222,0xc0bd10000065d016,0x4400002004d3d100,0x6420010154400008,0x43b51000220010,0xef04010040040551],p [0x1,0x7df44011020240ad,0x10010120802b0400,0x90400438c1002450,0x102e04000178047,0xfd1000008091ff44,0x4a3003910010,0x121202f040000309,0xc03910000000114f,0x44000021e00ad100,0x4e5c00b4400000,0x9c03d10000065c0,0xb4400000010b8d1],p [0x10200f,0x29440000001053d,0x1001020080294400,0x4130200ad1006408,0x802b0400b020200,0xac100004f1600d44,0x104fd10000,0x82b02b440031080,0x40ad1002c420102b,0x4000020840ad100,0xc500102e4400002,0xa00bd10000068c0,0xe440000001119d1],p [0x4201,0x77440000206c1dd,0x1000008120774400,0x43403d1000008,0x907744000020396,0xdd10001d40107744,0x2901dd10001,0xa401077440000234,0xc1dd10000081e077,0x4400009804535100,0x11700f4400011,0x400b51000044260,0x2e440000c8400b51],p [0x806,0x1464800003004d79,0x10000161a0334800,0x4d0680cd2000008,0x2c07744000020e81,0xdd1002c100107704,0x20401d510000,0x833077440000c81,0x1dd100002204073,0x44000020201dd100,0x8080734400005,0x8101dd100021c010,0x7704000002141dd1],p [0x4,0x253440001780481d,0x1000008092074400,0x480494d1000000,0x181f44009090049,0x781000008061b644,0x186d910000,0x3210035480000801,0x8115200000c26046,0x4800408018105200,0x100c260424801902,0x1810c2000016100,0x354800b0201810c2],p [0x1,0x627440000000cf9d,0x1000000017f74400,0x80043151000000,0x17cf44000040046,0xdd1001010011b344,0x19080200242002c,0x2008009080000001,0x16fd10000080135f,0x440000001171d100,0x17ff4400001,0x80494d1000000dc0,0xf440006e00494d1],p [0x40,0x7744000098043151]]
def p10u2d6 := pageBank E 6 37 50 #[p [0x806,0x34e4401908018051,0x1000020060ec4401,0x3020051120400c,0x801047204030200,0x48100100c080ea44,0xb0801805115810,0xc080120400b0d01,0x8049102683406012,0x440000d019429100,0x8063464400404,0x8483f810010ee060,0x1244004031c80491],p [0x806,0x35e440000c8401d5,0x1001020080714401,0x9020201cc1002c08,0x807304000023a81,0xcd1000008d207344,0x19080200a410010,0x122d096040092d84,0x803010000200134d,0x4400404004d2c1c8,0x4010010110401004,0x43a51584010010,0x11040000d005f0d1],p [0x601d100,0xc081b64400403,0x206c91006420060,0x410800b080181042]]
def p10u2d7 := pageBank E 5 4 50 #[p [0x6420080710401004,0x4d241c8400c080,0x1005610030200401]]
namespace Cp8u4d5
def R := chunk B p8u4d5 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d5 i n := chunkSafe noNext ok
theorem a0 : R 0 2 (p [0x2cb6db,0x6ab008600b4b2745]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d5
namespace Cp8u4d4
def R := chunk B p8u4d4 p8u4d5 2 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d4 i n := chunkSafe Cp8u4d5.safe ok
theorem a0 : Q 0 [0x341110040af,0x805f02bc1d3c1981,0x184aa43200093390,0xb815e099e0ac08d4,0x859216a3aa62184,0xa8104023a26c4016,0x836da403f9290a8,0x185400c121596c1,0x400208030a812401,0x855d11100e998052,0x1525124023c56c03,0x3808f01ff0d02844,0x2a2b61908cb60a00,0x184440a0692902c1,0x1100ed40290a9289,0x2068340cc0ac08e1,0xac00a81581244432,0x50a8184a40a1514,0xe0663044404f6bb1] := by decide +kernel
theorem a1 : Q 8 [0x416,0x6b0596e21e0710e0,0xb26da6d600f02f4d,0x6c01e8ea6e23b5da,0x8a2820822a3a8213,0x454756450076486,0xbae80384304964e,0x8a12a90400020ae4,0x2e26e4cf04783540,0x859216a2d35a12a0,0x4100834d880ac106,0xd8486c88a4904054,0x829258e057c99826,0x786811a42a4a0481,0x338397074e099d08,0xc1ac2542190004b1,0xc02f90b072f0d023] := by decide +kernel
theorem a2 : Q 16 [0x492080a9,0x4243626e0ae01fe,0x8f068111482006c,0xf3d0bd6376b70d86,0x88249200c4993780,0x3f057ba9b83382b4,0x964b6db5586c01e1,0x440ec01eb2773a5b,0x885754d1dd33a5b9,0x7a68ebaecdb64d,0xed6ec8540a153299,0x428276a92050a90c,0x994ca4320502ebcd,0x2ea4820a2a00da1,0x7937a66e847c360a,0xc0c03103a93a00ee,0xc2c1651f8dc2bd0b] := by decide +kernel
theorem a3 : Q 24 [0x2142190,0x4adc79c28f872f,0x8d06b08508200010,0xd8f390b963d5b06a,0x410504d24473cf26,0xf057baf386c19818,0x888023ce3ce26e1,0xd3e19835a8a4d6a8,0x24cf3c01f80bdd79,0xc360cc2552190004,0x8f851f137099f0a,0xc1ae25428a49025a,0x17803f42dd28f86c,0x15a810b2147a994d,0x684a8104023a26c4,0x560836c2408f911] := by decide +kernel
theorem a4 : R 32 1 (p [0x492080a90424ad,0xc79c08f84cf8d06b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp8u4d4
namespace Cp8u4d3
def R := chunk B p8u4d3 p8u4d4 33 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d3 i n := chunkSafe Cp8u4d4.safe ok
theorem a0 : Q 0 [0x4aa490480000,0x84bf159e18fc3cf8,0x2ef856176902924a,0x248001f079e2b609,0x1c1e7a4af4930bb1,0x450407c11510184c,0x5045d450427880d1,0x405eb6ab15f358f,0x3aac7dd066804121,0x515b013048540301,0x8080001842402001,0xa49402041090cc76,0xdb405e1219d68652,0x52494092405dc0b,0xb848702ee12bd08c,0x2ed2052494492401,0xe0d0681981584981,0x1c5d8a28201e08a8,0x80c262822ea28213,0xd6944134d558cc01,0xcc6ab11a0cd60054,0xac0024848098142,0xa001849402050a85,0x44b818281a59401c,0x49433042406f5bad] := by decide +kernel
theorem a1 : Q 8 [0x5006e06935,0xc8540a049110130,0xa8a716e0b244404f,0x63b502ff9f234f29,0xaff200ea042c90b4,0x92754c5b09502080,0x1d137200b2017c,0x104106db4826f24a,0xaaaaaa08a892aaa2,0x8a031451407496c1,0x27f9f2c69e766be,0xa33188c46150030a,0x8542a15048565b05,0x208030a80180,0xc09c010401854082,0xc2ae8888074cc0,0x2902924a249202de,0x5bc23f816f495e9,0x2604692410052002,0x849e3863f097e1e,0x7c177c685d842849,0x4800009e38f38ac,0xf2b705df1a176001,0x80848000863f1e70,0xc7e123c487c330bb] := by decide +kernel
theorem a2 : Q 16 [0x485494090,0x57008e00fc01ba0,0x4f001e28a1304f04,0x5d406084c1151018,0x4c5c407a82e2e91e,0xab49f35f35f3988d,0x566b095092590000,0x8f2c7049e42e0b,0x7817786811854221,0x5008e1508e21c040,0x24888140d252007,0x244403b5dada24e0,0x5e04e4b8bda6aaaa,0xaa8a280d15550450,0x1ea2b2032486cbec,0x49fe7f3e1a47becd,0xb188c00341090000,0x7f069e093c1a788,0xfe121e0cc08e903f,0x25121eb6a24d25bd,0x7146db6d24864893,0x8938d38d38b3a4f9,0x78cd56230954925,0x90000006f2672170,0x69e0b7817782b023] := by decide +kernel
theorem a3 : Q 24 [0x4aa,0x49048000006782b9,0x2b89b878f2678d5c,0x1a00540338124443,0x2050a8184a40a151,0x4e0663044404f6bb,0x105f85f29be44653,0x35a810b24ad25129,0xb10950208001009b,0x90159017e0820836,0xc2436425248200a4,0x1001093b70c9e12b,0x816f079f0d093081,0x8249000013b71e7,0x15bc0b78adc3424c,0x3010900010c9e3,0xce193847f048f066,0x12612a9049200002,0x12bc56f864e05bc1,0xe7c15849a4904014,0x800570829258e0d3,0xc99c16f02ef0d023] := by decide +kernel
theorem a4 : Q 32 [0x2aaaaa,0x8a280c9555055455,0x15501d25b0479ce1,0xf969b519af9ccc66,0xb3585400c2a00615,0x8cd60a001040185,0x409200c2b1d88857,0x47817507f4409c9,0x1e705f3520828ac8,0x11e1001695e4de25,0x7d337497e1b056aa,0xaaaa28a0301aaa8a,0x280c062b20301843,0x8257e0ee52ff3e19,0xc3c2cd9598c0c03d,0x821c210249d06f75,0x5bdd13f05ab3e370,0xaf4ac0603451d6dd,0x406880f5c7501db7,0x3d49d4907f077558,0xd38b3a6d3633e598,0xe0b0582cd60b05c4,0x3c0e21c1649aea0f,0xf34d36b00726da6d,0x600f4d35b007a3a9,0xb88ed76a28a295f9,0x5f83b8a08a08a88a,0x28a08208a8ea08a0,0x8a88ac8a0dec90c1] := by decide +kernel
theorem a5 : Q 40 [0x2810b2067a,0x8b4d684a8104020d,0x36202b041b61205f,0xc88e09fc05ee863a,0x4904014800bf0821,0x21b1370573b704df,0x78c1a9542a492152,0xa22550a954084600,0xd242a54440a044c1,0x6e850425c1f9b270,0xe0be00e042520a40,0xb70800b3cf4af76f,0x58ddf1c361a00804,0x9200c492057e4de0,0xa7c64f869dd31f83,0x382b803815f26dad,0x84e900731749c5bd,0xac474d6ca747486e,0x96f3badd884f84b9,0x4c69da62bfc803c4,0xec14e92c9674a71,0xaea926934ce94e4,0x1ec13fa69a68eba,0xecdb64ded8ec8542,0xa15028542a650a09,0xdaa4810425d2050a,0x90492050a90c994c,0xa4120502ebcd02ea] := by decide +kernel
theorem a6 : Q 48 [0x301110040ef,0x81bf02be01fe0e70,0x1e4873928dbada8,0x93496f5b69b49b49,0xb486f364f15f4d90,0x7a4f9638cd566b49,0x44a6c5412481bf9e,0x7829f3cf093baf38,0x6c19c1606fc09cb7,0x338878b70191dda6,0xc623a69ad84e75d2,0x1c275bad09f07f2d,0x893dcde769a28ac8,0x208a8dac8a08b4e2,0xb24e25b6425c1dc,0xe624ec4ec9efb35e,0x6330954820001023,0xe067c0af806f835c,0x7801501ae04911,0xc8142a061290285,0x4538b7058222027b,0x1da8639c3f22bfc9,0xaf94c01e25424a25,0x2412067a5a57829f,0x2b7e85baacf0d82b] := by decide +kernel
theorem a7 : Q 56 [0x9241015,0x2084816f03be047c,0x57c20e003d21525,0x124041c07f80e701,0xae013e0078428410,0x816f037e067c0,0x47c1fe003c0a110a,0x80ff0c8465b05000,0xc222050349481608,0x88076a01b5e618e3,0xcf6b8b90cd555555,0x5545155504501a2,0xcaa4924305f6c9e7,0xe70efb48f26f340,0x5cd610a124120000,0x3de1b1e72573b72,0xc7bc60d028442a03,0xdc321180cd400308,0x88140d2520582220,0x1da806d7982fcaed,0xb190c05d2082903b,0xe082692139e79378,0xc9f0d3ba63f0d833] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp8u4d3
namespace Cp8u4d2
def R := chunk B p8u4d2 p8u4d3 64 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d2 i n := chunkSafe Cp8u4d3.safe ok
theorem a0 : Q 0 [0x141215009,0xe050a80982603050,0x3084804003492,0x8040c48261219821,0x219d6867179f8cd5,0xf1027c49bcb66aaa,0xaaaaaa82aa24aaaa,0xaa82280c95550786,0xaf0d1541569a5105,0x4663e63eebea3ada,0x8dd3ce66f8d77482,0x3d24d24e36e24ca4,0xd3296edc65a692d9,0x2fd24bf8d38d38d3,0x896de663e82eece5,0xae67e5aeafe7ee33,0x59aec00a803f0009,0x212026050a800612,0x5008142a1512e060,0xa06944b250cc1090,0x1bd6eb7c663e4b41,0x725a4c964de8b007,0x55555555514501d2,0xaaaaaa0aa8aaaaa0,0xced59da2a8aa80e5,0x44135775f4df767e,0x9afbf4df5dc6635d,0xaec1059037641641,0x2510d82c82c83682,0xc86d90ddb2b2c92c,0x924355aac0bc09eb,0x6b333f49afbb0d69,0xd869359aec104360,0x3ec82c836a2c86d9,0x590494590590794,0x5939b27325925926,0xf74f59abf937beba,0xcd69d862359aec10,0x590176416412510d,0x82c82c836821b059,0xdda8b2cda733980,0x7b24b269ab319803,0x98d66935988cf6bb] := by decide +kernel
theorem a1 : Q 8 [0x1450985f822e,0xa03042608a880c10,0x9e2034510a709f55,0x84783f8379cc2dd5,0x601e150485405785,0x42a150ae2dc64000,0x921201000d24a11,0x49214e208486608,0x48675badc52bc1dc,0x19f1267a49bf1355,0x55555554514064aa,0xaaaa82280ed5787c,0x309f5455406a8aa8,0xd52d84d4695ff3f,0x9a8ddbe76e9ea336,0xc6239425e926924b,0x76e24d24d2494ede,0x49a497c97c23e9c6,0x9c69c69c692dd295,0xe95e53e53e5aeaee,0x7deafe5ae335988c,0x28087000d25a02,0x61502800490901b0,0xa8542a15c5382896,0x507f104243304243,0x3b9d683bfcc9653e,0x4b267f49bc9600ea,0xaaaaaaaa08a8d2aa,0xaaaa28a031559dce,0xc1bd515501aa2aa0,0x354a60833fcd37ca,0x7fa6fce42efafd33,0x188c46082c82fb20,0xb2092886c1641641,0xb410d821b06d4596,0x6d39b27325926776,0xf59abb933bf3b0d6,0x9d86935988d20524,0x944924015c027804,0x7007e00dc00fc017] := by decide +kernel
theorem a2 : Q 16 [0x1501,0xfe001242404c0a15,0xc24a01028542a,0x25c0c140d2ca1ee2,0x4a198212037add68,0x77c2c969b25a4c96,0x2345aed205249449,0x24039c06f80d7019,0xe817d01b80170082,0x42a037c04c12190a,0xc060200006109008,0x69250081042433,0x8904c2433ad0ce2f,0x3ed9a7d24cf4813e,0x26aaaaaaaaa82a92,0x4aaaaaa82280c955,0x5055a690786af0c9,0x551654662e62eeef,0x3b76f9dd6d466f6d,0x27486bd24d24e36e,0x24d32ca496f9c65a,0x69c69c692d92fd24,0xbf8d3896de662e83,0xeeae7deaee7de67e,0x5ae3359a4c00a80c,0xf0009212026010a8,0x6125008544a190,0xae06020410901bd2,0x8964a19d6ee7b662,0xe4b41ff499fd4992,0xc01d555555554514,0x74aaaaaa82a92aa,0xaa8aa80e50676ace,0xc955164d3dddd37d,0xd5c85df9c85d7dfa,0x66349a4d20524940,0x92417e031c057809,0x7010e017d00f8017] := by decide +kernel
theorem a3 : Q 24 [0x15032e049110,0xc8142a0612902854,0x538198c111013dae,0xc45fc5bf9157e41f,0xca631ea042c830e9,0x2894d884a8104000,0x804dc80ac82ff041,0x41b6120bbc84e14,0xfddbc0eeef8d2a85,0x492490a95112a954,0xaa152a9508c01a48,0x5145bd2152a12485,0x4a88814085859d0a,0x8a38262e0fcd931,0xf0ef00780382bf24,0x9b6c653a44600e00,0xe72e9391dac46477,0x9e455e6e653a69b1,0x92e8e96dd2de7763,0xb914f14745a0fa2c,0xa7f3682e4b007555,0x5551450192aaa0aa,0x8aa2aa03a512d89b,0x893f2c45d460de73,0x13f0f700f0a80185,0x42a150030a8566b0,0x50000208030a8000,0x6031371040185409,0x200c2b04442b84bc,0xba887a269e88339,0x26ae1de6aaaaaaaa,0xa8a280c06aaaaa9b,0xa9b893aa2aa03555,0x54514060315501aa,0x23e09db8839c7bbb,0x9c7fcf86ebf0b365,0x6630180c0603451d,0x71d406030193cbe5,0x88b80ed01ea03440,0x7af3a80ed2752752,0x443c41ea6eaf5329,0xf59bb3a6c669be63] := by decide +kernel
theorem a4 : Q 32 [0x5088540f78,0x6423019a80061110,0x281a4a40b044403b,0x500da34e2fe26f68,0x5390c79d55555415,0x514555411406882a,0x924a24bec67c5bc4,0x9df613e6ce3be39e,0x1e05048540eb814,0x2a0260980c140000,0xc21201000d24a010,0x31248e7884866084,0x8675a19c5e61df2b,0xc7b78d8cb7e3000c,0x4240000dfc1c783,0x5f057e06bc097c08,0xe005c91bf251b75b,0x5126921e36d36936,0x93690c69c67c55c4,0x5cc1c23cefc6dd56,0x1f05835f0182c0d,0xcc73381c5380c923,0xbb4dcc264771c469,0xe69b194e9a6c6539,0xd74b729d8ec453c4,0x3ca6f329a57b4de7,0x89a28a28ac8208a8,0xe228aca8d4633e28,0x22922b22822cbc82,0xc92c94d914710771,0x98bb8d2bd8663ea3,0x35e6330954920900,0x32f04be0c3c15,0xf819f021f01f8017] := by decide +kernel
theorem a5 : R 40 4 (p [0x124,0x8200a400ff841090,0x59e0e3c12f81cf03,0x1f02b80174854944,0x901ff03de06fc0cb,0x80bf83ee28a08fb8,0x22a203098a08ba8a,0x84f101a208f38ef,0xaac6dc63c4fd5616,0xe8300f0850920900,0x3df059e0d7c18,0x781bf02bf0278017]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp8u4d2
namespace Cp8u4d1
def R := chunk B p8u4d1 p8u4d2 44 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d1 i n := chunkSafe Cp8u4d2.safe ok
theorem a0 : Q 0 [0x28242a051c0a,0x1501304c060a0000,0x6109008006925008,0x189244fc42433042,0x433ad0ce222e1ee1,0xaf8857e20ee5b03f,0x5555555550554495,0x555550450192aaa0,0xf0f8626eaa2a82ad,0x34a20a8c43c3bc33,0xd4614ea306f3981b,0x897803d224f49349,0x38db8932934ca5bb,0x71969a4b637e37e2,0x3f4e34e34e34e25b,0x11710f0e70c72370,0x9f23706735702f59,0x8038015020e00124,0x2404c0a15000c24a,0x1028542a25c0c14,0xd2ca1fe24a19821,0x2037add687b87792,0xc39c9612e4b05f45,0x813aaaaaaaaa8a28,0xe95555550554555,0x5506773b0df55154,0x554072a2086b867a,0x1f863f4c23fa60ae,0xe301f0bf00704164,0x2dd905904944360b,0x20b20da0b21b0d83,0x6cacb24b369cd939,0x857853acc27c25c2,0x3d8609ec30175980,0x382086c21d905906,0xd4590db20b20928b,0x20b20f28b2733983,0xfb24b24b20ee0deb,0x306705f05759827b,0xc03d6600e082c82,0x3b20b2092886c164,0x1641b410d82c86ed,0x45966d39b2732590,0x3f0375981781380f,0xacc05d6601e7b007] := by decide +kernel
theorem a1 : R 8 2 (p [0x481492,0x512490ab815f028e,0x49c08380b7010f0,0x11c5141157045440,0x61314117514109eb,0x4a2089f89baac47c,0x3fc37d560fe8314f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp8u4d1
namespace Cp8u4d0
def R := chunk B p8u4d0 p8u4d1 10 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d0 i n := chunkSafe Cp8u4d1.safe ok
theorem a0 : R 0 1 (p [0x82c827b2,0xb2092886c164164,0x1b410d82c86ed459,0x66d399cc11d92590,0x3f0375981781380f,0xacc05d6601e7b007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d0
theorem close8u4 : ¬Possible full target (MorningSuffix.rootState 8 4) := Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d5
def R := chunk B p9u3d5 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe noNext ok
theorem a0 : Q 0 [0x20120aac10150d02,0x9104924025524224,0x8040501088040590,0x2505400802c2001,0x60b0582c00900824,0x904202c168160b40,0x240209505a41080b] := by decide +kernel
theorem a1 : Q 8 [0x1215249201a494,0x4820821940248924,0x129248a424024024,0x1600490410405,0x49052240248202a8,0x905220124004a840,0xb000c80412082800] := by decide +kernel
theorem a2 : R 16 4 (p [0x1124825201248,0x284045104900a051,0x882090022112092]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 20 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x294150301005d01,0x500210920104a840,0xb0848f02d4859601,0xf0305a42187430a1,0x6198c3b1852ae810,0xc30e85d861850000,0x490002095005212a,0xa19200808c400740,0x17614a04900cf163,0x27e266863c1a932,0x92a9329240b40f3c,0x1e780bf0230238dc,0x6c0404f9c9279339,0xbb844604690a9289,0x2068340cc0ac08e1,0xac00a81581244432,0x50a8184a40a1514,0xe0663044404f6bb1] := by decide +kernel
theorem a1 : Q 8 [0x9,0x22b02be165e804fa,0x4562ba1d8cd21561,0xa76a8e861876bb10,0x5c0582c171b8d8a3,0x80f807c2cb01f818,0x2e010c3a18218615,0xc3908643a8869d0,0xc30c86990a3b16c4,0x23046001e9a2300b,0x9dce96e6da6c54d2,0x6d9c75ccb458699d,0xe8d829dd81c0f3b,0x7518eea36d11ce,0xeba239dd5d61d701,0x6ec84423650c30c3,0x810d321dd8861d1,0x1d0e3a53a1d40090,0x904920005c20849,0xc3248202d430c28,0x49c03c49d675e75e] := by decide +kernel
theorem a2 : Q 16 [0x124aaa9240,0x32aa552a92512555,0x31a5502958a8ad20,0x36da165bb9d170ad,0xdcec2ee741cabb9d,0x85d161a6187638ba,0x8a2eba08205282a0,0x60260d0140420490,0x482814806200c044,0x405420130020340a,0x440084248009001c,0xe12a062a10222a41,0x114026ec326224c6,0xaf02402f1098a6,0x3219a094a520424e,0x84027ceb90070216,0x4ac104023b8415c,0x104c1ed300151481,0x200061110281a036,0x98222014479e23b5] := by decide +kernel
theorem a3 : Q 24 [0x804900904a848,0x13c0184921804,0x241040038219006,0x2027c1031dd86432,0x2325310b204a8524,0x104c1c8ee115820d,0xa6000251024c6222,0x80061110281a4a45,0x822201da82fb00a0,0x10482482400008e2,0x1c003104924018,0xac924123b348269,0x1413402221d82222,0x8348031011e0836,0x9a01fc88c9484145,0x604028a80b06be4d,0xe0cf75c1e017c037] := by decide +kernel
theorem a4 : Q 32 [0x2492165e80cf9184,0xc9a1d8cc8c161876,0x20c80317430a3084,0xf638bb1d69d60173,0x42a14ebaec30c30c,0x30ed5409c3b15014,0xa109887769041040,0x149000be10522552,0xa924940954aa550a,0xa9eba5450a80d24a,0x480570a2a000420,0x405282a00d481017,0xd0150156080a8281,0x48b040cc7be8c1d4,0xc75eea0368269b16,0xe056181edb63b601,0x540405002080c46,0x21a868148105409,0x240800d2802424c4,0x25568021015d0076] := by decide +kernel
theorem a5 : Q 40 [0x201014042201016,0x490b89b863874f84,0x7c1b820724b442c4,0x6d30d8310ee2606,0xfce96c6037759706,0xdae0a60c7db10954,0x8200010572171372,0x67847c1a01282a00,0x401610101be1d7c6,0x278eee01e2311b93,0x1126300578124823,0xe21314c643241294,0xa40849f04ae75c80,0xcf2202c0240054a0,0x8145a214415c1049,0xb488c94ac249861a,0x69a4c0419ddae88e,0xdae88edaa9208129,0x4110b14310a20ac,0x826ec0761911929] := by decide +kernel
theorem a6 : Q 48 [0x300044dc79c4dc1,0x17c7ee0d924d6dce,0xdcf5b4e9248c170e,0xc623a696eb487a02,0xc8709c0bd6eb4000,0x682220091e713713,0x702ff07b8d580049,0x1a4444104475b2,0xcec4e30f685f90c3,0xdd1d580030090000,0xb821f7c75f87df1,0x89c51c2fc46e2134,0x10100820d200c4c,0x1c106d3488c94a08,0x80082b90b89b933,0xc23e0d5248608128,0x20520cba866c4256,0x4d36a30761931911] := by decide +kernel
theorem a7 : Q 56 [0x49248549409209,0x3cd42d42d58d56c1,0xb225005248ec9ad1,0x118028209a691191,0x14924924a0413dc0,0xcc02f8047022f0fd,0xd24920102929aa4a,0x91737471607e7f,0xe888bea7ef10325a,0xa2935a10b04923b3,0x48248269216e48ed,0xce446dc896e48eec,0x2c4f7d34c2c274c2,0xba43b5cddd84e041,0x82cb60b2d76d65f7,0x2dd696e4776b669a,0x69a6b5d7613add6c,0x96db26c5bd6a3a48,0xeed883a69ad84e8e,0x90c92cf84e775bad] := by decide +kernel
theorem a8 : Q 64 [0x124902954a,0x4867d2a854a04ca,0x486502850c920b6,0x52cb230775442cc0,0xef86906904303db6,0xc744644059260256,0xe080256082063e1b,0x49ac163acec0c160,0xc5936dacdac1751,0xe77429f401ec6137,0xbb1d45d052492492,0x15405a581a136005,0xc0278c9c26b75d77,0x2c36cea7543029dd,0x81c0f3bb5501776a,0xa0293a0875149249,0x9240250002bcc5,0x958bf30643c31cd4,0x9248049281200005,0xe6086bb26835b44d] := by decide +kernel
theorem a9 : Q 72 [0x92490092512500,0xc89a8a6f131a223c,0x4d60220501910180,0x3000c22205034888,0x7f8ec4403006035,0x21440c751183e09,0x5024004d26200b24,0x10c0e48dc9244009,0x228a3b8c9b55059b,0x55058204824814ca,0x4ca40b2200c54924,0xa1724904d0ba205,0x2260750a8442a11,0xc430ac451000c222,0x11034820836a124a,0xa5524a0492028052,0xa9542a5453d700a2,0x94185402200c04a4,0x150240820130a2] := by decide +kernel
theorem a10 : Q 80 [0x12,0x475ac0ac28751505,0xcea824cb2d996cb8,0x904006030ef028a4,0x48f0305803440018,0xa462dc8030030248,0x31b6702b8475c2b,0x660172430a8543b5,0x5084e184d50585d8,0x6186148241010010,0xd8f390b963d5b068,0x4a84a84a80100017,0x2371d7e30fc3af8d,0x9e788dacb2307533,0xfc76d085d069841,0xa410c0f6db1da063,0xe88842841000086c,0x79c85cb1ead83524,0x920124a24a08831c,0xda46748ae911e26b] := by decide +kernel
theorem a11 : Q 88 [0x92492490aa248505,0x8340cc0038158c9c,0x26b4a249011f15b0,0xf3023e063e1a8011,0x8905ab7855f0bfb,0x2d2df043e0974854,0x9248069250202b60,0x3dc08f811f031f01,0xfc162f60b8817224,0x132eb708abc22ff0,0x8c7c26c26b0824a0,0x1408f80ef03de0b,0xfbac63e1a9249249,0xa81612140ad80f7,0x6b06b031f09b26b,0x1d75cdaa9239821d,0x41644008a2820482] := by decide +kernel
theorem a12 : Q 96 [0x120120000b002,0x5027e30fc3ef8eee,0x3e2311b40088448,0x24b56f0cf0ad9622,0xf8d78d484922c30d,0x36ba6910103acbd1,0x1d825f40c7db5750,0xd3659d0e8d1d7607,0x3db0103aee88ba0,0x17623a2290a92490,0xd24a24014f81980,0x5702b02386b058bd,0x82e20582e24124cb,0x36119c22b872709a,0xe13610eb80bceb86,0x1108d2150c30c390,0x10430e88c309ae19,0x4e87508248201436,0x1b067056eb11786b] := by decide +kernel
theorem a13 : Q 104 [0x30,0x1110144dc79c4dc1,0x3fcf306808040540,0x2121b137057033f0,0x8f835215289240d0,0x6863702b022f0fdd,0x40241090d89b82b,0x819f847c1a001144,0x258dc9bc2b65867,0xe087c12e92492490,0xaa2401a13600bc01,0xb83a784de0b4e82e,0x205c40b0932cd846,0x7098e111c26c26b0,0x924920020246e1f7,0xc09f80df1b3cf11b] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13)))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 112 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x88030,0x1114050020820929,0x4b94b89ef173e41b,0xe498352052494492,0x401e0d0681981584,0x9811c358a28201e0,0x8a880c262822ea28,0x213d6944134d558c,0xc01cc6ab11a0cd72,0x4162e7c9b6e663ad,0x94c060b23b37325d,0xcc460b39759c53dc,0x82a39282a3d37325,0xd6c974b2ba4374a7,0xade557b9e5060054,0xac0024848098142,0xa001849402050a85,0x44b818281a59401e,0x4a198212037add6a,0x4944924878c78c2c,0xb85cf09307df0d48,0x14925124257c4af8,0x1981583589df86a4,0xa492892127e24fc,0x27b85cf06b138f0d] := by decide +kernel
theorem a1 : Q 8 [0x10138afb42a052,0xefcb470034912134,0xa04920128003af3a,0xfb1d8ce7ce7c4733,0x11a379a6a1457da1,0x504d2efed600d215,0x4d2141d31490a84,0x4807dd70646c68d8,0xd162f11ccc1119a6,0xc926d0060c8ecd32,0x3006ec0f401ed660,0xf44722e8243f990c,0xe7d89e6623977b4d,0xb4fdc0a05013003c,0x801800498c01820,0x6102b817177c41ad,0x8f5b1ea73e239996,0xd1bd13500d0a9249,0x408142cd504d020a,0x4025001afce539f9,0x4e7e53af0da37a26,0xa4854bbe92403f03,0x5a150a9209a10c3,0x8c20341306184436,0x3f9ca73f288e5118,0x6c4669b2499d7a2e,0xfed62efc90cd3230,0x70c30062e802f91,0x842715ff3298cca7,0x3311a37f26f22300,0x801cd11000040,0xae88050130037618,0x2e1d441b7e768cc,0x4733b5e5da62324d] := by decide +kernel
theorem a2 : Q 16 [0x75d05b2c16d3772,0x60b25d06705dae96,0xc160bee96c16e82d,0x974a60b69ba882da,0x6ea20b21ba5305b4,0xc779305b4c77eb1d,0x9ae94c760aee94c1,0x64b2730592d35582,0xed69bcb82c964e60,0xb21daab05b4c9358,0x2da76aac1643b506,0x12a0a800602027,0xa00a000490092095,0x90007e104227b49,0x59338238caf811f,0x2f7c03fd6ca606e0,0xb259c8ee6e64bb98,0x8ce4551ce79998ec,0x363b037dc94e6725,0x1677a59ceb4a6839,0x2f223dcc02f1db4c,0x766ee79d5eb7955a,0x4940924809c1d78b,0x1841f13307ce8fbc,0x1a90292052152812,0x492482075e2c6066,0x266219d08c1a9029,0x2052152812492482,0x75e2c6066266a0d,0xd08c1a8268540a16,0x6a85428a9242c092,0x402500089cfa3f34,0x4e7c4733051bd135,0x24484d209c092050,0x4d201281028262f0,0xe6a00605bf394e7e,0x569f94461b46f24d] := by decide +kernel
theorem a3 : Q 24 [0x281404c2ef,0xc0400e00f5000920,0xc00c0c205732e2e,0xf8835c9eb63d466c,0xaf33c99ad13762d8,0x84608c003d11805c,0xee74b733ba6c54d2,0x6d983bbae2d33a6b,0xa6ba3304731ba0ce,0x1900398001d11,0x10280d7eec0e2212,0x9e0440a0388bbada,0x6da335ef31da7ee0,0xbea9e49a8542a09a,0x150a0ed50a924854,0x2898a492b9215605,0x8489a89a88cc0fcc,0x6888cb66b000a177,0xc09b38d7e00a0502,0x11004e1045329c61,0x86521182d7ec7c8c,0xf911f333c99ae534,0x85960ef030580a1,0x86430846114c3298,0x40b0c30bb0c2a190,0x9a68ec663b06f1d8,0x1b8efd600002efc7,0x5c4448c002111102,0x854530c30520274c,0x461c595cde467ccc,0xf91182b9ae5dda49,0x2052050a32490a81,0x42ba902904d0aec2,0x114422e8249a48cc,0xbcc6488c935a66b] := by decide +kernel
theorem a4 : Q 32 [0x240a49289248,0x3c1a0d03302b06b,0x238bb920b18fe4d,0xb7331d6ca6030591,0xd9b992ee623059cb,0xace29ee4151c9415,0x1e9b992eb64aecb2,0xba4374a7ade557b9,0xe50600540ac00248,0x48098142a0018494,0x2050a8544b81828,0x1a59401e4a198212,0x37add6a49449248,0x76c76c2cf863f47c,0xe9260d4814925124,0x253c4a7819815a9d,0x746b06a40a492892,0x128e251c27f863f5,0x39e8d60d01100220,0x2efba043a7405000,0x900800900a1b0d8,0x33933659ac00262d,0xc640a000400dd100,0x4404dd8601602e82,0x501c00da6da73e2,0x369fb446d346f24d] := by decide +kernel
theorem a5 : Q 40 [0x39000,0x1808480a84036004,0x1a0014e1052200,0x490012480517095,0x394800027c21095,0x2084a01b75d08581,0x2b04104023a0415c,0x811f041041347b4c,0x544a0012000018,0x42402001a0365031,0x2484388486608486,0x4956784eb400a815,0x8e45204909013028,0x544a25030928044a,0x2a8c4aacec2a25c0,0xce44a2592f2830cc,0xa738212037addc80,0x1502b0014c533424,0x4c0215004a25744,0x9402151289593989,0x559dbace29ce44b0,0x42406e4bca0c3329,0xcdd21ba53e42be53,0x18538ac27f065309,0x708f087a4d95472a,0x27cb294e5e50729b,0x2cee51594ce7c83f,0x94e5e5572eeca683,0x299a02200c044501,0x400820824a5ae5ae,0x27fc63f90cf9760d] := by decide +kernel
theorem a6 : Q 48 [0x954aa152a0060,0x9492aaa4024aa412,0x401c786580e66039,0x580d362cccc68bf8,0x3350a2bed2a954ae,0xc796a42a09a4282,0x2629215049040700,0x3c8cad195a29b31c,0xcc1a5f0973400008,0x48a0018401854092,0xc2a037af75d803,0xea76faa6d13af3,0x1a2f84784380c2fc,0x2a1504abc304e065,0xa00126309140c208,0x20db195cae578a6f,0x19996e79e9352a95,0x4aa492012a954a83,0xc34aa492b1501a40,0x6c033b701a3380d1,0x9c59994d17e53768,0x596eabad773b9d85,0xd072aee77422ea5d,0x86185d451959dbb4,0xd36633af6985bb4d,0x17ca668015048071,0xf101e00a85408441,0x822982980301c30,0xb63c2f94df333e66,0x6633ff977604a82a,0x1809a340101009,0x2092412002bc20a4] := by decide +kernel
theorem a7 : Q 56 [0x88590254292082,0x68e491dc22b2077c,0x104106d300052480,0x4909140000c2120,0x1000d24a28189243,0x9c42593986608486,0x75ac9cc33000e001,0x8020124803015924,0x82491d9a481af041,0x348a09008888ec10,0x91001009006206fc,0x819f04125820da69,0x2c84c92c29c4dc01,0xc0d7936d6ca7067c,0xc623caae00f94dce,0x672eb4e73b929a9f,0xc479c5c01ce5d271,0x4f73aa33c95151e9,0xad92ee64ae90dd29,0xee5d29ee6dc5ee79,0x41a4955524920026,0xaa552a924944954a,0xa55531a5502958a8,0xad24aaa17ea2480c,0x92a9540a5632ba55,0x2aaa490a02490490,0x300d19c0676e034,0xd8b330517c2bcd49,0x2aaa4130124aa552,0x925400c2150a006,0x291080cedc069b15,0xa7c53186d17c27cd] := by decide +kernel
theorem a8 : Q 64 [0x49240a65291875,0xa48142a50a408281,0x4138618754130827,0x8385ca9b94c729b2,0x88c4dcd6954aa492,0x49409542aad6e954,0xaa550aab5ba5450a,0x80d2428a24e92092,0x4a0482c28a800100,0x80950540940034a0,0x412f401405430401,0x49048011f0829004,0x15010040082000e4,0x6021a12190021e10,0x522810b24ae20621,0x545a6c4254092082,0x460018834dc80ac,0x9310c426629892c1,0x6d8486c84a810b2,0x4ad48998854ecd88,0x4a81241009013000,0xc3b37202ba4104c4,0x310998a624aebae8,0x90d90980c85c018a,0x24f2570b85c85c74,0x7cce68fd6c2e170d,0x14d88c01c8ecc438,0x8e29c11f8038d8ee,0x93845f732b95c10f,0x185fe9ad983c1ef,0x346e90dd35d29c10,0x7c1de69bb9b439c4,0x9201009040040038,0x4803103fe40f782,0x8260dd766909925] := by decide +kernel
theorem a9 : Q 72 [0x2,0xa29024000c222050,0x34001f4c11100a29,0x8f11dadb0bb53611,0xe63b4fdc53d53d13,0x50a854c829905f69,0x99a82524ca09a405,0x292512500549a69b,0x48ce931d223c4d69,0x54aa492402552a81,0x4ac5514928aa5520,0x36019db80d13c069,0xb14ebca68bf29a85,0x42a15249008509a0,0x50b05d5f68542a15,0x28854a0091351351,0xc5ca634447c9ac00,0xa838f078e2203c01,0x50a814c22084114c,0x44070444530c2d8f,0xbe537c98f9998ac,0xd729b24561c7c2cb,0xd059f48ac5743b19,0xa42ac34ed51d0c30,0xed76222f0b29a6ca,0x6630371194cfff93,0x6492165e0613a49a,0x1dac174861daebb5,0x94c28c09e84d34a6,0x9b2998cd1194cd29,0x9af6c53c2b1dc0dd,0x29e15f7455f62e8a,0x7ec7038a6e8edd29,0xe95d29e95d21ee47,0x61b1d8add29b273d,0xc94cffdd29b4c2df,0x720a8dd298ee51d8,0xa3e9476d31d89bba,0x4329a0dd2994cd6e,0x94ca627ee90ca683] := by decide +kernel
theorem a10 : Q 80 [0x954804a84aa000,0x1041057257137,0x267173dd64706814,0xa0a8180983405010,0x8124120a05241979,0xb89b823c6b4924b,0x1028652a95492892,0xa9542a045e186494,0x80d80624e0346714,0xc62b4f94d17e5340,0xc401808880a84026,0x406814903be42e,0x26e08f1ac0c7aafb,0xa8541c7e041c7ca,0x40600124a4520610,0x4106c2b15cae161a,0xe9b99ccc567fe14e,0x6a0042124004803c,0x7095031508111520,0x88a01376190b89b8,0x23830e3b35c98893,0x180e3c0905fc4262,0x98c8668252948120,0x3a1059f3ae401cc2,0xef9a3f26c11c4785,0x7c21604ac104023b,0x8416f820983da6d0,0xbc9bc75ee9ffc10f] := by decide +kernel
theorem a11 : Q 88 [0x111871f242bcf,0xa0cfe90930d3ad88,0xc30ec487a68619b6,0x2f37994d36534d8c,0xce7ca6cdfc9b249b,0x6b66b62323ba220e,0x9a6b6139d2deb5d2,0x1dab5e5b7994d19c,0xb673ed33d7b4db71,0x7109004040200201,0x200c4d1c832f0410,0x41b4d21324a92090,0x8000063e0ae4ae26,0xe31fc99e5cf06a92,0x410250409291d1d2,0x9b90959061e08269,0xad183aec9cc8484a,0xa49048000016f82b,0x92b89b8c7f267973,0xc1a902924a249200,0xf068340cc0ac24c0,0x8e2ec25504a84aa0,0x8000000010415c95,0xc4dc63f933d10e0d] := by decide +kernel
theorem a12 : Q 96 [0x90117408480000,0x208226e3ce26e0ce,0x27bba97e0d049204,0x98c00690024232d9,0x4ea79f2d08c104d8,0xbcf9467c471f139f,0x299eb9268241c7e2,0x1838f837f6bd7844,0x1248124006904104,0xc9b4dbcde69b4d8c,0xce7c667af8b34008,0x931db9c001c78246,0x20b860809825a0bb,0x65a0980bc5e69b4d,0xe273f88dbbafcb79,0x268241c7cb4232d0,0x8801126680221d5e,0x78209a88eda33b5e,0x6e8e9bb466333d74,0x4d98c38f749c8ed6,0xd7af9acc63b73db5,0x21e21c7537f419fd,0x33aecdb521a1b90d,0xe69b4d8cd8bc8686,0xfa9b249b10e220c8,0xeed6cd6c1afd34d6,0xc275aeeb5d21da34,0xe5b79a6d19cb673f,0x733d7b7576e2c220,0xe3c0071e226fc109,0xc532d088a498618,0x2098890b5fbcf919,0xf29be466333d794d] := by decide +kernel
theorem a13 : Q 104 [0x96829cf2db5e7,0x583bf0272dcce21,0xeb4b63af11054de1,0x6e5b3196bb7396eb,0x4b6a7f11b71723bb,0x5b35dcc474d6c275,0xb09d6ba43748709d,0x6da6eb6d41c16633,0x115470582cc5dc59,0x51c176253924776c,0x66923b8e239f3633,0x4d34d362ebb363b1,0x14e62bcc5518afb6,0x627c57d927bf68e7,0x8a2b208268aa6e8d,0xac8a0bec5e1d3882,0xfb6539c9c4b66b29,0xcf2638c926db1474,0x924776e41d24771c,0x471e6c693df94e9a,0x6c653a3a5ba4f7e5,0x39dd8ec400300001,0xbf0226e3ce26e637,0xc917d8ae0d92492d,0xc73bb19749244770,0x5bbb984e92438e23,0x6f36329d34d896f4,0x596e53817b1d880,0x34109004006be,0x3ce26e26e25fc19e,0x55f1ab0090110301,0x90000001044dc79,0xc4dc4ff833cabe0d] := by decide +kernel
theorem a14 : Q 112 [0x4,0x9249249281243de1,0xf5c0cc09780df151,0xe21fe5578a422090,0x8e2184623680049a,0xc442206904104d68,0xced79a6d3769cf90,0xcf5d1340440440c0,0x4450140002000c02,0x8483ef077e06bc3,0x9fc7ae050880049a,0x8b40188600a881a4,0x440f7c11100c476a,0x88f3da3af6e2c33d,0xb7ed3f721b6ba268,0x44220012400908e2,0x184623681a444230,0x4135af3b537ca6ed,0x39f299eba2684400,0x491102814220608,0x815103482220188e,0xd517dda6db8be519,0xed1194cd689b1032,0x6292894d8842c124,0x923b348249077e08,0x269214e4e648eb4e,0x4271c894e4923bb0,0xb1f5f491dc711d79,0x858ae3c3d34c2ca7,0x4c2ba0e3c3766041] := by decide +kernel
theorem a15 : Q 120 [0x854a,0xa4921508994a8462,0x292141112135e007,0x8179830b06166fcc,0x1ad9a680001a4018,0x5400222281a40185,0x40641f26b1100a2f,0x346568fcc9ad9a68,0xcd0284400308022,0xc903847021103488,0x8b04185af3b6170b,0x3b7b7e75bada2680,0x40422e8801020a1,0x1774d44641301709,0xea2ce2f385caf1b,0x1e35bb9d6c935249,0x24854940924121ff,0x49e6a16a16925d58,0xd24f834001103488,0x8541200d200c0ff8,0x1092642600c334bc,0xe1676f4d8e9adda6,0x926801508800b100,0x5422028b82e6be00,0x5820980984920b18,0xbcdefcedf1371f9d,0x6eb649b225005249,0x23b26c442600a41f,0x78208209a6909909] := by decide +kernel
theorem a16 : Q 128 [0x124,0x924924815024b244,0x3e0d09b009e03fc2,0x4c64f2ec00022119,0x8b6054400006e888,0x814221d8622087e0,0x88ba5bb4db5361ee,0x63b6c6d335a26a49,0x20594ca146490285,0x49d482685491ddd8,0x1bbaa04204934919,0xe8db7c93493f7217,0x54f4924920124920,0x124aaa41e824a008,0x5798b2b1525c5f98,0x293f833524924804,0x924a0490a0903a09,0x200205e609db8292,0xe1334149f24d4aa5,0x50295968452aaa49,0x9240240002c2c5,0x798a76e2fcc1ada2,0x6854221508e44150,0xf088b40188622368,0x1a4104180368ebda,0x39f0b3b7b7e643ad,0xa26a552a924aa402,0x52b195c22955520,0x120145c015e62c2c,0x5858b63add6d1fcd] := by decide +kernel
theorem a17 : Q 136 [0x10a2a150a,0x924000d04d0a8142,0xc1757da1522929aa,0x4a0091351d5a38b1,0x1f6df44fdf56d750,0x21443a7512f3a10a,0x7c0900126200b341,0xc0e4a6679e297c2,0x2e6d8f137c880b24,0x18428f8200958208,0x74f86d9e7a57ac6e,0x917c3400a8a40931,0x1f480061110281,0xa4111013a4a1f6bb,0x134de467ccaf9119,0x4cd749a9204140a0,0x9a402050a9251214,0x127f42cd50a94012,0x26a29b4421c43c2f,0xd13f726754f4814c,0xa4ca089209803492,0x8a172485285d022,0x810e9269286e20f2,0xb26c6493b90c97f0,0x388781d5b0584dda,0xdba4b29cfb521d6d,0xdb6e75bda82a6fb3,0xaeba43c8ba43c8ba,0x43da82dd3dd21e26,0xf74ddaba53c4cee9,0x20b24176e2416d30,0x590bba4321a0dd21,0x924bee90c866ba43,0xb5068a9ba24ae492,0x7923d6c923f46b76,0xd6f5537b5125121a,0x36a0d16d7251fc8d,0xf522f35a2a9f6936,0x9ac954f219139283] := by decide +kernel
theorem a18 : Q 144 [0x20,0x90a8ad80982412ca,0x73845550f98e0400,0x121174424020021,0x845dd25008241304,0x2432e936c26d4186,0x4939ba430c854221,0x508e042311440030,0x888440d20820c01b,0x4db5e70b3b7b7e64,0x325744d492a95492,0x812480a014aa550a,0x9515adc028a5000c,0x8af31449c542f17e,0x6092792680880301,0x290005409020804c,0x28a1b1e72572c789,0x1c1538aa6e110c83,0xc7c083a79480c003,0x800d25229820c0d,0x3477de70b859b63a,0xdd6cd3524902954a,0x491fd2a854a0499,0x486502850c92032,0x1379c2cedc26684c,0xd0991f9268542215,0x78f0108c4490000,0x1ba200887579e082,0x2211745a6daf3747,0x95db63add6d1366a,0x2a9bc460b0e9dd67,0x23b5464db6b3401b,0xa70fa14fec6675d2,0xdbbb5da90cd21bcd,0xa3e566d8c875bd4d] := by decide +kernel
theorem a19 : Q 152 [0xd75,0xe4b1da657e4341ea,0x56e43277d4f3ede4,0x865321a0f55190d0,0x7aa8da655e4341f3,0xeb299baf2c868369,0x9cda66da73490484,0x54f0d8f392b9,0xdb963de306842849,0x48000028f86c79c,0x95cedcb1ef183524,0x924804924a249281,0x281309943a8b066c,0xa3394572a4e511f2,0xbb49249201249289,0x24a04a02093fa009,0x3494df2632526488,0xf95d842808509541,0x2086c79c,0x95cb5cb1ead8340a,0x90a8ad82457d845,0x550f01304cc60a00,0x242206109008b422,0x6925008241389b6,0x136a0c3249ce0848,0x675a190810804084,0xaa00000010410d8f,0x392b96394b76b60d] := by decide +kernel
theorem a20 : Q 160 [0x22f714f3d0a,0x8152385de8549320,0xa402494494011ff9,0xff923d6cf5cf5cd6,0x7fe6b46f2c735249,0xa08672492050aea,0x491dd02a98704504,0x5d44923f265bcd68,0xbe4a37926b699a85,0x42a0548c22854924,0x28222492b921532e,0x48cbba35b44f5f0,0x68be89acafcd0110,0x280c880314003088,0x8140d2220b9e4888,0x6dadda86e6b45fb,0x5e5c864ee492fa15,0xa9249008142cd50,0xa8505289280246b6,0x89eba27af2a2fa28,0xdfc9a921548d248e,0xe802d0a8549209c2,0xa12df42a09830c21,0x23fd6e53d794d729,0xae5359579b2490b2,0xf4c8c2d79343a6d6,0xb0c30062c332308,0x4c8deb6533d729a2,0xf9ad1bca6694cd60,0x11134440a00003,0x744440a1110e8882,0xcf74106daddb2de6,0xb45fb51bda66926b] := by decide +kernel
theorem a21 : Q 168 [0x6033cf02,0x8a448f0305803440,0x18a462dc8030030,0x248031b6702b86a4,0x4fad6f543715fa5f,0x6711ea680881406,0x440600c003088814,0xd2220c7e3b1100c,0x180edadda331573,0x1da7ee4335926c75,0xc2b660172430a854,0x3b55084e184c5d41,0x6176186185209d3e,0xb63b198ecc3c762b,0x1de4c002891810b2,0xe0640a0502432910,0x83084e538c30ca42,0x30826fadf2cdfc9a,0xf93fff588f936492,0x165e991860f26874,0xdac161870329d0e4,0x6109ca6934d29e2c,0xa616e688ca66b299,0xa00011134440a000,0x3744440a110ec31,0x105ff0174174106d,0x36d4d8a398ed7976,0x99ac93504d0a8142,0xcd50a85152482212,0x4a24a00913d74495,0xd13d735a2fa28dfa,0x9a92641480a1240a,0x1528928102850880,0x980f8611249e49eb,0xca8be49ac946fe4d] := by decide +kernel
theorem a22 : Q 176 [0x8b2260282,0x3744440a110e,0xc0e520580028c440,0x369b68cd7be676e4,0xcc9e5dd1364d60b1,0xd67604190062c9b6,0xd66d60baa63ba70f,0xa1a3ec61abe75d45,0xd0702090cd21a1b8,0xbbcacdb190c89f53,0x4000092220502920,0xc00a881a0098b04,0x440311dadb0bb537,0xca27da73e533d744,0xd000074e23ae2224,0x60014c22220514aa,0x21840aac00274c46,0x134f65785f233e4c,0x7c88cc3cd729a932,0x92a9329240b40d1c,0x14f819f067e059c1,0xdc07e492165e867f,0x9184c9a1d8cc8c16,0x187620c80317430a,0x3084f63894bc2ca6,0x9b2998c1bc465335,0xf26c9ac75d736aa4,0x8e63375059100228,0xa08120b197eade19,0xe15b2c472475ac0a,0xc28751505cea824c,0xb2d996cb8904e993,0xbb5b74670331bb93] := by decide +kernel
theorem a23 : Q 184 [0x2402400401,0x128021114011a1b,0x1370570ebe52dd64,0x706a40a492052172,0x4924924900c8e2b6,0x12fc323811849e34,0x2228000935028a00,0x1801510348884a78,0x2220188ed6d36d19,0x8cba33da73e433d7,0x44d000251024c622,0x280061110281a4a4,0x5822201da82fb00d,0xa85f68e3f263b446,0x5335926a512481bb,0x82a706fe063c013c,0x2f700ddc01800804,0xc206de804c2121b1,0x370570ebf1ff8015,0x540120655000c222,0x53674c703402ab0,0x44444e238d7cd347,0xdd361de2b34ebccb,0xcffcd34000001a33,0x16e22c8003a22205,0x1afdd8652058118,0x8eaeea01b4db46dc,0x61cc7688da66b24d] := by decide +kernel
theorem a24 : R 192 6 (p [0xc042400,0xdfd44dc79c4dc59,0xf883f965c1a02010,0x5000ddc208486c4,0xdc15cedc3afde306,0xa40a494492491b78,0x341a245c0ac76c64,0x7cf1a08009006ce1,0x4243626e0ae76e1,0xd7ef183520120020,0x809002228021090,0xd89b82b96b875fa2,0x1c1a902920521528,0x92492492404438ad,0x855f110e1760470d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 198 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x9209,0xb29240249940a494,0x49250265020a8d32,0x810480da2a34a329,0x90a974fa603fd787,0xa5774a4e969f259a,0x805c155a0512814c,0xa89cb5029209b292,0x4024925124940940,0xf400e178fc7e3f1,0xc07bd3aee1fd7693,0x5db4fd2cd4924902,0xc8c924926502ea49,0x26ef4ca95dc92653,0x2eb2990812e934ba,0x7d3b2ebb787a5274,0xb4fd2bbb99a8140a,0x6544d328104a0524,0x9240b22249242e49,0x20568960502113e3,0x27c64bd3e8de1c94,0x993ace4335028149,0x24920132814ca065,0xa8140b2925124940,0x940502112e9e4c07,0x9308fee53929325a,0x7c966a4815134924,0xdde8440a0524920d,0xe49940eb502920db,0x3a2583683613e7ba,0x7faf4feaefd87ff5,0x27eaed166820b201,0xec82c824a21b0590,0x5906d04360b21bb5,0x1659259c0fe97598,0xcd77d1eb335acf23,0xcf66820b200ec82c,0x824a21b05905906d,0x4360b21bb516592,0x59befe6759bd39af,0x97d666b59e3b9ecd] := by decide +kernel
theorem a1 : Q 8 [0x821b0,0x9f64e60bed906d45,0x90db2730546c824a,0x2c9cc151b21be512,0x556c9cc926c7f359,0x8cc473359d8bb0c4,0x6b3341043612ec9c,0xc17db20da8b21b64,0xe60a8d9049459398,0x2a36437ca24aad93,0x9924d8fe6b31988e,0x66c3ae76188d666a,0x8c23c21c1fce60ee,0xde0ce7305f39a8d,0x57cb3982b827f2d5,0x608f63f9b27b2788,0xe662371f34d92d92,0x3ba6b54066b54064,0x4008a2820800fd45,0xdd20b52f52f0cf,0xaf24dd11a289207,0xe4a36eb6aad167f9,0x5125121a36aad151,0x93290f9b5572f2ed,0x26d559273b4e673a,0x5d2cf6f4e04fa5e7,0xbae7a1a4d666820b,0x206ec82c824a21b0,0x5905906d04360b21,0xbb51659b4e67302f,0x25934d598cc07cc6,0xb349acc467b35ed9,0x9c2bd816eba8bdcb,0xa8bdcbb73dce0733,0xb3aeba8bdeba8bde,0xba5bc4bc0e041613,0x7736ea2d971e2583,0xd37516cb8f12c1e9,0xbb9d4592c09f7aea,0x2f7a8b01f74b7b17,0x517bd7517bd05dcc,0x179b74b68b3dba5b,0x459edd2da2cf6e96,0xd167b41b40a65029,0x940cb50281052492,0x124928924a04a02,0x81089f193e325e9d,0x76f0e4a4c969fb4d] := by decide +kernel
theorem a2 : Q 16 [0x4905,0x9339208e44fe7750,0xfc0b7d8c9636e0b2,0x4f612c17312e7b89,0x7098db82c258bd38,0x4b25ccc16db759c4,0xb45cce7a2b23cf67,0xaebe4b25857cc4b9,0xee25ca77b3dd8a2c,0xf73d2588f12e22c1,0x79b05dcf12c97abd,0x892d66836814ca05,0x328196a05020a492,0x5024924024940810,0x423d0411306e4fcc,0x91988e664b4bb2d3,0xe49a92a436925024,0x9941b4920124a04c,0xa0d82a34ca0d82a3,0x9684506c3610e820,0xb1f9fb1bfeca7fa2,0x3f5a5db6d3f49a82,0x9c139a0532814ca0,0x648384525486d24a,0x4924804928104f8,0x4b83fa08265f65fb,0x1d8e0dc66239988d,0xa5c46d3e69b24926,0xd1166491d9a62623,0x23bb4475b3460bb6,0xd06f9a62633a625d,0x64b7f32d8cf95e66,0x5b697b9b4fe26e32,0x6e010080d8443201,0xcc80400009222c80,0x6100a069195c3a8,0xa20ce2082db1db63,0xb4662399dad2e436,0x9f24d48a0524924a,0x4ca05328196a0da,0x6594920124a041b0,0xd82fa082b7e7ec1b,0xfb06feb2ffad2edb,0x69f24d924936d195,0xf5b195e491d9a626,0x2323ba2228ef9e41,0x3e69898ce9897598,0xd7f9a2c668b99a2d,0xa5f36d3e4b349623] := by decide +kernel
theorem a3 : Q 24 [0x2,0x400012032bba04c1,0xa008000480400490,0x21e12414361b067,0x267126eaec00009a,0x4c020001908ba20,0x12036ee8010c86,0x41649220e208cbac,0x805183137183711c,0xa7e2d2f888ee6d3f,0x49a010080d86570c,0x806320188da00004,0x911088006100a069,0x195c3a8a21fe2082,0xdc9db63b46713f33,0xb751c87ace49a000,0x9846600001d10,0x900800397bba1226,0x7c00592487788486,0x6000a30976dc4dc4,0x6743e63c61bf111d,0xce1de935028141b4,0xa650281675a8149,0x2490281112492172,0x4902b449d0410e74,0x112692692330b731,0x92932446435d8001,0xcae0012472f0010,0x80061006c3201cc,0x8064bc81a494123b,0x9650df1041c4f632,0x58cc962325ccc969,0x345aefd340000019,0x5e68488980000e88,0x480400a895dc00ee,0x59433c42433000dc,0xb0976d89f3496332,0x5ccc96932588f36b,0xbf7768a248879220,0xe887fda1ef6877a2,0x1cf2a249cd1e5b4d,0x1b5568a8c955ca1b,0xed30d7e433d151da,0x7325576aac90c734,0xd3d8cc2bcc617e6b] := by decide +kernel
theorem a4 : Q 32 [0x49,0x4d94920124ca052,0x4a24928132814ca0,0x4151824028a8d20a,0x3299a5d1e976ff5d,0xfe94984da5c2693a,0x4d424e0a0d029951,0x344340cb5029209b,0x2924024925124940,0x905047d08bf6fb7d,0xbedbb7bd7a4e3bd2,0x6d2e9349dacd4924,0xb29009249940a51,0x24dde995ca502412,0x65320904c65334ba,0x3d3b0e9377f09b4b,0x84d261349d26a050,0x2995134ca0412814,0x9240b29009242a51,0x205250241405024f,0x6c9ed92f5fa377f6,0x751d949926a05029,0x249240265029940c,0xb502816524a24928,0x120a028125d1c976,0xf2613fdc9f65a5d9,0x49926a4815134937,0x7a48040a05248369,0x449940cb502836ca,0x5024140da0dbe7ba,0x3faf5fea4fd49b6d,0x26db49fa6820b223,0xec82c824a21b0590,0x5906d0590d86c1b6,0x5659259bffe87598,0xcd27cfec3c87619a,0xd666820b222ec82c,0x824a21b05905906d,0x590d86c1b656592,0x59bf7e7759bd79af,0x9bd878fec335accd] := by decide +kernel
theorem a5 : Q 40 [0xa31cf1c71bf398,0xdb8d78d3cee76739,0xdaac67ce73be58c7,0xaac65e56ccee2e9b,0x31cccc6e1e29e680,0x5452033bc76000,0x2a150016200a8540,0x1dcb28c788016085,0x608030182c1732ec,0xce4b4d92ddfc9733,0x25ccd9bde1fddd92,0xc61fd318bf8ac972,0x8bbe8d17c8b78b3c,0xa6fbd3f5bffdf7df,0x517e92cf7e9bef4f,0xd647f591fd15a2dc,0x64be9fbea2c57c55,0xc53fd259efd61a2f,0xd25acfddda2cf68b,0x3d804802d4010301,0x941101008208009,0x21851d042013f96b,0x96b83382b823cbb4,0x512451c946dd6d55,0xa2cff2a24a24346d,0x55a2a326521f36aa,0xe5e5da4daab24e64,0x3399ced76b3dbd78,0x9beab9eec5e86bb5,0x99a082c89fb20b20,0x92886c1641641b41,0xd82c86ed45966d3,0x99cc0bc964d35663,0x312f31accd6b3119,0xed7724160ae22e73,0x26d89739d8c96030,0x584b9ec8ecc4b9ee,0x25c2612c171c258b,0xd382c25bace0712c,0x1e9cf41e9c25cf5d,0x25e6c4de7b8968ba,0x1ca496b3d312e7bb,0x19ee25ba8b25897b,0xa5b74b7b125acf12,0xc967b41b40a65029,0x940cb50281052492,0x124928924a04828,0xa049ed93db25ebd,0x26efecb4bb29324d] := by decide +kernel
theorem a6 : Q 48 [0x954aa552a8,0x14ac89f4aa555492,0x480492482492aa8e,0x7a09200201b8b80d,0x99c069b15dfc5998,0x2f0e30e6a4925554,0x804924aa5520924a,0xa552aa8e3a092003,0x8542801894201b3,0x380d362bbf8b29e2,0x98c26f0e2ee6a552,0xa954aa152a006294,0x924aaa900924aa41,0x2495546fd04900ce,0xe100e66039580d36,0x2bbf8b3365e1f466,0x8000004a45000030,0x8030a80006031af1,0x840185409200c2a0,0x3b57744018075667,0xd5368bbfa2cbf4bc,0x38b78b380c75c2a1,0x50285452acec5381,0x828000124a45000c,0x20035348d3882083,0x6e6572b95f29be5d,0xff99994de1e5352a,0x954aa4924804aab3,0xb4aa552a95067695,0x4924a2a03492aa8c,0xfa89203201b3380d,0xc5c06e2e2bbf8b33,0x65e1fd35555551ab,0xc355514501d2aced,0x59daaa82aa2aab3b,0x56768aad59d8aa80,0xe544a72b66790f4d,0xf4f55fa73371e578,0xaf9aaaaaaaa9cd5e,0x18a080e95555676a,0xced954954551ab3b,0x15501ca4aad59d92,0xd395b33c87a6fa73,0x3e9e97b0e89c55cd] := by decide +kernel
theorem a7 : Q 56 [0x1028140a4924,0x804086d02c9cd029,0x940c06d39a050281,0x4928924a04a02093,0x3a089349349c5fa6,0x32526488c96bb002,0xa19dc00f8e26802a,0x1500095d100542ae,0x82158480c01dcb29,0x2f882084895d7665,0xe564b4d92cc64b49,0x92e679b87ff4d002,0xa0b1c72290248480,0x98142a2512818494,0x225154625567615,0x12e06722512c9794,0x1866539c10901bd6,0xee487e164b4d92c4,0xdc962345aec00a82,0xbf0014c53342404c,0x215004a25744940,0x2151289593989559,0xdbace29ce44b0424,0x6e4bca0c3329cdd,0x21ba532178592d36,0x4b1192c09f3693e4,0xade52af2a729f297,0xc194ca3ca1c9fe92,0x7795472937cb294e,0x5e5072933cb3b949,0x7ca673e495ca72f2,0xab948fca68329927,0x907c2c77d3615e23,0x24735a4924994134,0xa2632492650293a9,0x24c828141b772653,0x290ec361b23f4eda,0x990b470bf537e98f,0xd49fa6fa23cdaee0,0x3217006291bc95c2,0xe570182c85ca6fcc,0xe07630b85c345362,0x3007248ecc5b84e4,0x5c22f88c01c01c99,0x7749c8e25cae5708,0x9c063af23a43e42e,0x41f316e539173dd3,0x63347881e5b7ba5b,0x74b6ea2e22f0ff9a,0x6e25e23ef1171370,0x707be4936d8c970,0xf3ce6224ba9c0192,0xd37097097097096e,0xe6e12f12d1704f09,0x25e2e23007007096,0xe9391c4bd5c5e7a8,0xf4e474964b1df989,0x729c4b9ee9b19ee2,0x5cf5d2dba5bc4b75,0x178978e2f12c967b] := by decide +kernel
theorem a8 : Q 64 [0x2492490,0x1404d2a954924a24,0xaa5559da552a8542,0x8b3b013a524aaa55,0xea2480c80646e037,0x1714c62bbf8b29ec,0xbc3fa681c8000c04,0x24054201b002000d,0x2a7082920ffc85,0xc4dc49c11e5d82e7,0x554615028542a19d,0xf02159280c000092,0x4a25000c20031639,0x5f94f8820836158a,0xe572b1ef4d8ae3be,0x673315c3f8bf9a80,0x1240049201f1c25,0x40e5200029708425,0x48212806dd7642e2,0x6e24e08e16f82d76,0x10b0256082080474,0x85af2143c104104,0xd1ed3685e4def57c,0xcbeefc3c227002a2,0x5000900000c21201,0xd0167ca062492,0x7f1090cc1090c930,0x2f09d6e30bc5362d,0xe63c61bf111dce1d,0xc93502814136506d,0x2826c9cd04e5a11,0x4904d06d24804924,0xa24928128130993b,0xa0a534d36519ca63,0x9527288f95da552a,0x92492402552a954a,0xa052b154524928aa,0x5524aaa4dea2480c,0x806cce036ff01a6c,0x5c9f1597d9ca7f4d] := by decide +kernel
theorem a9 : Q 72 [0x290cee,0x2904cc4133104800,0x2699a000121dd00,0xb24931f10412d1,0x1dc4678bce9bd378,0xbd7e233b9bd3926c,0x9249b4241924776c,0x66c61a7c8ee38987,0xcd8cd8ca7168fd34,0xd8ca762eec5d2de2,0xd1e5379a6dc5ca6e,0xde5383769c07e3ab,0xc716090cee00019d,0xc4d00a412e96c133,0x1048025a5dd0003b,0x96530710413911d9,0x777992c664b4d92d,0xebc9633cdbd3fa6c,0x9249b6c66c613248,0xee848323b8e25ef3,0x4d8ca7168fd34d8c,0xa73bb174b78b4794,0xde68b71729bb794e,0xdf3701f89b8e2e9,0x347a5cdc985fa49c,0x6dc4995cdc955d32,0x96f9c65a5a3e968f,0xc5cde968fc69c69c,0x4b6f379a6d36e0ef,0x5ee0e3382780f599,0xb499fd24d2fde4c2,0xfe243c49a6595fbc,0x955dcca78cb8b9bd,0x2d1f8d38d38b9bd2,0xd1f8dcde6f34da6d,0xc1c66e0ef4fc5eed,0xeb334cdccbcc9cc7,0xdfbcc5cc3f7fda3c,0xc1dfbcbfcbdd06fd,0xed1ee6ed1ee6efde,0xf379a6d363364f19,0xb43e2cd025415000,0xc04d1a0080804904,0x92090056e105242e,0xf90b89b893823cbb] := by decide +kernel
theorem a10 : Q 80 [0x2412000049,0xa4122904e2d826,0x1388006909048189,0x24e7c41041362f3c,0x5364b4de309f8c1b,0xa2e11c9341200000,0x9212010282400300,0x92001a018924e5c,0x4243249ce0848661,0x3ad24e789b88cc96,0xe2f8a4f111a2d764,0x9a8a0d13b724ebc9,0x46dd6d3a7459fe57,0x3744e7c968f45564,0x37ef45564ca43e6d,0x39797976936aac93,0x9daab21a0cdfcdbc,0x77dc5cf6c9f43687,0x98827398e2f382c3,0x8f80c1606e6399c0,0xec4a670f0905f70a,0x7319ccc6733175a7,0x31d894e09e138e2e,0x491ddb196e25c264,0x771c4dfe6c653b19,0x4e9b194ec653b174,0xb6e96e53b1c4dd8e,0x27b15c62bcc5e98a,0xa317a62a8d9618aa,0x3256789bb8a28a2b,0x208268afb4711456,0x546a336f141518b3,0xb24564505462cee5,0xe4151b273259299a,0xc9cc534800490000,0x6900a4124aac5209,0x98c96d55cc41206a,0x69337104104dcbcc,0x96e2fc9b3f2edfcc,0x6fa2e03e93462091,0x48677c5b04c35fc6,0xd5c1229a40024800,0x34800c68e67e65e,0x2082099369b79bcd,0x369b19bd78cc6633,0x7a7c59a00009a63b,0x33b8a4720b76,0x5229869a4c9c4,0x10413105e33114c0,0x5f2f34da6f9d87e6,0xdf9357a0fd97a4d] := by decide +kernel
theorem a11 : Q 88 [0x15555e1aaf7eaaa,0xaa892abed57bf55,0x50450192af0d5e1a,0x30beaf0c1569a51a,0x546f385b33a8ed6a,0x3f99ceb669aaaaaa,0xaaf0d57bf6552495,0x5555e5d57bf64101,0x922bed5e1b2ad349,0x30beaf0c9a546f38,0x5b33a8fe6a3a5da7,0xd6cd35f682fc37bf,0x7977bf85f40fe1a0,0x3bcb9ff9fb9f7bcb,0xf0cf5cf3e17cf9cd,0xbde70b66737e75ba,0xd9a680000481a444,0x2a00a401a40183df,0x5349eb88222150,0x2534c10060195e70,0xb66795d1e5b1cae9,0xf89b49a000150480,0xb10001504814ce0,0xb7600a8540869a4f,0x3c400b042b04a690,0x58e5e7c7eccfcf6f,0x9379f9d07f8e9344,0xa09148245209c5b0,0x4c27100002484824,0x34800c49276e20,0x8209b119e2f34da6,0xf17afc4665b7a724,0xd009009000c04250,0x400020000300803,0xaf082121e3c38f83,0xdf1dbe41be80f028,0x240000906205200c,0x5b0012400348483b,0xf031249d38848649,0x39c1090cc275a49c,0xf1387c4663cf31f8,0xe9fe365e5bd5f24d] := by decide +kernel
theorem a12 : Q 96 [0x22fce8a5b92,0x95e94e93e4a4ba29,0x1f6bcbea90f6a24a,0x24346d41a28fe4b9,0x790d1dd1bd19d145,0xfb49b50dc942f21a,0xc945737f79907ca,0xcdb1a27a23800000,0x904cc0124000045d,0x1090080090ee8484,0x3f001649286e2121,0x98212edb89b8a6c8,0x1cc78a4f1b1dcd76,0x49a9249264268268,0x119249328149d492,0xda0526ef7726532,0x902d9650bd3b6a64,0x2a4da4676df31f4f,0x6e9369937b9f8d2a,0x954aa55029598825,0x2aaa492402492402,0x4955505d0490010b,0xb15e62b338ae8e2,0xfcc174f24d0a8241,0x2af0c2a1504e241e,0x18546205200c5b10,0x9c40034800c49281,0xe20820c31387c4dd,0xe16ccf8ba3e3f32d,0xba7926a552a92492,0xa900954aa052b227,0xc1292555480492aa,0xa03a0920299c215e,0x62c2c5958ae8e2d8,0xd974f7cf34000003,0x48030a8000109140,0x3019fb88200c2a,0x690061501a13c11,0x100a2f346568ba3a,0x3f325d3cd3406681,0x41200006100142a0,0x909a0f8270205000,0xd2122818924fbc41,0x41862f3c6170b66,0x7c7b78fcee7e324d] := by decide +kernel
theorem a13 : Q 104 [0x12492,0x40a55281249f3d2a,0x854a049029541309,0xa4ba09214809a050,0xa0274841b79c2d99,0xc36e8e1b3436686d,0xd3e9342a090a87c7,0xa856021584d2000,0x22e880004877400,0x2c92523c4104241,0x2e8c4dc5e74df2bc,0x7b78d8ee7e324d40,0x828140a4924020da,0x502c9cd029940c0,0x6d39a05129329296,0xa49281280828fe82,0x24d27564e2c8be63,0xc9ed9365f6f8e440,0x580480089df04012,0xb2237c104104c1e1,0xb679e95eedeb1bbe,0x386801512800480b,0x3e50000308480400,0x34034b2a33892866,0x8480dca9cfadd69,0xa692c664b9592d26,0x4b11a2d7729a9265,0x94ca0da49009940a,0x4925126502816537,0xd032d40a49409404,0x145f41126929b245,0x9c89c75c9ed9365e,0x43f1814121509ae0,0x915f61155efc04c1,0x3019680090881842,0x4022d0881a494020,0x904c26d41864939c,0x1090ceb4338bcc87,0xe578daf1b196d33c,0x2090a84c7013048,0x25979708aaf7f19c,0x4300004845d10900,0x800861177494032d,0x4c1090cc26d4186,0x4939ba430ce2f321,0x795e363c697734bf] := by decide +kernel
theorem a14 : Q 112 [0x921,0x548d24e4e86cd0a8,0x549209c2a1d504d0,0x4c186109cbd01e53,0x79569e525f9437d,0x5bd45c002891810b,0x2e059f02814090ca,0x4420c21386194eb2,0x14773ffe4bff9597,0xe495c35c15f9567d,0x75e563da6b0e4341,0xeaafe43577d59fed,0xe4865321a0f55190,0xd07aa8da6ade4341,0xf2ace5355fd79643,0x41b4ce6d3557b4e6,0x89f5ba18cc91cc61,0x7e23e5aa7aa3a9fa,0x9ba97a93b3faad47,0xce6a341a8ce6a2ea,0x1fcb50739a23d6da,0x1da1cd6e1e6b71f4,0xff342a090a8542a0,0x9c08561288000184,0x2412001a40062494,0xb7104106189b8bce,0x16ccf8f6f1f996fc,0x649a92552a924940,0x924901432954aaaf,0x7e954aa152a2bdf8,0x649492aaa57a0928,0x215e6291b8aece2,0xba38bf305d3e9340,0x240006024a000a80,0x481040360253841,0x450d8f392b9db963,0xde309ee2bec12050,0xa80987c7c08164a0,0x3000030800034928,0x940c9ae98e93e208,0x20c0d34e3de70b95,0xdafb66d8e97e334d] := by decide +kernel
theorem a15 : Q 120 [0x82cafbb20b2830,0x5f64ea1b05905939,0x82a32182c86c3683,0x54653d5939b2732,0x59219cd5697f5b59,0xbb7a4e89d662359a,0x4e866a09a1502859,0xaa150a2a49000349,0x2892802457bd14b7,0x44edcadc73d108fd,0x553d24c829014a48,0x142a512502050a11,0x1301f0c2252bc93,0x3794abc95e72421f,0x95474bbe2b3fa150,0x2a473552349320a4,0x2494494012ebae7,0xa53a4f9d79979539,0x4f88783fac7a9fa4,0x9214118b69248142,0xba9272740aa5d842,0x422ea24a4b9264e,0x52e38e488392b8ed,0x353742a1502a4611,0x42a492141112495c,0x90ab32c2456fd148,0xf44c7f0637e887fa,0xc3a9780180d9fc0a,0x29123c0c140018a4,0x62dc803d409200c6,0xd9c0b3f36ab6faa4,0x3ea62e51e36e1ee0,0xefaabfa150a92490,0x8142cd50a850528,0x928024505d15af44,0xe7e526f4417f951f] := by decide +kernel
theorem a16 : Q 128 [0x2aa80009004d500,0x308480585e05c0,0x3400aa0660f5ff5,0xcf12d0cc1090eaf0,0x9d69a69e3a6c7fc5,0x76bed9acbf4bf19a,0x6800000224cd0909,0x80000e884804001c,0xbddd2500800b2495,0xc71090cc109b5db4,0x3389b89ab96f98f1,0x49e223b9aee93400,0x484c4c0164000,0x45d1090080090ee,0x92804005924adf88,0x486600c93090ce26,0xe233a1f99e3dbc72,0x773f192680000049,0x900816900018004,0x9000d006c503124a,0xd788486608486613,0xadc6178a6c96dff8,0xbb7e306e8b80f24d,0x60c4d091130,0x2574424020095,0x50ee00aa00ee5956,0x9c42433000dcb097,0x6d89f8592c664b31,0x92d264b11e6d77e9,0xa902920521528924,0x924920c1e135c1a3,0x82c7028e027e3038,0x20b2c0ecaac17db2,0x92886c164e60a8d,0x906d0436ab0546c8,0x6f945939b273b4e6,0xab2594cfadace03d,0x7795eb35dacc467b,0x352052490290b924,0x92490417fc263833,0xf057e025c01fe5f7] := by decide +kernel
theorem a17 : R 136 4 (p [0x122800002400,0x8a00006001240034,0x84899f03124af788,0x486608486613adc4,0xdc4665dee2f8f6f1,0x8372df8c93400292,0x40024848a0000610,0x9008006925140c49,0x2bce212c9cc33042,0x433ad64e619c5d9f,0x13672598f149e223,0x45aee93524a24924,0xbbe189c27b862f05,0xce049c053c017018,0x9c000600201b0830,0xfa01b0175c208486,0xc4dc15cedc65fde3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17))))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 140 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x12c91fd,0x23f23722f25ca44f,0xa345f243e42f2907,0xfbd3f481fdf7df51,0x7e92cf7e8fffbd3f,0x51dfd477f47dd16e,0x325f4fdf5163de3c,0xe3bfe92cf7eb0d17,0xe92d67e8eba2cf68,0xb3d8e7c2c71d3629,0xe930bf11827aefa6,0x37fd39d8db8d7b8d,0x4634e33e8ee8ee8e,0xe8eee3477a98cba3,0xba3bb8c63c61c5fd,0x1dea68eee347773f,0x177a9b8e5692ea8e,0x9b31ad798e66635b,0x716f349269167a4f,0x64aae9271b715992,0xabf49a5664b8e924,0xb64e2b325c7e9ec9,0xa9d3e96edc567ed4,0xe959d2c32dace862,0xbf4b0f1a7159d2c3,0xc5665b3dacc55ed7,0x6b56f198a798d5bc,0x46a4ebb4ef14713f,0x13712f127a19ccf6,0x833d88fb0dc6c371,0x9edc6c3117a1b8cf,0x69dec3619ed867b1,0xf61883f6d5dd67d,0x77d26b5e934c749a,0x4ed66924d21ff493,0x487b921df890f10e,0x72437fd269269619,0x353b9938acc971fa,0x4d2b3f435f364325,0x86792e3a5874b0d2,0x7d66b30c7a7159d2,0xc3c5874b0f159d27,0xb34d56f1985f98d5,0xbd2708ebb7185b85,0x7853b0ce6c33984f,0x84bb0c23d86e361b,0x8d675361b8d86e30,0x87a9b0c1fc1dc1bd,0x86b361acd8763f9b,0x338cc473311a6388,0xd33cd36db4960cf8,0xdb732196cf76aacb,0x67bb557892f1b4b6,0x432d9eed7196cf76,0xb8f1b6e68b2d9eed,0xa996cf76d4cb7896,0xcf6b305fc5865b3d,0xe2c33d82b96cf78b,0xcb67bc5874ba5a9,0x38cc13cc6a4e9384,0x711d4c11c0fc0dd6,0x67302f0273daad66,0x3ec371b0dc67b71,0xacdc6c30173dd4d8,0x6c33d807b0c01cf6,0xc3f1abfb1faebaed,0x6dd76935da67d2cd] := by decide +kernel
theorem a1 : Q 8 [0x920544d24928,0xfa11028149248379,0x26503ad40a4836ce,0x890ec361b3bf412f,0xf98bfa4dfea0ffa3,0xefe88bfa1ae8b017,0x416505d95582fb6,0x412510d82c9cc151,0xb20da086d560a8d9,0xddb2b27364e64b2,0x69e5feb325f1ef18,0xf598afacc1fcf681,0xe082ca03b20b2830,0x5f64ea1b05905939,0x82a32182c86c3683,0x54643e4955b2732,0x593472f75992b8f3,0x8c3acc1dd660bf43,0x3ffe59fb9f79f39e,0xf9eba0cf3d5678e7,0x351a0d46733bf419,0xdba0ce667e5de55e,0x49e3be2fe18e0de7,0x5e74e4bec939fa4e,0x5ce3ce1e95193c3a,0x4dfc9377c4e76bef,0x126926924b64e27b,0x24dbf12695ff2dda,0x6ce6be49abd3496c,0xd3cd1ccfe9c4f74b,0xf1a71337a4cbcb6,0x7ba4f654ef31cf95,0xdafb66d8e97e3519,0x93cef873be19cf86,0xab31f51f0e7662e7,0x37d987983cee7673,0x2ff2f72ef9daae76,0x739d97396faace65,0x3ef385a4bdad5dcd,0xf9d2d5fcd3493d92,0x5af4967d24d24e36,0xe258e4aafd53724a,0xfe964f25674b2792,0xb32db2b92b3f49a7,0xd2ddb895bfb53a69,0x2dacd6655f4e2b3a,0x5878d38ace961e2b,0x32d9eca9ca7c71d5,0x1d5bd67d5bd99d49,0xd8fca5ca3d4dd2fc,0xa1c9fd95d59c9dd5,0x9d4dd66c9e4decae,0x7b2673db27b27b2b,0x92f92b927b27a9bb,0x27b2bb27a9bb27a9,0xbb2bbcde69b4d8cd,0x77c663319aebe2cd] := by decide +kernel
theorem a2 : R 16 6 (p [0x10,0x6d029940a65032d4,0xa0414924804924a,0x249281280827ee82,0x2517c939f24b5c91,0xc6fc9147242ded04,0x74904d94920124ca,0x524a24928132810,0x546994082406d151,0xa51964fbd0549cbd,0x252fe91fd28af489,0xfd215e4b03f489e0,0xaad028940a6544e5,0xa814904d94920124,0x928924a04a20ba03,0x9f3a0911d0fce3ce,0x1cb3ca3c8dc8bc59,0xc4dc3fc29c19c0dd,0x249240b232492499,0x40ba924947d32a57,0x724994c82d964f7d,0x409749a4dfe9287,0x2271b7a44be90f7a,0x50dee605e8140a65,0x44d328104a052492,0x40b22249242e4920,0x56893a0827ae8225,0xbc9377249ff4635,0xe4893921de430274,0xa0524924804ca05,0x328196a0502ca494,0x49250250104f1d04,0x49939284e495ffa4,0xe488f9211e4b01f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 22 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x54c2bc,0x29c27d667309708f,0x3daad6610ec371b0,0xdc67b71acdc6c307,0xf3dd4d86c33d83b8,0x37833b0cf6c305f0,0x5704f04703f03702,0xf02701f01700f007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d7
def R := chunk B p10u2d7 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe noNext ok
theorem a0 : R 0 4 0x1df83bf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 4 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0x3,0x8d98403aebaeba22] := by decide +kernel
theorem a1 : Q 8 [0x5ecf7d5e,0xc03c017f18000700,0xf17f3df00f17f007] := by decide +kernel
theorem a2 : Q 16 [0xebaea4eba80,0x5e5ec00173df02fe,0x2e803defe0538bf,0xe82ff9003be7cd98] := by decide +kernel
theorem a3 : Q 24 [0xe801f01f40,0x3e8efdd125ee6120] := by decide +kernel
theorem a4 : R 32 5 (p [0x1246f8d701f00f34,0xf4274973bf00734f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 37 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x2c3ac1601e8,0x475800f40b80b883,0xad08144ae0017368,0x86bc01c17b200740,0x400bc00e8160b05e] := by decide +kernel
theorem a1 : Q 8 [0xb01f0582c162,0x5c05a010140422,0x101644004220101,0x6400941500200b08,0x582c05e02c02c0,0x2c1602eeb0580b82,0xc160b00b0582c02c,0x160b00b0140803e4] := by decide +kernel
theorem a2 : Q 16 [0x20037009000000,0x581bc00024000b0,0x2f804e0080b80160,0xb8030182c160b40b,0x58801603e0b4002,0xd00f805a00000b41,0x1702c01017007c0] := by decide +kernel
theorem a3 : Q 24 [0x4a0a82c00,0x1040033a03f05f40,0xae09e8160b05e00b,0x5a047407e804a21,0x48800a44ac12075,0x82d07400582d02d0] := by decide +kernel
theorem a4 : Q 32 [0xa08a4007,0xe90120824882a016,0xee203780802f858,0x90019c11e0020,0x2c87002c17006030,0x582c16816103f83b,0xa057001bc0009e00] := by decide +kernel
theorem a5 : Q 40 [0x2010058400012,0x80b0002c05c16816,0xb1002c000000160,0x1200001600084924] := by decide +kernel
theorem a6 : Q 48 [0x80000020010,0x2ca1c172042202a1,0x10080b10080a1088,0x405102287c101ba,0x97c90a1c21c202f9,0xb791480562013893,0x401c9140049a00e4] := by decide +kernel
theorem a7 : Q 56 [0x3,0x5e13e12e35e817f4,0x67e2870a709f40af,0x18f025c6bc13f6c8,0xa1f0411f7b408f7b,0x850f823d01fc6bc0,0x82080923b20024d0,0x720000422010144] := by decide +kernel
theorem a8 : Q 64 [0x85914004c038,0x48016102d0c0b0a,0x4aa4140124000af,0x40a780fe042870,0xaf0827ef681def72,0x4812f208038ec806,0xbc406f1268039007,0x80a02110906bc,0x23dd1af5019f4dde] := by decide +kernel
theorem a9 : Q 72 [0x900d25024,0x924aa4a04954ca96,0x84800582c170160b,0xbf49205a4905b82,0xc16024929902d205,0xa05a0582c160b0bf,0x49205a501692416e,0xeb80b0bf40b0b705,0x82d02c50582c160b] := by decide +kernel
theorem a10 : Q 80 [0x2d02d02c2fd00900,0x10a8440088448248,0x14000018009201a,0x4940924121524920,0x1a49448242a4a049,0x2a928124804a080b] := by decide +kernel
theorem a11 : Q 88 [0x3aef62f77,0xb8996cb8904902c0,0x2c163677bd982d02,0xc160b0582d209205,0x82ef68d3c3a0b40b,0x40b40b64160b3502,0xc160b05c5124802c,0x2d205a4924282d2] := by decide +kernel
theorem a12 : Q 96 [0x2480,0x30002bda75a17b4,0xa2a300d200451475,0xbac44825609b0821,0xa7897b4eb4016816,0x9634f09248541249,0x249225205a4aa40b] := by decide +kernel
theorem a13 : Q 104 [0x30820,0x5905424820016004,0xeb9831f3b26d9e98,0x6ce692f73332063c,0xc240a5ee66644c78,0x481201a49250248,0x24924aa5682d2554] := by decide +kernel
theorem a14 : Q 112 [0xcf50040160b0,0xcf0582c005c80075,0x4422412490a9205a,0x40349242a8921597,0xaf6200eb18217b10,0x42f734d3063c120] := by decide +kernel
theorem a15 : Q 120 [0x3ac1,0x61d0100582c160b3,0x180582c177bbda57,0xb48160b40168162a,0x5840b00b00b0582,0xdd60b0d751d6106b,0x841d6040202e2004] := by decide +kernel
theorem a16 : Q 128 [0x2c160b0207,0xbbac39c024024160,0x48d66b0dfc1d,0xe630e7c0bc0b05c4,0xb05c35bac37c050,0x28820a4000826084] := by decide +kernel
theorem a17 : Q 136 [0xe,0xbb1b8d8e798c3fc4,0x61d61fe8160b04e0,0xb05c05c6e366be6,0xb03743f4bf7fb35f,0x35817a1f82c160b0,0x580580580df40120,0x161ee20003bc0c12] := by decide +kernel
theorem a18 : Q 144 [0x2421,0xf1b8da3b87b83b9d,0xf883c6d67cd60ce2,0x38dc6c73cd623e23,0x8d887fed1dc3bc17,0xc47fbfd8e798c45c,0x47fb10f577fdbd78,0x7382ba2b883c6e36,0xb3e6b0473bf10752,0xf7d77cf0df03f457] := by decide +kernel
theorem a19 : Q 152 [0x300680,0x490605c1b4424e80,0x40160b4925024016,0x808844104eb0582c,0x160b0582c168160b,0x90002dd620022e,0x400011f75c00405,0xc00b05c0180c160b] := by decide +kernel
theorem a20 : Q 160 [0x97b82083e52f,0xc3be11e5ffa19f26,0x380100902c000143,0x87f800000b0104a2,0x30a24c844820904,0x2841401215249201,0xa494490140414020] := by decide +kernel
theorem a21 : Q 168 [0x124004a088041259,0x880424712403494,0x4904924841104105,0x149349a4022da401,0xc514024884414164,0x160d7c11f030d788,0xbedaf62410fcaef8,0x77c27cbff433e0c7] := by decide +kernel
theorem a22 : R 176 2 (p [0x120120000b00240,0x1040021040a201a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 178 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x430800005c20,0x3f0a61700f9801d0,0x200081a1800,0x844c40c00178cb00,0xf02430c3084c4229,0x861d2186186185d8,0xcb0070a109c33421,0x4213861861861861,0xd210a10989005608,0x26102826b04db488,0xc9481a8030111405,0x20130108805200,0x1502b024888640a1,0x5030948142a29c0c,0xc6088809ed76282a,0x3041548009009500,0x56b4014c222804f6] := by decide +kernel
theorem a1 : Q 8 [0x560491102800611,0x102814e988155822,0x201daec448601209,0x400390c222ebc12,0x912986186186480b,0x8cb10c208e00fd85,0xf0178082a02cf814,0x88cb111419080158,0x8e222920104a84,0x6e10171a24207f8,0xdc08618748400e4,0x30e80386530c30c3,0xa18409d970817ed0,0x428c30e90428c30c,0x30c30c30c10a3a18,0x4b732321a532e10c,0xb8e82d287085dd0a,0x9c3a104434c30c2,0x4f0476184b70ca6,0x1d8c3096e1082a00,0x1f080a900104a80,0x2b402eba0170060e,0x4111402604453bbb] := by decide +kernel
theorem a2 : Q 16 [0x1,0x1970c20ae1421392,0x18610a109c3b5846,0x45421386104f8618,0x610a109a0a8c1055,0x200242214015bba0,0xa61114027b2c26c,0x34cebb268340f38b,0xed2490b2f4274934,0x3b19a430ec4b7c3d,0xaa30c8611200ac10,0x4c20504d609b6911,0x929035006022280a,0x4026021100a441,0x510202a400412a00,0xad05009044500985,0x220204900104a818,0xa0a012088a0130a4] := by decide +kernel
theorem a3 : Q 24 [0x1,0x881581a406f04814,0x2a06a44a40a1514e,0x663044404f6bb10,0x2a0560491104814,0x2a06a44a40a1514e,0x663044404f6bb19,0x22b167e165e80cfa,0x4562ba1d8cd21561,0xa76a8e861876bb10,0x2a0560691104814,0x2a06a44a40a2914e,0x66384a404f6bb19,0x358eb2e6d60c8a92,0x390050d902972ecb,0x9040a6ee48cbd864,0x56173b02c2cc1615,0x97b32f058500301a,0xef8148d00018a462,0xdc80300302480300,0x305f05711b01cc03,0x65b2e180be1420e8,0x610a10618413e186,0x18610a109e90c25b] := by decide +kernel
theorem a4 : Q 32 [0x20,0x42124004005d709,0x50a11023d4086edd,0x8618440002d48618,0xc2e825c21c3af200,0x8008088a008,0x81005d7508cb8425,0xd292186216114c29,0x50e886107f9242ec,0x20002b011e210878,0x8814002986911102,0x8a4530c20fe0274c,0x222201a5f70eb096,0xe4c64c64100724c6,0x4304a6412090c62b,0x1019c0bc01e0d20d,0xaed20c8c0f69a6ce,0xed60c8edb5991981,0xdc00150167c0d040,0x77419000c4015812,0x9aa04a4024140a4] := by decide +kernel
theorem a5 : Q 40 [0x1,0x324406da099dd00,0x722cfe81e0dfdb6c,0x1ae19f105970c750,0xaaa2b0ec643b1852,0x5c30a84538430e8,0x6632415c217fa05b,0xe215fa48ae874861,0xa76a8e871861db14,0x1970c0a74b430c30,0xd30c30c3a6861863,0x2e11084fc9088618,0x6107f861a6186186,0x101054059f024111,0x419082a040804d20,0x905029000a859f02,0x4802a15030802a29,0xc0cc6220390c446d,0x720204900104a818,0xa0a012088a0130a4] := by decide +kernel
theorem a6 : Q 48 [0x11960422bf2010c,0x226221a61d8c30c3,0x815710c30c30c32,0x490b2f414fc28f24,0xd0ec6690c3b54743,0xc3b1c5455456193,0x632613f9220207fa,0x51082493190b2e61,0x2f915120804d2202,0x6f087bc21de96861,0x5085d7852b062e88,0x61d0ca742ec3228a,0x865acfe65c0e2026,0xf0873a4b2e17ecb4,0xa8c1979972631416,0x459f85973097c8a0,0xb219a25026178204,0xbc8038049e911f01,0x5a786045c43e0838,0x2400ff0ad203dc3b,0xc39e0a42a2063c01,0x4e13f0060303f00f] := by decide +kernel
theorem a7 : Q 56 [0x931126300ac0d244,0x4426498c8741294a,0x42b420a7eddc803,0x8b49869039851e68,0x33bb5db6d40c4002,0x3b80a8085200080,0xd02924c609888b3f,0xb2e6c64c2620480,0x4026900a40a40a40,0x4190001488420130,0x4200c59c57e37d,0xae10a14004900122,0x2048e61471240e38,0xbc90d40001240048,0x157095031861022,0x2a411140270c2832,0xe182ce9686185422,0x9861861874861861] := by decide +kernel
theorem a8 : Q 64 [0x954805b7400,0x1148832c04,0x1500560402228328,0x2a00402690482814,0x90c2000016a1845b,0xc59f07582f8402a2,0x88a012090540c40,0x9044506505029001,0x840008088814886,0x10804e1861821000,0x2e430c385bc57f66,0xae0221000001602,0x22848c081a010687,0x1030005b714882df,0x530894884531,0x101c8404e98413e1] := by decide +kernel
theorem a9 : Q 72 [0x540ac09222,0x19028540c2520514,0x8a70331c252027b5,0xd88904462820bbcc,0x20504d609a691193,0x6000a80a8120983,0x4190001588222900,0x90502900d4018088,0xa0280a840d002010,0x803a100420052004,0x8052088a00874002,0x111405002080482,0x28c10540080a020,0xa802b00347c82228,0x4c2090d02906202,0xa0560498c4432050,0xa818532902854538,0x198c14c4404f6bb1] := by decide +kernel
theorem a10 : Q 80 [0x1088610002c6dd4,0x2635246ef0c79000,0x56049110280a818,0x4a40a053a6205560,0x8880623b1c856207,0x60cfa0bf4038be06,0xc120158906bc08a6,0x32192094a50215a1,0x5fe6f1f900724c4,0x498c0b3e06920d38,0x84c914c6415c233f,0xa4c30e2529408568,0x40b7dbb900726326,0x305708cbe9863e13,0x598e874daca6109,0xc22bc0ca710afd0c,0x25b870bf6b8aefec,0x72d24c30e3693098,0x4191ceed76dae88e,0xc680150b3e0482ff,0x542a0693501514,0xe06631101c860dae] := by decide +kernel
theorem a11 : Q 88 [0xc,0x4014802b03011140,0x50005440804d0090,0x502902000004b508,0x800007a202841110,0x2a05734018640,0x8a5d129013148a,0x5d12901374174b6e,0xeae96c2006fc4111,0x4020a818812088a0,0xc80aa080a8681480,0x6212a02a90400006,0xfc00060201004150,0x167c080445064202,0x4900905029000a8,0x59f024802a15029c,0x25202a29c08a6220,0x3822236b82005602,0xdb8db888a010540c,0x4014c8222804d209,0xb3e833c080358d] := by decide +kernel
theorem a12 : Q 96 [0x2492494092,0x40155249500a2fb4,0xa024601c839e2002,0x48ecd20024d00720,0xe0038e00c005400,0x80d020e2e2000914,0x81200061110281a0,0x717a6088ed761261,0xb4c24d06776ba220,0x540ac0931888640,0xa15030948142a29c,0xcc64311013daec4,0x4468004a8148,0xa00101a20107171,0x124aaa9549249250,0x249009d294088c03] := by decide +kernel
theorem a13 : Q 104 [0x3fe6361,0x71f703deeb4a185d,0xca184570a09c2a18,0x43be17612dc39d86,0x1d377612dc2026ef,0x980f3b2c017b43bf,0x7b41cf7b92481481,0x290285083afa1900,0x700080400a82a060,0x260d01420a8105dd,0x21a0520188030111,0x150804c0080d029,0x401c11182080477,0x945f06d30015145,0xe049110e2e050a81,0x84d40a150b3f8181,0xbf044444f6b9c5d4,0xd709348034b0da28,0x1e7411967dd9835e,0x7607a03bed8edae] := by decide +kernel
theorem a14 : Q 112 [0x10,0xc20005a85d6c2ea0,0x8be8ebc800024800,0x9002b09503150811,0x152088a01376191b,0xbc89c10fb2c017b4,0x3ef7b421f7b9210b,0x8902cf81241ef9a0,0x8039030b8820e24d,0x7200e440c810b0,0x4a64904123b8459f,0x820983db6000a205,0xc0d2220506f7d800,0x61af1110280bafa0,0x97891acfc1110090,0x7b6bed76b263262a,0x19a0803924812902,0x15a103ff617c8038,0x40e63003ad30b8ef,0xbaeb617503df4dde] := by decide +kernel
theorem a15 : Q 120 [0x2a29024000c2220,0x503406d30444028b,0x6bc476a018d21800,0x125208aa0c801010,0x422f402912a92495,0x8a8a924945524902,0x19a520b6000a4222,0x68881400006e8888,0x14221181c0c48e98,0x2220145b5e22e9a8,0x59f02228203be12,0x402095084dc20e2f,0xa17c00a8158120eb,0xc440142a06100545,0x38198c440721836b,0xa4c6415c243f310b,0x884c50c707fe6825,0xc7a8ec8130ba1049,0xf3ae401c93186382,0xb2071e7d30e7c360,0xb31d0dcf4daca613,0x1c22bc0ca7111fd0,0xc26c3bbdae2bbfb1] := by decide +kernel
theorem a16 : Q 128 [0x15116f1d8030c,0x801514c100602619,0xa82c4a42a0b6417,0x7305da0bb9841503,0x4090422410800,0x102e049110280a81,0x84a40a02ebe827e0,0x55608880623b5000,0x822f774d432005,0x40b34018098a452e,0xe94865d0762eeae9,0x6c0c041c7015081a,0x80d0290006302,0xb024838e0d028c40,0xb9e135148540af03,0x318222377b5d8a00,0x92002402eb84a8,0x18a84088a8044500,0x9bb0842c09582080,0x477082b820983da6] := by decide +kernel
theorem a17 : Q 136 [0x540ac09222190,0x28540c252050a8a7,0x3318222027b5d88,0x40b8124440a001,0x84440a053a620556,0x888076bb5400080,0x2000801908020089,0xaa00ec05200a5054,0xc04c1a028084092,0x90502900c401480,0x2b03011140501501,0x9a4120a0522000,0x10c84010d764011,0xa4c54166c4491486,0x6114110a2082401c,0xa81580049090315,0x5f6150a8a7023184,0x80c0c25a31820d6e] := by decide +kernel
theorem a18 : Q 144 [0x205c092,0x2205000c22205029,0xd3102ab044403b5d,0xaa00040100040088,0x26a80210064029,0x5282a060260d01,0x4042049048281480,0x6200a4015818088a,0x280a80804d20905,0x2910000084400d1,0x42088805282a05,0x2000800210800950,0x40200c202049001,0x4a818a0a012088a,0x130a40001581244,0x40a00184440a053a,0x6205560888076bb1] := by decide +kernel
theorem a19 : Q 152 [0x2a05604911,0xc8142a061290285,0x4538198c111013da,0xec400281581a4d43,0x2150281244404c2a,0x29c0cc6488809ed7,0x62000104001c7082,0x88100000001bf1,0x48017740200801,0x40007708200c926,0x224c6059f0240771,0x98a63219a094a52,0x4c2e84067ceb900,0x7000a81581244432,0x50a8184a40a1514,0xe0663044404f6bb1] := by decide +kernel
theorem a20 : Q 160 [0x1b16d4283a8c,0x42e74159dce87519,0x9d2dec04c367a6da,0x3a82673a99580ceb,0xa82cbbae881bb115,0x85d9d4e83b475c30,0xecd65c172430a854,0x309b0c30c30c2a15,0xb16c423047692233,0xb9dce96f69311fc,0xd06908dc2923af3b,0xae5819850ea3200f,0x3aa623f0ea326596,0xdeb362c3475bb0a2,0x3700b93430a8542e,0xeb0c3b586109c309,0xb0c01c2e96e1861f,0x5c30d30a844290a9,0x2892068340cc0ac0,0x8e1ac0016dc09222,0x5000c25205029d2,0x98880e0888076b81] := by decide +kernel
theorem a21 : Q 168 [0x145445045d450,0x4a7c115101943824,0xbfaa2890c001840a,0x5d01732c401840a3,0xd009027f40046a11,0x96000a0a80a19722,0x82a98282a122154c,0xcb992aaf0d255541,0x35024aa555287482,0x6a6212aa93ba4808,0xaa26f257145a49fc,0x11510193ba34822e,0xa0326724fd6944b6,0x9d0532d970826f50,0x933a90c30a05430c,0x30923c30c30065ac,0x4bea18495c050927,0xa86185426a02c300,0x70c28d50c30c248f,0xc3a6b23af3a8e77,0x4d26596ccb65ccb2] := by decide +kernel
theorem a22 : Q 176 [0x49ac75d73157c8,0x208a282048202900,0xc0918148859620,0x604210098016d,0x988101636a042c49,0x240165e444491c,0xdac10ade40c08dc9,0x8c93190b2e699112,0x472432410a9e4014,0x75e0049300f4c14d,0x300dbff40e092499,0x1d8abe491d75cc08,0x92398abc401c8215,0x3cc0310410411d6e,0xb11d70a75805c90c,0x2a1521861861861c,0xa84270c26a80c2a,0x109c30d290a8540a,0x28f40a1422150194,0x3a150a925120514b,0xa050a110a80d2806] := by decide +kernel
theorem a23 : Q 184 [0x75cd6,0x3af6a9d72375b2cb,0xfd415d6af62f77b3,0x5a2d74cb65b2d96c,0xb48275ad9c25de11,0x7382e18542a150b4,0x3c309aa186186150,0x8876709ad084077b,0x523d9c26b5b346b5,0x82f7176e03bdc3b,0x384bbe18407b72cf,0x7582bfc4ae004420,0x8b9d42000b2cb888,0xa0d0e00416ce1d9d,0xed3db805c8758612,0xdf8542a430a8542a,0x109c309aa1861861,0x6bc259e36721d643,0xc2b284270ed5416,0x1761854258e82842,0x69430bad960bceb8,0x6186187486186187,0x430c30c2ec30c213,0x65c28afc02e18615,0xa85421386135430,0x9ae18618491d4221] := by decide +kernel
theorem a24 : Q 192 [0x18fbb1968c5c02,0xf4d0a8543096fc30,0xc3eb861361761dac,0x3b58600e1dac3006,0x94213109aa4d63a5,0xaf94f5cdaa82c800,0x9908a187a0929216,0xbe585191505cec11,0xd8eadebc90585480,0xc0a07af41600c0a,0xc52316e401801,0x844498b3e0307992,0x42a15230f4803074,0x2d2bbe8548d29281,0x2859a81522c7829,0x10b2d2d130ea2b28,0x24cb265b2d96cb58,0x6d8d6a14a289e408,0x42e19d76674b6369,0x315fe26fd3016486,0x1852cba85ee2275a] := by decide +kernel
theorem a25 : Q 200 [0x24852,0x9faa746a04949006,0x8e80669ebbe85485,0x4a240a6879a891a0,0x54056e20600600d0,0x182d8c5b804900,0x634301a3cd264219,0xf8c88924772c0880,0x31911007228a0812,0x80a42140a504900,0x19f803018080300,0x58cde632f531938,0x751933b1d9ad5819,0x6323200f2cb67b,0xd66c4b0a300d69af,0x793ad19b98fc5121,0x25b25ed28a8c0352,0x197a0032e28a28a2,0xcbacb89310859315,0xa412b04864e26c2,0x43171200c4d1edc4] := by decide +kernel
theorem a26 : Q 208 [0x49ac910024d648a,0x27565e6d4491cc55,0xe200dd827ae60185,0x30202f5cebab0d2,0x6753aa2cbbaec0e0,0x796056143a8a80a4,0xe821d4500180d77c,0xa29123c0c1600d1,0x62918b7200c00,0xc09200c6d9c0ae00,0x5019181000184440,0x1a411d8200c06924,0x2a49409240124a65,0x2052a0028d53a504,0xa4b606a00d000200,0x820804924814a048,0xb9d3292812640649,0x40a64064974774b6,0x5b002200244006a0,0x406820803080347] := by decide +kernel
theorem a27 : Q 216 [0x800605ee6c,0x643874cb530b34d3,0x1afc8240006035df,0x2918b6200c00c00,0xc0600d200d102480,0x318bde057000d682,0x48000077085b0005,0xa441506fe0005dd0,0xb628005334a43b0c,0x1374b7a00980f86,0xe80006848c0018d7,0xb10ddc006b404cfa,0x480003ac00b635a3,0x5a510b86cebae635,0x7ce96f49b6784d06,0x36fc6ceeb771af82,0xe96d9773b9dd8ba5,0xbcec25dee96e1876,0x2e96dd75d4501541,0x4017b9b1121ad32d,0x442a82698d5e4120] := by decide +kernel
theorem a28 : Q 224 [0x1d434db6743a3,0x475d81c0f6818763,0xaebbb0a00011644d,0x8c440a0000374444,0xa110ec0e220e7e3,0xa0c44038515d6961,0x43a8aca63570ea32,0x6596deb85f8b0c02,0x205019101803000c,0x222050348882978e,0xc440300603148397,0xc5b870f007a80030,0x6fe31b7c80300302,0x44600c6d9c0ae005,0x20038f859620000a,0x41b38000d9c5a441,0x5000635ec437700e,0x5d0071e90803ac00,0xb62da854c2e19d76,0x674b636936cf09a0] := by decide +kernel
theorem a29 : Q 232 [0xb6e0491,0x102800612902814e,0x94ca718444403b5c,0x82e02d205a34d63,0x73af0978278278cb,0x84ebdd52430baa43,0x4c30c2b276145409,0xc8ea84270c3248ee,0xd00791803936d05d,0xac15d597d3d7b580,0x3ce839180c14575d,0x736aa7ae63a75007,0x22003b1450409052,0x1d3c65baf2923900,0x110890492d34d34d,0x34d34d332d97332e,0x491c9058cb75e86e,0xf9186c99d7a6d60b,0x3597d3d7b1852f9,0x9713c8b2e2724723] := by decide +kernel
theorem a30 : Q 240 [0x280240180,0x61110281a029746,0x3b1100a2dafb544f,0xfe2cb9fb850c2639,0xec60c8a84505c30,0x850c2a284420350c,0x2cb861f7850e8610,0xa186186186110a2b,0x48613e78618cb84f,0x7c29218428763088,0x515058618618610a,0x109c30c27af063cf,0x8618348618618618,0x4570c28c30c309e3,0x9dfc659dbc0d4861,0x854321861861d218,0x6146184000092221,0x9000c222050a8c0c,0x2ab2188809e4762,0x1d08000200042,0x16d00440802ea09a] := by decide +kernel
theorem a31 : Q 248 [0x8cb851,0x5e06a486185430a3,0xc30c30c2a109c30,0xc98c864d8c191505,0x90442f0a05104149,0x2632165cd8c19150,0x5900529814c20522,0x27c284f0a0f85a18,0x4286190aca110a2b,0x43291915084e1864,0x8cbccb1034546513,0xe14170965cd6132d,0x96a209972365b2e4,0xc6498c8597322213,0x2433412982088050,0xebf3ae4088f49ac0,0x31d26b087e86f006,0x9010bc52109d07d,0x5e00c52043f7803,0x7de7be1554f5ced,0xd4885d0699d9a615,0xc81e81e40fdb6407] := by decide +kernel
theorem a32 : Q 256 [0xb80b05c6e3,0x6c6e7de2ce238d82,0xd405a05c6e36c6f0,0x4e7be2bf04e92490,0x2c1a066046055c2d,0xfc26b49949329240,0xb11b11b0c6e0d605,0x3e362393190b2e64,0x608a53229840a402,0x9029005210640148,0x10840260048be8ae,0x80b1bedf08588012,0x103124730856f20,0x73c9e435970c45f0,0xb430850c32186186,0x110a30e90c213861] := by decide +kernel
theorem a33 : Q 264 [0xb05805,0x82c23fc6e3704ec6,0xe7ee18f31e9d68fe,0x8160b4c82c170166,0x9b08ce131c28ef08,0x8e1f5a492084d783,0x40cc0ac513c87f09,0x1bcd34666b0bfc9c,0x3fa4ca4994924902,0xd1bc46c46c31b835,0x80b78d88d32924ca,0x5a33a4900582c16,0xb05feff74be3d26,0xba42bff62305c058,0x2e371b63745f0a71,0x1c6c16a02d02e371,0xb63782745709f827] := by decide +kernel
theorem a34 : Q 272 [0x2492495eeb49200,0xb0582c160b8dc6e9,0x637a4d74a63c6c46,0xb80b05c6e36c6e8,0x7e22e238da492fc3,0xad25e371b8db1ba1,0xb887c13a4ca4aa4c,0x82d2490fd8fd87c7,0x85e03fff6234b78,0x95e90f1b8db1ba13,0x87b88e3694f127d2,0x5e02c160b0582ff7,0xfb858de141f843be,0x111c3fb491e1d690,0xf1b8dc6d8dd05c39,0xe09d3ac1693a931f,0xbcf8ccffc33c47eb] := by decide +kernel
theorem a35 : Q 280 [0x8854064406000,0x61110281a4441b04,0x44031180365b2e18,0x3686150c29af0c30,0xc3088515a1948c8a,0x80c30c65c30805c9,0xc30ad0c309b0c29,0xaf0c30c214308006,0x204803d622080061,0x110281a4a40b1d88,0x8076a0805243a607,0x36ebd13c4dec7eb4,0x95493281697e9249,0x4eb08d88d88df088,0xe049e36234994924,0xb748f49200b2182c,0x160b05c6e374d03d,0x26ba447e36234994,0x902dd69249f11b11,0xb0c6e0c6133e3623] := by decide +kernel
theorem a36 : Q 288 [0x16,0x2f60b05800b80b05,0xe05feff70be3c314,0xf08ae18a784d70c4,0xf7853bc24e705c90,0xa86187284270c26a,0x82c2ec30a4213501,0x1d70805c90c2b284,0x270c26c30c30a410,0xb40b40b34dd271,0x18b7adf95f82c205,0xa00b34d19eac5793,0x35bac160b0582c16,0x8d36119c22386670,0x9ae14d79358eb2f4,0x9937e40244cb1260,0xa49232f60ea2a0b9,0xd1264cb65e65a0b6] := by decide +kernel
theorem a37 : Q 296 [0x17bd98,0x2c160b40b597361e,0x4f84c70cae1c9c26,0xb492481a06604605,0x62c709ac160160b1,0xfbfdbe3c538ae29c,0xbdf677bd982c160b,0x582d65ff708ce11,0x1c22b86c70977a49,0x447a41edd2481681,0x6990582e33cda467,0x488e99996f9ae28a,0xf68d34662bc99ad3,0xdd005cd79a33d58a,0xf269de0b081685ec,0x1669a33d58af266b] := by decide +kernel
theorem a38 : Q 304 [0x1814087,0xfd05803440a00629,0x18b7200f54ff0049,0x7ae4ef815c2802,0x8440a145c321180c,0x1ea9fe00184440a,0x69110a1f1d88806,0x2300603145041045,0x4516539c11515070,0x592494754ffd3092,0x2f02f4c0574d759,0x1e131ba2374d74d6,0x201100422602,0x1a80a00421aa1492,0x4928920684d8d581,0x58c9c26b00430840,0xb4222dba028010,0x50a058bdecc02c17,0x160bc0b59736164,0x7875708ae1c9c26b] := by decide +kernel
theorem a39 : Q 312 [0x10164,0x5ee491088df8dc,0x6e7c719f31e8a7c6,0xb000635ee00029fb,0x9fb8f8f056eb11c3,0x5c00302f72498446,0x7dfbdfbcf8e32e63,0xd14f8d69249205a4,0x337c46c31b852702,0xff0d13800012293c,0x4432050069110281,0x81805564311013c8,0xec52152512481a0d,0x3302b02386b9358,0xea7be521fe651f50,0x59201945c2930890,0x46a034d644f7cb0a,0x1d45417676075191,0x6cee87f352180680] := by decide +kernel
theorem a40 : Q 320 [0x9,0x203080286c89f89b,0x863c23867e92511e,0x92490343cf819815,0x81199b9ad24a23c2,0x5524804a28eb01b0,0x380f45c0708eb6ee,0xce65eebf120959b0,0x923db82e6373cfe1,0x98db98f08f193a49,0x447a4924221c1a06,0x626621dcc7e67c16,0x816967b747f08d34,0x666352f1198b8004,0xcc05b78a5f110280,0xa8108948140a6999,0xc30a3bc440705311,0xc4030eb0ea000c00,0x31af7000149ff93,0xff38de0add62386b] := by decide +kernel
theorem a41 : Q 328 [0x1803480305f600,0x1a401ea049006343,0x2b824aa4a249206,0x8340cc08c0af1ac0,0xd401808880150800,0x2010235480074240,0x200020222a4111,0x40175d0290040222,0x80a0009000401080,0x35b0140540126a00,0x184440a0691106c1,0x1100c476a022042c,0x46489f88da09006,0x1110281a4a40b044,0x403b500a49249406,0x88584d81bf02386b] := by decide +kernel
theorem a42 : Q 336 [0x1,0x9d7329fe926cf04b,0x7d03a6bac8e40e63,0x7446e9ae9af6cc25,0x7a421a3331aab88c,0xd35bae6547936cf2,0x53e8efedd6471ff3,0x1ba2377f6e9b7ecd,0x27e69fb1998d53c4,0x7fb36797b9151c48,0x92fa77f7ef60b8fb,0xbb3eb1e35f105ee4,0x9a653f1123f1b8dc,0xc8e3ce63d93c6b52,0xf7248a7e24487d32,0xfb0ff61b8efbb3eb,0x1e3574924866f88d,0x8eaf0a6e075e1a27] := by decide +kernel
theorem a43 : Q 344 [0x35ec0,0x758c14361b191e0a,0xdd623872e2f60291,0xf0d9a0f256eb877,0x871e2f734ca8f048,0x97f8dc6e64721f31,0xec9e3870060045a4,0x4158c7f191e18e2b,0x3ba2386b9159c400,0x4cabf2491dd34d20,0x116d200e0c205a29,0xfb8c8f0c73f6e88e,0x1bf80031af70001d,0x794361b191e0add6,0x2386b17b09488786,0xcd0792b75c3bc99f] := by decide +kernel
theorem a44 : Q 352 [0x1248,0x24920904150c7e13,0x60c6161c08e1ad25,0x5252249442362361,0x8dc1ac117e1180b0,0xe00c0457f0000241,0x80d040a257740,0x48124440a00184,0x440a023a4a458222,0x1da80400a802453,0x78886400309a8140,0xc0c02ab2188809e4,0x76206a00d0456f00,0x41020828a4c64925,0x70b2e6077922a7cd,0x401c8185c44cf9b,0x69007249256aaecb,0xd32300726874dac1,0x618657a538a63ec4,0xb7a1851841dae381] := by decide +kernel
theorem a45 : Q 360 [0x90a9289240d068,0x19815811c35c4924,0x81a0d09b02b19375,0x9ae4d63aebca44e6,0x2af9001108904024,0x2a4a2490341a1360,0x560470d692490341,0xa1360560473d6924,0xaa892481a0d0c0e2,0x11c45bbaebe02200,0xc04d58002a041840,0x8235449249240443,0x8340cc4ac43bc99f] := by decide +kernel
theorem a46 : Q 368 [0x92641480,0xa5240a1528928102,0x85013a786152924c,0x829205513149240a,0x1724852ae8814085,0x88a282aee08a880d,0x77c262822ea28213,0xd694426bbe924aa8,0x92490341a217c423,0x88b775d7c0440440,0xc04440002000c040,0x8235089449240d06,0x885f143e22ddd75f,0x30135600010000a,0x1fc0208d42251248,0x1a0d09b02b02386b] := by decide +kernel
theorem a47 : Q 376 [0xa8024000c2220,0x5034888360888062,0x3119319319b11249,0xcc248244028248b,0x4826996932d105b2,0x2a0a9240a492096a,0x92492413485c9250,0x2002a00922219029,0x200c22205c40c0c0,0x2ab044404e23b108,0x2a060260c0102410,0x800520a4012b024c,0x6220501503094814,0xa74c62203822201,0xdaed4002902da749,0xa8a001240180981a,0x4a417ded29076bb5] := by decide +kernel
theorem a48 : Q 384 [0x290290290000,0x84000041280400,0xb6e04911028006,0x12902814e94c4407,0x44403b5c0a90012,0x45208b4991505412,0x49029249248a4924,0x134854a249049215,0x251240d068b2f02b,0x2386b0005b70248,0x88140030948140a7,0x4c62203822201dae,0x5215251240d068b,0x2f02b02386b03500,0x60222004020040a2] := by decide +kernel
theorem a49 : Q 392 [0x9358ebae6d5,0x491cc55ea0b22004,0x51410241491d6b02,0xb0a1d454173aa093,0x2cb665b2e241475c,0x2b660172430a8543,0xb55084e184d50585,0xd861861482485494,0x490341a2cdc0ac08,0xe1ac0016dc092220,0x5000c25205029d31,0x8880e0888076b814,0x85494490341a2cdc,0xac08e1ac0d40180,0x8880100801028800,0xa8024000c2220503,0x48883608880623b5] := by decide +kernel
theorem a50 : Q 400 [0x100080802c3,0x85aa0a2450490090,0x4908804104964220,0x2bf841089c496a9,0x24a2482492577491,0x492512412492bba4,0xca4aa4ca4902d08d,0x88d86370b1e019e3,0x6239248597a2c7e4,0x6132687633230586,0x1d883200c5d0c28c,0x213d8e2a00228225,0x3157c49041248149,0x2492292494492297] := by decide +kernel
theorem a51 : R 408 4 (p [0x12881263111400,0x30888140d2522c11,0x100ed417d804002d,0xa40a749a8a001244,0x404c0d2520c91105,0xf601daed52152512,0x4207c40f81981581,0x1c35a42a4a048417,0x882f03302b06b823]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25)))))) (A (A (A (A (s a26) (A (s a27) (s a28))) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (A (s a33) (s a34))) (A (A (s a35) (s a36)) (A (s a37) (s a38))))) (A (A (A (s a39) (A (s a40) (s a41))) (A (s a42) (A (s a43) (s a44)))) (A (A (s a45) (A (s a46) (s a47))) (A (A (s a48) (s a49)) (A (s a50) (s a51)))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 412 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x348,0xbb481dca68b400,0xfe986775b06dad98,0x99b9927305726d80,0x3f29c5394c467323,0xb37325dcc9673397,0x49c5392f33bd3732,0x5dcc95d21ba5374a,0x6e94e4b648ee9ad8,0x312a03200a4b204e,0xc824001788208a2a,0xb025011255630000,0x34888000922200d,0xaac111136baca0,0x1769e0c87a90d074,0x9b2cb2ca4397955c,0xaa396521f2839547,0x3b21cbcaae53990d,0x64341a0a8810552,0x24908850056ea8,0x3850053084a0,0x1bd800a8158004d0,0x901300854001d125,0x8544a1912ab3b7,0x59c538208480dbb2,0x94c01e24bcaac32e,0x90dd29801502b000,0x1c53342404c0215,0x4a257449402151,0x2896539bace29ce4,0x4b042406dd21ba53] := by decide +kernel
theorem a1 : Q 8 [0x540ac021,0xc520490901302854,0x4a25030928044b29,0x8c4aacec2a25c0ce,0x64bc81fc3329ce08,0x480deb7720002b00,0xd21201000034a21,0x2010009741402a81,0xa5940fe24a197442,0x433add6890090482,0x80070160473bc80,0x7782092892bae808,0x2a0349c002512084,0xa013080158021292,0x12412a12000ce10,0x401da480382b8077,0x980dfad94e29c033,0xce600e4e47737311,0xdcc967203e5ce476,0x631d817e4bc8af49,0x2f2ab1d815c766e2,0x98ec09e105400101,0x5200248254015a01,0xcee9000011c20068,0xe410940362129d75,0x200000b400,0x6e16010703874,0x1281580238a40c1,0xc01fc01b8098944a,0x2512803b12501b12,0xcb3b128965158ecc,0x63b0178eca625825,0x92f2ab1d809c77bb] := by decide +kernel
theorem a2 : Q 16 [0x2995060,0x4a00d490d0600000,0x9222000309480340,0x2ab041b5daeb2825,0xda78321ea4341d26,0xcb2cb290e5e5572a,0x8e59487ca0e551ce,0xc872f2ab94e64341,0x90d0682a00401480,0x825401584824001,0x2084a01b0011e105,0x2001502b00092120,0x26050a8006125008,0x144aacec2a25c0ce,0x40d294c01e24bcaa,0xc33042406f5bb900,0x2a056011e2902484,0x8098142a25128184,0x94022595461512e0,0x6722512c10901bd6,0xee6482c15c9b629c,0xc1eb6530182c8ecd,0xcc97731182ce5d67,0x14f720a8e4bcba1f,0x4e75b25c5392ba43,0x74a7ade557b9e776,0x800124004904a81c,0xa09000021c202410,0x9403614800040ac0,0x34843148142a001,0xa5125008144a1912,0xe060a06965007892,0x80de9449406f5bad] := by decide +kernel
theorem a3 : Q 24 [0x6302b014,0x7183013f03b09bc0,0x9783406c2a251281,0x28ee512500896531,0x8965158943663128,0xec363b093c97908f,0x80dca68ee5e64a03,0x72eec76d31d9bb62,0x9e158ee06ee08bba,0x10fd8ba53c107298,0x3ff238a6e8edd29e,0x7487b974a7a52983,0xdc76631d8add2992,0xabc53dc94c1dee8e,0xc760571d809dd298,0xee529839dd2994d0,0x7aebc837da60d721,0xea0cf21a0f535072,0xdfb792194c8683d4,0x8683d54683973831,0xc17e4341f283e4d4,0x190da64341b4ce68,0x3dded8a78563b81b,0xa0b7d8bb9d057ec7,0x14f14dd1dba53d2b,0xb9d29ee476631d8a,0xdd29b4ce6eb4f725,0x30538ef9d2ba3b1d,0x9a3bddba5329a0c0,0xa8158e452049090,0x13028544a2503092,0x8044a2a8c4aacec2,0xa25c0ce44a2592f2,0x830cca738212037a,0xddc89200ac8208a0,0x8147413f0496096c,0x136d21324b24e60a,0xe4db027e538a7298,0x8ce64766e64bb992,0xce672e938a725e67,0x7a6e64bb992ba437,0x4a6e94dd29816802,0xd006021280200080,0x6c0080080c0970a4] := by decide +kernel
theorem a4 : Q 32 [0x1aeb28,0x99c4be25721ea434,0x1ea6cade795bcf2c,0xa439659487cca6b7,0x9c872f2ab94e6434,0x190d06049e291c80,0xa81581244404c4b2,0xa8c4a25d294c48e2,0x51285656d78184b2,0x5e5561512e29ce60,0x8880dee772005408,0xfc0c189408de08be,0x12026250a8025128,0xec49402259440e3b,0x318ec38f04b09e55,0x6037391df20372ee,0xc760c71d9a001138,0xc18940ac087c410b,0xc1078098944a2512,0x8128ec49406c7653,0x12c9795589651038,0xec563b0dfc12501b,0x97763b05f8ecddb1,0x4f0ac7703773bce0,0xffba1f7d8e0714dd,0x1dbb9d29e95d21ee,0x476631d8af72530d,0xbba3b7791dca3b34,0x77bb74865341ba53,0x74a6533649cc0f7c,0xe6079c7703d03bf8,0x3af299cc967339c3,0xbdccdcc94761cf1d,0xcbb929a0c761c71d,0x86ff72530dbe1d8e,0xcd1deef73b9e4de4,0x35fc98c34e2b0cf8,0x65ca618f0c385ff1,0xe547cceca6177298,0x5bf929f216731857,0xc565341aaca61270,0x2f80bca68329829e,0x482c15c9b629c0ab,0xeb6630182c8ecc53,0x92e21c460b056eb3,0x8a7b905473929853,0xc772f3ad9bb7486e,0x94f5a5341e29f3bb] := by decide +kernel
theorem a5 : Q 40 [0x25148a65318,0xa6518b8a714e6200,0xa40ae51581273061,0xe28c1c5229030948,0x98a4538b7318252,0x27b1d88e40940ac,0x4a05fe04905ee026,0x2595b5e0612c9796,0xf380d8944b819c89,0x44b28bbf14e72037,0x29b049406f5bb902,0xe7183002a05be049,0x110131289714c4b2,0x5e5062595b5e0612,0x502ca68544b8a739,0x8222037b9dc80150,0x2b0014c0b5e68480,0x98042a2595d12500,0x8544a25567625945,0x9eeb38a7042406e1,0x4c4b09e5560372ee,0xdd21ba5302c71830,0x2a0560377e0afe2,0x20262594c6159676,0x3b298964bc8adc0b,0x2a8c06c2a2594762,0x4a050a8965158ec3,0x63b0bbc12c479e58,0xd8eca63b3714f62,0x9e158ec55eee153b,0xa53c29f298a5dd14,0x7ec7038a6e8ef4a5,0x37487b91d86c762b,0x759dc94c2dee94d9,0x39ee4a628774772b,0xa531dca5313f8eda,0x63bddba4329a0dd2,0x9ba4329a0dd2994c,0xd1c8c1801502b024,0x888a40b2a8c2b2ce,0xc4a2592f28302caa,0x302caa30a81a529c,0x940b2cb9c2a25c0c,0xe608880ded77324e,0x60ae4db09de538a7,0x4df11e5573991d9,0x25e557399cba4e29,0xc9796d7e9b992ee6,0x4ae90dd29e29ba53] := by decide +kernel
theorem a6 : Q 48 [0x3f7947de,0x49cc24519f80989,0x42a2512818494021,0x512e29ce44a259cc,0x979213809d26c109,0x1bdcee4107f920b,0x8c182078c1e2980f,0x7c197901c7fe001f,0xbca3ef024832f06c,0xa6815816f8184133,0x83408fc0af0ae079,0xe0868dde06fe3400,0xa81581efc09e0e1c,0x6ff0906831854005,0x3128ec412f8042a0,0x43ee771589559d8e,0x4562b1d86c7619f8,0x27f0903b9a1c0f0,0xa63be61253346ee5,0xdd8eda63b344a306,0x1594c619df8315c2,0x98c1c45e9e3e7123,0xa4d002a05607bf02,0x783778883418c2a0,0x377c55e2095c0a30,0x6abadc349e066381,0x865e088889e0dccf,0x306bc0cd920b057,0x261b794f5b3180c1,0x6476629c9710e230,0x582b759c53dc82a3,0x9c94c7af8778a725,0xd6cddba4374a7ad2,0x9a0e14e5360f3f91,0xe3cc1c31f26382b0,0xf78ac77e3b71d7e0,0xf0e9c73e39786e26,0xc838f863e4c70563,0x871bf8ddf0dbca78,0x66f0de65bf058daf,0xc2bfc2a79b58688b,0xcc621715e06077c3,0x1e187c1370379a03,0xfdded422e0cfc6c9,0x6298e0ae4da0c3,0xc5183c31c01c8ecc,0x27788e29c1b3c01c,0x15ba63c17f835f15,0x8af4d6c01be29cd1,0x8d5c69ee843dd057,0xe29ba3474512467e,0x32f7b3928da33717,0xba24a228f46d41a2,0x69220f0fb875c65e,0x6bd9ed097da692ec,0x7193b99ed418c7cd] := by decide +kernel
theorem a7 : Q 56 [0x151,0x2800908cc0000908,0xba2120100115c22e,0xe06cb2d04c1090c9,0x2ec784da830c9273,0x84ba4305301502b0,0x14c119e68480980,0x42a03a11928042a2,0x512b27312ab1af75,0x9c539c89608480db,0xa5312c9795586653,0x5d21ba531c8a400a,0x81581244404c0b2a,0x8c2b2cec4a2592f2,0x8302caa3028540c2,0x4a050a8970339822,0x2037b5dc802502b0,0x4a08bf3422b8098,0x44a00944ae89280,0xd8944aeb38a73912,0xc12501b74a6e94c0,0x6e539ba4374a600e,0x452150e870248880,0x98944a050a818494,0xa2512c979418544,0xb819cc11101bdaee,0x76cae6938ee06e94,0xf62ee227bbb2b957,0x476e94f72e94f3b8,0x76a8ee574a6c9cf7,0x2acedd2192e94f72,0xe8ec763b74865341,0xba537486e94c5348,0x540ac092220d02f2,0xa30a818a626a05e4,0xd0acb3b1cf244705,0x310bf9487f0a7398,0x894d062594d0a815,0xe067304446ef6bb9,0x6394c615c1c43c4,0xa3078a6307086ef4,0xf217816934534854,0xac09071f1106814,0x2a06135028540af0,0x3035f04446ef6b8d] := by decide +kernel
theorem a8 : Q 64 [0xa81582478a4,0x9212026050a8944,0xa061250089653189,0x559d8544b819cc97,0x9243866539c10901,0xbd6ee40950540025,0x297409a34010100,0x30490012010212ab,0x40109aa00ec014c0,0x14c0a5d021202a,0x403600010000ac,0x743bba008400ba0,0x6ec80000ec248000,0x24039dc254029841,0xb09543b80084a90a,0x604b3084a01b11a6,0x8320b1d801502b02,0x629c2462010a800a,0x625744218042a1ce,0xe2556763929ba1dd,0x6714e14c4b042438,0x1e14dd29c24a6830,0x5394d7486e94c532,0x91fc522994c615a7,0x862514ca7923b816,0x97d801502b024888,0x640a15030948142a,0x29c0cc6088809ed7,0x63b14c6c53c1a4e0,0x674a7053a11be6c7,0x2c53c3bce94e6774,0xdca5a6d13d1f2062,0x154c44fd1d65edae,0xdaedae0859204ac1,0x241009218e00182d,0xd1057a4104d1cc01,0xf10998a624aebb1d] := by decide +kernel
theorem a9 : Q 72 [0x42,0xc90256092082431c,0x311dc20ae49813,0xe213314c49608268,0xf69800a894121102,0x4001211030848041,0x27c220680d941209,0x84da830c92738212,0x1925d8f09d68e405,0x40ac72095e049090,0x13028540c0072500,0x89455189558eb854,0x4b819c8944b8a625,0x92f2ab0cca6c1090,0x1bd6ee47229002a0,0x560491101302caa3,0xacb3b128964bca0,0xc0b2a8c0a1503092,0x8142a25c0ce60888,0xded77200940ac4a,0x94e049093e02605,0x128944a0612501b1,0x289703391289714e,0x7203729ce09280de,0xb77200e452150e8f,0x24888098944a050,0xa8184940a2512c97,0x9418544b819cc111,0x1bdaee648ac693c,0xe6623b81e8497d22,0xb159cce70ef73349,0xc8aa39cab3b1daa3,0xb975a8e29ce75a53,0x41ce70ec763bd6ee,0x400a815800a63073,0x42404c0215004a25,0x7449402151289559,0xd8965747bace29c1,0x2c2406e14c4b09e5,0x560372eedd21ba53] := by decide +kernel
theorem a10 : Q 80 [0x2c30,0x9261861a6da69300,0x13a1335b041817a,0xdd09dadd09dad922,0xb1a4f2623b81e94e,0x9158ace661dee669,0x391547151daa3b97,0x720cee0bad474dc9,0x4c1df35b39d0763b,0xd6ee40950540940a,0x40c04d1a00808010,0x2480082142550500,0x1354010a40390072,0x5206021202a0040,0x360001002b01d1e0,0x6800809740d0a400,0x2a056049cc245205,0xa8e44a0612d0089,0x559d8e7974785439,0xdf033905312c29ce,0x6125341896536084,0x8703eb772299498e,0x2914ca630ad3c312,0x8a653c92fc0b4bec,0xa8158124443205,0xa8184a40a1514e0,0x663044404f6bb140,0x761240001041b,0x954039dc2540e50,0xec000a604a234d06,0x4084a9042500d82c,0x7727224e60693c9c,0xc1481212dc4a629c,0xc93983b9a092a524,0x822162153d1d0849,0x7d26d4445d65c88c] := by decide +kernel
theorem a11 : Q 88 [0x30,0x600944d0000012ba,0x24a00744240600ee,0x59440e24a23a0372,0xba53764e449cc02b,0x800d242444640668,0x24a94092c8456022,0xfc1b488c5a4c3476,0x9b022be1a419dd6,0xedb5b24060ae4776,0x94e21ca60b01936d,0xccd6c960b39759c5,0x3dc82a382edb9940,0x1f35b25d1d21ba53,0xd6eb7955a0004900,0x104a81ca48240012,0x84a01b0091e1052,0x1502b000921202,0x6050a89401849402,0x50a8544b819c844,0x6965007892866084,0x80deb7720002b000,0x9212026009401849,0x40202a04ba005503,0x4b2921c494330424,0x33add6c9c893981a,0x4f272009a592135c,0x4a629cc907734125,0x4a481442a7a3a095,0x9899f36a1d65c88c] := by decide +kernel
theorem a12 : Q 96 [0x1c8025005600,0x18084a0080a80100,0xda4120154121894e,0x26a8291000008008,0xc49f080d1024204,0x8800540ac0a40921,0x2026050a89401849,0x402251676150a897,0x339034a53007892,0x866539c10901bd6e,0xe42552480c1a4000,0x8fc45220,0xe8082a00ac002010,0x9402682a00403690,0x4920900237082902,0x150212804824150,0x3900090425009a48,0x240089c20a400040,0x842400250ee004,0x3e104037b0048400,0x4060212844c00,0xea00083c208367c6] := by decide +kernel
theorem a13 : Q 104 [0x2410,0x98a084df8205209d,0xe082096c134d2132,0x68c0015015000904,0xd1a0130001581094,0x80492090026f0829,0xb4000602128020,0x2a10340080026708,0x2100083210025002,0x400025f082904250,0x643a000040212802,0x41009002570820,0x8c105400802020a,0x802b0000e7f90425,0xd841048640093c,0x20a41c80a8158004,0x9090130285400309,0x28040a150a897030,0x5034b2891c494330,0x42406f5bad1c80a8,0x1580049090130285,0x40030928040a150a,0x8970301034b2891c,0x49433042406f5bb9] := by decide +kernel
theorem a14 : Q 112 [0x4a0095054003,0x134680202020490,0x48255048625789aa,0xa4002a056001242,0x404c0a1512803092,0x8040a150a8970305,0x34b2803c4943304,0x2406f5bad0105406,0x9380040212804c20,0x248049209002d70,0x829000a869380049,0x542a0012e12501,0x50a8544b810ac240,0x6069651678928821,0x235b820056060c42,0x50082a0720002590,0x42500da412480693,0xa400b1c21115b000,0xac0024848040540,0x30928040025d002,0xa81a59456e24a198,0x2121984eb64e449c,0xa0ac006923e1c446,0x45268128125904ac,0x467836911800540,0xac0024848a40a150,0xd28928040a150a,0x8970305034b2803c,0x49433042406f5bad] := by decide +kernel
theorem a15 : Q 120 [0x2a0560012,0x42404c0a15000c24,0xa01028542a25c0c1,0x40d2ca3171250cc9,0x901bd6eb4000000,0x91a0012a04a90090,0x10006880030f082,0xe671124aaa92552,0x4924925024924037,0x2a4955460e824a02,0x42039004a00ac003,0x109401000540403,0x68049209002ff082,0x9020000262820000,0x11d1004017b84102,0x440000a815812444,0x4c00c8940c24a03,0x6251281849406c32,0x15ccc14172ca2ef1,0x2500ee76a1004e70,0x2128041503900090,0x42500980aa080212,0x19002e7082900e42,0x54055248240004e7,0x6020000b7c4] := by decide +kernel
theorem a16 : Q 128 [0x1ece001a4240200,0x6e44240200053d,0x500aa06e6523b89,0x68660848675bad00,0x201002a0a8006026,0x8d00420a884df412,0x1900367082900e40,0x6021202a100d80,0x10006800d7c20a41,0x70426082080474,0x917f906af04106d,0x30015117f0009212,0x1cce050a800612d0,0x8142a150d27c0c1,0x40da3d18d3c4b433,0x424381f5bad4924,0x924a04924832aa4a,0xa492a1924e692555,0x19fa092829080277,0x8000c00540080034,0x65e1041cce2002,0x9128004800006109,0x800681ccf28189,0x2464e212198213ad] := by decide +kernel
theorem a17 : Q 136 [0x2552492515152,0x4924a2a925524850,0x139524aaa3ef5124,0x16400540ac002484,0x8098142a00184940,0x20512ab3b0a89703,0x5034a53263892f2,0x830cc10901bd6eb4,0xa8158940124240,0x4c0a151280309280,0x40a2556761512e06,0x720694a600f125e5,0x6198212037addc8,0x3d9c0024848098,0x250061250080a81,0x2e801540d294c97e,0x24a19821219d6eb4,0x25001226848040,0x45d1090080090,0x4bb844e500164923,0xe71090cc1090c92e,0xc784bb6a01a4e212,0x8201240248254240,0xf7c208399f69203,0x5723bb4c4394c16,0x326da6b64b0582b,0xace29e064a2cef4d,0xcca47f9ad84e8e90,0xdd29eb7955eb6480,0xc15c8eedccc4394c,0x160326db99ad92c1,0x672eb38a781928b3,0xbdb732803e6b64ba,0x3a4374a7ade557ad] := by decide +kernel
theorem a18 : Q 144 [0x150e,0x8f0248880980050a,0x8184940a250a81a5,0x949fe24a050a8970,0x3058222037b5da80,0x143a1c0d26a026,0x540a0491101b12,0x8544b293dc612502,0x8542b819cc11100e,0xd7720018084ef015,0x81a000800340083,0xe1052000c6056001,0x242778340a390008,0x5fe12d128142a150,0x2bc0c140dc94c82e,0x25a198212377add6,0xa0000920024900e7,0x70950394800081e1,0x84a8042500dbae8,0x42c09582082011d0,0x20ae4203c104104d,0x1ed3001512800480,0x610900800680d,0x940c4923ff1090cc,0x1090c92ec784eb40,0x31a090c800824a21,0x1540260040074781,0x4743a000fdc20a4] := by decide +kernel
theorem a19 : Q 152 [0x14504a,0x1e08a880c262822e,0xa28213d6944134d5,0x58cc01e635588d06,0x6b481490290a9449,0x249251340d0684d8,0x158a588c7c49a492,0x40808a48142a5120,0x5529408140844221,0x12d8f25360873193,0x4b244769ad24a268,0x142a4024826854a2,0x4827004d02819a84,0x4234d9467298e528,0x3ca23e4d61502b00,0x249481caaa30a8,0x142a1512e042b290,0x180061311c81b929,0x911c4c44106c7000,0x54401c092220260,0x544a0411101b013,0xa8184940a02615c,0x1382c32ca43f1250,0xee76a1054003000,0x482090043708210,0x1ece0012424020,0x2a001849402000e7,0x7d002a81b47a3217,0x89286608486613ad] := by decide +kernel
theorem a20 : Q 160 [0x3ae82d960b,0xb5d2a382da6e82da,0x6e94fc1653774b60,0xb74176bba82dd298,0x2da6e820b69ba08e,0xf91d94bc16d31d82,0xda63b7278ecd74a6,0xb69b4cd05b4c867,0x305b4c16c90ce6eb,0xa0b6582da6e82c97,0x4a4e0bb5d2d82c86,0xe947c16e82dd2982,0xda6ea20b69ba882c,0x86eea0b698ec16d3,0x1dfac766ba530590,0xc765170592c9cc16,0xd305b4d93982da6d,0x339a40a4814854a2,0x492492481a0d0330,0x2b14b02389301100,0x60222848c0082080,0x50d86c19c15c11e3,0x5c350a8540a91a05,0xa1142a492050092,0x512500489a89a88c,0xf066345aafa9ad24,0x2a91a49008542a49,0x44814139aa09a054,0x1377cd94672d25e,0x5743ca23e4d60018,0x3000921201000030,0x928040025d158480,0xc0d2ca5071250cba,0x21219d6e65245249,0x281349248a1e81a0,0xd03302b09302394b] := by decide +kernel
theorem a21 : Q 168 [0x21,0x9be6b248eec0c333,0xe4652eb4e6bb921a,0xe0baa8f724341c1,0x7551cb6ddb7305dc,0xc15d1dee64bb992e,0x5d05d46038cbfb5,0xd9d32bbb8c9ee838,0xc8eea3b11d98ff6a,0xe94c8683c2eaa374,0xa64341e17551bb9d,0x2db4dd29e15d29e1,0x5d1d977dd298efd6,0x3b3772e82e825351,0xba894cd741d75e4c,0x6ed331790f531390,0xd07a9b6b79f92194,0xc86e9fd546d32eb9,0xf9f590d07c987c8,0x6d33990d06d339ea,0xa351bae82e060b74,0xc2e0b69bba82d974,0xc1e0b25d2d8edd05,0xba0b21ba5305b4dd,0x416d37411d971da,0x63b358efd63b3476,0x55705b20b0db4dc9,0xe0b25a6682c360b6,0x4867305b4ed5582c,0x921aac16d3b5563b,0x303d31f567397fc7,0x7031d97dd9ce3b35,0xb39cbdf0af2f3c26,0x8ef51dea3b1d8ec7,0x65df1d9ac761b1d9,0x75c761b1d9ac8683,0x1d86ca5feb1d9a5c,0xf34761bd5463b2e3,0xb4c766b1dfac7668,0xeca9e3b358ec363b,0x34761b926b0b7f20,0xee07b985b7c5af94,0xcd66b261dee64bb9,0x928eda63b297ee4a,0x668ec77b921a0f73,0x25b557b91db93c76,0x6c976d8770374a78,0xb4ee967f62e90f16,0x5f67476e94f72e94,0xf72e90f6a3b1dba5,0x364e7b9dc82a374a,0x63b7278ecddcba43,0x1d963f73cfac0603,0x1961e3ee57f01be,0xe52bb94cadfa80ca,0xce03e5f2cabe0351,0xa32ebcebcb0194f9,0x669a0351ebcb4195,0x5ca9faf2e555ea53] := by decide +kernel
theorem a22 : Q 176 [0x2492f7e416ee,0x661bbf9373e24134,0xfca6496ce73bb980,0xee6020b1dee64bb9,0x9282da6e94f32433,0x9c975e5e2486ab92,0xebcbcc82dc9e0b26,0x4b0ebfaa0e6acb69,0xbacbff8d64341cf5,0x96ffd78eae74f3a3,0xc3757dc925efcb2d,0xd78d70dbf8d2f0d9,0x3195f1ae469f18de,0x1b0381e35cf5e361,0x5df1ad96e4f659b2,0x20eeba0b65ba72f6,0x982d974daed33678,0x2c9099a3dd2d82dd,0x5ba0b21ba5305b4,0xdd0416d3741058ec,0xbee0b698ef905b4c,0x77eb1d9ae94c16c8,0x2d969b93c164b4cd,0x5b20b64868305b4,0xed5582c921a0c16d,0x3b557b5dabbcbacb,0xfee824341e14a8ee,0x4f75139f9cdf0bab,0xef675d6e9cbda6e8,0x38d8eea38d773b8c,0x9ee9af0ae98bf0ae,0x985d9cee9ae07eb8,0x19b8adee82e82ea2,0xe8335d507359cc2d,0xfbad3c547da90ce4,0xf26b398eb4f6d486,0x83dac01ebcb936da,0xc01ed600dd673ed6,0x16df1b007b574a7e,0xe9b11019c7f966b0,0x1b89ce2e6b387fac,0xe0e6b37fb93f533b,0x9ac060337b9bbcdc,0xe6df36b9b3cd8fa9,0x9dc07cb44ccfa991,0xf531380cc1e5ef2d,0x380cace52747621e,0x702c26eba4b2e47,0xdaed4174becebae9,0xf22e90f22e90f6a,0xb857ba43deb74b3,0xfb574878d7ee920b,0x72782edd6ba43059,0xadf6ba9abd144d4e,0x49a7cd2e49a3d1b5,0xc8fa99ded4494486,0x8da8344d24bce432,0xd7daab34399fed29,0xbda832620fa9a677] := by decide +kernel
theorem a23 : Q 184 [0x10a2,0xbed0a826a4692485,0x568924ae15289ac,0xcbc9135135119e0c,0xc68e4ca8ee4f4924,0x8505dc5b49248574,0x149375d029d85d45,0xd24d253613f31922,0x325dded3727ec5b5,0xa0ea310b9d05674,0x3a8cce96f3a04c36,0x78eefa3a6ba6ba9b,0x9b98ddd5bbab74a,0x7e9251340a152012,0x41342a5124138026,0x8140cd4230a34d94,0x67298e53bfca23e4,0xd6921548d24dd750,0xecd0a8549209c213,0x4826a18614ddf365,0x19cbab94572e4ca5,0xfeb4924a26814ee4,0x9248574269209c30,0xba8ba69b2d99e531,0xca2396c8ed3727e4,0x19709ddf2021843a,0x8c28270ba0a1084e,0x186174034d1d8cc7,0x676f1d849c77ab1d,0xeac76e4f9ccd5d69,0xcd76a4341c175713,0xed48676782eafb9a,0xeb23bb03007a9bdf,0x2243353c01c9b6d6,0xbb582ba607dacf5,0xe3600f02e82ea301] := by decide +kernel
theorem a24 : Q 192 [0x1c9fdf93f79f,0x9cfbe533eb9f3cf8,0xe7bfc4de79299edc,0xa66be4a683e5467a,0xf3d394cd673e79e5,0xa8ca676f3cf9a797,0x88394cd358088030,0x1114246004104843,0x61b0670570478d70,0xd42a1502a4681428,0x4400d21502902800,0xc249449403226a26,0xa2330ab98d16abea,0x6b0004000b420221,0x210d8339ab82b993,0x1d9ae1a921548d24,0x8042a1524a240a09,0xcd4528153502134d,0xe467c9e3f90a79a2,0x3e4d69249d492492,0x490290a90286daa0,0x1c2e0660c60f0e35,0x63560b727a45b490,0x2948d22da4e84d24,0x924924a269200d06,0x84d8158d58d5b2dc,0x9e92490202292050,0xa9448154a5020502,0x1108844b63c94d85,0x1cc64bbbc911da6b] := by decide +kernel
theorem a25 : Q 200 [0x290,0x21bc0850cf0217e,0x942b802812186109,0xc30ca4486934de46,0x7c9af90b79a23e5f,0x9e932e1084f4a430,0xc3084e184430c301,0xa68ec663b4038ec2,0xce3b118ecd1dfad2,0x4921502851924902,0x85752482f40aa618,0x43a0845d44934919,0x873cc6488c935a66,0xb0cb854284702150,0xc30c21386184d347,0x6331deac767ff1d8,0x57c77931dfad265c,0x2107e94321854282,0x70c30c30c069a3b1,0x98ecf5e3b0e38ec4,0x63b3477eb0cb4a14,0x1b809430a14a8427,0xca618520bd430c3,0x9a68ec663bd58ec,0xf4e3b0df8ef263bf,0x58000a442cb8104e,0x12194886186190,0xc6e37cb61f935f21,0xb78d88f96afc9398,0x81f907703d102f90,0x1f299cce64c3bdcc,0xdcc94768071d9ffc,0x763bdc94e4bcaaf0,0xec7668ee20fb9e4d] := by decide +kernel
theorem a26 : Q 208 [0x14885,0x9600a10412121b0d,0x833881f81a78188e,0x7ad48c5697a1502a,0x4692052502494437,0xa4a009a0e6b41cdc,0x58cc3de2b68388cb,0x7feb0290852848e1,0x6589484294024824,0x24361b0670fdf03c,0xf0311cf5a48df851,0x3f0a25d290c2a14d,0xd785021530c22176,0x1908099a68ec663b,0x3f38ec33e3b118ec,0xd1dfac04054cb918,0x65c65a48df8511e9,0x339d0cecb42a65b2,0xf40cd34dc58ce067,0xdf81865e079381fa,0xc0a4000302460522,0x1658000604220016,0xd9880eef0d86c19c,0x3ebc0c79a2385b74,0x8d709a33d25427c3,0x4918e1345fa45ba2,0xbd2453a5426904d2,0x27d12e88f4aa4821,0xfd09e84741fa0de3,0x71b8dc6db0ed8740,0xb9f3c3be1878d88d,0x10e12673a1fd422a,0x2c30a1dc4329090,0x2e185428270c3a13,0x4d1deac76331d9ed,0xc761771dc37c77eb] := by decide +kernel
theorem a27 : Q 216 [0x9358eb2f490,0x9132c40b1b8dc33,0xc2b8188f1af243e4,0x8cbd86456173a24c,0x996cbc13a6ba6ba3,0x38198ddc9ba6b752,0xe00603697814520,0xa1f8182cd400c001,0x8a462dc9a8024832,0x47e0413cda9ba9ba,0x8cc3fe633447a9ad,0x96cb860da185430a,0x45e18610a1074329,0x191502669a3b198e,0xcc63b118ecd1d9ac,0x768f78cb861091f9,0x218615a186148bc3,0x8469a3b198ef563,0xb158ef263b358ed1,0xdfaebca43da69072,0x1ea4347fead2fb79,0x2194c87a90d07aa8,0xd1ee8ef21f2d5f41,0x94cd3990da6d355d,0xa7321a0d0680a80a,0x522102520049045,0x3a412121b0d83387,0xf781af34473d6925,0x4a402a0342a1524a,0x240aa50285088540,0x7c34a01916c7a233,0x451cfc98d111ea6b] := by decide +kernel
theorem a28 : Q 224 [0x249,0x974952948d26eba8,0x5242a4924a2481a0,0xd0331ab02b193819,0xad24a4690d9a59d2,0x49209c2a14dd7413,0x50c2216ef9b8b19b,0x77c4621f15b77ec6,0x5f73580218400168,0x4445009801051b1f,0x673570573263b35,0xc4c7ece14c3a1080,0xef6a47b3852feb66,0x92ee92de260e03bd,0xc3b3852cf0c203c1,0xd29f366927c83767,0x39ace7371633673e,0xac42e2b673e4d9ce,0x5ef4cef4924fdf48,0x3c1d2a13e1a41309,0xa57d4292a134942a,0x141386180f9b2c7b,0xe519cb1ef94565df,0x35c312af0a53c251,0xe149fc90a8728427,0xed5421385d86148,0x2842669a3b198ef5,0x63b158ef263b358e,0xd26f1d708d9c90c2,0x9421386186148285,0x79a3b198ef563b15,0x8ef263b358ed25e9,0x25134904d0493a48,0x269209c2a1413852,0x2f0884d365a3bca2,0x39440f2b43cb8e6b] := by decide +kernel
theorem a29 : Q 232 [0x1205,0x24a26ea492492499,0x680068340cc08fc0,0x8c1b0335a4944c28,0x9a4921508924ae4c,0xb658c8b55d135197,0xfe0dd6e8b43cc2f0,0x7f42a15028a1e814,0x28450a9205205009,0x2512500489a89a88,0xcc46e6345aafa9af,0x64d3a8528a279021,0xb9d76674b633b26,0x493e41fe980ae9ae,0x9ae8cc45e637446e,0x9ae983d249242a4a,0x1485482692482621,0x8920d8f0d97099f1,0xab02b1931d9ad215,0x215209a4826a1492,0x42a496f494490341,0xa066356056326607,0x35a42a42a4280034,0x2a1524a240aa5028,0x508801a50048b63d,0x119a2eef11398d11,0x1ea6b52315f68575,0xeaa46924a4685ed2,0x49fbe9574a26996c,0xb09a0e6b41cdc58c,0xf062b683e4cbfe6b] := by decide +kernel
theorem a30 : Q 240 [0x34d644abe5851915,0x85d9d8264ffc5b21,0x9f241615d35d35d1,0x98abcc6ee4dd35ba,0x9c7003028086fd05,0x28018a462dc8030,0x3024c94f813cf30,0xf587fea6ea33153,0xcebe1ff177d537e0,0x603697814522478,0x182cd400c00c0600,0x6290a07c5b89ff9a,0x80181241928f0217,0xe6d4dd4dd46629f3,0x19a23d4d60369780,0xe94fb96d3dfa80d1,0xa75c750196d27fad,0x2857d4b7fbfda0de,0x2e29731fec468335,0xa485523492013ce8,0x542a4525020504e6,0xa294a6a04269bc8c,0xf94eff22873447c9,0xac51414eb822a203,0x98a08ba8a1309eb,0x4ea09a6aac6627f3,0x1aac468335ea83d7,0x94e7b4d38e43d537,0xe434dbb91d35fab4,0xbede4865321eaa34,0x190d06e9f69a4dc8,0x7cbf3ca66ebcb21b,0x4ce6d334e66da732,0x1aad5690a90a900d,0x2512492492501a0d,0x18b18b02b02391a7] := by decide +kernel
theorem a31 : Q 248 [0x10a8540a91,0xa050a1142a152481,0x4000d24958928024,0x4d44d44662d731a2,0xd57d4d6921548d24,0x8042a15329209c48,0x14139aa09a054d40,0x469b2a6e5c5ca2cf,0x9447c9ad215251ba,0x4a8aa2f1144e8542,0xa0552814a8bc308c,0x1a4964933bf221c,0x21516c7a2eef4466,0x2c731a2d5732f9ad,0x215215215249fbf9,0x24a374924943ea24,0x92068346ac0cc0ac,0x437ccae6b4aabc34,0x955524fdf0954aaa,0xa2f49240289a8928,0xa339c070df019a03,0x7d780df2eddf75b9,0x93eb1f26210b262a,0x148256451389b099,0x42e240189a3c1d0f,0xf31b8ddabc3315f9,0x8f4dbf191d24943e,0x8142a5130a174854,0x1342a50a4826134a,0xfc30a1dd028262f0,0xe1d6101841334d94,0x67298e5507ca2331,0xf9ae4d63a957ca21,0xbe6d5491c9001140,0xea0890513af8dc6e,0x19e159a23c6bc9cf] := by decide +kernel
theorem a32 : Q 256 [0x4826924814,0x85092492492492ba,0x341a0660c614be3,0x26e9ad555554553b,0x80c06aaa1309eaa8,0x4c27aaba96cd3796,0x33e588c5de63419a,0xf541eb2a9bd4cea5,0xf21ea4352bd2fb96,0x56f3c1be594872a0,0xf941ba7e59487cf2,0x69cc872f2ab399b2,0x9cc868321a0d2152,0x523a4280a3f42a15,0x2a940a142200681,0x4944940122d8f454,0x9e8a6c5ce6345aae,0x66f35a54a42a42a4,0xa24948e924a24a03,0x41a31613605be047,0xd605210a0528248,0x51f803098080300,0x50d86cc5c4dc6d7,0xe11c333a05249240,0x2510294090b0044c,0x1bc99d3cadaf260d,0xe488ed35a40a4920,0x5291e49249241034,0x1a1360560460dc6b] := by decide +kernel
theorem a33 : Q 264 [0x6848c00,0x18d7b100600567a0,0x158e92003ac40a1b,0xd86c19c15bac470,0xdbfb2afd2add2885,0xd9d75cca8fcec9b6,0x78227f40e9ae9aea,0x6c70e637446e9ae9,0xb5f2abf2a9dd6ee5,0x4f82ee773bb174b7,0x9d852cee96e17614,0x4bbae96ddd5dfdfe,0xda69b1bf98da6236,0x9feda66cf4055050,0x5ee401c9152e996,0xa2154d32a3e61222,0x3f1b8dc6e198ddcc,0x7b278d8e00600d00,0x340248031a18150,0xf36b0ffd7f7ad97c,0x6df3af29b55f553f,0xa48a4a2490a92492,0x494ef00341a06605,0x614de0470d68515a,0x5e85413450f40a16,0x6a85428a90292000,0x692512500489a89a,0x88cc5fe634447a9a,0xd2493a9249249215,0x205215dc80068198,0x318533811834166b] := by decide +kernel
theorem a34 : Q 272 [0x158e0100355bb2e,0x220590c10c297,0xf80274a2fe106116,0x6a02603e1c84d379,0x19f263e560e688f9,0x3580031af602bfd0,0xaf7480758814361,0xb0d83382b7588e1c,0x3f62da854c2e75d9,0x9d2d8cec9b67822d,0xf40e9ae9aea6c77e,0x637446e9ae9c1d24,0x9215028519249028,0x5752497740aa5d84,0x3a0845d4493494d8,0xedcc6488c935a66b,0x800605ee4577a65a,0x9859a654fcc24457,0xe371b8dc331d798f,0x64f1bfc00c06d2f0,0x2918b6200f500060,0x30068049006325be,0x453cdafef5fdeaf,0x171c798ff623d4de,0xe02b9d0490003b84,0x2d220ac36453e0,0xce18e2b7dd11c377,0x856b800177000533,0x4a43b0c01374b7a6,0xa0271dfdfef978bf,0x263e7f7fb11f26e7] := by decide +kernel
theorem a35 : Q 280 [0x124a4610a,0x854908a8f4925724,0x2ac8df1916aba26a,0x32ff1efbadd1b19c,0xbe0fe92410292052,0x4ea4927610810e93,0x3e726aff0273192f,0xaf24d699ac0d401a,0x2041050d8edf83,0x382b823c6b8b1749,0xa8a1e814900a874,0x342a4944814139a,0x8a529a8109a6f233,0xe563fc8f5cd11f26,0xb4512562e4a36eaa,0x7f41da727723da89,0x2890d1b5068a8c94,0xc790f9299a8f2ed6,0x9da6927321a0d062,0x90affc5b8aef0006,0x15ae32abe401ea04,0x88c018db3811af36,0xa6ea6ead971e798c,0xd11ea71f0180da5e,0xae7567aafd52fa80,0xd1a75c5e1fa80d34,0xe987d69467ea5b34,0xd41b65c78e633446,0x83358148015ef0b2,0xc00052154e200366,0x8231f4882b0d86c1,0x9c31c5879a238717] := by decide +kernel
theorem a36 : Q 288 [0x1259fa4a24,0x92012492812082cd,0xc1a229e06607ee16,0x5e0470d699494481,0x490092512405a153,0x64f95dbf4d95e995,0xd2d5797bc3bd0292,0x88142a4928928120,0x26112edf26aef28,0xfbc976f9223e4d69,0x29252375249275a,0x492400341a136056,0x460d659ad249429,0x24926ebba9248140,0x3426c3bbc0ac08c,0x1a3b35a485450f40,0xa48042a1524a240a,0x9cd55281500469b,0xc8cf9777f22b3447,0xc9ad249940a15201,0x240a15289206040a,0x1422006112d8f246,0x7298c95939223e4d,0x690a948d215242ac,0x9249941249240d06,0x8340cc0ac64dd66b] := by decide +kernel
theorem a37 : Q 296 [0x4a24854a2481a,0xd06819815811c35,0xa40a4a46ea492492,0x49040d0684d81581,0x1835966b49248540,0xa14649240a15d493,0x75d02a976108b611,0x40926929b20798c9,0x11926b4cd692dfd4,0x492ddd252375a492,0x40d068340cc0ac64,0xdd66b9358ebad489,0xc800884482c6e370,0xcf0ad9623c6bcb6f,0x496ce92496be9252,0x2692068341a06605,0x60473d690a928924,0x814a24925ab800d0,0x686cb85a781586ab,0xc757a42a42a4b474,0x94490a9289248034,0x1a0d03302b02386b] := by decide +kernel
theorem a38 : Q 304 [0x209a4968e8142a,0x405290a826854a24,0x8270528142cd400c,0x234d9467298e55e7,0xca23e4d692413568,0x4f449242a0988969,0xb6d600c86d8f95b0,0xf29ae531cabc7218,0x8d55555426b37d40,0x6aaa284c06030984,0xf501eb8c6e37cb6c,0x3f2cd642731a0c46,0xa49024e61228cf,0xc0048440c2120103,0x4928a6824232d92f,0x2bc7821219dcb2bb,0xf0ca2892b2f95bb7,0xc946d56ffeed1ffc,0x2e544944a68daab4,0x5464ca53e7936576,0x9e1ed55927329a0d,0x76ebaf24e690a944,0x924924944924974f,0x10341a316173e056,0x471d5e814b779aa,0x5afa499052012497,0x2f12500469a69ab8,0xf4d907c56688cebe,0x6b14559fae1c1175,0x1a34822bc3f5018,0x2997d6944b669a83,0x4d905cc6688d066b] := by decide +kernel
theorem a39 : Q 312 [0x1b6,0x65bae90f6d53aca7,0x4100b25605d05bb9,0x61b3b9d4ea75dcec,0xe079d75209d7519,0xaea8380ce644dd67,0x3b521a0e00c17de,0xd499359cc75a7b6a,0x4341c01ed66b26db,0x5803dac759cfb580,0x3d007b588bb36ba8,0x4804009804b2e47,0x8c676a0000908ba,0x212010010c22ee84,0x85f3cb413017090c,0xc26d5580517ded75,0xccb1d8ee14ce710e,0xc3b1d8ec76876876,0xe90c77b51dba4343,0xb0d8ec766ac08ec1,0x63b1d8ec763b1d8e,0xc769043b1dca8545,0xf49329201522b4b,0xd0a814139aaa5020,0xa4a24a5a0234de57,0xbfca6f92239a23e4,0xd6aaaaaa2ad5c068,0xaaa8a1301aa1356d,0x56db99ad8fe5b55f,0x96f9721fbaddbcee,0xaf451787bc3c95a7,0x928dbadbab723dad,0xe74494486e9f46d4,0x1ba7c94cf90f9299,0xa8f2ed26d34e6692,0x7321a0c941a42a51,0x2492092412801a0d,0x330630bd702386b] := by decide +kernel
theorem a40 : Q 320 [0x4b5496492,0x492482901a0d0330,0x2b0230c07c6b428a,0xd2f42a09a287a050,0xb3542a4814900925,0x12500489a89a88cc,0x8be634447a9af5d6,0x5603b4f0643d486b,0xffa5f72cb2ca4397,0x941caa396521f283,0xe5567321cbcaae53,0x990d0769cd248548,0x1a150a92512055,0x2814284400d28024,0x5b1e88cd1a5f2634,0x447a9ad215254a42,0xa51242a492481a0d,0x3314b0e87023893,0x290006052252800,0x2111008401a11051,0xedf1edf06717ef08,0x9ef6f11cb07edb0e,0xe06e94f62ee5fbba,0x4ec767476e94f72e,0x94f3a4e04763b74a,0x6c9cf72e94d9db50,0x5d29ee5d1d8ec91d,0x86dd2194d56eb253,0x39ba5329ec43c0b6,0x5e748736b9d21ad1,0x3ceafbd6076d1413,0x4cb2d34d34482d8d] := by decide +kernel
theorem a41 : Q 328 [0x2,0x485450f40a48042a,0x1524a240a09cd552,0x94011a6f233e697c,0xba1cd11f26b14505,0x81e08a880c262822,0xea28213d6944134d,0x55c9fc8fe635588d,0x66b49289a050a90,0x9209a15289209c1,0x4a050b3500308d36,0x519ca639582f288f,0x935a42a42a42a4a2,0x4981e9289a492068,0x341a066056047251,0xe90292481485c924,0x92482881a0d03302,0xb023108fc6b428af,0xb42a09a1502859aa,0x150a2a4920006925,0x12500489a89a88cc,0x8ce634447a9ad242,0xa15248042a150a92,0x8902859aa1528024,0x4d44668c23e58d7a,0x223e4d690a90a90a,0x92892492481a0d14,0x5f115f02b02393c7] := by decide +kernel
theorem a42 : Q 336 [0x2,0x28aac02251130892,0xab00305f6eb38188,0x9202225011255600,0x6eb4f44422004400,0xe688808801bace78,0x59a84623aba0024,0xa0122bec2202620,0x3110012110308480,0x45a1103484861382,0x41309b5560145f70,0x17090cc4518cb1dc,0x23b4ce710c83b1d8,0xec768768772d1dcd,0x477ad43b0d8ec766,0xa808ec763b058ec7,0x63b1d8ec763b1dca,0x9040014920024233,0x14e12280002422e8,0x84804012845dd251,0x65a0982121984daa,0xb0c92737486c9cc3,0x29240a42e4924924,0x820683426c0ac08c,0x52f24d2052592492,0x490510341a066056,0x462978d69307d24,0x90a92892068341a0,0x66056047251e9029,0x2c9289241080d0ed,0xf03302b02314bc6b] := by decide +kernel
theorem a43 : Q 344 [0x240a492052,0x91e4924924820683,0x40cc0ac08c1b8d68,0x542a0548d028508a,0x1524902804928928,0x244d44d44678331,0xa2d57d4d6921548d,0x248042a1524a240a,0x9cd504d02a009bb,0xe6ca339693f2ba3e,0x511f26b481490290,0xa9449249251340d0,0x684d8158b588dfc5,0xda49240808a48142,0xa512055294081408,0x4422112d8f253648,0xf31936b244769ad2,0x4a268142a4024826,0x854a24827004d028,0x19a844234d946729,0x8e561bca23e4d725,0xb24b64d416cb9ad5,0x227330bd40649100,0x248a292083498d48,0x29232dd96e9aacca,0x74100b25405dce82,0xd619dd9d4ea773ae,0xc0e079d75d751482] := by decide +kernel
theorem a44 : Q 352 [0x242a42a42a4,0xa24924920683451b,0xc459c0ac08e4f3d2,0x4525124924924a00,0x68340cc0ac313c08,0xe1ad0a2b4bd0a826,0x8a1e8142cd50a920,0x5240249449401226,0xa26a23325398d111,0xea6bd759589ed3c1,0x90f521b11e97dcb2,0xcb290e5e5072a8e5,0x9487ca0f9559cc87,0x2f2ab94e6434190c,0xe69242a4000d0a85,0x4928902a940a1422,0x6940122d8f4466,0x8daf931a223d4d69,0xa92a52152892152,0x49240d068198b587,0x47811c5da4134854,0x826904d24924a149,0x242a49041efe1efe,0x66187e092e2c7ef,0x7f11c924e6623b81,0xe8c3fc4ca649cce7,0xef73313019c8aa3,0x9c8ec77b9064445c,0x539ceb4a6ab8cf27,0x3c3b1d923b0dee79] := by decide +kernel
theorem a45 : Q 360 [0x240a4a248249,0x2400343b7c0cc0ac,0x5ac08e1ad242a287,0xa052402150a92512,0x504e6aa94a008d3,0x7919f36be5d1e688,0xf9358a282c570454,0x4061314117514109,0xeb4a209a6aae50e4,0xc731aac468335a49,0x44d02854804904d0,0xa944904e0a502859,0xa8018469b28ce531,0xcac5f9447c9ad215,0x21521525124c5749,0x44d2490341a0d033,0x2b0239297481490,0x290a944924924944,0xd06819815884b81,0x1c35a1457da1504d,0xa8142cd50a85152,0x4900034928928024,0x4d44d44664af31a2,0x23d4d692150a9240,0x2150a8549448142c,0xd50a9401226a2334,0x612f2c75d111f26b] := by decide +kernel
theorem a46 : Q 368 [0x12465a8ca80acca,0x8080592a02b3a0b5,0x86756753a9dcebba,0x79275d63ba40e09,0x400048140142202,0x6203110000308480,0x4003484864381892,0x4e4e212014648486,0x613114632d423b50,0x88641da1d8ed0ed0,0xee5aa023bd6a808e,0xc766a808ec763b05,0x8ec763b1da43b1db,0x1bd20de090406baf,0x2c7f69b1dc8683d4,0xd5e43393ead2fb79,0x2194c8683d546434,0x1eaa369b1bc8683e,0x7d653375e590d06d,0x339b4cdb4e600149,0x2090881273091400,0x48440c2120112844,0xd24a28241309b55,0x61924e7042433ad6,0x4e6194814854a249,0x2492490341a13605,0x62d6047176902928,0x92492492881a0d03,0x302b16b02386b498,0xce92485494490341,0xa0d03302b0239297] := by decide +kernel
theorem a47 : Q 376 [0x2a000203000,0xc21201000d2120,0xd03124affc424330,0x4243309888088034,0x111002002287c361,0xb067057127847296,0x120f0009212026,0x61250080a812,0xe9090181a59586e2,0x4a19821219d6eb52,0x5240a4a249248a1,0xe0d068198158b581,0x1c5d80180da5e051,0x4891e060a000c523,0x16e401ea04900636,0xce064fcda9ba9ba8,0xcc99e633447a9abc,0x2891810b2e064f,0x8140a04865221061,0x9c30ca75909a6f2,0x33e592fc83bcd11f,0x3eb9249311dc0f4a,0x71329927330ef733,0x13019c8b0763bdc8,0x32222e9b929b25e6,0xb633ce83b24761bc,0x4eb7992d925aa020,0xb65cd6a80ccc8f50,0x19144008a28a4820,0x4a663fa493812080] := by decide +kernel
theorem a48 : Q 384 [0x2d00018084,0x8010080020cc4f10,0x29000a8028024000,0x308480400348483,0x40c492c4710900c1,0x90cc275a9029205,0x251249250a1e0d06,0x8198158b5811c5d8,0x8024001d100c,0x43500400804cf84,0x21ab249249251249,0x265c1a1363560561,0x2632797692523492,0x124928928928210,0x984d2be9bbe6ca33,0x94472cce549f2bb4,0x8149251249143c1a,0xd03302b0930238b,0xb92d923bb49ad900,0x913a24d0301e20a4] := by decide +kernel
theorem a49 : Q 392 [0x12042c00099213,0x88a4000610900800,0x69250081892549e2,0x1219821219d68652,0x4924a24a47068858,0x4d8273849811c5da,0x40a49289249143c1,0xa0d03302b1db0238,0xbb49291a4924a370,0x6877781981584981,0x1e5da4948d209249,0x20124a24a0c28aa2,0xf48bf9d1a33a2f97,0xc1badd178feaf274,0x9291a4924a1f0fd7,0x681989988c387e3,0xe8db8004cc003073,0x4240202a000e8928,0x400259666ee8480,0xc01dcb2a83c49433,0x42790cbb6bb6a48,0xa49289249143c1a0,0xd03302b0930239e3] := by decide +kernel
theorem a50 : Q 400 [0x4401a4002,0x981f0d86c72bc15,0xc49e11c5d88920a2,0x71faf0d926f92b89,0x3cfc791b70110068,0x22200010450f86c3,0x60ce0ae24f08e78d,0x21524944924929dc,0x1a0d03302302b093,0x8bb02d0001808480,0x150801008029bc20,0x8d52000240010001,0x299c210952084,0xa0cbae8128000804,0x2500400120040100,0xa5f084456c050150,0x12000018424020,0x1a4241a0624952b,0x88486608486613ad] := by decide +kernel
theorem a51 : Q 408 [0x121,0x5249409249331c3d,0xfc3dfc0cc2ec3a1c,0x24e08c065f8000c0,0x465b800000482001,0x68200b2f0995e,0x828994e800256001,0x242404c0000c24a0,0x10255409748480c0,0xd294d8be24bc8660,0x848675bad4814925,0x1249462b8341a1cb,0xe056126047176924,0x948987eb83449bc4,0xac461c3f1e2ed205,0x240a4a24924a143c,0x1a0d03302b1db023,0x8bb000a400248480,0x40000c2120100027,0x4928a06249593884,0x8660848675a19924,0x95c8eed31311924d,0xb4d6c0647714f494,0x5d6a3a6e6560bcd6,0xc674749759d6f399] := by decide +kernel
theorem a52 : Q 416 [0x128924924,0xb770683426c0ac24,0xc64f2ed205249449,0x24c1f0683426c0ac,0x24c08e2ed2452492,0x81349248a1e0d068,0x19815849811cf1a4,0x90a928924925ab83,0x41a1aae1f2e200e1,0xe3f1e4e012000301,0x356000a8100c2040,0x2d3c208d51249249,0x25a387eb8340cc4a,0xc461c3f1e46dd249,0x249248548202a4b3,0xf0e1709b0630cbf0,0x930238bb48549251,0x24924ccf0f6f0f6f,0x330930e8f0238bb] := by decide +kernel
theorem a53 : Q 424 [0x4,0x921525124924974e,0xd0687d787cb8803,0x878fc79380480480,0x602120001000018,0x8100b9f08235089,0x25124924b9706834,0x3ebc45bc401c3c7e,0x3c9c003013560001,0x22df80402e3,0xc208d42249449249,0x70e0d0684d815849,0x811c5da40a492892,0x498ce0d0684d8158,0x49811c5da40a4814,0x9449248a1e0d0681,0x98158ed811c5da40,0xa492892492dfc1a0,0xd03302b0930238bb] := by decide +kernel
theorem a54 : Q 432 [0xa51024888a00006,0x11102800644966f8,0x88b273034928b044,0x403b505460100003,0x1940d26a28000124,0x4406c012cacd7184,0x9593981a49418222,0xa8c03b5daa4826c,0xa490092650292512,0x49409940a65020a8,0xc028a8d20b32caef,0xd24826ca49009265,0x292512494099408,0x2a34ca0406e551a5,0x196577e8249209b2,0x9249954449249328,0x1c92484aae890253,0x21025939a65d6595,0xdba0416595ec82c8,0x24a21b05905906d0,0x590d86c1e5165924,0x3643399cd75eca49,0x4d94924caa22492,0x49940e4924255744,0x932c9cd33996576e,0x93299081059653b2,0xb2092886c164164,0x1b410d82c86ed959,0x66d399cd75ec921b] := by decide +kernel
theorem a55 : R 440 7 (p [0x2a0,0x24848098169000,0x1842403c81401818,0x1540dc94d7be25a,0x19821203709d6841,0x5000c04d18002410,0x5eb8414825004,0xac00248480405400,0x30928040025d2120,0x3034b2af3c494330,0x42433add6a499052,0x294902854a24a04,0xa142202603e1844,0xb63c919ca63259be,0x488f9358a282ccf0,0x4544061314117514,0x109eb4a20bdbdede,0xab1993fcc6ab11a0,0xcd6922426904e049,0x282690094081413,0x17873500302d6c7c,0xa3394c72b35e535d,0xa2314509b31c1175,0x182130454406084,0xf5a5145efef7f558,0xcc9ee63559ad0623]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27)))))) (A (A (A (A (s a28) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41))))) (A (A (A (s a42) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48)))) (A (A (s a49) (A (s a50) (s a51))) (A (A (s a52) (s a53)) (A (s a54) (s a55)))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 447 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x2a0,0x56015e2500092520,0x36050a8f47a00184,0xf4323df7a63d1eaa,0xe0f0a8f7030963d1,0xeef5160a71e81bd4,0x5827c4f496b38252,0x1b7b1c4b920b0572,0x49b645c84fec6730,0x182c923b322e7b8b,0x70980c160b336eb3,0x99c4b07a70968b7c,0xfc8ea2c960979917,0x3dc5b9482fdf7633,0x36e96dd45ec5167b,0xc8b25eec00c81580,0x11e250349731281,0x42a00f47a06f44f4,0x32050a8f7d318f55,0x7078098f736e0a3d,0xf410e3d037be81fc,0x4f404e7a4b03b809,0xfac305fbecf436f1,0x2f632401c15c900d,0xf33bb192e45c033c,0x25c01c9212c17312,0xe138973d84b80384,0xb01c35e12c16e377,0x499e92c5723c9c96,0x4b02fcc4b94e25cf,0x749e92d660bcd82e,0xe79160b45803d02b,0x15c4a068e3b00,0x9e0363d1e803d1e8,0xb13d0db1e8f47b,0xeb83c7a3df4560b7,0x1bbb9b1e8f40793f,0xbe811c4f436c168b,0x1ec13d25acc179b0,0x5e6f6c8bc2bd816e,0xbbb97407fb97517b,0x9c8e45ecebaea2f3,0xa5bc4b7517bdc8e4,0x416e377736ea2c9a,0x9e45e25a2fa6ee75,0x164b01be74b7b175,0x17bd7702f360bcdb,0xa8b05faea2d167bb,0x6d2580bf1b5c6f09,0xf2dda0272d9eed37,0x125e3696d165b3dd,0xa5b3ddae3c6dcda2,0xcb67b25f4c9753e9,0x96f12d9ee8601fc4,0xb67bc5865b2596cf,0x79b61ed99c2bd816,0xeba017dcbb9db9ee,0x70399d9d75d45ef5,0xdce96f12f039160b,0x9bb9b75179b71bb,0x9bc4b07a6ee7517e,0x803f7aea2fd003e7,0x4b78960b25ef5dc0,0xbb982f36ea2d167b] := by decide +kernel
theorem a1 : Q 8 [0x2a0560,0x5be2500092520360,0x50a8f47a3d00613d,0xc8f7d318f557078,0x6d8542a3dc0c077a,0x8b16b8f67a4b1678,0x9fac308a3bdf447,0xe27a02704a436f63,0x897b645e15e45e29,0xbc9e65eea2f72ea2,0xf0b1dd15fee70391,0x7917bd75e4eea2f7,0xaea2f7ae96f12f22,0xc171e4582e3793b6,0xde4e2b7516cb8f12,0xc1e9ba8b65c78968,0xb15bbb9bdeef7d06,0xfba5bcdd0f628b3d,0xba8bdeba8b793faf,0x2771bbc9f76e96d1,0x67b74b68b3dba5b4,0x59edd45a2cd258ab,0xfd318a9c564b14fc,0xa297147e8d162871,0x3f89de537de9faec,0x7f44dfe899fdf517,0xe92cf7e9be897fa6,0x63f44aee0f973fae,0xff4568b7192c49f,0xe891fd11f92cf60c,0xf05bfac304f9a8bf,0x496b3f7768b3da2c,0xd4588dfd3188bc56,0x227d1e6c43f2885f,0x3620f10387fe537d,0x71faec7f7df43efe,0x87bf37e92e87e9be,0xb83fd15fa1e76198,0xfd0efb83e56f9b61,0xa2c3ae4b04bfa07f,0xcdfa4b59fbbb25d0,0xc06e01ff58600737,0x3743cd9a1cf0e386,0xfcc61b71586bc34e,0x19f0cb863c30e17f,0x342ee630b7bb1c2c,0xe15f0ab853c28e13,0xf09b9a12f31849c5,0x611f31845c21e107,0x7f817cd023eec1e,0xe0ef0739a00540ac,0x12c4a00124a406c0,0xa151e8f400309e86,0x47a2f4c7aab83c0a,0x150a8f703051e8f6,0x7a4b3d809fac3037,0xbe837e7a02704a43,0x6f63b19212e0ae4e,0x64db035e4b917258,0x8c25c25c91d98973,0xdc4b9ec25a35384b,0x84b84b749c8cf496,0xe0f91d25e6c19f27,0xa4b59e98973dc4b9,0xeba5b74b6ea2dd45,0xdb6fa0c7c6505fb8,0xdf465bb4b67b94df,0x7df4f7efbe96fd25,0x9efd71fa7bf5c1fe,0xfa5bb7d71b83fdf4,0xb67ba182dfd2dfa4,0xb59fac32d9ecb67b] := by decide +kernel
theorem a2 : Q 16 [0x3571282580a815,0x800490901b1efbd3,0x1efa34f1e8f47bbd,0x458d1c7a3d0afaec,0x7000c27a4b598f42,0xa151ee45c040defa,0x13713d0cc1090dbc,0x4bc4b007a05600f4,0xcfc0920cdc06c0a,0x3d007a3d0309e86d,0x8f7d7078f47b8182,0x81bd45897c4f4967,0xb0db1e8f722e12c3,0x6fd61c13d0dbd8ec,0x4004b128543e9c09,0x4092120363d1e814,0x2a3d00613d008f47,0xbbd458cbc7b3d259,0xec7beb83c2a3dc0c,0x2581bd45895c4f43,0x3eb8e08486deb712,0xc00a819380068c7a,0x63f1d9480d8f42a,0x3d1e82c4f4323,0xd0a8f7d17f82dc6e,0xeb200f47af27f7d0,0x9789e809c12925ac,0xc36e12c164b0dbf7,0x760bcd82ee60018b,0x8d18f40ac0030f13,0x418380d8f47a3d1e,0x8007ae89e86d8f47,0xaea2c7b3d25acc7a,0x3d1efa2ff7737916,0x3c9fdf424e27a1b,0x704f436fdddba8b7,0x517b645e15ec0b75,0xdce92f0bddd177ee,0x703917b3aebb9d45,0xef5d2de25e07020b,0x71bbb9bc4b45f4dd,0xcea2fd0f3e7517bd,0x74b7b1773a4b05fa,0xbcd82f36e96d167,0xb7516ea2d167b921,0x2e73018f9f91dda4,0xb8872584b9ec1603,0x26d89735b3d84b25,0x8b9e7aee6e7b8968,0xb3dc1612dd6722f1,0x2d17d3d312fd0efc,0xd6cf747486ea2f12,0xf5a4ba9801502b00,0x8b1a39a5203601,0xa8000f47ae89e86,0x402150a8f47aab83,0xc7bebe9dd6702114,0x5df73624713d0138,0x2521b71163d9492d,0x661b7eeedd2dba5b] := by decide +kernel
theorem a3 : Q 24 [0x9602a05604a0,0x96077e0492901b02,0x8547be8184f43205,0x1eaae0f1e8bd31ea,0xb2ef0a8f7030503d,0xdea2c4de27a4b3d8,0x98f47b9163d9e92,0xcf6027e9b04a436f,0x63b104b12801502b,0x921203605f7a6,0x15f5c1e3d1eef516,0x3b71ecf4967b00fa,0xe3028547be8184f4,0x2050a8547b81828,0x1bdf44ce27a19821,0x21b7add6801502b0,0x8b03af9a52036,0x10a803df5d13d0c,0x8042a151e8f55707,0x8f7d1d3bace0401e,0x8f5df7d0b389e809,0xc1290db88b1eca49,0x6b30dbf776e96dd2,0xd81cf8d1801502b0,0x7cbcd0901b1efa,0x630afae0f1e8f5d4,0x58f67a4b1cb807d7,0x186d85401efae89e,0x80436c2a151efa2b,0x75b78101e4fefa15,0xf13d0cc10925d4c3,0x6dd45ba43c8bd99c,0x2bd816ebbb975178,0x71eedcf7381ccece,0xbbbd45ba5bc4bc0e,0x416137736eb3896,0xf4dd45b2e3c4b66,0x58eee7517e87df3a,0x8bdeba5bd8bbbd75,0x160bf4177305e6dd,0x2da2cf6e96dd2da2,0xcf6ea2d166825894,0xa8158004909128,0x17de9857d7078f7d,0x1c38f47a3d9e92cf,0x601f5c6050a8006f,0x5173d008142a151e,0xe060a06f7d0f789e,0x86608486deb75b24,0x25c15c926d86ff25,0xc8b83778892ea709,0x7248ec9e92d67118,0x8c25c25ba4e467a4,0xb763c8e92c961479,0x8973dc4b9ee98973,0xdc4b9eba5b74b791,0x6ea2edb7d1b7e328,0xd9c6be5bb4b67bb4,0xdf5d9febb3fdf7df,0x4b7efbefbe96edf4,0xd767fbe96cf74309,0xffa4b3dfac32dfa4,0xb59fac32d9ecb67b] := by decide +kernel
theorem a4 : Q 32 [0xf46,0x8c2be98c38ff462b,0x1e89622c4b098f39,0x17c44e53400a8158,0x8af15f9a120d06,0x30a8003e5dd106be,0x11a30a8d1aafcf0,0xf8f7685f810265fa,0x3d1869c4d1866084,0x878fe8defeec27dd,0x21c90582b924dca3,0xb19cc060b248ecc8,0xb9ee2dc26030582c,0x8e7bace0712c1e9c,0x25a2df3f23a8bcd8,0x87e645cf716e53b6,0x45cf763285ee96dd,0x2dec5167b88bf4d9,0xc92c89f259c92cc7,0x5e5473925911e4a,0xee6e4bb94590fe23,0xcaae480c15c8eedc,0xa38872982c064db7,0x335b2582c15d6714,0xf03251677a6e6510,0xbcd6c2747486e94f,0x5bc809f5b24018a6,0x382b924da0fdc51f,0x7c31c01c923b30df,0xe13917086f0c7007,0x7056e98f13085e,0x2b15c8e89fc40e18,0xf981af29c8b9ee9b,0x1804fc8b93372139,0x7dd01fbb73c8b75,0x164934905c81f07f,0xa49a49c4863df269,0x26926e64e27b24d1,0x9b9348c1c5de4320,0x79b07fa6915f89dc,0x3fe187a713dd2c3c,0x6e789b4d7fc80ef7,0xfc4f7733d8f44a25,0xf4c63d12897d1ff8,0x9722e7200940afd1,0x58004907ee28fbc4,0xa25000c24a036251,0x28944b8a739034b2,0x85fc49406e09280d,0xee77209607a0563d,0x3e7000920f7c06c,0x7bebb1c00309e92d,0xd9e1b605028f47b8,0x1828f47a3d1efa3d,0x7c8b84b0dbf4d037,0xbe85dc4f436e09e8,0x6dec762079e34600,0x540f1c00248480d8,0xf47a3d1ee458f67a,0x4b3d8f7d76380061,0x3d00fa68f42a151e,0xe45c040defa16f13,0xd0cc1090dbc4bc4b] := by decide +kernel
theorem a5 : Q 40 [0x82,0xc93dd927782fb641,0x2510d82c9cc151b2,0xda086c9ce0a8d90,0xddb292c9a6acd360,0x7f31ace96b39539e,0xd2625942a0560012,0x4241a0525f4c2a09,0x600c8b12d0092cd0,0xafae0f04b25937c1,0x2c7a1162c2fe935e,0x22e12e128b3d8f7d,0x340a150a815e060a,0x625a2c39e25a198,0x212377add6831fa6,0x30ae8e63e3d128f4,0x68f22c4b099f1e72,0x638065344b28540a,0xc0024848340a1500,0xc25a01028542a05,0x7818281855e2370e,0x38968660848ddeb7,0x5a00243fa47f0009,0x2522905c06c7a151,0xe8f400309e8647a1,0x50a8f722e023d1ef,0xa4bf1e8f612e7a4b,0x25b80dca681bdf43,0x7e27a02704a436f1,0x2f12c12bc964a71a,0x304b12824f8d1e45,0x8e6103c92e48f001,0x21fd23f80049081e,0xdf4d02b03c7000c,0x20dbc1a0561f4e06,0x4e0578571f3e0615,0x388bc36e2031c1b0,0x4346ef00bf1a0054,0xac4a88124a44a05,0xa800963d0309886,0x40a151eaae0f04b2,0x5be9c2a245f81828,0x18968b14f8988098,0x458f622e12e528b3,0xd8f7d3609488b3ec,0x76225f48ee2512fa,0x630acb3b1e8974a8,0xb2378964a4b23380,0x6539801502b12a20,0x4909013028544a00,0xc24a010289559d85,0x44b818281a5298a5,0xc497905f86608480,0xdeb75a00540ac004,0x578afc76520d0630,0xa8000458f41620d9,0xc321b6150a8187c8,0xbc563d55c1e0962b,0x1582db6eb200458f,0x5e4e28f11386bc47,0x1b809c1290379a22,0xcf1160b25ca51668,0xddfbbb05b8dc1773] := by decide +kernel
theorem a6 : Q 48 [0x1200030109422600,0x41040149c24a1b0d,0x83382b893823cbb8,0x6a0502995134ca05,0x32810484524924ca,0x30924944925025,0x104a3e8624d24d2,0x46709f3192932447,0x6aed240a89a49240,0x205029249448940a,0x6506e5a114932a5a,0x129286ca2e8691f9,0xa4b1992eb5e4b7cf,0x92d268b1192d768a,0x24949c946dd6d41a,0x251f95125121a36a,0xad15193290f9b557,0x2945ed25576a0c93,0x99a69ec66097319e,0xc4743359ecd48949,0x24ca40a4a06d2492,0x49278fa48a0e9227,0xba40d0684d815849,0x8a58953ca5a49249,0x320029249940a512,0x49952a5026532946,0x59277a4ca6412090,0xa9797d29b04798e9,0x49d34ba4478aed24,0x9e3e926502900924,0x836814a24920dc02,0xa0da65281b0d939d,0x265332d04ba8d37d,0x19fa63f527e943fd,0x1192d760832941d9,0x5906d44360b20b2,0xda7304361b0d86e,0xd45966d399cc9fec,0xda7364d356633043,0x98d66935988cf74b] := by decide +kernel
theorem a7 : Q 56 [0x75f3a,0xbc6fce9eeef3a386,0xce7eeb739bbbbce5,0xe7270da8c36a30d8,0x6c361b38f9c5c367,0xf4186cbbe1b3839,0xccdbe65731386cd3,0x71633d5eac24e2b3,0x72655f35ebaf26ff,0x699bdc87a90d57a9,0xbbede4865321ea43,0x41eaa33739b7f932,0x7a0c86d321aada67,0x334da18cc23e6334,0x474335d0cdaf29b3,0xe53639afcd6f29ab,0xcd4e69fe4d2e68f9,0x7972a8e5979343f2,0x67f94cee66f33397,0x7ccbe657e4c9e83e,0x4b9e69b8b19991cc,0x7e1170879a232abf,0xad144931b928dbad,0xa8344c5f6a24a243,0x46d41a2a324c4e43,0xe6d55f261f699cd5,0x669b4319841cc668,0x8e866ba19a082617,0x307b260704bfec97,0xdc16997bc360b273,0x546c82a3699cc10,0xd979c365df0d975c,0x36d32e7b4ce6ab34,0xd59a6c1fe6359ead,0x67ab29fbd9dd0e5c,0x72df96dcb5e5a7a1,0x9acb3e5972c7961d,0x669ecaff432bbd0,0xcd6e8795fd0cadee,0x8734ace55fa19aca,0xafeb2a79ae872a3d,0xcd653f7b394dcd3,0xdc87d265244a40a4,0x94492492492452f0,0x68340cc0ac52c24c,0x8e2ec1059297b2a,0xb05f6c824a21b059,0x3982a3641b410daa,0xc151b21bb6564e6c,0x9cc964d35663306f,0x98d674b5988cf693] := by decide +kernel
theorem a8 : Q 64 [0x1a35f968cf01bcf,0xd18e8bf45b9add15,0xe8a744f97fc06034,0x4ba23d10e87f43ba,0x1bd0cfaa17d068a0,0x5f53ebea7b7019d9,0xce4fa9a5cd1fa97b,0xcd34d3716330cb98,0xcd11967cb2e8aad1,0xda15c36734509e8,0x4741fda886dcae80,0xf0d86ed0daac361b,0xb650d9cc368351a0,0xded41a3cbb43669a,0x7b1985dcc67b4179,0xa233d9ac54138af3,0xf1450503e08a8a05,0xc1398aa3e5062a8c,0x36e57407822f2282,0x1be6544134dc5e2f,0x169b0b7bb1cd1195,0xfcd6082ca01d9059,0x41827ff2750d820a,0x8ce6430590db2730,0xd9fdc87c92c92836,0x4e669ab34d859cc6,0xb311accda19ac53f,0x78af3f14504fce08,0xa7df44fae1b3e78a,0xa329a0c55186c505,0x4673298a086ce3e5,0x3343a20a8cd36a7a,0xba98cc2be63a9c7d,0xcaee6bd507af27c7,0x699efc87a9edc868,0x3d4f5e833d3dbc90,0xca7aa8d06d338b90,0xf933f90d07c9e7c8,0x6d33990d06d339a0,0xcf2e69b4319855cc,0x6688e866ba19e3c5,0xe58af3f14504f0e0,0x8a880c36ab154609,0xcc55186d562822ea,0xa341821bd6544134,0xda9e2ea78b0a798e,0xa623743cafc10593,0xbfb209ddd9398276,0xf24ece1b05905939,0x82a369821b3839cc,0xdce65f24365d7255,0x6d3559a6acc6612f,0x31acc46b334ace6b] := by decide +kernel
theorem a9 : Q 72 [0x4321a2d,0x40ee374ffdce8643,0x41dce86434fbdcd3,0xde434196d1773cdd,0xce8643743dce8643,0x71dce864371b8dd3,0xcf73a190dd0f73a1,0xa2eaaf9b3486e87b,0x9d0cb67bb9d0dc6e,0xc371b9a5b61dce87,0x433457dbec14a782,0x2a20345562822ea8,0x314139ca9df05062,0xb95d469d7450603e,0x58275fd6544135d4,0xee87757ba1d39e1c,0xf319ae6f743bf1d3,0x8e9bf15e7e09cc57,0x9fea8315e7e2bedf,0x60a51c115101a25d,0x11411751413abea6,0xcf44134d34dc58cc,0x38e6334465c73582,0xa4fd26e92f64125,0x11e8870d82c9cc15,0x1b20f20b21be6564,0xe60a8c955ca9b7e5,0xa6bc930b9aea7c58,0xcc37e634d3a67cd1,0x196fcd69974c7f2d,0x30e97f79fa5dd2de,0x9673a3a57d069573,0x5ba53d28e93f49ba,0x4bd24e907477a1fd,0xae81f4039f9cf8e,0x7873bf9cfcdfe6af,0x31b983cd34d37163,0x30db8acd1196dcd6,0x82ca49c147fa3dc,0x943ba1bd08e0b20b,0x2830546d305975b9,0xcdd939a47d22ed33,0x5392c97dc941b4d5,0x669b8b4d86bcc668,0x8cd34b5e6b15462b,0xcfc1487c8ce8e8a0,0xc52ff8a282907051,0xfe8f7450ce83f141,0x14fbe7bf1413bbbb,0xbcdee69f44134d34,0xdc58cc34e6337265,0xa735a28928ef251d,0x50be83b5125121a3,0x6a0d1519272f21f3,0x6aaf9473dad3b506,0x49ccd753d0c6619f,0x319a23a19ae868df] := by decide +kernel
theorem a10 : Q 80 [0x4d7541c067,0x3226eb381da90d07,0x60bee4d6731d69,0xeda90d07007b521c,0x9b6d600f6b1d6ffe,0xd600f450bed6239d,0x219a433486331079,0x8cd1190e96434fba,0x50292492050a226,0x5028164e68505478,0x868140b292050b92,0x483685d022810893,0x49c5929bf5d8e488,0xc9a5a2d260a0c165,0x4bec82ca0c152b93,0xa86c16412182faf6,0x4361b4182a4f21f2,0x4aad93992c90d06c,0x9ccd3566330fb98d,0x662359c69e866b17,0x962bec5141523822,0xa2030daac5518273,0x15461b1411751410,0xdeb2a209a6d4eaef,0x5393b87bcc75311b,0xa1e9be920544d24e,0xb749d6e8261bfe81,0x40a4906d06d06c76,0x906d939a0d82a31d,0x90d06d06d941b41b,0x1d8ec4a83613e5cd,0xf467eeafd15fb93f,0x6969e749eba86d47,0xed378f86ce7aa8dc,0x87a86c361b0d86d0,0x61b5190c361b0d90,0xf941caab0d9cc861,0xb21a0c868334da18,0xcc3ce63344743517,0xd0cd628a2a89c57d,0x82a1f04544062a8c,0x55186c5045d4504e,0x62a8c10deb2a209a,0x6d4c6753a5877e56,0xf5311ba1d2724064,0x4e41dc0f7329d142,0xf0180c9877b992ee,0x60ed91d86f724341,0xc941518ec77b921a,0xe4bb921ee64b876,0x69a8b19a2d41e8b0,0xeb9a2345d2d17557] := by decide +kernel
theorem a11 : Q 88 [0x2d,0xb496acfc4f76a0dc,0x6eac72d9eed55f96,0xd56f6aaf125e27bb,0x5d0e5bcd96cf76b8,0xcb67bb5c789eed74,0x3b8dd55e5b3d92ea,0xce8b36da996e8789,0xecb67ba19a5b3db8,0xdd86e3737161a0da,0x5328140b2734282,0xfbc4340a04149240,0xa144d52490285c92,0x5aa17408a04224d2,0x4d24662373192232,0x6964349a4826ca49,0x94089ca49940a499,0x40e4920da0744ca0,0x532c9cd020a8c132,0x5d796094c854bcbe,0x919fa63a554f488e,0x9a5a2d26953e0a0d,0x2995134a9721a0d,0x2a3c17de21a89a48,0x26ca4950e94ce224,0x9252fa523e49251f,0xa50fe80a4e89ee11,0xa69a6e2c6622f159,0xa23a5d2d40e93492,0x40b29940875a6924,0x9940a65020b493ad,0xd32b94d34082c760,0x94c84c824941a659,0x39824176d26d29b1,0x1398e911d26d34b7,0x1ba4d02814ca89a0,0x5939a1417d825029,0x2481650285192485,0x40a15d48149e3e85,0x760611408449a49a,0x48cf466327264d2d,0x3fe930416550ec82,0x4ea83b4164165060,0xa8c860b2eb764e7c,0xa9fc87c928364e64,0xb24a0c868335d4f4,0x319887cc6688e874,0xba19ac57da8d4ee2,0xbec26a6f15f609cc,0x57d8a282a6704544,0x61314117514109e,0xb4a20aacd34d558c,0xc42e635588d073a7] := by decide +kernel
theorem a12 : Q 96 [0x1558,0x2cad5d95582b4f64,0x12510d82c83682f8,0x70daac15a3b21bb6,0x564e6c9ced41b273,0x25934d598cc4de63,0x59c6bd66233d9ac5,0xe58afb1450567e08,0xa880c36ab154609c,0xc55186c5045d4504,0x37aca88269b53ac3,0xd4e4fe26731d4c46,0xe87a73a2886d66e1,0xb39a2b2f69bc7ed4,0x4361b0daac36a30d,0x86ed0d86c376caab,0xd9cc3673b5064aa,0xed0d9a69ec6625f3,0x19ed64e688cf66b1,0x451563e2bec158b8,0x22a20315462a8c36,0x2822ea2827315460,0x86f595104d36a633,0xa9dac4af2e7a988d,0xd0ebb4902a269275,0xba09a75ba0dff40a,0x5241b41b48363b4,0x836c9cd06c1518ee,0xd41b41b41b41b647,0x63b41b41b09f2e6f,0xa33f757e8afdb5fb,0x93557aec00088980,0x25148ee0702c3c02,0x1004a2583b92812,0x92ab1282a31db23b,0xd894955894763b9,0x2db3912c1d9a692c,0x664b58392c49e4bb,0x59a2325d59c10595,0x7fb20b283055ee4e,0xa1b0590593982a32,0x182c86d93986d5de,0x43e4964e64a0d939,0x9a6acc6624731acc,0x46b336866b041655,0xcecab7c17db20928,0x86c164e60a8d906d,0x436ad70546c86ed,0x94964d35669b11f9,0x8d676b59cb5cf6bb] := by decide +kernel
theorem a13 : Q 104 [0x12,0x4136532814809524,0xca0532814a241b40,0xa50265939a04151a,0x65020901b4546994,0xc854bcbe919fa63a,0x573f4dae91192d76,0x972e0aad02971e4a,0xad2e1c17da6544e5,0xaa269209b296fe96,0xbe900925aba59fa5,0x1259ba58ba50257f,0xa5738469a69b8b19,0x8a9c576bb59a2356,0x7aec10595bfb2092,0x8aac90595582a364,0x1b4164e72addd975,0xbdb2b28364e64a0c,0x95592c9aea73d8cc,0x53e633ddacd119ec,0xd62bed46b6f15f61,0x35b38afb04e62bec,0x51415af822a20309,0x8a08ba8a084f5a51,0x55669a6aac66297,0x31aac46839d7a492,0x650281643ad34932,0x8149328105a4d340,0xa4eb74ca94163b4c,0xa6532ca0d32c9cc2,0x64120b2693694d8a,0x3cc74dae911d26b8,0xdd768140a6544d02,0xc9cd0a0bec128149,0x240a1502c8c92050,0xa90aea4f1f42a053,0xb0340a04224d24d2,0x467a331936b2726a,0xc75d8451558044a2,0x261125560060bedd,0x6702022250112556,0x6eb4f446d00220,0x7344404400dd6ff,0xc0b0f9a8463b69b6,0x9b68cc50e63b6d66,0x88ed55fa05029248,0x142a40205939a141,0x51a65032d40a0594,0xa1528906d0a9408,0x1408449a4e2c94df,0xaec726d6488c96bb] := by decide +kernel
theorem a14 : Q 112 [0x41657ce,0xc82c824a21b05939,0x82c836821b0590dd,0xb2b2faf66d399cc9,0xfec92c9a6acc662d,0x731aced6b3119ed7,0x725b24b540416cb9,0xad5019ad52272288,0x114514904092452,0xf082c6e370cf0af5,0xae0623d4bcbc7923,0x2d46540566540462,0x53a0ace82d619d59,0xd4ea773aee760692,0x4084102cd059a0b1,0x9ccbcc60bb582f26,0xba582d77e114556,0x112889844955805,0xd670311b4e611011,0x12808921d69e88da,0x889a220001bad,0xff8058223aaf7c41,0x69b69b68cc58e63b,0x7b6688edf1c65a84,0x76a10dff90768763,0xb43b43b96a808ef5,0xaa023bd6a1d86c76,0x3b1d82c763b1d8ed,0x2483610560f35e4e,0x33793eade4e2b793,0xdade4f93793d2de4,0xebaf000222600148,0xee07004c0201004a,0x20ee4a04a4aac023,0xb64761b92da73088,0x94903b1dc96d1049,0x795eb880d3496332,0x5af3c962b725dacd,0x1192e976da4b5e3e,0x27bb506e375df96c,0xf76aacb6bb7b5578,0x92f13ddae32de6cb,0x67bb5c65b3ddae3c,0x4f76ba1dc6ebaf2d,0x9eeda9a2cdb6a65b,0xa1e2c32d9ee86ba7,0xc586c34996cf6b32,0xd9ef161b8dcdc586,0x5b59acd06d028164,0xe68505f69940cb50,0x28105240a1520114,0x902854a248a15281,0x281089349349198,0xabcc64dac911dabb] := by decide +kernel
theorem a15 : Q 120 [0x2210950040,0xd0444212a0124005,0xfba4840943f0d86c,0x19ca5c7cfc49e11c,0xa5a28cabf725121e,0xb6a2fb265251b75b,0x556893290f9b5568,0xdb6daab3993fc9b4,0x934d3d8cc5ce633d,0xa4e86233dd2d2652,0x4924ca513c924924,0x92495fe10341a066,0x561260460dcbb40,0xa0532a269940a650,0x20940a4920526500,0x9249449250250105,0x5ee8224d24d2467a,0x331929324476aed2,0x40a89a4924020502,0x9249449940a6506e,0x5a8141b499502503,0x7cabbd04f9737d19,0xfb5b7f5f4fea4fd1,0x192d769329225205,0x2952512492492867,0xa517ce92495ce0d0,0x684d8158b58b5896,0xbc5da49242a4c809,0x2650292512654a92,0x5026532994c82412,0x9465956fa0a9797d,0x29b16f98e9b5d293,0xa4478aed24a19e99,0x48a4900920da0524,0xa24854837020da65,0x329996825281b0da,0xb5d0469be8cfd31f,0xabeff527e88c96bb] := by decide +kernel
theorem a16 : Q 128 [0x9,0x307d252a51349275,0xbac9205249249449,0x2473f068340cc6ac,0xac24c64f2ed24a2,0x6924224924906f24,0xb24906d6890edd6e,0xeb739ba19f2e6e2c,0x66f97118c3c56f97,0x49be5ec723f5da77,0x7a49291a4900850d,0xa8d20d86d82e9289,0xa1b492512512500,0xec361b38fa77b9be,0xcc1fd19fb307f457,0xea4c96bb49278fa4,0x920da11241b49241,0xbc92c906d629c487,0x61b0d9c1d0c69be8,0xcfd11fa2fff527eb,0x89d16bb92d923bb4,0x900913a244a3f882,0xc6e370cf0af24dd1,0x1e5de60384515580,0x44a181e0900e6603,0x2d08802500692d00,0x124006900b04475,0x51b882d36d36d198,0xbdcc76a4cd11dabb,0xb6d25b01f1b5c6f0,0x9f2dda5b5ffdaabc,0x4978da5b4596ed2d,0x9eed71e36e6d165b,0x25d4fa68b3db8cb7,0x896cf743517e25b3,0xde2c32d92f36b3c5,0x865b3d9ed24a5492,0x55502814924a24,0xca9532814ca04120,0x5454692502501054,0x4e8025e5e48cc9a5,0x92cc64a4c911dabb] := by decide +kernel
theorem a17 : Q 136 [0x10,0x59617b20bed90494,0x4360b27305906d04,0x36730590ddb2b2cd,0xa734193fd925934d,0x598cc65e6359dad6,0x6233daed26524927,0x8fba924924924ea4,0x91dfc0068340cc0c,0x9c24c08c1aeaed24,0x9e3e904924920508,0x92490b925a24e820,0x9ddd0c4c3fc9349a,0x57e8df9e4d3bc971,0x390ea2e8140a6530,0x3d32814ca0412814,0x932924ca01249289,0x24a04a0209dbd044,0x9a49a48cc63e6325,0x26488ed5da492481,0x492c902906d24924,0x1b11289248ebe1d4,0xe1d5e184e3560561,0x2632797690290290,0x6d24906d649240a4,0x924a24923ab8341a,0x663560561263279,0x7690290292408081,0x40a492512654a994,0xa65020908a49409,0x40413a7a08979792,0x332600e317319293,0x24476aed44c139a0,0x53281d6a05249251,0x3422492523c924f1,0xf5a24cb89c4ce8e8,0x2c19b83371633d18,0xaf0693c1e4e64ebb] := by decide +kernel
theorem a18 : Q 144 [0x92050,0x29249001340a0512,0x924a044a05328196,0x84524a02129282a4,0xf4010cd258cc971a,0x725cb1c96932188c,0x96bb481481491492,0x51249249311d24a2,0x4a470683452c49dc,0xac24c08e78c1059,0x623b20b2092886c1,0x641641b4e6086c16,0x4376a2cb369cce64,0xff64964d3566331c,0x398d66935988cf7e,0x3489492512492492,0x4a2cdd2801a0d033,0x2b0930c3f0238bb,0x4882ab40a0da607a,0x25029940cb502926,0x5225240249251242,0xa502511d565e82b4,0xdb4db46633f31da9,0x334476aeedb7d61f,0xe32b8df465bb4b6c,0x379557efbefbefa5,0xbf4967bf5c7efb53,0x707fbe96ed25acdc,0x7efa5b3dd0d64fe9,0x2cf7432dfa4b59fa,0xc32d9ecb67b49295,0x214548040a052492,0x8932a54ca14151a6,0x5020908a49409404,0x158fa08979792332,0x6d64b31929324476,0xaed205252a40a40a,0x4a24a54924924a30,0xbd24a2c5c1a0d033,0x16b0fa716b0238bb] := by decide +kernel
theorem a19 : Q 152 [0x8140a65,0x44d32814ca041281,0x40a4924ca0124921,0x6249281280827ff4,0x112692692331d798,0xc9499223b5769205,0x44d2492010281413,0x49241b8932814ca0,0xdcb502836932a5a1,0x281b0d9fdd0469be,0xa6fdc5fa3a7f527e,0x88c96bb481498ce9,0x24282c5f1102814c,0xa9532814ca141518,0x2622924964924eef,0xd1274104fde8225e,0x5e4c01c9198e7cc6,0x4a4c91190d769029,0x2902924948f2498,0xce9249315d251249,0x23f38341a3560660,0x561262a7f9768515,0x4690a2a4a4690485,0x158be92492013c7d,0x251249449418514f,0xbe91a43a26a30c74,0x615ef977e7a36c7d,0x6dbe924c574ca052,0x49e3e2240a0da052,0x4b24920d86d82fa2,0xda05328360a8f5b,0x1148761b0d9f3d04,0x69be8cfd31fac4ff,0x527e88d16bb92d92,0x3bb280cd6a80c900,0xa08a252fc482c6e,0x370cf0af40ddd11e,0x5de8d38451558044,0xa010480732019684,0x4228800047496800,0x92003480582220a,0x95c4169b69b68cc7,0x1e63b5264311dabb] := by decide +kernel
theorem a20 : Q 160 [0x12952,0x520524944931dd2,0x4925124a2481f068,0x3462c26c0f1c24c0,0x8e2ed32924924804,0x928924a04920604a,0x32ca03d054c61e9a,0x5ffaec7a630f4dbb,0xe911e36d74994920,0x5265205289249249,0x24945aba510341a0,0x66056126235e0472,0x7e8104e68141b40,0xa65029940cb50281,0x5249949008a4925,0x1242a502501d569e,0x8224d24d24663bf3,0x1929324476aed240,0xa05248548040a050,0x2924a24ca0532819,0x6a050a9281280f2b,0x474112692332635f,0xecbbc949922325ae,0xd245205205249449,0x24924a31bd2492cf,0xc1a0d16b127f02b1,0xdb0238bb041658de,0xc82c824a21b05939,0x82c836821b0590dd,0xa8b2cda733993fd9,0x25934d598cc76e63,0x59f6d66233daed26,0x524924ca513c9249,0x24924900e10341a1,0x360561260460dcbb] := by decide +kernel
theorem a21 : Q 168 [0x228020220,0xd044400cbf4032d,0xd00caf4900204129,0x9e1b0d86c19c15c4,0x9e11cf1a44a49289,0x240a4924924ca781,0x242b8341a0660561,0x93e1260471768105,0x568141b4c0f4ca05,0x328196a05020a4ca,0x4920124928924a04,0xa020a13d0449a49a,0x48cc7ce632526488,0xed5da49249249249,0x205265205dc92484,0x7001a0660c6192e1,0x260460d7576906d2,0x4932902904924924,0x92490ba2483f0683,0x40cc18c323c24c64,0xf2ec514514165382,0x2a2031450d86c117,0x514361b045d450d8,0xbc80c86a351a0dc1,0x34da98cea6231eb9,0x8ea693743aeed3dd,0xbeb27f19592ec8f2,0xdda5b643ca73f7d7,0x67c61fdf7df4b7e9,0x2cf6feff7df7d2dd,0xa4b35c7efa5b3dd0,0xd05fe92cf7eb0cb7,0xe92d66c337d6196c,0xf65b3da40a4c7749,0x204040a0532a54ca,0x532810484532924,0xa249281280828274,0x112f2f258fe4a6c7,0x9e632526488c86bb] := by decide +kernel
theorem a22 : Q 176 [0x4814a26902924815,0x924904d241249249,0x241c1a0d06819815,0x8498c9e5da4944d2,0x90292484492485c,0x9240ad12741051fe,0x86261fe49a4d2bc8,0xaefcf269de4d8c87,0x5174924824924ca4,0x9d492493b924816c,0xb28f7410769a7fd3,0x7378af98e949d30c,0x7a4db9dbfc0b4000,0x6800810492a1c20a,0x1b1fef0670571270,0x479772969205303d,0x329248009a450292,0x49448940a6506e5a,0x114929684a4bca9f,0xd0069a4b1992e964,0xb7cf92d26688c96b,0xb4519597e4a243d6,0xd44994946dd6d449,0x4487cda8a8ed26d5,0x59cd4ee4da49a69e,0xdede44f319ed2743,0x119ed76000cb70c8,0x440d200012010248,0xd3980368824039,0x980cb406d151c125,0xda9bc4069a4b199,0x2cc64b66392d268b,0x1192d768a32b2bc9,0x4487adaab4499494,0x6dd6d55a24ca43e6,0xd45476db6aace64f,0xf26d24d34f633223,0x98cf693a188cf7e3] := by decide +kernel
theorem a23 : Q 184 [0x10,0x59673b20b2092886,0xc1641641b410d82a,0x364376a2cb369cd0,0x6b6f64964d3566f7,0x723b98d66935988c,0xf6bb49266fa65229,0x2402483681492892,0xd82906e041b41b0,0x5469940cb422940d,0xf2b67411a6fa33f4,0xc7eb3bfd49fa2325,0xaec105966bb27305,0x904944360b273059,0x6d04360a8d90ddb,0x2b2cda734193fd92,0x5934d598cc8de635,0x9f6d66233daed245,0x2052052413494493,0x39d24cdf4928cd74,0x924928b5f068341a,0x660563b60471769,0x32924944dd492492,0x49249249c0068342,0x6c0ac24c08c1aeae,0xd249249249275bba,0x9249949248f800d0,0x9b100702b0930230,0x6babb4902981e994,0x9240205029249448,0x940a6506e5a81493,0x2a04a4bca45d0469,0xa4b1992e00e4b159,0x2d26688c96bb4920,0x9a65029240249940,0xa4944924cc09940a,0x65020908a5196521,0xe82a5e5f48cfd31d,0x2ccfa527488c96bb] := by decide +kernel
theorem a24 : Q 192 [0x9,0x34dd24d2f49248a4,0x925026924951e0d0,0x68340cc0ac24c08e,0x78d20524944924ca,0x4a249249a4e02494,0xf068343abc347c0a,0xc40dc08e40fd2052,0x5268ba492892052,0x49449249251c1a0d,0x6819815849811c5,0xda4d0f4925124924,0x2492494092683a4,0x1067fa493f0687fb,0x8198243867b84981,0x1c5da09a49289329,0x24804924a2482690,0x14a50261349ba0a5,0x877faff79670f2ca,0xe594fcb0df29cb3d,0x32924a240a4924a2,0x4928120520036946,0x59497a0a9b87d372,0xff48ff4bfde9b3bd,0x22325d9bd2652494,0x492492492dfd2001,0xa1fee0660561262d,0x60471769205303d3,0x29209a4020502924,0x9448940a6506e5a8,0x144a4a04a4bcaddd,0x469a4b1992ed64b,0x7d392d26688c96bb] := by decide +kernel
theorem a25 : Q 200 [0x41687b57d90590,0x6d44995905905dff,0x6a2482cb07ed4596,0x6d55a0d30ec9249a,0x69ed364a7319ed26,0x688cf6bb49289205,0x24a24924bf8341a0,0xd03302b0930238bb,0x4894902944924924,0x925171e9440d0681,0x98158498b5811c5d,0xa4d574928d4f4902,0x92052892492e1c1a,0xd068198158ed811,0xc5da4ca49289ba92,0x4924924924bb840d,0x684d81584981183,0x5d5da49249029940,0x8c924926502ea492,0x75ba654aee493299,0x5b2ca5bd04094cd,0x26d29b24f98e949d,0x223a4db9aed26a3a,0x4a249a7e924a2792,0x492492ce0d068340,0xcc0ac24c64f2ee4b,0x648ee50272002211,0x44a9789058dc6e19,0xe15e49ba23cbbd4b] := by decide +kernel
theorem a26 : Q 208 [0x249,0x209829009248142a,0x5124940596efa4a0,0x40a1422036039d84,0x4bcbc9199293f4c6,0x4b6fc91192d7628a,0x28a0b41c1151018a,0x286c5045d450d8a0,0x8baa8ce6dd71410d,0xea03441843c21ea6,0x33a9a4c97e63a988,0xdd0ebb4925486d28,0x124902836900920d,0x86db9ea24a040a0d,0x8b3b9a801856bcbf,0xd19fabbf4c7eb6df,0xd49da231451450db,0x3fc1175018a2821b,0x4544061b141519c,0xdb8e2ea2822eb2a2,0xc25e12f5319d4d7,0x64b731d4d26e8711,0x8025a40024948a41,0x7005209000c25219,0xd27a29a290492,0xdbf14826633d25b6,0xdc0d4d29a712909b,0x6bc04e094809e258,0x4db4e0264934b3de,0x56ff7a49a49c79c4,0x91f0bf49a49a4945,0x938acc971fa4d3ea,0x2c964b36574d28b5,0xcfaa9d33f4e2b36c,0xfb65e961e24bc567,0x4b0d167b6c7b61e9,0x61a40a4944924924,0x9251249249aff124,0x9970683462c35dc0,0xac40dc08e40fd128,0x14ca69fcb5229209,0xb2924024924d6f89,0x24a04a2e5d53e98f,0x411a69a6b59d364a,0xf15dad26688e96bb] := by decide +kernel
theorem a27 : R 216 5 (p [0x10,0x2981e9209a492014,0xa0aad028940a6506,0xe5a814cb2924a254,0xa4a621292f29df41,0x1a692dbee4b4d92c,0x9be4b499a2325aec,0x5145141693822a20,0x3145043608a88a1b,0x14117514362f2032,0xda8d469d704d797d,0x4e1ff53857935df9,0xf5381bba1e07e492,0xe5772bd2d1fa49a4,0x9c6dc75673c5d9e4,0xd2ecf26924b6fef2,0x713dbfbf12696139,0x6ed459a4d4e9a4b6,0x7ba1a73e9c4f74b0,0xf1a7135866d2c32d,0x9ee93da40a494492,0x4924924a04938e0d,0x681983186f78498,0x11c5da0da49a2e99,0x40a4900902836814,0x928924837020da05,0x328196845281b0da,0x6fd0469be8cfd31f,0xade7f527e88c96bb]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 221 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x5b692c76,0xf89eed419c9c75e5,0xb3ddaab2d9eed1d3,0xe24bc4f76b8cb79b,0x2d9eed7196cf76b8,0xf13dda7773938e7c,0xb67bb6a65b3d92c7,0x2e5ba1e2c3c586c3,0xe396cf78b0cb67b,0x393b0cd34f5e3303,0xb98cf5f6b34467af,0xa59ebc71f531c38d,0xfc6eeb31b79cc6ce,0x35f1ab9ec69eb31a,0x3b0c67ee319bb0dc,0x67b71acc65ee3193,0xb0c63e7b18bb0c61,0xec31839ed8669b8b,0x1981bcc76bb59a23,0x17faeceee2f71778,0xb9c5be2d7a18b3ce,0x62c7a18afcf62b76,0x1b8d862af718a9e8,0x6e3618a7e8629771,0x8a3e8628759869d8,0x617fa1b0cd371633,0x3398cd11d2e9627,0xf4989dc4de26712f,0x895c49e24711f88d,0xc45e22710f885c41,0xe2070ff87dc3de1e,0x70ef9a6e2c6605f3,0x19a230eb9ad96426,0x1cf09acd93984d90,0x9b3492db6426c365,0xc6136426ce2cb6d6,0x6cb8db6c84db7892,0x136184d861309e2c,0x361871e9099a69df,0xc66057319dfe9677,0xf499dfc467f75d92,0x4d21bfa49a49c6dc,0x4f6486df12692692,0x4b64e27b25c78934,0xa2cb64bc5664b0d7,0xd3496cf6b30d3d38,0x9ee961dcd86c334d,0x3d78cc06e633d7a4,0xd59e233d7aecf5e6,0xb2cfa19f09b2130c,0xbb27309b3892db64,0x26c84d86cb8c26ce,0x2c365b6cb6c31ecb,0x8db6db25921361b0,0xc30e136184c278b0,0xd8617f09dcd86c33,0x4d3bfa6c05e633bf,0xa4ceff4b3bfae5cf,0xef4b0bb85bc2ce63,0xaf8ac2ae14f0a38,0x4fc26e12f093847c,0x22e6843cc61073db,0x83fc1ee0ef073837,0xc1ae0cf06382fcd0,0x5b98c15ebd705398,0xc13e2b04b98c11eb,0xa704381fc0ee06f0,0x33817c0ae04f0238,0xfcd01b80bc04e68,0x7f76017007801cd] := by decide +kernel
theorem a1 : Q 8 [0x925b64,0xa7a436db619249f3,0x93a95f125b6db6db,0x6db6b36db8db6dbc,0x5b6db71f4db6dbc4,0x96db6f1599ec65ed,0xb6db0db6c3c4f74a,0xcf16d9a69fdc660b,0x7319fdd267f724b9,0xa233fbaec1041247,0x82736490ec82a364,0x125105c60b8db60b,0x2e305906d0596182,0xe3b5c67b23f82e36,0xdb8fa6cb6edf5966,0xd719ddc64ec92c9a,0x6a2bc668afb582bd,0x7ae8afb5a2bc4695,0xf5db2c84c8ee1364,0x26c91bc26c3648cf,0x490db6c84d909b21,0x361b2e3b9b2db65b,0x642761e6c8613098,0x4d8613619c9d86c3,0x10384e96dd2b3b9a,0xccd34efe3305398c,0xefe933bf88cefe6a,0xb3d7645f22bbb5c8,0x9e7a7223b6c87eab,0xf0daafc86e7a7597,0xf2db71b6dc6db6db,0x6db6db6d90bd16db,0x6db0db6e3459edb6,0xe36db6db642761a2,0xc96db6d8e7c63e29,0xf0ffb6d16db34dc5,0x8cf57ab04f8aed69,0x337274b5ddb692c8,0x3f8da7274c796ed2,0xdaced20be24bc6d2,0xda2cb7696cf76b8f,0x1b7368b25d4fa65b,0xc4b67ba18a5f12d9,0xef16196c965b59e6,0xd8669a7af19825cc,0x67af499a233d7aec,0xf5e40f4514480e8a,0xafd1ff92890f5b51,0x51a35345c64fa4a3,0x6eb6d4d126a6b31f,0xba2e321d0d17193e,0x90c964ba9f4edf6d,0xa9b8c51e492c934d,0x4af8cd2bf4b047ae,0x9d2be9369388d2bf,0x4b659098fbc26c84,0xd9099ed91f3d36b6,0xd909b2136426c365,0xc65b65b6c84db613,0x61b6c7be5bb426fb,0x7d96d874318784e9,0x9d27b09b0cd34ef,0xe3304398cefe933b,0xf88cefe69ebd76cb,0x2131eb84c79ec9cc,0x26c84d9a496db213,0x61b2e309b0d909b3,0x8b2db1e3b2e36db2,0x136de3ee2c33d8ef,0xc26c309bedf78b0d,0x8630709d21334d3b,0xfa6c0fe633bfdace,0xff6b3bfaf1cfeebb] := by decide +kernel
theorem a2 : Q 16 [0x4acc96d95,0xddb6c324adf486ca,0xce55fc496da35ca6,0xedb6db6db78b6db6,0xdb6db6f125b6b36d,0xb8db6c36dd0dc655,0x7c4f64d4db6dbc56,0x67b11bb6f16d9a69,0xfdc6610f319fdca9,0xe7f7499a233fbaec,0x12a3828cf04164a7,0xec82c824cacb0c17,0x1b2c305c64b3d82e,0x36da35ca6ec82c82,0x4b05b60b2db25fac,0xb24b1a38adc45ec9,0x2c9a6e2f178b4d84,0x1cf6f6b499a23a5a,0xed959b21329784d9,0x3984d66c949c26cd,0x24b6d965c6c309b3,0x8b2db65c6db59b25,0x1f09b6f124261361,0xe2c33d8cfc261361,0x84d8789ec26c3a42,0x669a77f1983fcc67,0x7f499dfd53e77f11,0x9fdd25e0d4c13982,0xb25176416412516,0xdacc171b2c305c76,0xb8cf650f05c6db05,0x971b0d906d05b60b,0x2dbb51659b5c6e31,0x9bb24b269a8afb5a,0x2bd6de0f731a2bfb,0x68af11a57d76cb21,0x328384d909b2133d,0xb24ffa6d6db21365,0x971b0cb6cb6d909b,0x6c26c36d93dcb768,0x4c26136184d865b6,0x1b0c44e13a42749e,0xc26c334d3bfa6c1d,0xe633bfa4cefe233b,0xf9a7af5d824ef051,0x9e082c939d905904,0x9be4eadb26b82e36,0x5860b8c867b05c6d,0xb05905971b0c860b,0x6c165b642f45eacb,0x39b71b8c43ec92c9,0xa6a2bf568af19839,0xcc68af49a2bdc5ed,0x275dda7bb4964cfc,0x6db990cb76aacb67,0xbb498f892f1b4b64,0x3b5c67bc6db9a2cb,0x76d4cb67b2592fcb,0x7896cf6c3157e25b,0x3de2c32de2c32d9e,0xee6c334d3d78cc1b,0xe633d7a49d59e233,0xd7aecf5ea9706a60,0x9cc105925bb20b20,0x928b6d660b8d971b,0xc95e0b8d96182e3,0x6d82c82c836b8cf6,0xdb0596dda8b2cdae,0x3718a9d925934d45,0x7d2d15eb6706b98d,0x15e9345788d2bfe3] := by decide +kernel
theorem a3 : Q 24 [0x32c,0x989cc3e61709b213,0x66995b6c84d86cb8,0xc26c84d925b2db64,0x26db25fa1361b26b,0xf719adc26c365c74,0xacfd357d4cd4e130,0x992c6fe2ef13384e,0x9f4d40fe2c661673,0x19a7cd2f6b499a23,0xa5aecd1e687a999f,0xccee8cf337acccce,0x7332f995cc9e4473,0x239ecc7eab31b98b,0xcc4e61f30b983cbc,0xe5df2df969cafe57,0x729f94bca2e50727,0x3933c96e4a724391,0xdc87e41f1ff8fbc7,0xae3b71bb8b9c4be1,0xcf0df867cd34d371,0x6330af8aed693344,0x74b5db2c84cc1ec9,0xcdf6136692696426,0xc84d66cb8c26ce2c,0xd2c84d87e981c26a,0xbfc490984f1599ec,0x6de13099ec26c3a4,0xf74ace9099a81f3f,0xb8cc2ae633fba4cf,0xef6b34467f75d827,0x37197fc13986cbee,0x9cd9618273b4e67,0xb2f7827304164bce,0xc9cdf6c824a21b05,0x93982c836821b054,0x6c86ed45966d39a0,0xc6cec92caccd34d5,0x98cc29e6359f6d66,0x233daed964265df0,0x9b2c96dcb5f490ca,0xcec84d909b2133db,0x2e3b9b27276426ab,0xf21b84d865d72e79,0xc9c86130984cf613,0x619c9c6be2df12b8,0x4e909d27bb9accd3,0x7169b0a398ed6933,0x44669b4b5d82e305,0x19ec971e26447658,0x609cc93d82730416,0x4b7ec82c96dcb5e4,0xea55f059059049be,0x43054ae0b246f3d3,0xa63f56591d78d5c5,0xae24f64964d34d37,0x163309f98ed69337,0x274b5d924d25a7a4,0x9a49b556fbc49a49,0xa492d9389ec971e2,0x4d2b2f2ddb8acc96,0x59fa692d9ee862cf,0xa713dd2c3c71c4f7,0x4b0cd40f9ebc6613,0x7319ebd26688cf5e,0xbb3d7d2d155d4cb2,0xe89ce52c7a2ab255,0x6b32c3a27321d0d1,0x39a28ca57f25121e,0xb6aadf64ca4a36eb,0x6aad125121f36a2a,0x3b49b55673163936,0x927b34d34f633097,0x98cf693a188cf7e3] := by decide +kernel
theorem a4 : R 32 2 (p [0x9cce6c98dd90,0x590494495982cacc,0x1641b4f60b2c3f4d,0xcecacc171b27b04f,0x7ee336f927b46a64,0x82c917ed45966da9,0x9ddc4eec92c9a81f,0x4afbf9d2be6d70bb,0x98d2be927344695f,0x4979b3cd8e0a33d9,0x61827365860a33ed,0x3d827304e67364c5,0xec82c824a2482c82,0xc83682482c915ed4,0x5966d1c38bdc4dec,0x92c9a69a6e2c6616,0xf31dad26688e96bb]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 34 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x43c41c3fc3dc,0x3bc39c37c35c33c3,0x1c2fc2dc2bc29c27,0xc25c23c21c1fc1dc,0x1bc19c17c15c13c1,0x1c0fc0dc0bc09c07,0xc05c03cd37163300,0x731dad26688e96bb]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩, ⟨.and, [11, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (45093168192749548 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127312__k13

open PEqualNP.Outside.V_meta_127312__k13 in
theorem PEqualNP.Outside.V_meta_127312__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45093168192749548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45093168192749548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h8 : b ≤ 8
  · apply ExactFront.close8u4
    exact ⟨b,u,by change b ≤ 8; omega,by change u ≤ 4; omega,run⟩
  ·
    by_cases h9 : b ≤ 9
    · apply ExactFront.close9u3
      exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
    ·
      apply ExactFront.close10u2
      exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩

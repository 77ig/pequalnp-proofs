import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128094__k13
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
def target : Nat := 18374724043691139626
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
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 8 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 7 u).words 56 (rootState 7 u).bin = true := by
      change Matrix.binateCliqueM roots 56 7 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 1) (xs := [11, 27, 31]) run (by decide +kernel)
    have two : successiveDrops target 1 [11, 27, 31] = 2 := by decide +kernel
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
  | k+1, v => match Nat.beq v 0 with | true => [] | false => T8.get dictionary (Nat.sub (Nat.land v 1023) 1) :: extras dictionary k (Nat.shiftRight v 10)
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
def B : Codebook := ⟨[], (N (N (N (L 0x13) (L 0x12698e0) (L 0x174f2e8) (L 0x154d268) (L 0xa68004) (L 0xc34704) Z Z) (N (L 0x203) (L 0x1df7594) (L 0x338e794) (L 0x2be7104) (L 0x1514b0c) (L 0xf6cb0c) Z Z) (N (L 0x17) (L 0x1e698e0) (L 0x1f6c714) (L 0x221) (L 0x1867104) (L 0x1668604) Z Z) (N (L 0x283) (L 0x174f184) (L 0x241) (L 0x174cb04) (L 0x1e68604) (L 0x176c70c) Z Z) (N (L 0x1c3) (L 0x1f6eb84) (L 0x8e1868) (L 0x1d65514) (L 0x2b8c704) (L 0x1ce3084) Z Z) (N (L 0x243) (L 0x176cb04) (L 0x59) (L 0x228f34c) (L 0x330c714) (L 0x1e6aa84) Z Z) (N (L 0x35f5d64) (L 0x1d64b24) (L 0x228eba4) (L 0x338eba4) (L 0x9b) (L 0x27f5d64) Z Z) (N (L 0x1e68004) (L 0x1fe7184) (L 0x715504) (L 0xd1) (L 0x70cba4) Z Z Z)) (N (N (L 0xb) (L 0x163) (L 0x91) (L 0x159678c) (L 0xa69244) (L 0xc35504) Z Z) (N (L 0x8b) (L 0x278f34c) (L 0x31) (L 0x3145504) (L 0x1544a04) (L 0xf6cb24) Z Z) (N (L 0x183) (L 0x147) (L 0x1f6cb44) (L 0x20cf34) (L 0x186924c) (L 0x166aaa4) Z Z) (N (L 0x53) (L 0x1e6cb04) (L 0x70ca24) (L 0x174cb24) (L 0x1e68824) (L 0x176c714) Z Z) (N (L 0x2b) (L 0x1e69864) (L 0xa6924c) (L 0x1d65544) (L 0x2b8e714) (L 0x1d64a0c) Z Z) (N (L 0x174d268) (L 0x1f6c704) (L 0xa7) (L 0x2687144) (L 0x34f1d34) (L 0x1e6cb0c) Z Z) (N (L 0x2ba68e0) (L 0xa0c714) (L 0x330cb24) (L 0x359470c) (L 0x109) (L 0x3104b0c) Z Z) (N (L 0x1de7184) (L 0x1ffefb4) (L 0x787144) (L 0x153) (L 0x714444) Z Z Z)) (N (N (L 0x23) (L 0x213) (L 0xb3) (L 0x1668a04) (L 0xb25d64) (L 0xe698e0) Z Z) (N (L 0x4b) (L 0x1d64b04) (L 0x45) (L 0x31e5d34) (L 0x1547084) (L 0x124c704) Z Z) (N (L 0x715544) (L 0xb248e0) (L 0x2795544) (L 0x70cb04) (L 0x1c698e0) (L 0x174c268) Z Z) (N (L 0x151470c) (L 0xa1) (L 0xa69864) (L 0x174f18c) (L 0x1e6cb24) (L 0x1864b04) Z Z) (N (L 0x303) (L 0x1547104) (L 0xb45514) (L 0x1d6eb84) (L 0x2ba68f0) (L 0x1d67184) Z Z) (N (L 0x1d658e0) (L 0x615544) (L 0xc1) (L 0x26f9e68) (L 0x359670c) (L 0x1f6eb8c) Z Z) (N (L 0x415544) (L 0x1e68a24) (L 0x35) (L 0x37f5d64) (L 0x4b0c) (L 0x31860e0) Z Z) (N (L 0x1e69044) (L 0x359678c) (L 0xb07144) (L 0x20f34c) (L 0x747184) Z Z Z)) (N (N (L 0x7) (L 0xf35d64) (L 0x10f) (L 0x1d67144) (L 0xb27104) (L 0xf3470c) Z Z) (N (L 0xc3) (L 0x1a3) (L 0x1047104) (L 0x351470c) (L 0x154f38c) (L 0x124ca04) Z Z) (N (L 0x123) (L 0x1d6cb04) (L 0x2ae7144) (L 0xa69cf0) (L 0x1d34704) (L 0x174c70c) Z Z) (N (L 0x70cb24) (L 0x2b87144) (L 0xf34704) (L 0x176cb24) (L 0x1fe6b84) (L 0x1868ae8) Z Z) (N (L 0x403) (L 0x2ee9e68) (L 0x1045514) (L 0x1de7194) (L 0x30e1864) (L 0x1de3084) Z Z) (N (L 0x1f6cb0c) (L 0x824b0c) (L 0x141470c) (L 0x278c704) (L 0x35e5d34) (L 0x2007144) Z Z) (N (L 0x2787144) (L 0x30e1868) (L 0x51) (L 0x37fefb4) (L 0x24b0c) Z Z Z) (N (L 0x174f38c) (L 0x25) (L 0xbe7104) (L 0x705544) (L 0x78f34c) Z Z Z)) (N (N (L 0x43) (L 0x2be7144) (L 0x193) (L 0x1f6c70c) (L 0xb27144) (L 0xf34714) Z Z) (N (L 0x113) (L 0x707144) (L 0x1524b0c) (L 0x39) (L 0x174cb0c) (L 0x1268824) Z Z) (N (L 0x47) (L 0x141) (L 0x2ae9e68) (L 0xb0c614) (L 0x1d64a04) (L 0x174ca04) Z Z) (N (L 0x27) (L 0x121) (L 0x174f30c) (L 0x1864a04) (L 0x1ffcf34) (L 0x18e0004) Z Z) (N (L 0x33) (L 0x2087144) (L 0x124f38c) (L 0x1df7514) (L 0x310c714) (L 0x1de6784) Z Z) (N (L 0xf) (L 0x36f9e68) (L 0x1447184) (L 0x278cb04) (L 0x35e5d64) (L 0x2707144) Z Z) (N (L 0x223) (L 0x61) (L 0xcb) (L 0x67) (L 0x45514) Z Z Z) (N (L 0x1b) (L 0x18b) (L 0xf15544) (L 0x70f144) (L 0x8e7144) Z Z Z)) (N (N (L 0x83) (L 0x383) (L 0x1545068) (L 0x1f6cba4) (L 0x1044a04) (L 0xf35514) Z Z) (N (L 0x1f6cb04) (L 0x2b8c714) (L 0x1865d34) (L 0x89) (L 0x176c704) (L 0x1504b0c) Z Z) (N (L 0x143) (L 0xf35544) (L 0x334d268) (L 0xef9e68) (L 0x1d66b84) (L 0x174ca0c) Z Z) (N (L 0x10b) (L 0x1d64b0c) (L 0x31e5d64) (L 0x1865504) (L 0x228f144) (L 0x1c658e0) Z Z) (N (L 0x3145514) (L 0x3145534) (L 0x1865514) (L 0x1f6eba4) (L 0x3144614) (L 0x1de7144) Z Z) (N (L 0xe3) (L 0x20b) (L 0x154718c) (L 0x2ee1c68) (L 0x37fcf34) (L 0x270cb24) Z Z) (N (L 0x20cb24) (L 0x343) (L 0x181) (L 0x73) (L 0x47184) Z Z Z) (N (L 0x1047184) (L 0x2c3) (L 0xf35504) (L 0x735d64) (L 0xb0c704) Z Z Z)) (N (N (L 0x103) (L 0x2b8e794) (L 0x28e1868) (L 0x27974f0) (L 0x1247184) (L 0xf36cf0) Z Z) (N (L 0x87) (L 0x2ef9e68) (L 0x1d24b0c) (L 0xd3) (L 0x176cb0c) (L 0x1544a84) Z Z) (N (L 0xb0c714) (L 0xc7) (L 0x338c714) (L 0x1269cf0) (L 0x1de7104) (L 0x174e784) Z Z) (N (L 0x1547184) (L 0x2fb6cf0) (L 0x1a1) (L 0x18e2084) (L 0x2ae9668) (L 0x1c6cb04) Z Z) (N (L 0x1d65868) (L 0xf34cf0) (L 0x1f6cb84) (L 0x228c714) (L 0x318e794) (L 0x1e68a0c) Z Z) (N (L 0x20c714) (L 0xbe7144) (L 0x18e28a4) (L 0x3045514) (L 0x55) (L 0x27964f0) Z Z) (N (L 0x278f144) (L 0xa69044) (L 0x60cb24) (L 0xab) (L 0x20cb04) Z Z Z) (N (L 0x35f5d34) (L 0x7144) (L 0x124f184) (L 0x74d268) (L 0xb268e0) Z Z Z)) (N (N (L 0x93) (L 0x207) (L 0x3165d34) (L 0x2ae5544) (L 0x124cb04) (L 0xf6cb04) Z Z) (N (L 0x63) (L 0x278eba4) (L 0x1d6cb24) (L 0x151) (L 0x176eba4) (L 0x154f184) Z Z) (N (L 0xa3) (L 0x1e68a04) (L 0x35f4f34) (L 0x151460c) (L 0x1de7594) (L 0x174f084) Z Z) (N (L 0x1f6cb24) (L 0x1d6cb0c) (L 0x715444) (L 0x1d64a24) (L 0x2af9e68) (L 0x1c6cb0c) Z Z) (N (L 0x107) (L 0x1d658e8) (L 0x2b8f34c) (L 0x228e794) (L 0x319678c) (L 0x1e68b04) Z Z) (N (L 0x41470c) (L 0x1269864) (L 0x18e7184) (L 0x3144714) (L 0x85) (L 0x27e7144) Z Z) (N (L 0x187) (L 0x1869ef8) (L 0x70c268) (L 0xcd) (L 0x2698e0) Z Z Z) (N (L 0xa698e0) (L 0x70f34c) (L 0x1545268) (L 0x8e1864) (L 0xb47184) Z Z Z)))⟩
def E : T8 := (N (N (N (N (L 0xffff0000ffff) (L 0xf0f0fff0f0f0fcf0) Z Z Z Z Z Z) (N (L 0xffff0000ff000000) (L 0xffffffff0000f000) Z Z Z Z Z Z) (L 0xffaaffaa00000000) (L 0xff00ffaaff00ffaa) (L 0xff00ff) (L 0xfafafafa00000000) (L 0xeeee0000eeee) (L 0xf0f0f0f0f000f00)) (N (N (L 0xffffff00ffffff) (L 0xfcf0fcf0cc00cc00) Z Z Z Z Z Z) (N (L 0xffffccc0ffffccc0) (L 0xffffffff0c0c0c0c) Z Z Z Z Z Z) (L 0xc0ccccc0c0ccccc) (L 0xfffffff0f0f0f0f0) (L 0xcccccccccccc) (L 0xff550000ff550000) (L 0xff0000000000) (L 0x1115333f1115333f)) (N (N (L 0xfffffffff0f0f0f0) (L 0xff00ff005500ff00) Z Z Z Z Z Z) (N (L 0xcccc0000cccc0000) (L 0xffffffffaaaaffff) Z Z Z Z Z Z) (L 0xff33ff33ff33ff33) (L 0xff00ff00) (L 0xff77ff00ff77ff) (L 0xfff0ccc0fff0ccc0) (L 0xffcc0000ffcc) (L 0x5550fff05550fff0)) (N (N (L 0xffffcccccccccccc) (L 0xff55ffff5555ffff) Z Z Z Z Z Z) (L 0xfafaaaaafafaaaaa) (L 0xfff0fff0fff0fff) (L 0xff00ff00000000) (L 0x1111333311113333) (L 0xffff0f0f00000f0f) (L 0xf000f030f030f) (L 0xa0a0a0a000000000)) (N (N (L 0xffff0f0fffff) (L 0xffcc0000ffcc0000) Z Z Z Z Z Z) (L 0xffffffffcc00cc00) (L 0xf0fffffff0ffffff) (L 0xaaaaffff0000ffff) (L 0x55555555ffffffff) (L 0xfffffff0fffffff0) (L 0x5fffff005fffff) (L 0xaaaaaaaa0a0aaaaa)) (N (N (L 0xeeaaeeaaeeaaeeaa) (L 0xffff0000ffff0f0f) Z Z Z Z Z Z) (L 0x3f3f3f3f3f3f3f3f) (L 0xffffffff0000f0f0) (L 0xfcccccccfccccccc) (L 0xaaaa8888aaaa8888) (L 0xfffffffff0f00000) (L 0xff00ff00ffffff) (L 0xc0c0ffc0c0c0ffc0)) (N (N (L 0xffffffffff00ff00) (L 0xffff8800ffff8800) Z Z Z Z Z Z) (L 0xffffffffaaaaaaaa) (L 0xaa22aa22aa22aa) (L 0xff00ffccff00ffcc) (L 0xccccccccffffffff) (L 0x3f3f3f3f) (L 0xffffff0000ffff) (L 0xccffccccccffcccc)) (N (N (L 0xa0a0a0a0a0a0a0a0) (L 0xffffff003300ff00) Z Z Z Z Z Z) (L 0xcccccccc00000000) (L 0x8800880088008800) (L 0xffff0f0fffff0f0f) (L 0xf0a0a0a0f0a0a0a0) (L 0x33330000ffff) (L 0x505ffff0505ffff) (L 0xf000f00000000000))) (N (N (N (L 0xffff000000000000) (L 0xf0f0ffff0000ffff) Z Z Z Z Z Z) (N (L 0xffffffff0f0f0f0f) (L 0xffffffff0000fafa) Z Z Z Z Z Z) (L 0xffaaffaaffaaffaa) (L 0xffc0ffc0ffc0ffc0) (L 0xffffff) (L 0xfafafafaf0f0f0f0) (L 0xf0000000f000) (L 0xf0f0f0f0f0fffff)) (N (N (L 0xfffff0f0f0f0f0f0) (L 0xfcfcf0f0f0f0f0f0) Z Z Z Z Z Z) (N (L 0xffffffff0000aaaa) (L 0xffffffff0f000f00) Z Z Z Z Z Z) (L 0xf0f0f0f00000000) (L 0xffffffff00000f0f) (L 0xffff0000ff00) (L 0xffaa000000000000) (L 0xff000000cc00) (L 0x115533ff115533ff)) (N (N (L 0xffffffff) (L 0xff00ff005f005f00) Z Z Z Z Z Z) (N (L 0xffffcc00cc00cc00) (L 0xffffffffcccc0000) Z Z Z Z Z Z) (L 0xffaaff00ffaaff00) (L 0xff0000ffff) (L 0xffffff33ffffff) (L 0xfff0fff000000000) (L 0xfff00000ff00) (L 0x555555555555ffff)) (N (N (L 0xffffff00ffffff00) (L 0xff55ffffff55ffff) Z Z Z Z Z Z) (L 0xff00aa00ff00aa00) (L 0x3300ff003300ff00) (L 0xa0a0a0a0a0a0a0a) (L 0x11ff33ff11ff33ff) (L 0xffff555555555555) (L 0xf000f333f333f) (L 0xaa00aa0088008800)) (N (N (L 0x333f333f333f333f) (L 0xfff00000ff000000) Z Z Z Z Z Z) (L 0xffffffffccc0ccc0) (L 0xfaf0faf0faf0faf0) (L 0xcc00ccc0cc00ccc0) (L 0x5f005f005f005f00) (L 0xffffffff0000aa00) (L 0xaa00aa22aa22aa) (L 0xaaaaaaaa88888888)) (N (N (L 0xf0fffff0f0fffff) (L 0xffff00ffffff33ff) Z Z Z Z Z Z) (L 0xaaaa000000000000) (L 0xaaaaaaaa) (L 0xff0000000f000000) (L 0xaaaaaaaaa0a0a0a0) (L 0xfffffffffff0fff0) (L 0xff00ff0fff0fff) (L 0xc0c0ffffc0c0ffff)) (N (N (L 0xffffffff0000ff00) (L 0xffffaaaa0a0aaaaa) Z Z Z Z Z Z) (L 0xaaaaaaaaaaaa) (L 0xaaaaaa00aaaaaa) (L 0xff0fff0f0f0f0f0f) (L 0xccccffccccccffcc) (L 0x5555ffff) (L 0x20a22aa020a22aa) (L 0xccffffffccffffff)) (N (N (L 0xfcf0fcf0fcf0fcf0) (L 0xffffff00cccccc00) Z Z Z Z Z Z) (L 0xe0e0e0e0e0e0e0e0) (L 0xaaaaaa00aaaaaa00) (L 0xffffaa00ffffaa00) (L 0xf0f0000000000000) (L 0x333f0f0f333f) (L 0x505ffff0f0fffff) (L 0xf000fffff000ffff))) (N (N (N (L 0xff000000ff000000) (L 0xf0fff0fff3fff3ff) Z Z Z Z Z Z) (N (L 0xf0f0f0f000000000) (L 0xffffffff0000fcfc) Z Z Z Z Z Z) (L 0xffffaaaa00000000) (L 0xffcccccccccccccc) (L 0x33333333) (L 0xfc00cc00fc00cc00) (L 0xf0ff0000f0ff) (L 0xf0f0f0f3f3f3f3f)) (N (N (L 0xfff0fff0fff0fff0) (L 0xfcfcfcfc00000000) Z Z Z Z Z Z) (N (L 0x333f0000333f) (L 0xffffffff0f0f0000) Z Z Z Z Z Z) (L 0x4444cccc4444cccc) (L 0xffffffff000033ff) (L 0xffff000fffff) (L 0xffaaaaaa00000000) (L 0xff003300ff00) (L 0x11ff11ff33ff33ff)) (N (N (L 0xaaaa0000aaaa0000) (L 0xff00ff00cc000000) Z Z Z Z Z Z) (N (L 0xffffff0000000000) (L 0xffffffffccccffff) Z Z Z Z Z Z) (L 0xfff0f0f0f0f0f0f0) (L 0xf0000000f00) (L 0x303333303033333) (L 0xffff00000f0f0000) (L 0xffff0000aaaa) (L 0x555555555f5f5f5f)) (N (N (L 0xf0f0c0c0f0f0c0c0) (L 0xffa00000ffa00000) Z Z Z Z Z Z) (L 0xffff) (L 0xaaa0aaa0aaa0aaa0) (L 0xf0f000f0f0f000f) (L 0x1f1f3f3f1f1f3f3f) (L 0xffff8888ffff8888) (L 0xf333f000f333f) (L 0xaa00aaaa0000aaaa)) (N (N (L 0xaa00aa00aa00aa00) (L 0xfff0fff0ccc0ccc0) Z Z Z Z Z Z) (L 0xcc000000cc00) (L 0xff55ff55ff55ff55) (L 0xcc80cc80cc80cc80) (L 0x77ff77ff77ff77ff) (L 0xffffffff0000fff0) (L 0xaa22aa00aa22aa) (L 0xaaaaaaaaaaaa0000)) (N (N (L 0x5555ffff5555ffff) (L 0xffff030fffff030f) Z Z Z Z Z Z) (L 0xeeeeeeeeeeeeeeee) (L 0xff000000ff) (L 0xff000000ffff0000) (L 0xaaaaaaaaaa00aa00) (L 0xaaaa) (L 0xff00ff33ffffff) (L 0xcc00cc000000cc00)) (N (N (L 0xaaaaaaaa00000000) (L 0xffffaaaaffff0000) Z Z Z Z Z Z) (L 0xffff00000000) (L 0x30f030f030f030f) (L 0xffaaaaaaaaaaaaaa) (L 0xdd55dd55dd55dd55) (L 0x5f5f5f5f) (L 0x2aa22aa02aa22aa) (L 0xececccccececcccc)) (N (N (L 0xff00ff000f000f00) (L 0xffffff00ffff0c00) Z Z Z Z Z Z) (L 0xeaeaeaeaeaeaeaea) (L 0xaaaaffffaaaaffff) (L 0xffffaaaafafaaaaa) (L 0xf0f0ccc0f0f0ccc0) (L 0x3f0000003f00) (L 0xccccccc0ccccccc) (L 0xf0f08080f0f08080))) (N (N (N (L 0xffffffff0000ffff) (L 0xf5f55555f5f55555) Z Z Z Z Z Z) (N (L 0xa0aaaaa0a0aaaaa) (L 0xffffffff0000ffaa) Z Z Z Z Z Z) (L 0xffffaaaaffffaaaa) (L 0xfff0ff00fff0ff00) (L 0x333f333f) (L 0xfcfc0000fcfc0000) (L 0xfaf00000faf0) (L 0xf0f0f0fffffffff)) (N (N (L 0xff00ff00ff00ff) (L 0xfcfcfcfccccccccc) Z Z Z Z Z Z) (N (L 0x8888888888888888) (L 0xffffffff0f0fffff) Z Z Z Z Z Z) (L 0x5500ff005500ff00) (L 0xffffffff55555555) (L 0xffff33ffffff) (L 0xffaaaaaaffaaaaaa) (L 0xff330000ff33) (L 0x22aaaaaa22aaaaaa)) (N (N (L 0xffff0000f0f00000) (L 0xff00ff00ff00cc00) Z Z Z Z Z Z) (N (L 0xff00fff0ff00fff0) (L 0xffffffffffffcccc) Z Z Z Z Z Z) (L 0xffffffff00ffffff) (L 0xcccc0c0ccccc) (L 0x303ffff0303ffff) (L 0xffff0000a0a00000) (L 0xffff0000cccc) (L 0x555577ff555577ff)) (N (N (L 0xeeeaeeeaeeeaeeea) (L 0xffaa0000ff000000) Z Z Z Z Z Z) (L 0xf0f0f0f0f0f) (L 0xcc00cccccc00cccc) (L 0xfffffff0fffffff) (L 0x22aa000022aa0000) (L 0xffffaaaa0000aaaa) (L 0xfffff00ffffff) (L 0xaa00ff00aa00ff00)) (N (N (L 0xff00ffffff00ffff) (L 0xfff0fffffff0ffff) Z Z Z Z Z Z) (L 0xfffff000fffff) (L 0xffa0ffa0ffa0ffa0) (L 0xeecccccceecccccc) (L 0xa2aaa2aaa2aaa2aa) (L 0xffffffff0055ffff) (L 0xaaffaa00aaffaa) (L 0xaaaaeeaaaaaaeeaa)) (N (N (L 0xffffcc00ffffcc00) (L 0xffff03ffffff03ff) Z Z Z Z Z Z) (L 0xfafafafafafafafa) (L 0x333333333333) (L 0xff000f000f000f00) (L 0xc0c0c0c0f0f0f0f0) (L 0xff00) (L 0xff33ff00ffffff) (L 0xcc00cc000c000c00)) (N (N (L 0xffffffffffff) (L 0xffffccc0f0f0ccc0) Z Z Z Z Z Z) (L 0xc0c0c0c0c0c0c0c) (L 0x3ff03ff03ff03ff) (L 0xffccffcccccccccc) (L 0xe0e0c0c0e0e0c0c0) (L 0xffffcccc) (L 0x300ff000300ff00) (L 0xee00ee00cc00cc00)) (N (N (L 0xfff00000fff00000) (L 0xffffff00ffff0f00) Z Z Z Z Z Z) (L 0xee00ee00ee00ee00) (L 0xcc00ff00cc00ff00) (L 0xffffc0c0f0f0c0c0) (L 0xf0ff0000f0ff0000) (L 0x55550000ffff) (L 0xe0a2e2a0e0a2e2a) (L 0xf0f0f0f00000f0f0))) (N (N (N (L 0xcc00cc00cc00cc00) (L 0xfafa0000f0f00000) Z Z Z Z Z Z) (N (L 0xfffff0f0fffff0f0) (L 0xffffffff0000ffcc) Z Z Z Z Z Z) (L 0xffffc0c0ffffc0c0) (L 0xffff0000cc000000) (L 0xf0f0f0f0) (L 0xfcfccccccccccccc) (L 0xfafa0000fafa) (L 0xf0f7f7f0f0f7f7f)) (N (N (L 0xff00ff0000000000) (L 0xfefeccccfefecccc) Z Z Z Z Z Z) (N (L 0xff00cc00cc00cc00) (L 0xffffffff0fff0fff) Z Z Z Z Z Z) (L 0xaa000000aa000000) (L 0xffffffff5555ffff) (L 0x55ffff0055ffff) (L 0xffaaffaaff00ff00) (L 0xff550000ff55) (L 0x333333ff33ff33ff)) (N (N (L 0x33ff33ff33ff33ff) (L 0xff00ffaa0000aaaa) Z Z Z Z Z Z) (L 0xffaa0000ffaa0000) (L 0xfffffffff0f0ffff) (L 0xf0f0f0f0f0f0) (L 0x3ff33ff03ff33ff) (L 0xffff0000ffffffff) (L 0xffff3333ffff) (L 0x5555ffff5f5fffff)) (N (N (L 0xf0f0f0f) (L 0xffaaffaa0000ffaa) Z Z Z Z Z Z) (L 0xaa000000aa00) (L 0xcccccc00cccccc00) (L 0x3f3f00003f3f0000) (L 0x3333000033330000) (L 0xffffcc0000000000) (L 0x33ffff0033ffff) (L 0xaa00ffff0000ffff)) (N (N (L 0xff00cc00ff00cc00) (L 0xffff00000000ffff) Z Z Z Z Z Z) (L 0xff33ff00ff33ff) (L 0xffccccccffcccccc) (L 0xeeee0000eeee0000) (L 0xaa00aa0000000000) (L 0xffffffffa0a0a0a0) (L 0xaaffff00aaffff) (L 0xaaaaffaaaaaaffaa)) (N (N (L 0xfff0fff0f0f0f0f0) (L 0xffff0c000c000c00) Z Z Z Z Z Z) (L 0xfcfcfcfcfcfcfcfc) (L 0x33ff33ff33ff) (L 0xff000f00ff000f00) (L 0xcc000000cc000000) (L 0xa0a0a0a) (L 0xff3fff00ff3fff) (L 0xcccc000000000000)) (N (N (L 0x222a222a222a222a) (L 0xffffcccceeeecccc) Z Z Z Z Z Z) (L 0x3333ffff3333ffff) (L 0xa0a2a2a0a0a2a2a) (L 0xfff0fff0fcf0fcf0) (L 0xee00cc00ee00cc00) (L 0xff333333ff) (L 0x30f030f33ff33ff) (L 0xeeaacc00eeaacc00)) (N (N (L 0xffffffffffff0000) (L 0xffffffff00003333) Z Z Z Z Z Z) (L 0xf0a0f0a0f0a0f0a0) (L 0xf000ff00f000ff00) (L 0xffffcccc0000cccc) (L 0xfaaaaaaafaaaaaaa) (L 0x555555555555) (L 0xe0aeeea0e0aeeea) (L 0xf0f0f0f0c0c0c0c0))) (N (N (N (L 0xf0f0f0f0f0f0f0f) (L 0xfafaaaaaaaaaaaaa) Z Z Z Z Z Z) (N (L 0x33ff000033ff) (L 0xffffffff00f0f0f0) Z Z Z Z Z Z) (L 0xffffff000000ff00) (L 0xffff0000fff00000) (L 0xff000033ff) (L 0xff000000cc000000) (L 0xfc000000fc00) (L 0xfff00000fff0000)) (N (N (L 0xffffccccffffcccc) (L 0xff00c000ff00c000) Z Z Z Z Z Z) (N (L 0xffffff00ff00ff00) (L 0xffffffff5f5f5f5f) Z Z Z Z Z Z) (L 0xccccffffccccffff) (L 0xffffffffff000000) (L 0xf0fff000f0fff0) (L 0xffccff00ffccff00) (L 0xffa00000ffa0) (L 0x33ff33ff00000000)) (N (N (L 0xf0f0fff0f0f0fff0) (L 0xff00ffcc0000cccc) Z Z Z Z Z Z) (L 0xf0f00000f0f0) (L 0xf0f00000f0f) (L 0xf000f0f0f0f0f) (L 0xa000a000a000a00) (L 0xffff000fffff000f) (L 0xffff333fffff) (L 0x55ff55ff77ff77ff)) (N (N (L 0x22aa22aa22aa22aa) (L 0xffaaffff0000ffff) Z Z Z Z Z Z) (L 0xff00000000000000) (L 0xf0000000f0000000) (L 0x55ff55ff55ff55ff) (L 0x3333333300000000) (L 0xffffcc00fcf0cc00) (L 0x33ffff00ffffff) (L 0xaaaa0000a0a00000)) (N (N (L 0xfcfcccccfcfccccc) (L 0xffff00000c0c0000) Z Z Z Z Z Z) (L 0xff33ff33ff33ff) (L 0xffff0000aaaa0000) (L 0xf0f0f0f0ffffffff) (L 0xaa00aaaaaa00aaaa) (L 0xffffffffaa00aa00) (L 0xf000f0f0f0f0f0) (L 0xaaaaffff00000000)) (N (N (L 0xffffaaaaaaaaaaaa) (L 0xffff333333333333) Z Z Z Z Z Z) (L 0xffccffccffccffcc) (L 0x3f3f00003f3f) (L 0xff008800ff008800) (L 0xcc888888cc888888) (L 0xf0fffff) (L 0xffff0000ffff00) (L 0xcccccc00cc00cc00)) (N (N (L 0xff00ffff0000ffff) (L 0xffffccccffff0000) Z Z Z Z Z Z) (L 0xaaaaaaaa0000aaaa) (L 0xc000c000c000c00) (L 0xfff0fff0ff00ff00) (L 0xeeaaaaaaeeaaaaaa) (L 0xf0f0000ffff) (L 0x30f33ff030f33ff) (L 0xeeeaccc0eeeaccc0)) (N (N (L 0xfff00000fff0) (L 0xffffffff00003f3f) Z Z Z Z Z Z) (L 0xf0f0a0a0f0f0a0a0) (L 0xf0fff0fff0fff0ff) (L 0xffffff00ffff0000) (L 0xfaf0faf0f0f0f0f0) (L 0x77ff000077ff) (L 0xf000f000c000c00) (L 0xf0f0f0f0f0f00000))) (N (N (N (L 0xff000000ff00) (L 0xfc00fc00cc00cc00) Z Z Z Z Z Z) (N (L 0xff00ff33ff33ff) (L 0xffffffff0a0a0a0a) Z Z Z Z Z Z) (L 0xffffffff0000cccc) (L 0xffff0f00ffff0f00) (L 0x33ff030f33ff) (L 0xff00ff00cc00ff00) (L 0xfcf00000fcf0) (L 0x1100ff001100ff00)) (N (N (L 0x3333333333333333) (L 0xff00cc00ff000000) Z Z Z Z Z Z) (N (L 0xff00ff000000ff00) (L 0xffffffff88888888) Z Z Z Z Z Z) (L 0xf0f0fcf0f0f0fcf0) (L 0xf0f0000) (L 0xff00ffffffffff) (L 0xffccffcc00000000) (L 0xffaa0000ffaa) (L 0x33ffffff33ffffff)) (N (N (L 0xff00ff00cc00cc00) (L 0xff00ffff00000000) Z Z Z Z Z Z) (L 0xffff00ffffff) (L 0x333300003333) (L 0xf0f0f000f0f0f) (L 0xaaaaaaa0aaaaaaa) (L 0xffff00aaffff00aa) (L 0xffff5555ffff) (L 0x5f5fffff5f5fffff)) (N (N (L 0xaaaa0000aaaa) (L 0xffc00000ffc00000) Z Z Z Z Z Z) (L 0xfff0f0f0fff0f0f0) (L 0xf0f000f0f0f000f0) (L 0x55ffffff55ffffff) (L 0x333333ff333333ff) (L 0xffffff00ffffcc00) (L 0x3fffff003fffff) (L 0xaaaa8800aaaa8800)) (N (N (L 0xffff00ffffff00ff) (L 0xffff00000f000000) Z Z Z Z Z Z) (L 0xf0f00000f0f0000) (L 0xffff0f0f0f0f0f0f) (L 0xf3fff3fff3fff3ff) (L 0xaa00ffffaa00ffff) (L 0xffffffffc0c0c0c0) (L 0xf0f0f000f0f0f0) (L 0xaaffffffaaffffff)) (N (N (L 0xf000f000f000f00) (L 0xffff33ff33ff33ff) Z Z Z Z Z Z) (L 0xfff0fff0f0f0fff0) (L 0xf000f000f000f) (L 0xff00ff00aa00aa00) (L 0xccccccc0ccccccc0) (L 0xfff0fff) (L 0xffffff00000000) (L 0xcccccccccc00cccc)) (N (N (L 0xffff0000) (L 0xfffff000fffff000) Z Z Z Z Z Z) (L 0xcc88cc88cc88cc88) (L 0xf0000000f000000) (L 0xffff0000ccc00000) (L 0xeeeecccccccccccc) (L 0xfff00000fff) (L 0x3ff03ff33ff33ff) (L 0xeeeeaaaaaaaaaaaa)) (N (N (L 0xc0c0c0c0c0c0c0c0) (L 0xffffffff0000cc00) Z Z Z Z Z Z) (L 0xfafaf0f0f0f0f0f0) (L 0xff00f000ff00f000) (L 0xffffffff00ff00ff) (L 0xfafa0000fafa0000) (L 0xaaa00000aaa0) (L 0xf00ffff0f00ffff) (L 0xf0f0f0f0f0f0c0c0))) (N (N (N (L 0xccc0ccc0ccc0ccc0) (L 0xfcf0cc00fcf0cc00) Z Z Z Z Z Z) (N (L 0xf0f0fffff0f0ffff) (L 0xffffffff0a0aaaaa) Z Z Z Z Z Z) (L 0xff000000ff0000) (L 0xffff33ffffff33ff) (L 0x3f3f0f0f3f3f) (L 0xff00ff00f000f000) (L 0xfcfc0000fcfc) (L 0x1111ffff1111ffff)) (N (N (L 0x5555555555555555) (L 0xff00ff000f00ff00) Z Z Z Z Z Z) (N (L 0xffffcccc00000000) (L 0xffffffffaaaa0000) Z Z Z Z Z Z) (L 0xff00ff00ff000000) (L 0x33ff33ff) (L 0xff0fff00ff0fff) (L 0xffccffccff00ff00) (L 0xffc00000ffc0) (L 0x44cccccc44cccccc)) (N (N (L 0xf0f00000f0f00000) (L 0xff00ffffff00ff00) Z Z Z Z Z Z) (L 0xf000f000f000f000) (L 0xcc00cc00cc00cc) (L 0xcccccc00cccccc) (L 0xf00ff000f00ff00) (L 0xffff00ccffff00cc) (L 0xffff5f5fffff) (L 0xa0a00000a0a00000)) (N (N (L 0xeeeecccceeeecccc) (L 0xffcc0000ff000000) Z Z Z Z Z Z) (L 0xfffff0f000000000) (L 0xf0f0faf0f0f0faf0) (L 0x5f5f5f5f5f5f5f5f) (L 0x3f003f003f003f00) (L 0xfffffff0f0f0fff0) (L 0x55ffff00ffffff) (L 0xaaaaaaaa0a0a0a0a)) (N (N (L 0xffffffffcccccccc) (L 0xffff0000cccc0000) Z Z Z Z Z Z) (L 0x2a2a2a2a2a2a2a2a) (L 0xffff5555ffff5555) (L 0xfa00fa00fa00fa00) (L 0xaaaa22aaaaaa22aa) (L 0xfffffffff000f000) (L 0xff0000ffff0000) (L 0xafafafaf0f0f0f0f)) (N (N (L 0xf0f3f3f0f0f3f3f) (L 0xffff5555f5f55555) Z Z Z Z Z Z) (L 0xffffccccfcfccccc) (L 0xaa00aa00aa00aa) (L 0xff00ff00ffffffff) (L 0xcccccccc0000cccc) (L 0x3333ffff) (L 0xffffff0000ff00) (L 0xccccffff0000ffff)) (N (N (L 0xcccc0000cccc) (L 0xfffff0f0ffff0000) Z Z Z Z Z Z) (L 0xcccc8888cccc8888) (L 0x33ff000033ff0000) (L 0xffff00ff00000000) (L 0xeeeeeeee00000000) (L 0x22aa000022aa) (L 0x50505050f0f0f0f) (L 0xeeeeeeeecccccccc)) (N (N (L 0xaaaa0a0aaaaa) (L 0xffffffff0000eeee) Z Z Z Z Z Z) (L 0xfc00fc00fc00fc00) (L 0xff00ff000c000c00) (L 0xffffffffff00ffff) (L 0xfafaeaeafafaeaea) (L 0xee000000ee00) (L 0xf0f0f000f0f0f00) (L 0xf0f0fff0f0f0f0f0))))
def p8u4d0 := pageBank E 12 1 9 (L 0x1fc)
def p8u4d1 := pageBank E 11 11 14 (L (p [0x4fc1ff,0x25fb93ec3fb0ded9,0xfb66ecddb7fae1f3]))
def p8u4d2 := pageBank E 10 56 25 (N (L (p [0x3c01,0xf51e00da8f033d47,0x819aa3c06e504083,0xcc3043e68025f240,0x12792000fc90006e,0x48019f2400cd9200,0x3749003fc40001fa])) (L (p [0x3012,0x5d1800ee8c006740,0x19fa08066d86037,0x6c604bb43024da18,0x1ed0c00d686033b,0x430199a080f75860,0x7facf04bd47824ea])) (L (p [0x7,0xfd82097e81049f42,0x27b0407bd82095,0xe81048f40003fa0c,0xcdd8013fecc049f,0x46003fa3001bd040,0x62ee7033766025ba])) (L (p [0x347d8004fec3049f,0x6006efb0012fd040,0x9ec0011f618037b])) Z Z Z Z)
def p8u4d3 := pageBank E 9 90 35 (N (L (p [0x4041e4182,0xdc8004007f908,0x800272400101ee4,0x1820066c8009c10f,0x90408018b29c1003,0x3641020033483040,0x6e9040801ee20c1,0x3fc40000013e80,0x3fd0000003f9])) (L (p [0xf01fd4201,0xe009a8f00407b506,0x7819aa002703fd4,0x101e062aa703c0cd,0x5040780cca0c0f01,0xb94780c09724f018,0x1e48008068f2001,0x27e41820093c80,0x403779040800272])) (L (p [0xc06006b4000,0xc03f684018012d0c,0x80f5a0c0603334,0x4e03768603001e,0xc84030189a9c0603,0x334001e1a3a8003c,0x9f50607824ea000,0xf0ddd4101e009a80,0x100f7506078036a])) (L (p [0xc0dd74101,0x8008e800100c5d4e,0x60033a000903374,0x2018008e89030019,0xd0001819ba000009,0xff4001800fe40018,0x346d0003013da0c0,0x6049b4000c1bb682,0x18012d000200cda])) (L (p [0x2004f4000,0x23e8000c01bd00,0x825f9000001ff4,0x4e066e83030125,0xd0013824fa0c0c00,0x674004e00de80000,0x9fd180080f3a000,0x9006f400181a2e80,0x3007dd4e06024ba])) (L (p [0x24127,0xd000006efa000400,0x4f4000203de83004,0x123d0003824fa000,0xd1f400021b9e81,0x1c123d001a0027a])) Z Z)
def p8u4d4 := pageBank E 8 7 41 (L (p [0x60301800,0xc6409c06006b301e,0x30024900403c066,0x480000004fe40000,0x11f20000000ff9]))
def p9u3d0 := pageBank E 12 1 9 (L 0x1fb)
def p9u3d1 := pageBank E 11 29 16 (N (L (p [0x27fb17fb0bfb47fb,0x25fa24fa03fa037a,0x19fa19ba0dfa0dda,0x1ffa1fea21fa21f2])) (L (p [0x5fb,0x4fb7bfb1bfb63fb,0x87fb23fb51fb67fb,0x7fb35fb31fb1dfb])) Z Z Z Z Z Z)
def p9u3d2 := pageBank E 10 253 28 (N (N (L (p [0x1e821f206821f218,0x821f221821f20882,0x1f214021f266021f,0x201821f20d021f20,0xc021f207021f2540,0x21f205821f202821,0xf251821f20800df1])) (L (p [0x3ffa00825f906,0x8037a188037a2180,0x37a088037a140037,0xa198037a008e77a0,0x20037a020027a058,0x37a028037a11803,0x7a0080f7a120037a])) Z Z Z Z Z Z) (N (L (p [0x7a3bea0581fea11,0x81fea4881fea0780,0xde901020fa19821f,0x200199fa01821fa0,0x9821f200151fa118,0x21f200147fa08003,0xf901021f201020f2])) (L (p [0x1803fa018037a0d,0x3fa0d0037a0c00,0x37a070037a098037,0xa05803fa02803fa1,0x1803fa0080ffa000,0xffa12003fa00049,0xfa000adfa0011dfa])) Z Z Z Z Z Z) (N (L (p [0x123fa07803f907,0x819f90101fea0101,0xeea1e81fea0681fe,0xa1881fea2181fea0,0x881fea1981fea07a,0x3dea0181fea0d01f,0xea0c01fea0981fea])) (L (p [0x98824fa09154fa01,0x3fa010037a0100,0x2fa010027a1e8037,0xa06803fa18803fa0,0x8803fa19803fa000,0xe7fa02003fa00009,0xfa02002fa00008fa])) Z Z Z Z Z Z) (N (L (p [0x180dda0d00dda07,0xdda0980dda7c80,0xdda0280dda1180dd,0xa0305fda0000df90,0x101efa1401fea002,0x3dfa0181ffa0701f,0xea0023bfa0281fea])) (L (p [0x155fa01824fa0d,0x24fa0c024fa0702,0x4fa09824fa0906ef,0xa0006efaaa824fa0,0x5824fa02824fa118,0x24fa091a2fa78024,0xfa0920afa73024fa])) Z Z Z Z Z Z) (N (L (p [0xc00dda001f3fa05,0x80dda0005ffa0302,0x5f903003f903019f,0x90100dda0100cda1,0xe80dda0680dda188,0xdda1400dda1980d,0xda03115da2100dda])) (L (p [0x6824fa18824fa21,0x824fa08824fa1402,0x4fa19824fa01825f,0xa09825fa0006ffa0,0x2abfa02825fa001,0xa3fa001e1fa0020b,0xfa001cdfa00263fa])) Z Z Z Z Z Z) (N (L (p [0x61b3ba7f819ba0c,0x19ba07019ba0981,0x9ba06111ba13819b,0xa5f019ba06131ba0,0x6161ba0100cfa218,0xdda0880dda00115,0xfa00085fa0180dfa])) (L (p [0x18277b00041eb00,0x57fa00079fb0580,0x7bb00011eb0015ff,0xa0100afb0180bbb0,0x700beb00059fb000,0x2bfa01847bb001bd,0xfa01024fa1e824fa])) Z Z Z Z Z Z) (N (L (p [0x13819fa0004ffa05,0x819ba02819ba1181,0x9ba0017dfa00131f,0xa00161fa06003f90,0x1019ba01018ba1e8,0x19ba21819ba08819,0xba14019ba19819ba])) (L (p [0x389fa00029fb00,0x3bfa0002ffb0002,0xfbb00207fa00243f,0xa01006fb01813fa0,0x13fa00157fa000,0x4deb00055fa0004b,0xbb00037db0012ffa])) Z Z Z Z Z Z) (N (L (p [0x8ad7a470037a00,0x83f7a00003f90101,0x8fa06819ba18819b,0xa14019fa001b3fa0,0x1fffa01819fa018,0x19ba0d019ba07019,0xfa09819fa00111fa])) (L (p [0x15db0003,0x3eb00069fa05004d,0xb0c804eb17004f30,0x1068fa00068fa000,0xb7fa0005bdb0021f,0xfa00083fb00203fa])) Z Z Z Z Z Z))
def p9u3d3 := pageBank E 9 404 37 (N (N (L (p [0xa800,0xc10b900078087c82,0xc03043640004021e,0x20201410790180a0,0x86c83805043c4001,0x6021f20000133f90,0x200afc40149043,0xe54601821b202040,0x67880084087c40c,0x1001be2000805ff1])) (L (p [0x2700,0x80c5d1393e066680,0x9f033344e098193,0xa004f00cdd002b00,0x66e8015703374000,0x3068f90005006ed0,0x1dee80006027,0xf2001300dca00000,0xeddd00078037682c,0x301b34000400dca])) (L (p [0xe01,0x401b50005800de80,0x15007f206118033,0xa0037801fc810020,0x39e8000401df4060,0x80f3a0005801ed0,0x403be8003201d,0xf40000064fa0000c,0x7dd0002603de800,0x1601fb4000002dda])) (L (p [0x85c6d00004563a80,0x25f5e40005068d,0xa0006434750005c1,0xa3c80002355b4000,0x1212ea0000872790,0x681bbe800340dc,0xf4001a1aada000d1,0x97500068393c800,0x35bb40000351fa])) Z Z Z Z) (N (L (p [0xa00,0x810690c804083880,0x15a009e40016821d,0x20010410f9000280,0x87c80010077e2000,0xb821f20005c10d90,0x1006083c80026043,0xc40000409f200040,0x2af88004a086c800,0x1b043a40066151f2])) (L (p [0x2c,0x1fc800180ffe40,0x12aff20004819f,0x90002401fc800000,0x4fe4000a03334000,0xc819aa0a0080c4d0,0xc804062a8b802031,0x64000a019ba00098,0xcd5000360666800,0x20033544e7c018ba])) (L (p [0x1,0x1a7d0000003fe81,0x1a004f4000080f7,0xa0009801b50004a0,0xce8001b006b4001,0x36a000f001bd0,0x580600ce80008007,0xd4000007dfa002bc,0x1fc8100a009e800,0x4015f406028033a])) (L (p [0x5ced00000567a800,0x357b400000e5f2])) Z Z Z Z) (N (L (p [0x4,0x9fc81826085c80,0x20043c400540077,0xa000001ffc818460,0x86c80000527f4005,0x1807ba0033001fc8,0x8083e400a3007,0xf2000800ff900000,0x2bfc800140874800,0x19043c400002b5f2])) (L (p [0xcbedd000009e7e80,0x32637400002b1f,0xa0000cb0dd00000a,0xbfe8080c005f2006,0xc803f9003fc01fc8,0x201800be40004031,0xf20044003f90009c,0x1fc8001803fe400,0xbe007f2004c003f9])) (L (p [0x43,0xc01fc8008200de80,0x1407f2000a0037,0xa000041dfc802420,0xfe41002004f4000,0x10027a04004377c8,0x8013e80004008,0xf40000004fa00010,0x377c81006009e800,0x400df408018027a])) Z Z Z Z Z) (N (L (p [0xb,0x40fe50008207fa80,0x1403fd4040181ee,0xa0003c2af4818260,0x7da8002b03fd2001,0xe01fea0b00c0fd50,0x184607eaa440303f,0x54040780ce91103c,0x6e48181e037a460,0xf01b92160780dc9])) (L (p [0xa,0xc0cfc80006066e80,0x273e1f40013804f,0xa0000003fd0004e4,0xff68000027fb4001,0x3807ba0009c13bd0,0x4e03fe4000001f,0xf2001e019ba00020,0xcd50100a062e838,0x5033540016019ba])) (L (p [0x1,0x4377d01846092e80,0xeb049f40096024d,0xa0002801ed000140,0xd680019006d4140,0x1002da00000047d0,0x106800be42802004,0xb432010026a2e008,0x13900008009e800,0x2d007b4000006dfa])) Z Z Z Z Z) (N (L (p [0x301,0x40fd50005807fa80,0x9100f7404078027,0x9000100f7c8281e0,0xfa40091007f2000,0x780ff90203c0c7c8,0x181e066e4002703f,0xf2000002bf900028,0xfe50500407b28b8,0x203dc40117004ea])) (L (p [0xc01fc8003400fe40,0xb007f20002803f,0x90008c01fc800020,0x3fe40024007f2001,0x68199a001040cdd0,0x2e066e8000c40f,0xf2000004ffa0200c,0xc5d0004e066e800,0xc25ff206098193a])) (L (p [0x12ced0004c093a80,0x2a049f20012824b,0xa0006c126d00000b,0xa3e80c13048f4001,0x24ea0000c377d0,0x341bbe8003c049,0xf41601824ba00020,0x12750180a092e838,0x5049d40016024fa])) Z Z Z Z Z) (N (L (p [0xe01,0x406e500058037680,0xc2301b34060305f9,0xa0031c06ed000040,0x33e4000010bf2000,0x180df90002c06ec8,0x17fe4001703f,0xd4000b81faa0003c,0x9fc8004a07ea800,0x1b03f94040281eea])) (L (p [0x5,0x801ad02048009e80,0xa9004f4005e0037,0xa00128013d0000e0,0xfde80002007f2000,0x1002f90003401fc8,0x6200fe40011007,0xf20019803f900010,0x1fc80000027e400,0x4005f20000008f9])) (L (p [0x8,0xc09dd000066f6e80,0xa049b4000c824e,0xa00000377d0005a0,0x93680041049f4000,0xa024fa0005c127d0,0x2e092e8000904b,0xf20015825f900008,0x377d000041b9e800,0x1504bf200001d7fa])) Z Z Z Z Z) (N (L (p [0x29,0xc026d00000797680,0x4101bb4000b80dd,0xa0005c06cd000760,0x36680803019b4000,0x3157d90009406cd0,0xc4bf640c1301a,0xb4001000dca003b4,0x6cd0000c2b76408,0x5019b4060280d9a])) (L (p [0x39,0x801fc8003e097e40,0x12abf200000b7f,0x9000d001fc8005a0,0xd680036006f4000,0xb8037a0005c019d0,0x1000da800010fa,0xf408028027a04004,0x73d19002039e800,0x32004f42c0080f5a])) (L (p [0x119f50000615de80,0x193f40005813b,0xa0000c08d5800001,0x17a800032bf74000,0x2adfa00014347d0,0xa04ee8000525f,0xd4000008dfa00008,0x157d000060aee800,0xe057d4000003df2])) Z Z Z Z Z) (N (L (p [0xc2fdd0000063fe80,0x42049f2000003bf,0x902018013c801140,0xfe40004019f2160,0x3003d9000bc01fc8,0xc03fe400000ab,0xf2001380df900064,0x6e50000053f6864,0x2019945c0100cd2])) (L (p [0x1,0x247d0000600de80,0x2a5f40000179f,0xa000004a7d000060,0xfde80801049f21a0,0x824f911004127c8,0x2002093e40004049,0xf2000086ff905004,0x12fc8000e097e400,0x1347f20078003f9])) (L (p [0x1a6ed000002bfe80,0x87f4000008ff,0xa0005c47dd000002,0x3ee800030d1f4000,0x1012fa0002407dd0,0x604fe4000044f,0xd40000089f200000,0x65dd000001876800,0x8f5f400098137a])) Z Z Z Z Z))
def p9u3d4 := pageBank E 8 118 43 (N (L (p [0x637f20,0x1187c8000040,0x21f880000808ff10,0x5c1011f62000000,0x227c400004030e88,0x604021a2000010,0x8bc200000699ec8,0x1ef8800408,0x2af1000c1005762,0x70200af840000e,0xc10d880060805fb1])) (L (p [0x30bf720,0x1e1872480503c,0x134800002122f90,0x633f2000004,0xabe400000c15dc8,0x78b9c900080f,0x1719200001e10fa4,0x3c44f0802807,0x80dc900f00f01b93,0x60181e0362400000,0x4a7c80000034bf9])) (L (p [0x644f920,0x580c04e64003020,0x6c5000017813b90,0x20060079200000c,0x1f764000001bffc8,0x3159c9000806,0x2b19200000018764,0x46406e4800a03,0x12fc900000611bb2,0xcc1f6400000,0x3bdc80160180d99])) (L (p [0x2705bb20,0x403be40000c8,0x77c800000064f90,0x301f7200002c,0x3f6400000016ec8,0x363f9000004,0x221f200000813be4,0x9fc800002,0x130f90000042adf2,0x804be400000,0x8097c80000000ff9])) (L (p [0x2d007b20,0x1b7e4000050,0x1bc800002004f90,0x400df2000008,0xd3e400002001f48,0x7df9000004,0x15f200000803be4,0x5801ec800002,0x48f900000011ff2,0x1f003be40000c,0x8277c80004f80fd9])) (L (p [0xdb007b20,0x40b36800000c,0x16cd001400824d90,0xb401049b200006c,0x93e4014004123c8,0x40086e790000eb,0x6f200003e557c4,0x10347c800000,0x8e5f1000156006f2,0x1400f6400a00,0x8016c800000008f9])) (L (p [0x307b640,0x42093e40000c0,0x126c800604024aa0,0x2834005b2001002,0x393c400000057fc8,0x43f9000c08,0x65400195e00ce4,0x64fc800002,0x2af900001e007e2,0x237e400205,0x8012d00060b0031a])) (L (p [0x1c83779000000,0x81f200001711f72,0x2c04e6800002,0x9d5000001845aa])))
def p9u3d5 := pageBank E 7 10 31 (L (p [0x101e78c6d802,0x59cdb00632008393,0xc4008166c80182d9,0x900f103c2000207c,0x704022d080183db1]))
def p10u2d0 := pageBank E 12 1 9 (L 0x1fa)
def p10u2d1 := pageBank E 11 33 17 (N (L (p [0x13fd,0x427e963f417fa05f,0xd377e88ff505fa3f,0xfd36fe8e7f4d9fa4,0xcfd35fe807f20df9])) (L (p [0x27d,0x1efe837f463fa43f,0xd08fe9e7f451fa33,0xfd38fe80ff435fa1,0x8fd22fe947f41dfa])) (L 0x5fa) Z Z Z Z Z)
def p10u2d2 := pageBank E 10 381 28 (N (N (L (p [0x180df90d00df90c,0xdf90700df90980,0xdf9000cff97c80df,0x90580df90580dd90,0x280df91180df9030,0x5ff90005ff91c80d,0xd9000e9f9001b5f9])) (L (p [0x10dcfa0029ffa00,0x443fa37007fa3700,0xbea01046fa14047f,0xa0024bfa002cdfa0,0x1847fa01847ba070,0x47fa09847fa0011b,0xfa001f5fa00145fa])) (L (p [0xd007ba0d0077a01,0x31fa01030fa0027,0x5fa002d3fa01831f,0xa0d031fa00189fa1,0x3031ea0004dfa000,0x4dea2c831f2000b3,0xf20c055f900055f9])) Z Z Z Z Z) (N (L (p [0x47003f90083ff900,0x3ff95d803f90100,0xdf90100cf91e80df,0x90680df91880df92,0x180df90880df9140,0xdf91980df903115,0xf92100df900085f9])) (L (p [0x3080bfa000c3fa02,0x867fa0180bfa0180,0xbba0c00bfa0700bf,0xa0700bea1600bfa0,0x59fa02827fa000,0x75fa1480bf200053,0xf20282bf90002bf9])) (L (p [0x1a5bfa52807fa00,0x14bfa0191bfaa600,0x7fa01813f900013f,0x9000a7fa0d0a6fa0,0xa6fa0d004fa1e8,0x35fa14035fa0013b,0xfa00175fa0d007fa])) Z Z Z Z Z) (N (L (p [0x11803f941003f900,0x80ff90000ff91200,0x3f91f803f936803f,0x91c803f936003f90,0x8adf924003f9000,0x91f926003f935803,0xf900871f900071f9])) (L (p [0x7017fa05827fa05,0x811ea00011fa0001,0x1ea00137fa058b1d,0xa0100bfa0100afa1,0xe80bfa0680bfa068,0xbba1880bfa2180b,0xfa0880bfa1400bfa])) (L (p [0x1e807fa06807fa18,0x807fa018bdfa000b,0xdfa67007fa0019df,0xa01887fa08807fa0,0x18f3fa14007fa018,0x67fa38807fa0193d,0xfa2f807fa000bffa])) Z Z Z Z Z) (N (L (p [0x2003f900009f902,0x2f900008f90180,0x3f90d003f90c003f,0x922803f928803f90,0x7003f909803f9420,0x3f92c003f905803,0xf902803f937003f9])) (L (p [0x18b1fa0013dfa00,0x46ffa00133f90101,0x6fa002a5fa002d5f,0xa0581bba08817da1,0x4017fa05879fa000,0x79fa002c3fa05807,0xfa05807ba05831da])) (L (p [0x2ffa0002fba00,0x3fbfa003c5fa1400,0x4fa01066fa06866f,0xa00467fa0029bfa0,0x285fa003f1fa001,0x4dfa001dffa38804,0xfa01007fa01006fa])) Z Z Z Z Z) (N (L (p [0x1cbfa070d7ea00,0xf9fa000f5da0100,0x3f901002f91e803f,0x906803f918803f92,0x1803f908803f93c8,0x3f914003f919803,0xf938803f9008e7f9])) (L (p [0x41fa10027ea00,0x41ea09857f90005,0x7f900107fa00106f,0xa42004fa000b5fa0,0xb5ba000fdda000,0xf1ea42007fa010b0,0xfa003f3fa002d1fa])) (L (p [0x8829fa00029fa00,0x291fa00255fa0880,0x4fa0881afa08887d,0xa08886fa0883bf90,0x3bf9010f2fa004,0x6dfa002a1fa00451,0xfa1402ffa1402fba])) Z Z Z Z Z) (N (L (p [0x1c1f9010d8fa00,0x283fa018d9fa0027,0xffa001d1fa01098f,0xa14099ea0049ffa0,0x1899fa002b7fa028,0x99ea00173fa010d6,0xfa00271fa018d7fa])) (L (p [0x70a3ea01027fa01,0x26fa06827fa1882,0x7fa08827fa19827f,0xa098d5fa000d5fa0,0x4a1fa01827fa018,0x277a0d027fa0991b,0xfa49027fa00125fa])) (L (p [0x7f01bfa001fdfa16,0x81bda0005bfa0005,0xbda001e9fa18883f,0xa00083fa00257fa1,0x8804fa1881bba188,0x1afa01086fa00471,0xfa001edfa00419fa])) Z Z Z Z Z) (N (L (p [0xf7f2000d3f901,0xdafa00417fa018d,0xbfa00289fa070dbe,0xa00101fa01072fa0,0x8873da003b3fa002,0xcbfa01873fa0c073,0xda003b1fa00149fa])) (L (p [0x70a0fa000a0fa00,0x4a9fa07005fa0700,0x4fa1401dea0704bf,0xa0704bba0004bfa0,0x4bba07037da000,0x37fa00037da00253,0xfa07007fa0d01dfa])) (L (p [0x5004da013dafa0c,0x804fa0c804ea010d,0x4fa17004fa17004f,0x200121fa003fdfa0,0x3c7fa1e805fa1e8,0x57a1e804fa1e8b7,0xf9000b7f90101afa])) Z Z Z Z Z) (N (L (p [0x1104fa00103fa00,0x102fa000abfa000a,0xb7a41007fa000fbd,0xa000efea0107efa0,0x887fda002cffa018,0x7ffa0c07fda0010b,0xfa0287fea00185fa])) (L (p [0xc1fa000c0fa22,0x805fa22804fa0888,0xbda0017ffa22807f,0xa0012df9010a3fa0,0x10a2fa068a3fa004,0xa5fa018a3fa0029d,0xfa000ebf9000a1fa])) (L (p [0x9dfa0500,0x5da00015fa00015d,0xa0c805ea00033fa0,0x33ea17005f2000,0x5df2010bcfa27004,0xfa01274fa05004fa])) Z Z Z Z Z))
def p10u2d3 := pageBank E 9 1080 38 (N (N (N (L (p [0x18e17f,0xe4000585fd901072,0x33640021073d901,0x87203764005200dd,0x90007217f6400010,0xe8f90000124fe400,0x18e9f90001c3a7a,0x4000016df9000046,0xd3e4000048ff9000,0x66d7e4000022df9])) (L (p [0x1406b,0x6800069a5f900000,0x697e4007f05bda00,0x6b7e4000105ad,0xa0005a6b76400188,0xaff9000822bfe400,0xaff90008206be,0x800002edf9000011,0x17e8000040ffa000,0x2210fe40005029da])) Z Z Z Z Z Z) (L (p [0x10e00b,0xe40a00871e90000e,0x1c7e400008c7f900,0x1e200fe40001071f,0x9000041c3e400068,0x71f9000501c7a400,0x10ff90000043be,0x40001871f90000a1,0xc7a400000c7f9000,0x8473e4005e003f9])) (L (p [0x8413,0xe4002a80379000fa,0xf64003b803e900,0xc7fe4040080ef,0x9000e603fe400020,0xff90200203be400,0x200ef90006400fe,0x4640080ef9000640,0xbe4060080fb9000,0x3400fe4000b003f9])) (L (p [0x200400b,0xe40001002f90209e,0xbe60002002f94a,0x80800be4083b002f,0x900008013e400020,0x9ef900200023e400,0x23f8f90012a023e,0x40002260f9004a60,0x23e400020ecf9004,0xa2023e40401802f9])) (L (p [0x347,0xc40036813f900004,0xa21e80000229f900,0x137a80001100f,0xa00006406e800071,0x1ea000005a7e400,0xa073da000720ef6,0x400002a9fa00000b,0x9fe4001c813f9000,0x721576400003e7ea])) (L (p [0x180a04e,0xe4001300bea00001,0x47e80002855f900,0x3602f681c2800ae,0xa0700402fa81c010,0xaea0704a02ea81c,0xd80bca0003602f2,0x80002a53ea070060,0x2ea8580680bba000,0xc2167e8001280bba])) (L (p [0x184009d,0xa80049041ea00004,0x107a80001040ea00,0x6107a8000d041e,0xa000409afa800102,0x69ca000d415fe400,0x66827f90182615de,0x40046857f9001241,0x5fe40009919f9000,0x4015fa40009917e9])) (L (p [0x50f,0xe400049b1f9003e4,0x4fe40004965f900,0x597e400f3813f,0x90000064f6800648,0xa6da000342dfe400,0x475fa000340bee,0x8000113afa000008,0xffe40029806fa000,0x3404fe41401030da]))) (N (N (L (p [0x58037,0xe4001d00dd901846,0x36e4005100dd901,0x80c17ee4006380df,0x9000160376400010,0x5ef90001a17ee400,0x1405ff900001257e,0x4000185ff9000061,0x7ee4000705ff9000,0x2617fe4000016ff9])) (L (p [0x426b,0xe8000109aba0c804,0x26ba8320109aaa05,0x320132800010fed,0xa000049bba814170,0x4d20c85c0138800,0x353f900000e17e,0x400003a5f9000042,0xdfe400020b6f9000,0xb67e400002d7f9])) Z Z Z Z Z Z) (L (p [0x4af,0xe40001891f900000,0x5efe40005891d900,0x8263e40a26003e,0x90017200fe400260,0xff90027000fe400,0x20d6f9000f800fe,0x4003580ff9000f40,0xf640000303f9000,0x81c3e40043803f9])) (L (p [0x5200f,0xc400a7803f900008,0x373e40000323f901,0x4600be40092803f,0x9002cc00fe408118,0x2f90000811be406,0x11803b90011a00fe,0x4007d003f9001440,0xfe40093803f9001,0x200fe40040802f9])) (L (p [0x880800b,0xe40819802f900008,0x39fe400020e6f900,0x27fe400000edf,0x900008017e4001e8,0x8f90000806be400,0x18808f90000821be,0x40008808f9000083,0xcbe40014008f9000,0x819be40038808f9])) (L (p [0x10a01d,0xe8000015df90180a,0x1fea8004280bea00,0x10ffe80061007b,0xa00000047a800010,0xf6f2000063dfc800,0x10d2f90002234f6,0x400018d3f9000303,0x4f6400001bbf9000,0xa34fa40000241f9])) (L (p [0xa0ef,0xe4006280bfa0002e,0x2ee800029a1f900,0x62fe8000002ff,0xa000000bee800308,0x4fa00000687e400,0x5280bea0000a04fe,0x4040180bba010060,0x2ae8220180bba528,0x602ea80012807ba])) (L (p [0x500409b,0x680016827da00082,0x9de800003bdfa00,0x260efe4003f827d,0xa000003ff6800002,0x6fea00000b97e404,0x18267a0002604fe,0x4060981379000266,0xffe4000026bfa000,0x9a76800100d5ea])) (L (p [0x1a04f,0xe40018813f900086,0x4fe40008813f900,0xf204fe40014013f,0x90006604fe400388,0x13f900012d7fe400,0x4a013f9000004a7e,0x40001813f9000124,0x47e4000480ff9000,0x12d3fe40050813f9]))) (N (N (L (p [0x1016033,0x64160680d9914016,0x37640021017d905,0x87803764160180dd,0x905806036641c058,0xdd9058260376400,0x58cfd9058100372,0x4004d80dd90100a0,0x33e4002100bf9018,0xa036e41c0280de9])) (L (p [0x3226e,0xa8000505dd200032,0x177880017004f200,0x449b680001186e,0xa0000479bc800013,0xdcfa00004a2ba800,0x140cf2000042e3e,0x4140a004da000142,0xf36814010b8d9000,0x50536800013eef2])) Z Z Z Z Z Z) (L (p [0xc2f,0xe422008add900008,0x2b3e40054803f900,0x15200be400038adf,0x9000a800fe4002a0,0x3b90012a00fe400,0x2090f90017a00fe,0x40112003f9058900,0xf64002400ff9000,0x4247e40001090f9])) (L (p [0x680a00f,0xe41a02803b91880a,0xfe42202803f930,0x80a00fe40030803f,0x90286600fe408028,0x3f90000802fe408,0x2802f90000802be,0x40602803b90700a0,0xfa40016003f9000,0x7400fe45202803f1])) (L (p [0xca7,0xe40419802f906866,0xbe400a6803f900,0x28400fe40070803f,0x90000070fe400530,0x379001de00fe400,0x327f90043000fe,0x40001003f90009e0,0xfe4003b003f9020,0x1a00be46202002f9])) (L (p [0x10201b,0xe8002a8077a00104,0x4fe400010fada00,0x63ef6800010eee,0xa000063bfa8000a0,0x7fda0007e0ef6400,0x2e3f90007e04fe,0x4001f855d90010a0,0x11e8000890bda000,0x1077e80000037da])) (L (p [0x64de,0xe816018b19a00016,0x4cf64000500bda00,0x3202fa800000a5f,0xa0500402b6832010,0xaea000a4013e85c,0x100af20012002ee,0x800028b7f9001e80,0x2fa8002080bfa000,0x104fe8000a00bfa])) (L (p [0x40df,0x680001036da0004c,0xdf2800a0037d200,0x36187640000061d,0x9000a001be81c010,0x77a07004019e800,0x1837da0001c04fe,0x40000059fa0001c4,0xefa8000d04bba000,0x340df680005027da])) (L (p [0x19c04f,0xe4004a007f901812,0x445e4060480fb900,0x13c04fe4002f813f,0x90025a04fe400528,0x13f90011a04fe400,0xa6013f90000650fe,0x400019b1f9000065,0x97e40001013f9000,0x404be4001e813f9]))) (N (N (L (p [0x65bf,0xe40000381f90004c,0x37a4001280db900,0x3603764060980d7,0x900040037a400010,0xcff90000433be400,0x497f90000633fe,0x4007680db9000780,0x37e4160180db9000,0x10037a4000005ff9])) (L (p [0x2e7e400,0x5004da000142e76,0x40005033ca000002,0x6fe8000009bba000,0x32013a8000c89bea])) Z Z Z Z Z Z) (L (p [0x7e03f,0xe4003d803f100000,0xf57e400020daf900,0x10000fe4003680ff,0x900000c47e4221c8,0x3d9002ca00fe400,0x2072f90014800fe,0x4001c80ff9002820,0xfe400020d8f9001,0xd000fe4003600ff9])) (L (p [0x881600f,0x640805802f900008,0x5be4001e003f900,0x2c200fe41601803b,0x90583000f6416040,0x3e90001000fe400,0x4003e90013600fe,0x4000587df9000021,0xf7e4000007df9010,0xa00fe40402802f9])) (L (p [0x62857,0xe40000215f918804,0xbe4007b003f900,0x1017e4220a0037,0x90002800fe4000a0,0x3790029000fe400,0x95003f90880400be,0x42206802f9002a00,0xfe400003e1f9000,0x2e00fe4000b803b9])) (L (p [0x9f7,0x680011813f901006,0x11ae8002d007ba01,0x84604ee406098473,0xa0004615fe400001,0xc9ea000006ffe400,0x1945ba000042a9e,0x80000294fa000000,0x1fe8000021bf9000,0xaaa51e8002aa1b79])) (L (p [0x6046,0xe8000c011da0001c,0x47a80000093fa00,0x117e40001010e,0xa0001a046a800088,0x11ca000c4047a800,0x1811ea00006046a,0x8000c011ca000920,0x47a80004027ea000,0x38047880004045e9])) (L (p [0x2701c013,0xe81407004da00000,0xcfa8000702fea00,0x1c0bea800070cbf,0x9000a012ae81c128,0xcbb90000032fe400,0x104aba0004a32ee,0x40028036da0004a0,0xdf6800128379a000,0x1c187640000061f9])) (L (p [0x1de01e,0xe800019d3ea00006,0x9efc800019b9f900,0x66bfe400010bef,0xa000006bfe40001a,0x6df200006e7fe400,0x19c9ea000066ffe,0x400a5806fa000069,0xcf680001a5dea010,0x604be4002f013f9]))) (N (L (p [0x2e037,0xe4000b80db900000,0xf47e4001d80db900,0x84453e400002a7f,0x9000841dee400000,0x77f9000001dee400,0x3c1f900084013e,0x40008884f9010060,0x33e40021007f92f8,0x603764002f80dd9])) (L (p [0x600f,0xe43412003b912138,0xfa4004e003e900,0x24c00fe41612003b,0x91200a00ee448118,0x3b90004803fe448,0x80fb90004803ee,0x4221f803d9002ce0,0xfe4000207ef9028,0x7e00fa40061003f9])) (L (p [0x4000f,0xa40041803f900106,0xbe40002108f900,0xb400fe4002d003b,0x9000fc00f64003c0,0x3e9000000ffe400,0xb4003f9000082c3e,0x400003f5f9010160,0xbe400a9003f9002,0xd400fe41606803b9])) (L (p [0x500400b,0x643201002e9010d4,0xbe45c01002f100,0x800be40000008f,0x90012000fe404068,0x2f91681a00f6400,0x16803f90005a00f6,0x4001b01bf90006c0,0xfe4000006df9000,0x8200fe40095803f9])) (L (p [0x660af,0xe4000ab9df900006,0xafe4000182bb900,0x300afe4000702bf,0x9000260afe4000a9,0x71f900000647e400,0x1cff9000000f7e,0x4000a83df1000000,0xf7c4000033bf9000,0xdc04fe4000b847ba])) (L (p [0x101601a,0xe822058079a05806,0x4f6681601813b901,0x160c36816018319,0xa000161576400002,0xa3fa0007809de816,0x18273a0001615fe,0x4001e011ea058060,0x46a80001010fa000,0x22047680014011ea])) (L (p [0x69f,0xe49c010a2fa05004,0x28b680000427fa00,0xb87e40028813f,0x9000043afe400010,0xeaf90001a3afe400,0x18ebf9000004d7e,0x4000c8a0ea000010,0xa6e800003ffda000,0x9c077e8000501dda])) (L (p [0x62df,0xe40016807da00126,0x1f680061807ea00,0x1e601fc80000127d,0xa0000061fa80001a,0x5f90000020fe800,0x205f9001ec01ee,0x8000a0077a000060,0xefe4000b807ba000,0xa37e800530077a]))) (N (L (p [0x3b800f,0xe4005d80ff900176,0xffc4000500dd900,0x32037a4000014ff,0x9050040336432010,0xce917004033c400,0x53804f90005a0376,0x400001e5f9000820,0x37e40000383f9000,0x217e4000a00df9])) (L (p [0x10403f,0xe40003b05f90002c,0x3fe4000002df900,0x2c03f64000002dd,0x90000e31fe400990,0xff90000e2efe400,0xf280ff90104800be,0x4010b803f9002000,0xfe40002049f9020,0x4800be40002048f9])) (L (p [0x29c00f,0xe40028003f9000a0,0xbe41c010037907,0x4009e4000201cf,0x90004a00fe400128,0x3b90003600f6404,0x98037901026009e,0x40035003f9000080,0x9fe40002026f9018,0x2600de40049003f9])) (L (p [0x1c3e7,0xa800010f4da00006,0x3d7680027003f905,0x400f640005003f,0x90001400f6432010,0x3e90003200fa45c,0x1003f10005c00fc,0x40002003f9000000,0x27e4042f002f9270,0x400be41401002f9])) (L (p [0x100a0ab,0xe41a0282bb9000c2,0xafe4060282bb907,0xa0afa4001602bf,0x9000520afc400028,0x3df1000040afe400,0x102af90007a0afe,0x4000682bf9000620,0xafe4002182bf9000,0x220afe4001402bf9])) (L (p [0x637,0xe8000018d7a00028,0x5f68000005bda08,0x81606a68000583bd,0x90000111fe800058,0x2fba0001601ee800,0x58c9f9000041e3e,0x800010787a000783,0x27e400000c9f9000,0x97fa80005813f9])) (L (p [0x227,0xc400050c0da22814,0x13680000015da00,0x8a0a7682222804d,0xa0008a0ef6400011,0x7efa00000887e400,0x30006fa0008a04fe,0x4000112df9000044,0xb3e40000195f9000,0x653e4000192df9])) (L (p [0xbe7,0xe40000439fa00001,0x2fe80000371f900,0xfa7e8000046be,0xa00000cbfe400270,0x7ba0001401f6800,0xc807ea0005c01fc,0x89c01006ba000820,0x13e81401006da0c8,0x401ba85c01006f2]))) (N (L (p [0x940ff,0xe40000095f900094,0xfbe40000094f900,0x60ffe4000d03ff,0x9000260ffc400058,0x3ff90000a0ffe400,0x1183ff90003e2efe,0x400000bbf9001820,0xffe4003603ff1003,0xcc00fe40002176f9])) (L (p [0x6403b,0xe40000064f900006,0x3fe4000180fb900,0x3003fe4002280ff,0x9000a203fe400070,0xff90002603fe400,0x4200ff90003403fe,0x4002c00ff9000160,0x3fe4000280ff9000,0xdc03fe4001180ff9])) (L (p [0x203f,0xe4000000ff90d006,0xee4040c0037901,0x30009e400b4803f,0x9000080c3e400620,0x3f90004c00fa400,0x2c803f1000c000fe,0x40030002f90888a0,0xf64000208af9001,0x7e00fe400020a2f9])) (L (p [0x777,0xe800001ddba00000,0xfdf680402898ea01,0x80a266a800ad80be,0xa000065cee800004,0x63fa0000091fe400,0x35813f900004729e,0x800019cb7a00000e,0x47e40000041ea000,0x43e3e800018f9ba])) (L (p [0x41d3,0xe80008875da00006,0x1d6e8001d031da00,0x1c1d7a80000167f,0x90105202bc81a148,0xbb20185202ec81c,0x1480be20005814fc,0x80001053f2000041,0x4bc80006853f2000,0x614fc80007053e2])) (L (p [0x42d2,0xe800010fcda00004,0x3c3a80041806fa00,0x63f76800018f1e,0xa0010804fe400002,0xdff9000b004fe400,0x1d3ea000006e7e,0x400002eff9000044,0xcbe4000049bf9000,0x64cfe4000038df9])) (L (p [0x62cf,0xc80013055e9000b2,0x157c4000c113e900,0x30227c40001055f,0x900004153e400004,0x99f900006157e400,0xd055f9000008c7e,0x400150add9000544,0x4fa40000113e9000,0x227e40015089f1])) (L (p [0xbcf,0xe40000441fa00000,0xcafe4001408ff914,0x2e23ee400002bff,0xa0002e23fe400000,0x8ff90002ea36e800,0xaf82fba001ea0bee,0x8000bbb5ba0002e2,0x3ee40000387f9000,0x40bbe8000102eba]))) (N (L (p [0x11c03f,0xe4000203ff900008,0xfbe40025003f900,0x9400be4000383ff,0x9000480ffe400008,0xbbf90018200fe400,0x103ff9000040fbe,0x4000683ff9000620,0xffe4000883ff9000,0x660ffe4003883ff1])) (L (p [0xb00203f,0x64000b003d900004,0x3fe4000100ef900,0x7a03fe4000680ff,0x90006203fe400218,0xff90002203fe400,0x3c80ff90005003fe,0x4001980ff9000e20,0x3fe40003b13f9000,0x6403fe40000065f9])) (L (p [0xbc00f,0xe40067003f900008,0x1fe40801802f900,0x801be4002f803f,0x90004800fe400298,0x3f90d0a600be400,0x29802f90d00400be,0x40002035f9020340,0xbe40002034f9001,0x3a00fe4005d003f9])) (L (p [0xebf,0xe40000437fa00148,0x1ee800001c7ea00,0x4703e4000049df,0x900006707e400002,0x45f9000d804fe400,0x1a7f7a0000106fa,0x80000373f9000067,0x46e8000b899ea000,0x2e266a80026013f9])) (L (p [0x1c02f,0xa8580180b3a0000a,0x237e400162bafa00,0x58013e8001604bb,0xa0000012ee800003,0xbffa0005801ee800,0x160077a00058237e,0x4000008df90180a0,0x9ce8001000bea000,0xfafe80002857f9])) (L (p [0x415f,0xe40001056f90001a,0x15fe40018857f900,0x2215fe40019857f,0x90019a15fe400001,0x9bf90000615fe400,0xd057f900056467e,0x40000119f9004341,0x5fe40015917e9000,0x45fa40000004fa])) (L (p [0x28013,0xe8000028bea00000,0xa7e800002ddf901,0x60c1e8000c013f,0x9000001e7e800620,0x7ba00000a1fe800,0x104dea00004133a,0x8000184dea000341,0x37a80013287ea000,0x4c2cf8800010b2f2])) (L (p [0xe00a7,0xa800000e1ea001f6,0xa7c8000a043f900,0x10fe40000355f,0x900000e9fe4000a0,0x1afa000280efe400,0x103af90001a0ebe,0x4002103af9000006,0x7fe4011483bf9000,0xb6fe4000041ffa]))))
def p10u2d4 := pageBank E 8 855 46 (N (N (L (p [0x10061,0x7ae400be0185f990,0x182617ce400000,0x116ef9000580617e,0x6400001d87399005,0x20060366400061c8,0x5f990000001137e4,0x181f900000,0x606e400000d8e9,0xc900000045b3e400,0x196db9000001c,0x5b7a4000001a2db9])) (L (p [0x84,0x3e4000000486f90,0xc37e400281,0xc8035900002a800d,0xe4000071803e9000,0xc77e40000004,0x84f9000a0022b564,0x5480ef900000,0x82a3e4000071003,0xe900000001f7e400,0x222a003990000008,0x2a2e400a871003a9])) (L (p [0x68520,0xfc4000002052f10,0x122be400009,0xf003d90000000eef,0xe4000801846b9000,0x87d3e40000003,0x9f9000000893be4,0x43cf900000,0x10ebe40000020aa,0x7900000083eb6400,0x20eee90000001,0x223e4000043002f9])) (L (p [0x80,0xbae4000805002d90,0x500400b6400000,0x2004f900020de00b,0x6400080a00279000,0x8273e40008050,0x4d9000000805364,0x80c804e900000,0x80cba4000817004,0xf10000008173c400,0x109ef90000008,0x37b64000002082f9])) (L (p [0x180a0,0xf6c4001c0283de10,0x580f7c400000,0x502bd900000320af,0xa400140102ad9000,0xc8040aba4005c010,0x2af1000045e013e4,0x4802bb900001,0xe80afa400002082b,0xf900000280afe400,0xb82bb90001006,0xaee400040182ab9])) (L (p [0x58065,0xe641016018301a0,0x10161536400160,0x1855990000000cdf,0xe40000003a3f9000,0x10327a400000a0,0x11da00000100ef64,0x22018119a00000,0x1015764000008893,0xda000000025fe400,0x1044f90000022,0x11764000014045e9])) (L (p [0x50040,0x4b64003201012e90,0x1700404bc400001,0x6813d90000000d87,0xe400000a01379000,0x2e04ee40000530,0x13790000128013e4,0xf8813e900000,0x6404be400000b013,0xd9000048c04be400,0x1142f90000000,0xbafe400000123ef9])) Z) (N (L (p [0x16018260,0x34640004058ced90,0x580633e6400780,0x400dc91601810036,0x2400064d80d99000,0x7602ee400041d0,0xcd900000841d764,0x61d00d9900070,0x740372400065100d,0x9900058060366400,0xb85fb90000001,0x13fe4000000077b9])) (L (p [0x20480,0x2ae4000812046b90,0x64123e400004,0xe00fe9000204803a,0xe400480b00399000,0x603ee40000120,0x2d99000a07e00d64,0x80287ee900000,0x8613e4000004003,0xe90000000c87e400,0x3d3f90000008,0x3dbc400003d80ff1])) (L (p [0x22600,0x2ba40000023d6f90,0x200602ee400080,0x180ab91c0100a00d,0xa470040280269000,0x201c02ba40036028,0x3c90016004009e4,0x2058f900160,0x600ce400221d003,0xd900000081d3e400,0x30ff91a1480a,0xec400081480af1])) (L (p [0x41,0xb3e40000003b7f90,0xc97e400140,0xa00359003802800d,0xa401f60a00371000,0xa01a009e40000088,0x6cf9000002ec56e4,0x1b066f900000,0x470be4000037803,0xd9000205a00b6400,0xdfd90000008,0x16b6400000202ef9])) (L (p [0x11,0x5fe400361480bc20,0x1601a14ec800001,0x488df1000500414b,0x48000014813f1000,0x18a0afe40036028,0x2bc900160060ace4,0x41482af100068,0x520aec400061482b,0xb100070520af8400,0x40283cf1000680a,0xf6c400003083df1])) (L (p [0x1060,0x4be400003f013d90,0xf004fa400000,0x22ff1000000085f,0xe400006321779000,0x1610f640028058,0x1a9a000581a0ea64,0x335f900000,0x4323e400000021d,0xf900058060ee6400,0x16019b9990000006,0x876e400164f01399])) (L (p [0x6e,0x67c4000001ba1e90,0x12604f6400006,0x1813e900001e604f,0xc400060b01399000,0x1d204fa400009e8,0x13f1000026c04fc4,0x72013e900002,0x9604be400009c813,0xd9000025c04fa400,0x5013d90000032,0x4fa4000017013f1])) Z) (N (L (p [0x840,0x5364000008876b90,0x7601ee400000,0x1d5f900010be033,0x640014010ced9000,0x1810036a40000018,0x5fb9000001679664,0x160b80d9900002,0xa605f64000005877,0x9904058060326400,0x8405807990005806,0x5be640000a880dd9])) (L (p [0x2c40,0x3be400000b0bbd90,0x14003f6400000,0x2048f900000001b7,0xe400000206cf9000,0x204827ae40000020,0x6f90002034122e4,0x812138e900000,0x84e3a400000224c,0xf90002016122e400,0x4804003a90000048,0x1f6e400081200bb9])) (L (p [0x61,0xf6e400000c07dd90,0x500a00f6400002,0x9003f9140100a00b,0x6400a401002f9000,0x802be400001b0,0xbf9000006c02ee4,0x28028037900278,0xa00ee400002780b,0xb9000201a02ae420,0x9e02802b90002004,0x2be400082780ab9])) (L (p [0xf7c400000038ff90,0xf804ee400003,0xd013d9000503200f,0x24001417003d1000,0x112600b645028010,0x259004a81401364,0x142f002d9140c8,0x400b2400043f802,0xd9141700400b4400,0x1406802d9000105a,0xb6400001686dd9])) (L (p [0x1961,0x63e400001288db90,0x4233e400006,0x588cf9000000065b,0xe400000188db9000,0x48236e40000002,0xf1f90000000e57e4,0xa075da00000,0x740ef64002201875,0x9a00000741576400,0x1166f90000006,0x59ee4000007167e9])) (L (p [0x400,0x4fa4000010235e90,0x408df2400003,0xf857d90001826464,0xe4000010119e9000,0x182645da40000050,0x57d9000500415b64,0x16857d900000,0x10cfe4000000423,0xb9000019a013e400,0x1919b90000004,0x45ba4000001917e9])) (L (p [0x2e8,0x36e400000bb33b90,0x2eeb6e400011,0x502fb9000002f01e,0xe400000bb45b9000,0xd07e40000003,0x75f90000000e5fe4,0x10aef900000,0x2bfe4000001843,0x790000000897e400,0x1b77e90000006,0x8bfc40000011aef9])) Z) (N (L (p [0x1400,0xff640000002c4f90,0x62eee400000,0x141d9000009460b,0xe400000000ff9000,0x766e40000011,0xd8b9000001453b64,0x1ea0b80d9900000,0x2edf6e400001d914,0xb90000076756e400,0x11e077b90000076,0xf66e4000001076b9])) (L (p [0x640,0xb36400060b00f990,0x40b76400000,0x102cd900000500b7,0x6400000182dd9000,0x60b66400000b0,0x31d9000001c0b764,0xb027d900000,0x6431be400011f80e,0xf9000011e03f6400,0xf200ff1000002c,0x997640000190baf9])) (L (p [0x80,0x43e4000404002e90,0x681000ea400220,0x4003c9003101000f,0xa4000804002e9000,0x8043a40006040,0x3a9000c01000f24,0x3804003e100000,0x101f7a400000207c,0xf900000041f3e400,0x887dd900002c6,0x1f3e40000002c6f9])) (L (p [0x65,0xa6e4000007169e90,0x1167e400001,0xc843d90000000cc7,0xe4000000089f1000,0xd0fe40000019,0xc7aa0000001096e4,0x1a45b9000b8,0x9823ea4000000223,0xf900001dc88ee400,0x38bd90000000,0xbf7e4000001a47b9])) (L (p [0x501c0,0x2f280000070a5ea1,0x40700402b28001c2,0x9004ea001283602e,0x28001c02861c9000,0x103602b280000028,0x61c91c01006028a8,0x60d80b8a00000,0x58687e4001a0288d,0xb900000c2237e400,0x6580af90000000,0xea7e40000ae88cf9])) (L (p [0x61,0x8764000028012f90,0x700404de4001c0,0x101279000003604f,0x6400000008df9000,0x34187640000003,0xabf90001026049e4,0x9965f100000,0x8d7e4000000237,0xd900000fe1072800,0x5041ca0005004,0x103280004018406a])) (L (p [0x1f61,0xfc400000a1a9e90,0x28207c400001,0x8add900000426a7,0xa4000000081f9000,0x42207c40000000,0x81f1000001a10be4,0x1d83ab900000,0x467be4000000359,0xf90000000cf7e400,0x317f90000000,0x837e400000ba25b9])) Z) (N (L (p [0x1400,0xf64000002182f90,0x140ff6400140,0x103ed900002b8013,0xe40000002b8f9000,0x5a0ff640000004,0x2bf90000094013e4,0x25006f900000,0x940d3e400005d03f,0xf100018260fdc400,0x403fe90000000,0xbffe400002500af9])) (L (p [0xfc0,0x3f6400003c00fe90,0xa603be400001,0x9034f9000001003f,0xa400001900af9000,0x5203fc40000408,0xef900000aa03de4,0x3e80fd900000,0xee03fa400012080e,0xf900000040b3e400,0x182db9000102c,0x3b6400640b00ed9])) (L (p [0xb42,0xeee40000020fcd90,0x83c3a400000,0x94f9000018c00d,0xe400000586db9000,0xa01600d640000168,0x3d9220581a00a64,0x41e0027900000,0x81e3e4000097803,0xe9000201601ae410,0x160c002590002016,0xc364002204003d9])) (L (p [0x60,0x46a800003d813f10,0x2834f6400000,0x11ba7900000066ed,0xe40006028d3a9000,0x6906e40000010,0xd0f1000002234744,0x18d1f100000,0x30347440000028d1,0xe100000048a1e400,0x369f90000100,0x4ee4000001168f9])) (L (p [0xa2,0x3ee4000000219f90,0x23fe400000,0xb88fb9000500602e,0x68000029007ba140,0x100602a6800a4010,0x6ba000a00602ce8,0x60283bb900000,0x632ee4000012813,0xb9000180a6c6a400,0x36df9000000a,0x227c4000002861d9])) (L (p [0x4a1,0x8764000012861990,0x5afc400007,0xe004da000004c187,0x240000a0061d1000,0x365af440000010,0x61d9000000418364,0x180e9c900000,0x605af44009c07007,0x3a000501c01d6a70,0x1c010063a1407004,0x19680004018365a])) (L (p [0x50046,0x7b640000010ccf90,0x109a332e400320,0x10cce9320109a332,0xa400000044bf9000,0x5a6976400004a0,0x82f900001282bbe4,0x68aef900000,0xce7e400000036f,0xf90000022207c400,0x50e1ca0000014,0x10f64000038043e9])) Z) (N (L (p [0x10e0,0x13e4000043806f90,0x100a1c7a400040,0x2870e9000680a1c6,0xa4000602871a9000,0x431be40000018,0xc7b9000000047f64,0x2178f900000,0x2c47764000000008,0xf9000009403be400,0xb03fd90000094,0x123e40000020baf9])) (L (p [0x190060,0x3ae400040c00e790,0x4c03fa400002,0xc80ff100000c003b,0xe400005f80fb9000,0xa003be4001c010,0xf790007004039e4,0x1280fb900000,0x3603f6400040980e,0x79000182603ce400,0x1000fe90000106,0x3be400002d00fb9])) (L (p [0x4a3,0x1ee400040d803590,0x10360096400000,0x2036d91401026009,0x6400003f803d9000,0xec09fc40008010,0x267900020ec09bc4,0x20d4f900020,0x6099e4000002124,0xf9000104000da400,0x410002690000008,0x103a40000020b4b9])) (L (p [0xd,0x27e400003e813d90,0xee04fa400001,0xf843d9000007e227,0x440000001f9da000,0x10a0ef640000003,0x5bf9000000018764,0x115c7900000,0x225776400000047c,0xf90000000bdfe401,0xa0180b2a000000a,0x577a400000033ff9])) (L (p [0x68101,0x16a4002204045c90,0xc4117a400060,0x4045a9000c010117,0x2400000e045e1000,0x101af8400162c0,0x139900058064ce64,0x15bf900000,0x456be40000028af,0xf90000000dafe400,0x2bdfa000000a,0x10fe4000002a19f9])) (L (p [0x2b20,0x13e4000065004f90,0x19401be400000,0x11a6f9000000669e,0xe4000000357f9002,0x70043abe40014010,0xead900000044d7e4,0x1134f900000,0x64d6e4001c0b88f,0xa9000019012ee400,0xd8cbd90012836,0x32e64000028060d9])) (L (p [0xcdf900000,0x9a336e400000c8cd,0xe9000c89a336a400,0x139af900050e0,0x1328001401042d9])) Z) (N (L (p [0x83,0xd36400003d00fd90,0x1203e400000,0x301f9000200a1c3,0xa400004380ef9000,0x831be40000478,0x3d9000000878be4,0x7880fb900270,0x41c3e4001401070,0xd900001fa013e400,0x42df9000002e,0x1c7a400000b871a9])) (L (p [0x50040,0x3b6400320100ee90,0x1700403bc400004,0x3004f9000010c03b,0xe400000010cf9000,0x12003ee40000168,0xfd9000002803de4,0xb80fb900001,0x4c03de400010000f,0xd9000000403be400,0x19004f90000064,0x1be400040180eb9])) (L (p [0x1,0x93e400080d006b91,0x4010300096400280,0x1002790000008623,0xe400041300369000,0x104c009a40000020,0x4ce900000082cbc4,0x1430002d900000,0x1400f64008a0a003,0x599c07004009e450,0x1c01002590000008,0x12be400000204ab9])) (L (p [0x182a0,0xf6c400005c03df10,0x40f3c400001,0xe83df100000500f7,0xc400000183df1000,0x60f6c400000c0,0x3df1000001c0f7c4,0xf239f100000,0xb404ee4000000013,0xf90000000b23e400,0xb20aa790000102,0x4be400002a81379])) (L (p [0x101,0x5724009206811aa0,0x88920472800003,0x1093ea0024806044,0xa8000004097e9000,0x181009ca80000003,0xedea000001015fa4,0x40e010e200068,0x380468800220e011,0xc200018380468800,0x300e011c20000092,0xe788000404044e9])) (L (p [0x10061,0x51e4000001a31b90,0xa81566400000,0x1112e9000000644f,0xa4000044889e1000,0x4227c40000010,0x88f10000006227c4,0xd089f100228,0x42e364000022843,0xd900228040eb6400,0x1220f900000c0,0x4be400140112cd9])) Z Z) (N (L (p [0xa81,0xf6e400000a003790,0x2c00f6400900,0x4003c900000901f7,0x64001401090d9000,0x12a013e40000011,0x7af900000065eee4,0x405890d900058,0x62466400000002d,0xd900000900472400,0x802898e90000008,0x5cbe40000020f8f9])) (L (p [0x80,0x3be400001900ef90,0x200603ae400000,0x2034f9000202c03b,0x6400640b002d9000,0x102c00b6400000b0,0xe7d9000202c00b64,0x202cd900018,0x2c00e6400000b00f,0xd9000002c1f76400,0x500fd90000032,0x3fa400001700ff1])) (L (p [0x8f,0x7ba4000002028f90,0x8a3be400000,0x228eb900000043b3,0xe4000049803d9000,0x9e01ee40008278,0x6b900000082f3e4,0x64803d900648,0xa600b640000020a6,0xf90000008433e400,0xd10cf90000008,0x4ebe4000002174f9])) (L (p [0x88060,0xaee400001302be90,0x4a0aee400000,0xd82bd900018260ac,0xe400001002be9000,0x182a5c4e40000640,0x4f90000000947c4,0x64007b900000,0x473be40000019cf,0xb90000000927c400,0x183db90000026,0xf7c400040a83cf1])) (L (p [0x61,0x16e400000c045d90,0x1afc400000,0xa011ca000881a042,0x2800000403bc9000,0x1ee047a800000b8,0x11aa0000010827a4,0x4013e900010,0x6042a8002201811,0x8a0031006046a800,0x604013a90001030,0x432800060c0118a])) (L (p [0xa60,0x4be400000035df90,0x410be400000,0x43f90001030049,0xe40000000c9f9000,0x8afe40014010,0x4cca0001006131a8,0x13013e900000,0x4c8afa400002c813,0xf1000004c2278400,0x1401054d90000001,0x86e40000003c3f1])) Z Z))
def p10u2d5 := pageBank E 7 198 53 (N (N (L (p [0x312008c48000000,0x147eb64000000520,0xe3d200500402870c,0x9000052008387480,0x7e80402ba40000,0x223db20000000,0x191f9900000000ca,0xcc8000000147626,0x40000000a0ed3200,0x59d59900000,0xec3acc80000047,0x6606e4000000f530,0x3320000000045af9])) (L (p [0x1884bf48000000,0xe4fa40000501c0,0x238400881a0e0108,0x200001c0201de080,0x2201838046080000,0x70080ab820000920,0x6839a20000111241,0xce100000003825f8,0x40000500808b9200,0x881a040448900000,0x3dc22f480000002,0xe116a401100c0808,0xb120000c401845a9])) Z Z Z Z Z Z) (N (L (p [0x2058182c8000000,0x4c0b724000038020,0x58b20000001282d9,0x90000000013bec80,0x102c099640000,0xc1604e320000000,0xb041c90000041bc2,0x44c800002048042a,0x4000010240593200,0x282a0031900000,0x4150e25480000000,0x40b3640000000305,0xb3200000424010c9])) (L (p [0xa035f08000000,0x61aec4000000180,0xd7a200000004043c,0x9000014034084500,0x68100ea240000,0x865bd20000060,0x403b890000030210,0x4d48004018300402,0x8000008080a99200,0x6040558900444,0x9034084500002481,0xef240000340812,0xf5200002204097c9])) Z Z Z Z Z Z) (N (L (p [0x40b0031c80000a0,0x7400d640000d8290,0x17620000001b053f,0x100000400c164c80,0x104c039a400a0,0x380201cb200010c0,0x70047900000206c0,0x72c800001040039a,0x40000c8030593200,0xb0004d900001,0x9008166480001700,0x40b3440000001705,0xb320000040182c99])) (L (p [0x1d0b5e08000010,0x61816400a038020,0x24b20000040d8125,0x9000002080093480,0x40d1f840000,0x2c0d085320010160,0x1854190000000202,0x1ec8000018100ee6,0x400000049077b200,0x8897d900000,0x5022ec80000880,0x611664000000020d,0x5e20000000886bd1])) Z Z Z Z Z Z) (N (L (p [0xd808d480000a0,0x1000d24011034080,0x51200000801810a,0x9000818020012480,0x1a0e01000e840110,0x7008007820000080,0xe010e10000000503,0xeac8000010301f16,0x400000004149f200,0x42780ab9a0380,0x20140124801c2900,0x4009a400206c0500,0x4920000080d80ac9])) (L (p [0x1c040f08000000,0xa810e64000000d41,0x3c200000124080f,0x1000000034407880,0x6205c40000,0x2101e20000041,0x301269000000099b,0x3f08000050042234,0x400000232009e200,0x4018887100000,0x29596c80000500,0x44d3640000023900,0x9f200000001210d9])) Z Z Z Z Z Z) (N (L (p [0x40f88000000,0x60f6c400a1c0020,0x4920000000506cd,0x900000005e01cc80,0x20140cb240000,0x21bdb20000003,0x7807990000041bc0,0x34c80140104c0092,0x40000002523f3200,0x1f8010025900280,0x2080012480280581,0xa008640000440b0d,0x9320000280400359])) (L (p [0x4d2c76200,0x3226963a100000,0xa008406880000109,0xa58ac40190084d2c,0x54200000005081d1])) Z Z Z Z Z Z) (L (p [0x1400c159c8000000,0x6946c4000000034,0x93620000060983d3,0x10000032e01e9880,0x1200f6c40000,0x1707b620000040,0x183cb10000000981,0xef08000000360f74,0x400000c1e4726200,0x1003de100000,0xfc40e880000000,0x84764000000141a,0x3a2000006028d1a1])) (L (p [0x3014219c8000000,0xd97c4000094050,0xc31200000402860c,0x900080306c050500,0x180a186240000,0x3a087b20000061,0xd03b990000290143,0xe0800006852236c,0x400006c290578200,0x6283df100001,0xb0141ee080001600,0x60f4c40000280305,0x7320050040182a99])) (L (p [0x207022708000068,0x38116840000441c0,0x8b820000060e045a,0x100001807022e080,0x10101ab840000,0x34080d7420000220,0x406bc10000001883,0x5f08000018101ae8,0x4000060080d78200,0x20ff900000,0x1440f880000000,0x656ee4000008032b,0x572000000af0073a])))
def p10u2d6 := pageBank E 6 40 54 (N (L (p [0x220681,0x1aa040000007b86,0xbe100000002e1ae8,0x40088060406b8100,0x310061ae840000,0x1a0f390000018,0xa204c4001006028,0x600900000000ade7,0x400a01a04002090,0x886c04224000,0x6c0e011a100280e,0x1000d0620683804,0x2810000b001c01,0x1640000000127659])) (L (p [0x409,0x60ef200000380404,0x3c10028068380420,0x80068380403a8100,0x60e0100ee040000,0x437bc10022248,0x1a0e2080000920e0,0x3bc100000683825e,0x840000220e097c10,0x404410f2000a,0x1a040448900000a,0x381170400881a0e,0x448100220183811,0x6040000280406bc1])) (L (p [0x960ef,0x6000000011043d80,0x281af44000,0x220186b91000006,0x81010a2400100604,0x54090092068100e,0xa2400881a0409689])) Z Z Z Z Z)
def p10u2d7 := pageBank E 5 14 54 (L (p [0x6a10f4,0x68102583a8800,0x1a0e01010a040248,0x1a0e03a810022068,0x3825a04000038258,0x3bc0001a0404410a,0x2000003811043c00,0x280683811204000,0x101a843c0002806,0x8101aa0680683804,0x20100221b03804,0x2040000011a00459]))
def p10u2d8 := pageBank E 4 4 43 (L (p [0xd0704b07501,0xa0e04410a034080d,0x421400000012f458]))
namespace Cp8u4d4
def R := chunk B p8u4d4 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d4 i n := chunkSafe noNext ok
theorem a0 : R 0 7 (p [0x6c0edb6d01981041,0x52d087a49b6d310,0xf4434db6c7621ecc,0x30ce3b6db4db6d36,0xc28b226554920604,0x9240c09205040821,0x280434081304081,0x404caa9240c0924,0x8181242a08021020,0x80832345820c8040]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d4
namespace Cp8u4d3
def R := chunk B p8u4d3 p8u4d4 7 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d3 i n := chunkSafe Cp8u4d4.safe ok
theorem a0 : Q 0 [0x180,0xf0180605d800a18,0x7c117822f081d16d,0xc1d82d800c820024,0x41c0cc0c8a208010,0x41123ad3f5a7e903,0xba1efe84e1940000,0x2440641044d78d38,0x84f1a6887bc09897,0x6db6066db00f601a,0x883db6076c810417,0x4a9c96db25b6c961,0xee9b19bb2edb6db6,0xdb60622bf49be9b6,0x9b683df0cd195248,0x18124932220c201a,0x42a08021020bbcc2,0xb38477084dd19c32,0xa492089090302053,0x1c81d80170134466,0x2518bbc8c4002030,0x434320b00f1c8c46,0x2311690407351880,0x88820038560b0434,0x2a28a2ba2bb0170d] := by decide +kernel
theorem a1 : Q 8 [0x99552,0x4818124903024854,0x10042041347dc163,0x1e6c2cd69badb340,0x3f6009116db6cb08,0xf390b8f38d34537e,0x72250106460b0419,0x812971e7045e34,0xd16dc00705bdb6db,0x6db6da0db65b6594,0x35ccc86b2e4318fa,0x55bc87c305cce2d3,0x1c9698ad1605e608,0x8b82d34589c1e648,0xe3cc6c22db6d9040,0x431f90b90b884e8b,0x6e0ec4a932924932,0x854124852c48c3cc,0x42c34d16d82dedb6,0xd06c03d887b00d0d,0xb6436994549bc970,0xba481e96dd23b865] := by decide +kernel
theorem a2 : Q 16 [0x9249241206040,0x55c16b80c708b41e,0xe884d0cc42006210,0x688400e52080e7a0,0x600028304343200,0xa208685451608685,0x4502ba1586c3462e,0x8138c40020304343,0x20b01f05ae311a8c,0x45a4101c218c4014,0x41116151458202c2,0xa2815d15d86c376d,0xb6da00c87b6db41b,0x6c991b2a72662af3,0xf6174b4e96dd2b38,0x65010c0204810204,0x10252e3ce42e34d1,0x6dc01712edb6db6d,0xb6833cf18fea5e4d,0x7c57f8a625db6db6,0xdb6da0db6436594a,0x667ec2e969d2dba4,0x2bcd99edb63b10f6,0x618671db6da6db68,0x361455086f321937,0x90da7495390f9765] := by decide +kernel
theorem a3 : Q 24 [0x25900d65b2c806b2,0x144ec24c2ac22d36,0xd1007433db6db6db,0x6d82db65b6196a18,0x6be253f894fb0d5b,0xe9e182d26160c3c9,0x60c30b2d035e2ae0,0xe786274790330935,0xb21b6db6cb2244ec,0x24c24c063a6da23b,0x433d807b6db00f6c,0xedb29da19a49a55,0xa45e6da25bdb6d82,0xd807b10f621a5b6c,0x96c321555592c67e,0x9137a5b748ec9633,0xc80792c034b64920,0x33e15615604dd36d,0x11da19a490302492,0x6444184034814102,0x840a7409e115784,0x4dc961eee84c9633] := by decide +kernel
theorem a4 : Q 32 [0x1a00,0xf41703a036e06204,0x59c1458279e889b8,0x240f077117b6db6c,0x78edb6c16db265,0x6c0dca9ca86bc233,0xf48abd2dba5664b1,0x9a59649249059604,0x113b09309308b4db,0x4405d0cf6db6db6d,0xb05835f4ef4ef0ab,0xe2bfc53433db6db6,0xdb6d82db64b6196a,0x435e119fa455e96d,0xd215eaa4f6d987b3,0xf621a01b0f6db61,0xb6d82d86145c435f,0x155e204ec32a7a79,0x74678074edb6c0cd,0xb6d819b6c0ed9020,0x82a93f82c65d555a,0xa03f4b6dd00fd924,0x86db6db64035c24c,0x24c16ba4df479433] := by decide +kernel
theorem a5 : Q 40 [0x1b424104,0x11b6db0d01c98206,0xe084d12d705a7398,0x1390415cc08d0192,0x482b0746084c145a,0x28b05a7001e22f6d,0xb6db6db6066db2db,0x3966433c0619f49,0x4f80c63c87c30584,0xc158121e4b02b2c0,0x90c508f14f3d11cf,0x15a60f20a2c102f9,0xb0208db6d8492022,0xce081b8218e88638,0x284f07702600ac00,0x510082b0049a388,0xb805f2a68a2e34c1,0x6f0203c903018086,0xc1040dc1c03d85db,0x38070102f450a85,0x408a8b8086c11492,0x4104104104104104,0x3608213db6d819b1,0xf621ec43536d81d,0xb0381ca92392d13e,0x9137a481e91dfa13] := by decide +kernel
theorem a6 : Q 48 [0x49949249942a09,0x200a6001c7207611,0x688cc16f421e4a08,0x21b20ee621edb03a,0x62189ca88a054055,0x621b041052499249,0xd9005f6db6d8101,0x80f6db6066db2a76,0xc086f021bcaa1b82,0xd13e9157a5a74acf,0xd09c826062241060,0x20832480e4c10982,0x18e8a2c169c01781,0x3db6db6db6c0cd93,0xc2cfb27855f26be2,0x9c09edb6db6db6c0,0xcdb65b60703a90cf,0x5b3fd22af4b4e90,0xaf0d84f6d887b63b,0x6305643db6d81db6,0xc28bb0381040686e,0x3247a409c06d321,0xf2e84c0acd001904,0x3208051040082,0x89036130586786d,0xc1dd01f0db4cd00f] := by decide +kernel
theorem a7 : Q 56 [0xd,0xb6db6db6d92db65b,0x618038fcd86cfec3,0x19f61c2fd0af5477,0xb30f661ecc3d900d,0x87b6db05b6c16c32,0x71adb0c91d86ab6,0x193790f954778060,0x3db6da6db6da0db6,0x4369a654764bf9d2,0xe0f4aae9859a01fa,0x30f49987b6da2920,0x363055609e7a2ab0,0x445e730773606001,0x60b45a02b306f608,0x63a2930617077005,0xf6db6db6db65b6d9,0x6d86041a1fcd8619,0xec329f61acb90f86,0x4b1dec0ed3607604,0x1485598a11e8a4c5,0xa704760f208ec6d,0x22db6d90404edc1d,0xc1dc0c7446721625] := by decide +kernel
theorem a8 : Q 64 [0x369b6db0830,0x92240acc1bd8206e,0x8a4c185ce60ef0c7,0x6c76db04b08b3,0x9cc55c02f45271e6,0xb6021a040982040,0x820429ce60ee04d1,0x19c0a71282b02c35,0x8121ac0ac8104116,0xc629e7a2ab1445c1,0xe415582abda42418,0x83b6db680acc1bd,0x821345260bce7300,0x5f6db6d830f1db6d,0x950d6db2a76c0dc0,0xaa1d6d8689ec319f,0x61c2fd5992c77168,0x306619082b9a690,0x1b182ab05168aac1,0x117800f077b30f6d,0xb60c3db6dac7ac78,0x59f0cfe30fc5383b] := by decide +kernel
theorem a9 : Q 72 [0x36db1d88,0x7b30c338edb6d36d,0xb41b0a2cc43ad90e,0xf64309d29321bcdd,0x9532aa4903024920,0x60490a8200840826,0x85782f8668ecd09b,0xa933667b004c8b6d,0xb6584e60ee730268,0xeae3cc4aa1ad6a64,0xd36074d4886c4924,0xa80d61630410402,0x8a2892490d90d010,0x6468b041900810a7,0x398ab88b44672460,0xb7800f0180605d34,0xa58e2ae2ae54d15,0x5c8582dedb6db6db,0x5b6cb3cb3c2cfa7,0x78c7f14e0ef6d807,0xb6db401edb6c53cb,0x3d63da3d3bd4b05b] := by decide +kernel
theorem a10 : Q 80 [0x6db6db,0x6db6d06db2db2d31,0xafe643f990c33e91,0x97218c782c03e2d3,0x1c9698ad1605660a,0xac109a29305e7001,0xe73b6db6db6d82cb,0x2cf2cf64f06be79e,0x29ce76db6db53b6c,0x9401e59eb1ed1e9d,0xea5e29c007db6db6,0x80321edb6d06db26,0x46ca9d0dcad6fdb1,0xd213a4674cb0cbb6,0xdb6c16db6c96db2d,0xb0c090c86cfcd361,0x9e9b0d74dcce90af,0x35f0f6db30f6db04,0x830f58f047e0d7cf,0x3c53cb3079db6d96,0x1b6d93382d930f04,0x8d78601d6c0686e9,0xb0d701bcc87caab3] := by decide +kernel
theorem a11 : R 88 2 (p [0x6d,0xb6db6db6db6932cf,0x2cf64f4ef52f14e0,0xbedb6db6db6d06d,0xb21b2d353f3f4774,0x84e927fa47dcd00f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp8u4d3
namespace Cp8u4d2
def R := chunk B p8u4d2 p8u4d3 90 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d2 i n := chunkSafe Cp8u4d3.safe ok
theorem a0 : Q 0 [0x97a6901d20,0x3a407e84780e94da,0x6c074a6fd869a69a,0x55869a55a55f666f,0x3a5ad3c6f471b557,0x8d94e59462e8438c,0x4002030434320b07,0xf00ee31188c45a41,0x1c2180580888203,0x78560b04342a28a2,0xba2bb0d80b99cccc,0xfe16236988db6230,0x7c71c712180c878,0x9af1067c714de243,0xc417f121d243c4d7,0x8d34ab49af579bcd,0xe6a0f1b69c6d4fe3,0x7ccce51081480181,0x5821a1900ae0560,0x122c10d009e29069,0x3a8a6520d84c10d0,0xa924c349761b0df6,0x9667ef3f5a6736df,0xa5ba411c07480e90,0x1d2035407480e901,0xd29b0d81fd34d34a,0xa6d3486e954370b5,0xa785a83c6d27e36d,0xb8d8ecb729a06e2b,0x34561bb4362b0d8a,0xc0bc56eda1bf4362,0xbd4d0d9a1b35d75d,0x34361b69e8da6d36,0x9a4f98ce3cc61331,0xcb481380e901d203,0xa406ada03e03a407,0x4faedb4d34d2ed34,0xd2abaebadb5576da,0x9fb6db66338f318c,0xcc72aa02ecaacaac,0x9b69ac807b2ab2ed,0xa0b65557554d54d7,0x4d55d76529803f25,0xb1d98c26631998e5] := by decide +kernel
theorem a1 : Q 8 [0x4c37445d,0x30d24920085500c1,0x621e841d30d30d30,0xd6a9862d2080d248,0x5403fd5290142aa9,0x14500b548ae8aea4,0xcdbd26ab1185788d,0xb62300761b0d86c3,0x61b0f101d0d861ee,0xc361b0d874b0c3bd,0x86c361e34d0d874d,0x3ab0d5a5266de935,0x5c6d19e36a7f1be5,0x263344b4a9403492,0x285500d073a6524,0x89142a837d52954a,0xaa49a52a90242aa9,0x2490aaa42a4eb0ce,0xd269385164b6d9cc,0xb7486b80e901d203,0xa406a80e901a6c07,0x480cd0cfa69a6955,0x5a6936957555a1ba,0xad571b3cf8db6e36,0x3b198cd50c765565,0x564db4d642fd905b,0x2eda6b2aaaeaa6aa,0xeba6aaeaa16e7de1,0x5e8ce8b3cf319c79,0x8c266319a4903024,0x9264441840348541,0x420417421e10a7,0x8411e10377409e10,0x1749249129206040,0x25c03b8057013e00,0xbd101f001e210031,0x834520d94820394,0x8340005060868640,0x24410d0ac1608685,0x45145742b0d86ccd,0xe7ec2fd69eadbf65] := by decide +kernel
theorem a2 : Q 16 [0x8437463e10e404,0x10603010dc1582c6,0x1e0bfc218b482030,0x7584304070868c06,0x301177868a28b05,0x74574104105821b0,0x436086c279314f4d,0xf1185788da623007,0x2190c06030190c06,0x4364862de9b2180c,0x8603218b390e9a69,0x21ab480c07a80d90,0x1993993993993c6d,0x19e36d38df21309c,0xf64a600c114180c0,0x437057057e5a48a0,0xc06021b82ae4eb29,0x5d9482eca492498,0x86c97410410d821,0xb0436086c167fe29,0xe64e734582da7e96,0xe914701d203a4074,0x80d501d2034d80e9,0x1ba27f4d34d2ed3,0x4d2ed2ed2f9e7fe9,0xbe64f1b3cf8da4fc,0x6c768b09edb6c0cd,0xb601ec035107b6c0,0xed902082e88b92c4,0xdc961ae4b0c74d81,0x3ba02fb6db6db6d8,0x18849d083a0e7425,0xe82ff00fa201e896,0x8068969554a5512d,0xc52080d2492141,0xaa01a490a82aa94,0x80a15548a2855522,0xbaa949a4e155c216,0xe4b6deb2893d3480,0xe901d2038447c074,0xa6d3603a537092e9,0xa69a5525d34c34ab,0x49b79b7ced0de367,0xdf1b5578d94c6633] := by decide +kernel
theorem a3 : Q 24 [0x30d86c361b0d,0x869b207847fd86c3,0x61b0d878a6e864b6,0x1b0d36c3a1b0d36c,0x38587092ec75b44f,0x3ff44f43744f5a72,0x994c763b4c3547dd,0x30d2492082a8064b,0x1ef4c34c34c34c34,0x4b4c30407079d248,0x40aaa5205055520a,0x4b54821b0477c77,0x6339f4df39f559cf,0xc2c6dc01d86c361b,0xd86c3c58743618e,0xbb0d86c361e243a1,0xb0d86c301b0e86c3,0x1b0e161b239eeba,0xda27993a27aad13d,0x41f9e4763b108148,0x18105821a19038e,0x560122c10d037e2,0x90693a8a606c5309,0x821a152498692ec3,0x61be94c6df9f5167,0x319fa5b001904004,0x8838198191441002,0x82247463fd1aff4,0x51dd0c7f40de1017,0x1099019041067,0xe0bfc15f834e885f,0xc02f001f3d8039ec,0xd83482030417006,0x82e00e414106030,0x10dc15930180c043,0x70d145160aec3410,0x410d821b0436086c,0x2664e0b7cfd42dc1,0x6d3f6519fa6901d2,0x3a4060b19701a6c,0x69b01a6c060bf69,0xa69a55a69a417482,0xe9c99939ff9ffc6c,0xfbe37a38d94c2613] := by decide +kernel
theorem a4 : Q 32 [0x1b48b6db641,0x1093e11fc1df82b,0xe8873c057001e932,0x9249328541240123,0x825f046e095c0aba,0x21be013f127ea76d,0xb6c9bc48e0fbb30f,0x26f26f30f26f30c1,0x8612f6db53936a6d,0x937a95b26f520e07,0xd07d59d6f367ff9b,0x9de6e97e96f421e4,0xa0821b211fcc43db,0x6074c43108dd4450,0x2a0241e21b041052,0x4992490d908bc159,0x8229e7b498267f98,0x7987b6db621ec562,0x1e61e21e4de61e01,0xe618244f887b6d88,0x7b15b6c43d4ad887,0x8860e46b0487d9ad,0x80cc9f369301bcc6,0xdcb7b6db41b00f62,0x1ec43436d90da699,0x51f72590bd228f48,0x6bd208f080be003c,0x6018174d02840f0,0x83e0f3c13f4433e0,0x1f81bf44b4c34c34,0xaa61a61a25a61885,0x2a92490302a80692,0x420555290282aa90,0x50555215548edd64,0xb7cf25aac970bf65] := by decide +kernel
theorem a5 : Q 40 [0x106468b041900810,0xa9e15bc20f82ee88,0x7fc06f037ea1ad6a,0x64d36074d4886c49,0x240a80d616304104,0x28a2892490d90d0,0x476084c9498333c5,0x5f987937987987a9,0xc9bcc30691594bea,0x76db6c54f9360cdb,0x6d4ea54db53a95b5,0x3a907254157d29f5,0x9d8d37934d9b7a6e,0x664ce00fb6db6db6,0xdb41b6cb6cb4c6b2,0x97218eb90c5be90f,0x72183382c9de2d31,0xc9698ad1604a3c12,0x270459d10ef0417e,0x12fc23746b46b49b,0x46b4c354a6530c26,0xd1ad249205035ac5,0x248206b58a410556,0x20a06b44306b4436,0x5d6c99392d26cbcc,0x99e561b0d86c361b,0xca3d862b35b0d86,0xc361a6d864b35b0d,0x878a6e869b4db0c5,0x6c325b250f5bada2,0x7993a279b7a27bcd,0x6653e7918ba4fe31,0x80c10d0c82c9d,0xc1378c4623116904,0x7351880888212f8,0x560b04342a28a2ba,0x2bb0170d267598db,0x8ec461311a4c4733] := by decide +kernel
theorem a6 : Q 48 [0x36,0xdb6da00c87b6db41,0xb6c991b2a74372a5,0xfe90bd235f489bd,0x214f080b80868102,0x6081020810b3e10f,0xc1df834e8897c09f,0x1fb6db6db6da0c,0x55f893f167e19fc2,0x4f825c007edb6db6,0xdb6d06db21b2d352,0x52fe8ffd232f488f,0xd211e693b88400c4,0x20d1483652080e7a,0x60002830434320,0x1220868560b04342,0xa28a2ba1586c3499,0xf9f477e84f519fb2,0xedb63b10f6618671,0xdb6da6db68361459,0x88650e431f7218c7,0xd222e430877405d3,0x2aa4903024920604,0x90a8200840826963,0x82cafcd1ef3461dd,0x10f341ff6009916d,0xb6cb0855f08fe10f,0xc17f4441e03b800f] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp8u4d2
namespace Cp8u4d1
def R := chunk B p8u4d1 p8u4d2 56 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d1 i n := chunkSafe Cp8u4d2.safe ok
theorem a0 : Q 0 [0x1afa6901d20,0x3a407e8d380e94da,0x6c069b01fb0d34d3,0x4ab0d34ab4fb48b7,0x8a789787fc6c31e3,0x610f1b03f19f0071,0x8ba32e3100080c10,0xd0c82c63c0c38c46,0x2311690407351880,0x88820bf8560b0434,0x2a28a2ba2bb0170d,0x17716f1270f71185,0xf88c1fc4606f8e38,0xe2430190f135e22c,0xf8e29bc48788afe2,0x43a48789af1a6956,0x9d4862ae29e23e1d,0xf1b0b78d83bc6c0b,0xc51c01c420520060,0x41608686409f8158,0x48b043409b8a41a,0x4ea2981b14c26086,0x8549261a4bb0d86f,0xa25e24e23fe8579c,0xc1bfd027a445c074,0x80e901d203540748,0xe901a6c061b10fa,0x69a6954da690dd21,0xba441c3fc3dc3be3,0x614f1b0678d80f87,0x38039a1be2b34561,0xbb4362b0d8ac35c5,0x6eda0b1586c57a9a,0x1b34366baeba686c,0x3619e18e17e16e15,0xe14e6305f3180b98,0xc01e909f01d203a4,0x7480d5b425c0748,0xc160376da69a697,0x69a6955d75d08f08,0x707f07706f067318,0x2f98c03cc600ea82,0xbb2ab2ab26da6b20,0x9ecaacbb69beaaae,0xaa9aa9ae9aabae82,0x381f81b81781380f,0x98c05cc601e63007] := by decide +kernel
theorem a1 : R 8 3 (p [0x24903024926444,0x1840348541004204,0x17465e11bf8445e1,0xdf7427e10574924,0x11212060406bc0c3,0x813f036e035d1097,0x9e210031083452,0xd9482039e801800,0xa0c10d0c8048821,0xa1582c10d0a8a28a,0xe8561b0d177157f4,0x41fd0cfd423fd047]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp8u4d1
namespace Cp8u4d0
def R := chunk B p8u4d0 p8u4d1 11 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d0 i n := chunkSafe Cp8u4d1.safe ok
theorem a0 : R 0 1 (p [0x5415,0xd955955936d35904,0xf65565db416caaae,0xaa9aa9ae9aabae82,0x381f81b81781380f,0x98c05cc601e63007]) = true := by decide +kernel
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
theorem a0 : Q 0 [0x41a24b2c90214c8,0x24944921b6d85150] := by decide +kernel
theorem a1 : R 8 2 0x12408036164 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 10 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0xd4,0xec03db10f640e00f,0xd807b6241db6176c,0x8515d17654b4f342,0x5e9a6801c96da552,0x490042400e921410,0x9214508514214514,0x10561411403b02b0,0x14508116d02ec492,0xb64b138224020e00,0xe0700c1045d22060,0x2834aa4926440924,0x818124c8a820084c,0x8208c16d90672048] := by decide +kernel
theorem a1 : Q 8 [0x8323458,0x20c84190081b6c92,0x53a01742cea169a7,0x1b630c1603608050,0x881c03403205d84,0x2410495851761414,0x5142040bb030924,0x1249c28bb0a08a28,0xa0822ab524908124,0x9030248541015821,0x208b4012410000c,0x8201456208010410,0x1882b892490a2961,0xe602fc1679201e25] := by decide +kernel
theorem a2 : Q 16 [0x924,0xc092a9264415a01,0x90d2050408210296,0x596c96c925902864,0x7f0380795a9248,0x409248181240a080,0x3684082924aa4941,0x92491ac088319659,0x26524824903024b2,0x49248249549240c0,0x9248181242a08021,0x2080b4082081040] := by decide +kernel
theorem a3 : Q 24 [0x1a2db20,0xce4090ad49242049,0x240c092059410208,0x15a0406b6db6176d,0xb6db677602e25249,0x2492428496188419,0x1b68b00832106402,0xa082b0a08201d8,0x1580a28405541176,0x2495b2589c102401,0xd2a92a9210261a49,0x30248141020840a] := by decide +kernel
theorem a4 : Q 32 [0x1b6db0336d807b0,0xe20c87b6c0ea760,0x41070b4012410000,0xc820145620801041,0x1882b8ad4924204,0x9240c09205040821,0x28062c82c041c05,0x158a0da28a28b051,0x5c820ae4c3412032,0x492082b930d0480c,0x9225524932204924,0xc092645410040ad,0x20808400945c100] := by decide +kernel
theorem a5 : Q 40 [0x35bb6db6536,0xdb6066db03b60410,0x700e090191425160,0xc06032008402cd1c,0x8f88b25170b3c4b,0x1021448448993684,0x3d0410572047ec48,0x3a621e820ac91499,0x2482bd0862082b98,0x1986820ac5064920,0x860805020700d01,0xa9db6db2843db6d8,0x19b6c0e01ec0820e] := by decide +kernel
theorem a6 : Q 48 [0x8004c402008b4,0x49949249942a092,0x21a04098204082,0x2010cb040000,0x2080401000010104,0x4c10204100602c0,0x8005040582040820,0x832345820c8040] := by decide +kernel
theorem a7 : Q 56 [0x495dd24809d2645,0x41240602c5802906,0x42005e0100011008,0x3201012a92484092,0x48181242a0802102,0x81164194009c001,0x6468b0140405e92,0x480212027490a084,0x90a82145085170c4,0x419d02002081040] := by decide +kernel
theorem a8 : Q 64 [0xa28a28848,0x20a4801450283680,0x44020c8040039c1,0x640e70db4c10642,0x1450124924924816,0x5048902ec2120824,0xac28b85c0a028a10,0x420c8d16082bb80,0x404994924ca15049,0x106408820c8040] := by decide +kernel
theorem a9 : Q 72 [0x30c704,0x19d86da608290049,0x9493290492490302,0x4b0c700833b61b1d,0x310e2cc358092205,0x2481812490302492,0x46b0220c64434924,0x904484818124ca49,0xa824b0c70010640,0xe70d8ec4cc106420,0xc922920618808323,0xd16083210645040] := by decide +kernel
theorem a10 : Q 80 [0x61801805b6db,0x2c00016090480640,0x30da6080db69820,0x84b503ad4001b842,0x8600400df0412062,0x82041030c70000c,0x36db6090400c31c0,0x206b1821b4982900,0x21819300903585,0x2009955248181249,0x302485410042041] := by decide +kernel
theorem a11 : Q 88 [0x12023e820ae4,0x3fdb03b4820ac51,0x6491204298721661,0x5611628cc48d0053,0x1c85584592331238,0xa0912041501ad410,0x1064920af6db6db0,0x35edb6db64a1a001,0x86db6d92002432d1,0x1af0380608cc30a2,0xd240410441549344,0x6bc0e0182300c21a,0x69a08051451669b6] := by decide +kernel
theorem a12 : Q 96 [0xc02c,0x514459c71c08f25,0x271e625d24c20c24,0x924586216d020820,0x4100514514424105,0x6c0ac05142028278,0x386382009e073b6d,0xa0083210a280020c,0x8196080401000296,0xc051167171e02392,0x938f3005e1611671,0x5700fc949c798027] := by decide +kernel
theorem a13 : Q 104 [0x4014c7,0x215611648cd48e44,0xa08187308083810b,0x201e93c7a4803db6,0xdb60407b06f6db03,0x36c03cb601e0703b,0x6d82d967967b478a,0x7a96259208261410,0x7404d720c0832408,0x1418808801bac10,0x408200c021b68104,0x10208030c1603608,0x520881c034000b8] := by decide +kernel
theorem a14 : R 112 6 (p [0x3013e707,0x702628cc44b80374,0x9203c61d60760260,0x80fa07f176061248,0x249385170b811451,0x411411029638ab88,0xb255704bc0138000,0x810b1671c71164a4,0xe05f8976db0a2a29,0xa49a49a45e00f265]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14)))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 118 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0xd4edb6d90380df,0x6db0a0edb0a2ec28,0xa28aad2e66f356dd,0xd569aa05fab6c902,0x7149a45245245245,0x24d16d4407c52452,0x450172514416282c,0x9249269a49249755,0x269249249349d492,0x7524d54977565926,0xa49249206040a61e,0x6107c42c34c16d89,0x524912090531c81d,0x848f01346abc4a00,0x745a28304745a008,0x41b01b6056421510,0x88491048412e7a2b,0xb3d108a28ae825c8,0x642bd4ca65500f4c,0xa65505d4c8353295,0x49265322049246b0,0x6049322a080ac109,0x9041000010000080,0xc7e881001d00680,0x68a0c021a82b1181,0x1400840a40105821,0xa19000e00245821a,0x2514834910426034,0x2a692493a8561b0d] := by decide +kernel
theorem a1 : Q 8 [0x2c92250c2a,0xfc72076179c55ba2,0x3312a4ca49249206,0x429610dc20f8858,0x6982db12a4924890,0x47490a5843710b08,0x3e18fd146f12a552,0x65246b0084811d26,0x50a48490a8202842,0x8ae9b4b99bccd2d9,0xac5fa81f9b28a082,0x90a0814548014504,0x55492f346524b64b,0x4c96d9204e4ca2a4,0x8925242b20944a03,0x73b7a5a2f3468bd1,0x69a2db4407d19410,0x5005029905406022,0xd2c56da33fe296c5,0x698a02e2ca932924,0xca485812428a5899,0x84c705b0d345b625] := by decide +kernel
theorem a2 : Q 16 [0x4,0xb6030180c0612483,0x1883060228b0114,0x104104106d76960b,0x7982fb4bbad375b6,0xeca92152490390a9,0x206041e62510b083,0xe1a64b6c4a2d0049,0x400032080510410,0x560820c81ba582d0,0xdc370b75b61b6986,0xff7addb6db29b6db,0x336d85db020a641,0x56960b4375616a82,0xbaad375b61d00010,0x1821a1900015e228,0x304348601a48821a,0x1581b160361a1b14,0x515da59615869acb,0x86a5524908124903,0x248581020840826,0xd2c16f33523cd69b,0xadb36556a4921024,0x92060490aca08022,0xb08060826d2c1686,0xe6c2cd04f751bcd9,0x7621edb6db295403,0xa99a4c743b4138db] := by decide +kernel
theorem a3 : Q 24 [0x9240049401,0x265006b08862a0a4,0x35a733799b29b0b0,0xdb6cd94005062080,0x190410180d701ae0,0x30192d6ddaf30dcb,0xac2ed69db2edb6d0,0x6db41807b621a06b,0xd85ca2b2ccde6aca,0xac2d56986db69549,0x2400492500490010,0xa8290da5ccde66b4,0xcd8586db66ca924a,0xa49449240c083478,0x79841f10b0d305b6,0x2549255249205249,0x1ac08831903ba084,0xac263806f10b0d30,0x5b62510810806d22,0x30064060002b141,0x821a3d00d24410d0,0xac0d8b01a1534514,0x5742b0d868a0c509,0x49408228b01150a,0x2c050a4d2d179925,0xb2419c96992db265] := by decide +kernel
theorem a4 : Q 32 [0xc31c31000140821,0xa83386380010646d,0xb68b30c208104099,0x806c20002830d0cc,0x3432000283016198,0x68f40244342b0d0a,0xc161a15868545745,0x745745770c700105,0x40e46c40e76db4c0,0x2204101fd0540082,0xa12249204820821b,0x340645c413a63410,0x410410d45145182c,0x86c86c86c8687400,0x406086864720014,0x1819c61a6b011104,0x342b05821a151451,0x5d05b2c2b0160b46,0xb499499400492400,0x49401028290572b1,0x5b4e66f315c2ed6d,0x8ae5083010620820,0x14188201641040,0x60325ae0f6b6fd79,0xbb0bb5a76cb887b0,0xf601ed90db6da0d,0xb68360728cc03b32,0xccde6cc2d969dadb] := by decide +kernel
theorem a5 : Q 40 [0x904104d01e988274,0xe288c051dc4111de,0x30410228a288a2c,0x86c86c86c8682520,0x832304a14e42e74e,0x34d16dc79c955a92,0x48409248181242a0,0x80ac108186ca382e,0x47cd859ad375b66e,0xcd64904485814c72,0x763a602688cc4a1,0xd00010180370d0c8,0x2c23c720014180b1,0x88671011104342b0,0x580170d0a8a28ae8,0xae84820c8c825297,0x1e711de34d16dc85,0xc952482490302053,0x1c808703b0130466,0x2549044a0890531c,0x81d8477013446625] := by decide +kernel
theorem a6 : Q 48 [0xdb6db6db29da64,0xf493493412f91bd1,0x976db6d8078953b5,0xab4ab48bcdbc3346,0x5db6d929dad5a49a,0x49ac9fd54e8ca927,0x55a90a08755a9225,0xa55254036825aa51,0x2d12d215025a4da2,0x5a2588457451412d,0x26c57526d053a652,0xa994aa641b2d0c9a,0x954954908194ca49,0x30221a40a080608,0x21940a01a4925924,0x92c9209749019e49,0x5495485050572a52,0x8ac8e4ea492a994,0x80212490a08c500d,0x2a954854152954aa,0xacb068a1b7596806,0xc8a28550aa944b49,0x54ca552405080682,0x7d32825d2448a154,0x954a92abacb4a854,0xd4894154a924844a] := by decide +kernel
theorem a7 : Q 56 [0x6,0xa76db6c86db6d06d,0xb21b4d22b3b49a4d,0x545aaaba5b61b976,0xda9db6c0edb6c0c4,0xe3e9268668669179,0xb60cbb6d4edb6d36,0xdb10f6c434220f68,0x939d24d05ba55a0a,0x7cdb065db6276db0,0x3b6db606249a19a1,0x9a19a45e6d932a75,0x24924010aa01a493,0x2c3485042b8a4aa4,0x2a0aaa52a80ae854,0xd1450a9a15ea915d,0xa503d53b6db6d806,0x14ed0cd2a3a45e6d,0xed5a32e776db6da9,0xc0340ed5edb601b0,0xf5388a0edb6a7522,0xedb53a942a0582c5,0x14505ba7ffa9d807,0xb6db6db60629dad5,0xa49a49a09fcdb065] := by decide +kernel
theorem a8 : Q 64 [0x2,0x45245245245c4928,0x5160a2938924919a,0xd49389d4826144c2,0x4524924904b14974,0x92491459092486b9,0x3b226128a28a2892,0x8ec8ea51d4ec8ea5,0x1d4a28a46228a28a,0x21268a28a3114433,0xc125d045c4825145,0x115d151275c080c9,0x5115d4282d11514,0x514514722b221145,0x14512435c5269149,0x149149149345b510,0xcf149149152688a8,0x82c505924924d349,0x2492eaa4d2492492,0x693a93a9249aa926,0xea05e4bb887b00f6,0x1ed90db6d90db68,0x369a46693d90c749,0xa4d95580db76cbb6,0xdb21b6d0601ed886,0x81af69a4542fd269,0x35466aaae96d86e5,0xdb6da0db6836d886,0x850f699455b76a4d,0x519aaab5621ed940,0x92080190410180d7,0x50e020892d96d49,0x86c67aaaed45dadb] := by decide +kernel
theorem a9 : Q 72 [0xa3124ac28,0xe2246256076f3b4,0x75688cd145a23345,0xb68cbb00f6d807b6,0xd81db0aa76926926,0x9569179b68ca9209,0x12202986f70f4e1c,0x61168dbf8976d807,0x987807b00f10f00c,0x5769db077e61eda9,0xd8a3b30f53b621ea,0x492753a9275275d4,0xea49c4ea4ea0bae9,0x208a08ae8368a08a,0xe836a288a08ae836,0x8a08ae8368a492ed,0xe086c90457490e71,0x5d15d14515d15d15,0xd15d15d15dc4877e,0x88124545dbd14757,0xb617529149a3b239,0x360844947548c249,0x488a0b0891aa2282,0xd14492515d938638,0x100e7001636203,0x7bedb698008c0206,0xfa0a801054224900,0x944c245051751c8a,0x28a288b9148848c4,0x45251d514491a8a8,0xba8a248a2c349475] := by decide +kernel
theorem a10 : Q 80 [0x2100d,0x2b06882c1032026,0x56041c122c10d04,0x9baa2c1b0360d868,0x6c9104341a492489,0x420520082c10d0c,0x80ff00122c10d128,0xa41a48821303602a,0x692493a8561b0d14,0x19a1209381045160,0x22e17458526768ea,0xc919923325164b6c,0x9965b0180c060309,0x24180c0620c11458,0x8a0820820da0bb3,0xb05eac66ab7516eb,0x6dd94944c245045c,0x8a28a28929145119,0xa45108b8d1452311,0x14545115174545d4,0x5114515174545dd4,0xedb6d94db6d819b6,0xc08bb020820ab3b0,0x5a4d555aa8ba5b6e,0xcbaddb6db29b6db0,0x336d8101ed806811,0x5820ab3b05a4d555,0xaa1ef4a37bb28a0e,0x40b850418b0a30a,0xdab0a4877a23324,0x664a2c91992db265] := by decide +kernel
theorem a11 : Q 88 [0x410010282040,0x620c11691c512744,0x262d4c5a3715a62c,0xa00ac00056059040,0xb347047e04e54d,0x145c698960212420,0xae40726084c109a2,0x8b05a60a1fc96604,0x6d841592a03a3042,0x6084d14582d381ff,0x11600ac000560510,0x40029a3822f0272a,0x68a2e34c4a00745a,0x28304745a00841b0,0x1b60564215108849,0x1048412e7a2bb3d1,0x8a28ae825c8642b,0xd4ca65510f4ca655,0x5d4c83532954926,0x5322049246b06049,0x322a080ac102b408,0x2000020008100041,0xd18207fa00d00d14,0x1804350562302280] := by decide +kernel
theorem a12 : Q 96 [0x68024820001,0x90402c8200410419,0x37a30584c368b75,0x161b699b282e8228,0x228368a08a08a1b0,0x456ed0fa288aed20,0x8a08a083680c9127,0x490490450d926ba,0xcb14574574515d74,0x51457450d8a1b143,0x6e89b920840a420a,0xe0393050fc109a28,0xb05a6084e4a2d004,0x9040003208051040,0x820da240de4c161,0x30dae7ba25e1b699,0xbb30680248200019,0x402882004104481,0xbd182c261b45ba8b,0xdb4cd963b240410,0x603056086e0ac37c,0xb9050418086c0720,0xac864c0603010dc3,0x436cb14516021b15,0xd0410436086c10d8,0x6c50410018282080,0x28828368a0909a21,0x326a64a2c94592d3,0x2651400492001457,0x4249a9fd1a21344,0x268a2d145a2d3465] := by decide +kernel
theorem a13 : Q 104 [0x124ca,0x8824a009200d6110,0xc141486cb684cd09,0x9aa9f6a2cd69a552,0x5524004925004995,0x1042a0a43727e84c,0xd94d54f0da2cd698,0x1a0090000c8209,0x9381381395305171,0xa625141821209201,0x160b0582c9050292,0xaae884c954f25164,0xa2c969932cb60301,0x80c06124831060c0,0x60b0582c06d04104,0x105dc982c268b45b,0xa8b75a6eca0d0049,0x401800190402882,0x641041105703793,0x584c368b75161b6,0x99a21e00b0000148,0x5901904102702710,0xfe04c945c698967b,0x240450603010dc15,0x86d970376c251060,0x3222c364c060321a,0x1b24926021b25d04,0x10436086c10d821b] := by decide +kernel
theorem a14 : Q 112 [0x1a10f28208,0x6c9cedb6074c4313,0x6a410d044811049,0x324921b20a7c9208,0x21b3480c03490028,0x832021b10d444164,0x924364343a000203,0x434320002bc4506,0x8690c0349104342,0xb0362c0d88686c51,0x45769658561a682b,0xc340340002000340,0x15922010d4190008,0x1001446045001060,0x20c4104000283104,0x2c820040224b727,0x68a3fa137573ed69,0xdb2a35a4ca480092,0x46b5104940102829,0x579315cbe84c56a,0x9f6a2c56d3001418,0x820064104060a1c0,0x6b040224b44fed09,0x86c27aae7dad3b65,0x4928024a00920286,0x110c141446b4ed09,0x9a133697ed887565] := by decide +kernel
theorem a15 : Q 120 [0x1a2db20ce4,0x910a73982cf0268,0x8ce00381da4ca493,0x29215049205305b1,0x8305b013446625c0,0x3c03c0384a780780,0x74ea700f53807007,0xeedb10f6da00f6c6,0xedb41807b00f2143,0xc7642410810806d2,0x2030064060002b14,0x1821a3d00d24410d,0xac0d8b03602a68a,0x28ae8561b0ddb10f,0x10f601ed8e21ec61,0xa43c43c43db6c43d,0x883b00f538078860,0xeb35db53b1249c43,0xc430703a83ae843d,0x14821b36db03a621,0x8c03820120828a2c,0x92486c8e8361001a,0x562830434320074,0xac5060868b41a0d,0x24410d0ac7457606,0xc1a28a2ba1d86c37,0x421e920821b204e6,0x21c87dfb6074c43d,0x1115f80c80c0455c,0x4364821a4932490d] := by decide +kernel
theorem a16 : Q 128 [0x6800,0x31010441c40d710,0x504c9c09c09ca982,0x14f1a6254aa49264,0x40924818124c8a82,0x815a04134a60be,0x4d1d9a1374666807,0xc920826901822920,0xbba20c0459c40414,0x419010d886a20516,0x4924364345a00920,0x800064100a208010,0x41b4481bc982c261,0xb5cf745fc36d30df,0xed2a924840924818,0x1242a080210209a5,0x305f268ecd09ba33,0x3650056009000641,0x4c9c09c09ca9821,0x3f1a62501080122d,0xf040268e1f7c45c1,0x774425e31f8941a0,0xac406080d605bc0,0xa4c105605104028a,0xe8a240de8c57d01c,0x3753d5161b62f365] := by decide +kernel
theorem a17 : Q 136 [0x6018174,0xc018108a2ae2ae58,0xe54c555c8582de00,0x3c05d340a58e2ae2,0xae22d155c8582de0,0x1edb6d96db6da0db,0x64369a656c64b55d,0x28ba5574c2cd964d,0x10359e0b678390e8,0xb67830b05c70b7b6,0xc36db00f68325db4,0xebc3bd53cabd0b12,0xe003c01a300c0ba6,0x1006048269638ab8,0xab953455721625c0,0x780c0302e984018,0x814b1c55c55ca9a2,0xab83b05bdb53807b,0x6da9c0306901ea77,0xbb6dbdc03066a753,0xa9d4a567bb6a7529,0x37b53a907dc0fba9] := by decide +kernel
theorem a18 : Q 144 [0x1b6db21b6d06,0xc43d886820f69a65,0x5d9c777b54774aae,0x9859b2edb6c090f6,0xdb033621ed8a0764,0x839955b37b54760,0x35cf01c2f5976db6,0x1b6d82d887b6296c,0x90ccc2d9bdaa3b01,0xd2f80d56acbb6c03,0xdb6d86d887b621ed,0x88686c976d483a1d,0xea9e55e8589700f6,0xdb6cb6db6c0cc03d,0xb03b6408395b192d,0xc5e9717a573e9858,0x6ff7807b6db65b6d,0xb683601ec0343698,0x732b6325aae969f,0xa5574c2cd9700f6d,0xb6cb6db6d0601ed9,0xda6995b192dc3e9,0x5cfa5c3e9859bb31,0x80609d3081455cb1,0xc55ca992ab90b05b] := by decide +kernel
theorem a19 : Q 152 [0xd087,0xa0821b20ef6db03a,0x62189cc41410d820,0x460a4932486c810f,0x1210410d90772682,0x723288a054043621,0xa20820a4932486c8,0x6a86b90419f8202e,0x435a89220a139821,0xa2410128c1649249,0x412221830406b12,0x230190155c10124c,0x464924e641041979,0x210e445106404871,0x1060301558820145,0x451924031e000213,0x4343200af101146,0x3ac434d6038d1718,0x8ab1061d5711821a,0x1545145d45d86c37,0x10f601edb65887b6,0xdb21b6d06d34ccf6,0xd97671ddec06ab01,0xc2c572e21ec43db6,0xcb6db6c090f6db02,0x2ec810733db65564,0xbbd80d73c070b765] := by decide +kernel
theorem a20 : Q 160 [0x30c70c400,0x2030086a0ce18e00,0x4083236db4c10408,0x2048438a0938727c,0xf6d81d01f989c351,0x140a80aac41dc104,0x14926492419f9065,0xc1b083400c024582,0x1a1903b0ab009160,0x837e06dc520d25c6,0x2981b14c26086854,0x9260d392ec361ba1,0xe41041bf9310e6c,0x883a22089010d882,0x82c05928c924835,0xe002c01c8080db80,0x2c222010d00760,0x4518020c848a204,0x920821b262183310,0xc0d2230190410d88,0xc2649241afc31c00,0x82a00ef00eb1b1d,0xb69800020ac16010,0xb682b0224903421e,0x5041069e46f7db6c,0xe9886244e20a086,0xc10124c92486c80b] := by decide +kernel
theorem a21 : Q 168 [0x2490492000ed81d,0x81d80ff08b446621,0x692492490808ac20,0xa61d6076053c04c,0x51989468b208429c,0x6f78f4f1168a4e56,0x389526524aa49265,0xb024900814c06f8,0x8981d845a2931289,0x164112276e0ee0ee,0x21fa23383b12a4ca,0x49249942a09200a6,0x1fc7207611688cc,0x16e41dcc43911241,0xd310c4e548288043,0x542502a02ab12182,0x82924c92490c831,0xfa10f4504366db60,0x74c4310172050410,0x41451649243641c7] := by decide +kernel
theorem a22 : Q 176 [0x1,0x908538eb83b88b44,0x67247390085c0081,0x7803be010384440,0x4419080ff844003,0xee0002130434323d,0xe3ce077c620228c7,0x580ce20222088c10,0xd0a8eb8e7a28cd51,0x761b0dda9db69b6d,0xb20bb6876877aa79,0x27a1625068010701,0x820ac0158149820a,0xc416080515d82c81,0xb59b8ef61ba9ea93,0xd96cd941c05141c,0x282261458a0b806b,0x12e345664d4c9199,0x2ab24b64ca083802,0x562830578020e21,0xac2acc571a3d316a,0x62a4c52d8b2e003c,0x30174c261409638a,0xb8ab95345570b625] := by decide +kernel
theorem a23 : Q 184 [0x4da08241dc0a0,0x8273a2381d010d8d,0x4c10129510592490,0xd90d1b48b6db6410,0x13b707707710fd11,0x9c85895249944a09,0x24010b8298e40ec2,0x2c91982da492a854,0x124810a603ee390b,0x303b08b14660b692,0x48224240c0814c72,0x7606bc04d119895,0x26524854124014c1,0x38e40ec22d11982,0xda55249081249030,0x248541004204134a,0x60be4d1d9a137466,0x6ca9244803b6077c,0xec0ec21fa23310b] := by decide +kernel
theorem a24 : Q 192 [0x36d807b6d,0xa6db6c82eda1da1d,0xea9e19e858945d81,0x848045270a2e9a60,0x4514504504929a31,0xfe4aac954f246649,0x6c99494b61411722,0x28a4a24844928944,0x8541268a4c249245,0x1891613053492487,0xd2652492650a8248,0x2981871c81d845a,0x23305b02c8b600a5,0xb6db208083b83b83,0xb887e48ce42c4b80,0xf0180605d340a58,0xe2ae2ae54d155c85,0x82d9290a2830126a,0x289391445c892497,0x1a2540a824d24526,0x24d249149749249,0x14990536126ac300,0xc4124901f182eb05,0xfd119830b047725] := by decide +kernel
theorem a25 : Q 200 [0x72000812f8188,0x8a30046083be801,0x4181054245100005,0x8c31010257011100,0x830e062364660832,0x10a881863800020a,0x80fb1b1039c363b6,0x982249e201091d05,0x40082a10549240c4,0xf38404915123f451,0xe76d91d13175211c,0x1a38044947591124,0x94494752622282c9,0x9aa2282d127421e8,0x2086c9cedb6074c4,0x31b10a086c104149,0x26490d90d9399042,0x378202e4e6488a20,0xc13110d820845e8a,0x305924c310004089,0xc0e40d88d9198002,0x82c4011821a11288,0x1a9db6db21b6db41,0xb6c86d34ca8ec777,0xb569be955d30b365] := by decide +kernel
theorem a26 : Q 208 [0x618e004082a30d8,0x800bdb698008004f,0xf018043502770851,0x40039c3100510080,0xb419c31c004191b6,0xda608204100026fc,0x3102030080b419c3,0x1c000832361b1da6,0x14820ad02081a10,0xf40a086cdb6c0e98,0x8636304104105145,0x924364340c400050,0x60039c3100080c02,0x1a06db4c10408202,0x6554aa652a9905d9,0x68353299267e5329,0x54ca55321d968353,0x29240c0921504010,0x810472ef20002830,0xe18487148c45a41,0x1cd46202220846e,0x89e0b04742a28a2,0xba2bb0170d267e65,0x55955976d35925f2,0x5775976d05b2aaa4,0x7e1b35575d35575d] := by decide +kernel
theorem a27 : Q 216 [0x1b6db6d36,0x3b6db4d8edb4db2d,0x31ad664392721d13,0xa6d2643799178e78,0xc361b1d3026093e7,0x3e73e7111d150f8a,0xe089f6db6da6c76,0xdb6836d96d9698d7,0x5b21bdf90d11e9ae,0xf21a1b82e5db6db6,0xdb2da0a9679c7827,0xb57b9cf3465db6db,0x69b1db6da0db65b6,0x5a635d6c8760e43b,0x47a543c878de0b08,0xf126c2692620d6c1,0xba704268a4c1e673,0x3a60620010180485,0x267180141980001,0x4bc80fb10f506420,0x810401c8c46a1d17,0x505d9a8c4000a3e0,0x36c1682670594380,0x48820fb825c1608e,0x8745145745763b21] := by decide +kernel
theorem a28 : Q 224 [0xdb6db65807b,0x6db124edb2d80793,0x385cabaf955d213a,0x7574bcc172ec76d8,0xedb2d8edb6d363b6,0xcb63b528998d75b2,0x1dec8680e9b4990d,0xe649f2cd1698e934,0xc745a62b45815982,0xab0501d1498286f0,0x91e14fedb6c4edb2,0xdb00d0a9679c7911,0xf287e7bfca0e891f,0x88b4c568b02b3055,0x60a23a2a1e0a83c2,0x379c3812d315a2c0,0xacc1558288e8a4c1,0x79c1ef9cedb6db4d,0x8edb6d06db2db2d3,0x1afe643f990d11e9,0x61721bcc163cf269,0x8e4b45815982ab06,0x89d14982f383af39] := by decide +kernel
theorem a29 : Q 232 [0xc31,0xc000020a8c352363,0xb6d30010a2011d41,0x50851409a4d36046,0x1cd4886c8828208,0x4100a28a242b792,0x1b21aa1ad49a0868,0xd124902150e03585,0x8c104100a2c1642b,0x7921b21a31840004,0x600c9a50e000283,0x671009104342b0,0x5821a15145868aec,0x361ba10e221c8a24,0xa8205442af9a424,0x507404d704101058,0x805c0b028b2153c9,0x36db6d96c76db65b,0x6da6d9698d7c90c2,0x643bd80d26437993,0xfcbb0c40806db6d3,0x23ae3ae2ae04c5,0x49c798277db6db6d,0xb13b6db684e4b9d1,0xffb9c13dabcf3465] := by decide +kernel
theorem a30 : Q 240 [0x12167acc3d360,0x74d4886c51288d69,0x2a035a904041808,0x6c4828b2490d90d7,0x269b03a291248150,0x1ac4c60820805145,0x124921b215783611,0x834520d16904073,0xd00386aa00028304,0x343388048821a158,0x2c10d0a8a28ae876,0x1b0d90b1d6a64d36,0x74d48868d224902,0xa082080514516492,0x4356985c4bbfa516,0x24122c1458493349,0xa6c0e9a910d8810a,0x82086c105444924,0x86c86a86b5a40608,0x689124902a035858,0xc104028a2892490d,0x90dc31c000105402,0xbf1b11b6da600510,0x80b415002081040] := by decide +kernel
theorem a31 : Q 248 [0x49249,0x2492059412240598,0xe181bf03b0134526,0x267b004c8b6db658,0x4e60ee730268eae3,0xcc4a954924204924,0xc09215040108104,0xd2982db7cd2d9bcb,0x75766ca2a1090414,0x80a2822804929a3c,0x925b251648cc92d9,0x32a5524903024920,0x60490a8200840826,0xa1382f8668ecd09b,0xa933666802645965,0x3983b9cc09a3ab9c,0x89629091415012c7,0xb193485cf81c030,0x46018868d0410402,0x8a289249219218a2,0x35e94a4902a035a9,0x20c34c5bfb6d3522,0x16b8900249924921] := by decide +kernel
theorem a32 : Q 256 [0x61f820,0xc8060f86da608321,0xa2811671570bfd1,0x49c998c058b00520,0xc840bdc0204e62ce,0x2ae22c919c9182d8,0x2201064020429ce,0x62ae22d119c91820,0xf4aa492102492060,0x490a820084082694,0xc17c9aab3516e8cc,0xd91811641940bbc0,0x8539cc55c09a2339,0x2303b9a4db035b05,0xb3c145a2330645c1,0xe616c04191a2c050,0x214e7315711688ce,0x48c0ffa2f7492401,0x9177a4850424854,0x10a28428a694c8bf,0x935566a2f5199b23] := by decide +kernel
theorem a33 : Q 264 [0x6db6db63b21b,0x62182ab6a27ba782,0x7927a7fd1970c701,0xb1db6d30400b2b73,0x98ab8134527131c4,0xb89e7280922a264e,0x8a3cedb239268e15,0x1d464da428449475,0x511249460251d498,0x898f8a8928c31724,0x5762c3623092407c,0x60aac109a3ab05e6,0x8ee4ba10f410436,0x41dedb6074c431b1,0xa0821b040882499,0x2490d90d828104c7,0x288430f2668b02b3,0x556084d14982f38,0x3ef3900088041900,0x81109e70e2ae52ba,0x293933036f204262,0x2183c9015982ab04,0x268a4c179c1df83b] := by decide +kernel
theorem a34 : Q 272 [0x6c00d,0xb6db2c908b397b83,0xb813175710dc4b80,0x499fc832c0459c3,0x378e387de8b27c43,0x712e18e0020c8067,0xf86c762660832106,0x49149022ce38e0af,0xa293933c31010646,0x1a2c106420c8a081,0xa7398ab82ae8a4e,0x48c16f421e520821,0xb219be9887b6074c,0x4310a7e20a086890,0x4360b01649324921,0xb2197edb6c2edb6d,0xb13b6760b9679c78,0x2783bf739e64ca28,0xa28a212082920051,0x40a0da4a13a3c325,0xc64d2b92ede49939,0x333c48c3620e84c9,0x98492efeb345c68,0x84d1d5a3ca2f3465] := by decide +kernel
theorem a35 : Q 280 [0x126524854124109c,0xcf84870ab013452,0x6266020c8d160832,0x10214e731571168,0x8ce48c16c0c76da6,0x1009f3890f3e7111,0xd161795ee095e2d3,0x1c9698ad1605660a,0xac109a29305e7061,0xe73b6db6c0e01edb,0x6c0cc43db2db2041,0xccd6c06e2f4eac06,0x1301a1b82ff7b6db,0x6cb00f6db6836d96,0xd85d31aeb6435590,0xc274a4c86f305cbb,0x6db6d300f6d8eda0,0xd887b30d0d9698d7,0x5b21aac867df4a4c,0x8686e0b976db6da6,0x1edb6d0621ed90d,0x85d31aeb64370f21,0x84e98990e47c17b3] := by decide +kernel
theorem a36 : Q 288 [0x242c79,0x34d81d224902a082,0x8051451649242af,0x49206049240c0924,0x91ac08831910c4a3,0x9055e0760260a4c4,0xcd2481812491ac44,0x1844348541004204,0x136587936f6684dd,0x499af34920604924,0xc8883080690a8200,0x84082ef30ace11dc,0x21374670ca0d9651,0x834520d16904073,0xd003000141800244,0x10d0ac1608685451,0x45745761b0d18015,0x200991602ed96048,0x9cc1dce604d149c7,0x9895249241121206,0x4109c70c0ec0cb8,0x9a2ede2660604c8,0xb6db640459ce1ce1,0xc6e74543e283825f] := by decide +kernel
theorem a37 : Q 296 [0x3421e52,0x301821b36db03a0,0x2eb1b192682020b1,0xa0516492405c86,0xe18e083236db6cb2,0x89cce60ee04c54,0x9c79895435ad2086,0x89124902a035880b,0x80682014582c9248,0x6c869f86380419db,0xd8e98871661ac04,0x91030b3e3ae483c0,0x98a93898e2550d6a,0x4d0434689446b481,0x501ac405c8200418,0x86c0828a2892490,0xd90d1f421e814104,0x366db6074c431b18,0x20820140a2c92486,0xc868c00a0cc061b1,0xd310e2cc30820410,0x2163ce62ae04c549,0xc798267db6c7621e,0xcc30ce3b6db4db6d,0x6c28b310eb643bd,0x90c274a4c86f3765] := by decide +kernel
theorem a38 : Q 304 [0x9955,0x2481812490302485,0x4100420413509c17,0xc33476684dd499b3,0x39a424507404b1e4,0x521afa0532084c88,0x55f0410174402e74,0xa2c86af24db6da0,0xd8edb1d9860d78ed,0xb4db020cc6b0990f,0x921dec069321bcca,0x3e5c43db6c0cdb6c,0x76c620c87b6c2ed8,0x1041cca4c07ca6ef,0x6030980de76cbb6d,0xb0db6cc3db144361,0xedb0db040834379e,0x3ce37bc4260349db,0x2edb6db6db6d06db,0x2db2d31afe643f99,0xd11e950f21a8382,0xca1f0c70419d86da,0x608290085bf02707,0x60a4e4cd26524ca4,0x1249240c09205ae3,0x91281d8098293133] := by decide +kernel
theorem a39 : Q 312 [0x1b6db1,0x3b6db6c03532cf2c,0xf41be5f7c84f95bc,0x923fdb6db601edbc,0x7ac7b27a77a97bb7,0x25106c00186d3080,0x311673b71673264a,0x73ca58976db6d810,0x1edb6d819b6cb6c8,0x107535b05d8e99dd,0x213a6961b94618e0,0x10358c10da4c1480,0x42e781383b052726,0x7b1db1db6cb63b6d,0xb4db6d36c8198d7c,0x9ac2643bd80d2643,0x7994bcb887b6db65,0x887887b6d81db6c2,0xed960733cb293a6f,0x6030980de7eca004,0x3032601206b0a402,0x4e1afc1d8293933] := by decide +kernel
theorem a40 : Q 320 [0xdb6d86db6,0xd0659e1de427c13c,0xbef95bc12fedb6db,0x659ef9eb1e09e5f7,0xcade095f6db6db6d,0xb41967967bb7b27a,0x77a9625db6d8d9f6,0xc1659e897cb3da3d,0x3bd4b12e367d8ddb,0x6d0ddb6db406edb2,0xd8da942659d6d36,0xb34de8d36534dd2c,0xd976db6db00c6db6,0xcb3cb3da3d3bc53d,0x4b3b7976d8ddb6c3,0x6c43599ff56f2cf5,0x23e29ea58b2ec03d,0xb6db6803db6d967a,0xb7ac7b47a77a9625] := by decide +kernel
theorem a41 : Q 328 [0xd00490,0x4000320805104101,0x4180365305f21b1,0xdba330d84c372edb,0x6db0203db6db0330,0xf6cb6c8107535b0,0x5d8e996fa7274d2c,0x37fbdb601b0f6db5,0x38834edbddb6dee0,0x183353b53b534a9b,0x6a693c7d4ada9a7c,0x7a90703eea76db6d,0xa00f6db6d06db21b,0x2d3535bf6c74e8e9,0x9dd34b365db6db68,0x3db6376d06c03d8,0x686cb4d4d6fdb1d,0x26df4cee9a59b2ed,0xb6db401edb6da0db,0x64365a6a6b7ed8e9,0x837a6774ab79abbd,0xb6db6c03dbc7ab7b,0x27a778a7b992edb6,0xdb401edb6da0c03d,0xb21b0ba6a6b7ed8e,0x9c9d2cff4ca39bb3] := by decide +kernel
theorem a42 : Q 336 [0x36db,0x6db6d85076db6436,0xe714f14f2abe9dea,0x5932edb6c43d8501,0xedb6d85076d85170,0xf0b85d4baca7dba,0x7274cee9a5bb2cd2,0x69b03a03e886c40c,0x1046bf060304100a,0x2a22492436436693,0x4d81d35221b02820,0x820820152a051249,0x21b21a3002833018,0x15e988716218410,0x20810b1e2ce0ee04,0xc519c94133edb63b,0x10f66185407b6db4,0xdb6d06c28b310fe6,0x431d90c2748cc872,0x9bca39224b2713b2,0x3a23e8380676e28a,0x915214124aa5424,0x9249809261268a49,0x248ae930d48d6924,0x8249240c0814c15f,0x81d81c7013146625] := by decide +kernel
theorem a43 : Q 344 [0x202,0x34420d3036305560,0x84d155828ee08ee4,0xa245b24890276e0e,0xe0ee21fa23390b92,0x8004904158001904,0x1581441056010411,0x206e0bcb9f90df6d,0xda4f0dcac572ed88,0x7b6d8121edb6d812,0x1edb6066c0820e01,0xbf380f9d7b603c98,0xdc1ed976db6db6d,0xb6836d90d969a9f9,0xfa3ba4274afbd2ad,0xe6943edb6db4376d,0xb6d06db41b2d316f,0xf29b9cf4d8ed373b,0x4dd2cd94006086e1,0x86d30984e62ce76e,0x64c571f8d1e25000,0xa263860057a621c5,0x8861602410b3e1bb,0xcedcc98a9cf25625] := by decide +kernel
theorem a44 : Q 352 [0x36db6d86d965,0xb601a84a59e59e09,0xe19e59e951945001,0x248aa132284c4d7e,0xb345c6884d119a2a,0xb468bd1945105008,0x390ac8a05141b451,0x45259fd18992e324,0x49c94992db165010,0x640cb04020081167,0x398ab823e8a4e4cc,0x4a2820ac28208076,0x56028a10155049e,0x515992ab251648cc,0x90272651762495b2,0x589c1024dfcedca6,0x8f28aad145a23344,0x7d1941070070380,0x62822e91020c14a6,0x2a4d1498a93168dc,0x50171654aa492008,0x48dfd2428212428a,0x10a28428a694cc7f,0x935566a2f519ab23] := by decide +kernel
theorem a45 : Q 360 [0x35bb6db65,0x36db6066db03b640,0xda082ab3f82e26ab,0x87aa25f4b6ddd982,0x645b25809cc1dce6,0x4d1d5c79c970c42,0xda041040820459cb,0xdc1dc098a93883e2,0x5000102049c7c100,0x8b38e38e382ee8a4,0xe20f8952490141b3,0x833f071e05bc9387,0x8fa9d807b621ec,0x81c70fb00f6c483b,0x6c2ed90a2ba2aa53,0x49a4d549aa8ba40f,0xf594602219040012,0x25e19bc71c45a293,0x90b12a4ca4954924,0x90b0249200a6091c,0x14f82d845a29305b] := by decide +kernel
theorem a46 : Q 368 [0x480c030872f,0x203630556084d155,0x8291f077e0ec0010,0x10415846083be022,0x8c0122881addb6db,0x29b6db0336d81db2,0x6d041565bc17ab5,0x5c5e917fa5b6efed,0x5a92484092481812,0x42a080ac108104df,0x182df668ecd09ba1,0x5ea9efe01edb6d96,0xdb6da0db6436174c,0xad8c96aba5174aae,0x948f365168024820,0x1904028ac41002,0x820310570366de0,0xb3ef0db4fba1ee1b,0x4f3654aa4920604,0x9240c09215040108,0x104d42705e3b9aab,0x3687dd5d9abb8483,0x94060cb035b05d60,0x84d154707a60f325] := by decide +kernel
theorem a47 : Q 376 [0x680248201580,0xc820144100ac106,0x3206ca60be4363b,0x74661b94d098c021,0xb681041020811673,0x983b8131467107c4,0xa30c160360805208,0x81c03401d3886ef1,0xd7077026285bc06f,0x128bb08482092b0a,0x2e170280a2840124,0xa68f24aac9459233,0x2419c9945d818492,0x924e145c2e04514,0x504504929a3c928b,0x2466482fe01edb6d,0x96db621ec493b6c8,0x5c03c2e172bdb25a,0xae945d2aba5a5ce7,0xe5db6da6da6db6d0,0x2c17387796782786,0x7a5128c0581000a0,0x80b040810409cc59,0xc1dc099233883e25] := by decide +kernel
theorem a48 : Q 384 [0x124818,0x125524c882b40321,0xa44a080210209abf,0x30ace11dc213058c,0xd596649207410604,0x610c8079690ebf4,0xc0fcc11d82132466,0xcb25855fb6db6c3,0x6db601e0b6cc3c16,0x21e1807f301a23a6,0xefbc07290e535f29,0x249020301849240c,0x994853020436084,0x6d6c17635466acbe,0xcac84f6db6403618,0x5b6db0db6a72495c,0x11b5b4dd8d36134d,0xca9b959198000a0c,0x3af21c001221a208,0x2c0d8805540a2ace,0xb7ed8fd09ea33865,0x3650680248200019,0x402882004104481,0xb9cf0984c374deea,0x2c36d3365c310208,0x8001040820429c75,0xc1dc098a33928277] := by decide +kernel
theorem a49 : Q 392 [0x320801a2415,0xc0c8648648820041,0x4481309fa13f5d9,0xc1617feb4cd976db,0x6066db00f601c419,0xf6d81d4ec810417,0x5269b19a6d569b13,0xf4db6ed952481812,0x4932220d00d94854,0x1004204175e70cb0,0xc2e169badb565000,0x92082b6400641056,0x4314410560104101,0x882b81b099aff21b,0x1dba330dca6cbb62,0x1edb604874edb6c0,0x90c07b6c2cd81b41,0x6dcc8cd9e751d80,0xc260394372edb6db,0x219bb6db021e3b6,0xc16c056900f332b3,0xc9a3b0184c063356,0x500190400482b819,0xc8ac510406820c0,0x64779f567e8edd19,0xfb29a13db6d819b6,0xc03d80710643db61,0x76c810417794dacd,0x363b4d84d372da33] := by decide +kernel
theorem a50 : R 400 4 (p [0x3,0x4034490418800c82,0x1441002082240dc,0x1784c261b7677431,0xc36d315cba9db6db,0x2843db6d819b6c0e,0x1ec8104155f9c16,0x93a55748a3d2dbb6,0x506802482015800c,0x820144100ac10603,0x206ca60be4363b74,0x661b9456134aa4aa,0x48408869240c0921,0x5040108104d59953,0xf268ecd09ba33665]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))))) (A (A (A (A (s a25) (A (s a26) (s a27))) (A (s a28) (A (s a29) (s a30)))) (A (A (s a31) (A (s a32) (s a33))) (A (A (s a34) (s a35)) (A (s a36) (s a37))))) (A (A (A (s a38) (A (s a39) (s a40))) (A (s a41) (A (s a42) (s a43)))) (A (A (s a44) (A (s a45) (s a46))) (A (A (s a47) (s a48)) (A (s a49) (s a50)))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 404 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x132cb2d3295,0x492401092a991754,0xc835329935a42a21,0x242a080a10a29b4b,0x34b7336db9a5b35a,0x6236d9b2a7524925,0x532010924cd0c504,0x24954aa549410345,0x95068a1b7415e0d,0x54aa0a7145869623,0x693c30b85a70827f,0x56dc32c66d65c665,0xb0180c0620c182da,0xa825e320daa823e3,0x209b2d45106036b2,0xc0451409f011410,0x6d04106d05da5bab,0xb51b6dcb70b75a6e,0xaedd95321b65a655,0xa924840810e954ca,0x55320bb2d407f490,0x307a6a48a080217a,0x832d2d473351b6d,0xcb63b5184d46db51,0xca89692a994aa499,0x28480ee99406f49,0x5448a112aea0674a,0x8352a95549410242,0x249869733693c25b,0x84b70bcbce6db865,0x240be292a8a48a48,0xa49a2da48a8815c5,0x24524502792ea204,0x7251249255549249,0x34924d275249249d,0x49749d5501fcb4b9,0x9bcce65b39b4ce6d,0xb3980dce72a25a4a,0xa652480a12017a65,0x9d2448a12552a4,0xea95489415341211,0x24eb094e67cc25b8,0x4b70a2ce63386584,0x3e6c26c2d33626f,0xebbe9beca6805c01,0xe6c2d336d7abbea8,0xfd319b2c26385e5e,0x7387d87d003c3bbf,0x4c7a98fd31c263d7,0x5d4c7098fd31fa63] := by decide +kernel
theorem a1 : Q 8 [0x954ca55320ba,0x9906a6532aa49081,0x2490302485410042,0x4136666d2c16d27,0x36166b4dd6d9b2a2,0x5a4caa92a0109549,0x2abd485042495255,0x412552aa839c1a08,0x6c1a95028428b0d2,0xe66f386170cb0b4f,0x56dc32a06fa652a9,0x905d4c8353295499,0x552102492060490a,0x820084082696cd7b,0xfccde6696cd69bad,0xb36544b492655008,0x4924954c8a084925,0x52a4a080a1034574,0x1a9514586962379c,0x30b85a70cbab6e19,0x5035d32954c8365a,0xd4ca55255265510,0x2492358302499150,0x4056084c8209a0cf,0x365733799b0b3626,0xeeb57cd967b1916d,0x6382fe320ab2d05,0xd8ccb6030180dac8,0x30904180c4183011,0x45808a0820820836,0xbabb75fee0b7996e,0x16ebc7dd5dbb2a55,0x32954ca55320ba99,0x4aa4aa4840c9a924,0xc0810e90a820084,0x826ca6bdfe67c9a,0x3b3426e8ccd9502d,0xd24954ca40909326,0xb49144203fa406f4,0x40ae82013a552a8b,0xa886c1a9508848a3,0x2d2e66f32dc2da1e,0xd0f007b4d76db965] := by decide +kernel
theorem a2 : Q 16 [0x208,0x102ee8201670888,0x1574100a38028221,0xa82a21a82a1048a2,0x8a30a73983b817f8,0x133d8cc3a0002030,0xd0cc002ee0014188,0x31e808886856082c,0x342b04345741616f,0x1451efb232988fa7,0x2cf8588da6236d88,0xe462395321b65a65,0x5a9248408d4aa652,0xa9905d968f41682c,0xe92060f532922820,0x85e820ca5351857,0xd47d32d8ed461351,0x8cd4728840004161,0xa1980055c0048b0d,0xcc001221a1584c3,0x42b04349749242aa,0xfb4b99bcfd2dfad3,0x39b6fd2dfb2a25a4,0xaa652480a120a7a6,0x5051d2448a12552a,0x4ea950a9a91282a9,0x50484493ac253097,0xf3096e12dc28b398,0xce19610f5e610e49,0x114199c05822381,0x3f07d8688c26f398,0x4384384325362d20,0x88ce7d38a321fac1,0x1180e3714623e9c8,0x7b80cce28c111c09,0x7821279082482238,0x2304470460fb2124,0x46488c9119223275,0x2750446239983e88,0xcc60fa2331822311,0x847d32aa25a5512d,0x2a21968852a9240c,0x92a994aa65908b8,0x360aed08783500d9,0x83a44a08021020c,0x2d0799bce196185c,0x2d305b6e19416eab,0xb6bb6c3692d525aa,0xff86d07bc2a83bc,0x964b02f92e125c2e,0xc24b75d99bce594b,0x70b00fb4d76db965] := by decide +kernel
theorem a3 : Q 24 [0xba,0x8a08a08a08a08aa,0x836a288a08a08368,0xc5249045245749a,0x4514514554574574,0x515515dd67623d58,0xcd57aa2f56deb2ea,0xbbc9bda9c03d4ed8,0x7b217071f00f06f,0xf6a76c48ba9d4934,0xbacbd4ea69d89db2,0x24924973b49a4c96,0x9325a4c961874db6,0xce72e4dedb6db538,0x685c1b7db6da9c0,0x3245db10f1276da9,0xd4a249252a4ea4b9,0xda4f564b5592d169,0xb6da6c66739726f6,0xa700f53b6d90bbdc,0x3c1afdb6c48ba9d,0x4ea753b6c4d2aec8,0x924925ced27ab25a,0x4c969325a2d36db3,0x9ca4b0d3aa4b5496,0x8b5433e4b5617611,0x9ab3570cbaa4b0c7,0xab6b11ababb098d5,0x5d92cc64b0c392c9,0x7a92e11992f764b3,0x192cc7098f531eba,0xc2632598f53192cc,0x60002831d0ac845a,0x6c06d90856421,0x500912104b90825c,0x16420972104b15d1,0x5d15d15dd7981f8e,0x63b8184f5198840,0x8401018686400050,0x61a19800244342b0,0x4161a15821a2ba28,0xa1967d9666f3f617,0xeb4f56dfb2fb2a55,0x32954ca55320ba99,0xc9a954954908194,0xca49030221a42a08,0x210209b29be309f,0xf268ecd09ba33365] := by decide +kernel
theorem a4 : Q 32 [0x32,0x6f6d8074ec81db6d,0x4e01ec283b6a753b,0xbb642ea7529515d,0x14525cec469325aa,0xc968b258cd36dbd6,0x5c1efc03d4e01ea7,0xd2b2dd4ed4ec03,0xa76536d887b03360,0x1ec0ec03c81b4105,0x56ebaadd749a4d55,0x5aa19fa5abeecb93,0x7b26f6d8074a076d,0xb6d4e018a0edb6a7,0x522edb53a9428a2a,0x54574963349a4c96,0xab25a2d36db4d8cf,0x59512d249240da03,0x492485042aad4921,0x50555290142aa955,0x9628a1554c33b11a,0x4e155c28b25b6f59,0x49633c1e7db6a700,0xf6d91380643db075,0xf228ec1bfc1b7c8e,0xd7ea753a9d4a2ea,0x21bd9228a2339da4,0xf5633198cc661974,0x58cdb6bb9700c06c,0xbc03d4edb6d903a9,0xc03d4e018aee01e0,0x190f6d91076d85db,0x21451559daa9349a,0x4d555aa8ba5b6239,0x73bb6db53807b207,0x6c03c76141da9d4e,0xa76176a7215dd4ea,0x6965a5450dbacb14,0x525cec47ab25b67c,0x9618f25877d36dbd,0x65ceedb6db538068,0x1c1d7db601b0c507,0x6db53a9176da9d4a,0x145152a282dd658c,0xe762371b8cdb3e23,0x4588db6230e788e5] := by decide +kernel
theorem a5 : Q 40 [0x112d2553295490,0x1425ea6509bd2448,0xa12552a4aba8352a,0x912aa54204844930,0x94c49fab86584b70,0xa2ce633865169d44,0xce2d248a48a488c5,0x5922922314164ea,0x2ba2312f9ef567bc,0xd929b16924469b8d,0x8aa3a52649cc5a49,0x11a6f562a8e9f592,0x7b3d895c5519ec52,0x4467b1279ec48e7b,0x3992232446492488,0xc91193a93a922324,0x464ea233193a88d7,0x6488c91192232752,0x7511aec9d4466344,0x47e4a29b26944944,0x964c63d1251f49d5,0x1d4974f623724468,0x9289cc9499ec944b,0x6488d1399ec45e8a,0x6d139a273398cd12,0x5a6e3689cd14da27,0x34dc6d184e65b449,0x689cd1451f5139a3,0xaa27344e689cd139,0xc2934753998d139a,0x27344e68ea8ebe98,0xd1399cc44f8074e4,0xdea726f53937a944,0xb96edb6c0cd4e01e,0xa700c0621fd4e018,0xdc2e9582bb5c2fb,0x6c0ed9020824b807,0xa4d264b1992d564b,0x45a6db60b943cf4b,0xb6bb4bb6a6e94dd2,0x2174dd220f25da20,0x74da6d369b75369b,0x4d92dd75d49a4c66,0x3319aac34e8b19b6,0xd772ea700f53807a,0x9c0305dc03c03a76,0xdb6536db6066db03,0xb640820aa9356760,0xb49aaab55174b6dd,0x9726f601d3b53937,0x903b6a77bb6c283b,0x53b0ba9d4ea690ff,0xea752950437b2145,0x14973b49a4c96ab2,0x58cc968b4db6f597,0x7df00f53807a9c0,0x305dc03d4ec03a76,0xd94db6d819b6c0ed,0x902082a8cd519a4d,0x26a8cd545d2db765] := by decide +kernel
theorem a6 : Q 48 [0x845ae6c26c,0x2133797ebbe9beca,0x68b3c58e6c21336d,0x7aba2337d319b2c2,0x638457e7387d87d1,0x5bc3bbf4c7a98fd3,0x1c263d75d4c7098f,0xd31fa6324514115d,0x6d14115d06d1491,0x410d8a9b06d141b4,0x5841b45249143829,0xb24115d24962a6c5,0x7451458457457457,0x4574577513388d66,0x23f55ea8bd5773d8,0x316d1578a9e00c1,0xa65a0d32d06d565b,0x180c06036cb4904,0x180c0620c1145808,0xa0820820da0babb7,0x6760bd5c63d56ea2,0xdd5dbb28840004a4,0x1b60000141821a2d,0x9104342b05821a,0x15359628a0db6c36,0x1becec47cfa3bf42,0x7a8cfd961949141c,0x4824505145145145,0x1444ff91452226f1,0x4144575104362828,0x8aea2086f2211451,0x45176394cf7ab3d8,0x8dcf629f3da2cf6b,0xb803b5970072d80c,0x6030188316da452,0xf0060db48a3e00c1,0x7600c1b5d4510603,0x1b65a08a2c06d14,0x104106d041b5d9db,0xabb51a4d26ab7516,0xeaedd94174114114,0x114114114d06d451,0x14116906d1411492,0x4124115d25514514,0x514d15d15d141b6d,0x14d15dd4a623d596,0xc77a84f55deb2eb2,0x9228714934524526,0x916d245245444fe2,0x92292ea227744524,0x505924924921b255,0x26927524924d249a,0x49d5d6592ad24ea4,0x8ce76257d59cc667,0x3459cc66736d9ce5] := by decide +kernel
theorem a7 : Q 56 [0x1a78001,0xa0570982002b41a2,0x8c1978811183882e,0xf105ce117510dc0d,0x83606c1a8a288902,0x7930984d16d2f098,0x4d168b09b4c58f28,0x158ad960560d0040,0x60805d40ae06c0ae,0x6c0ac0ad062a304,0x2882014514481bd,0x186c68e130986ea6,0x234586da66cb0576,0xb2e0ae5b0180c418,0x30182da68cfe0ac1,0x760ac1b436cb82b4,0x5106d158301828bf,0xe0b0580836836820,0x82ee8dd19ba8c268,0xba9ba8b75a6ecb1d,0x9202083010dc1583,0x20cbe0a0c159ac18,0x8c06021b86830514,0x10d8ae82c64e2c04,0x10436086c2793118,0x4d175311a2c46d31,0x184c4728158ad960,0x562d00490406b02b,0x3463e0560ba05703,0x60560032082b218a,0x208010411206f461,0xb18ba8c261ba9ba8,0xb0db4cd9491878a4,0x9a2922921b16d245,0x2454460e29228bfc,0x975117ba22922926,0x9a4924924ea49249,0xa486c9d5d6593a92,0x6924b91f4613099c,0xea673459cd167369,0x9ce59ec901141808,0x6e0ac1905df09141,0x8086e0ac184c8835,0x418492086c974980,0x82086c10d82dc8e1,0x30982d16734582da,0x60b45fb2cf64a602,0x283018086e0ae0b9,0xe12283018086e0b7,0xc980c86d24924c27,0x586821b0410d821b,0x5e8c26cf705d4ce,0x68b05b4fd15bfa8b] := by decide +kernel
theorem a8 : Q 64 [0x69e6bb6ba6bb6,0xc26fb68e3fd3470f,0xe9a37f187c3ec3ec,0x2ebaec3efa130984,0xc268ba9a2d161369,0x8b5e50681582e815,0xc0d815c0d8158159,0xa049040003208051,0x40082089036130d,0x84c16130dd4dd458,0x6da66ca2100566c0,0x67a27a00068f4506,0x809344129103608,0x6e06c1b03615346e,0xe28a2893d72384c2,0x7eb8ffd09ea8bf5a,0x70ca06de0560ba05,0x70360570360560d0,0x566c90400032080,0x5104008208903793,0xde8c26130dd4dd4,0x586da66cb3d82b16,0xd1b38d7e0ac10dcb,0x41760ae5b0180da2,0xb060309041883060,0x30582c1603682082,0x82ee4ddc982c268,0xba9ba8b75e3eecb3,0xd93d8083056c8324,0x14106021b82b0613,0x18086e1a0c14504,0x362ba2c041043608,0x6c16130984c1753d,0x5160b6982c27ecb3,0xd93d80820c82b01c,0x82820c06021b9693,0x180c04370d14516,0x21b15d041043608,0x6c17a30984c1753d,0x5160b69fb2fa131e,0x8158159a35702b05,0xd02b81b02b068024,0x820ac060032080d6,0x28820641041b4415,0xc0de4c37930584c3,0x75375161b699a2cf] := by decide +kernel
theorem a9 : Q 72 [0x3a0006,0x815c060800141821,0xc320d0692208158,0x1b1436e909e06c2a,0x6b2c322b14515d10,0xd9ee4c4613f6a7e8,0x4f50c7fad38654cb,0x2cb4cab52491ac40,0x932a907d32995417,0x5320d4ca4994c830,0x248541004204134a,0x66caa366f9a5b342,0x6eaecd944201a056,0xd10582064105c0a,0xc103c122c10d049b,0xa901c1b0360d8686,0xc9104341a4924893,0xdd18f1d9efea2fda,0x99cc30febcbe1944,0x20520082c10d0c81,0xff80091608681fb8,0xa41a48821303602a,0x692493a8561b0df4,0xa63bfe7da9fa8b39,0x8cfd003c25b90394,0xc81cf67a9b09c0df,0xba305362d20a8e52,0xfaa3d1c3691f7c9,0x3d81b2450603ec34,0x1f61b3d9ea30180f,0xb2107d90820b2750,0x4173d07d05e4e43e,0x84c9249d6424eb21,0x7d07d07d07d07df,0x47ce0fbecb087a8f,0x7e10e48239cb0450,0x6023d780b07d8688,0xc79f19bf08704643,0x9c5190fd64a6c5a,0x4139c21822301c6e,0x28c86cdf82383c73,0xdc06023bf8a30476,0xf210446488c111c1,0x183e88c62f211198,0xc924911c1193a93a,0x82230446088c1f41,0xf4466307d118ebe4,0xe44dca67b036092,0xc07d8683ec363e3,0xe06e7b0368920c07,0xd8683ec1d3cf5371,0xb9efb5344e713608,0x2e26c1f4175390a6,0xe36082d139820b9e,0x83e82cc721f5168a,0x289ce420fa8ea0fa,0xfa0fa0fa0fbe96c,0x1f7d318159a2106c,0xf65b3d06cf41a003,0x20801a0570370576,0x8e7e06c322b70bc0,0xd864563972441002,0x8224f7261309fa1,0x3f6a60b45fad3865] := by decide +kernel
theorem a10 : Q 80 [0x9ec9011418,0xd3015600e424506,0x21b80ab08ae0920,0xc0602ac349249a55,0x4104360d20b59b8,0xef60ba99cd260b2d,0xfb2fa5b9ec901141,0x80c0558039091418,0x86e02ac22782483,0x180ab0d249d4124,0x10d93483486c1763,0x6b3dec175339a4c1,0x65bf4b7e96c00e8b,0x450608e8b4010836,0x36c0ac842a21109,0x22090825cf45767a,0x2114515d04b90c87,0x51efc0c88f03a9ea,0x1a781807c420080c,0x1290c800d02b1418,0x2006834910410362,0xbb0360d0c8ac5145,0x127a131184fd71ff,0xa13d517eb4e19410,0xfc0ac1a0570372d8,0x1b02b82b0d834034,0x490415815800c820,0x358a2081904106d1,0x57036130de8f96c,0xf70dd4dd0cf86e26,0xe6ca2102102902b8,0xc000028304345a0,0x1220868560b00645,0x628b0d15d86c37dd,0x18f5f9f477e84f51,0x9fb2c32af5329954,0x86e994caa0ba9906,0xa652a924ca644092,0x48d60c0926454101,0x5820568104d94d1f,0x782df66d5bcd09bb,0x3573402e00002000,0x8100081e8c107fe8,0x34034506010d415,0x88c08a0268e337e3,0xe3e10bcf6197800f] := by decide +kernel
theorem a11 : Q 88 [0x896924928035524,0x920605526d248434,0x2aa9481a50555208,0x21554c3631ddec97,0x5325aac970bf6525,0x8ef1b807a9c03d4e,0x1ea700f1bb601ed,0xa9d006aedb6d06db,0x21b4d32a5b54b63b,0xbdd353a527496cd2,0xdea76da9c03db65b,0xc87b6d06a76a72,0x546a7534927f53a9,0xa596e9506ed34c4b,0xb1b5bdd69ba9a6c7,0x69b6cfa6e170cb80,0x60365be01e01edb6,0x21ecb601d2497c03,0xd4e018a030db2df0,0xf6c03c76451d807,0xb2176018b8062e56,0xc6aaadadeaba6a74,0xaae98596e5d4edb6,0xdb53806b6db601b0,0xc18467db6d4ea54d,0xb53a94d923c1c0e4,0xa821b1dd8dadeebc,0xdd4f36d9fcdc2f36,0x3b2dcb3d92022830,0x180ab00721288320,0xacd60920c061a0ab,0x292490436482a934,0x86d96e086c105506,0x905acc777b05d4ce,0x69305c2fd97d1d80,0x1921d96e00608fe0,0x84c10023bd246f0,0x2b47500381b00301,0x146119c4159ae230,0x408a31190776355a,0xac76aba9d4d56ab1,0xdc2cb65b10814801,0x8105821a0117c0ac,0x245821a206c9a60,0x6c530981b10d5492,0x61327b631dbafda9,0xfb5339aafd85c25b] := by decide +kernel
theorem a12 : Q 96 [0x108,0x654fe610e0ee38e4,0x510602547853f07,0xd8694dca5f077c8e,0xe2ac877b8438433d,0xe6cf7d305d708609,0x49c077b851fe798d,0x6f8e33db8e35bc15,0x5c6b78251755aae4,0x23b1d827b0602238,0x50f07d909ecf6094,0x1cf6233d9ccf65b0,0x49fe088c127b83e8,0x3e93bcb60939c9be,0x4d7c0301ea753a9c,0x3c9bc0344bc6edb,0x6d06a700c064cfd4,0xe0180c98fa9c0301,0xbd3d2a057b6c86d3,0x4c4bed8eef64b1da,0x6ea69b55a6e170cb,0x480e901d203f48ff,0x4d24bfa4064b74d8,0xc95e4b369a69a55,0x869a7da7da4777b1,0xdd8ea75355aac770,0xb2dcba9c03d4e01e,0xa700e06f00f00c07,0xb6db2db6db41b6c8,0x6d34ca8ed51d92c7,0x74d4e955d30b365d,0x4ec03a76d96db538,0x7b6d06db21a9d4e,0xa7529506ed34c4bb,0x1b5bef69b71fa6c7,0x69b55a6e170cb894,0xf807a9c03d4e01a5,0x700f53b00e9db658,0x7b10f6da0c03d80,0x7932369a657b6af6,0xc777ba6a74aae985,0x9b2e4de01ea700f5,0x3806280c36cb7c03,0xc03db601e3b2db6c,0x43d85276d90b8078,0x5c2e5556af6c977b,0xa6a74aae98596e5c,0x9bdb6d806c35a9db,0x6db538060cdb6d4e,0xa54db53a9070392b,0xa925d8c777b4dd4d,0x36ab4dc2d363bf65] := by decide +kernel
theorem a13 : Q 104 [0x1a0001005f700d0,0x4880002b820ac044,0x401044085385179c,0xc459ec670b6992f7,0xb2d328bce9248121,0x22e3977d175d52e7,0xa651d5320d4ca2e3,0xa65245105bf49228,0x208848a25b2996dc,0xb5e51fe4b63b1d3a,0x2c45e332d96c4205,0x200600ae0b043402,0xd3815834122c10d0,0x49ba967c53036298,0x6ab09821a0d24984,0xc9eacdc77bf4b7ed,0x4ce693f4b70ca496,0x5c52452452691406,0x48a49a2922922963,0xc9a512c3a2293aa2,0x486c926927524924,0x92752490d92a921b,0x275a596e4ab49249,0x6d66e3719cea6731,0x99cd56732d9ce59e,0xc90114180d30060c,0x90914180d3056086,0xe0248301a61a0c24,0x904364d2092086c1,0xa41a6905d8d56ab0,0x5a2ce6ab0596c165,0xbf6544b4954954ca,0x4050915fd22bba65,0x2245092aaa552a4a,0x81a4ba0d4a8241a,0x8926129943f98477,0x8ade1459cc67096,0xc420520082c10d0c,0x82b780091608682b,0x38049a29802b4c26,0x868549261b0df4a,0x6507e7d2dfa8b39a,0x4fd961944200020b,0x434320abe002458,0x21a0aae01221a290,0xad309821a15249d6,0x1a4bbe94c9ffcfa5,0xbf5167319fa5b865] := by decide +kernel
theorem a14 : Q 112 [0x8408400c080c00,0x28304347a01a49,0xa200c80e0b04342a,0x28b0d15d86c37d59,0x951f9f477e84f519,0xfb2c32a553299552,0xa9906cb41a994aa4,0xca65264406a49206,0x490a8200840826c,0xa694ca7fc9a5b351,0x6e8ccd2d8000080c,0x6082b40222000926,0x40c4e104408539c,0xc273c459ec670b60,0xc3e0520060426080,0x451860710360b8e,0x2914a34a34ca4520,0xb8e61788c1015fd1,0x4615bd1855f83bed,0x8ec763b1dbe3da5e,0x237198ee165b9400,0xc56cb70030680203,0x402902b17500381,0xb00382b0d802a304,0x15815c160805160b,0x206ec61b2daaef61,0xba988d561b2d9b28,0x14d02ec0830506e0,0x3141a0902c36065,0x144508a3851452c7,0xe170a08a28a08b68,0xa0925324c1e7be99,0x28b2526496e6d041,0x2181e05042dfe88e,0x74d4886c104261b,0x5924364341f182e,0xb05167b19832cf04,0xbfe21000105821a1,0x902b02b00946000d,0x27510360322b84c1,0xd0a924c34974d65,0xc361be94ca4f7bf4,0x77e84ce6bbf65865] := by decide +kernel
theorem a15 : Q 120 [0x49235a49029506b5,0x89acdde92490301a,0xd626b65ba494c4d6,0x9040d6a905035a21,0x8aeb6caad966f92d,0x26cb49c4729ad9bf,0xb6db1c03db62753b,0x6373ec76d914710f,0x53b6c89c43d4ea71,0x34aa4e25acf971a6,0xc269bd5a6f569b79,0x88e5924045063a0c,0xd4135cc7536fc88c,0x6026d7809ae6209,0x20cd41809ae62492,0x4924aa4d2090f5e6,0xb7d3559cc2673499,0xcf911857c47d3367,0xf26c7e416fb35f9a,0xdc466af1182cd4e0,0xb11ca69f34b9a3cd,0xe67fe4ceecaf11b,0xed47eb11c6d47131,0x1bad47eb1199bccc,0xea332fa8ccae5af3,0x27ca231188c46239,0x446631188c466311,0xca230af88cc60c3e,0xd0091609082f384,0xd8340360bac0ac84,0x2a29109259714cf4,0x5309824209649321,0x25d90c84a9fcc0d6,0x7034588fc67032de,0x4deda9db26f22586,0x753937b6db41a9d4,0xd2647d4ea753a90c,0x80f6d9057694e909,0x63b1dded363b4db8,0xfd36ab4dc2e19718,0xff00f53807a9c03d,0x4e01c01ab8ddb6db,0x401e01edb6d06db2,0x1b4d32a5b5566e3e,0x69a9d233a4b66ca8,0x814931be00302c14,0x586c16d176140309,0x41149c28b85c08a,0x28a08a09262f2598,0xe8f24a2c98c7925b] := by decide +kernel
theorem a16 : Q 128 [0x492492989ad2492,0x5035ac5248180d6,0xb1489241ad520a06,0xb44315d6d9bdb213,0x25a4d97988e535f3,0xb1d8ec763a9c03c4,0x3d8ec763b1d8ea70,0xf10f633135edb6d,0x6db2db2d31add66,0xb7590d564309d293,0x21bccd3e697c71c7,0x1a40643c71c4e4e0,0x321e271f37bd3490,0xf1571a69569d487f,0x3f9fcfe6fd769bb7,0xfdbffc36fb9a3cd0,0xfb1d8ec76d8edb2d,0x8ec536737d8e21ec,0x61cbf63b1c76da6c,0x76d96c765a635d6c,0x877b21dec86cf7cd,0xa4c86d27337cbb1d,0xb6d887807b2c727d,0xb638ec8e4de21ec4,0x3c9bd96c9bc897b1,0xf26e965ba25a3aa,0x3b959e6dc79b09e6,0xf579be736f3333cb,0xb6db6d887b15887b,0x6db16183887b6d88,0x7b15b6c43d4ac0e4,0x6bc4366b6035580c,0x279bd580de603e4c,0xbf2c920248301871,0xf04d73138b9c3e44,0x6032626b05106030,0x135cc4e0e6ff4514,0x5104968d209b5c10,0x4d6090f959f2ab66,0xf84f5693e5e66572,0xd7f3cec763b6db6c,0x81bdf63b1d8d2cb7,0xd8e21ec76c726f62,0x1e989af6da6d9233,0x1aeb643bd90ef643,0x9e6d264379993e5] := by decide +kernel
theorem a17 : Q 136 [0x3a00020,0x3006e1a19059f7c1,0xf5c00283016310ce,0x202220868560b002,0xe1a1514515d15d3b,0xbacc47c93dc76230,0x988d262399a8e586,0xb3e7f30d74ace1f1,0xe2ce26e1efc14d8b,0x482b39483ea6d670,0xd3db9ebe730d70d7,0xd6492c554175c35,0x827a715bae28cd7c,0xc879f80c04f2f210,0x4f1f0f0e0920c07d,0x908223877f249275,0x275244704609ddc1,0xf413b782230447e9,0xd9c13affb2ec71db,0x1db10f2d8ed8ec76,0xd36c76389d5f10f0,0xf10f628d60e9fb6,0xcb6cb4c6be4877b2,0x1f24309a6d264379,0x9afe5d8ec753b1c4,0x3d8cd763b1c76db6,0x5b1db6da6db65b65,0xa635f26be487c90c,0x274a4c86f335bcbb,0x6c71db65b1db63b1,0xdb69b6d96c43d4e2,0x1ec51af63b2d31ae,0xb643bd90c2643e53,0x69321bcc472ec763,0x887807887b19aec7,0x63b638edb2d8ed8e,0xdb4d887b10f235ed,0x9698d6eb35bac877,0xb21b3de94990de66,0xaf9700ce8e73fd8e,0xc700f10f00c5d700,0xf6db00c87b2c03db,0x6d89db6cb601e4ce,0x172bab55d7cdee90,0x9d3aba5e60b9710f,0x6db6c586b10f6db6,0xc43d883b6db10f62,0xb6d887a9581c8d78,0x86cd6c077b0184d3,0x69301bcc07c9a9e5] := by decide +kernel
theorem a18 : Q 144 [0x18944be,0x1012454511e8a288,0x7db64721fc5d4845,0xee8e011251d6444,0x9251251d49888a0b,0x266a88a0b4493cfa,0xccf6e33d84cf6257,0x3da1bcf733d087a0,0x821b2219f6db03a6,0x218d88504360820a,0x4932486c8683e305,0x56084cf69306660a,0x17e442bc82213e08,0xb9108f244510609,0x8886c10441fa28c1,0x649015982ab04267,0xb498333851f08370,0x109821a19417a0,0x9c207c620228c40b,0x80ce20222088c10d,0xaa03d00e8a33545,0xd86c34f2e5332bf2,0x517558edd1624719,0x849e465b72de1880,0x207ff00fee06c46,0xc8cc0014162008c1,0xd0894408b385278,0x3b8133da4e4cd12d,0x255329240509177c,0xd68d6994894424aa,0x54955d65a541a954,0x9527540d40908926,0x159993f986584770,0x84ce6bb8650e8000,0x15c06086864d3f78,0xd188a0c019c402,0x4410d0a9acb82c02,0x8b0d15d86c37d298,0x8f9f4b7e8c5f55df,0xb29b282e82282282,0x2aa0da2822828a22,0x822baa8aa8368a08,0xa4927e7055241241,0x14d15d14514514d1,0x5d15d1755988f92d,0x8ef509eb2eabbd65] := by decide +kernel
theorem a19 : Q 152 [0x245c0,0x10487818808a300,0x460881f400a0c082,0xa12288116707709b,0xf0267b49c9980311,0x88109820483808b7,0x4510e2219c442383,0x58c4628d2880e10c,0x620d78c460811451,0x461f5e73cf23be79,0x66f84f57abe5e667,0xf940058c3101047f,0x808880447b8188d9,0x19820c842a20459c,0x277c55c099ed2726,0x7b1c596fb1db6db6,0x411dfb1d8e4dec71,0xf6331473edb6d31,0xd8edb4db246635d6,0xcd7c90ef64309e6d,0x26436db99de5db6d,0x8ec76da6a76c763b,0x1db68310f621e46b,0x143c43c03a51bf88,0x79878b2dc50f1d96,0x98d75b21bac86132,0x1bed37ab21b49c47,0x2ec406cb7d8edb6c,0x43d85c03c03c51af,0xb1c03c519fb1d4ec,0x4501abb643fed914,0x7601ec85d806280f,0xc5cad6d589f4d5,0x7484e949d2db751c,0xb24808a0c0487310,0x66b223018090e620,0xa05e024830121cc4,0x18492090c9a75463,0x92483a8243048643,0x75d6dd6eb3984ce6,0xe3739f4ce7c88e5c,0x31c0001054045f8d,0x8808b7c363b69822,0x8af10088a7415002,0xa8415249022ce22,0x7e38e0f1cf693933] := by decide +kernel
theorem a20 : Q 160 [0x25df0,0xc401440202d0670c,0x70010646db698208,0x1040896f8b38e381,0x315272660259f0c4,0x80c0202d0670c70,0x20c8d86c769805,0x2082b4082044afc3,0xdfc1dce58a93933d,0x87a0504366db607,0x4c431b1820820828,0xa2c921b21a0acc11,0xd821325260ccc14a,0xb884620010180000,0x50600ce201220868,0x560b04342a28b0d1,0x5d86c37d5988f9f4,0x77e84f519fb29b28,0x188000a0c00253f0,0xc400203008681b6d,0x3041020810f4f0f6,0xf1570262a4e4cd32,0xaa5532954c82ecb4,0x1a994ca4dd25e994,0xaa652a990ecb41a9,0x9492060490a82008,0x40826ca69ebcd3fc,0x9a3b3426ea4cd998,0x4a7ba94700014180,0x241c23bc52311690,0x4073518808882213,0xc1ffe0b04742a28a,0x2ba2bb0170d49fac,0xca6eab1184c46931,0x1ccd26e92f493aac,0xaacbb69aca43d1fe,0xeb2eda0b6555511e,0x1b35575d35575d48,0xfb45cd1fc32978ec,0x79e1312fa4c26f33] := by decide +kernel
theorem a21 : Q 168 [0x6db6a70,0xf6da53b6dee01ed,0xb41a9a53cfa9db68,0x353a9d89a537326e,0xb703b1a6f469b9da,0x6e769ba5c32c9212,0x2830d07d80fb0072,0x230180fb01564209,0x20c0602ac8492498,0xaa4d20d3ef8eb6a,0x3b1a8f26736eba8c,0xa7ecbef8c0c40020,0x30090a0937180141,0x98000277e407d887,0xa832104082043e7c,0x3afc1dc098a93933,0xd8ec763b1c43c03c,0x43d8a3586529e92f,0xd8ec763b1c53af88,0x7886034e7e21e61e,0x2f4f0ce3b6db4db6,0xd06c28b31af921f2,0x43bd90c274a4c86f,0x3367ca122e311a87,0x45d41766a310004e,0x3c06d82d093705a6,0xfc02441106e09705,0x823a1d14515d15d8,0xec8536eb32a78ef5,0x9ea93d6678e38e2,0x9af2180d34e43c53,0x3e94f497a65f1c51,0x2f890f142be243a4,0x878ebad34ebaea43,0xe6b7cdec7be13133,0xa4f9799b1e5d8ec7,0x63b1d4ec710f6331,0x35edb6db4c763b6d,0xb41b6cb6cb4c6be4,0xd6b3218ec8613a52,0x64369382e5c31c00,0x8105461b10017b6d,0x300100131f018043,0x504c38428a043e3c,0x1dc4bfc099293933] := by decide +kernel
theorem a22 : Q 176 [0x326f00f5380,0x7a9c03d4e01edb6d,0xb40190f6db6836d9,0xd969a959d35bf7b,0x74e4e99dd34b365c,0xa2fd4e513ed0edb6,0x90ec9b4da87f00f2,0x6f00e7a21c9ba76d,0xa0876d97a365a659,0xd6f36b3cdacf37a3,0xcdcef374b865ca17,0xdb6ca0fd4e503ec8,0xa7ff6d9378ec8a30,0xe4ded4e4dec91c9b,0xcb64de4dd2cb74aa,0x3ea3966b3cdacf37,0xa3cdcef3653cdd2e,0x59727df6db6dbdd4,0x83eedb6c03618336,0xdb53936a6d937a95,0x81c9507df1d6f376,0x3cdb91f373bcdd2f,0x3653f65924245060,0x3ec07d80391180c9,0xa6c124180c84156,0x524924c2559483e8,0x20aa0d2b375a8fb6,0xa3c99ce76a3a5fb2,0xfa5309ef00300014,0x1824205221169003,0x9e801810a3088242,0x9b82c100a28a2459,0xd6e06b381d8e06e4,0x711b75e074b86549,0x26524815505500d2,0xf5248181549b5596,0xe9549551066b4840,0xaaa41042aa925d6d,0x476325e4c96dd725,0xd2fd9551f7803500,0x300916090809b108,0x88824209a4533d1,0x4c26088335924922,0x459bae0718781e8e,0x7a339cee074b865] := by decide +kernel
theorem a23 : Q 184 [0x10810802030d003,0xc80c0005060661a,0x19009104342b0582,0x1a15145868aefa53,0x3b7f3e8efd09ea33,0xf65365d480f6db29,0x3f451fed944f942f,0xb27df41a9c9bd4e0,0x1ef700e7a21db643,0x65a659f253ed94ca,0x7a3c994e7653a5cb,0x2ea7539378079378,0x729f596f807a901,0xedb6d146fb6db683,0x6d90d969936b359d,0x6d37634de8d373b4,0xdd2cd976c0321edb,0x4a76d0ea726f6da0,0xd4ed4e4353a9a54e,0xfa9d4d2cb74a8876,0x5a64dd6e07634de4,0xd36a6f4dced374b8,0x65c03854cf807807,0x4a97f00f53806280,0xfd52be01edb601d3,0xb0a03db6507ed850,0x7601ec85d80699c2,0xea6774d6ca763a74,0x74cee9a5bb2e527e,0xdb6c0361834edb6d,0xb7b9360cdb6d4ea5,0x4db53a9a548eb038,0x1f7529badf8ec69b,0xc9a6e769b29a6fc7,0x2cb24848a0c80321,0xc88c0603ec841f64,0x20920c0559082ac8,0x4924956524aa4d20,0xfa0d20fa0d2b375a,0x8fb6a3c99cdbaea3,0xa5fb2fa7af51fa8d,0xe901d203a4074c29,0xff01fa03f61a69a6,0x9561a69569f6959f,0xcda2e3b89384da2e,0xee768bb97d23e687] := by decide +kernel
theorem a24 : Q 192 [0x62,0xa9f54b8018841a29,0x6ca4101cf400c32,0x300014180024410,0xd0ac160868545145,0x745761b0df4a67a7,0x75fa3bf427a8cfd9,0x4d34ba555493a553,0x2924204954ca5532,0xba9906a65248181,0x242a080210209a53,0x36551f268ecd09ba,0x333654704612713b,0x4d4824ba8e6538a2,0x8245009242b21249,0x24924c24574915d2,0x61a49279fe512da2,0xe4744668aa3d1944,0x20520d00d80cf406,0x4d000141821a1900,0x9104160868545145,0x742b0d86fa533c7f,0x3e96fd45ea33f653,0x4b689692a4b44b4c,0xa4204950e9949206,0x4954a82ea541a95,0x4952554100420418,0x4a6787e619611dc2,0x13058ce194420006,0x836030064d000158,0xa0c10d1e80692208,0x6854d65c0d8b0360,0x5161a2bb0d86fa53,0x11f3e8efdc9ea33f,0x653459e896912d25,0x4968969900849275,0x3290a084954aa44a,0x85752a0d4a81421,0x4584a677fe611dc3,0x2c213d4670ca8969,0x2481aa8541b42492,0xea645042481a952,0x5040d354fe950284,0xd4a8a2c25311f30,0x8ee109c32ea33865] := by decide +kernel
theorem a25 : Q 200 [0x108018048b048401,0xa3088226c12c522,0x14dab5e52280e7a0,0x60970c260809649,0x24890c3e3f3031dc,0xca7037239ce7703,0xa5c3285678018a41,0xa2d20073d00386fa,0x2830434004882,0x1a0d82c100a28a24,0xf4a6b3e7d59fba3d,0x467ebdfcd976db53,0x807b6d29db6a726f,0x6da0db64a825ea75,0x3a9d4825c3b21226,0xeb703b1a6c269b29,0xa6e769ba5c328563,0x80184d83652080e7,0xa0070d5400056283,0x434006922086881,0xb1606c4341a28a28,0x93d959efdd7ef6fd,0xd1eadd7f6566cb80,0x7807806abf55be01,0xea700f53806280d5,0xdb6d887b0a03db6d,0xb0a0edb0a2e01e14,0x78062e54a74bad9,0x8fdba7274cee97fb,0xbb2c921228301f60,0xc1f6488c0603ec8,0x41f60248301a6420,0xc2490692692603e8,0x34834d2b3ada8ec6,0xa3099cc66a395465,0x3f6518002100dc36,0x980810653c080141,0x8043505424501398,0x3b8aaf8137638ce4,0xb349a6c0e80fa300,0xe0504104104161a2,0x892436434175823b,0x42648cc19182aa7] := by decide +kernel
theorem a26 : Q 208 [0xa92249490,0xac82402594ea1745,0x10e8acdd1183a227,0xf4562e8815c10500,0x5029915404188315,0x41e2acbd143f8a58,0xf145fe2ac3c5027a,0x4ca493292160490a,0x140e164e10ee0b0e,0x5ee889dc011c958,0xf8a4d22922922922,0x9268b6a2b1714914,0x91561e88a882c505,0x924924d3492492ea,0xa4d2492492693a93,0xa9249aa926eab072,0x5d54794d0dfc9cd5,0x673459cc667301b9,0xce5116d9065089f7,0x88678aff82ef4436,0xf02af15ee2100010,0x5821a190af700122,0xc10d0c804880d74c,0x35584c10d0a92493,0xa8561a6fa5342ff3,0xe96fd459cc67e96f,0xd9400050608a9f21,0xaa5c2a21068a41a6,0xabbe52086c06ae79,0xe854071a70a80c04,0x4412104b82c12104,0xb14515d04b90c84f,0x9fcc0d6703edc0f2,0x623807c0da0f0cba,0x1c03d4e01ea700f5,0x3807007eab7f6db6,0xda00f00f6db6836d,0x90d9699529d2b3f4,0x77484e99dd34b365] := by decide +kernel
theorem a27 : Q 216 [0x262db20c88a4f,0x86078b87832f443a,0xf02ef16eead49242,0x49240c092150405,0x60840826a91c168c,0x73491e68c9dd5bf9,0xa16f0e800080c10d,0xc85bb8005060671,0x869ac044410d0ac1,0x608685451457416c,0xb0ac0582d54fe311,0xf25ff1d88c26230e,0x788e462395265248,0x24903020a2f08bf0,0xb6f05a704170438e,0xee92482256be12,0xa2708b70b4f0b67,0x40f4437e00de954,0x99491ac02125afa4,0xca14909215040508,0x515d3543e8af39b9,0xa59f3480faad5cd0,0x338840a4002b82c1,0xd0c85a780682458,0x21a168e0da412200,0xad309802a6924c34,0x974d65c361beacd1,0x3f7bf4b7ea2ce693,0xf4b70ca2820a4282,0x5052005140a0da4,0xa25d159f92597246,0x1e48a1c958f9205f] := by decide +kernel
theorem a28 : Q 224 [0x4041,0x561182207c04518,0x24510214e730770,0x267b19c68785e380,0x84c10d0c802bc4,0x4518b8710d3580b,0x674566e22bfc447b,0xaefe2304342a8a28,0xba8bb0d86aabca64,0xdfe49ce3b21784c5,0x3e330bfb43d76f28,0x84000416086864d6,0x5834560025180189,0xcd00910054d84c10,0xd0a924c349761b0d,0xf5664efe7d2dfa34,0x739a4fd2d9b28b40,0x12410000c8201441,0x41582083206d4ee,0xb46f86c93eeaebc,0x364270d82bc3a000,0x2030434320002bc4,0x50608690c0349104,0x342b0362c0d88686,0xc5145769658561a6,0xae9e1bea9bc46fbf,0x477e84f50effa09f,0x8654aa4921024920,0x60490b0204108104,0xd53382d1ae6ae7cd,0x19fba2973412ead4,0x9242049240c09215,0x94100456100c104d,0x52f82d19e6925cd5,0xcbba28f3411e0ba0,0x8a08a08a0da28229,0xa0b2eae3d1445045,0x769045041b406292,0x4acbc124114d2557,0x59628ae8a28a68aa,0xbacb14574575d15d,0x14dd6762389983d5,0x7a8cdf55deabb765] := by decide +kernel
theorem a29 : Q 232 [0x108000159b01821b,0x48000a0c10d0c804,0x8821a1582c10d0d8,0xa28ae8561b0df4a6,0x23e7d1dfa13d467e,0xcb0ca924aa49240a,0x49235811063221a0,0x2b1c259c2fbc129,0xc10fc10f7806b884,0x840369101803203,0x158a0c10d1e80,0x692208685606c581,0xb015345145742b0d,0x86fb2b4afbafdedf,0xa13d5bafe833cd94,0x506284824a041145,0x82c428b0414955fa,0x274724c6e4af9c91,0xb3922af2418f2d80,0xc06030184920c062,0xc1808a2c1602082,0x83682eaadc1673f,0x5efaf5dd1afba2a7,0x7417e0ba08a08a08,0xb4d208a083680d11,0x4504506d14115d07,0xd14924124115d255,0x759628a28a29a2ba,0x2ba28aad229a2bba,0x94c47ab317aaf5c9,0xeabbd576eca21021,0x406064070d5400,0x506086864024410,0xd0ac160868545145,0x742b0d37d29a55f9,0xf477e84f519fb2fb,0x2a48509240e42848,0x181048b85e7830f8,0x5e381a7921e700b7] := by decide +kernel
theorem a30 : Q 240 [0x1b6db41b6d06db10,0xd0a1ec0e515637da,0x99f558aea92bd51c,0x3da20f000141822a,0x7c86a9710834520d,0x358cf2904360362f,0xcf42a0362b808882,0x42097058243eb13c,0x12c51457536c4704,0xb90c2c3f90a6df98,0x18ee0613118ce072,0xaf3cda407480e901,0xb0dd5bec2fa6159f,0x80fd01fb0d34d34a,0xac27869a5560fd3e,0xb05e959d6d676322,0x384d6633f1cb2ca3,0x18400040600c9a9b,0xf000141803388048,0x821a1582c10d0a8a,0x2c345761b0df4a62,0x3e7d1dfa13d527ec,0xccd952a924800924,0xa0092002150521aa,0xd74c79d5cd6079a6,0x470d87fcd0738840,0x334036033d10df,0x400050608c070c80,0x69268821b4c16086,0x86d7fe1514515d0a,0xc361be94d2ffcfa3,0xbf427a8cfd961952,0x4954928124818105,0x6784bb85fb831f81,0xb7821f700df10814,0xc20080c019340005,0x60868f40244015a,0x60b04342a28b0d15,0xd86c37d29a5bf9f4,0xb7ee4f519fa5b365] := by decide +kernel
theorem a31 : R 248 5 (p [0x8d69329328009248,0x92802050520ad5,0xde2b64fa77d3ae2b,0x267da21f15845c20,0xc041882080005062,0x80590410104496a,0xb9ed64bfa9cf7498,0xf68e7ed087884620,0x310834520d948203,0x9e801c3550001418,0x21a43009104342b0,0x5821a1b647854514,0x5769658561a6b21e,0x1beaccebfcfa3bf4,0x27a8cfd961952480,0x928024ca00d6110,0xc541486b1fd38e9a,0xf358ce692fc36217,0x341fe0028310400c,0x82080c06b8287010,0x4496b1ded4d386d8,0xbfa92ded1c7da0f7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15))))) (A (A (A (A (s a16) (s a17)) (A (s a18) (s a19))) (A (A (s a20) (s a21)) (A (s a22) (s a23)))) (A (A (A (s a24) (s a25)) (A (s a26) (s a27))) (A (A (s a28) (s a29)) (A (s a30) (s a31))))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 253 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x108f7cd847ae,0x68f3e137d1e3fa6f,0xa3bf3476e3af1d39,0xa39f84d398e5c71e,0x6fa3871bf8dde18d,0xc236f398d9e18dfa,0x35f8637e9cfd87d3,0x1c2357399cfd1a79,0xccc7e8d1fd3196ca,0x633fe449e8b0b78c,0xcb65b19b8cbc64e3,0x1f18bc6c61e3073f,0xf8bfc5ee2eff5c6c,0x5ce2dff58b5c59f1,0xb8dc6e3692f163c6,0xe362bf8d8ade363b,0xb18eef753a9aad56,0x3b8596e58455e6c2,0x6c22a73453febbe9,0xbe8a5cd1478a1cd8,0x44fe6daf574466fa,0x63344ef098e11379,0xce1f61f44cf0eefd,0x31ea63f4c7098f5d,0x7531c263f4c7e98c,0x4bfa312ba09c49f5,0x3c5837f160071238,0x8fc46e22f11398c4,0x3e21765883c40e1f,0xf0fb98c3de1e7b59,0x8c3be1d7dd873f76,0x1c7dd98cc6633198,0xcc613d184c268ba9,0xa2d16136986fe505,0x86dddd5dd5dd4c6e,0x86bf57750d3bacb0,0xcf88f577531ba197,0x11bba863ddb5ea73,0x39861c17bb3982f5,0x319cc2ffa98f531e,0xbaea63d4c7a98f53,0x1ea63d4c6bb2985d,0xf5616f55e2d178b5,0xd859c2be1570a785,0x1c27e137097b2c24,0xecb08f845c21f6b0,0x83dac1ff6b3183dc,0x1dfbb31839cc6633,0x198cc66319ced269,0x319aac1be8b19b6d,0x772c20d736136137,0xd77d0679acbf4c66,0x831c17e6c26eae88,0xc16e6dafd31a8c15,0xf0c27387d053c3bb,0xf4c70827fdd7d31c,0x263f4c7098f531ea,0x63d4c7a98e529825,0xf92d8ef1613c58cc,0x11e08703f81dc0de,0x6702f98c0ae6302,0x7811c07e037b598c,0x5e6301398c03e01,0x7dd98c01e633198c,0xc66331cb4b99bccb,0x70b003b4d76db965] := by decide +kernel
theorem a1 : Q 8 [0x1d000101821,0xa1906ff000a08671,0x11104342b05821a,0x15145868ae82cdee,0x6472eb88c99e38f1,0x6f88c3ce2308388c,0x16e23377a25a4aa6,0x52a92640a12373a6,0x51b7d255122844ab,0xa9b5d2a0d4aa5552,0x504090892612db93,0x1c84f09b3e11b7c2,0x26f3983de100f926,0xc714954524524524,0xd16d24544d7e2922,0x9229adc9751357a2,0x292492aaa49249a4,0x92693a92493a9249,0xa4eaeb2cc5e5af25,0xf907ce636739875c,0xe6187399a9ce6017,0x10800082c10d0c83,0x4f80091608686402,0x4035d309821a1524,0x98692efa5a725b90,0x5fd1affa1cf3983b,0xfd053fa69784d1e6,0x9a1e133f9a67784c,0xde6999fd8dba65ff,0x4cae69ffcc9e6c26,0xeae991cdf4c7e698,0xde184c5f0fb0fa62,0x784c3feebec3e985,0xe1307ebaea6384c0,0xfe97ffd3191df92d,0x8ec4be135d8ce594,0xbee5ef2f39ffe365,0xdf2eb9ffcb9e5c72,0xdfc6cb6e5aff5969,0xfd659f2cbc6e371b,0x8d963cb0f1b8da4b,0xcafe5778daceb653,0xb1e8f46539d94e97,0x2ca56f2b3957caae,0xb2a7951ca7e2329,0xb88c1652f0588ca4,0xe51f28b943ca0e4f,0xf27b93bc9ce2326f,0xa8fd6238da8c9ae2,0x3267a8fd62326392,0xfd464b75192bc94e,0x49f24b88c4623118,0x8c91e233188c4623,0x3188c90e2323f88c,0xc6477598cfc76257,0x985dd260979991b,0xc8ce45f22bc6c89e,0x4473ff90fc86e42f,0x8d909c83feb20bfa,0xc81e4078dc6e371b,0x1ffc6e371b4978fd,0xc7df1be6b7cded04,0xe13d5a4f9798f9e5] := by decide +kernel
theorem a2 : Q 16 [0x44b4926550,0x84924954c8a0849,0x2552a4a080a10345,0x741a9514584cde23,0x22fc231f8454f09d,0xff509fc206747774,0xca55320d96835329,0x549549954409248d,0x60c0926454101582,0x568104d3b79a667,0x29b915cd18b9a29f,0x7426e6817e7b1916,0xd3b39d7e320ab2d0,0x4d96cb6030180dac,0x830904180c418301,0x14582c04104106d0,0x5d3abba65f05913c,0x78e30f7443ee86bd,0xd02b88408401010c,0x80c0005060868640,0x24410d0ac1608685,0x45161a2bbe995ca5,0xe447f460fe885f50,0x97fa0cff4e9e8e8e,0x924aa65204849935,0xa48a20dfe9236fa2,0x6bf40d3e92a9545d,0x44360d4a84424513,0x2797dc9fe4f71d78,0xe9ce7e73714387fc,0x33e11f05f811d32c,0xb2d3295492401092,0xa991754c83532993,0x5a42a21242a080a1,0xa29a5ef34e5e4ef,0x2739a39f343ee230,0x8b9a03f4ea4924aa,0x640212499a18a084,0x92a954a9282068a0,0xd40d1436e9c9c1aa,0x9559628b0979c464,0xdf845df089fe138f,0xea10f8406f19b597,0x1996c06030188306,0xb6aa7178c836aa7,0xf8c82ec65144180,0xdac830114535bc16,0x20da0820836ba5d,0xf74e0ea326b8e5c5,0xcee87bdd0cbba02f] := by decide +kernel
theorem a3 : R 24 5 (p [0x995512d2a89,0x69510cb442954920,0x604954ca5532c9f9,0xc1b05769f7c1a806,0xca57d22504010810,0x6134795bcacf09f5,0xe119bc224705859e,0x10479d1d576d76d7,0x5525aa4b54f9f0da,0x7c78553df92c966c,0x725c24b85d8496eb,0xa55f2ab9edcf5e3d,0xf1978abc47e1b70a,0xf835c10e954ca553,0x20ba9906a6532aa4,0x9081249030248541,0x4204134f4e69a1,0xc1654f3464e688dd,0xd0ab9a07f44b4995,0x52540221492557a9,0xa08492a4aa824aa,0x5553cf83410d8352,0xa0508516133f951c,0x8df08f5e13cbc222,0xfd429f081dd1e3d3,0x2954c82ea641a994,0xaa4caa9081249030,0x248541004204134f,0xe699dca7e467347,0x9e6889dd0a39a06f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 29 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x39c37c,0x35c33c31c2fc2dcc,0x615e14ecb09f0970,0x8fb598c21c1fed66,0x307706fdd833eecc,0x6633198cc66305f0,0x5704f04703f03702,0xf02701f01700f007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R := chunk B p10u2d8 (fun _ => none) 0 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d8 i n := chunkSafe noNext ok
theorem a0 : R 0 4 0x13f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk B p10u2d7 p10u2d8 4 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem a0 : Q 0 [0xb80780b8af8af801,0x700f15f801e20007] := by decide +kernel
theorem a1 : R 8 6 (p [0x15f01,0xf15f01701f01f01f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 14 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0x24041800296428,0x602e0a54349200f8,0x1e02f200bcc81e0,0x1f001c01e4041041] := by decide +kernel
theorem a1 : Q 8 [0xf892490106,0x610fc050052070] := by decide +kernel
theorem a2 : Q 16 [0x4f04f04703f227,0x370270601780f81,0xf81790f803702f06,0x9087e00f90fc027] := by decide +kernel
theorem a3 : Q 24 [0xce08e0,0xbe35e35e06e02e0b,0xf0bf0ae05e082b82,0x820832020c05704,0xf40f61f5ff057047] := by decide +kernel
theorem a4 : Q 32 [0x8,0x9c1bc87e03790f8d,0x824017f003f05207,0x15c19d204f067] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 40 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x41248009,0x2802050522490012,0x50040a0a44100411,0x52040828208a48f0,0x104180c905041041] := by decide +kernel
theorem a1 : Q 8 [0x124,0x90a0541248410010,0x28040a4812042990] := by decide +kernel
theorem a2 : Q 16 [0x12,0x492492492152490c,0x1064258089249029,0x214c82481090b81] := by decide +kernel
theorem a3 : Q 24 [0x9038,0x5828ac6005601041,0x1401c500f9010414,0x810401e0a0820820,0x8052028672093281] := by decide +kernel
theorem a4 : Q 32 [0x290,0x1120280521106420,0x9007840e92020823,0x6d300458082810a6] := by decide +kernel
theorem a5 : Q 40 [0x242020020c91200,0x8024920ac007807a] := by decide +kernel
theorem a6 : Q 48 [0x52c0100a584480a,0xa403980c80016000,0x54b0112145492181] := by decide +kernel
theorem a7 : Q 56 [0x48d6924,0x5e82490138c001b,0xa06b00a58001f040,0x37c10358d88cf2f,0x30400bc05c11e701,0x2490a050054b0112,0x28b805c1d8cfc09,0xc10407e601783ee9,0xbf20208301141141] := by decide +kernel
theorem a8 : Q 64 [0x908b6096012,0x900900244024000,0x44b0006e10a1829,0x50d2492480bc0201] := by decide +kernel
theorem a9 : Q 72 [0x24904020,0x2240149249204580,0x8292512512042990] := by decide +kernel
theorem a10 : Q 80 [0x83050410410,0x7209020000018618,0x2492516492480285] := by decide +kernel
theorem a11 : Q 88 [0x64820b0005428a2,0x84811602082810a6] := by decide +kernel
theorem a12 : Q 96 [0x1045,0x141040fc180822c8,0x8104104150582820,0xc1410410414365b2] := by decide +kernel
theorem a13 : Q 104 [0x42f704f48104,0x1018830410011c5,0x805481c10386042c,0xc38c0238a9312800,0x8e04808b842f71a0] := by decide +kernel
theorem a14 : Q 112 [0x3,0xbc041be406020880,0xbf010419c17c5145,0x1451451410641410,0x410410415d204f13,0x2ca560afd3098ce5] := by decide +kernel
theorem a15 : Q 120 [0x415050640,0x410458084b8a2820,0xc04104109f808301,0x9708f120208478a,0x28a28a28a2820c16,0x208208208208a08,0x3010410458083fc0,0x4504104104104108,0x78018083f8067924] := by decide +kernel
theorem a16 : Q 128 [0x19e18e,0xe8e16e9beb3eb0e0,0x85f85b8a28a2e985,0x1451429c91c1813e,0x10e15e14fa080825,0x9e3cf30201041042,0x5c1041fc1d811603,0xb83a0a0c04106f24,0x7074a11e0ce2e05f] := by decide +kernel
theorem a17 : Q 136 [0xa2edb6d85143bcbb,0xe5603e1ee46eece1,0x3e1de0c0cf0439c0,0x5c7dc14b7052dc10,0x971411439e60df0c,0x704104bbe06fcac7,0xdce3c57c23c1060a,0x283810435c10cf91,0x70bf33f6ef7cf6cf] := by decide +kernel
theorem a18 : Q 144 [0x6481c30216,0x61c6045c54981ef0,0x45c5100a9038002,0x2e10820b82419e21,0xe20ef2e3ce59e3ce,0x43c0018e1fe20e9,0x20bf420e820b70ff] := by decide +kernel
theorem a19 : Q 152 [0x580837c9003,0x112704514514514,0x1905041041046004,0x7d6010df0403df00,0xaf481481c1de00dc,0x8f871f0a72cf0e1,0xe0560510f820ac41,0x600c8ac51439c512,0xc900056b08000df] := by decide +kernel
theorem a20 : Q 160 [0x17be137004,0xfc4ff1238304bc4d,0xc91f093820820c80,0x8208978041024f24] := by decide +kernel
theorem a21 : Q 168 [0x241a4800928020,0x4d68290005202823,0xc80cc0000148015c,0x7048902002901609,0x10096040d820047f,0x21800520288bc130] := by decide +kernel
theorem a22 : Q 176 [0x14144b2c769,0xb6c52490390a1021,0x249240400c012c30] := by decide +kernel
theorem a23 : Q 184 [0x4800008c16,0x1821825124804904,0x9248249027809029,0xc8404002c060324] := by decide +kernel
theorem a24 : R 192 6 (p [0x1,0x16023020c9010455,0x90512cb106030104,0x6041808324592482]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 198 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x914564,0x80104405e7d21011,0x10624848305505b4,0x525e7c179f408228,0xb05885145820a2c0,0xdc065a0cb4180bb1,0xe7c05c180c418301,0x1403c582c04106d0,0x41b41d6edb6d94db,0x6d819b6c280f601e,0x1822bb410450415,0x85041028a00f8514,0x514022da2e271289,0xc85676249c09041c,0x141820e018ba020,0x8301418116c83280] := by decide +kernel
theorem a1 : Q 8 [0x2c430052,0xd90572028db6c064,0x612133600c11042,0x20082000a002000d,0x490402b0019040,0x2882064106020210,0x251704006db6984] := by decide +kernel
theorem a2 : Q 16 [0x90450,0x1f04514108115240,0x826b005828049201,0x24928b8493098082,0x204114562820400,0x880821080204c100,0x8400945c1001703,0x5241049c28a2864,0x5145145045052495,0x4944a049240c0904,0xaa49264409248181,0x24c8a8200815a041] := by decide +kernel
theorem a3 : Q 24 [0x425160a80,0xa120005800290167,0x7e00000b0d0133bf,0x15801004c13,0x1011605160100048,0x20098201002600,0x44421220a85105b4,0x904142a42a159005,0x1407c5140a0da283,0x1d008b00a08208a0,0x5145341808a28a2c] := by decide +kernel
theorem a4 : Q 32 [0x954925508124836,0x8181265915941028,0x204116400c049045,0x14545c160a281524,0x92481092404e899d,0xf095492401092404,0xe850421594056854,0x10a2802c00005202,0xa2e0802492027490,0x42a2c00a08280082,0x8249149140ac0a2,0x8ae0a05805141145] := by decide +kernel
theorem a5 : Q 40 [0x8d6,0x6b4aa46b640bd441,0x249001250040a0a4,0x56a48409248d60c0,0x9264541015820568,0x1052492092652242,0x4990604124904809,0xc909206040015890,0x2400220100024,0x84802082a148000,0x40081001426024,0x9400d16d90672048] := by decide +kernel
theorem a6 : Q 48 [0x132,0xca41a480092a91ad,0x9037510494010282,0x905901060248228a,0x2a2e0b0514504514,0x5c0c16d241049c28,0xa28a28a08a0edb6d,0xb401edb6da0db60c,0x8af640c892490480,0x9c90926418104994,0x9242a09240542882,0xda4820a152005140,0x7c5140a0da9240c0,0x92499640bc415840,0x349515040106a041] := by decide +kernel
theorem a7 : Q 56 [0x10419,0x391960832821454,0xaa49210249206049,0xa82008408204590,0x65003f0954924010,0x901fa48504248541,0xa28428a92492492,0x40b2824480106468,0xb04190080954924c,0x8812490302499150,0x40102b40829240c0,0x92499640dc415840,0x349515040106a041] := by decide +kernel
theorem a8 : Q 64 [0x12,0x492060490292491a,0xc08831910d249241,0x121206049329242a,0x920820c31964900,0xca009102c8000041,0x640e40cb0419410,0x6491490020c80b04,0x1941064504514510,0x9041490028a0506d] := by decide +kernel
theorem a9 : Q 72 [0x618e0832073b6da,0x6083210a28092492,0x4924816504890004,0x1035a080cb052041,0x46580481ac2912,0x492060c806902924,0x9235811063221e4a,0xa492060443492060,0x65242a0802100c10,0x4208320659041489,0x24ca41249240c092] := by decide +kernel
theorem a10 : Q 80 [0x204f49240109023,0xa485042485410a28,0x428a28a28a212082,0x90145045008a2f28,0x1245481150145028,0xa995524818124903,0x248541004204100,0x20c8110083201000,0xe50419039032c106,0x50428a9249249205,0x9412240010083201] := by decide +kernel
theorem a11 : Q 88 [0x124920604a0492,0x46b0220c64434924,0x8224240c08400837,0x920c409045241140,0x3382f820ae4ba80a,0x506d14154502080,0xab0045b50805140,0x98812833012480,0x58800520e84013c,0xa81104194011c0] := by decide +kernel
theorem a12 : Q 96 [0x124924,0x9240b28248500058,0x20c802840a802901,0x1010040770670a41,0x224902220c140c80,0x82082203b82220c1,0x11060af224932904,0x9248181248506414,0x1049070228b0582c,0x14596c06030180cb,0x4924180c88321822,0x8b05141041041b41] := by decide +kernel
theorem a13 : Q 104 [0x132aa49030249,0x2060490a82008403,0x410106468b20832,0x10132aa49206049,0x240c092150401081,0x404190b04190080,0x1914516004507202,0x8141b45059140419,0x1a2c106402000100,0x83200640e7041903,0x9db6d30419085140] := by decide +kernel
theorem a14 : Q 112 [0x920924ca411e,0x49242849039209,0x7428438492492402,0x411e8907f0920974,0x9240109047a48504,0x2485410a28428a82,0x1d265246b008481f,0xd266862921242a08,0x5142145745145828,0x414050282282c80,0x1008214515414905,0x226428a08141b45] := by decide +kernel
theorem a15 : Q 120 [0x30c,0x4042d1868b008322,0x820618e010676c36,0x3a621c5986b01244,0x81ce083207386da,0x6083210a28005b7e,0x20c816df80c713,0x30419245240000c0,0x4590645092495402,0x502490c948124903,0x24a0490c8049214,0x2481c924825c0042] := by decide +kernel
theorem a16 : Q 128 [0x22821b2008,0x4c60814e0c800419,0x220106402024924,0x92492485650490a8,0x2c31c00419039c36,0x3b13300832106491,0x49030c404191868b,0x419083228200014,0xf8206bc31c020831,0xb698052009555249,0x60c09256a060490,0xa13e820084083863,0x800804f81ce1b1d8,0x99820c8419245240] := by decide +kernel
theorem a17 : Q 136 [0x145154149050,0x22c428a08040a995,0x5249030249206049,0xa820084082020c8,0x5820c80409a082bd,0xa0c36230901930c7,0x10676c363a621c,0x5986b0881c31c004,0x19039c363b133041,0x9083248a48186202,0xc8c345820c84191,0x41012a9248181249,0x302485410042041] := by decide +kernel
theorem a18 : Q 144 [0x4d043,0x6611abc103410182,0x4000002400828645,0x92492492490aca0,0x92170c70010640e7,0xd8ec4cc106420c9,0x2292000106461160,0x106420c8a0800040,0x402010660a08580,0x74edb6c0cdb6d819,0xb6c2ec03c810414b,0x201acb64b201ac81] := by decide +kernel
theorem a19 : Q 152 [0x1,0x22a4092522502402,0x4000219049249249,0x2059412140010646,0x262c020c80400004,0x2015e0618808057,0x81c8d89980429200,0x1164194023c04aa4,0x920084823cd690a4,0x8490aca085142145] := by decide +kernel
theorem a20 : Q 160 [0x932924ca2424,0x9249249241224265,0x54ca481812490302,0x4854100420410104,0x48241020a49249,0x2495a890b7092c31,0x402dc0e40f0fd,0x8998041924524000,0x365820c8a1204a] := by decide +kernel
theorem a21 : Q 168 [0x1064088041900,0x80020c8580a020c8,0xd160832050124924,0x9248165048909329,0x2652092492060492,0x4ca41249240c0924,0x924124920594905f,0x8092492089090302] := by decide +kernel
theorem a22 : Q 176 [0x8175020877c0507,0x3a0450df42a24140,0x820801ae10019e16,0x820280c70100832,0x6404191a2c1064,0x2000832345820c8,0x1400106468b04190,0x802a04915022a14,0xa28145010083201] := by decide +kernel
theorem a23 : Q 184 [0x104ba492008484bd,0x242821242a085142,0x14501012f8820c82,0x4049248021240849,0x246b028368c88684,0x1d20ff42821de035,0xd24909380447c211,0x7485410a28428a4a,0x4510f48100820a1,0x6020a49248244a09,0x214509083a492028,0x4912480cf4912484,0x4921124a41fe9249,0x490a04143dc6403] := by decide +kernel
theorem a24 : Q 192 [0x4,0x191a2c020c804001,0x6468b0419008000,0x4191a2c106490080,0x20c811008320101,0x24920ff428492072,0x490a084050924920,0x92240242000b1000,0xa419028000880140] := by decide +kernel
theorem a25 : Q 200 [0x83234590,0x4190080020c8d160,0x8320100001064604,0xc5820c8040499492,0x42a0920004191813,0x1608324814014510,0x9041490028a0506d,0x1599c184da4e2490,0x71208a4ba48a08a0,0x81a2c105420a8040] := by decide +kernel
theorem a26 : Q 208 [0x5c2813f245c2,0x9e08228e48a28a28,0x778a28a021681160,0x832100e700800013,0xf085a008808820c8,0xa08105004d040d72,0x609bcdb44041033e,0x49b0026e10b4004c,0x4204031c02004106,0x468b04190080020c,0x8d16083210640200] := by decide +kernel
theorem a27 : Q 216 [0x1104,0x19404bc0005480d2,0x201fe0922af12024,0x157825b200449019,0x207bc896403596c9,0x65900d0200419181,0x3160832010001a2c,0x832832001420c8d1,0x6083a010018199c1] := by decide +kernel
theorem a28 : Q 224 [0x1,0x670162584883205,0x613692492483891,0x49b4114910f24504,0x5042419c2c4b20c8,0x20c8d160832010,0x602c58029064201,0x2e010124921024a0,0x49246b0220c64434,0x9248224240c080b1,0x600a4154154041c0] := by decide +kernel
theorem a29 : Q 232 [0x101,0x271853e2c05481ac,0x400104100e145985,0x828b6c04111f0625,0x9640eca64435908b,0xa892492127102490,0xa3849246b028368c,0x8860000131008320,0x5012a9248d601092,0xa921490921504050,0x8514200459065064,0x106468b0419100] := by decide +kernel
theorem a30 : Q 240 [0xe40e,0x181b6982015e10a2,0x8099097492141090,0xafa485042485410a,0x28428a0720202be0,0x124c083211248002,0xc8d16028004ab80,0x83230d16083228a0,0x206b010358ccc,0xf161001418054192,0x28170b34045b4189,0x2c886965b65910d4] := by decide +kernel
theorem a31 : Q 248 [0x44020c804,0x44020c8040022,0x83280af80932924,0x2a09200088014003,0x9c10640e40db4c10,0x642145000e40048b,0x520c841508514,0x180d16083210140] := by decide +kernel
theorem a32 : Q 256 [0x10d02082041012ac,0xa490302492060490,0xa820084082956524,0x90302492060490a8,0x2008408299552652,0x40c09248181242a0,0x34010810532aa49,0x302492060490a82,0x84082995532920,0x6049240c09215040,0x108106d4caa92481,0x8124903024854100,0x420410310020c806,0x81b1330419085240] := by decide +kernel
theorem a33 : Q 264 [0x185d,0x81cccf01167165b6,0x8b6c060301b61248,0x30180c418228b058,0xda0820836829549,0x240c09248181242a,0x8021020e18e0832,0x36db4c1040820618,0x84191a0410408200,0x221b20ca0932924,0xca48541242a0020c,0x8196083210645040] := by decide +kernel
theorem a34 : Q 272 [0x1b1c36066100290,0x10a93a9256a4858,0x1242fe28405ff682,0x208902ee01d01e76,0x40028a2a808a482,0x85045428a2b20804,0x170c40419032c10,0x6420c8a08185da0b,0xc116f14514514516,0x1208248b85141145] := by decide +kernel
theorem a35 : Q 280 [0x28a2c08105202,0x822b228a0da00082,0xc8480690e525c8a,0x9048917f25242da0,0x900910119abf07a0,0xb85031e48a4819f1,0x97041c28145141b4,0x504105d041040281,0x430e2a808310600c,0x7e01018701f630c4,0xcc108d7882245240] := by decide +kernel
theorem a36 : Q 288 [0x12652482492,0x24402df80bb6d83d,0x5dc504722ed8142,0x8208d3a145829281,0x4548516d028a283,0x6a49209248116d10,0xbc8d81428208d38,0xa272082902081af0,0x60a34e28b0525020,0x8a90a2da0514506d] := by decide +kernel
theorem a37 : Q 296 [0x186,0x200d164194023c90,0xdb800459066241,0x914600f2d5f8020c,0x1061af0403209ce0,0xc106fe467c100114,0x19e0808064139197,0x1af1417c51451442,0x41052400a28141b4,0x5163338a28a09167] := by decide +kernel
theorem a38 : Q 304 [0x3bf80083203,0xec62660836fc4832,0x48a481856e7c3ae3,0x9e28248e3924b73e,0x2756fe27624982f2,0x4525d24514974914,0x525d270c40083230,0xc4c5820c84192451,0x40031000d16085a1,0x645040031c00db8,0x24599600a419082a,0x100971410001bf03,0xd1640d608031,0xd16085a106450,0x404caa9248181249,0x302485410042041] := by decide +kernel
theorem a39 : Q 312 [0x145141141161228a,0x8248a85405028a2,0x8a283681ce0077c1,0x22cc012906420a84,0x21c5145030c7003,0xde204191b10363b6,0xe60101ff08323ae,0x2b6b8000fbe01035,0xe18e007bc206b039,0xda0de6081ac73c19,0x40e71201c01e760c,0x1041031000967036,0x3b1330402dc20c92,0x292026554ca48d62,0x82121e7499429212,0x42a080a10a28e381,0xc800203ce03ec124,0xc08321007f249240] := by decide +kernel
theorem a40 : Q 320 [0x217c1064,0x61b11b4c00f78410,0x20f0410301120300,0x28332c104082024c,0xa49209240c0b0c70,0x83206386c762660,0x8321064524049249,0x448f3848002a581,0x23bf041b7c008902,0x5249248564243103,0x83803ced06e08041] := by decide +kernel
theorem a41 : Q 328 [0x83234,0x5820c80532aa4903,0x2492060490a8200,0x84030414caa9240c,0x9248181242a0802,0x1020a55249030249,0x2060490a82008408,0x3863804191b6da65,0x8208104048d69248,0x83c2492487fd2180,0x42e83380c2a5810,0x38fbc106fc0170c7,0x419d86da6082900] := by decide +kernel
theorem a42 : Q 336 [0x25b2c800c8030c,0x10419008b40c0131,0xd90642492a924ca,0x4921504800203044,0x2dc300d5f2621c59,0x86b08800010fc06d,0x82d1680c0244104d,0xc474582054514534,0x5915b6a490302492,0x60490a821682102,0xa65549206049240,0xc18a485410042041] := by decide +kernel
theorem a43 : Q 344 [0x216811008117802d,0x80c110b70c035,0x7e98871661ac0448,0x100022780db05a2d,0x18048c788209f88,0x2bb03b03a28a2ba2,0xc8adb52481812490,0x30248518741006d0,0xad04198483013698,0x1843e0cdb618e010,0x6461b03304102080,0x105b2c800c8028c1,0x6022c1064208022d] := by decide +kernel
theorem a44 : Q 352 [0x601d3b6db033,0x6db6066db0bb00f0,0x20a0460b0c70081a,0xc6d260a400618e01,0x358c10da4c14800,0x18206b00c1025a6c,0x28b80844f809b1c0,0xe808200833e29f24,0x492492492150490b,0x24aaa9240c09248,0x181242c081042041] := by decide +kernel
theorem a45 : Q 360 [0x4aa49210249206,0x490a82008408292,0xa92241204916d844,0xb6c34048de2cc340,0x1d80d8e80db1661a,0x8906409220524,0x924921504a404106,0x30112dd34c43c26,0x208d88d2492020da,0xc237065b2d01930,0x180c0455e02e8a28,0xa286c50410410d82,0x8b6d00190400032,0x80510412d041064] := by decide +kernel
theorem a46 : Q 368 [0x2490412,0x493224158c80630c,0x70081ac6086d260a,0x40060b0c40081ac6,0xd260a40124920604,0x93292491ac409249,0x2428a124ca49246b,0x1024921504924851,0x45109041485400a2,0x8040010082410401] := by decide +kernel
theorem a47 : Q 376 [0x132aa65240,0xc09248181242a080,0x21020a492a924924,0x8d60c092491ac088,0x31910d0028a2c505,0x249250208a2c1621,0x45820b2db4580c06,0xd80c24906031060c,0x45160b01041041b,0x41005182c045820c,0x8482041c31c10676,0x1b69820a40124904,0x824ca448e0205249,0x2090499488fc040a] := by decide +kernel
theorem a48 : Q 384 [0x46b48d6ca6540,0x1235a48009280205,0x520048820000a0c,0x10406204af10a184,0x180834182208020c,0x283104028304101,0x449b6db41b6db41,0xb6db14850f10f621,0x80f6da0c43db6d06,0xdb41b03944924850,0x92499499246434e9,0x2449e2049924f492,0x141092447e850424,0x85142150428a924a,0xa492481812490302] := by decide +kernel
theorem a49 : Q 392 [0x4b6d160301b60,0x30924180c4183011,0x4582c04104106d04,0x188182034982900,0x21819300903585,0x2009240c09248181,0x2492358110632218,0x1c8c070c6d304100,0xbf145000c70000c3,0x63a621c5986b00a4,0x10d4082024ca4924,0x99490a824924a009,0x24a00920812b8cb1] := by decide +kernel
theorem a50 : Q 400 [0xa0c,0x26d2492492490452,0x497c914114100019,0x540482005040880,0x810656082041000e,0x70419180e76d3041,0x645140031180da6,0x82900449e924802,0x124891d0a08490a2,0x842a0851532aa494,0x1249401240042a0,0xa414516282920928,0x1045160b10a2c105] := by decide +kernel
theorem a51 : Q 408 [0x12,0x4920604926524899,0xc0c9240c0920820c,0x80104820410020c8,0xd16083210640200c,0x31c10358922db095,0xff1661ac2492dc08,0x2220e4981c257f82,0x36230a2c9164c3c9,0x64435b6598786c76,0x480d06006c418960,0x85c001066488549,0x9490492492441e80] := by decide +kernel
theorem a52 : Q 416 [0x2494012480012c00,0x8614198051204ce,0x8200010002174d1,0x204ae28200c00a0c,0xc044832104082024,0xb2cb2d025962b003,0x2186c46066010,0x4099c1040006064c,0x241908290048d69,0x24ca412492494012] := by decide +kernel
theorem a53 : Q 424 [0x12a,0x92480212277490a0,0x8490a28428a10a28,0xa21208280a2ba284,0x1160c0915124c26,0x9248021a0409822,0x81040030c440812,0xb8c10002074c0c01,0x2c98792cb1596596,0x5a0580006064c024,0x190829001245b610,0x9be2cc3400481ac4] := by decide +kernel
theorem a54 : Q 432 [0x255249081,0x2490302485410042,0x411a2db20ca240b,0xb0309241249c28b8,0x5c08a28228236080,0x41602e982080200d,0x82010580ba608504,0x168024820001904,0x28ac41002082031,0x570041903058201,0x40122491380277] := by decide +kernel
theorem a55 : Q 440 [0xbb122adb2589c00,0x20e0083850740620,0x624ca4924ca1504a,0x6834c344240700e4,0x906180586c105044,0xe01a009fc2b5249,0x812490302485410,0x15821020e1885b40,0x90410208092480a0,0xa6390e308b252625] := by decide +kernel
theorem a56 : Q 448 [0x8a3,0xd240049949940049,0x401026b414892492,0x91250e12060495a,0x9248d62049030248,0x5650401158403041,0x4aa4ca48d6010914,0x3a4ca149092080ac,0x8428aeedb10f621e,0xc4340dbb6db13b10,0xf6c28b8078554517,0xa21208280a28a10,0x45046848a892649,0x104104504158504,0x1008b81580a28401] := by decide +kernel
theorem a57 : Q 456 [0x124901414c721,0xc61164a4c4a96592,0x4912825960410000,0x18848a20a600a3f,0x6db1d887b30d0576,0xdb69b6c43d06c283,0x3604c5b6419c0000,0x4885880821390050,0xe345b6419c89092b,0x5030249264441840,0x3485550401642041] := by decide +kernel
theorem a58 : Q 464 [0x2d,0x49040003208051,0x58820041040620ae,0x6db63b10f6618540,0x7b6c76d36d8ed03b,0xb0a2cd8018620019,0x60804caa92481812,0x4903024854100420,0x41010642c1064020,0x24920851ace19bc7,0x8b8b0f252625c310,0xcde3659064004,0x92005a0402081040] := by decide +kernel
theorem a59 : Q 472 [0xb4090082,0x41040010d0204c1,0x204100043408130,0x4089041026834c34,0x5061049214f8b401,0x2410000c82014562,0x80106415a496510,0x9582970d5e077176,0x25000342c0180004,0x2010160810040] := by decide +kernel
theorem a60 : Q 480 [0x816503014c8208a5,0x6e85448281041010,0x55e804101415380,0x8681026081020800,0x21a0409820408202,0x6554ca4818124903,0x24854100420414c,0xaa99490302492060,0x490a800d00420410,0x3408202c10204100,0x434081304081040] := by decide +kernel
theorem a61 : Q 488 [0x14502924925be89,0x2452454482492491,0x556012492df44924,0x9229289028049240,0xa8b1d24282124932,0x174201a428a10a2,0x8428a916ba485412,0x489408a59e902010,0x4142c04105249241,0x2250490a2848b1d2,0x49014248924157a4,0x8924224908925249,0x2490a0414afc6403] := by decide +kernel
theorem a62 : Q 496 [0x954924010917ba4,0x8504248514214508,0x51524912817b8141,0x40c5150450410418,0x50a830514590940,0x905080905df244aa,0x49200848bbd24282,0x1242a08514214501,0x85cea2090489240,0x802e7402080a0a9,0xc00c8a08a8914100,0x8228a28a28145145] := by decide +kernel
theorem a63 : Q 504 [0x17fedb21,0x74848208c0a1700c,0x58a0b052bf045c21,0x208285c0a140a28a,0x28159045d8110914,0x1041176056145028,0xa28428a56e0e448c,0x4e262849739248b8,0x4241056056140605,0x1420295382492492,0x492492492496f929,0x24aa42a0aa4810a6] := by decide +kernel
theorem a64 : Q 512 [0x440828104021580c,0x14106020822e84e5,0xb2585c1014b5c5d3,0x4176c0a88116d141,0x49041485c5feb02,0x8201c10b8184820,0x822e050a08a28a28,0xa296783b630f2492,0x5138549924ac60e0,0x820ec961704052c7] := by decide +kernel
theorem a65 : Q 520 [0x28a24bc,0x9251262e49229285,0x64904924920820c0,0x4104531f14904104,0x141a4ca493292141,0x9231715022e1406,0x6c2187a4e2da204,0x2009ae020e801076,0x14144c16280820db,0x3600983a4e2c280c,0x10403b4428405660,0x20ec282819303203,0x1404105d80828554,0x326c0c5368b2052] := by decide +kernel
theorem a66 : Q 528 [0x51712493962,0x7040931714020824,0x8a0820822e050a28,0x228a28aa8a292292,0x4c141045172828a2,0x8a28a28a28a49249,0x24e4492492492493,0xb924820830020822,0x9978a08a4a84c40c,0x41045045448a081,0x41145140a28a2da4,0x8a08a48a08a28a28,0xa29678a28a28a64e,0x8114b3d204504022,0x8228a28325f01041] := by decide +kernel
theorem a67 : Q 536 [0x499492a,0x9249215049204114,0x50410452992fb15c,0x9c533f1593c532f2,0x999bc17f1bb8fef7,0xf1f8a66e0c26d249,0x27120e2411492490,0x4524904524189029,0x8e3f398c9e2c2fc,0x64f83314580e2491,0x5124924924820920,0x820936822e808248,0x208464e28b810092,0x29248228a2bc28a0,0x514514cbc514c7c5] := by decide +kernel
theorem a68 : Q 544 [0x5c21249,0x2082b02b01490902,0x410e6ea562ee69e5,0xb81719b6f93090d8,0xc0e34700502c1451,0x5c1441639b8468f2,0xbe5c708f7af28b01,0x2401701451457051,0x60a280c514504142,0xab85041008a0ad05,0x1450b0045d08e4e2,0x513968493860083b,0x41c283b69a020c] := by decide +kernel
theorem a69 : Q 552 [0x126524ca48581242,0x8083201282010a08,0x25000a4190804,0x100019608040101,0x2a92481812490302,0x4854100420410002,0x62083280000cb040,0x410640080410401] := by decide +kernel
theorem a70 : Q 560 [0x1235f081c010,0xbb0b30e301315262,0x548d7d2401185053,0xfb0e306ae4a4c4a,0x83014cce8525033,0x7049123b78a28a21,0x208292005140a0da,0x201041042e40002,0xa419009402010040] := by decide +kernel
theorem a71 : Q 568 [0x124badc,0x26bb6af2da4e5042,0x98debb49e0cb6139,0x524826bb19f94b69,0x39450815da4c65e5,0x2d84e50505010418,0x8314a64bec5718a6,0xde2a4c594022b008,0x8a6de05008a203,0x10608291afa15217,0xc0818f0b305b06c,0xe2a4c4a0d9c01588,0xc10035702930410,0x4028a67e280c415c] := by decide +kernel
theorem a72 : Q 576 [0x1c38737959,0xbfb8c26332ff9412,0x14347436916db6c8,0x2000404101304081,0x4000444a1012481,0x7084820ac0ac2814,0x509014ddc1150848,0x20a480a2b028a050,0x6d14006424504124,0x145140a28368a05] := by decide +kernel
theorem a73 : Q 584 [0xb,0xb0071248b8514542,0x8b806b0385d84da6,0x14144a0082082802,0xc822ec2120824ac2,0x8b85c0a028a10045,0xd8184920924e145c,0x2e04514504505252,0xb09f30fe3330f963,0xab9cbf2e3098ce54,0x904f9961fc6660f2,0x8271fccae3098ce5] := by decide +kernel
theorem a74 : Q 592 [0xa0988820,0x84e276131cba4c15,0x815b014509015904,0xe3d260ac4e170a28,0x3b02b604921204aa,0xe08504022e04424,0x10502b01450802a4,0xe1e5674f832d84,0xc672837fca1a78a0,0x8a0e7c6c0a141005] := by decide +kernel
theorem a75 : Q 600 [0x2411509f02280c90,0x49a08a28af7edae0,0x8b8502e140a28a29,0xfb8a29e78a85e0e8,0x20a08a84fa0881e0,0xa4e580e05020827d,0xe08278e0a0fe0454,0x17d81c0828504501,0x8b010501c1808277,0xe28a81f901c0a492,0x4929324926524924,0x927120924924f9c9,0x24edc91450702012,0x45249045c2ac28a0,0x514514f7c514ebc5,0x14ffc114fdc11413,0xef14114124f9c114,0xf7c12412410d8a28,0xa28a28ae8a28a2ba,0xe8a7ae08a79e08a0,0x9e38a09df8a09276,0xe08a75e08ae92492,0x28a2ba28a28a2ba2,0x8a2bae8034084110] := by decide +kernel
theorem a76 : Q 608 [0x80e42c1041,0x122e01a001054141,0x80822b7392b315c9,0xc5458ac9e29ff8b0,0x146717020a238208,0xa531d76e71669c54,0x58b34e29fba37c04,0x180a33a2ba1f828b,0xe0cac73db9c17270,0x593c13ef04145714,0x514514564f2992dc,0xe4b8c94592c9e49f,0x3820c14504104529,0x935be2b938a89e2e,0x2b8a7be0c44743f1,0x4514514542e1b94c,0x9437260bc9a8f272,0xfc9a771451411412,0x45c28201170ab0a0,0x514514ffc514f5c5] := by decide +kernel
theorem a77 : Q 616 [0x12bc015880c101,0xac2538149820ac86,0x2882014544f14062,0xae249f4911ca691,0xf836d745bdfb6ba4,0x93e921fa4bcad21e,0xdcb693960a2a4f1,0xbd1ff065b45ca90a,0x80146c7881f15ce2,0x29c949894548f487,0x47f0896492607c92,0x7038908964908964,0x9250dc9249032145,0x10a72b9e22c949c9,0x1ce52492c050530e,0xb0e2e2c3c94771b3] := by decide +kernel
theorem a78 : Q 624 [0x91493703,0xb0392fc5498a8542,0xb205145580a00010,0x1813020091008112,0x28a02496e8242e04,0x721661c61162a4c4,0xa94fba491ad04570,0x98e2563910fe81e9,0x3128a854bf757e5c,0x68b4079400020208,0x2b00926008924901,0x24b7152170c081df,0xb305b095e2a4c36,0xfa496e92030a0a61,0xf61c6129c94986df] := by decide +kernel
theorem a79 : Q 632 [0xb945f0a493,0x8924927138927121,0x124a7b8b81c0922e,0x45cb0a28b850851,0x53bc550f04504505,0x41c5053fc50494f7,0x454ef0457412491,0x4515d14514515d14,0x51457524924df4a7,0xdc140e46f12b03ee,0x139c16d0bd261b7d,0x26fa10246b40a4f8,0x4010810519c569ae,0x3dfc8adb5d09defc,0x56dae0d00566a6b8,0x80c00d62b098e054,0x97820ac0a2080562,0x8a8be2891204591d,0x5f94cf2da2d07e50,0x541411410452993c,0x8adee2a2c5417165] := by decide +kernel
theorem a80 : Q 640 [0x1209340301c,0xa6e2852f14500414,0x5028b1cdd29bcaf9,0x87f5da8bca280082,0x48a09170a0414502,0x8a28a9297cad49e0,0xdcb6bb9455271422,0x59249249c0e24224,0x9089240249205145,0x41070b8104022e0,0x56140a28a10a2a87,0x82a3fb402e1407a0,0x517074072c084082,0xa0e4e045417d81c0,0x8281d20a0c0414ff] := by decide +kernel
theorem a81 : Q 648 [0x49253ee1208f4,0x12481c854b703059,0x88170e30a8e48cc3,0x6f8002a3922000a4,0x54af8201800a8e1,0x10404a53c100c05,0xc08211228a01170a,0x16142145008a2818,0x40041042e01a0b0,0xc400861898100100,0x81228a0273706564,0xea7e5b9b751f6df] := by decide +kernel
theorem a82 : Q 656 [0x68141821a0934d,0x4d7104105802a68a,0x28a2417038424504,0x1581580a28580230,0x283304220820810,0x400020c8c2040040,0x20c8a0800006ac20,0x14dd31e00028262,0x2084313000088041,0x8f240104104890] := by decide +kernel
theorem a83 : Q 664 [0x821a04098,0x2040820008681026,0x882041000434081,0x3040810404aa4921,0x2492060490a8200,0x8408386380406db6,0x982082041030c700,0x83236db4c1040820,0xc0054f5800249f0,0x414fd39e08060920,0x5243249be085c2a7,0x8e5f181e0f2b8bff] := by decide +kernel
theorem a84 : Q 672 [0x401582010414,0xc03400082c10414c,0x340249259265248,0x1652095492420492,0x40c0921504010810,0x5249549205548240,0xec90c886345b2419,0x448db6d819b6c03d,0x806a3bb6c2ed9020,0x83b6db13b13b6c0c] := by decide +kernel
theorem a85 : Q 680 [0xabe10009820,0x26090204102d02e1,0x90415b605614060,0x514202aab822d004,0x9040003208051588,0x2004106d01c15c00,0x20b041040e01a000,0x21336182010b204,0x2a0b6d89db601824,0x10416082988680] := by decide +kernel
theorem a86 : Q 688 [0x905004,0x241ca03013157c51,0x96092c32045a0322,0xe1090415b6056028,0xa1202822d0049040,0x32080515882004,0x1040620ae2480f18,0x7581d80982cfe366,0x920861f80986af03,0xb8cfe36682896013,0x43e36607719fc6c,0xd240e42840e03c60,0x76157c04c967f1b3] := by decide +kernel
theorem a87 : Q 696 [0x2bb800,0x4809357901904180,0x1421a04098204082,0x3074dabc0b850a,0xce48a4b8d5bc1060,0xa28ae31451450450,0x450159c200410025,0xc704882041000419,0x32c1008020001b0,0xa2b104000c0008,0x41411038068027f] := by decide +kernel
theorem a88 : Q 704 [0x15dc02ec823a0091,0x7020e0418a6ce20,0x801041b44b66b76d,0xb6ca6db6c0cdb614,0x7932cabfe041168,0x2480d70000c81b1,0xa2b10562006d65,0x5fc020cac7703fd3,0x8a75dca94ae29e07,0xc76d5ebb9521dc0f,0xacdc714ebb9528a7,0x81f9476adebb9524,0xe48535f081182cc,0xec2b38577257625] := by decide +kernel
theorem a89 : Q 712 [0xb20,0x920824514536f8,0x2c160a28ae0a0502,0x8a2cb60301883060,0x309241b60301829b,0x7c160b0106d06d04,0x1b4156a492358812,0x49940c0932856504,0x560b21320829651,0x2c82c382271281dc,0x5d8945a009208000,0x64100a2b10400820,0xda0382b8ad492420,0x49240c0921594102,0x86456080d2b5249,0x1ac40924ca060499,0x42b28202b0456806,0xc820800490400180,0x411071035c40d630] := by decide +kernel
theorem a90 : Q 720 [0x404124022920,0x8a482965c1042c78,0xa05142008a492b62,0x50ac92480083b400,0xe04504124924e041,0xd010624ca4924ca4,0x49ad0652405d8108,0x904500e14515c785,0xc0a145028a011450,0x2ec08309245249c2,0x8a2b8f0b85141145,0x14116d1411680244,0x1c100008ae4100a2,0xb1040082080c415c] := by decide +kernel
theorem a91 : Q 728 [0x124924204940924,0x967c08831910d249,0x2102502492358110,0x63221a4924112120,0x60400b1000a41940,0x25c0200116419402,0x3c017080824a1451,0x41401142008aa002,0x3010400165d4904] := by decide +kernel
theorem a92 : Q 736 [0x92d3a49208909030,0x20906d2485412400,0x440248000960305,0x8030421e0b000c02,0x40004b002c080050,0x405820401000010c,0x981026081020800,0x21220024167c2100] := by decide +kernel
theorem a93 : Q 744 [0x2a4,0x2a393220058a413,0x20169c68b6c83390,0x240b40124101ac00,0x6410564314562080,0x104101882b9b6db0,0x336d807b00d415ed,0xb0bb53902083b6db,0x6c4edb0332b52490,0x812491ac18124c8a,0x8202b040ad020a49,0x242049029248d604,0x418c88612d3a4ad0,0x5d812492db888309,0x6bd215042d042041] := by decide +kernel
theorem a94 : Q 752 [0x290a20204c2783,0xb8b8e4b47c09cfdc,0x8b8f048018093018,0xc04192417484820,0x8d85050b8062c505,0x82adf82965924912,0x8259604116802482,0x190402882082b,0x410640048200440,0x1040d614c03402db,0x84aa492644092481,0x8124c8a8200815a0,0x4156a49210249206,0x490a8202b042041] := by decide +kernel
theorem a95 : Q 760 [0x10c09,0x8102608102081862,0x80186c0cc12c0,0xa20110080200005,0x106112c0290440ea,0x500b9e06182c06c1,0xa411038068027f,0x15201c7813049,0x220495c7892170c4,0x2da0410408200b84,0x241050bb02b01450,0x901590505105804c,0x11b8fd81dc68f1fb] := by decide +kernel
theorem a96 : Q 768 [0x924903024a0,0x491ac0d86210db40,0x8130408504000202,0x809820408200002,0x34080244020428a,0x18840410130408,0x1040490212532481,0x4202e130a482814,0x2814508022820a14,0x1040381580a28401] := by decide +kernel
theorem a97 : Q 776 [0x432b7c08015040,0xd70ff04900041044,0xc28a0a1459002082,0xc9224b2c814928b,0x20505a40021a0402,0x260920000419d020,0x208020001064602,0xc4901a0ee3824910,0x22830030915124c2,0x6404104106d04104,0x2430b12409822040] := by decide +kernel
theorem a98 : Q 784 [0x14580e24,0x9151249249248209,0x2082093682020208,0x9820408203200d0,0x2410160810208002,0x1a04098220810400,0x10d0204c10224104,0x40d60043357c,0xa1fe09200283012,0x48985050a28a2c92,0x24b24b2c922505a4] := by decide +kernel
theorem a99 : Q 792 [0x124904,0x48481816db6db13b,0x6c0c010d02011304,0x9000609850512488,0x820c9224b25924b,0x22505a4000504158,0x493004492048240,0x6024c06020832489,0x6592491282596041] := by decide +kernel
theorem a100 : Q 800 [0x5c212082b6,0x50145080a0e00c0,0x8089008204100601,0xdb4082081040036,0xc04939bfc886c949,0x300bae2880824924,0x9249249201241250,0x259076db6d89db60,0x6649241121206040,0x302022080480040] := by decide +kernel
theorem a101 : Q 808 [0xa0c26d145249,0x2492411491412411,0x7020c245041245d3,0xa28a28a08b68a08,0xa0c241041981408a,0x28a08a2c16d80924,0x920da08b05849249,0x248b018ec2410410,0x4104514114114514,0x506120820922e981,0x145145046010db40,0x9041020800040608,0x520881c034013f8] := by decide +kernel
theorem a102 : Q 816 [0xc,0x3608054f19608491,0x60177f6d887b6d00,0x7b6376da0c03d807,0x850f1d90900060c2,0x2580522008200c10,0x80b020802000b68,0x1008204100510924,0x1241405242008083,0x202010080200a0c0,0x4124924924924924,0x1049049b41049b41] := by decide +kernel
theorem a103 : Q 824 [0x12c9,0x2c9204fe960524b0,0x434c43db6d4eda6d,0x81db6c43db10c441,0xec924973d249240a,0x492607022ffe4434,0x45029140208befa,0x49b6db6076c90db6,0xdb2497bf00104004,0x1041408204104100,0x80000a200a08a0,0x297bd25cf4977d24,0x204bce975d240c09,0x239f41029f042041] := by decide +kernel
theorem a104 : Q 832 [0x31036d82486,0x1b6c104105500168,0x1041020802e10904,0x142e056028a10052,0x4840924924804904,0x94154e0261a3c57f,0x823b1fb030081af0,0x120830414c434030,0x3893020c1249300c,0x5122141124922ffc] := by decide +kernel
theorem a105 : Q 840 [0x244240120,0xa8520028208ab022,0x8208070a2ec2e056,0x28a1202aa08a082,0x28385141041170a2,0x8b80628b80628228,0xa28b68228ac2e082,0xed8505030198106,0x407020e8a02082ec,0x4514114360c0660,0x41901c0820e21c04,0x10583e24924aa4ca,0x4908124924903024,0x92102c020ce0b041,0x8024aa4aa494090] := by decide +kernel
theorem a106 : R 848 7 (p [0x1761090,0x41256145d85c0ac0,0x5142405641176061,0x248249385145c031,0x45c03141145145b4,0x114562f041076801,0x76c28289848b810,0x74501041b6020ed0,0x228a08b6924924e,0x410710e02082c4f,0x504158504100e05,0x6028a10155052481,0x1804c347826f1fb1,0x4763f60090400880,0x240d614c034030f8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25)))))) (A (A (A (A (s a26) (A (s a27) (s a28))) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (A (s a33) (s a34))) (A (A (s a35) (s a36)) (A (s a37) (s a38))))) (A (A (A (s a39) (A (s a40) (s a41))) (A (A (s a42) (s a43)) (A (s a44) (s a45)))) (A (A (s a46) (A (s a47) (s a48))) (A (A (s a49) (s a50)) (A (s a51) (s a52))))))) (A (A (A (A (A (s a53) (A (s a54) (s a55))) (A (s a56) (A (s a57) (s a58)))) (A (A (s a59) (A (s a60) (s a61))) (A (A (s a62) (s a63)) (A (s a64) (s a65))))) (A (A (A (s a66) (A (s a67) (s a68))) (A (A (s a69) (s a70)) (A (s a71) (s a72)))) (A (A (s a73) (A (s a74) (s a75))) (A (A (s a76) (s a77)) (A (s a78) (s a79)))))) (A (A (A (A (s a80) (A (s a81) (s a82))) (A (s a83) (A (s a84) (s a85)))) (A (A (s a86) (A (s a87) (s a88))) (A (A (s a89) (s a90)) (A (s a91) (s a92))))) (A (A (A (s a93) (A (s a94) (s a95))) (A (A (s a96) (s a97)) (A (s a98) (s a99)))) (A (A (s a100) (A (s a101) (s a102))) (A (A (s a103) (s a104)) (A (s a105) (s a106))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 855 11
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x2007f1916d00,0xdc02f8c82acb4176,0x5a09b2d81b80cb41,0x96822b80bb1c2704,0x180c41830114582c,0x4106d041b412450,0x611f0e138a0a28a2,0x8a45145144017428,0x22a2086c505115d4,0xab9145145108cb6,0x4b60301883060310,0x62db01b69009e02e,0xc45106d80c06d808,0xa2c1400f80da0836,0xda08369200f8a4d2,0x29229229229268b6,0xeacb440171491491,0x400f44525d465249,0x249249269249d492,0x75d49d4924d25dd5,0x9600740a0c0ac845,0xa0006c06d8159085,0x442091048412e7a2,0xc844209708a2bb21,0x15d4aa652a994aa6,0x41b2d06a652a9265,0x264406a492060443,0x4854101582102080,0x40088201182000,0xe80340a0c41510d4,0x1580208844420002,0xb0434326b2c000e,0x245821a2500910,0x42600a9a4930d25d] := by decide +kernel
theorem a1 : Q 8 [0xd00040,0x1a00244006204418,0x1104500210003441,0x608190000be09160,0x86824d1036091012,0x4922490504180bb2,0xd05d92020da0c341,0xf61a0c34980c07d9,0x83ec14507d15d15,0xd80fa0fa0fbe8f40,0x159a02b805d13102,0xb82b02b068024820,0xac0ac0064101ac51,0x40c820c15832480,0x480c1110608027c0,0x4047141064043621,0xb010dc88a3248210,0xd02b06882c10320,0x26056004f048b043,0x4126ea8b06c0d836,0x1a1b069221a21a0d,0x24924493d929808a,0xc06030570047848,0xa0c06021b84c0603,0xd24904927580821,0xb04361b24515d045,0x6d14115d06d1491,0x410d8a0da28368b0,0x821b149241241240,0x1f04962a6c574574,0x515d74574516115d] := by decide +kernel
theorem a2 : Q 16 [0x64de,0xda9db26f20cd3a9d,0xb6db41a9d4edb20a,0x9a043eda9c153762,0x69d2220524097005,0x828a4eb0322e1403,0x5b49041270a28a2,0x8a282282808f4ca6,0x55021d32954c82ea,0x641a994aa4caa926,0x44b426524818124c,0x8a8200815a041000,0x101020c80005f44,0x400034926010d415,0x882280003f814802,0x130400228c01bc40,0xce229003ba28c104,0xa6cb11802381280b,0xe8a28802e2000f00,0xa6817020c141a050,0x68240b0d81944500,0xa385145145145145,0x3c11419a082401,0xbc283480180484c3,0x5112486c928019c0,0x40608686400050,0x6000d24410581b01,0x5345145745761b0d] := by decide +kernel
theorem a3 : Q 24 [0x68000401,0xa0034015920c021a,0x8320004840048a30,0x228804818e2921b1,0x49345b4914914914,0xbf440b714974515,0x922815e88a4ea293,0xa92692492493a924,0xebaa2c97490d92e9,0x3aea4ea493a921b2,0x4992412021412242,0x1b00288301100a78,0x88924001e084000d,0x2b82c103200a701,0xd02b245821a01a0d,0x24410d04ea4bb036,0xd8686c924910d93,0x490480c034d4c835,0x221a0a20c1009f44,0x232400d000080340,0x6802b244021a832,0x56220d001446,0x45002100d02b068,0x82c1032026056009,0xf048b0434126ea8b,0x6c0d8361a1b2441,0xd069249224003f8,0x9160803389426c,0x6c175815908545,0x2212441099e804b8,0x49249007c12e4321] := by decide +kernel
theorem a4 : Q 32 [0x124,0x90090272403fc291,0x145c06405d10d80c,0x124261b2003dc000,0xd1058206426c0ac0,0x1de0946024dd5e67,0x103621a05648821a,0xd249249904201a0,0x560d1058206401ce,0x5600df04a304344,0xd8361a1b24410d0,0x6924ea48927b2404,0x506021b82b060ae0,0x1af0914180bb0560,0x86e130186821b868,0x21b84924ea4ba4c0,0x4360821b04364922,0x8a2824504922c245,0x4452490092613e93,0x9f49240c7249249,0x2412e122ba49200f,0x9209649288a29206,0x78a29248a293aa15,0x9245150a2882da48,0x208285480a2b028a,0x5f8a28141b4908f,0x2e52514404514514,0x5100126a28c45168,0xa28a205ba28c4511,0x2c45144017451445,0x140a0c141140a0d0,0x491410c815105104,0x514514514502bc51,0x4506d145003c5145] := by decide +kernel
theorem a5 : Q 40 [0x98,0xac260d008f824582,0x1ee0420d10882eb,0x2b02a4c28b45886,0x7a2190fa48824221,0x249244821000acd8,0xcf44f43200340a0,0xc10d049a6a2c410d,0xa60b040a9a09f8a2,0x8a24440a4a2e0158,0xa4826e20a4816404,0x500c04904514545c,0x160a28a08a812f49,0x95532a824e854125,0x5265265004248d68,0x117428210aca2d16,0x80ad0a8214500560,0x101881044d8440,0xe710080013e09260,0x10d0000000100040,0x114588044440200b,0xe0926010d0011f00,0x344260801170056,0x8a300ff100ef0881,0xbe8b458806b8802f,0x84d1460808783514,0x5112014d02c80820,0x8a4820f00ac50682,0x40b0d111445088a2,0xa2e0b05145141145] := by decide +kernel
theorem a6 : Q 48 [0x35168a0bb35000,0xabc06d82d908b4,0x3dc9104019c12e,0x3a2c740b6d14515d,0x15d90c857a994aa6,0x52a9905d4c835329,0x54924c8812491ac1,0x8124c8a8202b040a,0xd020800200046000,0x77a3020a800d1418,0x4350f6441144010,0x8001a05701821a19,0x1a3d1418202c32,0xd0692208685606c,0x57606c1a28a2ba15,0x86c340340002000c,0x6086a00034034506,0x10d41900280c00a,0x200408220a7,0xc1014700d0105623,0x228010806806815,0xc16086864029e01a,0x564a30434320d06,0x92208685606c9d60,0x6c1a493a93a8561b,0xd108148020b0434,0x32014700122c10d1,0x28a41a4882130360,0x2a692493a8561b0d] := by decide +kernel
theorem a7 : Q 56 [0x808002,0x1e8c001a28304411,0x44010800082c10d0,0xc834002b251821a2,0x500d24410d0ac0d9,0x30360322b2492750,0xac361b1d92020821,0xb82b06021b82b905,0x410dcf418082e0a,0xc98086e1a0c04370,0xd04362ba28a2bb05,0x6086c10d821b0436,0x21000340ae030434,0x3200745a28304745,0xa0d06920c10d0a8a,0xe8aec0d834514574,0x5761b0d0e8001a05,0x701821a19001a3d1,0x418202c320d06926,0x8821a1581b1436e8,0x4e06c2a6b2c322b1,0x4515da40270ac361,0xb2412403fd104280,0x80de244843600510,0x60322224903a0006,0x815c060868640068,0xf4506080b0c8341a,0x48821a1581b15d81,0xb068a28ae8561b0d,0x2030090a0a80,0xc00002b901f620c,0x886a1e80a4401040] := by decide +kernel
theorem a8 : Q 64 [0x15061d95595590,0x5dcdb4d6419f065d,0x565db416caaa824e,0xc7aa6aa6ba680ae,0xabae884000406066,0x1a19000141819868,0x64024410d0ac0d8b,0xd10d0a8a2bb0d15,0xd56a552a4b061d2a,0x952582ea54429549,0x26418124932c82fe,0x20ac201a4a8a8206,0x820d4082996596ad,0x490812f5265505dd,0x265505049246b060,0x49322a080ac102b4,0x820001304c084a0,0x54100011f2608,0x3fa0210015f1418,0x4019d025c260250,0x9240b7a48167499,0x4914124924904811,0x7242499060400000,0x4001000009f44402,0x230401dc19008680,0xaf8068158124103,0x2026056003208680,0x68341741b0360d86,0x86c9104340208224] := by decide +kernel
theorem a9 : Q 72 [0x48a0804,0x9149151151048a29,0x22922ba49209b920,0x920924812e4821b2,0x41a493a920c04927,0x5242a49249249249,0x2482e822822ba0da,0x2822822ba0da8a22,0xba0da28368a08ae8,0x368ae920db920920,0x920d7821b15d15d1,0x5d15d15d14574574,0x574574420006880c,0x343300000ac50602,0xc3300069221a1582,0x6c58686e06c0ae8,0x545161b0d108001a,0x566f2e030436906,0x9c3200340ac50608,0x68641a0d24410d0a,0xc0d8aec0d8345145,0x742b0d86e01ec034,0x1834fb00e9db6db6,0xdb6803db6db41b6c,0x1915ec81915a994a,0xdb2a6524bd102492,0xaa1065a016902ce9,0x94aa85905d968353,0x29025e8a087a08f5,0x20af53299541753,0x20d4ca5524994c88,0x12491ac18124c8a8,0x202b040ad020a25a,0x4aa652a994950284,0x816f4ca059d4a912,0x284954aaa0939206,0x7a541a954aa55527,0x54a8352a0906a249] := by decide +kernel
theorem a10 : Q 80 [0x492,0x4aa641815403495a,0x9060c16a41a4954c,0x88830aa01a552a2a,0xaaa41a0da0daa95,0x6ab52a4b071d2a95,0x2582ea544295495a,0x9060c0924aa65906,0xfc41584034aa5454,0x10341b41a9504110,0x806815812410d0c8,0x340ac006410d0c83,0x41b0370370360d86,0x86c9104342a08208,0x6c2b0d86a25a4a92,0xd9699492a9957962,0x4bd4ca4954c8302,0x4aaa043a552aa82e,0xa541a954aa55504f,0xc94103410d8352a0,0x8200108000400340,0x3020c8001a00ac50,0x6010d41900280c00,0xa004205308005701,0x821a19000141821a,0x1900d24410d0ac16,0x6c0645628a2ba15,0x86c357a994caa043,0xa6532a82ea641a99,0x4aa4932991024923,0x5830249915040560,0x815a04100084001d,0x10b4000562886a0,0x34015c80db1064,0x43506400a0300280] := by decide +kernel
theorem a11 : Q 88 [0x1a10f4104,0x364e76c8e0740486,0x362a086c10415126,0x4924075e43641043,0x6680bac103410410,0xd45182c81d000101,0x8037002c00050602,0xf50ce202220820b0,0x2e014514502b15b,0x2c0ac1a01a24820a,0xc1ac560bf8098158,0x340ae06e5b036057,0x561b00190415894,0x5104158641041b43,0x30570572d92d80c0,0x6d88306036c41c82,0xdb01b620c180db10,0x64820db210603ec4,0x18368ae8b05760ac,0x1b41b41b41b532cb,0x2d3295492651ad9e,0x58812f53299541cf,0x4ca65505d4c83532,0x9265420c09329915,0x40560da05699041,0x13168841b3d96cf,0x41b0df4006410157,0x12834482b8198686,0x4560df9220868541,0x410d8561b0d905b,0x6036c418301b620c,0x5041b620c180db10,0x608a086e0ac18830,0x437056086c5d4582,0xeb0d06d06d06d06d] := by decide +kernel
theorem a12 : Q 96 [0x24404924,0x544207451e511423,0x85c0124a3ac88a24,0x928928ea4c445059,0x30d44505c10410d9,0x399a0d88c1410d10,0x410524990d90d820,0x86c1017273208262,0x21a208203fe49305,0x10800082c10d0c9a,0xfb807bc0048b006,0x7100910426086854,0xd079c9261a4ba004,0x10077c0e40032c00,0x14162008c10d4112,0x8a7524906d200840,0xb50f3a40b490a0a0,0x1b0d2491410a2814,0x2a8515dd087a2821,0xb36c4e98863620e8,0x20820828a2c921b2,0x1b20361000141868,0x661a000050602c87,0x861900910d0ac10,0x586856015d15d145] := by decide +kernel
theorem a13 : Q 104 [0x506201b000020,0x3100d88681960904,0x82954ca5532954c,0x82ecb41a99411fa6,0x52a994aa641b2d06,0xa65248181242a080,0x210208740000a0c0,0x1b1c3000a0c058c4,0x3388088821a01df8,0x2c00b86854514574,0x57423f9595595597,0x6d35908dc22f5597,0x6d05b2aaa103aa6a,0xa6ba6aaeba072004,0x1008dc0c40451102,0x1f08046080f7a005,0x6041541228800b0,0x104022f01102044e,0x4350640c465820c,0xa085443a00020300,0x6e0058087c002821,0x9c4044410416005c,0x105058a2c0582d96,0x1041501f600e4,0xcb0442171008107,0xa0a8010550415249] := by decide +kernel
theorem a14 : Q 112 [0x18,0x62000804ee072362,0x6c46c8cc0014162,0x101682a11821a82,0x25100000080c42d1,0x214023f005196000,0x137c80fb10f5064,0x2410208e400e8ba8,0x31d188571000099e,0x36c168097c1612b,0x804882420970581d,0x8e8258a28ae8ae80,0x4410540032c0040,0x93e0310f443500,0x91d0428a07200144,0x21a83200410640c,0xb048204100080c40,0x36202d0640010419,0x65805221056810,0x640a086c9a0d88d0,0x4020820a28b21b21,0xabd49241b062b524,0x9081941b5ca48188,0x86c3489410042041] := by decide +kernel
theorem a15 : Q 120 [0x1c9,0x3c82450517514514,0x5145145145111114,0x9442af88a288a48a,0xa0c40360720,0x203100d886a0c8,0x1960904082397400,0x50600d8e1800506,0x2c6219c40444102,0x87013bc16005c742,0xa28a2ba2ba063862,0x2830080b41903,0x9c3100080c021a83,0x206db4c10408200e,0x5de4620002830405,0x864161538e186e3c,0x6231169040735188,0x8882053e028f82c,0x10d0a8a28ae8aec0,0x5c364e608202e081,0x4fc9cc9114602eb8,0x2090434410297820,0xa8a32405c86c80b0,0x208051e07200cb0,0x50588023043520,0x8945435a82050f04,0x5c9cc49206098c1,0xd820813f924c164] := by decide +kernel
theorem a16 : Q 128 [0x9ec16d0c3c30780c,0xb4196cb6030180c0,0x6d96920830191064,0x3045160a28208208,0x3682954ca5532954,0xc82ecb41a99417fa,0x652a994aa641765a,0xd4ca49030248541,0x420410bfe56556,0x5565db4d642f705b,0xacbb682d9555d436,0x6aaeba6aaeba48a0,0x9212217ba20a28a2,0x8a28a2885ae88442,0xc7428288ae822828,0xa32a2122880bbc2e,0x71490b7c5245245b,0x49149175442d7149,0x149751d514519752,0x49249249575249d4,0x9249349249d5d659,0x24eaeb2c9d490167,0x800082c10d0ceacb,0x163800946012ea0,0x124c049304342ba8,0x57e4930d86eacb05,0xd749045045741b45,0x74114145114115d5,0x45541b450452490a,0xdc10d9209208ae8a,0xe8a28a28ae8ae8ae,0x8b89e7080922a215,0xba28f28ec8a3a262,0xa348471470451475,0x88924a22a28a3a93,0x54603ae88a0b449] := by decide +kernel
theorem a17 : Q 136 [0xe5de4,0x6200028304058641,0x61538e426c523116,0x9040735188088820,0x6ae3582c11d0a8a2,0x8ae8aec05c379279,0x5014454435f4623c,0xa4854aa28a28a313,0x4499a888924c4450,0x59288a0b44505a28,0xa24922828bb0221a,0xba29145115228a30,0x2219ba22928eb022,0x48a8ba48a8c84eb0,0x505c9ca82069f040,0x5c9ca49220c13070,0x436082068e4a3249,0x178638008067e07,0x236206c76c8cc001,0x41620101682a0230,0x40cdd044a200208a,0x8a08b01b45040b0,0xa042ff141045808a,0x28b01b4580fa2c07,0xd80da17784084082,0x9145d4115d05d17,0x5041b5d1432f1410,0xc9c506d141b410c7,0xc16cb149242e7049,0x490b3c9258a2ba2,0x8a2c22ba28ae8ae8,0xb08a08a2824842aa,0x2822e070a480b7c2,0x14104362820fa282,0x5350218b8a10a28] := by decide +kernel
theorem a18 : Q 144 [0x186384410,0x546d86c46c769800,0x800a0b0086a0a8a2,0x800bae9208a08aa8,0x368ae822828a2282,0x282c164506d14114,0x9243870552412410,0xd8aaba1bf8ae8a28,0xa2ba2baee279d002,0x48a8870e8a3ced85,0xd48d8e4744d1d014,0x8928ea1124944588,0x8a0b2606ce48baa2,0x4a3a928924824505,0x1751c8a2eb08a22e,0x4422110ddd144525,0x1d4981b38a8ba8a2,0x48a48a8ba3177918,0x800406086864161b,0xf8e46231188b4820,0x39a8c40444103770,0xac16005c342a28a2,0xba2bb0170d18bbc8,0x80c10d0c82c36,0xf1c8005040706219,0xc40444103670ac16,0x5c342a28a2ba2b,0xb0170d05d7490450,0x4506d14145114115,0xd04062820da03149,0x2435f0490490d3c9,0xcfc515d14515d15,0x5145745745340c70,0xc400050601016832,0x738620010180475,0x646db6982081040] := by decide +kernel
theorem a19 : Q 152 [0x26654aa6417,0x65a0d4ca0f3d2552,0x550812491ac18124,0xc8a8202b040ad020,0xa49249249109077e,0x920ebd1092a92a92,0x54504245108041e3,0xa4924aa640a120ef,0xd24954c9228492aa,0x92824aa5550e9c12,0xd43525d06a54925,0x76e924aa4990284,0x994ca0ebd256864a,0x2125550e9d12aea1,0xcfa06a4aaa894112,0x4844920bae9208a0,0x8a0da2822ba0b28a,0x22822ba08a08ae83,0x68a4921cb8248248,0x71e086c515d14515,0xd15515d7713ce809,0x22a21cbc479db0ba,0x9451d91d13111261,0xa8c2494454450592,0x88a0b449251d49d0,0x87a082071f273b6d,0x81d310c4c1c10d82,0x24992436405924c,0x2828ba8e451888b,0x91811805251d5144,0x9151749149868b1d] := by decide +kernel
theorem a20 : Q 160 [0x1fb80283001c,0xe0020c8d86c76980,0x52082b40820255d4,0x92a994aa1410924e,0xd0d50d3228212552,0xa92a4a085745741a,0x950e8a0d428a0738,0x82a073860311b1,0xda60020a8003ef81,0x4160101d74152490,0x30c700105407d8c3,0x60660282c4010408,0x2001ce0020a81b10,0x39c063919800fbc2,0x21f3c103df400415,0x2510000105460004,0x62c00451824082a0,0x501249225a41e7a4,0x10924810924aa4c,0xa499101f46403490,0x20840249dd56aad1,0x41746a9244b41e7a,0x41eb806d0ad41e3a,0x25a41db928215d15,0xd10a2587450ea145] := by decide +kernel
theorem a21 : Q 168 [0x740,0x40608686416223,0x8e40188a0c188671,0x11104342b05821a,0x1514515d15d80b86,0xc821fa820ae435a9,0x4b6491205098c02,0x82e0832481d7400,0x2d1418000e8c4506,0xce20122086810b,0xdd103e0b00a2c745,0x763b0d031c310008,0xc0202d0640e70c4,0x2030086a0c81b6,0xd304102080397791,0x8800406080b0c82c,0x2a70ef387b1c6231,0x1690407351880888,0x2086e2582c10d0a8,0xa28ae8aec05c3647,0x77e411d82086f248,0x882410d821b0588,0xc92486c820fe18e0,0x1010bc0e46c40,0xe46c46c76d300111,0x9c402083e82a022,0x2010d415082a4920,0xc5de400c0004178,0xc10d1682c40f1c8,0xc402f17d8c45a410,0x1cd4620222038820,0x7fe1582c10d0a82d,0x9628a2ba2bb0170d] := by decide +kernel
theorem a22 : Q 176 [0x8bf8620010180405,0xa0ce18e0004191b6,0xda60a04082003610,0x158a0c10d0c801,0xd02830474320d048,0x821a158e8a153451,0x63a2bb863800020a,0x80fb1b1039c363b6,0x9800580888ae2010,0x44f415000415082a,0x4920490410d9a030,0xd20044821b1182c,0x921b21b863800404,0x15186c46c76da600,0x2020b0086a0a8428,0xa02549692553290a,0x855248169948504,0x201a552a9128215d,0x15d02854d145770c,0x70010540e70d88d8,0xedb4c10415020b00,0x86a0ac0892400004,0x1518075889601144,0x4350544082a88140] := by decide +kernel
theorem a23 : Q 184 [0x9,0x20823b348274c11a,0x4120304d49160024,0x3c86c824bc8986eb,0x6de98692490042a8,0x60b123d36de9869,0x86986b54c3169040,0x69248a0243aa502d,0x142aa914500b548,0xae8ae8a1bbc80008,0xc343300e40a1815,0x5061a83800444342,0xb04161a1580b02ba,0x2ba28b0161505d74,0x9045541b45045741,0x14145115d0591411,0x41b4504911fc1545,0x2490490453457458,0x6114515d1713ce04,0x248a888fe8a3ce1,0x752363b64744d1c8,0x828928ea11445829,0x3046f24505c24944,0x9475251249048a0a,0x2ea39108a22e4444,0x4982378a8bb20a4a,0x3aa248a48a3175dd,0xf000101821a19744,0x77000c4504070067,0x100910411bc2a28b,0x4342a28a2ba2bb1,0xd86c8233e80c820a,0xf421e92082b9b607,0x61b110404192415c] := by decide +kernel
theorem a24 : Q 192 [0x186,0x20000202778000ac,0x6c46c8ccb0011139,0xc4001220082a1101,0x435c8209bf24e624,0x88284c640209ae4a,0x3248210001058203,0x4099e2b0094600ce,0x2012688213040a9a,0x263924c34986c904,0xbfd01820af421e92,0x96cdb611b370741,0x20c120ae498638,0x6200101804350670,0xc701020c8db6d305,0x2041004308005a2,0x831d0cc000740a0c,0x347b0004896e21a0,0x4af8058618e81458,0xe8755123f421e920,0x825bc9ce9887b238,0x4e98384821b20304,0xd518253a24a30486,0xc930c70000404af0,0x391b1039c363b698,0x8894e201049f41,0x5011082a10549240] := by decide +kernel
theorem a25 : Q 200 [0x1c800202a3818808,0xa3004608267a0050,0x6041509144018620,0x2029f800b08c10d0,0x311b2330085440c3,0x1000405370390362,0x3646602008c10d08,0x944018bbc8c40020,0x30434320b14bc723,0x1188c45a4105cd46,0x20222082738560b0,0x4342a28a2ba282e0,0x2e1ba10e08208293,0xcd361602ebd01218,0xd88820104028a28b,0x2436405c86e18800,0x2028f81b103901f7,0xb233000b088a2f04,0x143d00020a928818,0x9e49048a0e889fe8,0xa3ca3b045dafc11c,0x1a39111144984cd5,0x188930d45127421c,0x8209ef27336441c0,0x8d8c42084a32486c] := by decide +kernel
theorem a26 : Q 208 [0x4820b0f0415f,0xe4044131820aef04,0x15be131190572082,0x1b3405d601034120,0x821a8a28c1641581,0xc81b101126600015,0x202b380057440098,0x2421124818620081,0x546c40c461b0330,0x406010d4055f00,0x2081040039000a0b,0x10618e010646db69,0x82081040492157d2,0x65255244921244b4,0x92a9329240909249,0x240b282428380310,0x1c300371e0228c,0x14162008c104d,0xf09144044b25a155,0xd32854f492248485,0x47e1ae1a14fd2451,0x93a95445377452f,0x41b0293a552147d1,0x13fd013dd0442451] := by decide +kernel
theorem a27 : Q 216 [0x6470020a8031f81a,0x2c00c6e022317800,0x20aa20102410d820,0xc4f2022098886c16,0x23248000020a8c00,0x1160004518223008,0x68240430fa492a99,0x4aa640a12185d255,0x3285c74c92284954,0xaa552a4a089d4974,0x1a951a93a8352a49,0x2060f000109823a1,0xe19181c5ff02fb8c,0x40451908b80ce202,0x220451811466a88b,0x1f0577868bde2f3b,0x2ab2ab3a8bbe6b22,0xeb8b9ec8b8ecea2d,0xf8b6ecaaaeaa9aae,0xba9aaebac820b5f0,0x4169e204211e5f82,0x6b04167d186c9241,0x65c9048a0a2ea28a,0x21145145108c4452,0x51163e228a30d245] := by decide +kernel
theorem a28 : Q 224 [0x241a9e4104,0x5c834fc91144412,0x82082dbc460d2f0,0x59243401a3c04106,0x401a1c0033f8088c,0xee04350646116410,0x64020064019bc618,0x8080cce022200311,0xb233041908800008,0x2a301b18b01020ac,0x46010d4150280000,0x20a80308b04465f,0x1000105412012d5f,0xc6bbc9151195d1c8,0xa211797d11704644,0x49251d5124945cf7,0x88a2327933525194,0x92400100d8034580,0x8022105490409041,0xd98183623010410,0xd88c26482b90d90d] := by decide +kernel
theorem a29 : Q 232 [0x38f800084c006f,0xf0efb808a33e600c,0xceefb80888223043,0x42a3038bfe8a305a,0xf45d82c3c3471795,0x955955976d3591c3,0xc66775976d05b2aa,0xa32b86cd55d74d55,0xd7400004070f0318,0x81ac044400228c01,0x175c22001c1c000,0x4260806ff011460d,0x3e0338808a300941,0xd765c4608061717d,0xc5cf4518163a301e,0xf800dee0041d0008,0x80024080b8f01446,0xef880dce82a05000,0x1b7c00106401b5c2,0x22010d419180462c,0x1064020130914145,0xd47228a22e444445,0x251d5124588a28ca,0x48a091b3c0d8e28d,0x7e48311b51035b84,0x40d5e1108cd60651,0x4514514514514411,0x5116fd144146d141] := by decide +kernel
theorem a30 : Q 240 [0xe7e0084c021a83,0x2000106461161204,0x1900810910476680,0x11a08209ac16090d,0x1591104a239b804,0xc2498e87c26d1490,0xc26d27124838114,0x9177c91411419028,0x21b30300d0410436,0x23059243643401cb,0xc000224886a0c808,0x20c8d12c10640204,0x10d881084797e08e,0x87c1072782c46490,0x84c000004260,0x10d0220106402025,0x532954ca55321d96,0x8353287174ca5532,0x954c8765a0d4ca49,0x302485410042041] := by decide +kernel
theorem a31 : Q 248 [0x12732083efc107,0xd7939922288304c4,0x436045188c920e47,0xcfe46200109820f8,0xe191efc7b703d7f3,0xc8c43ec628a6d189,0xc845c620222083d3,0x8544d7131d146083,0xcf8551451d510abe,0x52f0d000020b009,0xa038b8c06c78b00,0x1e5e1288f1f101,0xe1d064202f780400,0x3838c40dee09146b,0xf835380ae20003bf,0xc147778076f03b38,0xebe3ab8048821304,0x840c3e3078bce493,0x2cf25d90c8401d3,0xc008880435064008,0x32044020c8040000,0x810546003cbf160d,0x5f8000e8f1180435,0x5420a8140000444,0x832345820c80,0x400004151808b001,0x56230086a0a8140] := by decide +kernel
theorem a32 : Q 256 [0x49cc9c3,0x9222883046e3c413,0x7e0820f7e8a30592,0x41c8e3e000893001,0xfbc3bee0228cf980,0x3f3bbee0222088c1,0xd0a8fbe3dba28c0,0xd3d176050f0d031c,0x3100080c0202d064,0xe70c4002030086a,0xc81b6d304102081,0x2732083ffc9cc911,0x44182371e21b0410,0x7d745182c920e5de,0x462001018202c320,0xb0a9c721b8f148c4,0x5a4101cd46202220,0x83fb813be0b04742,0xa28a2ba2bb0170d9,0x399041fbe488a20c,0x13110d10170083d7,0xa28c92000b186202,0x3f38088804075c0,0xc46c8cc106421510,0xe70000415039c0,0x6236203ec6c76980,0x20aa22c02083e8,0x2b11804350549240] := by decide +kernel
theorem a33 : Q 264 [0x12a4b4a92c82f4,0xca55240c097ac904,0xe994920604955481,0xf4a82aba40ba5522,0x5035d20108104363,0x1779188004060868,0x64164138e4623118,0x8b482039a8c43388,0x8884b1063f0ac16,0x868545145058aec,0x5c3462ef2310008,0xc10d0c82c81f1c8,0xc462311690407351,0x88088820c6e1582c,0x10d0a8a28ae8aec0,0x5c3462ef23100080,0xc10d0c82c8171c8c,0x4623116904073518,0x8088820c5e1582c1,0xd0a8a282c574576,0x2e1a31779188004,0x6086864164078e4,0x6231188b482039a8,0xc433880888203ae1,0x582c10d0a8a28ae8,0xaec05c364e648892,0xc131828107ff108,0x712182083e7924c,0x164924821b344411,0x6821b04107c788c,0x1649243640580000,0x893001c800084c02,0x1a832044020c8040] := by decide +kernel
theorem a34 : Q 272 [0x6c2000,0x48b0434320857001,0x22c11d0427804806,0xba61304342a49303,0x8f25d939904215e4,0x45106022629080b1,0xd10445192407be6,0x843d0411d936d819,0x41041602c516490,0xd001630c404084f0,0x1600444021a0638,0x64519820c848a206,0x18e000415039c352,0x362363b698001055,0x1160108474158105,0x49240d0872082107,0xf34c48a0e8090e08,0x20805145164930c7,0xc4002030090a0a8,0xd88d88db6d300040,0x6010d41508204100,0x3b8f2311c8c46231,0x1536080e6a310008,0xc12104b74837009,0x104191c12e0b0484,0x12c5145745763b21] := by decide +kernel
theorem a35 : Q 280 [0x3cbbc820321f,0xc114114114114160,0xda0b21dd1e514d8b,0x4820317504062d20,0xfa03898a8a20a20a,0x2327a3a8a0b14514,0x5745745058a282c5,0x7457416cb15dc31c,0x810546c46018db,0x6d3000406010d403,0x60208104044b25a0,0xda652481812f55a9,0x240c093a950ea552,0x25cf754200840821,0xd000101821a19059,0xde06200a080e6a0,0x338808b9ee2080eb,0x8560b04342a28a2b,0xa2bb1d86c9ce9112,0x41d310c6c60a2010,0xd0a090c104149264,0x921921d087a086cd,0xb6c0e9886202e082,0x10cf0414516490d9,0x85fc31c3100080c,0x21a833863800106,0x46db698208104090,0x87049c39b6c0e9a9,0x11b8f0a0827bc104,0x149264902879083f] := by decide +kernel
theorem a36 : Q 288 [0xa48a4924e,0x29228a4ea2827582,0xda48a2921fc8a892,0x47c524524504bb05,0xb49148ef04149002,0x8a0506de49e49174,0x6028a3c3476c8e7f,0xfc5d4845b8f47008,0xa2889ff222492892,0x886be4c445059303,0x4f44505a24921fcc,0xa4920e29229247f8,0xa491ee2da48a891c,0xe8922922919e4ba8,0x916e88a4924b9eea,0x9249225b9249a491,0x3e4924872e4921c7,0x92443ba43bf24f24,0x8448ef448e745144,0x23134422457a2880,0x1105a28eb1145188,0xc0b5d188a302c745,0x1449237c5235f088,0x828919e8844118e8,0xa28ea1189a391051,0x1a28e4510eafa22,0xa2883ea2883ea228,0xb00117e02045b8,0xb00220c026a011,0x5e0045180212848a,0x206279c08048a724,0x54489f451e70ba91,0xb1473ef64744d1c8,0x8451251d51444a71,0x60a4c225c915d909,0x251d51251d49449c,0x4f3888f141245448,0x87451e76c8ec8e89,0x8ba945172dd14892,0x8ea8a22a24928a24,0x928ea4928ea88a0b] := by decide +kernel
theorem a37 : Q 296 [0x614971bf,0x64760d5f928a3112,0x49472487f12e18e0,0x8810247c6c46d86,0xc760e6000a882c20,0x49fc0428205be888,0xf265039c88b8571b,0xf6028a0804937c04,0x51170179db01611,0x4e28a08079c8a22e,0x28ae37ed8314504,0x5041079c31051058,0x8a0c04180b80db,0x81e70228a28301b5,0xbf7db698862e6bbc,0x504104106d041074,0x26197da6c4922c16,0xa493892f4603ce1,0x1279d80a0e28201] := by decide +kernel
theorem a38 : Q 304 [0x189e7028,0x1c1301245449ff45,0x1e7239f791c9b474,0x4c5d4a28e0d1c884,0x4224a3ac46224928,0xea8a24a3a928ca8a,0x2282c947544505a2,0x48c49f7e46209ef0,0x13cf09df821a192,0x75c9cf04e3f3c8c4,0x137f8bec628a6d1c,0x1c758c404441065f,0xa8a2f2c46086854,0x3e70e7d1449b7475,0x465810bc37421e90,0x410d939d310f6c0e,0x9a91b1820821a208,0x21a88a493248107c,0x86e1880004150362,0x30d1608935e20002,0xa8415249024e648,0x2134f0405c9cc91f,0x711441826304143e,0x80b8207bf040fbd,0x145116490624cfbb,0xbe000099784c10d0,0xc931e4c3825fc620,0x97718a28c7580ce2,0x222080eb8543ff6,0x5c4608685479f0e9,0xd1451d5176041f0d,0xc2024921fc91be28,0x4b7a30967445242,0xef04024a3ce44944,0x5248d7151d41245f,0xa3812be2c255c524,0x3d1253c024926590,0x9249249242e72612,0x2ba4c0b3c915d249] := by decide +kernel
theorem a39 : Q 312 [0xa4,0xfc0148e00419c31c,0x51f8419036207,0x3b698140e4f3c109,0x9741064514003100,0x38636203bde06e,0x1eda60893ae20109,0xa7415002028f8415,0x249012a4b4aa652a,0x926491424517a651,0x43e9141e89142255,0x27fc9cf4a8352a95,0x54941024224900a3,0x700040a2f0001418,0x506041508204,0x1000058c31c020c8,0x44a27100820f818e,0x31d919820c84191,0x51000e40010287c0,0x1880fb08a300449c,0x78212fe804150807,0x5e8a200050be0020,0x507803101f636982,0x24dfc1097740041b,0x67890549240c31c0,0x105407d8d881ce,0x1b1d919a0109af41,0x50020a8415449440] := by decide +kernel
theorem a40 : Q 320 [0x7,0x400040600dc34320,0xb299c720014180b1,0x88671011104342b0,0x580170d0a8a28ae8,0xaee18e1880040601,0xd419c31c004191b,0x6da60140810404a9,0x2d2492a991410924,0x92abd141092aa928,0x2028350345741a95,0x1454ea4924aa6402,0x12652a1a4ad0c504,0x2495552a95250495,0x4a8141a85745741a,0x9514500a371b1039,0xc0142e1126600015,0x20a8249f710084cf,0xa04b00204b08076e,0x4920618e004082a3,0x6236236db4c0000a,0x4780c021a82a1040,0x8200052fe1881416,0x2010168338638008,0x3236db4c10408206,0x18e00028fe041518,0x6c40d8eda6009ef0,0x800814ae10545140] := by decide +kernel
theorem a41 : Q 328 [0x153ee95,0x2e006001018202c5,0xa0b2a3c44c3ac620,0x162ea080e6a00602,0x220834b8d9c058b0,0x43402c5145058aec,0x5c770c70c400203,0x1010d419c31c3100,0x80c43d10d4191b6,0x174c10408200c5de,0x4620010180370d0c,0x82c2a71c8c462311,0x7504073518808882,0xd1e1582c10d0a8a,0x28a0b15d80b86a65,0x9095d32aa4903022,0x1a6552a1d329954a,0x774c82cba537a652,0x481819c521504010,0x806083863800020a,0x81c8d881c8d8ec8e,0x980444020d0e82a0,0x222010d415091240,0x18bbc8c400203043,0x4320b2a1c7231148,0xc45d4101cd462022,0x20853f8560b04742,0xa28a282c57602e1a,0x3177918800406086,0x8641653b8e462311,0x88b482039a8c4044,0x41067f0ac16005c3,0x42a28a2ba2bb0170,0xd18bbc8c40020304,0x34320b29bc723114,0x8c45a4101cd46202,0x220833b8560b0474,0x2a28a2ba2bb0170d] := by decide +kernel
theorem a42 : Q 336 [0x15eee95de0060010,0x18202c5a0b2b9c3e,0xc60c620162d2080e,0x6a0060224638820d,0x5e258282e005c340,0x2c51457457602e3b,0x24808a0cc090c4c4,0x110ac79248d9b820,0x8a0b044c70243101,0x626d26185854f8b3,0x6d24856f822ba0c7,0x4121c76158fac88c,0x602439882353c04,0x90603acc419a9248,0x243275d4a9727524,0x1d4121824321e843,0x91410ab79a6c283a,0x820856bc10580b1,0x4592434000014110,0xacf021a8320158e0,0x20300855ba0c85,0x8208022d0563ba00,0x2830abf10ab70c8,0x2abc0028219c4044,0x411d0553c1608e85,0x45163a2ba0b2a3e4,0x8208557c44182630,0x11a7c4848a0898c0,0x486202c482088c89,0xa28c810fc930c400,0xe80102a9c0058d88,0x18e1b23300888040,0x75d0540415089440] := by decide +kernel
theorem a43 : Q 344 [0x618e0020a,0x800b1b1031db6466,0x1110080eba0aa21,0x542251030c70018,0x480c021a85b863,0x800c002407d80435,0x646d85d30410208,0x317790030008086,0xe0868b4161538e46,0x231148ba82039a8c,0x40444106cf0ac160,0x868058a28a0b15d8,0xb86e07100e22822,0x822c06d141160368,0x3b1c082bdf0b8117,0x60f405b37166218b,0x310e6237c6c70410,0x41049771e41c4577,0x52bbc1c45d41c457,0x7514b1f1412c5c50,0x6d141b41b4062924,0x91ae09209235f922,0x8ae8a28a2ba28ae8,0xae8ae8a2cb6d65cb,0x6d160301883060b6,0x961e583cb41b5d2b,0x9e320bb194510603,0x6b20c045148cf82c,0x41b4104106dc31c,0x102c3c0e406b1,0xc0e40c1ec8e98044,0x4020d6e84a0220c0,0x26a82a1224803177,0x900300080c10d168,0x2cb071c8c18a400c,0x5d4101cd400c0441,0x8215fe25145823a1,0xd14514162bb0171d] := by decide +kernel
theorem a44 : Q 352 [0x42d5dd2d3e00,0xe404106030105cb4,0x165a3c7dcc18b482,0x304070160eb0068,0xc0603011bbe7ec10,0x58a28a2ba2ba0820,0x86c105820b05d4c3,0x75d174c349248021,0x540305967e9d174c,0x35aa61a61a618b48,0x2034924501b9d528,0x16851402d52050aa,0xa45745770c70c400,0x406010d419c31c3,0x10000597c06010d4,0x19186c0cc1040820,0xc5de46200059bc0,0x6086864161538e46,0x235188b4820b9a8c,0x40444106df0ac160,0x80b0a8a28ae8a0b8,0xb868059780593e0,0x81ac0039c0206b00,0xc105636930520099,0x6654cda9246b0604,0x954c82ea641a9949,0x3343060490a82008,0x408207380082a06c,0x40e46c46da608c10,0x6d7400a2010d4150,0x8924005d74904504,0x574115d06d141451,0x14106d6450452490,0x4574954904514534,0x574514574515d15d] := by decide +kernel
theorem a45 : Q 360 [0x9399041ffe080b,0x939922288304c443,0x608207de8a305924,0x38f800084c10d0c,0x8fee5bf8133c6202,0x28c7580ce2022208,0x8c10d0a8f4e1d3a2,0x8cd51761b0d18620,0x205bb84608267e08,0xa3320c848a200006,0x18818c160883b860,0x31db1003f7c0e01c,0x5986b0d849160452,0xd5e2cc34050002db,0xc620b6782bb03a1d,0xa40285c623144410,0x6f7135266a26a358,0x43275d4b4f9a8d71,0x745c6ba92493a932,0x1fbe1880040601,0xd419031c0041903,0xd8ed300a4105681,0x404eba927527532,0x28212499a18a0849,0x141e9545af92820e,0x8a1d40d15d74b470,0xea7552cfc5170c70,0x205af80fb1b101,0xac7db6d300888040,0x75d0540415089240] := by decide +kernel
theorem a46 : Q 368 [0x22201066,0xfc3100203f38188d,0x899820c8429200c5,0xde43a0005d7c0608,0x682e9c161538e462,0x35188a9b04173518,0x8088820cde1582c1,0x16151451416282e,0x2e1a012201071f0,0x3100916600a407e7,0x82a10a280932924,0x90a4849174e93291,0x2d24902424854124,0x100e06202220107,0xff0203f011460080,0xa7e1228808b9f2e5,0xc75744b552491242,0x4ea6512e3d5a0b87,0x4ca2dde037491442,0x491410442451c4f3,0xa0248a8971e8a29b,0xdb6451898ba908e0,0xd1c1108928eb2224,0x928928ea8c1499aa,0x22ba893a10e41042,0xe1e421e9b2208d8c,0x751b110410d8208,0x2928c8113c90d90d] := by decide +kernel
theorem a47 : Q 376 [0x186200,0x8102efc6c09d3001,0xbd78083ec43d4,0x55f085140039c31,0x144021a832063,0x80419036da608204,0x101248bcf492a932,0x9224849729248bbf,0x4994812124111de1,0x20604072000203f0,0x1146008c107ef400,0xa0c080ace122880b,0x995178e9177e9949,0x124245bbc06e9228,0x82abd2450fa2473a,0x42ba4aa5517510d,0x8752a11091440e70,0x20a80fb1b1180c,0x76d3002880435054,0x410541040c31000,0x4056703903623646,0x6000a0b100460868,0x44a2061881880040,0x6010d40ba7c31001,0x60000bb780c021a8,0x3230d81982081040] := by decide +kernel
theorem a48 : Q 384 [0x4c,0x980efeba55320b2e,0x97fe9906a6532aa6,0x5548181249030248,0x54100420414aba92,0x6551410924ea4ea6,0x45042492a9525040,0x5083a2ba0d4a8a2a,0x64bf776fd2a9905d,0x9683532990f3d2a9,0x32a8302492358302,0x49915042d040ad02,0x82eba4822820dac,0x8a0a288a08ae822b,0xa0da282292491fe0,0x9247b821b2411457,0x4574554514515d15,0xd15596facb16d2fb,0xcbe78c82acb41365,0xb2db4580c06d6418,0x4920c0620c1808a2,0xc16020820836820d,0x2f7c42001410c80c,0x506157e2156e1,0x9009104342b05815,0x8685451457457533,0xeb2d2a994aa64176,0x5a9955248181901a,0x49030221a42a0802,0x1020818808930000,0xa90151c13041c1d,0x2830204b089240] := by decide +kernel
theorem a49 : Q 392 [0x50,0x600001418000018e,0xf203ec43d0820410,0x72311a8745d4176,0x6a3100031be036c1,0x68319c1615380488,0x20e3e09705823a1d,0x14515d15d8ec840e,0x40100e1803860371,0xfb6d30245c04054f,0x18bf018041ffd0,0x155c2249000e4002,0x82c40062001b6d30,0x4102080018ae00a0,0xc007200030d8ed30,0xa412d4082049cc0,0xa4db680fcf40791b,0x1820104028a28b24,0x36405c86a305d2a9,0xd41e782ecb417be9,0x55ca25a75320bb2d,0x563a65177e8c4f4,0xea311d930fc3b0c3,0x7b4c2f055ba309d9,0x307d2243d0401081,0x52a60ba65549524,0x510a45e3a45dfa1f,0x9d2245092549241d,0x4aa552aa981e08f,0x724360d4a8242249] := by decide +kernel
theorem a50 : Q 400 [0x9525a4,0xaa4a8a0885248bbf,0x5ea4282124a9248f,0xa092a9554c8f0e82,0x1b06a540a10a2a65,0x92dfd3299301dfd7,0x4ca55320ba9906a6,0x532aa65549030249,0x2060490a82008408,0x29525a492a282124,0x927532282124954a,0x928202840d15d06a,0x5451532cca994c97,0xeeedfa652a990ecb,0x41a994caa9549955,0x302492358302499,0x15042d040ad02088,0x6100014166000014,0x18e8b6000911d0ac,0x1058685601458e85,0x65acb2e5b2df5971,0x916d321cc7f8c82a,0xcb41365b2db4580c,0x6d66030924180c4,0x1830114582c04104,0x106d041b08840028,0x3000c0005060855b,0x864024410d0ac160,0x868545163a2ba996,0x4a674ca67d65a652,0xa994aa641765a995,0x5248181901a49206,0x443485410042041] := by decide +kernel
theorem a51 : Q 408 [0x2,0xc0062be188101804,0x750640c400061b1d,0xa6014825a8104090,0x87149b6c0e80f236,0x3041041051459243,0x6434000014180037,0xc400203001b6d32,0xc10401001b08000a,0xc00002830067100,0x9104342b05821a15,0x145868aec361a8c1,0x74932aa5532a96fe,0x92a0510a45e7a4aa,0x652245092549249d,0x4aa552aa992e352,0x4360d4a824224905,0xef81080203032038,0x6864d299c0005061,0x59e21a1900910434,0x2b05815868545145,0x7457524818124ca4,0x9081249030249246,0xb0220c64434cb2cb,0x4aa652a9905d4c83,0x5329955248181249,0x302485410042041] := by decide +kernel
theorem a52 : Q 416 [0x30c700104,0x15039c362363b6d3,0x44041502030086a,0xa84492007462001,0x1821a190594ce39,0x622d20c1886710,0x11104342b05821a1,0x514515d15d80b86e,0x1880004150391b10,0x3623646600510080,0xb41508c10d411288,0x62001018048503,0x19c6005066000059,0x7c80fb10f5064208,0x1040039c00001620,0x4150390062063b6d,0x3024bc041500194f,0x1804075d0157c22,0x49024e740a080b82,0x1b26db405d7a0243,0x1b1820104028a28b,0x2436405c86818810,0x386002f6da6002,0x193f0180435015,0x5c2145000058039c,0x3100510080b41903,0x1000db6982081040] := by decide +kernel
theorem a53 : Q 424 [0x3a310001,0x41821a1905b2c018,0x814101cd40671011,0x104743c2b05821a1,0x514515d15d80b86c,0xd212283a621898c8,0x850405886c10410,0x414516492190caf9,0xa621cdb6074c43d2,0x504484760865b88,0x926492438638074,0x10540e46c46db6,0x9801440202d05504,0x102081863800020a,0x8c03ac6c70d8ed30,0x282c0202d05641,0xd428a049ce90405,0xa821b26c4e8090c1,0xd04104028a28b248,0x286657f20420080c,0x34326854f000c000,0x5061a43843001221,0xa15820b0d0ac02ba,0x2ba28b0d868c5de4,0x62001018a881905b,0x2c6231188c610c1f,0x407139a8f71759c3,0x388088820e5e20b0,0x40a8a28ae8b0170d] := by decide +kernel
theorem a54 : Q 432 [0x30c700020a8,0xc362363b6d300020,0x148f01804350560,0x428a06843d041043,0x66db607405d63630,0x4008820828a2c920,0x2e43402d9c0c4080,0xc023a8079e300391,0x419801120c80a410,0xd4082000667e0204,0x15186c461b1da600,0xa3f010010331e410,0xd428a0618e000415,0x391b11b6da60051,0x80b41501040820,0x2a1bb0cfa4924aa6,0x5d0a9c02c849240d,0x54554109206a5494,0x10352a0508574574,0x1a95145c4f385040,0x248a8990e8a3ca39,0xac7451e42383db23,0xa268e15144144145,0x11cdc946508a20c0,0x518e87a28ca49289,0x28861e4a24820377,0x9040628228228228,0x22ba0da0b31fd1e5,0x1c18b4820316907d,0x1c4c5d41018a8a2,0xa20a265fa328a28,0xa28ae8ae8a0b1457,0x4161838ae8a0b15d] := by decide +kernel
theorem a55 : Q 440 [0xc31005,0x100c00419db45820,0x8020074620010182,0x1a190596fe062310,0x282039a80ce20222,0x80eb8560b04342a,0x28b1d15d86c340e7,0xc40144023a82a30,0x283301120c84102,0x81863800020a81c,0x8d881cedb6980444,0x219de82a020a844,0x920235bbca492a99,0x542a749500849256,0x86a86850424aa552,0x2504954a8ae8ae83,0x52a0508514080c11,0x670c70010676c36,0x3a621c5986b01244,0x805b3801d00040b,0xf700005938a0c000,0xb2f901f621ea0c,0x80a4125408200c4b,0x67e4620ccf035101,0x82064c5776fc6231,0x188339f1e610c133,0x7c07138eb066be2e,0xb3867100a4f24dc4,0x1073f104bf1608ce,0x2087e1514515d164] := by decide +kernel
theorem a56 : Q 448 [0x30c70,0x20415d861b101cb,0xfda60100a4804350,0x341c1040c31c0001,0x546c46c461b11b1,0xda602030086a0a80,0x1406010d41504100,0x62687f2310009208,0x6864c9f323c62311,0xc8c4101c21c72fc6,0x204904342a88820e,0x8e150410436086e0,0x49f0d495492a9209,0x2495492428212492,0x341c4080e4000160,0x4080aae062000283,0xa0c00041020,0x809933ff94954c8a,0xae153a4f1ba46638,0x80cb749555729206,0x4954aa552a0bb03,0x60cf74aa452b928e,0x49fa0802102081c8,0x1d00206038000a0,0xc0000283020c8410,0x2081a10f410410d9,0xb6d81d310c6c4410,0x410414516490d90d] := by decide +kernel
theorem a57 : Q 456 [0x1,0xa8e39024824a0d3f,0x1c8c41e6162f0adf,0x18834dc48697c068,0xf8311cc7730fc95f,0x1041dfc2a0820864,0xe0cb026786cb65a2,0xdb0180c06d883179,0x6905d9682ec4d82,0x4830d2f0620e186f,0xe985e08a2c147771,0x7504106d06d06d06,0xd9a4245074808421,0x56f04104349e082c,0x74516490caf56a61,0xa490305a806b94c3,0x4eab41765a92468f,0x88834613fa60fa42,0xa03b7aa4022d5683,0x68368e5de4000506,0x1c30dc78a4622d2,0x80e6a310111041f,0xfc0acf05823a1514,0x515d15d80b8698cf,0xccaab2ab2eda6b22,0xa38fceeb2eda0b65,0x55494f0d9aabae9a,0xabae818e00041500,0x62072002f6da608c,0x1074f400a2010d41,0x5089240186c40c40,0x2459800002c0345c,0x18905400800687c0,0x6012140cff085140] := by decide +kernel
theorem a58 : Q 464 [0x40dc843b,0x7984306030180db1,0x7e985f3d84347d8,0xc0603ec4193c8a0,0x30407006082e10c1,0x249848f1e4ba0820,0xda0fa0fa0da924c3,0x492110572309d659,0x648189248d570243,0x910d65a441b49876,0xf2986924206510fd,0x307d7a9869240c1e,0xa21ae530d30d30c1,0x5c21a48a03c3a01,0x804328060fa0da06,0x2000283001ce1880,0x406010d036da608,0x20410132aa553295,0x4c82ecb41a994c98,0xcfca652a994aa643,0xb2d06a6524818124,0x2a080210208c0122,0xcc00069b831205df,0x801000d4f80821b8,0x806d033fc2145000,0xe70c40244020e3e8,0x2a07380e4b1f9800,0x4a40c4f082a1065f,0x280016ce03a04060,0x11d403cf1802dbc0,0xe450660044832005,0x18049500f5c1040] := by decide +kernel
theorem a59 : Q 472 [0x1050041,0x4550604188314a6,0x2b60e8c4c56e7c50,0x98adcf8bb3492060,0x4924c8883080690a,0x8200854820bbcc2b,0x38477084dd19c32a,0x492089090302c0a6,0x3903b06b3809a233,0x12800b1862000818,0x9e07386202220101,0xd7419039c36c1cc1,0x642165000031024,0x804350311c008606,0x4c0410d5f881aae8,0x1ac2900001630c70,0x419003f7c3102,0x30086a0c8c06236,0x3819800a030092a0,0xc820800b3703131b,0xf9188345c4904158,0x3598ee61f8339c62,0x4904941ac723104,0x71b378d9b8c496f,0x1041e5c320820da0,0xcb026f82b9242183,0x180c80da2186f24,0x809c0c070228221a,0xbe08908883245924] := by decide +kernel
theorem a60 : Q 480 [0x840004160868641,0xb0e002458202c320,0x124c10d549260868,0x549249d69869a6bf,0x920914117228bac2,0x28929145135bc228,0xa28a211359d14451,0x458e8a8ba8a22a2e,0x8a2a2e8a0008380d,0xb01ae03580288201,0x4582014574510560,0x37f32d8ec3613d79,0xd8cc37282502494,0xb2820480ddf94d1,0x1da2eb44268f288c,0xd194101bbc822822,0x8228228229a0da8f,0x288a08a0fa031410,0x18aeaa2a28828828,0x9aee0aa28a28a29a,0x2ba282c515d058aa,0x8a0b15d56a492102,0x492060490a8202b0,0x4204134a60b899a3,0xb3426eb60e6ecc50,0x50205428208990a2,0x820506d149e51599,0x25b2516496c91993,0x28a1044a15941624,0x90486afca68f289a,0xde884d11da233465] := by decide +kernel
theorem a61 : Q 488 [0x4924925921,0x50490b020531c82d,0x8369c22c9198955a,0x9248409248180069,0x216040821020ba53,0x5f26cfaadd09ba3,0x376556a492102492,0x60490aca08022b0,0x806082694c16fb34,0x7669b2eeaecd9402,0x814504140502822,0x82a93ca2b324b64a,0x2c94993232466008,0x854202498539cc71,0xc09a293923833041,0x40140a6410455302,0xc14a62aed1898a5,0xb14262a4c5944410,0xb5429ce62ae04d11,0x9c91c361d26524ad,0x490b0248540a60d8,0xf18305b013446625] := by decide +kernel
theorem a62 : Q 496 [0x10c0,0x3ac44100ab011822,0x28886a0a8812228a,0x2a124484995b418,0x2981d8758e404d1,0x198945a009208000,0x64100a20820ac104,0x190365305c4c363b,0x75b070d84c37b30e,0x800080c10d0c8e40,0x188a0c0ce30d3580,0x88821a1582c05886,0x85451457416cb0ac,0x582e1a920932b64,0x531c85581d809,0xa233128a0c808248,0x208a2c160b212534,0x7924b64a4c945932,0x324672d80c060301,0x84920c060310608a,0x2c16020820ba5305,0xf26d7b88ee84dd91,0xba33249805045c8a,0x31125228a2e34622,0xab08a28c028a8a22,0x8a8ba28a2a2e8b0d] := by decide +kernel
theorem a63 : Q 504 [0x1d000101821,0xa19000141821a430,0x9104342b0362c10,0xd0d8a28aed2cb0ac,0x34d375d265248249,0x302c0a61f60dcf0,0x3b01304662549241,0x2449b8e1240a6390,0x5b0e30027a2e3f89,0x52a9329235804246,0xe3a4ca1490921504,0x508515d34a622bf,0x2696cd45ea933650,0x3a050608e8b4000,0xd80db02b210a8841,0x22090825cf458097,0xc87d14515d04b90,0xc2bd4ca65536fd32,0x99541753219352a9,0x248409248181242a,0x80ac10810400020,0x408046086dba00d,0x2830086a0ac4044,0x5002102900416086,0x8641b6e00245821a,0x251482440d884c10,0xd0a92493a8561a15] := by decide +kernel
theorem a64 : Q 512 [0x49c0e29348a,0x48a48a48a49a2da8,0x9bfe29229229bee8,0x8a482c537bc92752,0x49a4924975526924,0x9249349d49d4924d,0x25524d25d0000014,0x408206b424ae08c,0xf0de783b04671ae7,0x8139ec9ec0410602,0x1b90560390504180,0xc15821b84c06030d,0x437051410d8a2bb,0x10436086c36924a,0xa49240a492358110,0x63221812b022f837,0x7c0ec04c11986b9c,0x4204205220310603,0x203000141821a3d0,0x9104342b0362c10,0xd0a8a28ae8561b0d,0x92082680c1148883,0x471c04112086c44,0x516490d90d8ec901,0x4180c060ae41410,0x6030564304360326,0x30186821b828a08,0x6c515da597010d82,0x1b0436086d5a9248,0x409248181242a080,0xac108104d2982df6,0x68ecd09bad8b9bfb] := by decide +kernel
theorem a65 : Q 520 [0x1,0x5391ed55955938fc,0xdb4d64e3765538be,0xd76d05daaaba9c4e,0xa9aa9aebb7e6aaeb,0xa48245045c884512,0x52289c1e11451451,0x888b1d1517641454,0x4545d145164041b4,0x18830620c1883160,0x30180c1451457458,0xa0e02083682efcc,0xb63bd4e1f7426e8c,0xdd94101ba70f8228,0x228228228229a0da,0x8a228203141b4062,0x822bb48a49209209,0x270b82a8be8a28a2,0x9a2ba2ba28aeba2a,0xa2ba2ba2d0049040,0x32080510410560,0x820c81b2982df61b,0x1dbad8b86c261bfd,0x8a0a062145041162,0x1450402052794566,0x496c9381c9459233,0x26516280942b3042,0x490235fe5347944e,0xf44dff442688cd1,0x941040041060a202,0xc14a62b62e8c4c5,0x725c537dc5098bfb] := by decide +kernel
theorem a66 : Q 528 [0x1b6db6c4e,0xdb033229a6dbd3b9,0xe8e774f5fa6b9d17,0xb5c00e8141823a43,0x399c2a0006c06d81,0x5908540261104841,0x2e0a69b3d121f451,0x4575372184e47908,0x39bc0120ae06c415,0x86c1a01a24820ac0,0xc820358a2b1040,0xc82083680e0ac567,0x1fc000080104397d,0x89caf04393d002,0x830086a0a8104470,0x71b80e800015c06,0x8001418210c3201,0x268820560a1b7606,0xc2b0361914515da6,0x1a69c5f062e9cce0,0x2030434320e5f0,0x3102d20c00222086,0x8560b01621a19145,0x15d06d80b8688403,0x4002b82c100395c0,0x34128c1032041036,0x15849a6c0d88686c,0x92752690ac34d389,0xe0840a40105821a1,0x9072780091608686,0x45209d4410981b10,0xd0a92493a8561b0d] := by decide +kernel
theorem a67 : Q 536 [0x249241224e97081,0x40a61af703b1d308,0xb45762518ba75b80,0x3abe030434320b,0x3a9c35ee002f102d,0x20c019c4044e8f10,0x43a7c2b058608685,0x41628a29a2bb0170,0xd000081d2f054008,0x4839fc90a14e731c,0x71168a4e1caf2549,0x2a9249324848e974,0x854482983a3c74c1,0x6c3f2e8a4c4a9241,0x24818120531c83a1,0xc0ec04c119895249,0x2091273f8408298e,0x416c36fe1168aec4,0xa95499491ac02123,0x9fd2650a48490a82,0x28428ae9a53129f,0x934b66a2f5499b2e,0xdb6c0cdb601ec035,0x107b6c2ed4e40820,0xbadb792d664b773c,0x96f5f92dae775ed7] := by decide +kernel
theorem a68 : Q 544 [0x4f64f6020821b80,0xc82b01c82820c3b3,0xc18086e121b80c34,0x180c145161a086e1,0xa086c36086c11081,0x81488430600c80c,0x5060868640244,0x10d0ac1606c4342a,0x28a2ba1586c36482,0x9a413a60c5222e3,0x8236fe0c06406014,0x5801cef21b21b247,0x6480820c06030572,0xa0833d4d8301740,0x6486e030d0603051,0x45a61a086e1a086e,0x1a086c3676f8292b,0x5030249264441854,0xa42aa8200b21020b,0xa75bc3117c3133c2,0x8b7625f8625748ed,0x74924994a05103b3,0xc4ac1d5e1b3703b8,0xbb12a49248509030,0x20531c81d83b1c04,0xc9198955a9248409,0x248181242b282008,0xac2018209a5305be,0xcd1d9a75fbabb365] := by decide +kernel
theorem a69 : Q 552 [0x12412428481810e4,0x14c0ec1e1e02648c,0xc4a9248224240c08,0x14c720760f070134,0x46625001e1e0200f,0x70340803bdc044e,0xef021dfe11104091,0x410124818124932,0x220c201a42a08021,0x20bbcc2b3847708,0x4dd19c32a4920890,0x903020531c81d83b,0xdc04d11989524818,0x124932220c201a42,0xa08021020daef30a,0xce11dc21374670ca,0x9248224240c08905,0x31c81d83bbc04d11,0x989400000501103b,0x5e208292b825fc3b,0x9e0ec1723e1cdf25] := by decide +kernel
theorem a70 : Q 560 [0x840004060868,0x6400050608690c02,0x4410da60b04342a2,0x8a2bb4b2c2b0d352,0x4825890014c721cc,0x705b0053a2e3f895,0x2a9549235882b088,0x69240c092150a500,0x4204135660be4d1d,0x9a13058ccd952481,0x812492a220c2a521,0x5040108105de6159,0xc23b8426e8ce1952,0x490448481810298e,0x40ec1e4e02688cc4,0xa317791880040608,0x68641678f8e46231,0x188a9b04073518c3,0x4d6022212c4075c2,0xb05821a1514515d1,0x5d80b86a49030249,0x2644418403485400,0x68021020bbcc2b38,0x477084dd19c328c5,0xde46200101821a19,0x59e2e39188c4622,0xa6c101cd46202221,0x2c418fc2b05821a1,0x514514162bb0170d] := by decide +kernel
theorem a71 : Q 568 [0x12a9248409248,0x181242a080210209,0xa53219f93476684d,0xd199b2c920824c43,0x60d8c52230480c1,0x444926436486c86,0x8162c014b6415427,0x33c715702648ce48,0xe0ed249044848181,0x298e40ec1e5e026,0x88cc4b248010a021,0xb911441513608879,0x7882228c1439203d,0xf06180616224d812,0x982eeb821344660c,0x8c1e411dc8209391,0xa0d8c41404362082,0xa4ea44921a02a95,0x49242049240c0921,0x5040108104d2982f,0x93476684dd199bb3] := by decide +kernel
theorem a72 : Q 576 [0x4cbacb4ca3,0xf1d249004240bd50,0x2d565a64505ea016,0x69f7e9947dba4854,0x4248514214508514,0x93ebc52436292afa,0xcb16d24524524544,0xfa7151058ac92292,0x2a4d114975d24924,0x92492436693a9a7c,0xf92e921b249d4927,0x5244200020b0d0cc,0x34320f9700122c3e,0x3c330161e9700926,0x1a15868549261a15,0x868549d49d493497,0x493e1c5255629229,0x229268ae922a27bf,0x8a48a48a9344f771,0x4168a2492493aea4,0xeba92493a9249a4e,0xa4924eba93a92a9e,0xde7b3aacaac9a7af,0x9ac9eae7a782cf47,0x5ea79f9e6ef4baa,0xaeba9aaeba9aaeba,0x8740004060868640,0xc4014101cd4434d6,0x23088203ae1582c,0x10d0a8a28ae8aec3,0x61a000801a040402,0x2c0460811208028,0x30904106614516d0,0x4514504929a3c92a,0xb251648cc991925b] := by decide +kernel
theorem a73 : Q 584 [0x8e45362a80b57e2,0x9228a36249156249,0x84924931424d1612,0x68a4ba8a4497b0b8,0x6d5f8a282454850,0x4854550924926024,0x5849a292492d7fb5,0xde48a09441451451,0x95228a3914514512,0x492512526492892e,0xa1417822884113d5,0xd1403d00725affa5,0xaef44fff4496afc9,0x6afc945145149a27,0xefa289f9e89f6e8a,0x28a293a514515513,0xedd149a28a28a27d,0x3a2934517abd2689,0xf2e7bf9e9e893891,0x40288b051512493b,0xab1349209349249,0x24ff7249275049a4,0x93a921024f471451,0x75145c2820c1493f,0xbc51493f9c524514,0x9951440288a2e050,0xa28228a28a28a29e,0x7e0938916028a27e,0xfa22a146c4922ac4,0x93114492513f5e28,0x89f1e2c4416893a9,0x2ab1412454513f3f,0x228e4da28a28928a,0xa2a22a24928a2892,0x2a2934513ddc5449] := by decide +kernel
theorem a74 : Q 592 [0x145c,0x8a6c924924544508,0xc305b500f4982b13,0x48a48a2a0ce48a2a,0xbe48a282c1268a2,0x82f6056049210255,0x49401c524524549,0x92292e8a7e3a29b2,0x4925057245413d11,0x50474611503f2492,0x494dd24924baa929,0xb2492498493ebc94,0x9924c24b2613e1cf,0x6f25d14940dc5245,0x245245049750ac8a,0x2e1090415b02b014,0x5080a7b38288a492,0x8846115aff149445,0x956249d892454492,0x4ea4924a05e49209,0x34516dc0924204aa,0x4a04e29229229228,0xa4ba48a488d77820,0xad81580a28405641,0x270a48d48289228a,0x2a249d8558124924,0x920934927524204a,0xa2a03e2e26917134,0x8a48a09360b69389,0xa452443ffc104142,0xec0ac280c5028ac5,0x14202b20a228a4a0,0x2e29229228a49a2e,0x140309041045c0a1,0x411451451453d7c1] := by decide +kernel
theorem a75 : Q 600 [0x122922922a248,0xa4922a229249249a,0x4924924924930924,0x9285b924a12e4a24,0xe149a5108c229229,0x2ab94524927124a0,0x2e09345271209249,0x24d249250af24942,0x3c9433c5149405c5,0x2452452451493491,0x49a4924582dad778,0x20822e050a08a28a,0x28a2a10e0924a2d7,0x7b57e4a28a28a17e,0x8a28ca8a24a28927,0xf7a249a8a28a28a2,0x8a28ca8a28a14e8a,0x283fa228a28a08a0,0x8a28a4a18e48a4ca,0x8a28a288a28ac514,0x5145145427c51507,0x7145275145558251,0x24fef14914944549,0xa22a2882d1450bf2,0x514513aa28a28a21,0x14514422837a24a1,0x6e2928578a48a48a,0x48a4ba2da8a14e29,0x22a22922a13e882c,0x505924924924eb49,0x2eaa4ea493a924ba,0x4ea4ea493aea6bf9,0x3aea4a12e2928478,0xa48a48a49a2a10e4,0x8a8a0fe2922922a0,0xee4ea8a0de8a2492,0x4eba92493a9249a4,0xea4924ea493aeacb] := by decide +kernel
theorem a76 : Q 608 [0xa29249249,0x38916d2492496afc,0xa68f28b8d16e9d16,0xb5d119a285382083,0x20822a1ee292a1,0x20c045298b1a7a31,0x315baf15ba715ad7,0x1509f82db0143bc9,0x16d0410498293106,0x49248a4924924b5a,0xe53450e745cb745b,0xaf45ba745ad74467,0x2130180c06202820,0x88830444182220e4,0x635f07905ad725c,0xe705ba705ad70466,0x2820c05d80c41922,0x8310df0620c18830,0x45160b01b4104106,0xd05de5ad759b75ee,0x73badd3bad6bba33,0x260229208b011451,0x41160ac180c14524,0xa643ff24b9ce4b5a,0xe4b74e4b5ae48cc5,0x1603092492490603,0x1260ac925aff29a,0x3ca2e73a286ba2dd,0x3a2d6ba233083010,0x60110400a0c44189,0x682498210c404111,0x72d29db193fb137,0xc5dce7b5ba7b5eff] := by decide +kernel
theorem a77 : Q 616 [0xa0c750a0c428a0,0x822a145155040200,0xa4f28acc92d9288b,0x92063923326544dc,0xa85640140a2b42a,0x24e9204135802a25,0xe2cac8a7e452d8ae,0x678a3316516224e8,0x904a241249cfe009,0x294d1e5171a2887a,0x205ba302fa328b01,0x250428a2b200a2c2,0x4a68bec92d92e4f9,0x288f923325b67041,0x10208a2b060a200,0x4414a62b62e8c4c5,0x725c5441c502bc5f,0xd9288b8a4d22922b,0x99e48a48a49a2da8,0xa21e292e4f8a48a8,0x83a2292e8a87f93a,0x924924924ba4aa4d,0x21b249249d752752,0x4934956924d25d14,0x208248a08208a2e,0x145045149e515992,0xdd7928b25ad72466,0x4a16e48a4cc28287,0x78a2e145b4514514,0x929911fc92d6b92d,0xd392d6b9233250af] := by decide +kernel
theorem a78 : Q 624 [0x4921422402,0x98455c115e1edf01,0x34607f102ba49044,0x80414c721ee71d30,0x8b44662501187002,0x8bf808bb8011460,0x11435084a122880,0x116f000109821a19,0x459d15f08abf2004,0x5368c00169b01146,0x8685514f451821a,0x1545144d45d88a3c,0x340c4c2613092497,0xa1ca68c75e884d11,0x9a27efa323479150,0x84820a485640a281,0x41b4929a31324b64,0x84c95d927eb9328a,0x14249051208a9214,0xa482c8241b4994a,0x68bad12da2134513,0xf44668ca4880922a,0x28f288a05c4a0092,0x64449251251d4988,0x8a0b251d5100b451] := by decide +kernel
theorem a79 : Q 632 [0x20,0xa00a05322a808310,0x6294c55da31314b6,0x284c5498b28aedba,0x25204804b57e5347,0x945c68a2d119a285,0xfa32928d3c467c91,0x51465d1479c8a3a9,0x2e4512494754622,0x49289289a4c45143,0x9d14416892932921,0x6049039214230e16,0x63060b602648cc4a,0x92a92160492154c1,0x16f045f85982d809,0x8a3312a4ca490b02,0x48905308bb8c1855,0x809a23312a552490,0x8124903024858102,0x84082694c17c9aa,0xb3426e8ccd940402,0x820802198539d38,0x5b8134467247118f] := by decide +kernel
theorem a80 : Q 640 [0x20,0xa008a8ef8aa020c4,0x18a5315768c4c571,0x8a1315262ca81650,0x28022a3be854a020,0x83106294c55da313,0x14b62a3ae2a4c595,0x239e93292008491b,0x7490a48490405158,0x40314543dcd29918,0xefb34b66a38e863a,0x4cd9451003814281,0x4114164929a31324,0xb6484c9499323257,0x69246fd248db8480,0x2090530bb1130e30,0x1345262549128779,0x4d1a7c1ca1319aae,0x50542640edba35ed,0xefa33f832d84c672,0x8a84241050a85028,0xa0506d24a68f24b8,0xc945923324fef265] := by decide +kernel
theorem a81 : Q 648 [0x96afdd6,0xf6afdaef01145147,0x54514422fd7a2114,0x89d146228a311890,0xfa31146058e8a288,0xaa424104215322c1,0x60a0da494d17d925,0xb2576484c93fdc99,0x458a120a045410a2,0x8a08ac0a0db05149,0x29a2fb24b64a42e4,0x84c9199329220248,0xa88b851413890092,0x6121b849288f9249,0x24924ea4c2457492,0x75242a492907922a,0x408848a0824a4050,0x28a28a28a0da494d,0x17d925b252072576,0x49fce4ca0a053228,0x28280831062aec57,0x61c9898a5b14262a,0x4c59504923fe8fbc,0xd8faec8df94b613,0x49ca0a05239e2a15,0x1bf060a91ef479e0,0x20c418abb148d795,0x66296c5098a93165] := by decide +kernel
theorem a82 : Q 656 [0x2ea7824d3a82,0x2d208b4822820da0,0x36bfc5141141b450,0x45741f4524904904,0x574956914514514d,0x15d15d1453455453,0x4574540150548514,0x582b24a68f248cc9,0x2d928b25264ca4b5,0x7eeb7c6bbc915147,0x228847a689291442,0x28a28a3222492892,0x8ea4c451435c99a9,0x28ba49292497c949,0x5c94d8ff32b8c263,0x3403e5250a8dfa14,0x9492782923829215,0x50280293ccab325c,0x6484c91992803932,0xa47e924112748de5,0x7cb8f96333ffe549,0x2080a090531c8198,0x7ebc04d149895249,0x448481810298e42,0x45e1227013446625] := by decide +kernel
theorem a83 : Q 664 [0x2211849d,0x117246e28a28251,0x2402490ac2437092,0x512f2492492490ac,0x24574915d261a492,0x2a04184820820c6f,0x7f94a1cb61319a19,0xf28a8184820922a1,0x4114514506d24a68,0xf24a4fe4a2c91992,0x80b932a24a30ec4e,0xa4117357e28a8d79,0x2892092495491492,0x4924924924574924,0xd249914560208208,0x8092940444181107,0x16f7c1e4149dcb6,0x3b042608cc194506,0x284824a04114582c,0x428b0414929a3c92,0x5b2526f251648cc9,0x965b0180c0603092,0x4180c41830114582,0xc04104106d05d298,0x2f9499d56e84dd19,0xbb2c505b5280c100,0x20804080ba9e0f20,0xca496c1098233065] := by decide +kernel
theorem a84 : Q 672 [0x110a,0x2da90a2831060188,0x3491d1e714514114,0x1045145252af255f,0x926524b6484c9199,0x32820a00a0c19360,0x6207648116517926,0x514b62bf1e28cc54,0x11c550949242b205,0x524a68f24b8c90,0x9923325037265c48,0x808a4929e88a2817,0x4924eb21249249,0x24c24574986922ba,0x4922a8a0a9004524,0xa68f248cc92d928b,0x2502f26514144820,0xa92be52a72d84c66,0x813ca2c501241408,0xa90a282010292534,0x7924b64a53e4a2c9,0x199328a923f05020,0x84a5c1089bc95926,0xe94796c2633407e5] := by decide +kernel
theorem a85 : Q 680 [0x110cb2,0x2614e731cc7806ba,0x2e3fc91c2da49041,0x20531c87c7c258e1,0x2bf44661f0710800,0x82c1032004afc12,0x2c10d049a206c434,0x36fdf92208686c92,0x4912022a15901211,0x25f47fe248100c41,0x8b2b14264b7f2296,0xc5198a8338b2820a,0x80105214982c0410,0x620c56b7c519a3c8,0xa5b14262a0be2ca8,0x1660a08a28b1022d,0xa9022c8831220d25,0x747dc104115bdf15,0x2b7259f914b6284c,0x5198b2a401493d1e,0xf890ac8201052140,0xb10df24264aff24c,0xa496c9199282b932,0x820a428322060320,0x208310628cc5e499,0x452d8a131504f165] := by decide +kernel
theorem a86 : Q 688 [0x4f3d022a78e9,0x20114115916022a,0x73e0a6ce0822a77e,0x2b7be4eff2296c54,0x58a9778b2a492492,0x24244a0921450890,0x531c82d84edc22d1,0x49895275e932924e,0x9c273e124e1d124a,0x6be134f491248409,0x892531f94a64e3f,0x29cbb8c14f45a5ce,0x9396549c7a4ca48d,0x60109270e8524248,0x54101456100c5153,0x1734a64dfbecd2d9,0xa9bfa5be9335b674,0x2b2814ddd36f4d9c,0x94ca25328944929a,0xf9248a492492987c,0xa53453574706896d,0x145a293465000402,0x69e1608224121347,0x8538eb85b88b4527,0x247133f153370454,0xcbc11414c9c50450,0x494c7c1153170490,0x452530f145145145,0x15d14515ad729936,0xedb7eadd7ea8bd5a,0xd7d52d7253071494,0xbfc52454bdc9a454,0xbbc91493457514b9,0xc5252df149d5149a,0x22a328a0b2492752,0x6924927525526927,0x524924d275275275,0xd52d7275d52cf275] := by decide +kernel
theorem a87 : Q 696 [0xa943742924a249,0x24944824904924ca,0x5347945c68a2d15d,0xa29ffa328a814092,0x2a245480a28a0514,0x524a68bec92d92a1,0x792f1f929fb92db3,0xa05940a4014ca053,0x2854940410620c52,0x98abb4626296c545,0x8a9316542b281509,0xc52532894ca24566,0x1289249245249265,0x29a2a0fa38344b68,0xa2d15da3292a0b8a,0x4d22922a81e4d22a,0x80e48a49a2da8a7f,0xe2929fb8a4ea2a4d,0x1151058a0b249275,0x26924925d2552692,0x7524924d27527527,0x524d549d754fbc97,0x5275e9271e850424,0xaa49902ba100d215,0x4050851533727df,0x98567096e145a60e,0x938654aa48d6ca7b,0xe01641a932932854,0xddc2499028405085,0x1532f34a64f7f26b,0x6be6a2d2ff711cd6,0xd7d27ce91ad08126,0x5235b29efa10249d,0x3a0536f08141020a,0x64e2b4f5c572b279,0xf91596d2f7498ae5] := by decide +kernel
theorem a88 : Q 704 [0x6c832908538eb83b,0x81314672471f6012,0x9a7cc3210a70b71f,0x6f807fa2e3fc91ce,0x40000403ec01c858,0x208a67e201145741,0x5002089d4a012652,0x492489091cfe9265,0xa2849120a61f614,0x4f05b0073a29312a,0x4924912024890531,0xc82d8718037d1498,0x945145041050a810,0x2822a150140a28a2,0x8a0da4f28acc92d9,0x28b25764a82e4caa,0x23a500a856540a1b,0x829427052008208a,0xa1f8b2b281f914b6,0x2aec5503c5949408,0xa9e3a408041520a0,0x8a0822aec56b7c9e,0x452d8a8b15407165] := by decide +kernel
theorem a89 : Q 712 [0x49251dc509,0x2072153af090e42c,0xc16c38c023e4b8fe,0x2549d5f492493282,0x50dd3a70149f12b1,0xc82d885fd76e3f89,0x52080c0a6390f8f8,0x521c292e88cc3e0e,0x1010415845397,0x82291e0290e11460,0x828fe8a2024928e,0xe4a481c854e3c243,0x285c2cc393e0b61,0x46f24661b6749477,0x4920894e1c243029,0x87d8727c38c28ce8,0x8cc36ce146f00034,0x4160819005614670,0x48b04348649aa17a,0x6fe206c434364882,0x1a0d24926910d82a,0x40820a2491451532,0x854ca145660a8504,0x514524a68bec9517,0xc92d9208392bb265] := by decide +kernel
theorem a90 : Q 720 [0x9248224e,0x7f090298e416c38c,0x13e8b8fe25c3100,0x80d88c340822a2,0x78804107c0082a10,0x5492404920604921,0x9248181028dc2cc2,0x95e07602608cc4a9,0x2a9246b1056110d2,0x48181242a0802102,0x9ab305decd1d9a1,0x3058ccd940058010,0x1043400050600820,0x410062a57dec0004,0x60868640c40c450,0x63ac434d60222080,0xeb8560b04342a28a,0x2ba2bb1d86a55249,0x1ac0212652650a48,0x490a82028428a694,0xca27e4d2d9a8bd52,0x66ca000004001840,0x8229db8804529c04,0xb1d1100810549240] := by decide +kernel
theorem a91 : Q 728 [0x24aa49,0x5492481812490302,0x12b052f8537c0ec0,0x4c1198952a92a921,0x2492060490a8200,0x840826cad4d7bd9a,0x3b3426e8ccd95249,0x24a63a493abe2a49,0xb9288e9f3812b05,0x278533c393e0b6f1,0xf8cc36ce95492400,0x492500490010a829,0xd29948fc9a13347,0x61b199b2a531d242,0x492650302159653,0xdf410042041354bf,0x28fdde735ef735b5,0xf7608f35b5f10806,0xc201b0a97e20b006,0x4d0056149f048b04,0x34126a87e9eb881b,0x10d0692208683492,0x49120aa020831122,0x8228b6a428a2b304,0x4524a68f24a96e4,0x96c94592bb265164,0x40c0491411454f1e,0xb10a494d1e492d9,0x2dbf9209b9233265] := by decide +kernel
theorem a92 : Q 736 [0x10,0xc06c6040258e8c12,0x86a88c021a82a28,0xa0034012410000c8,0x201441040410640d,0x94c17c86c76e8cc3,0x6130dfec42000203,0x434320002830434,0x8601a6922086d305,0x81b10d0d8a28aed2,0xcb0ac34d539e1a1d,0x101821a193596,0x56062050600ce20,0x1220868560b04342,0xa28b0d15d86c3400,0x50608e854000d80,0x86e0564215021849,0x10486982cf4487d1,0x4515d04b90c857a9,0x94caa043a65505d4,0xc83532954924c881,0x2490302499150401,0x2b408200080820a,0xd0095fa304051c00,0x68a0c021a8330445,0x1d000101821a19,0x2b031028300069a,0x48821a1982c0d886,0x8645145745761b0d] := by decide +kernel
theorem a93 : Q 744 [0x9240c,0x18a4926444184034,0x8541004204177985,0x6708ee109ba33865,0x4920604924c88830,0x80690a8200854820,0xbbcc2b38477084dd,0x19c32a4903062924,0x991106100d215040,0x108105de6159c23b,0x8426e8ce19525920,0x890903020531c81d,0x853fc04d11989524,0x904484818160531c,0x81d853dc04d11989,0x5249044848181029,0x8e40ec29de02688c,0xc4a029fe020803cb,0xc00a7b808a9de043,0x4610208c11040820,0x840840a440600c8,0xc00050608686403,0x49104342b0581b10,0xd0a8a28ae8561b0d] := by decide +kernel
theorem a94 : Q 752 [0x1c,0x8002031011462020,0x4608a8ba0050620a,0x886a0a848e541d00,0x2c0080444021a0,0x62b041042e01a026,0x8209390203013580,0x46360809d4844490,0x840340105821a19,0xa8b800916086864,0x2440d884c10d0a9,0x2493a8561a150004,0x72160800282c093,0x318d081d4a033bb6,0xdb6d4e01a0773b6d,0x8078e05ea283b6da,0x9d4a3b6ceea50a81,0x60b145a550fb6901,0xd203a406adaa8380,0xddb417ebbed34d34,0xeb4d34baebaea490,0x3024926444184034,0x8541004204177985,0x6708ee109ba33865] := by decide +kernel
theorem a95 : Q 760 [0x40601214,0x151f0055820000aa,0x3c80fb1064435064,0x2081d4a007200745,0xd41815c6426b0005,0x4fe036c16c842a3e,0x122090825c1608e,0x8258a28aebaa8787,0x63ae8004082a0058,0x20063500153780c0,0x21a82a5e10ba9400,0x1c800510086a0c80,0x20b041040e01a00,0x2030080b419000,0x80582014820ad03,0x8068090281510683,0x6314104104145d48,0x924340640c400580,0xa0b024cc0021a1,0x6082081c03404cd3,0x2aa655549d32954c,0x82cbacb4c864d4a8,0xfa4aa48409949206,0x443485410042041] := by decide +kernel
theorem a96 : Q 768 [0x2450,0x2a20d14104115678,0x20b0162ea4480320,0x62002c000505810a,0xcf10d0004190b041,0x4330411106098c,0x555f00410170135,0x882088c89a3954f1,0x2043f208201019a9,0x10410580b1752240,0x15003a004002c018,0xac10088804360415,0x89d4a0268209155,0xf02026b00cd48820,0x84c555d11000a874,0x406080b0c8898,0x506064071d5404,0x44115571b380b160,0x868058a28a0b05b2,0xe02c179ddb6db6a7,0xd03954fdb601e2,0x283b6da9d4a3b6ce,0xea50a28a282c17b3] := by decide +kernel
theorem a97 : Q 776 [0x4c4164198a14e0,0xee3ae04d16c1e6ce,0x44d256a493292c91,0x2822500530eb0dcf,0x86e7c04d16c1c6cd,0x24921024814924ac,0xb811063221810638,0x2a7c6cc0ec04c16c,0x1c6cd2b0e9264176,0x4924ac788830906,0x90a8216821020ba5,0x4becfc6dcf8edd09,0xbad83bbb34958749,0x2448448481832018,0x5311303b0abf809,0xa2d838d9a41b4922,0x504900530dcf8758,0x6e7c04d16c1c6cc5,0x4212082924051581,0x4502836925346264,0xb73e484c96c1c955,0xdc9d98b401241000,0xc82014562080106,0x41586ca60b8986c7,0x6eb60e1b55bc37b3] := by decide +kernel
theorem a98 : Q 784 [0x4,0x2000203150193400,0x5060661a1900910,0x4342b05821a15145,0x15d0ac361a001520,0x4c580bb20c8242b0,0xf3c707715bf81344,0x6724739915bf9041,0x2435c88a22406220,0xc10d80c104462afe,0x28b22b6f24364364,0x8222085011a7e445,0x1054c4110f078222,0x8c04b920ae482080,0x404d704a1cd04105,0x8e8b8162456de434,0x50a120a050c85028,0xa0b20506d14929a3,0xc925b25164ab5e48,0xcc9955a924840924,0x8181242b282008ac,0x2018209a5305becd,0x1d9aad3babb36503,0xa04159f9e38eb8,0x3b81315b079b39b3] := by decide +kernel
theorem a99 : Q 792 [0x40158,0x410420563e04e15,0xbf2583b046724715,0x3f0105820840cc29,0xc72fe04e0ec119c9,0x1c54dc0436419401,0xccf1c75c1dc098a,0x339239c80100a041,0x90086678e3ae0ee0,0x4c519c6b9e2b8f24,0xd00d205048200418,0x21a24161a2892436,0x4058010582080215,0x9f9e38eb83b81314,0x6724715674aa4aa4,0x8409248181242a08,0x210209ab32b5f93,0x476684dd199b2a55,0x2490812490302485,0x41004204135adf05,0xf268ecd09ba33365] := by decide +kernel
theorem a100 : Q 800 [0x542a581c958,0x5e2c1e08228a2a37,0xe2c14114525ca795,0x6648ec9579c94592,0xbb26549607492412,0x251b70903021814c,0x3ec0ec2bbe15ff45,0x762504abee15ef15,0x5e7241888489c221,0x5df088451d514514,0x5145145145171a28,0xa28820a20828da08,0x2932924ca4858124,0x28298575c60c16c0,0x4d11989410402814,0xc8aa020c14a62aed,0x1898a5b14262a4c5,0x9526524854120530,0x5b0d638558098a33,0x12a41b49242b2824,0x90c0a60b63060b61,0x5cf4576250004105,0x82102b2f2570271b,0x3783b04672471547] := by decide +kernel
theorem a101 : Q 808 [0x12,0x492102481492476b,0x811063221a18363e,0xaf71281d8591c15,0xd8952c0e92b41760,0x4924b33888309069,0xa8e7a0803685682,0xba577cab32d8edd,0x58fdd5dbb28b4012,0x410000c820145620,0x8010641586ca60b7,0xd86c76eb62e1b597,0xc37fbd6edb6d94db,0x6d819b6c280f020a,0x456abafe0b7d9d5,0x773d56b9d5595dd8,0xd9c3a0006815c060,0x868640068f450608,0xb0c8341a49a2086,0x85606c50dbab2fc0,0xd854d595c5145769,0x9c2b0d3564f86a,0xc8eb1fda68ac3768,0x6c561b15abfeae7b,0xb682ed058ad20747,0x1cd0d9a1b35d75d5,0x8dcd0dac5e1b490a,0x904484818109d8e4,0xec2bee02688cc4a,0xa589e2c3e9b1f72,0x9e51dabdee97aee5] := by decide +kernel
theorem a102 : Q 816 [0x108148018,0x105821a190917855,0x8088b043402c520d,0x25c64d30362986aa,0x49304342a49249a4,0xbb0d86a490302492,0x6444184034858102,0x84082ef30ace155,0xc21374670ca21029,0x3020b043432122,0xf0ab0111609285a7,0xc520d25c64d30362,0x9249821a15249265,0x25d86c355a924844,0x1849240b30248565,0x401158403041367,0x60b899a3b3568775,0x766ca2c890248289,0x141145151df82c42,0x8a2b305428a29253,0x45f6496c95a5c959,0xfc95d932cb603018,0xc41830924180db0,0x1808a2a3bf058083,0x6820da0836ba5305,0xbed68f55bab3bbab,0xb76582bb568782b9,0x6c06031060c060b6,0xacfeb3bc1582ec15,0x836bacb45106d158,0x30182a3af0582c04,0x1b41b4106d043a00,0x6815c0608686400,0x68b45060868641a0,0xd24d104342b03628,0x6dd81b06c343628a,0x2bb48561a6acdf0d] := by decide +kernel
theorem a103 : Q 824 [0x9,0x4052585cb6bb2c7d,0x665b09aee5416674,0x104ca8960f12248f,0x788138bb858bc94b,0x63b8bb9284180831,0x410000a0c4100b2,0x82020892d6b7ed1,0x9fbcba3bb4276ca0,0x8300040208b09060,0x208040a5315768c4,0xc52d8a9314262ca1,0x6020c410400a0c4,0x4189682498208082,0x24b4a76aefd89ad4,0xee23da13b65029a0,0x5d81060a0dc280c5,0x2569704814935144,0x508a38514571e170,0x285045145045b450,0x52a9248441849240,0xc092160408210209,0xb3b05f26aacd09ba,0x33365029a05d8106,0xa4ad1e0902932a2,0x88a11470a28ae3c2,0xe14114514116d141] := by decide +kernel
theorem a104 : Q 832 [0xa08a29201141070,0xb8504a1410436282,0x2820534104360514,0x5140a48a08251051,0x451451451451456a,0xf42822a20fa28288,0xaea05508a28a2115,0xafd6b71491491491,0x49149345b515abc5,0x245251d9a28a2e8a,0xc92493a924924924,0x9249a4ea4ea493a9,0x2a92692e800a0c41,0x41882080590410,0x1044968ced7bbc37,0xc82c77684ed952a9,0x248409248181242a,0x80210209a5305f2,0x6aacd09ba333654a,0xa492102492060490,0xa820084082694c16,0xfb34766e4dd5d9b2,0xc494052589e565b5,0xde0cb6135dca1035,0xa112076ba411ad44,0xb0f888ff892b8138,0xbb8d9b96c7717725] := by decide +kernel
theorem a105 : Q 840 [0x2dce00020b,0x434326b2c2dbe00,0x245804a680488213,0x54d0e9c9261a4b,0xb0d86828b7caccb6,0x1319ad9f2c004041,0x8a08084c1e419,0x4b63b04660ad8e0c,0xa2c501250228a2a8,0xc10524a68f248ec,0x95b5c90992332650,0x5d045045045a4114,0x106d01a228a08a0d,0xa2822ba0b2292482,0x4822ba4aa28a28a2,0x9a2ba2ba28a68aa8,0xa68ae93091414722,0x8a24a45144226a28,0xa31114544545d162,0x22c34545d1450411,0x4114114114102c30,0x1b45808a08a28a2c,0x6d160368b01f40a,0x6c06d5afd0041041,0x9228ba822836ba,0x2ea08aeea2ad9e28,0x2b638a0da28368b0,0x8368a492092092b5,0xb824b14514516115,0xd15d14575d16115d] := by decide +kernel
theorem a106 : Q 848 [0x5,0xc5c0004160868640,0x158048b04343201a,0x4ea206c434370982,0x1a152498692ec361,0xa924924484484818,0x10598e40ec2e1e02,0x688cc4a02e1e0008,0x2b444021a3008c,0x823040810400000,0x72e030090a0b7b8,0xc400000ae407d8,0x832832120010000e,0xea0505d9a816ba00,0xb83c06d82d0b7f8,0x2d96012208b73825,0xc1600eba28b1d15d,0x90c852a994aa652a,0x990ecb41a994b7ba,0x652a994aa643b2d0,0x6a65248181242a08,0x21020adef2b2ab2,0xab2eda6b2b77b2eb,0x2eda0b65557554d5,0x5d74d55d7400020b,0x77800231008c116d,0xf400a0c082a80440] := by decide +kernel
theorem a107 : Q 856 [0x5d3d747b5565564d,0xb4d6573f5cdd5f5d,0xb4176aaaa41ea9aa,0x9a76fba6aaeba924,0x49949940049401,0x28290561315be6e,0x59bf22b1dda3315c,0xa94412402582e0e1,0x72f1c8940ee0cc4a,0x8d69329328009248,0x92802050520ae5,0x62b09965fc8ac776,0x8cc572a4924a08b0,0x8b3c04c164e17270,0x3b915b889bd26525,0x960b8f8e58e44,0xa0770662502b1580,0xb8f806892006b218,0x2b05d103620ac0a,0xc006410560562882,0x41044892428492,0x7214240a0872166,0x761717013246625] := by decide +kernel
theorem a108 : Q 864 [0x2efe004001040146,0x74608bbba001a283,0x86a0ac8223975f,0x402e7e0005801000,0x5648804340182014,0x820b806805cdc084,0xa40105821a190bb,0xb800916086864520,0xd24410981b10d0a9,0xa4924ea1586c363b,0x2404106030560c0d,0xc82820c0436cc159,0xc980c06030d0dae,0xde28a2ab010d8a08,0x6c104360e776db6d,0xa9c0340edb00c87b,0x67586283b53b6a75,0x24ed4e4aaa95152a,0xaaeafa9145a57670,0x1d203a407480d5b5,0x75f01d3682c06edb,0x4d34d3ad34b2e955,0xd75d0e800080c343,0x30d0c8000a0c058b,0x61a1900910d0ac34,0x2b0362c342b0d0a8,0xae8ae8ae8ae87400,0x4061a1980000568,0x314180b35c001a48,0x86856081b161a1b8,0x1b02baaaeae15145] := by decide +kernel
theorem a109 : Q 872 [0x6db6db13b6c0cc9,0xd7f4e8ba1da5e9d3,0x5ce8268baef1d920,0x2083018086e0ae41,0x41060ad060c04160,0x326030d06021b868,0x21b1451457696582,0x1b0410d86c10d86d,0x79f04369d4924900,0x42a806924932c314,0x10ae2924a9282aa9,0x4aa1450a9a6eb834,0x50a9a2bb4b2d539d,0xdb6da9c03d903b60,0x190f6141da9d4ea7,0x6276a72545d4ea69,0x658a1b77f628a9d4,0x924954c804249326,0xb141092552a95250,0x40d141a81a286dd5,0xe7d52ab2c5140000,0x80c024285a001440,0x2b901b620c886,0xa0c80a4101d4a017,0x4f0177f005ae8ba8,0x3047750005e5e036,0xc16c845a028de488,0x2420971d163a23ae,0x8a28aebabb38763a,0xeae8f214cfa99557,0x8f4ca65505975969,0x90c9abc3a655a924,0x9910249235830249,0x915040560815a041] := by decide +kernel
theorem a110 : Q 880 [0x1628482,0x81144428a2822b02,0x836c14929a3c925b,0x257cf251648cc994,0x24820008020883,0x881ae206b11f2f85,0xabcfdc1d82d8bc09,0xcfd85efc02ec8057,0x1220e05f1e0418,0xa20825a0820c8e96,0x9ffb82bdc971dbad,0x8bba1377f602f7e0,0xa122032080429c,0x7dc1dc5edd16c5e0,0x4e7ec00d80288200,0x429c725e60e392e,0x8b62f0273f628909,0x41000a2c158b058,0x2836925345f64b92,0xe4b62e4af5e484c9,0xfd8b4012410000c8,0x2014410020c15830,0x57036ebf82df61b1,0xdbb18b86e30f0d84,0xf6db6066db00f601,0xa883db6176a7020a,0x5d745c9718392c7,0x64b6b9c961375d77] := by decide +kernel
theorem a111 : Q 888 [0x248149,0x24c811063201a486,0x4002d9c2fde2503b,0x130466250680248,0x2000190402882080,0x820c81b2982f90d8,0xedd1986c261b9524,0x9549248149246b02,0x20c64434009580fd,0xc2fce07602608cc4,0xa210210291018032,0x3000158a0c10d0c,0x80692208685606c5,0x81b10d0a8a28ae85,0x61b0d4921724a3ba,0x4484926450212bdf,0x8c16607617df0130,0xbbfa2331280bef80,0x1000410071801c68,0xc12410d501457b78,0x82f4e21a82a28a02,0x4ca49049206040a6,0x1f617d703b013046,0x62549044840a61ac,0x703b0e3013446625] := by decide +kernel
theorem a112 : Q 896 [0x68c101f9c02,0x44021a83202c1064,0x20880816602a2045,0xb5204582024822b5,0xbe2b01e8f2296c50,0x98a3316580db0104,0x1160b0124114a629,0x6d16b1c5558a1314,0x662ca2820a141008,0x285400a28049e515,0x9925b251648cc960,0x1c9949601c524524,0x524524524d16d475,0x149149452688a8ba,0x282c924926924925,0xd255269249249349,0xd49d4924d5493497,0x5249249121121206,0x41663903b0bff80,0x9a2331280bff8c31,0x402220117f700,0x6c8cc10088804085,0x4404900814921920,0x22f8e320180982db,0xc4a0761797046625] := by decide +kernel
theorem a113 : Q 904 [0x4c0ba492a,0x994802124a535a42,0x821255549525042b,0xa2ba0d4a8141a851,0x4925abf060152289,0x22228a28b8d14518,0x8aac2228b0228a2e,0x8a2a309048a08a2a,0x28a6d14514514517,0x1a28a28c44516228,0xa28ba28b04104901,0x86030135888c0507,0x180aac082044515,0x1464744200020303,0x30d0c8000a0c56dc,0x4343201221a21a15,0x82c0ac342a28ae8a,0xe8aec8209a02eb06,0x288c05560c060811,0x445164751ad26526,0x5001249001250040,0xa0a415cac56132ed,0xf9158eed198ae549,0x20024ca4ca0024a0,0x8141482b098ae52,0xebf9158eed198ae5] := by decide +kernel
theorem a114 : Q 912 [0x904362060823b8,0xe0c0608206afc588,0xc9201880ab011260,0x410d02081d6f82,0x4082026554caa95,0x4c82ecb41a994c1f,0xa499499101a92481,0x81242a0802102080,0x202082b08c104cf,0x1146009144050d7,0x2082444389220a88,0x83010d882b820251,0x88c60de492490411,0x82f9210c18090c4c,0x6446032082304e8a,0x31192492082303f2,0x4060304888301823,0x8c43451623248000,0x8601d7020156038d,0x182228c104345140] := by decide +kernel
theorem a115 : Q 920 [0x2090a180,0x2b8106afe080061,0x9e230086a0c8448a,0x22201185f000,0x4191a041d6f82040,0x8200002180810003,0x8d18205118043505,0x4514001857004260,0x10d4190000832308,0x1010bfb8e092082b,0x40820424413400c5,0x1180180c100a2c12,0x1a02b222094584f0,0x984931d0f84da29,0x20180e2491512492,0x4920824824da0820,0xc81410d9818228ee,0x38304060822228b2,0x486c8680c2380156,0x44910d41901043,0x44102608102080c8] := by decide +kernel
theorem a116 : Q 928 [0x482,0x90180c44180c104,0x46316e28b21b2434,0xc5784100783818,0x4c4200f2f00314e0,0x22c4f810d08889b1,0x1048820801549249,0x2528483bf4947f44,0x24aa495141091442,0x4b5fe09210a0a28,0x8451451487d10885,0x8e8505115d445051,0x44368848a2000820,0x425882b41112862,0x3de8014110d082a,0x8245144000082c02,0x428307e3057be040,0x7180189784a2c47,0xc4188710d4190e38,0x2040820006e217df,0x48aaf3c56fc484d,0x6038c061fe0ac3bc,0xc37c84307e038c9,0x7188ab1071f55c26,0x908605c92497497,0x64321000444021a0,0x404101304081040] := by decide +kernel
theorem a117 : Q 936 [0x1110,0x86801064082075b,0xe0810208091ad22f,0x3d25524490924932,0x824135de120604a4,0x11106021b1a24882,0x843c9e0151924924,0x1018086c69114418,0x21e4f008c6ba28c9,0x2000202080290e8c,0x12086a80a2c67c41,0x8c74151450000020,0x61020038d110086,0x808c1020a820804c,0x6bbdabf045c8a24a,0x451451462228a88a,0x8ba8c45162fd145d,0x1452402418111414,0x5145144244e00442,0x28ba8a28bf5e8a28,0xa20828a20a21b041] := by decide +kernel
theorem a118 : Q 944 [0x96bfc,0x1048a0a28a28ca8a,0x28a28ad5e2822a28,0x86c505145d08a28a,0x21163fd149241121,0x2060cb10531c81d8,0x62dc04d1198d9800,0x202082b08c115170,0x506206b10d091cc,0x7ba012412c850903,0x21c82981d862bc0,0x4c91989524904484,0x818160531c81d862,0x9c04d11989524904,0x4848181120a63903,0xb0c4f809a2331280,0x9820ac000541026,0x838380493004492,0x2090a1a041abf,0x820018ef82a2c73c,0x418df41909aff140] := by decide +kernel
theorem a119 : Q 952 [0x4b2412650081c,0x814c720761560268,0x8cc48c0004244064,0x10429ce60ee319e8,0x8ce04e7ef6db6d89,0xdb60664535ca1da6,0x31d35ce82688cc00,0x101041580a4ba304,0x5ddc0068a0c021b0,0x447322e80643c000,0x40081008c116df4,0x1a0506041540220,0x24ca4a0490c90282,0x4390b30c8381d805,0x7c119894320e0000,0x5701821a19001a05,0x60868641a091043,0x42b05802a68a2c34,0x5761b0d14580c249,0x24924180c04982b2,0x496bfca68f288ed1,0x62fd109a31aba233] := by decide +kernel
theorem a120 : Q 960 [0x4,0x925524a049206042,0x56390c9781d80982,0x3312884084010180,0x3268000a0c10d0c8,0x48821a1582c10d0,0xa8a2c345761b0d49,0x20890814c720761c,0x602688cc4a924924,0x99428c93abe91f84,0x81004ac324e07618,0x570135d8cc4a0010,0x8196004084a0293e,0x91bc080068a0c021,0xa82b2208a0050620,0x61248a9924900c06,0x41583016bfca68f2,0x8f6d1613d109a233,0x4651540412492495,0x1260ac130564b5f,0xe5347944768b23e8,0x84d119a32a592499,0x14644840ec0a6390,0x3b0c23809a233123] := by decide +kernel
theorem a121 : Q 968 [0x10151c0880460400,0xa0c082a104404924,0x8248910040a63901,0x303b0c33a23312a4,0x92092244010298e4,0x4c0ec31de88cc4a,0xc100a4922030402,0x94c5e51198a3b158,0xe714262cbb6db6db,0x62768114d72a543b,0x4c6fa09a2334aa49,0x2002492802480085,0x4148694cbd7e4d09,0x9a3b0d8ccd940ac0,0x10410000c8201456,0x2082404481b29fbc,0x86c66e8ec36130dc,0xa001084008106afe,0x400a0c082a10440] := by decide +kernel
theorem a122 : Q 976 [0x9,0x2499492492c3e125,0xf10042560263903b,0xc4baec662514180,0x9244028a2c1012d6,0xfa23327924764b11,0xe484c9976db6db6c,0x4ed0281bd4ab943b,0x4c43a09a233490a1,0x2c2e1242e03b1c85,0x9871809aec66254a,0x492060490c390c9,0xb85981d809823312,0xa4924b078492650b,0x924f100402639128,0x1d861fd763312820,0x822014516016020c,0x100a331794651476,0x2b0ee284c5976db6,0xc0edb4c0ed029572,0xa543b4c37a098a33] := by decide +kernel
theorem a123 : Q 984 [0xc61,0x10181986864d0,0xa9c0005061ac0671,0x9104342b05821a,0x15145868aec361a9,0x24aa49409240c0b0,0x958e4329e0760260,0x8cc4a92492492499,0x101158c806005987,0x581d8651c04c5198,0x944204201a203043,0x4320002b141821a3,0xd00d24410d0ac0d8,0xb03602a68a28ae85,0x61b0d14284828119,0xa2820506d14929a,0x3c925b25164b27e4,0x8cc99420c0418820,0x8020c02831106201,0x41820808224b4a76,0xb60fec4dd1dda13b,0x7661d188004062a2,0x1a19058e40188b48,0x30338c34d6022208,0x68560b04342a28a2,0xba0b6585602c170d,0x4924890b13812b03,0xb1c871809aec6625] := by decide +kernel
theorem a124 : Q 992 [0x1418082492492483,0x1260ac1260ac96b,0xfca68f28f6d1661d,0x109a23346582db01,0x411613010492652,0x9a2cbfa383455688,0x4d119a328b2020c0,0x491411454f1e0b05,0x4514929a3c92cbb,0x92dbf920db923326,0x5141848209330228,0xa282494d1e495592,0x8b24664c8c965bc9,0x791c5269140648a4,0x8a48a4ba2da8f6d1,0x55922922ad4e88a8,0xca8b2ce4d24b6fe4,0xa4fe4d24aac9a492,0x49249749657c936b,0xc926525d2595725d,0x10800015c0608686,0x40068141821a1900,0x9104342b053606c4,0x343628a2ba1586c3,0x4504540820a14504,0x1045160b10a2c105,0x27946524b64bc8e4,0xa2c9199328a08301,0x88306022830560c4,0x18310608a2c16020,0x82083682ef20b95e,0x47877dd09ba33765] := by decide +kernel
theorem a125 : Q 1000 [0x62e800080db0,0x43432e854e000290,0xc1803388048823a1,0x582c10d0a8a28a68,0xaec761a925024903,0x240a6390ccf81d8,0x982331282e82031,0x4114116904504534,0x1b4068a22d208a0f,0xa031750457551514,0x4144145997455145,0x14514d15d141628a,0xe82c554534575114,0x525267c280c91491,0x4524d17614030904,0x1249c28b85c0a045,0x1450450511491491,0x4526517614030924,0x1249c28b85c08a28,0xa08a0a4ca4932921,0x50490298663c60c1,0x6c04d11989492452,0x4524544545115144,0x924924924925d249,0x2492492492492492,0x49791c5269140648,0xa48a48a49a2da8f6,0xc555922922a4d115,0x19517a5c9a496dfc,0x949fc9a495593492,0xeaa49249249a4ea4,0xa4c924d25524d25d] := by decide +kernel
theorem a126 : Q 1008 [0x108,0x216800562886a0,0x2b901b620ca1e,0x80a4401400002e3e,0x2830466bc5a21029,0x6c043702a096030,0x2144412104b9e8b3,0xd009708a28ae825c,0x86420084006922c1,0x2100430a97e8c220,0x89b04b148860b002,0x5c33d267a012e124,0x924486601ec03859,0xb7d8074edb6db10f,0x6da00f6c6edb4180,0x7b00f0a1e3b21206,0x6bc0840a440600c8,0xc00056283000692,0x208685606c581b01,0x5345145745761b0d,0x2100019600002b1,0x44000158a21a0291,0x50021021004060,0xc9a0002830330d1,0xe8048821a1581b16,0xa9a28b0d15d492,0x49214240c0814c72,0x7619a7013246625] := by decide +kernel
theorem a127 : Q 1016 [0x20c480015080c,0x41a178850c511f2f,0x8d8bc337e340e48e,0xe04e7ec20c041882,0x8020c0283110620,0x141820808224b629,0x7b5b17f626e8eed0,0x9dbfbdb6c03db6db,0x4db6d8a4287928c7,0xd35ce8cd74cffa1d,0xa09c75dc0017ef00,0x42d000a21a0001a,0xf901681e20cff80,0xa412540e67dd00cf,0x780bf78c4337e052,0x203043432030c938,0x1727c45a41821a6,0xb014cf4a3c410d0a,0xc3b9c586f3886b3c,0xe1514515d677d961,0x58cebb39ece3c344,0x200018101821a190,0x141821a1900d34,0x934410da60b03621,0xa1b0a8a28ae8561b,0xd10810802030330,0xd0c8000a0c10d1e8,0x48821a1581b1605,0x61a1514515d0ac34,0xd49242a4924cc192,0x531d2400333c337e,0x761f47013146625] := by decide +kernel
theorem a128 : Q 1024 [0x64dc008348e0030,0x4340005060082041,0x326e310d1b8020,0x3043432d1f8188c4,0xa080e3ac434d602,0x54e2080eb8560b04,0x342a28a2ba2bb0d8,0x6a4902124824390d,0x1b81d8598098a331,0x4f8c5d00002b80c,0x10d0c9a153803102,0x8300671009104342,0xb05821a15145868a,0xec361a9241248181,0x298e4345e076026,0x8cc4a2c50905022,0xc428a08040a494d1,0xe492d92d13928b24,0x664ca30c4080c020,0x2c60004190363820,0x14820ad038068068,0x7c24926524900a24,0x10685c6588958098,0x339c341e07706625] := by decide +kernel
theorem a129 : Q 1032 [0x49235,0xa653220492650302,0x159410810209a133,0x45f934766be8ee8c,0xcd970c401020a81b,0x10b001001a4f80c0,0x80abe1014018c200,0x2030434320b0a9c,0x1a00141803388088,0x821a1582c10d0a8a,0x2c7457602e1a9329,0x24928824814c349e,0x1cbf01303b833128,0x84000d02b80c10d0,0xc800d02b141821a1,0x9068349104342b03,0x62bb0360d0a9a28a,0x2ba1586c3524a009,0x2652019080690010,0xa8290d0fe6196109,0xc23bf4670ca2100d,0x2b024821a190681,0x5800c821a1906836,0x6e06e06c1a48821,0xa1504104361586c3,0x46188028804058c0,0x419db4082081040] := by decide +kernel
theorem a130 : Q 1040 [0x925286,0x824a20a00840b111,0x63341ca83e45728,0x2c76830988400030,0x20b04343200ac024,0x5821a1900d25c620,0x6c435584c10d0a92,0x4c749761b0d10800,0x15c060868640005,0x628304343201a488,0x21a1581b1606c434,0x3628a2ba1586c344,0x20002030330d0c80,0xa0c0cc34320122,0x868560b04342a28,0xa2ba15869a000040,0x6040c67180141996,0x2b901b620ca0,0xd2b841004006c200,0x28300000a0c019c,0x4024410d0ac16086,0x8545161a2bb0d868,0x8400040600c9a5bf,0x8000a0c019c40244,0x105821a15359628b,0xd15d86c34420002,0x30064d299c00050,0x600ce20122086856,0xb04342a28b0d15d] := by decide +kernel
theorem a131 : Q 1048 [0x50454082,0xa14504104514416,0x2145160ac0b05705,0x27946524b64b4ee4,0xa2c9199328a08301,0x88306022830560c4,0x18310608a2c158b0,0x560da082083682ef,0x20b95a6f55ba1374,0x66eca08105060320,0x3010640411010410,0x6b14662f24ca296c,0x5699c5098b280839,0x6896806410406035,0xc14380820d725a33,0xb790dcad2faaed09,0xdb2a490812409ad0,0x42c0820e05882856,0x13158ccd2fe4572b,0xa3b15ca9240c092a,0x9264415840348941,0x42041349f98567,0x8ee10982c670ca9,0x240c092499110610,0xd215040108105de,0x6159c23b8426e8ce,0x1976db64b6d82d82,0xc43c9620e6426cca,0x68ff2ccac8ec5633] := by decide +kernel
theorem a132 : Q 1056 [0x190400488381,0x9819144104041064,0x779f567e8edd19fa,0x13f65db6d819b6c0,0x3d806a20f6d85db0,0x20a05de496b3258e,0xc97292c26e8cc001,0x30b978a0c119af16,0x884086906c043702,0xa150188442888242,0x973d14173d10825,0xc228a2ba0972190a,0x48051208351e3221,0xa5804c1a8e1a8712,0x81dc19895248d620,0x49030215941082b0,0x806082684cd37e4d,0x1d9b2ba333650130,0xb978841b3d81b9e8,0x34006411a7f12834,0x482b8190c8ac1bf2,0x4410d0a820821b0a,0xc361a9240c092499,0x1106100d21504010,0x8105de6159c23b84,0x26e8ce1976db6066,0xdb00f601a883db61,0x76c8104177925acc,0x963b2584c972ba33] := by decide +kernel
theorem a133 : Q 1064 [0x20c041882080041c,0xb44b4124c1040410,0x6b92d6b7ed19fbcb,0x53eabb4276cbb1db,0x1d887b10f25b6db2,0x5b6c16c14c6b8cdc,0xd61335ca6abf26b1,0xda0c66a86950d2a1,0xa082492943412510,0x42808441c5ae8319,0xa0e58790d8ed0613,0xdb6da0db6836d886,0x850f60728acb6f2a,0xcaa8ed509da33492,0x80249948064201a4,0x42a0a4353f9865,0x842708efd19c3280,0xc8200107240cc06,0xb14562082404481b,0xe7d943633058ec36,0x130dcbb6db41a9c0,0x3db601a06bdb6836,0x17281be497292e52,0x58ec96130d8cc504,0x1485040a0a150028,0xa0506d2794566496,0xc945923325a97265] := by decide +kernel
theorem a134 : Q 1072 [0x420420,0x1b4815c060868640,0x600340ac50608686,0x41a0d24410d0ac0d,0x8aec0d8342a68a28,0xae8561b0d4920024,0xa009328035844315,0x521a1331bf93653,0x4761b199b28158ac,0x260560d00d124105,0x60d62b05fc04c0ac,0x1a0570372d81b02b,0x19041589451041,0x58641041b4330570,0x56a86950d235a083,0x4124900125286820,0x405120db1f4184d0,0x633357f9b4768394,0x5914241250208a28,0x82c428a2c158160a,0xe0a494d1e492d92d,0x5b928b24664cb2d8,0xc06030184920c06,0x20c1808a2c158b05,0x60da082083682e94,0xc17cb55eab7426e8,0xcdd9400506208019,0x410180d7050e020,0x892d19dbc86e5d47,0x7684ed9410408010,0x20a4c24580822020,0x820d62b5be28cd1e,0x452d8ad538a13165] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15))))) (A (A (A (A (s a16) (s a17)) (A (s a18) (s a19))) (A (A (s a20) (s a21)) (A (s a22) (s a23)))) (A (A (A (s a24) (s a25)) (A (s a26) (s a27))) (A (A (s a28) (s a29)) (A (s a30) (A (s a31) (s a32))))))) (A (A (A (A (A (s a33) (s a34)) (A (s a35) (s a36))) (A (A (s a37) (s a38)) (A (s a39) (s a40)))) (A (A (A (s a41) (s a42)) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (A (s a48) (s a49)))))) (A (A (A (A (s a50) (s a51)) (A (s a52) (s a53))) (A (A (s a54) (s a55)) (A (s a56) (s a57)))) (A (A (A (s a58) (s a59)) (A (s a60) (s a61))) (A (A (s a62) (s a63)) (A (s a64) (A (s a65) (s a66)))))))) (A (A (A (A (A (A (s a67) (s a68)) (A (s a69) (s a70))) (A (A (s a71) (s a72)) (A (s a73) (s a74)))) (A (A (A (s a75) (s a76)) (A (s a77) (s a78))) (A (A (s a79) (s a80)) (A (s a81) (A (s a82) (s a83)))))) (A (A (A (A (s a84) (s a85)) (A (s a86) (s a87))) (A (A (s a88) (s a89)) (A (s a90) (s a91)))) (A (A (A (s a92) (s a93)) (A (s a94) (s a95))) (A (A (s a96) (s a97)) (A (s a98) (A (s a99) (s a100))))))) (A (A (A (A (A (s a101) (s a102)) (A (s a103) (s a104))) (A (A (s a105) (s a106)) (A (s a107) (s a108)))) (A (A (A (s a109) (s a110)) (A (s a111) (s a112))) (A (A (s a113) (s a114)) (A (s a115) (A (s a116) (s a117)))))) (A (A (A (A (s a118) (s a119)) (A (s a120) (s a121))) (A (A (s a122) (s a123)) (A (s a124) (s a125)))) (A (A (A (s a126) (s a127)) (A (s a128) (s a129))) (A (A (s a130) (s a131)) (A (s a132) (A (s a133) (s a134)))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 1080 11
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x8417f361099b,0xcb8417737d05bfd3,0x7d34167057c266a2,0xc157053cd39828e0,0x9f9be826e69cc12f,0x45a2e1ddfa093c3b,0xbf4077459ce1f61f,0x407784c673399ce1,0xf7d4411f25184945,0x164c7ae8928fa4ba,0x8928ca4822e7b043,0xc94426488d124107,0x4753d81fe7b25139,0x932a27344e68c30a,0x28a27344e68fa734,0x5a27347d3998d139,0x9cc0f744e689cd13,0x9a289cd139c32a3e,0xa273d4c689cce601,0x3a27384c689cd139,0xc81c927b0360920c,0x7d8683ec3601df2,0x7b0368920c07d868,0x3ec367b3d4641592,0xc1f642082d139820,0xb9e83e82cc721f40,0xe745107d47544e72,0x107d07d07df40070,0x7df4c7207226e4f6,0x6c124180fb0d07d,0x86c037e4f606d124,0x180fb0d07d806bcf,0x5371b9ea3019214d,0xc6c105a27304173d,0x90fa067a28a27390,0xa2739083e83e83e8,0x3ec20639b0817e6c,0x26fa05bfa6fb29a0,0x57814e04f9b09a73,0x25c08f37d021c07,0xf9618dc203b9ce1f,0x61f4e7e809f0c328,0xee73399cc02784c,0x7e800fe98fd01bc3,0x7e86c16e82c360b0,0x986f960b0d80ce02,0xf86f574461b0584c,0x376b0598c3673f41,0x7e82cc7e80ae0b01,0x3fdd750598f531ea,0x63f416630598c166,0x33182c0477757757,0x6827d5dd5dd4c6e8,0x7e01b88f5a43ddd,0x5d00bc46eea63765,0xd4e673059cc16730,0x9c172ea63d4c7a9,0x8f5d4c663d4c7aea,0x63d4c70803e6c26c,0x26f2fd77d37d94d0,0x5c00f361099baba,0x2336d7e98dd96131,0xc27387d87d001e19,0x7d31ebe98e131c26,0x331eba98fd31ea63] := by decide +kernel
theorem a1 : Q 8 [0x87c002106809,0x8e5c460928085c1a,0x2b01308b3d9ee03a,0xe2035e2501300ab8,0x32e0a79ec10f100e,0xf100a7037c09f128,0x9c2130107c21039,0xef53d82e7a2180ff,0xfa04389619622cf6,0x13802f8099ecf67b,0xdc4b000f92834d,0x31834420006815c1,0x60868641b098c0ac,0xd45927306cf41b0d,0xf41f70c9b6b068ac,0x4c0ac93dc10d128,0x341a48821a1581b2,0x4470360d24924461,0x586c346a00108344,0x20d82c1210a80146,0x83f5922c104643dd,0x8544221108851104,0x8412e7a4eb3d10cf,0x4905ea0f7cf412e1,0x31854d949249d412,0xe432104d74c609a0,0xba08a08ae8368a0d,0xa2822ba0da4bb083,0xce09a2bb083be0da,0x6dac5d4134577d31,0x8369b29ecf62ba0c,0xc574d14115460da,0x2ba4828e4820e092,0x9204b821b15d15d,0x74262ba2ba28ae8a,0xeba0178ae8ae8aec,0xd64904739608a0c0,0x7d86832c05c075e4,0x11c51922c34d6088,0xe28e08e027e7b80c,0x7d9082047c51822,0x32446088e08c1f44,0x6139088cc64920fa,0x4ea23073c911c118,0x2230446088fd3182,0x23f65071c1bf3613,0x6137577d37d94d06,0xdc1af3447bb36d7a,0xa8c466c30826e738,0x7d87d021e197531e,0xbe98e136d76bd75d,0x4c7a98fd31fa6306,0x9a6306874000d02b,0x80c10d0c8361069c,0x1a0d84262ea0d9e8,0x340068819b6b1418,0x228c876b06834910,0x4342b0362bb0360d,0x14515d0ac361a2e6,0x420d10810836130,0x4842a019f068065c,0x841a89304842a8c,0x273063c433d10c87,0xd061c43098d11048,0x412e131cf5139cf4,0x428a289cc12e4321] := by decide +kernel
theorem a2 : Q 16 [0xa7c1a0d84c,0x60566f2c5d41b3d0,0x6c37d0a5c326b2c4,0x201b08340ae03043,0x43200340ac506086,0x8641a0d24410d0ac,0xd8aec0d83451457,0x42b0d868b98001b0,0xf2e0b04853728540,0x10834420d2458242,0x1510884422144412,0x104b9e93acf4433d,0x2759e8842a6851e4,0x924ea097219080a1,0xc1a2106cf41767a0,0xd86fb28840840361,0xe5c06086864d089c,0x68158a0c10d0c8,0x341a48821a1581b1,0x5d81b068a28ae856,0x1b0d054609a4ba13,0xf84ee09a2bb0a2c1,0xb5d658be82e8aeea,0x6306d36505d04504,0x5741b4574d14115d,0x6d44515d06d141b,0x45045741b4574905,0xbc904904902dc10d,0x8ae8ae8ae8ae8ae8,0xa2ba2ba2ba2bb207,0x240e4f606c1161aa,0x83ec3649ec0d9228,0x301f61a0fb0d9ecf,0x5180c07d9083ec84,0x10593a820b9e83e8,0x2c2721f7964920fa,0x4ea4eb2107d07d07,0xdf6507df426f9039,0x20727a9b09c0d822,0x8321b484bf24f606,0xc914180fb0d07d8e,0xcf67a8c0603ec841,0xf642082c9d4105cf,0x61a1be592493ac84,0x1f49d41f41f41f41,0xf428c1a0d8426706,0x8361098ba8367a0d,0x108001a0566f2e03,0x4369097c0068158,0xa0c10d0c8341a488,0x21a1581b15d81b06,0x8a28ae8561b0df42,0x576655424f091c23,0xf6596a84e574c6cc,0xa6846ecb2d508bd9,0x5595426c844e6da6,0xb210bb2ab28b76d0,0x5b2aaa0b3822ea9a,0xa9a8b74d019d575d] := by decide +kernel
theorem a3 : Q 24 [0x179d79,0x1692452452446282,0xc9149149118ae88c,0x40f3df27b873c94d,0x8a232446738d9273,0x15474c4c9398b492,0x7b3d880e2a8cf629,0xec53d87fe7b94911,0x9223249249275244,0x6488c91192232491,0x188cc6488c9d673a,0xf3359240450602c1,0x11c0fdc461f78223,0x81f388c3df9cce9c,0x39c1192731446088,0xce6eb8238a311fae,0x43dc06021ebc0f3c,0x10f1e077e0920c11,0x8223823044704649,0x2488c91192232446,0x88c46177876e1d7,0x82c3a70e7c461cb8,0x8c161c782c387119,0x8c37f0ddc36f0d9c,0x35fe435711a8c46a,0x311869ea3f5a8ed7,0xeb11868e19fa8c33,0x751865e193863f28,0x8c462311862e2394,0x46631188c466311c,0xb087af308724808a,0x861f0160c07d868,0x8c3079cc21c4dc21,0x9273169044673758,0x2738a321fae43dc0,0x42ff8a3060217bc8,0x4124111c118301d6,0x42488c9119249223,0x2750446230bbc1b0,0x8b98844373098361,0xe5c8182ec8188643,0x3942b0845e00098,0x458a0c101c712884,0x1a2184260d342e79,0xe821b742df9e854d,0xb5c87d942a685ae2,0x110a22090825cf45,0x5cf44228a282c12,0xe4321087e1d426ea,0x2f577587506fdd96,0xe70dcc270859f037,0x42c781c215fc0e58,0x42b7b984ee60bf82,0x3f7381dce06063dc,0xe581a2f509c0c06f,0xb984f5d75011ee72,0xc0c01f81ca210683,0x61098159acb17506,0xcf41b0df4c619365,0x6c200340ae03043,0x43200740ac506086,0x8b41a0d24410d0ac,0x7457606c1a28a2ba,0x1d86c345cc036110,0x83618f5e0b206243,0x3942a008428c420,0xd245824215108861,0x5dd18441214d817,0xe09621842621842a,0xf9e8a0b9e88643ec,0xa0970854f3d2759e,0x8849249d412e4321] := by decide +kernel
theorem a4 : Q 32 [0x18e,0xbc8c4002cf805810,0x5824215118b2e391,0x88119cdd61478fac,0x623125362d30e614,0x78fac0b1e14601ec,0x41058704b2446488,0xe08c462bf82588cc,0x70982311c8412c92,0x4464ea4eb046230c,0x5e4339d798ac920a,0xee08a0c04471d118,0xade088e0ace23157,0xe733070466b7dc11,0x924b15504e7158a3,0x11fae43dc06022ab,0xc94111c153c462a3,0x82483208c4663249,0x2752750446488c11,0x183a8223044639d7,0x91880046053f020b,0x4118544629b8e46,0x2046737d839851e3,0xeb2536288e1cc620,0x52f02938028f9ec4,0x1051704b2446488e,0x8c08e08c9823104,0x6233192493a92238,0x23908a1e283aa4b5,0x4972aa27f92d5d5d,0x85513dd511cb1a38,0x8e34756d7aa8c46a,0x92c4ef25ca4b2589,0xce7325c24bd4c7a9,0x8e13192cc7a98f58,0x4c64bd75169d7916,0x9245245245059229,0x22314164ea2ba231,0x37cf7c9ef364a6c5,0xa4911a6e362d249c,0xc5a4911a6e362a8e,0x989927b3d89ae29e,0xc53d899e2a8cf626,0x39ece64922324924,0x46488c9d49d49118,0x8c9d49d447292232,0x752751198c9d4472,0x8b4ebc8b49229229,0x225f8a0b24524527,0x515d11896e7be4f7,0x9b25362d2488ce6e,0xb15474fac94d8aa3,0xa62649cc5a493d9e,0xc4af15467b14f62a,0x8cf62539ece6488c,0x4624f92232492491,0x193a93a922311892,0xe4ea233192231193,0xa88cc64ea488c9d4,0x5e75e45549149149,0x141648a488c57446,0x2479223144871188,0xfe7be4f7147924b1,0x5524464b8c1c5119,0x27314462a8c47132,0x4f67b11dc53d8a7b,0x11bcf6733d88ce7b,0x117c924464924ea4,0xea488c91192488c9,0x1188cc6488c91192,0x23244622b889ee88,0x8eeeaeeae887fabb,0xa98dd10dcc621788,0x4e23d5dd4c6a3318,0x8d46a394c7a9cce6,0x20fa8ce6a339882e,0x73975d4c7aeba98f,0x531eba98f531ea63] := by decide +kernel
theorem a5 : Q 40 [0x210c8dfe61,0xe49014418091af0,0x8cf07d86918e45fc,0x22df9e610e10e10c,0xf79b3dc4c1e9c218,0x245780f9845390e1,0xcf90f720ae28f047,0x7908c8f2827b060,0x223844f83ec84f67,0xb044cf3d88cf6733,0xdca0866e0fa0fa1e,0x3864e0fa44bca310,0x5f2310447ba44380,0x5800406090855464,0x3f851a8c8770a3c7,0xd639188c4622e6c1,0x1c118c428c46437,0x8518aa31190ce147,0x14623217c12d47bb,0xf620ae28f837f8,0x25c160908258a2a8,0xc5518a0b8a390ce4,0x857e63ee49014418,0x909f084720fc837,0x447082f209c81f8,0x40bf3cc873e3ee72,0x7be4f71305d73984,0x7c39f0e7c87b80c,0x831f8c6e317827b0,0x6022abc145c111c2,0x1c7ff1fdcf67b3d,0x88de7b0ffc1119cf,0x623043d7042f7043,0xc704463f78fce3ef,0x8fae3e78f8e3df8f,0x6e3d78f4e3cf8f2e,0x631e3c7871dfc777,0x1dbc7671cbe50f1d,0x7c7571d3c7471cfd,0xd639b8e5f2ca1e39,0x38e3e38b8e1e3838,0xdfe2ff8bae2d38b0,0xe37bca3778dce36f,0x8dae263894e36788,0x2e363ca35f864e35,0xb98c62357f21f606,0xa7034f8004460908,0x1a5c68f1a1c0cffc,0xf239033be30e787d,0x8c4f79b3dc4e3ac6,0x204605273d8cde23,0x199c28e0cbe14600,0xcae7b193c4191c41,0x8fc63718be1ee092,0x8259ecf67b399ee5,0x81e7c8610f5e6532,0x483138228223830f,0x8301f63a23185e73,0x87046437dca494d,0x8b4822301c6e28c4,0x7d304e72990f6307,0xc0447060706022ff,0xc84981c0c111c07d,0x9a88cc64924ea4ea,0x88e08c462fb83e8,0x8cc6088c462f7822,0x3075169d79169245,0x2446282c91491491,0x49d4574462f39ef9,0x3de6c911a6df62a8,0xe9f5929b16925362,0xa8e98992731693d8,0xbbe2a8c93d9ec53d,0x8a7b175cf6732446,0x488c9d4462e793a8,0x8cc64c0e064924ea,0x4ea488c92751198c,0x9d491193ac21ebcc,0x21c920b8e08a0c04,0x4705bf07d8688c5b,0x79cc21c1190df708,0x64a6c5a4139c2182,0x2301bee28c87eb82,0x387b80c044705af0,0x45a79082232608c4,0x60fb211198c92411,0x1922327527504460,0xfa0fa23941f44663] := by decide +kernel
theorem a6 : Q 48 [0x179d79169,0x2452452452446282,0xc9149118ae88cb07,0x3df27bcd929b1691,0x5462389927314464,0x9ecf6292233d95fe,0x7b14f63a79ece649,0x2488c91192493a93,0xa9223249d4466324,0x46488c911922311c,0xa488c9118257b82c,0xaef0416095cee95b,0xe080c504504507d1,0x4115460daa32b5cf,0x6a32b3cac705462a,0x8c4655f82a314460,0xa8c55188cc67b899,0xef062d20a8c55188,0xe26288c1018a7b3d,0x923e09ec13d8e8e7,0xb945154628a2ba2a,0x8c515462a8c57547,0x28aa315d855bea55,0x7cd6490114180954,0xf016088e153e232a,0x5e151f1d70e70464,0x9cc511c5188fd721,0xee030122be150e08,0xe7f2504906022382,0x30447046492088c9,0x1188ca7f2446488c,0x11188c34f0446088,0xc4663053b82ca6f0,0xb18bbc8c4002030,0x7b0d0ca8ca670a32,0x97ca570a30a31194,0x9e1462a8c4652385,0x1c5188ca3f1c8c45,0x2311446080e28c47,0xeb00f620839b8560,0xb028e3a151451546,0x2bb1470d51dac63a,0xf231000023051bc1,0x6090854465178e46,0x23118811e3c851e3,0xe7929b169873188,0x98bc467b1041c9c1,0x2e13046242097046,0x488e08c08e422394,0x12c4651392493a93,0xac11c846250ff231,0x50b8283c140e002,0x7fe2304842a4fb93,0xde09e77dbec13bf8,0xf209d7e79188273f,0x17d8c4f79b3dc4e3,0xac627b271c9bf26d,0xc28e135e14709a72,0x67c99704b149e513,0x1788cf620838f825,0x8caf2c3dc12104b1,0x47c4e73d9ecf6733,0xdcb034790931fc93,0xfca2fb25fc97725,0xbcf64b39ed13d88c,0x95f255c94f44f729,0x28e49f926e4979ec,0x927e793de6cf6fb3,0xde6cf79b3d923f13,0x899ec479b8d9ec91,0x7c1e0cf6eb3de6cf,0x67b3dc7ff733d9ec,0xf638b9ece6327ca7,0xb183cf67b119ec90,0xf3d9ecf729ece67b,0x135cf67b3988ee20,0xf9ee53d899e7b241,0xc4647f9ece623388,0x2e7b944729ec33f3,0xd9cc620be400c11e,0xe016001018242036,0xa323bc28d47c851e,0x3eb1c8c462311736,0x80e08c620461470,0x4614714623239c12,0xd47bb00f71ffdce0,0x8387825c16090825,0x8a28aa3141714721] := by decide +kernel
theorem a7 : Q 56 [0x39349f9068,0xf81a7c08c0a7e288,0xc105c345c02c7263,0xff23105bec1a1e0d,0x7023067fc11820b,0x867b805c33bc4667,0x38e4439e29188b48,0x2038eb18804a3882,0x108e069782c11d0a,0x8a28ae8aec0fde1a,0x667f32aa66fb32ab,0x2b227fba63b6534c,0xd76596667f2627f2,0xc998ea997ec996ea,0x995ec994ee993f69,0x92e6991ec990e5f7,0x974eeb2eda54fb2a,0xaa49f86cd55d74d5,0x5d74c7fe4c77e4c6,0xf319c4662f88c166,0x2b82cbe7e1973f14,0xb88f86a3e447c351,0xce0e23f9a8f86232,0x7dc93751918ea320,0xfc8371a3c6871188,0xc4623118ade2314d,0xc462311891e23103,0xc461f788c307313f,0x994c4730fcc3730b,0xcc27307cc17303cb,0xdf2e5cb4f2c5cb07,0x2b5ca97299ca2f27,0xbc92f23bc8bf21fc,0x617179c5b7165c4d,0xf12dc72603f21f60,0x2ffc17ee0446092,0x82fbcbe72f7c16df,0xe7c39e1f6393df2,0x7b89c2a3c72013ae,0x7b249c422dc41dbc,0x8171d9c4a0460bd7,0x3d88cf6a38457851,0x894bcf961ee09281,0x3dcf67b3d884e7b9,0x606bf2505e3977e5,0xdb8058c4baf873c6,0xc002230434174e5,0xcf972e04609df3d9,0x71e1470b870a3839,0x796fe5bb82dbe1cf,0x873c60c627bcd9ef,0x71d63100f620839,0x7854677961ee0928,0x54f67b3d88cf72c0,0xd5e1a0b67d4b5f14,0x80001182d5e0b041,0x1874465a787d8c18,0x5188fd64a6c5a61c,0xc520139e0460b473,0xd8820ebe25823260,0x8c484472811c1192,0x2311967f04604623,0x2cdc08c466324927,0x52758239a82cbc16,0x5938058e5de46200,0x58fc0608a30ca8c,0xb1705878277c5118,0x51c11851c5188e51,0xc8c428c47eb16905,0x470463100f62083a,0xb8560b0451855476,0xb14515d15471470d] := by decide +kernel
theorem a8 : Q 64 [0x72707f23,0x105c3ae0460a0f14,0x460170e0700b86ff,0x88cdf70c8d3f28c4,0xdefe462268794fc0,0x80c10d0c9a0e65b8,0xe46231188b482038,0xeb18804b78820f9e,0x1582c10d0a8a28ae,0x8aec0e7e1a31d791,0x880267f11c160908,0x54466578e4623118,0x811e3c851e31db92,0x9b16987318800460,0xde73d8820f8e0970,0x98242097046488e0,0x8c08e42233182588,0xcddf249275275823,0x908375cdcf371c62,0xb875c1b7e0a0f82,0x304170db700b9288,0xe50c8a7e27f8c4da,0xfe4620da70267f11,0xc06086864cff329c,0x72311882c7f1e45a,0x4101c758c4027fc9,0x671041efc2b06271,0x60b8e21a2bbca151,0x4515d15d81cbc361,0xf5e653248282cd0,0x603ec744664fce61,0xe10e524a6c5a411,0x180e371474c4c139,0xc21c87b8088e1b3e,0xc047b7908248223,0x8230603ecd49249d,0x49d4111c1183e88c,0xc735119b2e088c1f,0x4105a8f904060b7d,0xa20b363cd8704162,0x88c1058a23041628,0x2c466bf83682e504,0x6ef2080c5045045,0x59a2822ba0da0b3,0x25d1e51873c5a410,0x18b483e80e262ea0,0x80c54510510511eb,0xd194514514574574,0x5058a2ba0b10fc57,0x45058aec219aefcc,0x21c35be4808b016a,0x83ec34cf7323e730,0x870870864a6c5a41,0xe9c218255380f98a,0x321bee4253e03012,0x35e1ace08f4f2104,0x906022386af83ec8,0x4924111922327527,0x50438f07d07d1198,0xc1f4d57353c02d46,0x6a38c4170eb834fc,0x2c08c02c511820b,0x80b119a6e1905b2c,0x62ef23100080c05a,0xb0d0c82cc871c8c4,0x62311690407351ee,0x32378088820f3e15,0x82c10d0a8a28ae8a,0xec0582c38786c35e,0xbccd6490114190ce,0xf1199cf3986b8738,0x2324e6288c139c35,0xc05eafb90f701809,0x9f2104470d2f049,0x602238230447046,0x492488c911822324,0x46088c1f41118223] := by decide +kernel
theorem a9 : Q 72 [0x456e9e5e08a08a,0x8aa8368a08a0a27,0x93a2282283e8ac50,0x4562a22ba8aa8828,0x822aa2ba28a28a2b,0xa282dd3c5c5058ae,0x8a0b1652988dd65b,0x1d88c26233c7c463,0x311cb2d92d80c060,0x31060c16d80db01b,0x5d3c5e036bb11441,0x80facc060228a77f,0xc160ac1b41b4106d,0x74a6ec41ea389c54,0xe3b7426eecddd992,0x7878a49a292292a8,0xb6922922a27838a4,0x8a4ba2b248a77fa2,0x29249249a4921ba4,0x9549d49249249d49,0x749349d5d6593a93,0x294c4afe4e65b39a,0x2ce65b398cce72aa,0x77bb2ab2ab26da6b,0x2777b2ab2eda0b65,0x557554d54d74d559,0x6ebb294c49fe4b63,0xb3184cc63331ca23,0xb7763b70723837bc,0x6a0daf9a82ec35dc,0x3b21d65066798fe6,0x278e4620b671c8bc,0x82573c2adc620bff,0x77381183b7ced73,0xb3e08c13b1d4675f,0xc2a9c1d6ea33abc1,0x99e7539d3e0131e2,0x83f7825c1609281,0x43c5145115c59607,0x6f21301f92ebe1cf,0xd4b5f779d7974adf,0xd4aaf7793a5ce8fd,0x4e8739ff574e7739,0xbdd399cc7f313ce5,0xf395f5287c987059,0x1be0b215c7e71abe,0x5d75d75d65d4507d,0x75d444fd65d43afd,0x6507278058118058,0xa2300b82300b80b1,0x1ca23b7763b70008,0xc10161905998e1f,0x630629188b482039,0xa8c40444107df12c,0x1608e85451457457,0x602e1a31391f9188,0x9a1e53f00da782c3,0x5bc4842a687997e3,0x91882fff1e428f07,0x83188c49e45a63ac,0x620140e4bf92ee20,0x83eb825811838fce,0x3738be08c551c235,0xc28e4223318389ce,0x1f385e13048412c9,0x249111c9d6074f21] := by decide +kernel
theorem a10 : Q 80 [0x954ca55329,0x54c82ecb41a994aa,0x4920598006924818,0x1242a080210209ab,0xb361e705f268ecd0,0x9ba93364648a0921,0xa0a2884514513d7,0xd1089e9e8505115d,0x45040a6a2086d10,0x91463e7299ef93d8,0xecf67c39ed167b49,0x9ee467b5dc66d65c,0x665b0180c0620c18,0x2da7bf9eef1906d5,0x4f6f8c836bacb968,0x2ec65144180dacc0,0x407011453d5e0b01,0x6d041041b5d29ba,0xbb51c4cb63b7426e,0xaedd9493d9c524d1,0x4914916d24524544,0xf5f1491497514452,0x453d5c9249249255,0x34927524924d2492,0x757492757597294c,0x4d7e4e65b39a2ce6,0x9339c8ce63310800,0x82c10d0c83d3c00,0x48b04341e8e0124c,0x49304342a493e94,0xc4cfe7d55fa8b398,0xcfd91fa79f9228a0,0x8ae9a79782a8a0da,0x2822922821b14960,0xda28368a0da29249,0xe1e092c904904362,0x92dd3bdc57451451,0x5d15d775e446b32d,0x8ef509eb2ea33d65,0x44b489692008ac20,0x1a49255322821249,0x54a92824aa540a10,0x345741a951458566,0x25ff308ee109c32e,0xa338652450512282,0x8a2793a45145144f,0x748a288a0a22ba8,0x15454410d8a8821b,0x489dde8a28a31f39,0x4cf7c9ec767b3cdc,0xf6133dca7b199ee5] := by decide +kernel
theorem a11 : Q 88 [0x427e,0xf9b09b09bcbf5df4,0xdf6534fd73f3cd84,0x266eae88cdf4c66c,0xb098e139c3ec3e9f,0x8f0eefd31ebec263,0x31fa6331ebaea638,0x4c7e98cc692752a9,0xa0854a489695495,0xda152896896912,0x8215d15d02825c22,0x8aeebcdcd67731dd,0xce5b984f519dce54,0x4b4896925403684a,0xa4954ca428212552,0xa912824aa541a2ba,0xd4a814214585662,0xcff308ee196109ea,0x3386549249247dba,0x1923e7d24424aa4a,0xa428232a51450441,0x4c720760fbf12809,0x9ec66254ea492a99,0x4802123edd246b14,0x10806c34aa552450,0x4954a834505ba7d7,0x805a05aacb02805a,0x14594a6237596c76,0x233e9c4613118cc4,0x72a25a492a99480a,0x123e7d2553291228,0x492a4a0986954a83,0x49741a9504835124,0xc253163f98557096,0xe1459cc670ca48a2,0x822ba08a08b08368,0xa48a086c506d141b,0x45841b452493d9c1,0x241261049628ae8a,0x28b08a4b15d775e4,0x46b32d8ef545ea93,0xd647aaee7b05b4f9,0x73e3e032d065b2d8,0xc060301b6120830,0x180c418228b05808,0x2082ea4dd879c17c,0x96c76e84dd91babb] := by decide +kernel
theorem a12 : Q 96 [0x1d0,0x28304745a0006c06,0xd815908544209104,0x8412e7a2825c228b,0x2115dd7981f8e063,0xb8180dfa8ce070f7,0xc0cfdf081b806881,0xb900ac1a01a24820,0xac000c820358a208,0x1904182b04368178,0x6e562e3f21b1dba3,0x30dc3de1be588400,0xae0300000a0c10,0xd0c8048821a1582c,0x28b0d15df4a623e,0x7d1dfa13d467ecbe,0xca90274ca5532954,0xc8365a0d4ca55255,0x2550828692481812,0x42a080ac108104d4,0x7cd958b7fc9a3b3,0x796e8ccd87bc0002,0x408046040fef00,0xd02830086a0ac402,0x30a73983b880bc01,0x7cf63390f7c3f3c3,0xa000057018200050,0x60819c41a091040a,0xc0d8a1b81536054d,0x658a2c345f4a6237,0xdfa3bf500fd467ec,0x3dfe84c3a0002030,0x4343200028300048,0x821a1581b1601458,0x68ae9a803fa5311b,0xefd1dfa13d467ec3,0xdfe9ffe89692a994,0xaa49902848ff74ca,0x3fbd255122849555,0x9695255d4fe74a83,0x52a95551282a8121,0x124c25316bf984b7,0x96e1015ce633865] := by decide +kernel
theorem a13 : Q 104 [0x14a,0x18e03a407480e901,0xab6a17e03a4060b0,0x1bb6d34d34eb4d2c,0xba5575d761ef298b,0xef13bcfef26b98e5,0xc731c3de63977e14,0x2ddd84d84d42bfd7,0x7d37d94d65a14e6c,0x284fbbaba2374468,0x4b9b6b86139a11f0,0xfb0fa843c3bbf758,0xd1e347f4c70fa633,0x1ebaea6331fa6331,0xa0ffe98c91457436,0x83782a8a08a0da28,0x2292292c1b450436,0x28368a0da4a0ae09,0x2c52490490458457,0x4534d14515d175e4,0x46b32d8ef55dea13,0xd467aca896924950,0xb2124954ca42821,0x2552a912824aa541,0xa2ba0d4a81421458,0x4a623e611dc32c21,0x3d4670ca48a0a245,0x5148a28a2827a45,0x145115d40aa2822a,0x2086c50422023294,0xcf7c9ec767b41dcf,0x6bb3d84cf6333dca,0xdaea0de08a08aa8,0x368a08a08a0a288a,0x8ac506d64504574,0x9545249049045545,0x74574575d417c574,0x574584514515d175,0x2988df65b1dea833,0xea13d467acb2d92d,0x80c0620c180c16d8,0xdaea0bf01b43701,0x762288368ae03018,0x2a08f01145808368,0x20ba537621f51c4e,0x39f1dbb10fba1377,0xf64a0ae2921b1495,0x45b4914914915141,0x3c525d1592452454,0x11d11492752490d9,0x2492a93a93a92e92,0x692e926924924ea4,0xca53177f93996ce6,0x81f9cd1673199ce5] := by decide +kernel
theorem a14 : Q 112 [0x740a0c845b0a23f,0x1b01b6421581,0x50098448412e014d,0x367a0516420964b4,0x31f5e606b3818ee0,0x68bd639781a16f03,0x94228e0090570360,0x1a01a2482b10000c,0x8111780515881980,0x1060ac321b44fc37,0x2b189f90d8edd8e5,0xc3685786e54aa652,0xa994aa641b2d06a6,0x52a92a92a80ae049,0x240c09215040102b,0x40826a26e6c5ce30,0xff268ecd45bb1cb9,0xb280004000821ff0,0x450ef0821af0014,0x110d403700102485,0xfc29ce60ee225f11,0x67b8e5e214f250e8,0x15c0608001418,0x3d3600093440ac10,0x50dbb02a6a20f036,0x1514586857d2988d,0xf7e8efd449f58e5f,0xd427fd95321b65a6,0x52b6a23e92491171,0x24887a657aaa20e,0x9905d96805a6521f,0xe97aaa05d81248a1,0xce820092c204194a,0x6a343dd47d32d8ed,0x468b51aed4728840,0x34002b82c10043bc,0x34128c0873c0040,0xa9b0424d3606c427,0x5350cf249d61a15f,0x4a6307f3e96fd459,0xcd27ea11feca8969,0x2a994aa499028490,0xdf4ca435d2551228,0x4954a92aea867a54,0x1a954aa255d50409,0x89261298c0fcc25,0xb84b70a2ce6bb865] := by decide +kernel
theorem a15 : Q 120 [0x41,0xb651af4aa4903024,0x4b25a34e95492544,0x15854a2592d16744,0xb0496ea2ae896912,0x81ae900840821b05,0xf37359dce5b98eee,0x613058cee72a25a5,0x512d2a8969510cb4,0x42954aa652481812,0x552a954a83606c1a,0x9548941004204186,0x5223f98658477084,0xc163386525a34eaa,0x2fea92d576d75525,0x92c964b86d84964b,0x25ea4b84970bb092,0xdd74887e652996c7,0x6630998c66639532,0x1b46bd3295b51a74,0xca49081245dd3295,0x4c820b96805a6523,0x3e954aa5417606c0,0x2d2a922826d00420,0x4194a6a321dd468c,0xb96c76a309a8c66a,0x3955463d95595593,0x6d35945dd955905d,0xa0b65567564d875d,0x935d35575d94a68c,0x3f25b1d98c266319,0x98e54922fe924917,0x74904915f491453d,0x245048181220a639,0x1281d845bc04cf63,0x312aa8b3b2ab2ab2,0x6da6b28afb2ab2ed,0xa0b65557554d54d7,0x4d55d7652990dfc9,0x6c76630998c66639,0x55455d955955936d,0x359453d955976d05,0xb2aabaaa6aa6ba6a,0xaebacb94a6433f25,0xb1d98c26631998e5] := by decide +kernel
theorem a16 : Q 128 [0x25532954ca55320,0xd968353295495495,0x4206524903024854,0x1004204134b66cac,0x8cfe4d559a137466,0x6c8c000040630206,0xb011080049310544,0x35054208c29ce616,0xe23ef1167b19c91c,0x2d847bc000426080,0x45188eb8819c404,0x5181874c08f39acb,0x88c10236e8a30f4f,0x46529916fca3beab,0x3bc26bb19cb232d,0x8ec0a68141060a0d,0x2834120586c0ca2,0x2805116614114514,0x116d24a64aecf713,0x25564a2c95d93232,0x4b720824475c2816,0x23412870410986c1,0x643643412983d306,0x28704267b1983230,0x51cf04b621000101,0x821a190001418002,0x44105821a1514586,0x8ae9a8e3fa5322bf,0x9f477e84f519fb23,0xf51bf4cb2cb4ca55,0x24900424caacb4ca,0x55322ea9906a6532,0x6b492288c5242a08,0xa10a29a5334b645,0x3c39e696cd0988c6,0x66ca896924aa6526,0x40a1246dd2753295,0x448a12552a9544a0,0x89d49741a9504835,0x124c253227f984b7,0x96e1039ce633865] := by decide +kernel
theorem a17 : Q 136 [0x836954920,0x6048969549254415,0x854a25a2588512d2,0x2496a84010810417,0xcdcd67735ddcc777,0x34582d77739512d2,0x4aa4a88a8852555a,0x9240c092a954aa54,0x1b0360d4aa44aa82,0x84083094c8f7e6,0x19611dc213058ce1,0x9506d25532924204,0x9329032d00b4919f,0x4aa552a0bb0360d4,0xaa4892d040108106,0x529a8f951a42e5b1,0xda8c26a319a8e549,0x249241209244244c,0x814c72176076120,0xf08b3daec4a89692,0x49202849329244a2,0x1255035241024224,0x9d6129c7ffcc349f,0xc25b8694739cf7f0,0xd24e11ef00122c12,0x10a8001b05d60564,0x21500900d74c2609,0x825924c849748df,0xe607e381aae068b5,0xd8ce07238196d102,0x92903802c14586c1,0x6d14500c24104198,0x114514125764c3ce,0x8f24aac94592bb26,0x46496c4200020300,0xa0c10d1e80488,0x20b04342a6a3fe28,0xb0d15df4a646bf3e,0x8efd09ea33f65f65] := by decide +kernel
theorem a18 : Q 144 [0xa4,0xea28aa0b8503d125,0x4071491494454ffd,0x1151453f72514497,0x5145108a2114532f,0x94a67b4fbcf7833d,0x96cf68b3d8ccf696,0xb9ee54ca7cecb4ca,0x4f7d249024249eba,0xa9e7a652a9947546,0xd09e3a65277e9dba,0x491d510924510914,0x4245194a69d7a74e,0x48be0cb65b03fc26,0xbb19cb29220248a8,0xa29cfa2281700493,0x2224928924a29cbc,0x44505930d4514e3e,0x5299edd67b2d9ec2,0x67b199ed24f3dc8c,0xf69c3929bf8a486c,0x525516d2454ddc91,0x491514dbc525d159,0x253671491535f445,0x2752552752492492,0x49d75433c9749349,0x74934d249249d499,0x4a6487f2732d9cd3,0x573981ee73199ce5,0x2534f1494d1c5245,0x24524525d16d4533,0xf149151149153372,0x5d4532f249249275,0xa49d49275249749d,0x49d49877ca6483f2,0x738adce68b39c3be,0x73199cd2cf4c9d31,0xfb5317b5db5db5db,0x530f05bb682ed76d,0x4c1ddd750dea1b75,0x96ebaebacb761df2,0x991ffcc56f1f798e,0x2af31c3be6319a29,0x7f928a5ee4a24a24,0xa273252ef4494652,0x753da5ce4a24a24a,0x5be89ccf696b9ec9,0x3dca488d1451399c,0xd1451399ce34744e,0x68a27344e68a289c,0xd139a273451399ce,0x544e689cce6967a2,0x7339a58e89cd2bf4,0xadd2af4a9d5694fa,0x52e9479cd28749ff,0x549de5d596937a4c,0xe23497c4673495d2,0x692788d247944691,0xf9cce67339cf7f1b,0x399cce6638c1ce69,0x3399cce673319cd2,0x3739a4ce67395267,0x348bd227487ce663] := by decide +kernel
theorem a19 : Q 152 [0x29ee28a4a9,0xde29229229229229,0x2a9248a4bb0fb820,0xa81e2a1411451450,0x6d254e7262e7257f,0x924b64a2c9199297,0x7932c537e322daa6,0xba99f190559682ec,0xb41365b14c782dae,0xc05d80bb01919782,0xc0620c1808a2c16,0x2082083682ea97e,0xec5ce4abf25b2dba,0x137466eca8846180,0x8ba1c7145048a012,0x4c84924924930915,0xd261a48aea2b3253,0xf944b6884d119a29,0x3fa32a3293103c3e,0xe48a232f44145148,0xa76e8a28a4514492,0x4944952dd125d44a,0xa492022884514c3e,0x3e7299ef93d96cf6,0xa579ed167b199ed2,0x6f3dcaa53a93e4c4,0xeac3ee8a92e8928,0xc3ef0e3928a28a2a,0xfa28a77e9fba29c,0xfa28a28a2a47aa8a,0x2a43a80e9e7a28a2,0x877a28a29b7a28a2,0x7afa289e9e8a67f2,0x94c927e547f71821,0xe135d8cd2e7499e5,0x949448a01445828a,0x892494812682494d,0x9c924925477049a4,0x92a3792493a92091,0x5d44a67b7da25b44,0x268a8ce88cd1497d,0x194517514542820c,0x149501c5149517c5,0x24545100a22a1450,0x4514514506d24a64,0xaecf71324b64a2c9,0x5d9292b93282a2b8,0x2a27a88e08ac8228,0x2282831411543f05,0x9154375542f04550,0x9c14541f445451b5,0x14411451451454d7,0xc514515337b53079,0x4a6bb5d923f132d9,0x6c10709a5be93965] := by decide +kernel
theorem a20 : Q 160 [0x4a93e2,0x922922a88e4ba2a7,0xbe48a892c9249553,0xc9155472612553f4,0x4554dc924925aa49,0x24c24930929bf924,0x927b3924c24a69ee,0xa63e4c3f32accb65,0xb047d16bb19a5fe9,0x5bcb28a4aa5e2922,0x922824ba85649145,0x15084820a4801450,0x283692a93925345f,0x6496c9099233252a,0xf2654452490292ea,0x31038a4a22929129,0x12492493a92492a8,0xf824d249535c9240,0x249049298ba25325,0xff944b68ca8a2d11,0x9a2953a32a25a495,0x480b6aa214954924,0xc92a0b8492a12aa8,0x25d53bd4cf081a81,0x21b081a892534784,0xa64bbf30cb084e11,0x9a5eeab865545c52,0x4524524524524487,0xdc1052400a28141b,0x492d932b25bf924b,0x64a2c9199294f932,0x928524024ba89228,0xa2a2494802492412,0x6924aa1e49248245,0x751299ef944b68a2,0xd195119a294ba32a,0xa0e2a2551512a8a0,0x9360b69229289545,0x244525c104142a40,0x51581454ddc5140a,0xda4a9fe4cac967e,0x492d931eb9233252,0x8f26544514953bc5,0x245245150a018482,0x922a14114514506,0xd25764c3ce8f2496,0xc94592bb25287265] := by decide +kernel
theorem a21 : Q 168 [0x10,0xaaa1640410452564,0x7899152a854aa254,0x451145428aaf7c16,0xa08a28a494c95d9,0xee26496c92d920a3,0x92bb2650000100b1,0xf8016370b0455971,0x8ea0a80104090a,0xc29c75c2dc2dc04f,0xcf6339238b17a25a,0x4aa652a92640a125,0x89d32961f49544a2,0x10352a9554941024,0x2249d6129938fcc2,0x5b84b70825e7349c,0x3292b0b8a4aa2922,0xac1e4aa2ac0e49a2,0xda48a8abfe292afb,0x8a4ea2abde4ba8ab,0xce88a4924ea4aa4e,0xa4aa49249a4ea49a,0x4ea4924ea4ea4ea4,0xeaeb2e529937fc9c,0xcb673459cd767357,0x7ce72aaaebb2aab9,0xecaacab8e6ab7e6b,0x2adbab5ecaaad3b3,0xaab3eacbb2aabaaa,0x6aa6ea6abaeaac7c,0xa5326df92d96c18f,0x45ab0e9396510800,0x15c160868642afe,0x1a091608e8641a0,0x9102b0d0ac260561,0xa1524927525df4a6,0x4d7f3e96fd049ce6,0x33f647e96d12d249,0x24c8142492aee92a,0x8914225540d44a08,0x121124c25398bf98,0x6627865ff8556f39,0x8ce1983c515224b2,0x4924914130c254c7,0x445529d44f052255,0x149145559c914555,0x7c1268a2aaae48a2,0x82d200924120a64e,0x8c44e4c7f28ca896,0xd109a233452bf465] := by decide +kernel
theorem a22 : Q 176 [0x4b77a4caab73a4,0xcaa8021255265549,0x9556df40109235a5,0x9dd0a0842b2b07ab,0x8e80ad0a82145356,0xd736564fff2696cd,0x2daec666ca8a1495,0xb3e2645256c74850,0x28b20208aa0248a0,0x8a2ac0f058282292,0xbb261e747924b649,0x6c905bc95d932a4c,0xa4924950d2482456,0x274124b5fa495449,0x21240a61f60b616b,0x705b00af9ec66254,0xcad5eb53a4aa6524,0x8409235a54306058,0xfd2467d2a954a82e,0xc0d8752a92282008,0x4083294c9e77dad3,0xeb4b96c760cf84d7,0x6339654cb2cb4ca5,0x52491ac0210aceab,0x47a641a994ca4ca1,0x5109215040508514,0xd299a5b277f934b6,0x6a2c463336549249,0x24924122adba0925,0x5dd14124aa249081,0x4c720b60b6168700,0xab9ec66254b3fa49,0x2a9259dc12124ca5,0x95d228858dd22b0f,0xabfead7a0abfa4b3,0x7aa9144208848a32,0x94c9d7e4b65b599d,0xc60cb829ebb8e1e5,0x952cbe924aa49902,0x849329657448a112,0xaabeead3a06a4aaa,0x8941024d0a924984,0xa64e7bee18e9e12d,0xc2b27ca8e338626f] := by decide +kernel
theorem a23 : Q 184 [0x12492492358495,0x7744249549549514,0x10804420531c81d8,0x5cfc04c2e1e7b198,0x9512d24925532010,0x9248504249554941,0x141a81a286dd5cd,0xc1aa9559628b094c,0x47cc23b84270ae5f,0xa8ce19532cb2d32a,0xd4924204954ca553,0x20ba9906a651ad2a,0x1a060490a8200840,0x82694cd5c9d470e7,0x9a3b3426a3199b2c,0x2b8f9b09b09bebbe,0x9beca6ae2eb879b0,0x9baba2337d5c1cd9,0x618556f319ce1f61,0xf41878dfbafa6387,0xd3198f5d7531c263,0xf4c7e98d2d5ecad4,0xe954b3fa4b2fa245,0x912d2a89692540b,0xa854924b585d5d74,0x4b10a25a2592c941,0x242249287f9b9ac,0xee65bb996ee60bfa,0xec67739512d24aa4,0xcaa2085255329240,0xc092a954aa5555b9,0xc1b0360d4aa44a08,0x21020c253285f98,0x658477084c163386,0x54cadfeb7ba64165,0xd65a641a994aa4ca,0xa92102492060490a,0x820084082696cd95,0x941fc9a5b3796e8c,0xcd9512d24caa932a,0xadbe0110a492a92a,0x85042255555cf412,0x552a05080a10a2c2,0x53281f9865ff8626,0x784177d679786267] := by decide +kernel
theorem a24 : Q 192 [0x89692a9,0x94aa652028491e74,0xca467d3292228c52,0x552a4ea9506a552a,0x952754a8352a0908,0x92612994bfcc25b8,0x4b70a2ce63386555,0x77f65565564db4d6,0x51e765d6417682e1,0xd765557554d55d74,0xd55d7652994afc96,0xc76630998c666395,0x55ddd955955936d3,0x595d7d955976d05b,0x2aabaaa6aa6ba6aa,0xcb75d94a6527f25b,0x1d98c26631998e55,0x576f65565564db4d,0x6575765d65db416c,0xaaaeaa9aabae9aab,0xaeca53291f92d8ec,0xc613318ccc72a4bb,0x3a496491e7492ebe,0x922baba490488481,0x816053128e40ec2e,0x9e0267b198952491,0x2d5a28212492a896,0x950086c2a512c964,0xa080a2142115d10a,0x258a2ebcdcd67731,0xddcc27735c7f519d,0xce544b4924a80424,0x924aaf4504249525,0x405081a2ba0d4a8,0xa2c25311f308ee10,0x9c32ea338654aa65,0x2a994aa641b2d06a,0x652a92a92a840924,0x818124c8a8200815,0xa04135747365651b,0xf268ecd09ba33365] := by decide +kernel
theorem a25 : Q 200 [0x5d045045045541b4,0x5341b45051445045,0x58368ae8368a08a,0x492c4b82a929cb82,0xa9208aabac478ae8,0xa68ae8a28ae8ae8a,0xe8aeea5311c4cb63,0xbd427aaef55deb28,0x7400040608c43864,0x30fe001410c80c04,0x4411d0c3bc058b04,0x3402c51767e311ba,0xe2a71d88c2623883,0xc47b311b01ec37b0,0xcf6aacaac9b69acb,0xbec2babe82ed05d,0xaaaac27aa6aa6b08,0xee9aabaeecca653f,0xc4e2a71d839e1388,0x3e20fd9ece6b2490,0x114180b07f016088,0xe306f182f92122c3,0x506088ce7183c87b,0x80c058278c0f82c0,0xbc9412418088e08c,0x111c119248223244,0x623603c91188d807,0x8230446230d3d7ff,0x5fdc16bf7afce235,0xf7c460b5f5c16239,0x57cf5f1d7bfe57b7,0x11a8c46a311a8ed7,0xeb1198e30711ac5e,0x9c3a8d1cf51af5eb,0xd3af3f288c462311,0x88e51198c4623119,0x8d7975e3c47288ca,0x3f99a5532954ca55,0x320d9683510d94aa,0x652a994aa641b2d0,0x6a21b319ba490302,0x4854100420413653,0x6529df93476684dd,0x199b2aabc3b2ab2a,0xb26da6b3367aecec,0xaac82ed05b2aabaa,0xa6aa6ba6aaebb294,0xca6fe4b63b3184cc,0x63331ca9525aefe9,0x54a92d7774a82aba,0xbb7a552481815c52,0x4991106100d21504,0x10a904186577985,0x6708ee109ba33865] := by decide +kernel
theorem a26 : Q 208 [0x8408401018006,0x28300048821a1,0x582c10d0a9ac678a,0x2c34574d631fd599,0x54fcfa3bf427a8cf,0xd97d957a994aa652,0xa9906cb41a994aa4,0x921000d249030221,0xa42a080210209ac5,0xf9a5305becd1d9a1,0x374666c8c062dc00,0x1018808a28046041,0x50050620a886a1e8,0x4110c2fc29c2a3e0,0xee315f0267b19c91,0xc5efc000084c1000,0xb1ba29cf888eb880,0xd78808a3026f1811,0x7705b2e230408a31,0x161fe52996c76c53,0xbac1d709aec672c8,0xd82fe40058010088,0x800c56082088615e,0x14e16e3ae16e04cf,0x6339238bdbc82080,0x94382082c760b01,0x6094c175823b0426,0x48cc19182c1382c4,0xf801d002001600c5,0x6011104128610443,0xef0a71d70b70b70,0x267b19c91c607d12,0xd25496cb4ca55240,0x5097acb2d329535a,0x4894424aa549d52a,0xd4aa44a14340908,0x926129950f0e7c25,0xb84b7084ce633865] := by decide +kernel
theorem a27 : Q 216 [0x4b64b603,0x180c418305b6036,0xc05d88a20c060228,0x368a2c041b410410,0x6d74a6ec41ea389c,0x54e3b7426eecdda7,0xdc000080c024282a,0xab0000641e407d,0x883221a87a104010,0xc37c889e156f2583,0xb813146724717ff0,0xc5b801d175042b88,0x31ff01b60b6422,0xd0091048412e0b04,0x7412c516422baeb0,0xcfa955f2f8cb63bd,0x427a8cf591eabfb8,0x4121400580082a,0x63de030086a1e8,0x4050ac29c75c1dc9,0x604c919c91c5fbc0,0x63bc002880435064,0x1058208021985b,0x9e38eb85b8131467,0x24717e700080c023,0x1ce832000100b00a,0x40832010cc637e4a,0xe3ae0ee72c519c91,0xc5f7e40a04038341,0xb182082082c161b2,0x1b21a0f8c1e9823b,0x42648cc19183282,0xbebc98601c0a0820,0x8231af058c43c160,0x2c1f182eb0476084,0xc91983230583f065] := by decide +kernel
theorem a28 : Q 224 [0x89692a994,0xaa652028494874c8,0xba467d324e922284,0x954a92a03921b06a,0x552a9527524360d4,0xa92484493094cacf,0xe612dc2cdfc28b5d,0x8ce195566ded5595,0x5936d359521d3d77,0x6d05da0bb5555407,0xd9aabae9aabaeca,0x532b1f966bd560f3,0x84d76339658cdacd,0x3c665b0180c0620c,0x182daccfb32f1905,0xd8ca288301b59060,0x228aa1bc16020da0,0x836820dae94dd5da,0x8e265b1dbacc7bab,0xb7654ea492a994aa,0x64021249556a557a,0x28212552a954a92a,0xa081a286dd06a541,0xa286dd417c1aa955,0x9628b094c470ffc2,0x3b841df85987d577,0xcacbfb2ef6aacaa,0xc9b69acb26ec87ab,0xebb682ed555517d4,0x2f54d54d7596f355,0x659dd76529957efb,0x2d8ed95f655d76bb,0x96505d0450450450,0x6d14114d05945114,0x115d04506d14160d,0xa2924a84e0920926,0x82a8a2ba28a29a2a,0xa28aeba2ba2bae9e,0x2fa94c47d32d8ef5,0x9eabbd647aaed12,0xca7a651c564fc184,0xa2948748a64dd229,0x1451451451451507,0xd106220db0188a32,0x94cf6bb3dc4cf63b,0x3db25e7b099ed767,0xb9613ec42b281252,0x2c93a8c828a28b23,0xf1188a645d22990f,0x48a4514454514652,0x99ecb67b5d9ef067,0xb2d9ec267b5d9ee5] := by decide +kernel
theorem a29 : Q 232 [0x16d559cf8c836a,0xacd3c64176332d80,0xc06031060c245060,0x36b20c0451545782,0xc041b4104106d757,0x6ecec17132d8edd0,0x9babb76555787b55,0x65564db5a2735965,0x3d954360bb416caa,0xaeaa9aa9ae9aabae,0xcb3b2bbf92d8ecc6,0x13318ccc72a65568,0x7d329955a174c835,0x329549240c092481,0x81242a080210209a,0xbb34a60b7d9a3b34,0x26eaecd954554564,0x6030111060c8955,0x132fe814ca3c8082,0xd07822340e088830,0x4441a89f20311382,0xbb04ae70652d8ec1,0x982bb06516d25b3,0x6f1506d759778a82,0xec54564fc1065a0d,0xae830167fc18cfb8,0x31060c418228aa23,0xc16020da0820836b,0xabb74adf95665b1d,0xba137576eca10683,0x67bc041c20141b3c,0xecef88107020c20d,0x6020c410400a0c4,0x4189682498208082,0x24b5776c3cf6aefd,0x8996c77684ed950a,0xaa16406030564525,0x99f44a4514511502,0x28a2a87f05808a28,0xa9ffc160a2925325,0x767b89925b259d72,0x5164aec996336b39,0xf1996c0603018830,0x6036baccbc641763,0x28a20c06d641808a,0x2a87f05808368208,0x20dae94dd5da8e26,0xce3aadd09babb765] := by decide +kernel
theorem a30 : Q 240 [0x208a0,0x8a08a0816180da28,0x22c045145160368b,0x1b40a6c07d1603e,0x8280208045889c5e,0x4594b63b142628cc,0x5693c5949145d410,0x6d745d4115a77141,0x69bc506d16106d14,0x1b45249045749259,0x208a28b08ae8a28a,0xe8a2c22bbaf32acc,0xb63bd427a8cf5691,0xf5945045140248a0,0x828544a141043628,0x20534107d141028a,0x524a64f288ec994,0x909923325a3f2659,0xec645699e320ab2d,0x5d96826cb65b018,0xc05980c24106031,0x60c045160b01041,0x41b4175a5f761e7,0x5f25b1dba137466,0xeca48a0825105145,0x14514522aa22822a,0x20fa88aea07d1410,0x8a21194a67be4f63,0xb3db4ae7b099ec66,0x7b68dcf72a25a4aa,0x652480a12f532954,0x912884954a93aa54,0x1a95489d50409089,0x2612995ffcc25b84,0xb70a2ce633865693,0xda4775a3f7757757,0x7577595d65b46e23,0xd5dd547b33188d46,0x239637a9cce6a339,0xa8ce6d1782f77aeb,0xaeba98f531ea63d7,0x53198f531ea634aa,0xb52a994aa641b107,0x6835329556a55329,0x54c83620ed67bc1a,0x99492060490a8200,0x840826c8ae6ca57b,0xf268ecd09ba33365] := by decide +kernel
theorem a31 : Q 248 [0x954c,0xa55329546b641b2d,0x6a652a994aa652a,0x8d6cb5ce0d968353,0x29240c0921504010,0x8104d889cd94b2fe,0x4d1d9a1374666caa,0xaf0ecaacaacb5ee6,0xda6b2d5bb20b65df,0x416caaaeaa9aa9ae,0x9aabaecab32c9f92,0xd8ecc613318ccc72,0xa4aa4aa49249ad71,0x248141250249235,0x81211910c444e1aa,0x71c8940ec22c1198,0x95358e9505d4a885,0x2a92b5d065a1d492,0x4d778883090690a8,0x20084082eb53eef3,0x2accb63b7516e8cd,0xd951acd6d73a46b6,0xb7d240048d66b49a,0xd7499400491ae5a8,0xad250040a0a415b,0x59e2b958af9658ff,0x22b1dda3315ca9ac,0x7492553290142499,0x48cfa65224509254,0x9d50352552a4ba95,0x6a54121124c2532,0xc3f984770b57f084,0xce63386549ab7492,0x4926514124922122,0x1206040a61a871c8,0x1d86abc22cf63312,0xb54ed4f9b09b09bc,0xbd5df4df4c66b52e,0x636a3da87344663d,0xd9baa8c466a8e531,0xc309ce1f61f5a7f8,0x65d75f6184c663d7,0x5f4c7a98fd31fa63] := by decide +kernel
theorem a32 : Q 256 [0x112d2553295490,0x1424de7a65378e92,0x245092a952754a83,0x52a9544a08121124,0xc2532d1df7096e12,0xdc213398ce1963b2,0x404106021b82b064,0x8283056830613018,0x6821b8683010d8a2,0x8a086c10436086c3,0x6dc782ca6237d82c,0x77ac43e0b0982db7,0x705fec1741141155,0x6d14114360da282,0x8a22ba0da2822ba0,0xda2824b77e0aa292,0x4a8ee09a4822baaa,0x20e2ba2ba2ba286d,0xd15d14515d15dd4a,0x6237d96c77aaef50,0x9eabbd656eddbafb,0x4d1586ed0d8ac362,0xb6e9db9f76d0dfa0,0xbb5b973436686cd0,0xdb2deebae86c37fb,0x29967efb8e7c7710,0xfc43e0f784ff7fbc,0xeedb6db5380681db,0x6c03618a0edb53a9,0xd493b5385152a2a5,0x450dbadc792e4871,0x1bec963b25c3de4b,0x992db6fd647fa5b,0x8701d203a407480d,0x5b5b7f0182c07480,0xddb69a69a75a6965,0xd2ebaabb0f7c90e5,0x9bc83f3fb8ecc70f,0x798c266391fc6a00,0x420d82c1210a80,0xd15922c104643dd,0x8108844288824209,0x73d267a243ecb3d2,0x417ab6ef3d04b85b,0x6f2492754db6ce09,0x72185b5f90b6aeda,0x7bb09b09bebbe9be,0xca6b68ed9fb66f0a,0x8ed7ebd5d11ba233,0x1c60f0c2b27a8cf0,0xfb0fad97c3bbf512,0x7d7d403e1f656c9f,0x5d7531b63ed8bc32,0xfad87b60ed7ffa63] := by decide +kernel
theorem a33 : Q 264 [0x9949549240109,0x2645d5035248a231,0x490a2840508514d2,0x99a3b2dbe1cf365e,0x73426239e1cd9d7d,0x1ad2492420490280,0xad240a18a4810420,0x840822b298af915,0xcbde6ca1e2ba53d4,0x63315d25e9249244,0xb495008492152493,0x292a937de20368c8,0x69200405bb71952,0x222705b38940ec04,0xc36ae28cc4a9bdf4,0xad745d4109249c07,0x44b4dff806d0ad49,0x65f44b44b25041d1,0x43a8422baeb75e1d,0x4e92db87145d4b5f,0x95665b1dea13d5b4,0xfd467aca89692495,0x84924282124954,0xa928202840d1436e,0xb7ee0d54aacb1458,0x4a623e611dc21386,0x5d4670ca9bef4ca5,0x532954c8365a0d4c,0xa552552550812491,0xac18124c8a8202b0,0x40ad0209adf39b2b,0x2d5df668ecd09ba3,0x336549bdf4924920,0x92cae926f1d10925,0x525526f3c5042004,0x45ba71936fe0a61f,0x60761bd70130d9f9,0xec66254816924926,0x494124924801116e,0x7c640305305b1830,0x5b0130d9b9ec6625] := by decide +kernel
theorem a34 : Q 272 [0x4aa64,0x5d5320d4ca552491,0xac021264d690a484,0x90a82028428a696c,0xd59977f0e79a5b34,0x27a8ccd9555e1c36,0xab2ab2e239b69acb,0x82ec82d905fa0b65,0x557554d54d74d55d,0x76559976fc96c766,0x30998c66639512d2,0xa2b84e9510a552a6,0xb4850424926402e8,0x4034854101421458,0x4b65d7c39f0ace12,0xdc2135d8ce1952f5,0x265265242a092652,0x490a8248387e0a60,0xb63060b602688cc4,0xa082e1bc4ca28115,0xc2f48100c06d8082,0x8104582c061208ab,0xb161e714b68c39e2,0x96c5098abb16525c,0x2714914914914934,0x5b49151d45245251,0x647c9751649d1149,0x2492552752552492,0x4d249349d49249d4,0x924d25d94a65c7f2,0x732d9cd1673199cd,0xc1f39ca210001058,0x21a19068ac004a30,0x3301619009102b0d,0xac260868549261a,0x4bbe94cb87e9fa5b,0xf4267319fb23f4b6,0x9382e9235a492491,0x41240a21248a0921,0x510814c16c439e25,0xef0e078099ec6625] := by decide +kernel
theorem a35 : Q 280 [0x4c40e088cbc5051,0x4514511414510d8a,0x845108a2ee3c7ce,0x533df27b1d9edd4f,0x3d84cf6333dbb7e7,0xb94948184a445051,0x4514a43a49148a28,0xa91e8831144360c4,0x51969ca67be4f6bb,0x3d8ecf6ea39ed167,0xb5d9ee581b9158c8,0x30180c158327b2d4,0x510603ec06121b55,0x3cf8a82ac541762a,0x924a96eac260208,0x6c104104360b29a8,0xf905aecb63b05a2c,0x16bb05ca00080811,0x800a0a06b08221db,0x78539cc1dc74fe04,0xcf6339238ed7a49d,0xa74964917749209b,0x491e7493b3e922ec,0xba48a0c3481881af,0x220a6391281d874d,0xc04cf633128763c0,0x1d870ebf8111824,0xa1d77069a01ecf71,0x8a712575be501667,0x3da8fe223be20ede,0xeb38ece1d5f0eab9,0xedd4f3dba8f1d3f0,0xe9bc3dc1250e979e,0xcf67b749cf72c747,0xe4ae8bba1ee83b9f,0xee7bb9dee73b9bee,0x6bb99ee63b97f2b9,0x6ee57b94ee07cbcf,0x287b7aed57b4aec9,0x7b15eeb5d3dc9f96,0xf6b9fad0ee352bdc,0x6907a3eeab45bdc9,0x72ddd56897a0ee80,0xb9f7ee47cae43b8f,0xe7c39e6ee3b98dc6,0xf95c67717dc5731a,0x5532954ca55320d9,0x683532955ea55329,0x546b65c4f06cb41a,0x99492060490a8200,0x840826c8ae6ca5e3,0xf268ecd09ba33365] := by decide +kernel
theorem a36 : Q 288 [0x12789d2492,0xa932090924954924,0x824b3ba92e124c83,0x2003c3e2563903b,0xe738e5aec662500,0x12800a0442800a08,0x86a01b8020a14e73,0x771cdf8133d8ce4,0xb2545128bc2e8945,0xe0f8994482450612,0x8184924924830126,0xac184a2bb881e1e,0x747944768b9ae884,0xd15da32800421602,0x421c78100283008,0x6a0a84118b39cc1d,0xc733e04e3e719c96,0x4a93c0e9277fd24a,0xa4ca489292592191,0x212060c806250531,0xc81d8731c04d1198,0x95249241259bd109,0x2a2821011177dc64,0xef78298e40ec3abe,0x261de73d8cc4a92,0x4924920925afd141,0x248849506040a639,0xeef81d8755c041e,0x7b198953bae92a99,0x49264409379e9949,0x2a81812552a0ba95,0x6a552a894100420,0x4184a65ebf30bb9f,0x8ee1081c1633865] := by decide +kernel
theorem a37 : Q 296 [0x9248,0xa092492089090302,0xf3f82987d81d874,0x1c04d11989524925,0x504924c851038495,0x495493cee1109224,0x10814c72076250e7,0xf809cb4e3312a492,0x2824924aa48287dc,0x240c0816c4ac720b,0x61cf7013881c6625,0x492550482881c251,0x3821249e6f02a2f,0x338c9e5f0531c81d,0x8761c4a0272d38cc,0x4a89692552540221,0x4924282124a92aa0,0x92a9555e5706821b,0xdbc9e0d54ab2cb8,0x14214584a65fff30,0x8ee196109ea33865,0x492491412492a905,0xfb8481810791c4a,0xc720761d7f013881,0xc66254f1fa652a99,0x4aa64175320d4ca5,0x5255242049240c09,0x215040108104d78d,0xcd9597efc9a3b342,0x6e8ccd9524924904,0x9278bd10924aa4a8,0xa084110814c72076,0x1cef013129ec6625] := by decide +kernel
theorem a38 : Q 304 [0x44b49525b2d,0x329525a484093dee,0x994920604954a82e,0xa541a95489429401,0x81061959acfcc25,0xb84b7084c1633865,0x44b489692a994aa0,0x84927bbd3293228,0x212552a92a4a081a,0x2ba0d4a834506a14,0x585666aff308ee17,0xb9e1e5ea3386505d,0x45045045541b453,0x4114144514114160,0xb228368a08a492f6,0xf82a9209208aa8ae,0x8a28a28a68ae8ae8,0xbaacc47c96c77a84,0xf55deabbd6556a65,0x2b6af0e994921000,0xd2781d24c82ec080,0x6c34aa652a9906c8,0x6d7b5c02d42cc66e,0x922820084083294d,0x466a3a8decf2d8ed,0x4613518cd472344b,0x4932954ca40509b4,0x9dff4954ca448a12,0x4a93aa0954aa541a,0x486c1a9504844930,0x94cd3fe6155c25b8,0x5167319c32356a55,0x12d2a8969505d96a,0x49030201a4932220,0xc00d00d215040108,0x106195de619611dc,0x21374670ca924912,0xd2552028492651c2,0x49ec749549e3f493,0xd7e0945eb7193d5e,0x94a709030211138e,0x44a0761d170135d8,0xcc4a9535a6f7d122,0xb27e18b7493d4e89,0x69e9f49e9702bd1e,0x13d0e92cfe4a93e8,0x23de912d3bae4ba4,0x86c428960908924c,0x7e655996c76ec7b,0xa1e10f84d7633965] := by decide +kernel
theorem a39 : Q 312 [0x4be1e292e8b6,0x92a8b6922922922a,0x2f0b8ae17a2f07a2,0xfab922922b3ce88a,0x4ba4ad8e4a9de486,0xc9481c90d92a93a9,0x3a921b24d2436492,0x49249f2e4ca53363,0xf92d96df4f7d1c27,0xf45aec672ca1b7c1,0xed76d76d76d76d7c,0xfdf3776d76d677c1,0x76baf97a9de1b7c9,0xc36ebaebae9f1eec,0xa53361f97c7d5613,0xb84d763396544b49,0x24ca5532010924aa,0x4aa645042492a952,0x50405541a81a2ba0,0xd4a8a2c25311f308,0xee145c2f8beb1cbc,0x328840000a0c0cc3,0x4320002830434320,0x1220868560b04342,0xa28ae8ae8aefab31,0x1f3e8efd09ea93f6,0x47eaee5b1516d7c3,0xdf078a824b96830c,0xb4504180c4183011,0x4182b0598830620c,0x114582c04104106d,0x5d915dde417296c,0x76e84dd5dbb28000,0xa0c1210ae221001b,0x10dc0a80e421535,0x960222090825c160,0x908258a2c84574d7,0x7e606b3818ee0613,0x118ce072c0e22700,0x4200245824200851,0x8441012d36043058,0x1360380970b2e130,0x404b249849adfcc0,0xc770359c0c267319,0xc0e58194d32cb2d3,0x2995524908110d2a,0x994aa64175320d4c,0xa490306292150401,0x8104d299af7fa8d,0xf668ecd09ba33365] := by decide +kernel
theorem a40 : Q 320 [0x3f7e0d108367a0,0xbb3d068840840361,0x80c0193422700015,0x8a0c10d128069220,0x8685606c581b0153,0x6514515d0ac361b0,0xbf6e6c2fd79b084e,0x566faefa69a147bf,0x4ef0f9b09ad67eae,0xb1be6fafcfbf2f2c,0x30adaea7fc3ec3e9,0x8e197d44ff5f502f,0x8619427aeba98e13,0x1fafc7fa63000141,0x908b6180000d80da,0xcc842a6b2e054024,0x48412e082c8412e0,0x14590825ebcc0d67,0x31dc0c27a8ce075,0x3bc0e54cdacb4ca5,0x6d4924220c24fc3a,0x652a9905d9687532,0x9240b30248541004,0x204174a6ebefea38,0x996c76e84dd19bb2,0xa25a4aa652a92102,0x4fbba65248181255,0x2a0ba9506a552255,0x41004204184a66cf,0xf3096e12dc28b058,0xce1965b2d8adabc3,0xcb4180c05980c451,0x5d80c86d0417117,0x83d1641565a0bb21,0xb59ef04d96828a31,0x180820820fa0cb0f,0x3a8f951bede5b1da,0x8c26a319a8e54458,0x2da48a48a2830182,0xa24124904114582c,0x45160b0525764c3,0xce8f2496c97d9c94,0x592bb2659ecb4176,0x5a0bb2d96c060301,0xb590612483018830,0x60228b0580820820,0xda0babb761e705f2,0xfafaadd09babb765] := by decide +kernel
theorem a41 : Q 328 [0x24ca420,0x4924aa49248d60a4,0x9235811063221a00,0x3f7e2560dd710078,0x1d8e5823312a6ffd,0x32956ffd7874ca7f,0x1d2750812789d24d,0x6fb20bb024aa652a,0xa00765ae706c7ffe,0xd7fdc31ce9fef663,0x37496ef541d04114,0x704206e81065959b,0x9e6e3bfcefef96c7,0x614384d763396544,0xb4932954ca401092,0x4aa6521410925552,0x55412552aaadce0d,0x4360d4a8141a851,0x61299b7fcc23b85f,0xd78427a8ce194420,0x420080c0cc343200,0x28304639c320122,0x8685606c5815868,0x545161a2bbef8cdb,0x7e7d1dfbcbd467ec,0x3dfebf9e9bff4aa2,0x5a54432d10a55249,0xad70604954954c88,0x2b080692a4a081a0,0x835020c2fdb9b5fc,0xc32c23b87960b19c,0x32a7f1d24caa0110,0xa492a92645042495,0x556df255412552a0,0x1081a28350a2c2fd,0x79b4f277c23b8658,0x63d7d4670ca92420,0x49242049246b0604,0x9322a080ac102b40,0x82684cd95ccffc9a,0x3b36574666ca9d49,0x424924aa141092,0x4aa250405080a10a,0x2c32b11d49f08ee1,0xe5c33ebea33867d7] := by decide +kernel
theorem a42 : Q 336 [0x420420080c0cc343,0x2000283043432012,0x2035c342b05821a1,0x5145868aefbe3381,0xf9f557e84f519fb2,0x3f4b69e9f4aa25a5,0x41752a214aa49030,0x24aa49911d080691,0x28200840830c8ae6,0xf7f30ace12dc2135,0xd8ce195249905541,0x249322049240c092,0x644080210209a3b3,0x6a379a1f93653426,0xe8ccd95405e92545,0x4214925524282124,0xa928249500840508,0x516129ca7fcc25b8,0x5670a2f519c33d3a,0x49225ab551410924,0x955512d2aab2c021,0xb0a94912d12c9410,0x142108ae88512c51,0x75e6e6b3b98eee61,0x3b9cba8cee72a659,0x65a65336a4923588,0x125532954c82ea64,0x1a994950d0302485,0x41004204134a66c0,0x4ea38edcd1d9a137,0x4666ca89692a994a,0xa4990284a01f4ca7,0x8bd2448a12552a4e,0xa9506a552a894102,0x4224984a66f3f309,0x6e12dc28b398ce19,0x4174114115506d14,0x1143608a0a228ae8,0x2c8a08a0da2824c0,0x2e0aa2924824822a,0xa2ba29a2ba29a28a,0x28ae8ba94c47c96c,0x77aaef545eabbd65] := by decide +kernel
theorem a43 : Q 344 [0x24aa48d69,0x209242a0924ca492,0x819c40814c40ee30,0x6076250131466254,0xc86d96994aaa9248,0x4092a994aa641753,0x2016994ca4818124,0x8a08021020ca5351,0xc0dea3c196c76a30,0x9a8c66a39512d24a,0xa655104292492aa0,0x67060492a2044aa8,0x206c341a9504184a,0x671ff3084e11dc32,0x82c670ca89692a99,0x492a991024aa6524,0xaa641812552a0d81,0xb06a552a9525040d,0x4360d4a820c2533,0x8df98605f8477085,0x5e0b19c32ab02bb2,0xab2ab268acd65565,0xe7764362b63dd955,0x534d355d553550d8,0x6e5299c5fcc09e13,0x2d8ed763396581b9,0x159683018086e032,0x7b1944506030560c,0x2436a6ba99f15055,0x81b04d81b0492551,0xf5613010410410d8,0x20b29a8f905aecb6,0x3b05a2c16bb05ca9,0x1ad20504924aa492,0x8124818102d8958e,0x4408e0b602608cc4,0xa9e9f4ca55e9f5e1,0xd32a02f49081246b,0x4aa065a18ef4919f,0x4ca55320bb2d06a6,0x52545d0401081065,0x959c1fcc07f01b96,0xc7614f84d7633965] := by decide +kernel
theorem a44 : Q 352 [0x44b49,0x24ca553201092499,0x4aa6450424954aa5,0x4941034506a068ae,0x8352a28b094c470f,0xfc23b84270c15fa8,0xce19442000203033,0xd0c8000a0c0cc05,0x864024410d0ac160,0x868545161a2bbe94,0xc47d3f477e84f519,0xfb23f60a74920504,0x9242049240c09249,0x1ac08831910c413e,0x2511db8940ec04c1,0x1989524814124908,0x12491ac441844348,0x5410042041379365,0x8653476684dd199b,0x2a25a5512d2a0ba9,0x510a552481812493,0x2220c201a42a0802,0x1020c3113bb1dbc2,0xb38477084dd19c32,0x8841a21068ba8367,0xa0d06c2001018032,0x6998e00028300f4d,0x94024410d0ac1608,0x68545161a2bb0d86,0xc13fcc44e6c26c26,0xeaefa69a74fc12e7,0x2bbcfee1fea6eae8,0x8cd51cbcc30aa4e0,0xbf61f608f865d75f,0x61f6584c7aebe98f,0x597d821fd31a4896,0x9535a4282124aaa8,0x9695559692aac0fe,0x10d88552912d125,0xa0912d12c9702b88,0x410d88512c0a10a2,0x9c8fcdce5b98eee7,0x327dcc262319dce5] := by decide +kernel
theorem a45 : Q 360 [0x21276bbd564d159a,0xcbd2ecb4decfbb1f,0xecab08fb268ae0df,0x359831d54f54d543,0x61b845c2673ff32c,0xa5b1daec672ca000,0x28300001a0dacc0a,0x804890825c105908,0x25c3087c028b2104,0xb25c20faf30359c0,0xc770309ea3381cb0,0x3965b2d16d83fe0f,0x78a824b9682ecb45,0x4180db1060c0450,0x60ac1b590620c114,0x5551e0ac580da0da,0x820da0daeaedde4,0x17296c76e84dd5db,0xb2a0d07077c1ce83,0xb5076a0de8f76d41,0xda830dba1b15c1be,0x1b41c17e1bd7515d,0xb6aec6673bf32ca5,0xb1d858e139650001,0x4180420036021b0a,0x80c044412104b82c,0x12104b860d714590,0x8aec30679cdfcc0d,0x67031dc0c262319c,0xe581caad4aa25a5,0x512d2a0bb2d49206,0xb500d2499110615,0x1a42a0aaa402155,0x4836836c32bbcc32,0xc23b8426e8ce1950,0x603a407480ed41bd,0xe03b5076a0e901d,0x203831d541c17f4d,0x2a9bd2adb2ca733f,0x32ca5b1d857e135d,0x8cd12d24ca553290,0x14249948cfaf5224,0x509254954bd03525,0x52a4ba9506a54121,0x124c253393f98477,0xc16f084d7633865] := by decide +kernel
theorem a46 : Q 368 [0x2336b,0x2e5b2d80c06036b3,0x1060c9ecb45b619f,0x865e320ab2d05d96,0xa208301b620c1808,0xa2aabf0562c06d06,0xd04106d06d761e77,0x576a3e4b63b7426e,0xaedd9506d13a0c57,0xc7a0ed41da83b50,0x70a0e18785fd076a,0xed41bd6f6db0fa8,0x3b5d74576db2c3ce,0xbb199d7fc96c7616,0xf84e59700f00f10c,0x7a9c03d4e01a542,0xf6db6836da0c03c,0x43c03c4321c2ee99,0x6b41c2dfb0b9456,0x2275653adf956554,0x76a84c363321cd9e,0x4301c2ce430190c0,0x6436507090c06430,0x190ed41bd5e43019,0xfd4180c060b01b3,0x6cb3bbdae53abf92,0xd8eed613b58cd248,0x50424aaa92aac23e,0x10d88552912d125,0xa0912d12c970af88,0x41f4370ab88526c9,0x70a781421453a5f9,0xb9cb731ddce5b984,0xc4633b9ca9e9f4aa,0x25a549851d2a214a,0xa7a9d24d3bb3fe12,0x55549902ba100d22,0x504090892612d9d1,0xfcc2b384b7084d76,0x338654921410924a,0xaa010d854a489689,0x64a080a10845f5d8,0x4fc429364b84dc51,0x75e6e6b3b98eee61,0x3b9cba8cee72a6ff,0xd5a8969510cb4429,0x549380e9aef06049,0x54955441584034aa,0x5494103410d8352a,0x830c25e743f30cb,0x8ee10b3c1633865] := by decide +kernel
theorem a47 : R 376 5 (p [0x265965a652a93,0x2aa48021278fd329,0x54c8baa641a994f6,0x3a485683c2485410,0x1421453656696cee,0x7e4d2d9a135d8ccd,0x95329946b652a990,0x6815835329240049,0x4012651ac0ac1ad0,0x70d3815a219ae177,0x150521b1139a133b,0x7f936534761b199b,0x2a65965a652a92a9,0x32aa3588126fbd32,0x954c8365a0d4ca49,0x946b0604994c8a82,0x2b06d02b4c8209b,0x2b361bf3b5f93476,0x685cee8ccd94d6d7,0xb9ad986dcd6cc0fe,0x6b15a0c566b801cd,0x6c9ac5683159adeb,0xf35dad03b20e6b55,0x9d915b36db2cae1a,0xf099d9fc96c76bb1,0x9cb2815841841a0e,0x6c3b03605703610,0x600a2b1040483041,0x2d06d96835a0e1a7,0x96835a0e16f828a2,0x40dc44e1b199d8fc,0x86e5d4761b0986e5]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23)))))) (A (A (A (A (s a24) (A (s a25) (s a26))) (A (s a27) (A (s a28) (s a29)))) (A (A (s a30) (A (s a31) (s a32))) (A (s a33) (A (s a34) (s a35))))) (A (A (A (s a36) (A (s a37) (s a38))) (A (s a39) (A (s a40) (s a41)))) (A (A (s a42) (A (s a43) (s a44))) (A (s a45) (A (s a46) (s a47)))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 381 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x8477eec,0x26c268edfd77d319,0xa3aff4d1d39b08e7,0xddd5df4c6a31cb88,0xdd861398e3e1f4c7,0x8e1fd8756b7b5bf,0xd31c3aebe98e1319,0x8c6ff294c2afc96c,0x778b45e2db7f8b1b,0xbe2e5058dbddd5dd,0x46ceeb2f57757757,0x46be23d46aeedaf5,0x7757469e2374e634,0x705eef5399cc1673,0x5ea63d4c7ab5bda,0xdfaeba98f594a614,0xfe4b63bc5aef1613,0xc58cf172c233f361,0x3613466febbe9be8,0xcbcd1938c7cd8462,0xe6eae88cdf461e6d,0xae131c27387d87d3,0x1c2307f4c7ac2633,0x1ebafa63d4c7294c,0x28fc96c778b00be2,0xc678b60be2c5fe4b,0x17baa4b54962ef55,0x964b561761545cea,0x88c5beadac96aeae,0x88d5b592c5ae4bdd,0x92c967325c24bd4c,0x7a98e1d613198f5d,0x4c7294c27fc96c77,0x8b971613c58cf172,0x82c59eeeaeeaeeae,0x8b1f577531ba2bf1,0x5b88f577531ba237,0x7531ba2afd4e6731,0x5382ce60b398a7c1,0x7bbd7531ebaea63d,0x4c7a98cc7294c23f,0xc96c778b45e2d278,0xb91e2d760b14bbba,0xbbabba8a3dd65eae,0xeae8a1c47aba2313,0xfbb6bd5d13b88ddd,0x4e67313782f76730,0x59cc17bbd4c66313,0x3ea63d75d7531ea6,0x331ca5308bf25b1d,0xe2c278b971633c5c,0xa25fe44afc893df6,0x24711f88dc45e227,0x10f885c41e207943,0xfe1f70f7879c3bfc,0x875d7ee1cf7d871f,0x90dff21b78986bdd,0x61a7e433e1970c78,0x61c2fe1770b7859c,0x2bf2855c29e14709,0xf84de5097849c23e,0x117087841c1ff283,0xdc1de0e7941be0d7,0x67831c17e0b7098,0x2bf978b053827cc6,0x979411e08703f81,0xdc0de1369ba2f160,0x6702fb4df1605702,0x7cb8b09811c07e03,0x767b80bd9ee02700,0xfb3de5c5a2f1613c,0x5805f1613c5e2f16,0xfc5cb8b003e2e5] := by decide +kernel
theorem a1 : Q 8 [0x1bdcdde0b373,0x9b7c466d71182cd9,0xe0b3639afc166b73,0x579a9cd3e235188d,0x46a3b5fac4657725,0x7a8c83ea334b905c,0xd1e6871188c46231,0x18c3c46631188c46,0x631199fccee66f94,0xa61af7596c7605f0,0x9aec672c8ccce65f,0x64caecb327b2cb54,0xc8ecaacaac9b69ac,0xb57d5b598fcc6ecd,0xad5b598cc5ecdadd,0xb598cc4ecdacc3ec,0xbaca8ed51dafd6aa,0xa2354d55d74d56d6,0xebb294da6f2869f9,0x2d8eda6e1369b8cd,0xa6f292cc2ea92d52,0x5aa4b307aa60785d,0x8552ffaa4b54965f,0x754bdfaba2354965,0x4f319cc97092e1d6,0x13192e131ea6384c,0x64b31ebaca530cff,0x25b1de2c278b2f3e,0x2c678b94965df549,0x65d754b9e4b2e3aa,0x4b54b7f096de154b,0x5e5a754b3e5972c7,0xaa4b2c3aa732bf95,0xdd53995bcace55f2,0x5eee12ab92f764b2,0xa798ce64b849709c,0xe1259cce7294c32f,0xc96cb65b2d811c07,0xebb19cb2951ca7e5,0x37297949ca3e5172,0x879cca0e733193fc,0x9ee4efd49ce4df11,0x935c4673267931ce,0x66325f92dc95e233,0x99cce645f6979cce,0x6731c79cce663399,0x29ce673398a9ce67,0x314f9cc93e6324bc,0xa530c7f25b2d80dd,0x16bb19923c90f2ca,0x4b23f86c96477559,0x64b5496ac21b8558,0x191bd5b5919d525a,0xaa30da8d52598c97,0xbb84c64bdd92c967,0x322fb4be125c20b8,0x4960b05ca530c3f2,0xcf75d96c76cf745b,0x3dd76cf796122b9b,0x9b09be913fd37d2,0x239a43f21b90bcd8,0x4d39909c83e6fa41,0x73481f0c27386187,0xfc6fd39fb0fa6384,0x80e7339fa29f3998,0xe52985ff92daac05,0xe8b5d8ce59196cb6,0x4b1ffaa4b1fbdac7,0xdeab2c96a92d5843,0x70ab031f3dac7bea,0xdac7aea92d55186d,0x46a92f76631e792f,0x760bdd98c78e4bdd,0x92c967325c30ff8d,0xc20b84960b05eee5,0x2985df967bca5b1d,0xb3dc26cf719b3de5] := by decide +kernel
theorem a2 : Q 16 [0x853ae6c29cf36,0x137d74d65affd24e,0x6c26eae9b3cdf4d7,0xe6a71e1849df0fb0,0xfa4478537feebec3,0xe8cbe14dbebafa63,0xd535f2acc42fc96c,0x7609f09aec672cb2,0xcbea69d965aa99f6,0x596a98d965ba63b5,0x96aa65d955955936,0xd3596bff48fb2ab2,0xeda0b65abeaabaaa,0x6aa6ba6aaeba6396,0x529883f92d8ecc61,0x3318ccc72a63d30e,0x97f4bba5bd2ce95f,0x4aba53d28e93f49b,0xa4bd24e91f443a1f,0xd0ee84f3e79e7ce1,0xe6af353987cbfe59,0x72c7939c9be46721,0xb90bc7ae9172fba4,0x3d20e8ff31a3dd1d,0xe8e720ba37f763a7,0x1af8c7c5ce2b7143,0xca530eff25b1da35,0xd19e07f09aec672c,0xaca31d17e8b76596,0xaa2bd14eab2ab26a,0x27cd65531b259f11,0xa25d9b59a88f66d6,0x88743fa1dd08ec88,0xce0e69f6555446a9,0xaa9a233551188e52,0x996cb61d75fb96cb,0x607709aec672ca86,0xf433ba4b5496a92d,0xbeaa15e17615509,0xe84751dae22faba2,0x374964b2c392cbee,0x4b41f935c97092e1,0x1cfeb08c5c97098f,0x541ba0bd04f08c3c,0x9681f31a05f5d652,0x9873df65b1d81bc2,0x680f403aec672cac,0x9ffd967f765967ef,0x3f3b2ab2ab27df76,0xd35954faec967dd3,0x1b36b34c6cdacf9e,0xca8ed71177606a36,0x555446a9aabae9aa,0xbaeca5369b9f1c38,0xfc96c76d3745b4dc,0x66d3794f7e7b774f,0x5eeeaeeaeea6374f,0x4faba79f11eaea8c,0xdfe6311a8f5399cd,0x47a98ce679739a8f,0x5d7531ea63d75d4c,0x7aea63d4c7294c37,0xfc96c778b09e2c67,0x8b3c7e2e5b4f0e77,0xf3bbda76f3b39d7e,0xd76d76d76d3abbb6,0x9d3ce8e73f39bdb6,0xb74e5e72738fdb6b,0x74e2f6dace1e7077,0x606a337f98d476ba,0x57f267931c364270,0xdbae8d3dd75d744e,0xf294d76bb0dbc4cb,0x63b03384d76bb965] := by decide +kernel
theorem a3 : Q 24 [0x987457a19cfce,0x7b73af9bbcc8eb9f,0x5cbae3d70eb7f5bb,0xadbd6ceb5f5abad3,0xcc2e5df29f91fc8a,0xe3ff1df8dbc67e2f,0x71678a5c4afccab3,0x2d8ec1ae135d8ce5,0x9555a3b2cb5567ec,0xb2dd31b276f3566e,0xcb2d65eb2758faac,0xaacbb69aca5fd14e,0xeb2eda0b65554a6e,0x1b35575d35575d58,0xbac3e529893df65b,0x1d833c26bb19cb29,0x2d60eaaaaaf55392,0xd552bc2ec29cf552,0xeea92d2beaff57b9,0x2d53d7ba6e754964,0xb2e394bca4e4b849,0x64b30792d5deae75,0x6fc26305ab5e1223,0x92f770eb092f5d65,0x29891f92d8ee5941,0x8e135d8ce59559ea,0xc76596a98d92e7ba,0x6365966aafd965aa,0xab7655557aa9d564,0xdb4d652decaacbb6,0x9b7d955528faa6aa,0x6ba6aaeba5b2dcb2,0xb11ff25b2d82fc26,0xbb19cb292d53ea92,0xd55549ea4785d855,0x4a3aa4b549685f55,0x52faba2354964b25,0x983c96a8f28b92e1,0x25c3ac24b84c7aaa,0x1e119792cc7aeb29,0x4c46fc96c760b709,0xcb2aec672caa7f53,0xbb2cb554dec973cd,0x31dacb354cecb2d5,0x52fb2aa95d95549e,0xa4736d35949fb2ab,0x27df76d36bb2aaa5,0xbf287aa6aa68eddd,0x3466eabaea8fd46f,0x2cac45fc96c760af,0xe5aec672cb0a8bdd,0x84d84d7596fbff4d,0x49b9b0bbabbe98dd,0x51388cd86139c3e9,0x8e150ffb0fbafa63,0x84c7ec3aebe98e13,0x1ca53113f25b1de2,0xc278b19e2e5c5cbe,0xa85ed3b7a83d40e9,0xff4fbdacb753df6b,0x2dd4f3dacb0da77e,0xd76d76d7596fbf76,0xd497a27ddb5db4ea,0xe0bb5d2db941c364,0x4f0dbaebaeba2c77,0x576bb9581e21fe4b,0x63b05384d76bb965] := by decide +kernel
theorem a4 : R 32 1 (p [0x597ac9d63e,0x4b583aaab725aa7d,0x552fc2a2f0da77e1,0x4ebaa9974c7aa86f,0x3f79efcece6f7549,0x695f557ce4b42faa,0xbdf5ebaf3e13186d,0x78ebbf5dbc26bf55,0x75f6b5d392c96547,0x25c24b8417092c16,0xb9589e25fe6594b,0x63b06f84d7633965]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 33 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x41c3fc,0x3dc3bc39c37c35c3,0x3c31c2fc2dc2bc29,0xc27c25c23c21c1fc,0x1dc1bc19c17c15c1,0x3c11c0fc0dc0bc09,0xc07c05e529807f25,0xb1d80384d7633965]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [11]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374724043691139626 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_128094__k13

open PEqualNP.Outside.V_meta_128094__k13 in
theorem PEqualNP.Outside.V_meta_128094__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374724043691139626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374724043691139626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h8 : b ≤ 8
  · apply ExactFront.close8u4
    exact ⟨b,u,by change b ≤ 8; omega,by change u ≤ 4; omega,run⟩
  ·
    by_cases h9 : b ≤ 9

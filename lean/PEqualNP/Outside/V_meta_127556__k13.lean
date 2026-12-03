import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127556__k13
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
def target : Nat := 6872034942181441620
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
    have cert : Matrix.binateCliqueM (rootState 7 u).words 37 (rootState 7 u).bin = true := by
      change Matrix.binateCliqueM roots 37 7 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 2) (xs := [3, 35, 39]) run (by decide +kernel)
    have two : successiveDrops target 2 [3, 35, 39] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], (N (N (N (L 0x7) (L 0x2591410) (L 0x258c348) (L 0xc92088) Z Z Z Z) (N (L 0xf) (L 0x25b0510) (L 0x8a68) (L 0x2fa8a08) Z Z Z Z) (N (L 0x4b) (L 0x155c718) (L 0xe1875c) (L 0x55) Z Z Z Z) (N (L 0x113) (L 0x114c308) (L 0x592088) (L 0x184c308) Z Z Z Z) (N (L 0x117) (L 0x25920a0) (L 0x2db0510) (L 0x27a0a08) Z Z Z Z) (N (L 0x127) (L 0xcb) (L 0x38a0a0) (L 0x374c388) Z Z Z Z) (N (L 0x213) (L 0x374c308) (L 0x2586088) Z Z Z Z Z) (N (L 0x283) (L 0x14100a0) (L 0x3de596c) Z Z Z Z Z)) (N (N (L 0xb) (L 0x18b) (L 0x2da0810) (L 0x11860a0) Z Z Z Z) (N (L 0x103) (L 0x1f) (L 0x8aa8) (L 0x2faca08) Z Z Z Z) (N (L 0x107) (L 0x186090) (L 0x254c308) (L 0x69) Z Z Z Z) (N (L 0xa3) (L 0x6b) (L 0xa08184) (L 0x2590510) Z Z Z Z) (N (L 0x97) (L 0x9b) (L 0x35f1410) (L 0x27a0a48) Z Z Z Z) (N (L 0x207) (L 0x5114d0) (L 0x5b2584) (L 0x375c708) Z Z Z Z) (N (L 0x187) (L 0x3759410) (L 0x258a0a0) Z Z Z Z Z) (N (L 0xb3) (L 0x1868a08) (L 0x29) Z Z Z Z Z)) (N (N (L 0x23) (L 0x14b) (L 0x3559410) (L 0x154c308) Z Z Z Z) (N (L 0x2b) (L 0x308a68) (L 0x10cb0) (L 0x2fb8c10) Z Z Z Z) (N (L 0x33) (L 0xe3) (L 0x2fa8a68) (L 0x95) Z Z Z Z) (N (L 0x93) (L 0x274c308) (L 0x1cb2584) (L 0x25a0348) Z Z Z Z) (N (L 0x12b) (L 0x24b) (L 0x3759490) (L 0x27b0c10) Z Z Z Z) (N (L 0x57) (L 0x27a8a68) (L 0xa080a0) Z Z Z Z Z) (N (L 0xc7) (L 0xd3) (L 0x25a0a08) Z Z Z Z Z) (N (L 0x35d1410) (L 0x25a0810) (L 0x8d) Z Z Z Z Z)) (N (N (L 0x13) (L 0x133) (L 0x15) (L 0x25841a0) Z Z Z Z) (N (L 0x63) (L 0x8a2084) (L 0x11458) (L 0x2fb8e18) Z Z Z Z) (N (L 0x183) (L 0x22b) (L 0x2facb6c) (L 0x28b) Z Z Z Z) (N (L 0x123) (L 0x403) (L 0x25d1410) (L 0x25a8348) Z Z Z Z) (N (L 0x223) (L 0x27a8a08) (L 0x375c308) (L 0x2d91410) Z Z Z Z) (N (L 0x25860a0) (L 0x1c78e18) (L 0xb8c308) Z Z Z Z Z) (N (L 0x4f) (L 0x193) (L 0x278a0a0) Z Z Z Z Z) (N (L 0x8f) (L 0x278c388) (L 0x2a3) Z Z Z Z Z)) (N (N (L 0x43) (L 0x153) (L 0x1a3) (L 0x2584510) Z Z Z Z) (N (L 0x53) (L 0x30d1410) (L 0x38e798) (L 0x35c5110) Z Z Z Z) (N (L 0x203) (L 0x34d1c4) (L 0x73) (L 0x75d5d0) Z Z Z Z) (N (L 0x8b) (L 0x278c34c) (L 0x275c308) (L 0x275c708) Z Z Z Z) (N (L 0x20b) (L 0x37) (L 0x375c510) (L 0x2db0a48) Z Z Z Z) (N (L 0xa7) (L 0x1cb0c10) (L 0xba8a08) Z Z Z Z Z) (N (L 0x163) (L 0x2590c10) (L 0x278c510) Z Z Z Z Z) (N (L 0xab) (L 0x35920a0) (L 0x308088) Z Z Z Z Z)) (N (N (L 0x83) (L 0x1410008) (L 0x313) (L 0x25a0a48) Z Z Z Z) (N (L 0xc3) (L 0x5b) (L 0x718e78) (L 0x35c5410) Z Z Z Z) (N (L 0x10b) (L 0x2584110) (L 0x89) (L 0x78c308) Z Z Z Z) (N (L 0x2f) (L 0x383) (L 0x278ca08) (L 0x2768a08) Z Z Z Z) (N (L 0x510008) (L 0xcb2584) (L 0x114d0) (L 0x2db0c58) Z Z Z Z) (N (L 0x278c348) (L 0x110008) (L 0xc114d0) Z Z Z Z Z) (N (L 0xa08010) (L 0x8a2088) (L 0x35c70c8) Z Z Z Z Z) (N (L 0x67) (L 0x263) (L 0x34d184) Z Z Z Z Z)) (N (N (L 0x17) (L 0x511048) (L 0x834c) (L 0x278ca48) Z Z Z Z) (N (L 0x47) (L 0x11b) (L 0x810008) (L 0x37cc308) Z Z Z Z) (N (L 0x1b) (L 0x1860a0) (L 0x34d1e0) (L 0x8a0008) Z Z Z Z) (N (L 0x143) (L 0x253) (L 0x27a8308) (L 0x2798c10) Z Z Z Z) (N (L 0x2db0c10) (L 0x14920a0) (L 0x1a2088) (L 0x2fac308) Z Z Z Z) (N (L 0x243) (L 0xc11048) (L 0x11c70c8) Z Z Z Z Z) (N (L 0xc10008) (L 0x8a2090) (L 0x35c70e0) Z Z Z Z Z) (N (L 0x147) (L 0x2091410) (L 0xa698a0) Z Z Z Z Z)) (N (N (L 0x27) (L 0xa0834c) (L 0x838c) (L 0x27a8a48) Z Z Z Z) (N (L 0x87) (L 0x186088) (L 0xcb2da4) (L 0x3b) Z Z Z Z) (N (L 0x278c308) (L 0x2c3) (L 0x38a090) (L 0x8a0010) Z Z Z Z) (N (L 0x308010) (L 0x258c308) (L 0x27a834c) (L 0x27a0348) Z Z Z Z) (N (L 0x303) (L 0x30b) (L 0x1a2090) (L 0x35e1410) Z Z Z Z) (N (L 0x25b0c10) (L 0x2584308) (L 0x1492084) Z Z Z Z Z) (N (L 0x1c3) (L 0xa698e0) (L 0x374c110) Z Z Z Z Z) (N (L 0x10f) (L 0x2584348) (L 0xa8a090) Z Z Z Z Z)))⟩
def E : T8 := (N (N (N (L 0xffffffff) (L 0xf000f000f000f000) (L 0xf0f0a0a0f0f0a0a0) (L 0xffffffff88888888) (L 0x5050505ffffffff) (L 0xff005500ff005500) Z Z) (N (L 0xffaaffaa00000000) (L 0x55005500ff00ff) (L 0xffccff00ffccff00) (L 0xfcfcfcfc) (L 0x5555555555005500) (L 0xfff0fff0ff50ff50) Z Z) (N (L 0xff00ff00ff00ff) (L 0xffffffffcccc0000) (L 0x55005500ff00ff00) (L 0x550000ffff0000) (L 0xaaaa0000ffffffff) (L 0xffffffff44444444) Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xffccffccff00ff00) (L 0xf0f0f0f0fcfcfcfc) (L 0x555555555555ffff) (L 0xafaaafaa00000000) Z Z Z) (N (L 0xffff000000000000) (L 0xaaaaaaaa0000aaaa) (L 0xffffffff0f0f0f0f) (L 0xdddddddddddddddd) (L 0xccddccdd00550055) Z Z Z) (N (L 0xf0f0f0f00000f0f0) (L 0xaaffaaffaaffaaff) (L 0x5550555055505550) (L 0x303ffff) (L 0xeeeeeeeeffffffff) Z Z Z) (N (L 0xf0a0f0a0f0a0f0a0) (L 0xff00ff00ffaaffaa) (L 0xf0f0000000000000) (L 0xc0c0c0c0) (L 0xf0f0f0f0fff0f0f0) Z Z Z) (N (L 0xfffffffff0f0f0f0) (L 0xa0a0a0a0ffffa0a0) (L 0xfcfcfcfcfcfc0000) (L 0xffffcccc) (L 0xf500f500f500f500) Z Z Z)) (N (N (L 0xffaaffaaffaaffaa) (L 0xf0f0f0f000500050) (L 0xf0f0f0f0fafafafa) (L 0xffffffffa0a0a0a0) (L 0xf000f00ff00ff00) (L 0xff00ff00ffaaff00) Z Z) (N (L 0xfffafffafffafffa) (L 0xeeeeeeeeeeeeeeee) (L 0xff00ff) (L 0xffccffcc) (L 0x5f5a5f5afffafffa) (L 0xffff000055550000) Z Z) (N (L 0xffffffff0000ffff) (L 0x55555555) (L 0x55555555ffff5555) (L 0x55005500000000) (L 0xaaaaaaaaeeeeaaaa) (L 0xffffffff50505050) Z Z) (N (L 0xf0f00000f0f00000) (L 0xfff0fff0ff00ff00) (L 0xf0f0f0f0fff0fff0) (L 0x5f5f5f5f00050055) (L 0xbbbbbbbb33333333) Z Z Z) (N (L 0xffaaffaaff00ff00) (L 0xaaaaaaaaaaaa0000) (L 0xffffffff33333333) (L 0xf0f0ffff0000ffff) (L 0xdd00dd00dd00dd00) Z Z Z) (N (L 0xeeeeeeeecccccccc) (L 0xf5f5f5f5f5f5f5f5) (L 0x5555000055550000) (L 0xf0fffff) (L 0xf0f00000ffffffff) Z Z Z) (N (L 0xff00ff0000000000) (L 0xffff0055ffff0055) (L 0xf0f0c0c0f0f0c0c0) (L 0xeeeeeeee) (L 0xf0f0f0f0ffff0000) Z Z Z) (N (L 0xf0f0f0f050505050) (L 0xa0f0a0f000500050) (L 0xff00ff000000ff00) (L 0xfffff0f0) (L 0xf5f05500f5f05500) Z Z Z)) (N (N (L 0x5555555555555555) (L 0xf0f0f0f0) (L 0xf0f0f0f0fffafffa) (L 0xffffffffaa00aa00) (L 0xf0f0f0affffffaa) (L 0xff00ff00ffccff00) Z Z) (N (L 0xa0a0a0a0a0a0a0a0) (L 0xfcfcfcfccccccccc) (L 0x3333ffff) (L 0xffeeffee) (L 0x88888888ffffffff) (L 0xffff005500550055) Z Z) (N (L 0xffaaffaa) (L 0x50005ffffffff) (L 0xa0a0a0a0a0a0ffff) (L 0x55005555555555) (L 0xaaaaaaaafafaaaaa) (L 0xffffffff55550000) Z Z) (N (L 0xfafafafafafafafa) (L 0xffffccccffffcccc) (L 0xf5f5f5f500000000) (L 0xa0a0a0a0a0a0f0f0) (L 0xcccc0000ffffffff) Z Z Z) (N (L 0x3333333333333333) (L 0xf0f0f0f000000050) (L 0x550055) (L 0xf5f5f5f5f5f50000) (L 0xddccddcc55005500) Z Z Z) (N (L 0xffccffccffccffcc) (L 0xffaaffaaffffffff) (L 0x8888888800000000) (L 0x5555ffff) (L 0xf0f0f0f00000ffff) Z Z Z) (N (L 0xffccffcccccccccc) (L 0xffffff00) (L 0xf0f0f000f0f0f000) (L 0xf0a0f0a0) (L 0xf0f0f0f0fffffffa) Z Z Z) (N (L 0xfffafffa00000000) (L 0xaa00aa00aa00aa00) (L 0xff00ff0055005500) (L 0xf0fffffffff) (L 0xf5f0f5f055005500) Z Z Z)) (N (N (L 0xffff0000) (L 0x5500000055) (L 0xff000000ff000000) (L 0xffffffffaaaa0000) (L 0xf0f5f5f0f0f5f5f) (L 0xff00ff00fff0ff00) Z Z) (N (L 0xfff0fff0fff0fff0) (L 0xfffafffafffffffa) (L 0x55550000ffff) (L 0x40004cccccccc) (L 0xa0f0a0f000f000f0) (L 0xffff555500000000) Z Z) (N (L 0x550055ffffffff) (L 0xff00ff00) (L 0xa0a0a0a0ffaaffaa) (L 0x555055505550555) (L 0xaaaaaaaaffaaaaaa) (L 0xffffffffdddd0000) Z Z) (N (L 0xfcfcfcfcfcfcfcfc) (L 0xfffff0f0fffff0f0) (L 0xf5f5f5f555555555) (L 0xa0a0a0a0fffaffaa) (L 0xcccc4444cccc4444) Z Z Z) (N (L 0xff00ff00ffffff00) (L 0xfaaafaaafaaafaaa) (L 0x555500005555) (L 0xff000000ffff0000) (L 0xdddd0000dddd0000) Z Z Z) (N (L 0xcccc0000cccc0000) (L 0xffeeffee00000000) (L 0xaaaa000000000000) (L 0x55ff55ff) (L 0xf0f0f0f000f000f0) Z Z Z) (N (L 0xffffffaaffff0000) (L 0x550000ffff) (L 0xf0f5f0f5f0f5f0f5) (L 0xfafafafa) (L 0xf0f0f0f500000055) Z Z Z) (N (L 0xffffaaaaffff0000) (L 0xaaffaaff00000000) (L 0xfffafffaffaafffa) (L 0x5555ffffffff) (L 0xf5f0f5f0fffafffa) Z Z Z)) (N (N (L 0xffffffffffff0000) (L 0xffffffff00550055) (L 0xff88ff88ff88ff88) (L 0xfffffffff0f00000) (L 0x11111111ffffffff) (L 0xff55ff5500000000) Z Z) (N (L 0xffff) (L 0xffffaaaaffffaaaa) (L 0xf000fffffffff) (L 0x50000ffff0000) (L 0xa0f0a0f0f0f0f0f0) (L 0xffff555555555555) Z Z) (N (L 0xf0f0f0fffffffff) (L 0xa0a0a0a0f0f0a0a0) (L 0xa0f0a0f0a0f0a0f0) (L 0xf0f0f0fffff0f0f) (L 0xaaaaffff0000ffff) Z Z Z) (N (L 0xcccccccc00000000) (L 0xffffff00ffff0000) (L 0xfcfc0000fcfc0000) (L 0xa0f5a0f5a0f5a0f5) (L 0xcccccccc44444444) Z Z Z) (N (L 0xffffffff00000055) (L 0xff00ff00ffffffff) (L 0xffffffffffff) (L 0xff50ff50ff50ff50) (L 0xdddddddd00000000) Z Z Z) (N (L 0xf0f0f0f0f0f00000) (L 0xffffccccffff0000) (L 0xafaaafaaffaaffaa) (L 0x5f5f5f5f) (L 0xf0f0f0f050500000) Z Z Z) (N (L 0xa0a0a0a0ffffffff) (L 0xf0f0000ffff) (L 0xf5f0f5f0fff0fff0) (L 0xfcfc0000) (L 0xf0f5f0f500000000) Z Z Z) (N (L 0xffffffff55555555) (L 0xaaffaaff00550055) (L 0xffffaaaa00000000) (L 0x550055005500ff) (L 0xf5f5f0f055550000) Z Z Z)) (N (N (L 0xaaaaaaaa00000000) (L 0xfcfcfcfcccccfcfc) (L 0xffa0ffa0ffa0ffa0) (L 0xfffffffffcfc0000) (L 0x5555555500005555) (L 0xff55ff55ff00ff00) Z Z) (N (L 0x55555555ffffffff) (L 0xfffff0f0ffff0000) (L 0xc0c0c0ccccccccc) (L 0xf000f00ff00ff) (L 0xa0f5a0f500000000) (L 0xffff5555ffff5555) Z Z) (N (L 0xffff0000ffff) (L 0xf5f0f5f0f5f0f5f0) (L 0xaaaa0000ffff0000) (L 0x4444444444444444) (L 0xaafaaafa00500050) Z Z Z) (N (L 0xffffffaa) (L 0xcccc0000) (L 0xffaaffaaffaaff00) (L 0xaaaaaaaaaaaaffff) (L 0xccccccccffffcccc) Z Z Z) (N (L 0xaaaaaaaaffffffff) (L 0xffaaffaaaaaaaaaa) (L 0xf0fffff0f0fffff) (L 0xff55ff55ff55ff55) (L 0xdddddddd55555555) Z Z Z) (N (L 0xf0f0f0f0fffff0f0) (L 0xffffffff55005500) (L 0xc0c0c0c000000000) (L 0x77777777) (L 0xf0f0f0f0f0f0ffff) Z Z Z) (N (L 0xffeeffeeffeeffee) (L 0xf0f0000ffff0000) (L 0xfafafafa00000000) (L 0xff000000) (L 0xf0f5f0f500550055) Z Z Z) (N (L 0xaaaaaaaa) (L 0xc0c0c0c0c0c0c0c0) (L 0xffffcccc00000000) (L 0x5f005f005f005f) (L 0xf5f5f5f5f0f0f0f0) Z Z Z)) (N (N (L 0x55005500550055) (L 0xfff0fff000000000) (L 0xffaaff00ffaaff00) (L 0xaaaa0000) (L 0x5555555544444444) (L 0xfff0ff00ffffff00) Z Z) (N (L 0xffffff00ffffff00) (L 0x5f5f5f5fffffffff) (L 0xf0f0f0f0f0fffff) (L 0x110011ffffffff) (L 0xa0f5a0f500550055) (L 0xffffffff00500050) Z Z) (N (L 0xffeeffeecccccccc) (L 0xaaaa0000aaaa0000) (L 0xf0f00000ffff0000) (L 0x55005500ffaaffaa) (L 0xaaffaaff00ff00ff) Z Z Z) (N (L 0xffffffffaaaaaaaa) (L 0x5f5f5f5f00000055) (L 0xffff0000ffffffff) (L 0xcccc0000ffff0000) (L 0xccccffff0000ffff) Z Z Z) (N (L 0xffaaffaaffffffaa) (L 0xffccffcc00000000) (L 0x33330000ffff0000) (L 0xfff0fff0fffffff0) (L 0xddddddddcccccccc) Z Z Z) (N (L 0xffffffffff00ff00) (L 0x44444444cccccccc) (L 0xcccc000000000000) (L 0x88888888) (L 0xf0f0f0f0fafaf0f0) Z Z Z) (N (L 0x5555555500000000) (L 0x5050505050505050) (L 0xfcfcfcfc00000000) (L 0xfff0fff0) (L 0xf3f3f3f333333333) Z Z Z) (N (L 0x5f5f5f5f5f5f5f5f) (L 0xcc00cc00cc00cc00) (L 0xfffff0f000000000) (L 0x30303030303ffff) (L 0xfafafafafffffafa) Z Z Z)) (N (N (L 0xf0f0f0f000000000) (L 0xffffffffffaaffaa) (L 0xffaaffaa55005500) (L 0xf0f00000) (L 0x5555555550505050) (L 0xfff0fff055505550) Z Z) (N (L 0xffffffaaffffffaa) (L 0xfff0ff00fff0ff00) (L 0xf5f0f5f0f5f0f5f) (L 0x440044cccccccc) (L 0xaa00aa00ffffffff) (L 0xffffffff00ff00ff) Z Z) (N (L 0xaaaaaaaaffffaaaa) (L 0xf0f0f0f0ffffffff) (L 0xf0f0f0f030303030) (L 0x5555555555550000) (L 0xaaffaaffffffffff) Z Z Z) (N (L 0x5500550055005500) (L 0xa0a0a0a0ffffffaa) (L 0xffff5555ffff0000) (L 0xccddccddccddccdd) (L 0xccddccdd00000000) Z Z Z) (N (L 0xa0a0a0a000000000) (L 0x50005000500050) (L 0x33333333ffffffff) (L 0xfffafffa00000050) (L 0xdddddddddddd0000) Z Z Z) (N (L 0xcccccccc) (L 0x55550000ffff0000) (L 0xeeeeeeee00000000) (L 0xa0a0a0a0) (L 0xf0f0f0f0fcfcf0f0) Z Z Z) (N (L 0xffffffffcccccccc) (L 0x8888888888888888) (L 0xfcfcfcfcccccccdc) (L 0xffffaaaa) (L 0xf4f4f4f4f4f4f4f4) Z Z Z) (N (L 0xaaaaaaaaffaaffaa) (L 0xccccccccffffffff) (L 0xffffff0000000000) (L 0x3030303ffffffff) (L 0xfafafafaffffffff) Z Z Z)))
def p8u4d0 := pageBank E 12 1 9 (L 0x1fc)
def p8u4d1 := pageBank E 11 7 15 (L (p [0xfec17dad7,0xb4776cf6e3f587f3]))
def p8u4d2 := pageBank E 10 25 24 (N (L (p [0x6403da6402da642d,0x5a64239a8c03ea8c,0x2ea8c2d6a8c23aa,0x8c33ca0c03f20c02,0xf20c2d720c23b20c,0x33d20c47e20001fa])) (L (p [0x97b,0x4087b0003fa0025,0x7b58037a58027a44,0x3ba4402ba442d3a])) Z Z Z Z Z Z)
def p8u4d3 := pageBank E 9 22 33 (N (L (p [0x4402,0x41d001208ce800c,0x812b4c804085a002,0x419ad0023025aa30,0x810d40048476a00,0x604b90601021c80,0x1807e2004807720,0xc2201d8800000fe4,0x5f2000007f1])) (L (p [0x810f40000257a0,0x4bd0012009e8,0xb006f20044093a])) Z Z Z Z Z Z)
def p8u4d4 := pageBank E 8 4 29 (L (p [0x24013c803025,0xc708812620040879]))
def p9u3d0 := pageBank E 12 1 9 (L 0x1fb)
def p9u3d1 := pageBank E 11 21 15 (N (L (p [0x7ff6d7ec2fd8,0x5bb07f40be96fd2d,0x7a47f48ee99fd33d,0xa8ff51fa83fd07f2])) (L (p [0x43f,0xb16f647eddfd8dfb])) Z Z Z Z Z Z)
def p9u3d2 := pageBank E 10 122 26 (N (L (p [0x308ee48,0x407f20501dc82007,0xf21d01fc80c6ff23,0xd01fc86807f20310,0x6c80c03f1030b7c4,0xc23f10308ec40c3,0x3f10311fc40007f9])) (L (p [0x1f11faa8,0x847ea1a11fa80847,0xea0211ea814077a0,0x601fc87c07f2001b,0xfe8007bfa0201fc8,0x807b200106e80c0,0x3f90300be40c23f9])) (L (p [0x210cf681,0x4335a1d0cf681833,0xda1f0cf6a8433da0,0x20cf6808339a1d11,0xfa80145fa2300fe4,0x8c02f92111fa8144,0x76a0811fa81847ea])) (L (p [0x1100fe44,0x402f92108ee81423,0x3a0808ee87423ba0,0x608ee87c23ba1a08,0xee800d3ba050cde8,0x2033da0050fe8683,0x3da1900fe46402f9])) (L (p [0x80b7e80,0x25fa1a0b5e85803,0xf91600be4202d7a1,0xd0b5e8182d7a1f0b,0x5e8482d7a00095e8,0x82d7a020b4e8580,0x3790608fe80823ba])) (L (p [0x200ee80,0x87fa00187e8007d,0xfa00137e86802fa0,0x1023e804087a0200,0xbe80802ba0121be8,0x460fa011f3e8980,0x2fa0000fe4842d7a])) (L (p [0x5014ec0,0x813bb02036cc080f,0xba0003ee88402fa0,0x500de814027a0800,0xbe87402fa0600be8,0x7c02fa00027e8040,0x97a00025e80803fa])) (L (p [0x52fe8001b7a000a,0xfe80151fa00077e8,0xa5fa00537e8001,0x3fb02037cc000ffa])))
def p9u3d3 := pageBank E 9 201 33 (N (N (L (p [0x1406,0x1198900308ec5d01,0x8476218dc23b1f40,0x611d8b40308ec430,0x881f62000c0fb114,0x619b880a101fc40,0x5100fe2001407790,0xc03f8801f01fc4,0x100fe2000807b1])) (L (p [0xc,0x17c801f00be4000,0x812f2000803f9000,0x401dc8000095e800,0xa85bf2000053fa00,0x29ed000030fca1,0xb004f2405802f90,0x24017cac01021e4,0x52805f20001c57a])) Z Z Z Z Z Z) (N (L (p [0x6,0x3ef88003537c4034,0x80f62280c0371000,0x604f88601025c400,0x1812e2188003b100,0x643f88003187c40,0x194be2003807f12,0x616f8801201fc4,0x181fe3080c23b1])) (L (p [0x14c,0x17cc801020eae00,0x810b4c0040872480,0x2043c8401021e800,0x3805f21004083a08,0x2135d040700ae42,0x1300564008402f90,0xa01bc8005009e4,0x4005f2007402f9])) Z Z Z Z Z Z) (N (L (p [0x40,0x15c8001293e4007,0x5f2300c23f1080,0x611d8800003fe450,0x184672300c23b17c,0x611d8801103ee40,0x1f72000d4bf10,0x615f88003547c4,0x1300fe200e807d2])) (L (p [0x12,0x17d040600bc8001,0x12f4001c03f9140,0x4011d040900ae820,0x3005640008093a00,0x413dd040700ee40,0x380772000486f90,0x2307c80011f3e4,0x109b64009802f9])) Z Z Z Z Z Z) (N (L (p [0x812,0x3d900021bec8201,0x81f62000c41b1140,0x6013c8c0300bc5f0,0x1805e200dc02f900,0x7a017c8003025e42,0x1807e2100c03b10,0x4001dc8000297e4,0x3bf218040879])) (L (p [0x4,0x14dd0002076c8004,0x81f7410180fb2008,0xa02dd000503ce800,0x301f6401140fba00,0x407dc8000025e80,0x810f4000408f90,0x48049d002e02568,0xc012e400040879])) Z Z Z Z Z Z) (N (L (p [0x8c02,0x43c80a800be4000,0x4dfd4000235ea013,0x23e5000911fa820,0x308fc42808472a08,0x1223d5040611e880,0x1836f2000c6ff10,0x3aed003d01fc4,0x480fe428080732])) (L (p [0xed7a00,0x8ef5000053de80,0x1c2f40000dfea0,0x14fd0002077c8,0x301fe400081b3a])) Z Z Z Z Z Z) (L (p [0x1c,0x11dc801906de450c,0x804f2028402f9000,0x15fcb201023e590,0x810f2005402f900,0x3243ec80090cf682,0x3067a42808331a0,0x81219cd04060ce48,0x263b4028802f9])) (L (p [0x24,0x29d001200de520b,0x4f200480279082,0xc01bc841600ce400,0x836f200001b7900,0x1c11fc800908ee82,0x304764304402f90,0x82201dca201021e4,0x20880572005423b9])) (L (p [0x2a,0x16bc80008fde8000,0x456f400382d79005,0x216bd00290b56803,0x85ae40049753a00,0x2429bd001214d680,0x9186e400242d7a0,0x80c16b90012015e8,0x20485a7410182d32])))
def p9u3d4 := pageBank E 8 130 42 (N (N (L (p [0x480302,0x4c401700c0951000,0x92025c400188009,0x31000003385c4000,0xcdfe100002901f,0xc40000a407d10074,0x308e4400280c0f3,0x100003703ec40228,0xc0fb100009801f4,0x400002407f1000a0,0x201cc400102407b1])) (L 0xe03fc40010380fb1) Z Z Z Z Z Z) (L (p [0x207,0x7c40000081db1004,0x1020e40001c002,0x7900006f00ba4004,0x80c23b100000603f,0xc40030440fb10000,0x503ce40000180fb,0x100004503ee40000,0xced710000034778,0x400000d4f7100000,0x3025c400000125f1])) (L (p [0x8e00,0xba400026002d9000,0xa7009e40000e807,0xd10000030a7c4001,0xc1b310004030a6,0xc400480c0fb1008a,0x201ec40000e802d,0x900120300bc40010,0xc097108120300ac,0x40010dc02b100040,0x3024c400100c27b1])) (L (p [0x246100,0x9c40090080279002,0x402008e400105827,0x39000012009e4000,0x81b390000110a6,0xe400103823b10012,0x1100ae420304402b,0x1082201020e40003,0x5402f9903201020e,0x580c804087101aa0,0x1021e40001d80279])) (L (p [0x6100,0xbc40000040879008,0xc290b5280002482d,0x71000012235a8009,0x118534a000012495,0xc40000502d790004,0xe0b5c4000048127,0xa0004140b4e40010,0x382d31002402048e,0x80092e8023900242,0x9009e40090a40259])) (L (p [0x242e00,0x9640090600271000,0xe01021e400005002,0xf9000404098e8022,0x80802b9080e01020,0xe400105002b90000,0x900be400101802f,0x1000a02008e40010,0x2402b900040600ac,0x400011853ca00002,0x900be40000a402d9])) (L (p [0x40102,0xe400100426b9001,0x20700ae420301c02,0xb1000407024e4000,0x1c27b90000020a6,0xe400001c09390000,0x1403ee40000980fb,0x100042600ac405d0,0x40839005201021e,0x4014804085900c20,0x1021c40090900239])) (L (p [0x221,0x66800001c1b39000,0xe03ec40001080f,0x9a00000903ee4001,0x180fb1000106025,0xc40120040839005c,0x10216400c004087,0x1000009021e80010,0x40879000c0700bc,0x400001c097900000,0xa7e4001024083a])))
def p9u3d5 := pageBank E 7 20 43 (N (L (p [0xa010f20,0x44200a64011404,0x41c800105008390,0x461480592000012,0xa1e4004804141c8,0x91180269244614,0x80492002402098e4,0x88403c8800480,0xc087104090181062,0x4203e6401185,0x203e0802100c0f91])) (L (p [0x20204c72,0x1207020e401180,0x20434c6148040849])) Z Z Z Z Z Z)
def p10u2d0 := pageBank E 12 1 9 (L 0x1fa)
def p10u2d1 := pageBank E 11 36 17 (N (L (p [0xcfd,0x3ffe8aff4f7fa02f,0xd016e9fbf439fa0b,0xfd0dfe9e3f495fa0,0x1fc80be40ff207f1])) (L (p [0x2ffd,0x47e8e7f43bfa38f,0xd037e87ff509fa0f,0xfd0d7e973f459fa5,0xbfd2bfe937f483fa])) (L (p [0x2,0x1fd02fe816f465fa])) Z Z Z Z Z)
def p10u2d2 := pageBank E 10 302 27 (N (N (L (p [0x2d80fe203557,0xc69c03f890407f10,0x600fe27f01fc4560,0x3f880c41f1018836,0x2e601fc4fc03f887,0x7f1019dfe26a01,0xfc406d6f8b8407f1])) (L (p [0x19005f22f00f,0xe45e017c82003f90,0x4005f23900fe4720,0x17c87403f90e805f,0x23800fe470017c81,0x803f903005f21f00,0xfe43e017ca1003f9])) (L (p [0x1901bf42f037,0xe87806bd000797a1,0x101bf400117e8440,0x6dd00045ba1501bd,0x400157a80c0efc80,0x1df90287ef41f03,0x7c83e067d07ca5f9])) Z Z Z Z Z) (N (L (p [0x1080fe20501f,0xc40a03b88c807f11,0x780fe20801fc4720,0x3f887407f11c00fe,0x2031bfc47a03f8a1,0x7f10780fe21a01,0xfc4b803f88b007f1])) (L (p [0x786ff400057,0xe800abfd00183fa0,0x2177405255e800b,0xfd0e095ea000dbf,0x42100fe442017c81,0x403f902806f20500,0xbe40a013c8c803f9])) (L (p [0x13af45a046,0xe8005add12c11ea0,0x12fd4080afe4001,0x5fc814737a1c823b,0x4050ede8da1dbd00,0xdb7a2c87774002c,0xee80a38bd0140d7a])) Z Z Z Z Z) (N (L (p [0x2b80fe24d01f,0xc48203fc83007f91,0x580ff27b01fc4040,0x3fc80807f10100f7,0x20201ec40620fc80,0xc41b90580fe21b01,0xfc4f003f892807f1])) (L (p [0xe023b4004ed,0xe8382cf501417fa0,0x282ef400147e800c,0x2fd03017da0102fe,0x40205ec80086dd00,0x7ff90286ff4050d,0xde800b6fd06c11da])) (L (p [0x2dfd0001bf90,0x28b6f405315e80a0,0xdbc8001b7900176f,0x40019fa80066fd00,0x115f902823f40504,0x5e89c08fd138117a])) Z Z Z Z Z) (N (L (p [0x280ff20501d,0xe46403fc8bc07f90,0x400ff23901fe43a0,0x3fc8e007f90300ff,0x20601fc43e03fc87,0xc07f1018dff23d01,0xfe41e03fc86807f9])) (L (p [0x1c80b74020ee,0xe87002dd0080dba0,0x101b641f016e8200,0x2dd00835ba010c77,0x40a016e86c02dd00,0x80fb90001f720057,0x7e80a1cbd0016ffa])) Z Z Z Z Z Z) (N (L (p [0x100572012a3,0xe4ca017c9f802f90,0xe005f20b00be4360,0x17c80486f92c005f,0x27800be494017c80,0x460f940005f2011f,0x3e44c017c88407f9])) (L (p [0x101bf402037,0xc81e02dd00835fa0,0xc7f40220ee8180,0x2dd0ac05ba0101ff,0x20003fe44202dd01,0x405ba0280a740204,0xee89002dd00811ba])) Z Z Z Z Z Z) (N (L (p [0x7805f21a00b,0xe4b8017c8b002f92,0xd805f25700be49a0,0x17c80408f900810f,0x29f00be482017c83,0x2f93f805f22b00,0xbe4f6017c80802f9])) (L (p [0x2832f40023f,0xe81808ed0300dfa0,0x7833740033fe8560,0x6fd00187fa1080bf,0x405015e80409fd00,0x13fa010cb742f01,0x6e80408fd0083bfa])) Z Z Z Z Z Z) (N (L (p [0x100772012a7,0xe4ca01fc9f803f90,0xe007f20b00fe4360,0x1fc80487f92c007f,0x27800fe49401fc80,0x461f940007f2011f,0x7e44c01fca1002f9])) (L (p [0xd0b2f40044e,0xe800befd16c11fa0,0x2cbf4052bde800a,0xcfd00189fa0021f7,0x4005efe89a08fd13,0x40df200207f40052,0x7e48206fd000c9fa])) Z Z Z Z Z Z) (N (L (p [0x7807f21a00f,0xe4b801fc8b003f92,0xd807f25700fe49a0,0x1fc80409f900812f,0x29f00fe48201fc83,0x3f93f807f22b00,0xfe4f601fc80803f9])) (L (p [0x14bf200607,0xe81e08fd03c0dfa0,0x2cff4050d5e8101,0xafd00163fa00317f,0x4500d6e80050dd00,0x17ffa2e023b40816,0x7e800affd000a3fa])) Z Z Z Z Z Z))
def p10u2d3 := pageBank E 9 865 36 (N (N (L (p [0x400cefd10054807,0xf10039407f1029a8,0x7f1029a80771002,0x6c07f1079a807f10,0x4e407b1061a807d,0x11c00dade1005440,0x7f1004e007d102b8,0x407710049407f100,0x49007710048807b1])) (L (p [0xc41b10300c41,0xf1001b807f900158,0x7d90000807f1028,0xc41390300c41b10,0xf80c41b13700c41b,0x92b00c41990100c4,0x1b10000807b10282,0xc07f10282c077100,0xa007f10030807f1])) (L (p [0x25c02f90025c02,0x792c00408f92c004,0x8790116002b90d9,0x6002d93c00408790,0x21402b90042c02f,0x9250040879000d80,0x2f900005e4f90081,0x607900004bcf915,0x80460e90100460f9])) (L (p [0x2ac02f90030402,0xf90021403b902928,0x279002c002f91c1,0x2802e9000d803f90,0x280460790e80460e,0x90026403d902a000,0x2790007402f90037,0xc0379028047c7903,0x47cf10007c02f9])) (L (p [0x406802f9002c402,0xf90031402f900140,0x3b9002fc02f92e0,0x2002d9040b002f90,0x2bc02f90014402f,0x90022403b9002f80,0x2f92d82002f90295,0xc0279002b002f900,0x31002f90021c03b9])) (L (p [0x280fb9000d80f,0xb9011a40fb100084,0xfb9000140fb9000,0x140f39000200fb90,0xe40fb9000740fb,0x9000e00fb9000180,0xfb9000180fb10007,0xc0fb90001da5b900,0x1140fb9000680fb9])) (L (p [0x16c2bf90015c1b,0x7900001d7f900001,0xf9f9001342bf9001,0x341df10000209f90,0x2149f90001949f,0x1001041df9001900,0xdf200001a9f90003,0x1b79000011bf900,0x302bd90011c0cfa])) Z) (N (L (p [0xe80c41b1018dc41,0xb11e80c41b13700c,0x41b10d00c41b12b0,0xc419102b9807710,0x51407f1002b807f,0x1028700771002dc0,0x7f10e02007d10027,0x407710e0b007e102,0x80ceff10280cef71])) (L (p [0x1080807b10280807,0xb102808073101024,0x7b12400807b1010,0x2007b11c80807b10,0x107407b11c00807b,0x10100c6fb11e8080,0x7b10800807b10106,0x807b1010c407b105,0x807b11b00807b1])) (L (p [0x580408f90580408,0x790602c02d90102c,0x2f10102c02b1002,0x1802b9000d402f90,0x786c02f90d80408f,0x90d8040879000280,0x2f900005e8f90081,0x86790000590f901,0x486f90100486b9])) (L (p [0x30802f90602c03,0xd90102c03f10102c,0x3b10021803b9028,0x6c02f90286c02790,0x2d802f90d82002d,0x90786c03f9000280,0x3f90280486790400,0x486d902960027900,0x2002f90025c0379])) (L (p [0x1e0180279000f002,0x791101802f900088,0x2f91101802b9000,0x8802b91501802e90,0xa802e90009802f,0x90287c02790f8180,0x2f1000047cf90030,0x2f90782002f907,0x81802f9028680279])) (L (p [0x4015ba001b005,0xba1b0080db210808,0xfb9028080f39010,0x240fb9000240fb90,0x1200fb9010200fb,0x9010740fb9010180,0xfb9010180fb12280,0x80fb9000400fb901,0x680fb9000c40fb9])) (L (p [0x7c1df100014a5,0x7900018a5f1000f4,0xa4f900098a5f1000,0x3c2bf90003c1df90,0x681b79000682bf,0x900001d5f9001401,0x1ba00001f7f90017,0x2bd9000b02bf900,0x14410fa0000117f9])) Z) (N (L (p [0x53007f10050407,0xb10047007e102830,0x7710011c07f1060,0x2007d11e83007f10,0x783007b10000d53f,0x10019c07f11780c4,0x1b1001b807f10015,0x807d11080c41b102,0x80c41310400c41b1])) (L (p [0x2407f1010c807,0xb11780807b101020,0x7f10107407f11e8,0x807f10780807b10,0x106807f1000c407f,0x10110407b1060080,0x7b11580807b10280,0x807390102407b901,0x1807b10f80807b1])) (L (p [0x100426b93580802,0xb900810a87901004,0xa8b90026802d9001,0x2f90010002f10,0x390027932804087,0x90119402b93f0040,0x8790027402790e0b,0x2e90e00408f90e,0x408790000592f9])) (L (p [0x26803d90010003,0xf90010003f132818,0x2f9003900379011,0x9403b9002b802f90,0x28700279002dc02f,0x90e02002d9002740,0x3790e0b003e90000,0x193f90282c02f902,0x82c0279000a002f9])) (L (p [0x28740279001b403,0x790016403b936874,0x279001b402792c8,0x7402b90016402b90,0x28e002790000460f,0x9028180279190180,0x2f91781802f9000f,0x3790008803f900,0x8803b9000a803e9])) (L (p [0x10a80da2010181d,0xb1000081db100008,0xa5b90004013ba080,0x811ba080080db20,0x889b902808633,0xa010c40db2000092,0x1b902828053a000e,0xc05ba000ec04ba05,0x8119a050080db2])) (L (p [0x93b90001455,0x6a000f01d7900088,0x1df9000881db9000,0xa81de9000141d790,0xc81df9000bc1df,0x9000386ef900038e,0x1790003923f90003,0x923b900038dfe900,0x387df10007c1b79])) Z) (N (L (p [0x31407f12806807,0xb10014007b1002fc,0x7f12e02007d1040,0xb007f1002bc07f10,0x14407f10d0b0077,0x10022407b1002f80,0x7f12d82007f1002c,0x807f10280d557104,0xd55f10054c07f1])) (L (p [0x20407f12081807,0xf10019007f102830,0x7790011c07f9060,0x2007d90601807f10,0x783007b90019c07f,0x91581807f10030c0,0x7f10002407f90101,0x807f11080807f102,0x80807710102407f1])) (L (p [0x100408f90100408,0x79000c402f901004,0x26f90000426f9011,0x402b90600802b91,0x580802b90800802b,0x90106802b9010040,0x8b90100408394f80,0x802b9010c402b905,0x802b91b00802b9])) (L (p [0x1c80802b90107402,0xb91c00802b901018,0x3b10101802b9010,0x1802b10f80802b90,0x800803b901004093,0x9010c403b9050080,0x3b91b00803b90100,0x427b93580803b903,0x4a8f901004a9b9])) (L (p [0x19802f90282002,0xf902820027900138,0x3790016803b9001,0x2c03e92702002f92,0x7020027900138027,0x92d02002b9001680,0x2b92582002e90012,0xc02e9028e402791c,0x82002d90000486f9])) (L (p [0x1a008133a000d005,0x3a0b80813aa0005c,0x5aa000080db2010,0x2429b90000829b90,0x12013ba0000947b,0x90102410ba000082,0xbb9000081db90280,0x80d32010240db224,0x80db21e0080d32])) (L (p [0xe42bd9000741b,0x79000e01b7900018,0x1b79000cc0dea001,0x980df20001915f90,0x19197900001197,0x90001893f9000001,0x3fa0000093f91101,0x893b90001893b900,0x14453a0008893b9])) Z) (N (L (p [0x4f807f10049c07,0xf10052807f11eaec,0x7b1002ec07b11e8,0xe807d1000e807f10,0xe807d10047407f,0x1028f40771003000,0x7f10782007f1002c,0xc07f102868077104,0x6807f1002c407f1])) (L (p [0xc6ff10287c07,0x710300c6ef100280,0x7790007c07f1000,0xe807d90001807f10,0xf8f406f10782007f,0x90781807f10295c0,0x771002b007f10031,0x7f10021c07b100,0x2f407f12682007f1])) (L (p [0xc00408790c00408,0x714f804087920804,0x8790019002f9078,0x3002b90600408f90,0x6004087900005eef,0x93f8040879158040,0x8790000594f93d80,0x408790044002f907,0x80802b90106802f9])) (L (p [0x101802f10780803,0xb9010040979000c4,0x3f90110403b9060,0x803b91580803b91,0x80802b902808033,0x90280802b9028080,0x2390102403b90102,0x402b92400803b924,0x802b90102002b9])) (L (p [0x1281b79000020b,0xf900000d9fa000b4,0x3f9028b40379000,0x40979000b402f90,0x408f9028b4027,0x9029880279000040,0x879001740379000c,0xc03e90019803f900,0x1740279000cc02e9])) (L (p [0x180ff9000180f,0xf1001140ff90003c,0xfb9000680ff9001,0x40fb9000300fb90,0xac0fb9000080fb,0x9000081bb9028085,0xb3a02808c5320280,0x81b39000081b3910,0x80812ba02808133a])) (L (p [0xeb79000219d,0xb9000019db900014,0x976a001382bf9001,0x382b79001682bb90,0x12c2be9000142bf,0x9000142b7900054e,0xdf900054ed790005,0x605b90005487d900,0x551de9000e41b79])) Z) (N (L (p [0x27007f10000e11,0xf1028e407711c820,0x7d1028740771368,0x740771001b407712,0xc87407b10016407b,0x10049807f10000e0,0xff1028e007710280,0xc6f715000c6f7100,0x28007710051807f1])) (L (p [0x1740779000cc07,0xe90019807f102818,0x7711901807f1178,0x1807f11e01807710,0xf007711101807f,0x10008807f1110180,0x7b10008807b11501,0x807e1000a807e100,0xf407f10f81806f1])) (L (p [0x1200408b90009002,0xb91700408f917004,0x8d9000b802d90c0,0x408f10006002f10,0x811ec7912004087,0x9120040839008119,0x791700408791700,0x4085900810bc798f,0x40879008118e79])) (L (p [0x1581802f90030c02,0xf91080802f902808,0x379028080279000,0x2403f90102402f90,0x2402f9010c803b,0x9010c802b9178080,0x3b91780802b90102,0x2f90107402f901,0x1803f10101802f9])) (L (p [0x307fd9000087f,0xf1000087fb10006c,0x1bf90286c5b5a028,0x6c1b790006c1b790,0x203f90006c2bd,0x90786c11da000141,0x57a0000077fa0000,0x76fa0002811da00,0x3c15ba00001ddf9])) (L (p [0x780811ba0000121,0xf902830053a0011c,0x5ba06008119a060,0x80db20019c05ba1,0x58080db2000240ff,0x9010180ff1000840,0xff9000140f79000c,0x80fb9000bc0fb900,0x200ff9000740ff9])) (L (p [0x151f79000153d,0x3a00015b379000b4,0x1b79001881b79000,0x481b79000481a790,0x4b81b79003781b7,0x900001a7f9000201,0xbf9028201b790002,0x1b7900020ebf927,0x20eb7900020eb79])) Z) (N (L (p [0xb407f10000db1,0xf1028b407710280d,0xb171001740771000,0xcc07e10000e13f10,0x282007f102820077,0x12702007f1270200,0x7710013807712d02,0x7b10016807b125,0x82007e10012c07e1])) (L (p [0x5e0f9410047c,0xd90020802d900005,0xdef9132580279002,0x5802792689802f11,0x30040879001ac02f,0x90109802f1010980,0x2b90109802b10050,0x2f9004a402f902,0x8b40779029880771])) (L (p [0x22402b90046c02,0xf9002c802f900005,0xf2f90021c02b9004,0x4402f90020402f90,0x5f0f942004087,0x90780408790d0040,0x8792e00408791600,0x408792d80408792b,0x8040879268040879])) (L (p [0xf80408790001403,0x7902804087900014,0x279120040939170,0x409590c00409710,0x8402f92081802f,0x90019003f9028300,0x2790011c02f90602,0x2d90601802f907,0x83003b90019c02f9])) (L (p [0x9ff900001db,0xf902830175a02808,0x17720002c0ff1028,0x817b20280817320,0x102417b20000851b,0x20800817b2050081,0x7920102c0fb10002,0xc0fb100001fdb900,0x147ff9000147f79])) (L (p [0x29f90017405,0x3a000cc05aa000bc,0x13ba0000915b9000,0x2410fa000082bf90,0x81df9028080d7,0x2010c80db21e0080,0xd72010880db2010a,0x80de2010181df100,0x81df10003c13ba])) (L 0x11ff9) Z) (N (L (p [0x602c07d10021807,0xb10286c07f10286c,0x771002d807f10d8,0x2007d10786c07f10,0x2807f1002ac07f,0x10030407f1002140,0x7b1029280771002c,0x7f11c12807e100,0xd807f10053407f1])) (L (p [0x100460b90e00460,0xe900005e2f94c804,0x60d90026402d9250,0x460e90037c02794,0x408790120002b,0x9008107c79000058,0xef9060047cf90100,0x47cf9010047cb938,0x8047cb9001c402b9])) (L (p [0x1c403b90020803,0xd902898027900018,0x2f90f89802f1002,0x580379001ac03f90,0x109803f10109803b,0x1002cc02f900004e,0x6f92806802b90014,0x2b9004a802f900,0x5f4f90d0b00279])) (L (p [0x2f402f92682002,0xf92681802f100204,0x3f9108040879040,0x408f90009003b90,0xb803d90006003f,0x1190040879178040,0x8790400408791c80,0x408790e80408791c,0x40879030040879])) (L (p [0x1c80fb90001cd1,0xb9002d00fb900380,0xfb9001a40fb9001,0xa40fb100001737a0,0x701b790000201f,0x9000702bd9000018,0xd7a0e02059ca0014,0x439ea0002c1bf902,0x82c1b790002c1b79])) (L (p [0x301df90783011,0x9a078300dba000ac,0x1df900001d9f9000,0x81b79000080df20,0x829f90008412f,0xa00014137a000d01,0x37a0008813ba0005,0xc13ea000002fea00,0x813ba0002429f9])) Z Z))
def p10u2d4 := pageBank E 8 626 45 (N (N (L (p [0x1b,0x8ac03c880000b901,0xdc400006300ee21c,0x40b007c10014438,0x3f08145a033bd44,0x1d00fa200728,0x2007d100001c603f,0x88000ae301dc4000,0xf4d80fe205061a80,0x751000313603e883,0xc186a01e44000094,0xee200005500771])) (L (p [0x1202,0xc02041c860160102,0x1c4007900810f20c,0x580408590102c02,0x438840040b00ac4,0x40b008116202058,0x408310500816014,0x8808160109ac4008,0x6008107200000d40,0x8f9000006a043c80,0x43500ac4001b00,0x9cdf20f0d8040879])) (L (p [0x500,0x810014c828040600,0xac40010050077200,0x3600802b91b0080c,0x1588140401098e4,0x90084d7202030,0x426b10000808139,0xc800040900ae4d60,0x203005620011004a,0x8b90002402545c80,0x800600bc4046503,0x56200002e40279])) (L (p [0x4,0x8160d3c800009306,0xde4000c05836b200,0x102c1b710001416,0x7b8800040b06ec4,0xa02058366200010,0x2c1b31000081614d,0x8800000227ec4001,0x482f6400080085,0x1b2000081644d881,0x4140205c48000a01,0xa32400080281792])) (L (p [0x812749c80000023a,0x4e400340b80a5400,0x285c052a0000004,0xed880068020a4e4,0x17010535200108,0x828b90001404149,0xc800041468ce4000,0xa04f720001051a,0x1a90000a3014d880,0x480a6e4000004,0xa8f72000102028b9])) Z Z Z) (N (L (p [0x1,0x47403a88001e9c01,0xfc400500400f6200,0x2882006f1000027a,0x3f8800012d01fc4,0xc4e00fa200005,0x2007f1000307403e,0x883c180801e44000,0x501aa6e2000400d5,0x3d1000027603d880,0x12301ec4003a01,0x8832200004e807b1])) (L (p [0xd,0x802135c809060109,0xa640002418053202,0x2000426b13580802,0x41c80802042a0e4,0x9a00810b200012,0x6802990010002043,0xc8008001021c4046,0x500810721c160040,0x8691207002041c87,0x2042f1a4381800,0x810e20000005ea79])) (L (p [0x2400,0x80c01588f0040600,0x8c4042a030054200,0x109802b10004012,0x15c840040800ae4,0x2002030056200000,0x83db90102402041,0xc9200401020e4040,0x6008106200028080,0x2390280862011c80,0x8620600ac40a0a01,0x472001d80802b9])) (L (p [0x29e07dc8000ab403,0xce400009a81f7200,0x5a0180fb10000240,0x7dc801c00603ec4,0x3e01f7200348,0x180fb1000012a07c,0xc800007c03ec4000,0x4a81f220000001f,0xf790000000e9bc80,0x382c0af2400510e,0x2194000007117e9])) (L (p [0x8407ec800000603,0xfc4000f0401f7200,0x28300f39000008e,0x7dc800180803e64,0xc0301f6200001,0x9c0fb9000ac0c07d,0x88000a0247ce4000,0x5013666200010b41,0xb3900008c40d9880,0x2402068e400026f,0x366200010241b39])) Z Z Z) (N (L (p [0x1b,0x80403d8800045601,0xe4400050100e6200,0x102407b10283016,0x3a8814362d01d44,0x1e1b0400fa200028,0x280771000007603f,0x8800003b01bc4000,0xa0400fa200078280,0x7b100000d803f880,0xa4b01d8400bb1d,0xf2200a48e807d1])) (L (p [0x41e5c840040102,0xe44e02008107200,0x138040839010b802,0x40c8083001020c4,0x431008107200080,0x2802b90500802045,0xc8280401020e46c0,0x2008107200010059,0x6b90000808135c80,0x80204098e4000202,0x4c72000500426b9])) (L (p [0x600,0x810014c830040600,0xac4006701005722b,0x101802b1028085a,0x11c8140462008c4,0x2008107205010,0x2402390005c0401d,0x48d00409008e4003,0x4010047217010240,0x2a90005c04015480,0x900900ae40a0203,0x462020481802b1])) (L (p [0xa,0x80c07d0800fa0603,0xec400003e81f6200,0x301da5b10011484,0x7cc800004203ee4,0x2101f3200000,0x180fb1000148a079,0xc8008a0603ec4007,0x20401f7200390180,0xfb1001c834079c80,0xa07344e4000803,0x9a332000301cd1b1])) (L (p [0x1e14dc8001e0904,0x2e8000f010577200,0x60081b390000004,0x8ddc80018020ae64,0x47010196400060,0x81db1000ac040ed,0x8800005d03ce4000,0x1981f5200028180,0xf71000c80c07d880,0x780603dc4002203,0x1f6200150180fe1])) Z Z Z) (N (L (p [0x800,0x81003d8814043101,0xcc40a0a0100e6200,0x1d80807b1000ec04,0x358828040801e44,0x100500f6200360,0x807b1000011003f,0x8800ac0601f44000,0x480fe2004400c4,0x1b1000011003d895,0x80c0310644006e2b,0xf32000480c41b1])) (L (p [0x780,0x802041c8004e0102,0x1e40424008107202,0x1700408590106002,0x4388006201021e4,0x20204cf200000,0x1026790000802135,0xc8088201020e4180,0x200811720c010040,0x8390003002135c8a,0xc0401020e4000200,0xb297200010043cb9])) (L (p [0x17,0x404011c800660200,0xaa4002f048057205,0x10180271010c80c,0x1588f00406009c4,0x422030056202150,0x1802e10003c12015,0xc83c040800ae4000,0x900810f202190040,0x8391780802041c80,0x80c01021c40a0c01,0x472002380802b9])) (L (p [0x76075c800140803,0xe64000a0301f6200,0x1b00fb9000d80c,0x7d8800126903ec4,0x23e01f6200012,0x540f91000029607d,0xc8000a2d03ce4000,0x53101e6200004d80,0xfb9000024207dc80,0x7d03ee4000503,0x1e62001e0180f31])) (L (p [0x5e14dc800000945,0x6e4000004051f200,0x242af9000080c,0xdb8800660203688,0x203232e200010,0x1893b1000f0040eb,0x88000422076c4000,0x21503bc200028081,0xd7100008640ed880,0x40e385c4000207,0x247620001038dfe1])) Z Z Z) (N (L (p [0x11,0xc0403d8830040801,0xe4400670100f6205,0x10b407311080812,0x358814040901cc4,0x68020480e62001a0,0x807310b8081203d,0x8002e0201e84004,0x80480f6202048200,0x6b10028004039880,0x48801ec400021d,0xf22000802407b1])) (L (p [0x15,0x402043c89c300102,0x1c44e18008106224,0xc00408310c15402,0x438cfc3001021c4,0x5c1800810e22e0c0,0x4085100060025e3,0x8800c801021e4000,0xc009cd720f060040,0x8390609002041c83,0x3001021e4181800,0x810e20001004e6b9])) (L (p [0xb,0x402043c890100102,0xe4000517004b208,0xc00408710001430,0x138800c80600bc4,0x1e0c04005320f060,0x1802b90000802043,0xc8000a09009e4000,0xb807d2001a0240,0x2790008812015c80,0x2e0900ba400000b,0x805d2001980803a9])) (L (p [0x2,0x410075c814040603,0xcc400090301f6200,0x240180fb11e0080c,0x798808540603e84,0x23e81f6200000,0x240fb9000088407c,0xc800040603ec4001,0x401f7200080180,0xfb10001462079c80,0x620603ec4000505,0x1e7200000ec0fb9])) (L (p [0x3,0xc180edc800000207,0x7c4000004836f200,0x24e9790000012,0x49dc80000340bda8,0x285ed400000,0xd02979000004414d,0xc80000170a7a4000,0x10851f200000142,0x9790000028d1bc80,0x20a6e400000a,0x153720000051a1e9])) Z Z Z) (N (L (p [0x783,0x1003cc83c180601,0xec400210480de200,0x28240771000d012,0x3b8800440901ec4,0x170480fc200000,0x5c07e10017404039,0x8800660201e84002,0xf0480f6200048200,0x6f1000087403e880,0x1e0901ec41e0204,0xf6205060080731])) (L (p [0xb,0x802042c800300102,0x1c4013100810b200,0x8a00408717389002,0x41c89c4801020e4,0x144008107200898,0x40871120b802041,0xc8905c0102064002,0x4009787200a18040,0x839004c002042c80,0x22401021c4014200,0x8107200978040859])) (L (p [0xc,0xc0c0174800cc0600,0xbc40005110047200,0x28a802690014010,0x15c800480800ae4,0x80c005e200198,0x408690019802043,0xc800b401020e4004,0xb00810d200990040,0x8790016402041c80,0x4401021e4002200,0x8107200150040869])) (L (p [0x4535c80014020a,0xe64003b010196400,0x50081db10004014,0x8cd000200a036c8,0x51137200000,0x99fb9000d8040ed,0x8800420903ae4000,0x50481e72001a0240,0xf390000068079c80,0x2e0903ea400000b,0x81f5200001140fb9])) (L (p [0xa499c800015024,0xee4000015036d200,0xcc1de900000cc,0xef880000b507764,0xb5072473200001,0xc41db100000a015d,0xc80000510abe4000,0x422df200001901,0xdf1000000cd4f880,0x646be4000023,0x839f200078302b99])) Z Z Z) (N (L (p [0x26,0x402042c8006c0118,0x3a40071008107200,0x4100408590000002,0x43c800d601021e4,0x42600810e202132,0x5802310109802041,0x8800044000ac4042,0x60084d620002a780,0x731000cc0c03f080,0xa2201cc4000515,0xec2002381806f1])) (L (p [0x3,0xc1401dc800006c00,0xbe40059008c15200,0x3881802b10001504,0x12c800000900be4,0x203005e205010,0x980231010244c015,0x8800040600ac4000,0x2200076200280040,0x8390022402041c80,0x10e01020e4008100,0x810f200120040839])) (L (p [0x8123fd880020021f,0xec4000a010ff2200,0x286d1f590006c5a,0xdac800241b069e4,0xf0d857b200000,0x281b79000000053f,0xc800003b29be4000,0x14df200000282,0xbd90003c1408cd00,0x67fe400054f,0x472000292c0269])) (L (p [0x2014dc800200904,0x2e80010010577200,0x80081db10000012,0x44dc8000408226e4,0x2031136200000,0x9405b9000004a025,0xc800043106ce4000,0x21883b6200028092,0x139000080c90d880,0x140206ce4000001,0x14f72001d808a6b9])) (L (p [0x520dbc800002906,0xd64000030836e200,0x90a41a790004852,0xd2c8002461069c4,0x6d836f200090,0x201a7900002560db,0xc80000e23ade4000,0x25836d200002b42,0xbb1000000cd3f880,0xa7e400008b,0x9277200000881b39])) Z Z Z) (N (L (p [0x1206,0xc02043c890360102,0xe4361800810e200,0x782802b90002802,0x47c8001401021e4,0x20990d7200010,0x5e6b90051d2e011,0xc890b001020e4b01,0x800810e200428040,0x839000d802043c8a,0xc0401182a46c0200,0x8c152000e004bce9])) (L (p [0x18c013c870102c00,0xb2400510e005d205,0x602c02590280816,0x138814040b00ac4,0xa02058046202048,0x2c02b10000850015,0x8840040b00ec4140,0x20580722050d8b40,0x2590786c10016c80,0xa0a009e400001d,0x805f2000502002d9])) (L (p [0x280,0x8160798800120b03,0xec400021401f6200,0x802c0fb10002816,0x7c88000a0b03ec4,0x50581e6200000,0xa00fb1001141607d,0x8800e40b03ec4000,0xb039a32200003740,0xfb100014183fac80,0xa021fdc4000501,0xff6200028087f31])) (L (p [0x812155c800040606,0xcc400170101b4400,0x101829b1000080c,0xa3d88000406464c4,0x3c0103a6200010,0xa81da100014040e9,0x88000409076c4004,0x80103b6200010386,0xeb1000081c709880,0x40e6bec4000007,0x35f620001038dfa1])) (L (p [0x2,0xbf67200002781b39])) Z Z Z))
def p10u2d5 := pageBank E 7 189 52 (N (N (L (p [0xf050040839000,0xa120040839000a0c,0x40871000220004,0x83100001a05c076,0x100000285c076100,0xf0482006b100340,0xb808072100050b80,0x8072100100482006,0xb100100502007910,0x441580791000f,0x50200791000f062,0x70079100510e0200,0x6c1000f0626c0791])) (L (p [0x9414b9000,0x1a05c0f29000002,0x85c0f2900000b818,0xfa10000011e80f9,0x100001d8180eb100,0x49f00eb100000,0x4a540f910000001e,0x80f990000031e80f,0x910000151f40fa10,0x1e80fb10000,0x1e80f910000210,0xa00f910000029080,0xf190000210180f91])) Z Z Z Z Z Z) (N (L (p [0x23c8040831001,0x502c0291140205,0x8040891140205804,0x81100020581026b,0x1000205810263100,0xa05804269100001,0x20d4083900000c0d,0x408710010010d402,0xb10000010d408b10,0x10d40831000a,0x10d402910000012,0x5002b1004c120040,0x839000005004e6b9])) (L (p [0x482088b9000,0xa69b9000012,0x80810b9000000094,0x12b9000012808c6b,0x9000012808c69900,0x128080cb100000,0x114d9a3900000114,0xd98a9000001018a6,0xb100001d8081cb10,0x80282b990000,0x80281db10000050,0x2089990000050188,0x9b100000009415b9])) Z Z Z Z Z Z) (N (L (p [0x2170102619000,0x20c0102631000001,0x780839000005010,0x26b9000005010263,0x900001b010263900,0x241810261900022,0x10263100024190,0x29100240e004bc,0x29001c0c004bc610,0x2058043cb10000,0x102c3cb12002058,0x408314e02058040,0x8310027058040831])) (L (p [0x78242ab9000,0x10191ab1000023,0x8081cb1000019818,0xfa10000238180eb,0x100000136c1b3100,0xb808e92900000,0xb8081b290000011f,0x28b100000010029,0xb100000143429910,0xb8081da10000,0x14f01d910000080,0x2028b90000080242,0xab900000000a07b9])) Z Z Z Z Z Z) (N (L (p [0x18270c0040831000,0x10102639000c13,0x804083918020c004,0x831000006010263,0x90000014cc3c9900,0x4c13804083900001,0x3878083900022a80,0x408310000050043c,0xb90000000283cb90,0x10050040839000a,0x13804083914020c0,0x408310000010119,0x6390000138102639])) (L (p [0x118,0x1b690000230a41b4,0x90000091181a6900,0x12230a41a4900005,0x6c642ab10000052b,0x42b9100000043093,0x990000004b093990,0x5ce9690000,0x5c1b690000198,0x81da10000012d41,0xd9100000782028b9])) Z Z Z Z Z Z) (L (p [0xb80426a9000,0x48102639000203,0x10263100100482c,0x2b10010010a002b,0x100000102c3db10a,0xa0102c0211000a0,0x10a0029100100502,0xc0391000f0502002,0x9900000490002b10,0xe71380408399827,0xc004083100270c0,0x78083100272a8040,0x831004c0c0040871])) (L (p [0x78282b99000,0x285c026900001a,0x5c0269003301018,0x2a100000b804086,0x9003301004082900,0x50b808022900340,0xb808022900170101,0x802a10000000243c,0xb90000010203cb90,0x10183cb10017,0x100408290010050,0x2002990010050180,0x2b10000000283db9])) (L (p [0x502c8991000,0x80a00fb1000505,0x2c0f110000050a0,0xf9100000043c0fb,0x100002102c0f9100,0x390a00fb100050,0x581cd11100001401,0xcd191000002b740f,0x310000004380fb10,0x80247fb10005,0x50087f110000080,0x287f9100000014d9,0xa7900000014d98e9])) (L (p [0x4580fb1000,0x1080f99000028,0x8702ac900000e021,0x16c9000000049267,0x900120102c1a3100,0x124c1b3100000,0x802c29b100000800,0x89fb100000482c89,0xb10000010a089b10,0x1280817b10000,0x1280816b1000a010,0x2c1b110000050089,0xf910000080285192])))
def p10u2d6 := pageBank E 6 52 52 (N (L (p [0x200a058040811142,0x705804081114023c,0x804081100023c810,0x2631000205878083,0x1000a05810269100,0xa05810261100000,0x118002b10010010d,0x408310027010d408,0x310000138d408310,0x10050d40291000a,0x10d40891000a010,0xd408110000012500,0x8310000052500291])) (L (p [0x10050a00291000,0x502c3d91004c0c,0x78083198272a804,0x81100272a878083,0x1000026078083914,0x22a804081100022,0xa8102631000a0c01,0x263100000507808,0x3900024190008110,0x11803cb19827,0x580408110027058,0x780831000a058043,0xc9100000502c3c91])) (L (p [0x95d0b9000,0x12828c699000012,0x8280cb1000009009,0x263100000113c89b,0x250118c169100,0x1280850b100000,0xa159100000802,0x89f910000050a089,0x9100001282817910,0x1282816910000,0x50203c990000050,0x183cb100000b8102,0x6290000010a03cb1])) (L (p [0x12af0c6990025012,0xe0c68900250118c5,0x910000128281099])) Z Z Z Z)
def p10u2d7 := pageBank E 5 24 43 (N (L (p [0x98550f010220,0x4dc020c4515408,0x1308800117c3cb09,0x80b0f01022001460,0xf24451e40813088,0xa05878081100022f,0x80561304e3502044,0x9cc00418800518,0x291200a1a81022,0x284e35020440008c,0x41880052500811])) (L (p [0x255e,0xa1229404b814205,0x2808c64f48001280,0x89eb0000a2791320,0x4ae805a4400941,0x4284880050a03c91])) Z Z Z Z Z Z)
def p10u2d8 := pageBank E 4 11 42 (L (p [0x12,0xaf09e909404b827a,0x128289e900004,0xda020c0005370081,0x100145f0f2400261,0x800811004e5f020c,0x517c029000045,0xf020c00051800811]))
def p10u2d9 := pageBank E 3 3 34 (L (p [0x536808109,0x85f02040517c0810]))
namespace Cp8u4d4
def R := chunk B p8u4d4 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d4 i n := chunkSafe noNext ok
theorem a0 : R 0 4 (p [0x4ca4ca48165,0x6649492d1dc92c2e,0x581cb02000000894,0x4000221264003044,0xcb0a40000011a48,0x1822001904460,0x8e04800016a0b420,0x84048084c82161]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d4
namespace Cp8u4d3
def R := chunk B p8u4d3 p8u4d4 4 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d3 i n := chunkSafe Cp8u4d4.safe ok
theorem a0 : Q 0 [0x22510000,0x88499000c11032c2,0x92776480f26164c4,0xed0db39b00004841,0x6840010809010990,0x82d34ff9bbb34dfe,0xa01c902f0eed3299,0x44969148a05a4562,0x910694ca49259664,0x902e89492d8ccca2,0x52c2e655b81cca37,0x320ba09009004240,0x1000023700815,0x1902eceed943e0b4,0xec9b77596b15892,0xb340b44a21a255ab,0x186e252492db6248,0xf46a496d886ad4b,0x6d8aa45c56c55321,0x90a6532892d22914,0xb48ac5220ca8d49,0x24b2cc921b44a496,0x8ee6512961732adc,0xe651b9905d45145,0x14512518403a28a2,0x8a249b4b09a28a24,0xdb0a24d30a30d249,0x2b3249b493497492,0x4934934964936d34,0x96587c9b682e565d] := by decide +kernel
theorem a1 : Q 8 [0x84048002130,0x4a0b0cd080d24eb,0x9273c93fe6807257,0x63306e0d00034634,0x190002402491,0xb8aef106fa9efa4e,0x3d287d9658000002,0x451000a404826001,0x900904d4099beb34,0xb66f8ed85921b099,0x6c002d0105b90004,0x260105b94103cd27,0x5e93cfaeecd00e69,0x6f9f584400111910,0x600006a40240,0xa0996c27eb099ef2,0x4efd281c16cb0000,0xc13240029016e4,0x2024040f321bdb,0x35166f8ed89921be,0x726001680828e800,0x2008340410aea008,0x349cfa4f3ea6fcd0,0xe6a2ddeda09a413,0x5026b24928b24b6e,0x72c0e51728be7b7c,0x9c7119df74dbb2cb] := by decide +kernel
theorem a2 : R 16 6 (p [0xb505a,0x1000420240426410,0xb09a0dcdf59bdbd7,0x76486e103e090090,0x4240000100002dc,0x80815190db207d9d,0x982cb6ce4ddcd800,0x2251000029499,0xc1103240b2480,0x72576496c945da05,0xd965a65265240b2b,0x324a4968ee496172,0xc0e5818403c20dc4,0x7eb87b72eed965a4,0x5228269141348a05,0xa471b99840fa4924,0x43db04d229251609,0xa4529b04d23b621a,0xb6424d0d12000000,0x8d240000c11000c8,0x452c7024906e896,0xd145a203c90de3b3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp8u4d3
namespace Cp8u4d2
def R := chunk B p8u4d2 p8u4d3 22 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d2 i n := chunkSafe Cp8u4d3.safe ok
theorem a0 : Q 0 [0x12,0x4acc926924d24564,0x9249a49a4b249bab,0xcd25919d24ca231,0x59be34ee734de73f,0x1d4cb798cb66bd16,0x994ca24b48a4502d,0x22b148834a652492,0xcb32483f44a496c6,0x66512961732adc0e,0x651b9905d8737081,0xf11c2e189ca05d14,0x5145144946106e8a,0x28a2892fb34268a2,0x8936c28934c28e32,0xacc5bacd4798f76b,0x349ef301e0bc03a2,0x8a28a28db484d904,0xe8a28a24cee909b2,0x8a36db0a36db0e30,0xdb9b16e6355e6352,0xe6348eeb659cc039,0xa68dfb69a4da4d85,0x9a69a4da4dc59a6d,0xb6d05b34d38e2536,0x1d207d47dcd57baf,0x87537af535d9cc03,0xa28bed1451469446,0x68a28a2892884d14,0x512676684c864d21,0x321ca0b85eefa6a5,0xfa7c33196fa996ed,0x601c2613e584c264,0x309ba13e4261309b,0x213e427c84d921f3,0x43e790988e51984d,0xd662693ef691ef6f,0x5cd796f81a2ce601,0xc92566493692692e,0x92492692692c926d,0xa692c88e566da0b9,0x59740b80f39b2ce6,0xbbb596ce68b81807] := by decide +kernel
theorem a1 : Q 8 [0x104d04d1d5a,0x45228269144348c3,0x504d2492cb04cd0d,0xe91492c76c1348a5,0xb609a445d826a9c1,0x3833e4b7c96d9f19,0xe162302e8a28a28,0xa26a3c8674514514,0x5f64921345144927,0x946d2794591d9376,0x7e4dd3392d3bcef7,0x66301e5b2d924924,0xdb49a4b2130be492,0x6eaf334964276da6,0x93c84edb48613659,0x2db3f51a7f51a6f7,0x5a9731b2fa65b451,0xe5a28a28db4f2134,0x514512750984d144,0x9b42613b6d0984e7,0x62bd4b699fa69feb,0x7e3adf0dd6bbe996,0xf73b9249be271384,0x789065c6c3773b6d,0x34d39342be09ed23,0xb34e704e0b34e710,0xc1d3905d9cce5d77,0xeea2c77e39627081,0x7249249349349742,0x79249269b4b34964,0x936d349749a49769,0x65da5b87a5a5f51a,0x7779a4f5980f45a2,0xc924926da4d259e4,0x239249babccd259e,0x6db4d25d26db4870,0xbaebbf70ea34aea3,0x4deeb48e6365ded1,0x669aadeda6936935,0xde69a69369371e6d,0xb6d3417cd34e30d0,0xdda51697ee695dd7,0xe3a9bd7a9aeef68b] := by decide +kernel
theorem a2 : Q 16 [0xb505a10004202,0x40426410b09a1fcd,0xce684fd41b9227e,0x112e994ca24b48a4,0x502d22b148832a35,0x2492cb32489f44a4,0x968ee6512961732a,0xdc0e651b9905d844,0x7c2bb1196e145ca0,0xbc12012008480000,0x200005b90102a322,0x7d912ec8770585f6,0x423ba09d22914134,0x8a09a4502d238dcc,0xc225d249221ed826,0x914928b04d2294d8,0x2691db10d5b21268,0x68965e3b25b65df8,0x2f37081745145145,0x19d92484d1451451,0x351e51451349e512,0x4911a2cf2d9259cf,0x25b3f25b87ad8b75,0x980f11ecb58ac495,0x9a05a2510d12886a,0x986e252492db6248,0x8746a496d886ad4b,0x6d8aa76c762a990c,0x8466f1c165b21a2c,0x8607e102e8a28a28,0xa2492330fe4a28a2,0x892488c945124919,0x92492fb19dac9a6b,0x39f5b4cf3b4bf3b5,0x1eb301ebb5da28a2,0x8a289a484f10ee8a,0x28a26922345144d2,0x466432499d84c862,0xb35e39cfada7fada,0x57adaaf31b2ee6bb] := by decide +kernel
theorem a3 : R 24 1 (p [0x44a,0x2000052932001822,0x648164915e48872,0x4379215ed07ec8a7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp8u4d2
namespace Cp8u4d1
def R := chunk B p8u4d1 p8u4d2 25 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d1 i n := chunkSafe Cp8u4d2.safe ok
theorem a0 : R 0 7 (p [0x994ca24b4,0x8a4502d22b148832,0xa352492cb3248c74,0x4a4968ee65129617,0x32adc0e651b9905d,0x8453c225c461fe10,0xbf28374514514512,0x51845fa28a28a249,0xb4b09a28a24db0a2,0x4d30a30d2b313eb3,0x11e630eeb30aef30,0x5e2dc03a28a28a28,0xdb484d915e8a28a2,0x4eaf309b28a36db0,0xa36db0e243c45389,0xf318873186f3184f,0x758273980734d1ef,0x6d349b49b0b34d34,0x9b49b8b34db6da0b,0x669a71c71c58625c,0x47dcc43bac33d4c2,0x3d4c0f9cc03a28be,0xd145146944668a28,0xa2892884d1451275,0x6184c864d21321ca,0xb0fe1dfa61bfa61,0x9cc60fea605ed601,0xc2613e584c264309,0xba13e4261309b213,0xe427c84d921f2239,0x5f21311ca3309bac,0x85f0af7b09f7b08e,0x71c1fc0c079cc039,0x24acc926d24d25d2,0x4924d24d25924db4,0xd25961f26da0b959,0x741b82f398273981,0xfb58173980f81807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d1
namespace Cp8u4d0
def R := chunk B p8u4d0 p8u4d1 7 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d0 i n := chunkSafe Cp8u4d1.safe ok
theorem a0 : R 0 1 (p [0x9,0x2566493692692e92,0x492692692c926da6,0x92c88e566da0b959,0x741b82f398273981,0xfb58173980f81807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d0
theorem close8u4 : ¬Possible full target (MorningSuffix.rootState 8 4) := Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d5
def R := chunk B p9u3d5 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe noNext ok
theorem a0 : Q 0 [0x492c0e52482c1,0x64db6100c0400080,0x6000004000004004] := by decide +kernel
theorem a1 : Q 8 [0x408008,0x80c0000000224080,0x29607092410192,0x482022c8924902b2] := by decide +kernel
theorem a2 : R 16 4 (p [0x9249028100080000,0x1045db4db0bb4cb6]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 20 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x680001900000900,0x2402409a00001a0,0x180000d00c005a10,0xa020403400018680,0x6a80034214040,0x8208ac4800380202,0x2b120b2026c04106,0x48000100000080,0x237014a054db65,0x74031386dc8142c4,0x3426c0e9a73b6074,0xd39c08b34e4d8082,0x2b064db65769cedb,0x73a022c5887a7385] := by decide +kernel
theorem a1 : Q 8 [0x249240a,0x44a2925b18961726,0x7039958164000001,0x12880004424c8000,0x1961480000022590,0x88c99000c2914,0x8c80000011a48000,0x4e0880065822a62,0x9120009109,0x860865852904d2,0x4a2c924b2c92ccec,0xb03904f400000024,0x81005a81,0x9000020000241a,0x1000046e0007a054] := by decide +kernel
theorem a2 : Q 16 [0x340,0x300001a01800b421,0x40408269a01a0000,0xc00000d500148428,0x6a04134d12002e0,0x80d920b2480820c,0x122400022,0x12000c11032c1209,0xa494592496592599,0xd9607209e8000000,0x9120001109000600,0x6580000002251000,0x88499000c11032c,0x2900900002000001,0x5200011b8040a09c] := by decide +kernel
theorem a3 : Q 24 [0x30db21b0ca0b36,0x9ce076dcec0e9a72,0xced34d29c08b34e4,0xd8082e8339800001,0xa84048002130b6d4,0x1619a08119a49244,0x3db24928b24a6cb0,0x2ce5095b6d34d0dd,0xb48ecd34166e6680,0xc06491580838086e,0x28d06782ca48001,0x14402602000821,0x202020201008350] := by decide +kernel
theorem a4 : Q 32 [0x6d,0xb60417e9b419edb6,0x1769c83b2052492c,0xb5a924b47724b0b9,0x6072c0a111900271,0x1a82c090b0041d2,0x4001380060000068,0x5214004821b0,0x1f80838500e04c0,0x6cc1592400000034,0x1b40000340268001,0xa011400402cba00f,0x80001489c9a00029,0x4418e8029008a400,0x410453240a880dc2,0x6164c2c067324939] := by decide +kernel
theorem a5 : Q 40 [0xdb69a68,0x6eda47669a0b3733,0x4060322492596252,0x4968ee4910f0b960,0x72c0a492443db249,0x28b24a6cb6ca1280,0x2400008000004000,0x11b8040a9240a811,0x441100a07215409c,0x9000001489cba000,0x29441800a4020004,0x10453240a880d8a4,0x14e80c0450459399,0x24e6456405d07010,0xdc051a0ce0268d05] := by decide +kernel
theorem a6 : Q 48 [0x8024c0406d0501,0xa80820041041041c,0x83003a0a2c04104,0x1041a80208000090,0xac4140000005a054,0x509209ed02622c2,0x80b4176db4e40a36,0xd159b40559249a2b,0xa49268acd3405592,0x49a2ba49345469a0,0x2ac9245026013741,0xa40924910f6c924a,0x209e494d9617284a] := by decide +kernel
theorem a7 : Q 56 [0x26526,0x52599b524b47724b,0xb9605dcb0314924,0x955266602a83202,0xc164760aec0602e,0xc05db45541808378,0x8a2ca2822820820,0x820ba82084041b80,0x924152820ad0414c,0xa4ca481656649492,0xd1dc92c2e581cb02,0xa44e5d00006,0x290080010502e8,0x20aa0080a882210a,0x8164105204137453,0x4c94d344083a4924] := by decide +kernel
theorem a8 : Q 64 [0xc060000290a0,0x36d9681b815e6cd,0x52dcc9ccd8000004,0x427a428000a4202,0x900d2000001492a7,0x20001d441800a402,0x5201041a46d9616,0x36e157813d585c2e,0xf073a65240b2b324,0xa4904f47724b0b96,0x72c0a4925924854,0xb0b924823e1724ca,0x58a0595998524b47,0x72481fe172c0e581] := by decide +kernel
theorem a9 : Q 72 [0x924964ceb52,0x4968ee496172c0bb,0x96040000b505a100,0x420240426410b0a,0xac30a7db3c81f2,0x4c5cda1fe0000009,0x1200011190006029,0x196a400008121fe8,0x23ad9a40ea97839b,0x890ff40fd6cd2,0x749307360900900,0x426900002000046e,0x102827000001010,0xae12080009080c88] := by decide +kernel
theorem a10 : Q 80 [0x21119006c,0x406a0b0241184074,0x9149060550600603,0x580000000d009b6,0x8000200128040008,0x20836410d81b60e1,0x403813017460ac92,0x732030180c741b60,0xaa8301808a2ca282,0x2820ba08209a6800,0x4482fa40e976863a,0x498203d24ca09648,0x152c2e490470412,0x49958acb42924b47,0x72482fe172c0e581] := by decide +kernel
theorem a11 : Q 88 [0x265265948165,0x6649492d1dc92c2e,0x581cb02994994b14,0xb233cce2925a3b9,0x2585cb0396040000,0x208500000002a0,0x3fc141c8260101f,0xc142814600e07903,0x92490281471d4b,0xf52dd12f041ba0df,0x49050ee01101744,0x5006f16682c92720,0x91c7105000000b,0x40a800ce28a08288,0x601019c11450a8a0,0x104174004026804d] := by decide +kernel
theorem a12 : Q 96 [0x1055,0x40a076882220a854,0xb20a04134104034,0x1b4830d000088,0x5001484280810413,0x4000008806d00000,0xd009a00148045001,0x4812a1998400,0x1080901099082c3b,0xcaeda2b345991b0,0x8f0ac086db6d0196,0x69a1d843c566cc93,0x59a43a0b0584000,0xb509a1000420b40,0xb5099014670a6594,0xca58a05959909a49,0x68ee496172c0e581] := by decide +kernel
theorem a13 : Q 104 [0x84f8141,0x940168405168080a,0x2a16a1650509f042,0xa0805504100da010,0x1341009a8034c04,0x974140682b11018,0x1504104104174105,0x2083025502282a8,0xaa82082082ea0082,0x9700001be0000c,0x800000520820820,0xaa01008814145401,0x34141240822b0419,0x20544114829d0114,0x1164e64939000088,0xe3a369002200c1,0x1000c8228a58e171] := by decide +kernel
theorem a14 : Q 112 [0x1,0x6a0b4200000084c8,0x2161db680cb34d0e,0xd159a6860b348741,0x40c041007f01b05b,0x8b009e32c001284,0x4040000410200052,0x504aa042062c0a0,0x524300000cc00000,0x1020000000e064,0x8150228822220721,0x5409c42018010097,0x19c42c44c01f8db] := by decide +kernel
theorem a15 : Q 120 [0xdb,0x481de43f805c185c,0xc5c05e0001100237,0x1002200c0003208a,0x296228a01a0000da,0x418000110a002908,0x5068408020089ba2,0xae386316003c23f2,0x2b2407010dc051a0,0xce036682c9249849,0x3014414116492729,0x249029126a496c66,0x4ca585c99c0e6503,0x4d3b6d01966da2b3,0x4d0c16690e82c161] := by decide +kernel
theorem a16 : R 128 2 (p [0x904c00400a,0x2004d1809249a611,0x4c05120268a08b24]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 130 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x1244348,0xa42ac4344a481691,0x48558868948a21a5,0x8160e655a91443c5,0x314a785ccab4529a,0x29824120904826d0,0x68260ec120120024,0x12040000020000a9,0xc020540482412090,0x4da03e09049b1d04,0x8048000241300000,0x8000228dc052814,0x13920b0180bb0905,0xd84c82c0602ec241,0x76120aa0c04d8337,0x403c166943f9c822,0x8a5314a6294c5298,0x2682e82c82ec8ec8,0x2c06030c26406030,0x13612e9ac18482a8,0x3013608dd95834ce,0x41145b4594514134,0x175d95820c249048,0x2412091a8241a098,0x4ba0120000424120,0x200008dc0020a,0x9b0cf00be2708f0c,0xd5d3411ec4e27438,0x4734d32baabec370,0x8e42cc1dabec7708,0xe423b95e862aa94d,0x5939e403c01c672b,0xaef2e86f98446e88,0xdde5de4a7eba231d,0xcad86ecb2fce575d] := by decide +kernel
theorem a1 : Q 8 [0x10ed,0xa4da4d859d75a4da,0x4d859a75d7519b34,0xd38e3281bd206a29,0xa4003202914836d6,0x18002405a2d08668,0x522db5e62d16a21a,0xb59358092b680290,0x1a68190000a41b4,0xb0c0480148b40480,0x48522958aa71618b,0x4802900006922820,0x1a2906d343408,0xb45a810052294,0x28b494c0bc0a5317,0x1068341b681f8345,0x20dc6c2c30680680,0x349c8000048001,0x201204d005200a41,0xa00190a4d1680120,0x48520d14835628,0xd64d60242d201065,0x54114114a608a530,0x456294c164504504,0x5045a411d8b882c8,0xaaabaaaaea08ed50,0x5abe8a28b48a5317,0x114a62d349a681bd,0xb4d26d205e694c09,0xe9a693693711dd36,0xdaf3b417ed34e253] := by decide +kernel
theorem a2 : Q 16 [0x4994,0x9329148148945249,0x2cb3289492c43999,0x44a585c0e651b990,0x5d4994924ca44148,0x9452492cb3289492,0x9ec666512910f0b,0x9956b26bdc839905,0xd499492481653289,0x652492cb3289492d,0x8ccca252145ccab7,0x39946c8ec82c060,0x2ec20c30990180c0,0x59b417e120c24154,0x180b34b0e720d339,0x4514862ca28a0b2,0xe82b82e820849201,0x24114114994b0492,0x6520b2cc84904f0a,0xb321128200924124,0x9ac120904f047048,0x34130974d6090482,0x4959800010024120,0xd048341299048002,0x37008152415c1dc1,0x5ab01808ee023b84,0xc360ec180c0602cc,0x241d55f41a60ec13,0x4a6c386ce4d05557,0x555505abe82082c8,0x23b069a000064000,0x2429148a41a2906,0xac53200090090268] := by decide +kernel
theorem a3 : Q 24 [0x12652492059a,0x5224d4924b2cca25,0x24b633328964d690,0xa2e655acbcf03994,0x682eb2932924902b,0x328949245158acb3,0x213492d8cccd2c34,0x4a585cc9381cca34,0x1751a69b4bb4da4d,0xa4d84da4da4da4dc,0x4da6db676682c874,0xd38e25361b0d2492,0x5664908f48a4502,0xd22b14c834a6524b,0x63332894b0b9956e,0x7328dcc82ea4532,0x892d249205225148,0xa65629158a6742a9,0x492d8ccca25935a5,0x85ccab5935e07328,0xdcc82eb210e09048,0x241209048d45b998,0x496000090826115a,0x100041308c048082,0x6119910c5b05a8a2,0x8a28a36d2cacc968,0xa28a24833d213641,0xfd146db61441dedb,0x61c61b41bd62b125,0x668168944344ab56,0x30dd0a4925b6c490,0x6746a596d0e21ab7,0x2db62a9d8aa64321] := by decide +kernel
theorem a4 : Q 32 [0x1a0d168a4520,0xd06d3a14c8068000,0x341b900000900024,0x2409a0106554114,0x11431c114a608ac5,0x2982c8a08a08a08b,0x4823b17105915557,0x5555d411daa0b57d,0x14516914a62e2294,0xc5a4529d2c3171a4,0xd342feda693690b7,0x34a615f4d349b49b,0x88ee9b6d79da0bf6,0x9a712994d86c3499,0x4524920566426924,0x965992423d24b633,0x32894b0b9944e073,0x28dcca35205a4922,0x8a42ac4309a49229,0x65992429d12910d2,0xc4307336b0d12910,0xf4a2e642785cc8cc,0x27d1a28ed5a93292,0x4904d10566426924,0x965992425d12925b,0x1999a586894b0b88,0x689c0e67905d46c8,0xec82c0602ee20c24,0xd90180c04d21cee1,0x20c241541809b046,0xd33904516d82314,0x504d05d041059640,0x2400008000004000,0x11b8040a8ceed9cd,0xb207f2c2d989ba1b] := by decide +kernel
theorem a5 : Q 40 [0x8a28a28a2,0x492330ef25145144,0x9256623251449246,0x64d34ba58ced6456,0x924925016b04d229,0x249639609a4524a6,0xc1348a51609a4662,0xb154e20822822822,0x82c8b082c39c1445,0xd41140628228293f,0x2b5f8a490df609a2,0x822aaaaaa88d5b45,0x5451458650df1691,0x45161845845a4104,0x1881801481650302,0xa01429808ec580d4,0xa8b10208ec105204,0x1741468208678320,0xae06bc65580c0477,0x11dc19c36320c06,0x3017608d5d55f41,0xa60ec176105dc415,0x5529aaa94e08c104,0x17411d823b05d764,0x15c1dc15ab018086,0x7c04770986c1d830,0x180c0598483aabe8,0x34c1d826d3077393,0x41555d555416afa0,0x820b208ec134d000,0x14834520d1410001,0x4834520d141006a3,0x51a8d50229148a45,0x285588b0e34b1699,0x42fc520520002d06,0x8a08000a41b4b0c0,0x350200b45a020452,0x29a58602141a6ac4,0x5871618b486385b8] := by decide +kernel
theorem a6 : Q 48 [0x9948a,0x65125a4533e89ba4,0x5629105997338a49,0x2596b524968ee490,0xa2e581cb0269a000,0xb4522d1482ed20,0x11024f68878251,0xd8a5032802d168b,0x45a28b45a2d168b4,0x51510c5945845b20,0x36412f41180d80d0,0x1804406c4a48049f,0x25549a66741182a8,0x3202ec808ef4118b,0x1592481ff1d8e9ac,0x8f047e1a2fb2d065,0x8682ed222f1d9018,0xc0602eda21f3915,0x50602ee20883c118,0x228b28a0ca2ca082,0xba0ba0ba0bae87b,0xac5624acd02d1288,0x68944354c3742924,0x96db124368d492da,0x1c4356a5b6c5520b,0xaeec5532190a4ca4,0x9240b38a44b29249,0x659944a4968ee651,0x290a2e655b81cca3,0x4175991d90580c06,0x12682ee32030180c,0x24166d0dc2415418,0xc0ff743dc166961,0xce41145145218b28,0x2082cba9305d0596,0x400012127f549f06,0x921de2d410be8035,0x1a8d46a82a351a8d,0x46a354155502c6a8,0x16afa81635545635] := by decide +kernel
theorem a7 : Q 56 [0xdb,0x65769cedb73a022c,0x5887a7385823f115,0xe0a3c14f56172271,0xb7b73b9c0e9b69a6,0x9b90459a73a03390,0x647445dd658ec0be,0x52dba8b743720ae0,0xa3c15ab01808ee02,0x3b827f0d83b06030,0x180bb046aeaafa0d,0x307608eca6c30555,0x7d55529abe82082e,0x823b34d43fb69a4d,0xa4d859a69a4da4dc,0x59a6d21da0b21d0f,0x1a71c40000148445,0x211169d4000220da,0x591c136acc1a8003,0xd1e8f47a28088a41,0x22914516114ac459,0x41045045045c4146,0x5258a0b22ea08a03,0x14115104d9696290,0xc174504555505ab6,0xaaa8aa8b88b4cb4b,0x145145059645c691,0x6184508844221108,0x844221106d38d840,0x35a000052100,0xc80c102cb20000,0x682423492c5d40,0x6d222e0906a0,0x91a8aa800914,0x8a01a68b4e205c65] := by decide +kernel
theorem a8 : Q 64 [0xdb65769b6dc822,0xe9ce8b04c58eef13,0x9e62e44d54cf9138,0xdbdb9d81d36d34dc,0xcc08b302e820e939,0x75a9ddc9e2f172f8,0xdd45bba3000005a2,0x9168a41765000088,0x1dda2ae094541c52,0x81005a2d168b4502,0xd168b45a28a8862c,0xa2c22d91d90580c8,0x4b32030180c24166,0x12e9ac154180d339,0x598230451450591,0x6504105905d00900,0x200000100005b9,0x102a3226ecb2d95,0xdca5b6626e8b3824,0x120924d60904ca2c,0xe090682402400008,0x4b20000200008dc0,0x20a9b6cae806270,0xdb9028588684825f,0x337057e06bab0b91,0x381bd81d34e76c0e,0x9a73811669c9b010,0x4560c8e8abbac8e2,0xb03729c2dd89bb63] := by decide +kernel
theorem a9 : Q 72 [0x341a06a0d04a0,0xa0ac1a0d001a0940,0x1068d46ab106832c,0x158d46a825456990,0x6822b0457b6db4d2,0x1645bf230ddb6d01,0x9612437de466da2b,0x47919a0b21763b9,0x1165c8c140440000,0xc000004000126422,0x304084fb613c984d,0x16134990fc70c4c0,0x2400008000004000,0x16e422103033db67,0x26ca2c87e36526ec,0x4d209a4945924965,0x925b7396072462e7,0xb7ce4f9458cd0ddd,0x89b21bdb65744b04,0xf2db942cd1247463,0x799388b88b57c722,0x703796cb6d05d34c,0xe8c6f327317116a,0xf8e22e06f6074e74,0xdb03a73a60459811,0x5820e91d4e776262,0xbc594d33dd89bb63] := by decide +kernel
theorem a10 : Q 80 [0x904d249281335244,0x94924b2c1348a494,0xbb609a452db04d22,0x2ec135ac1984c000,0x44000d005a00,0xa8262f45b45b45b1,0xe310b54360000000,0x102014c5e8b6b8,0x68b63c60b6a86c00,0x1a0100000d00800,0x580204104578c2f1,0x8590d59e94cfa616,0x53b18000000001a0,0xb40340b054edea1,0x6b86a16133c42d56,0xd806800020000035,0x5801a81041771,0x6afc4b7c3e1d3e3a,0x4b72e8c024000080,0x400016e40a50,0x2a322eecb2d95d90,0xcb6ca2dd01f4ca45,0x22914c82c5dd2299,0xc4195239909a4925,0x962524904f477248,0x8785cb02ee46b381] := by decide +kernel
theorem a11 : Q 88 [0x520000,0x1b48a6d14100000d,0x14a2bb06a040005a,0x2d408029a5762942,0xac71588b08b494d8,0x6290012090000484,0x702c4609048005a0,0x908ac09048b45b39,0x4800908cc2d16a5,0x504e08c004844000,0x1211849a11048007,0xa0908a011048f47b,0x3904800908cc3d1e,0xc08270469948a452,0x29905ac5220ca91c,0xc84d2492cb12924b,0x49724b0b9128e072,0xc0a40b4924514855,0x88613492452cb324,0x86d12910d2cacb99,0xb586894887859732,0x13c2e646693468b2,0xa344d39c0d90480d,0xd210345664213a02,0xac9272213340ae82,0x13228139069c1a0d,0xd41a0941419f0,0x68346a3558834174,0x1a00341280306a35,0x4100c65d320d4c82,0x31fb6c13da690b23,0xf9186ed847b401f,0xb0905bef2336c238,0xafb21e673918ac84,0x762ff91995f72315] := by decide +kernel
theorem a12 : Q 96 [0x820a40e,0x6005641340c0a80,0x440471f0b0c06e54,0x5981e41041d8105d,0x4104760e6645640,0x7010dc051a0cc459,0x4046fc1d98239ea9,0x6c145821af03714c,0xa4d1020e92493904,0x6dc16070431d52d8,0x28b0471e06d0ba01,0x49141080685408a3,0x6e12205a55160541,0x805a451451651621,0x4522845014504114,0x8208dfe0480c0a01,0x146dc022980d5818,0x80dc4aa041c0c86,0x23b14580aa08208,0x20820ba08208ec10,0x4760823b068341a0,0xd0481af588356305,0x60000d04a0083400,0x68250060d4128254,0x569906822b068441,0x200000a41a28d780,0x88d42229149228ac,0x5200b40b41a28005,0x229140a4534d2c51,0x4ac45206a0534800,0xb75980a4000528a,0xec1ab016816a2190,0xd0af0029b5762d58,0x5a2d58872d85e629] := by decide +kernel
theorem a13 : Q 104 [0x1b9c0f3a,0x69cec43f81d34e70,0x2acd0104560c8eb6,0xdd1ef4c74c729c2d,0xd4e77515d3293292,0x595992686994ca0,0x5a6562990654ca49,0x68ee6512961732b5,0xc0e651b9905dd0a3,0xabc4e8505d05f238,0x678916105a5fe264,0x2cedb406590e666d,0xa2b21cccd0590ec6,0x690ec60b21868721,0x6485d920f2076716,0x651ff661a1f2f105,0xe2cc23ee3df0b388,0x2fdf6105c32c38c3,0x2a497e8228228228,0x20925f81011f7492,0x996842d52492c0ac,0xb0b5482082d4103,0xb09b7d228169140b,0x48a2182d89d23ad0,0x5d947bd2485070f3,0xad5244342ac4356a,0x428b886adc2e21ab,0x486cb165b475d5a0,0x9048241209048d45,0xb998477c0000b412,0x1158000121180004,0x8466168b50a8a28a,0x28a36d2cb2e868a2,0x8a248ec75c26ca28,0xdb6c28db6c3890e5] := by decide +kernel
theorem a14 : Q 112 [0x2020400,0x4be8141b441eb669,0x26926b262e6c1201,0xa21200000800016e,0x4025740a8c86d920,0x76766932db393773,0x6090090000001000,0x2dc80815396436c,0x8ffb3b32996d9c9b,0xa49e000342370052,0x2d016448492fc,0x1238d982d8c98cdc,0xd80360000028024,0x97e115c30382d8c9,0x823f81bc36db6237,0x1b60a8d159b40606,0xe0fbc4578c0e032d,0xcc9c45700003421f,0x40005a052169c84,0xdbe131c11788584e,0x708af1b6000029c8,0x3001480401482,0xa07121b13b37b37,0xda5bb7276913bba3] := by decide +kernel
theorem a15 : Q 120 [0x128800024958160,0x12001682519d8456,0x902d4136672000,0x49a9308cc2d08ad0,0x9867609000009020,0x168400160105,0x994176766c96f10d,0xb39315e6c0000009,0xc000104b10104904,0xb1a02697e13d984c,0xb613c9e21b19e6c0,0x29445a4a05d0,0x8fed22704a33,0xb14a04000122d140,0x9b5262d1454432,0x1a218a2db0cec129,0x4120854b0b82091,0xc0b82256417db3c,0x93c93d9357368369,0x24902b22524b4772,0x489bf0b91381ccac,0xa14178766932dc39,0x39736c86c0000012,0x240000a72000c00a,0x7248d21a5fc3b3b4,0xb76e4ed267643609,0x42400001000022,0xb72020546436c90b,0xb2bb0596d9c9bb9b] := by decide +kernel
theorem a16 : Q 128 [0x4800010000120,0xd080002dc8052e81,0x5192876596caed26,0x5b6516e823804800,0x1000000812000b7,0x202054e5927f6596,0xcaee52db28b7421d,0x229141348a09a453,0x291ccc23be912524,0x9221ed9249459253,0x65b650264a5b6413,0xc826313b2d160312,0xae595d21516c0983,0x256650cb2d932ca,0x65125a453251e50e,0x9158a44166527f48,0xe6426994cac532b1,0x4ce8533a144b2925,0xa3b92585cb039606,0x490117d04d908301,0x9c2456b39010182,0x2b84830115c4457a,0xb05504570660c045,0x7090758330550446,0xada2b5982c8af960,0x9a0b26edb6d3484d,0x27786e476da032c2,0x72336d1590e46682,0xc872334872305000,0x2400200000168412,0x8005146505d9d9,0xb21bc4b6ce4c579b] := by decide +kernel
theorem a17 : Q 136 [0x41141141,0x141645841465258b,0xa82280c504504ade,0x529f14904d969628,0x22aaaaaa88d5b455,0x45145845a65a58a2,0x8b08b48b4d211088,0x44221108844238d8,0x40000035a0000035,0xc80c31a0d048,0x241209048246a2dc,0xcc24b00002d41308,0xad08002098460240,0x41308cc8862d42c3,0x203642bf41180d80,0xd01804404adc2524,0x1bc955266741182,0xa83203011de82316,0x2b2490471d8e9a55,0xf0a9e1a2fb2d0658,0x682eca53f0d90180,0xc0602edadb9c8aa8,0x30199c118228b28a,0xca2ca0820ba0ba0,0xba0bae86c1201200,0x8480000200005b90,0x102a321b6477d9d9,0x82cb6ce4ddcd8c96,0xd90d902761b48504,0x70b962b2c2edb04d,0x69cac85596ccecc8,0x12000000080,0x81005a81451e9969,0x7692692690dc504f] := by decide +kernel
theorem a18 : Q 144 [0x5,0x16f82150402a8208,0x6d008009a0804d1,0x54bc54a701a938aa,0x3e2a4f833304b5c2,0x22900000520d14b3,0xc0446a11148a94e2,0x9006a05a35140029,0x148a0534d2c514ac,0x452c7000002201b4,0x340268005201,0x1400452c4f4a53ea,0xd5f4b53d222ee86d,0x2492cb128948a456,0x29158a47428d44a2,0x925a3b92585cb039,0x60524920566490da,0x45228169158a6419,0x51a925a3b9944a58,0x5ccab7039946e641,0x7514514514694612,0x593ba28a28926957,0x84d1451f7d851269,0x8718694926562910,0x592d2cb129205a45,0x220b25a5807ee490,0x2f2bee8512b140b4,0x757846a9a89472b9,0x655249258a47125e,0x58949249148e24bc,0xcb924b148e572c2,0xe8523a116948a385] := by decide +kernel
theorem a19 : Q 152 [0x8,0xa20900024982b000,0x5a0945f6114000,0x124c000242300a4,0x230209c876da032c,0xdb45669a182cd21d,0x582c22b42719ff5,0x8afb7eeee10dc260,0xe00005a82d080000,0x213208584d42737,0xd66f6f5dd921b84b,0xff6da032cd343b45,0x669a182cd21d0515,0xa138cbfac57dbf77,0x7086e12f7d09264f,0xa1d098f98be270cf,0x422c3a987e86422b,0xe5edb40659a43998,0x4c1f68acd21c0b84,0xbfe0b34876305908,0xb2c25ee000942202,0x208100020bbc,0xd78f58ed849f01b,0x47dc22290000012,0x1114bbc0446a1114,0x8451148351443148,0x110091a8a00048a,0x4501144514a098a5,0xce0008b7c0a0ca00,0xb42028b40405150b,0x50b2967a53eaa4fa,0xa8fea93f6b6e51ef] := by decide +kernel
theorem a20 : Q 160 [0x4902a20,0xc26160b019cc9241,0x9826ee08f3826aea,0xf0c1c58220f26608,0x22904136f0452030,0x28045367008a6025,0xae8106020d7e2550,0x208a6af011daa2aa,0xaa082082082e820,0x823b0411d8209a7a,0xc5634a53a05ab510,0xd52b121a53aa45b4,0x14a74924b03b124d,0x1d1a9221acae21ab,0x52c2ec5522e38ec5,0x53899b8a5314cff6,0xdb69a33a4391db68,0xfb3409e4768ae44,0x27059a439182c845,0xa76db69a33a4391d,0xb6e6032cd02791d8,0x47159a4391849705,0x97230c16422d3b6d,0xb4d017a4391db680,0xcb3409e46125ecaa,0xb3487230cee0b348,0x7222d38edcee703a,0x69c9bb4d34a7022c,0xd067a020bba474cb,0xdd658eccde52dba8,0xb743600000251d58,0x440345d40000241a,0x1b4997a000241a0,0xaa8245200a05a71] := by decide +kernel
theorem a21 : Q 168 [0x4223203af101a82,0xc09046101d24052f,0xc12e7046fc06c5e0,0xb1b8225f036a4830,0x2a830030182c0014,0xbf04e7c11b701b17,0x82c6e0a4fc0d8075,0xe001800068000028,0x4074e0e5c06c16c,0x62c093c658208a41,0x148229018140229c,0xf804528165039020,0xe5e2550290310229,0x4e023b595055c082,0xa408208ec1cc820,0x9c7800000d009b68,0x2001280400082,0x8371767a529fd85,0xd313a591ddb1c821,0xb01c3838500e04c0,0x5d182b249c82dbe0,0x9b78258e0376f05d,0xdc111f8db90180c0,0x63a0db0554180c04,0x516514114105d041,0x4d3656273674a7f,0x5abe56a795afddd1,0x8387000029139340,0x18e8029008a400,0x4140bb69bf9af9a3,0xdb0bb6276887badb] := by decide +kernel
theorem a22 : Q 176 [0x90570f7e0ad580c,0x4f5e023b93386c1,0xd830180c05d82357,0x557d06983b05557d,0x55529abe82082e82,0x3b04763b95800000,0x2251000029499000,0xc1103240b2493b92,0xbb24b64a2ed08f65,0x9600005a82d08002,0x10120213208584d4,0x2737d66f6f5dd921,0xb8477f13a1c33c4e,0x19e866ba1c893b6d,0x1966813c8c24bda,0x2b348723092e0b34,0x872305908b4c24b4,0x924814894524b475,0x2c2e4ce0732b02cc,0x278f0aed265b8517,0x283fb21b00000044,0xa200005293200006,0x4816493bf2576496,0xc945da0eec86d249,0x205224d492d1dc99,0x4b0b93381cca84ed,0xe15da4cb70a2e53c,0xf643649249269d39,0xbfb24b309e3924eb,0xab248ac93bfd7564,0x9158cc17a82fd3b7] := by decide +kernel
theorem a23 : Q 184 [0x4902,0xa208a414e808a08b,0x273249c8258e0917,0x8267eac2c1898229,0xf1b7b73b03a69cb3,0xb4d34a7022cd3936,0x20ba0ce63ad7ee9,0x13a039f7ca5b7516,0xee8e456480e021b8,0xa3419c06cd05901,0x36f0531c133f5786,0xe2c11478db924c2,0x4980a20a08b24939,0x4d9c166f57860e2,0xc1407db6c09ffe9b,0x4e76db0bb6070326,0x70b5e263c0af1787,0x31704fc0001a0180,0xd00c005a10a02,0x4134dc4fdf14a7d,0x559e9c5d206e2bb1,0x8068000300000354,0x5210a01a8104d3,0x714a7c59bede1d38,0xba4fbcf5f462407c,0xe0080d920b248082,0xc0013570529c14c,0x717860e2c1027933] := by decide +kernel
theorem a24 : Q 192 [0x904d24a2c924b,0x2c92db9cb03904f4,0xe45ff949f2bb1996,0xdd09f09a2c000001,0x2240000a52000c00,0xc92098b784d76132,0xd928bb425f165800,0x244800014a400,0x1801928484c39c26,0xbb0996c268bb417f,0x165a4134928b2492,0xcb24b6e72c0e413d,0x390dfe527caec665,0xb7415d945c902a04,0x51044440e42a8138,0x8025ce09238239ea,0x96c145822bf03786,0xd90d865059b4e703,0xa24fc23f881f071d,0x52dc45c0dc800100,0x144026020009cf82,0x8ae0863abc307160,0xa07c0d8000029139,0x740001800a402000,0x4140bb6bb394cfde,0xd85da9cf68abbb63] := by decide +kernel
theorem a25 : R 200 1 (p [0x912000052900060,0x88192042630e135d,0x925b25176853b2cb]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (s a16) (A (s a17) (s a18)))) (A (A (s a19) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (s a25))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 201 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x34d677b69a4da4,0xd859a69a4da4dc59,0xa6d21da0b21d0f1a,0x71c431f7773cddae,0x177389d4c37730ef,0x6776c87392e49d92,0x5b24b05eed99de3b,0xb64972c3bb3bb659,0xc59c598598437c35,0xc33d931e20bc5984,0x31dd84e6c98f105f,0xbec217e0b75c32c2,0x16f8a8e10af9429d,0x9cdb34365909f671,0x66566139b212ecd6,0xd939e39b66b78dcd,0x939c38366a78a0f1,0x661b9bb09cd931e2,0x8371c8e139b2eb86,0x584e78a8e139e2a3,0x659a1b27366860b6,0x7165a6cc27364d6c,0xa8d939e2ce2cc2cc,0x27364c78dcc176bc,0x6a6c9ce1c19ed478,0x82dc69b11dad931c,0x2d384e78a8da611f,0x8a8c21e860fe0eed,0xde0df4306705fc1d,0xc15ea75351d4d47,0x7339d4dd6eb75ba3,0x9cea753b9dcc13c1,0x1ea60b0581f82c86,0xb8590dbbc1643f6,0x511dac8606e0b41a,0xe1643ada0d06e34,0x188ed6833182eb60,0xbb582c1623b594c4,0x67305bac175b05da,0xdc71bf636e3f4467,0x305bafd8da0e36cb,0x34365905b38c4d96,0xb795984e6c817b2c,0xe2ce27367a70b309,0xcd931e20bc4e6cf4,0xe1b9bb09cd931e27,0x305dadc7e88ed6c9,0x8e1bdcb0396078a8,0xdd7409cf63bf6595,0xd9407dd0179436ea,0x4c567b94f72bb2a8,0xdd31ca7374c6d34d,0xca7b95467b00f818,0x3b4ce7530dbb7b9,0x7df637ec6fd8dfb1,0xb95472c0e539cb03] := by decide +kernel
theorem a1 : Q 8 [0x29a453f5,0xb6da6d147a44fed0,0xdd2bb9194edb6da6,0xda9d2a3b6a74a8c8,0x6d3b75d5d7abaf57,0x5eaeb41b4eda9db5,0x3b6a76d4c872321d,0xce4783b9877c8ea6,0x26e25f6d4c124800,0x10000008024120d,0x483412990480023,0x70081519ddb39b64,0x49d908705c2d989b,0xa1b249b493497492,0x49d4934974936d34,0x9659df936d2994d9,0x76879b0e7927a183,0xf81fc2e8713027b1,0x81a8009240140001,0x20d04da6b01002d0,0x6826d3580ad040b5,0x4a28345a4ced322c,0xa8505eec27f360b0,0x7705c2c1623e0b89,0xfa1b00d00004a208,0x1a0934d6800,0x341269ad530006,0x8b50a814c82ee3bb,0xc737883782e178c4,0xf1117952723b20b0,0x1909664060301848,0x2cc25d3582a8301a,0x6720b304608a28a0,0xb22ca0820b20bb2c,0x3bcb9b69833fb0b9,0x627286e510f04824,0x1249ac12099441c1,0x20d0480480001096,0x40000400011b8004,0x15190ff6776ce6d9,0x5f9616cc4dd4980,0x6800034120020004,0x922908000d049a6b,0x153004283412999,0xa071dde39bc415d,0x70bc43df189ca1b] := by decide +kernel
theorem a2 : Q 16 [0x48ec,0x82c06038c2640603,0x18482cc25d3582a,0x8301823747dc1660,0x8c11451416459410,0x4164176124ca38f2,0xb2da61bf4b72a2e5,0x2279436090482493,0x582413290f8241a0,0x984ba01200004241,0x2000020000b72002,0xa8ca4d91bf65a3d,0x95dcb0b6626e90be,0xc33c41f89c23c335,0x74d047b1389d0e11,0xcd34caeaafb0dc23,0x90b3076afb1dc239,0x8ee57a18aaa5356,0x41af6d73db479ec2,0x3cf62be9be19ef16,0x7b0df3c9038ff8ce,0x575de5d1f7e6111b,0xa2377977929fae88,0xc772b61bb2cbf395,0xd7469db5e06d1e3d,0xe08f1b85c0e27036,0xd9a6b3bdb4d26d26,0xc2cd34d26d26e2cd,0x36db682c8743a69c,0x711dcae5633e2ff7,0x365dacb77345d4c7,0x9ee6bb065065a477,0xc1a41a554d83a8be,0x8348b2fa3ae0b348,0xe78b2da38e0b328d,0xf8208a08a08b882c,0x8b082c8b2ea36e0b,0xa280c5045c411af9,0x469c5848633e0ba2,0xb4c13d8aaabeabea,0xbeabe8beabe8b88b,0x28b08b28b28b28b2,0xc21fe2cb28878b2c,0x232e2cb28c7d34eb,0x4db4dafba4976ace,0x925fa30f4daabb69,0xb5f74b6bbcdb5ed5,0x9cec5fe9a590e9b7,0x5d5d7abaf575eaeb,0x4daaed7ddaf3b567,0x6bcfdb7ddddb0ee4,0x3177f45bc104a60b,0x4c12980c11411459,0xc16456982c8ad304,0x760d20b4c5045045,0xc416458416459413,0xd8aab01a6c5b4169,0x8b8db5304f6d315f,0x16191e0c13dd2a31,0x406034180d360371,0x80d360391827b171,0x15a62c22b4c59456,0x98b2b4e062b4f151,0x8ad3698ab8b2c273] := by decide +kernel
theorem a3 : Q 24 [0x826,0x826826826816827b,0x94134826925026ce,0x492596496dce4083,0x945cc4f9edf2e3fc,0xe2e57077626c86d0,0x4d04d04d04d04c86,0x4be8271d41348269,0x251609f292596496,0xdce48e0724622799,0x2fe7b7ce4f9458cf,0xc6ec4d90da4ca492,0x6504c1592482613c,0xb26524ca09b2d6fa,0x3b96172dcc877282,0x60a87b70e4e145b8,0xe81e145cb13c437b,0xcf12be09e11e19a,0xba127e9b04f04f43,0x84734d32a0b57d83,0xbc1383b57d90bb07,0x7a154a6aaba4c5f6,0xcf7933de2cf78b4d,0xf8cf78b3d86f9e49,0x1c8fc672bae91bf2,0xef3088dd11bbcbbc,0x94fd1df32fce5961,0x75d89babc0dc7f17,0x8b8db83c0e27036d,0xc82c0602ec241761,0x320b0180bb0905d8,0x482a8301360cdd20,0x7059a59de7208a29,0x4c5298a5314a609a,0xba0b20bb2917ca3,0xbe5314f91c2e589c,0x8ec82c06030c2640,0x603013612e9ac184,0x82a83013608dd958,0x34ce41145b459451,0x4134175d95820c24,0x99475e5cd8b38a3f,0xb0b96272853ca1b0,0x482412091a8241a0,0x984ba01200004241,0x20000200008dc002,0xa8c857b239ecb47,0xb227f2c2d989ba1b] := by decide +kernel
theorem a4 : Q 32 [0x24ca4902b7289492,0x4ca09b2d6f964926,0x504d96b7d1dc9328,0x8785cb720ba89098,0x2a145c393851623f,0x1c28b96278a4c120,0x9048241369478241,0x26c7412012000090,0x4c00000200008adc,0x814a054e5949b250,0xecb2d95d90d26ca2,0xdd02fd0e84959e27,0x139c789d08cd17b9,0x25b3c5f753213567,0x9984a1f6db43b99a,0x4399909a1bcceda1,0xdcc06590e664399d,0xe11c5608f3321c0,0xb8e8b2c85d92fd8c,0x273165d8c8459643,0x9ce430a4c924924,0x95992d9e6926acc9,0x258ac9fc92492566,0x4b679b4bccd59924,0xb6492566498cdd4d,0x31924b15926d2ed7,0x98afb64aced7992f,0xb15dacf2c564ee82,0x6134928b2492cb24,0x134134ca09ee504f,0x7282696dce581ca2,0xe7b7ce4f945f28b1,0x1f8dd89b21b0984c,0x86137427c84c2613,0x584dd09f2136487,0xc8cc91f90994ca63,0x309baccaf268b45c,0xad16cdfe389c4e87,0x634816920984c559,0x24904d32826436b7,0xcb248869941321b5,0xbe565cb0b2e19ac3,0x31447b95684c9bc5,0x423eda2f26234588,0xfc62345fb130586e,0x476416409b20c901,0x80c0983cc09bad6e,0xc05506127ba46e0,0xf3046ecac1828a28,0xcc594580820ba0ba,0xc933caeaf2e4d168,0xbf7c72c4e545ca1b] := by decide +kernel
theorem a5 : Q 40 [0x451000,0x300000100884422,0x110484504c220006,0xa40240a09fac265b,0x996c265b27c74c2,0xc161b451451a5119,0xa28a28a34a233451,0x449b4a9c26432690,0x990ca6536b72d96c,0xb6d6e5b35f8e170b,0xb1d8c044008a2060,0x1108a33b01000,0x2211467605290090,0x24528268862a09fa,0xc265b0996c9f1925,0xbb6160b498148000,0x4511400000882423,0x4ced00002afa4a5c,0x1235a58681001229,0xa586851451651486,0x4375f2196cb65bb7,0xc76c2ed2dfa1b088,0x442211088470cc22,0x220001147000001,0x35201204109c,0x2c27eb09c2c265b2,0x5c1e985ca1b08844,0x2211088445211011,0x322130000100,0x7520120504cafc,0x27eb0996c265b27c,0x72c2c861b02d056e,0x111a8b40055e1501,0x1088a46a00080446,0xaafaa82c523514d2,0x816a94c04aaaa94c,0xb7eb4196d07c341f,0xd57e355f0d361b3,0x4d2a729fb6936929,0x7365769d69369371,0xd69d7d1dd34e32cb,0x2fce16ebf7385f0f,0x8753707a9c2e36db] := by decide +kernel
theorem a6 : Q 48 [0xa401483400321,0x49a2d002400090a4,0x1a2906ac51ac9ac0,0x492a486cbe43d9aa,0xcb76aeed45da0af8,0x86cd369769b49b49,0xb09b49b49b49b89b,0x4da439d9a0b21e34,0xe38aed97ee7b3b59,0x6ee68bb986f061de,0x9221a45215621a25,0x240b48a42ac4344a,0x4510d2ca94f32ad4,0x8a21e298a53c2e65,0x5a294d14c465eee3,0x2ef11d8c46cdf230,0x3f48169242ad0a25,0x248a44873b4b2c89,0x48a44873b4b2b2e5,0x6a4510d19de198ba,0xa251c2e568aa5119,0x6cb65b1196c465b1,0x1f8fd8582c360904,0x8241209b41a098e8,0x2402400482408000,0x40001674040a8c,0x86d92e76596caec8,0x65b659be50370110,0x2211000c0008801,0x4d121108a33b000,0xa5208844122944a2,0x242a09fac265b09,0x96c92d9340f6c2d0,0x61bce3ce324bbf13,0x89c237196f04c935,0xe71e2554ded608cd,0x31e64465cfb609e0,0x9ed3487331266a4f,0x10f04f08f6803f64,0x3817047817827847,0x3d57d823e4aff02c,0x476b8ac8702e08f0,0x2d5f77b3d57d8238,0x6d7046232df24927,0xd64eac924d24d319,0x24b2d72cf249d592,0x632493556eb35664,0xd6d9249d5926335d,0x7abacf7eb24c66ea,0x6acc9ad9ec9d5d64,0xbad36ab67a67b2c7] := by decide +kernel
theorem a7 : Q 56 [0x343a12567,0xa12567a125679c78,0x9c33c48a64fa9909,0xab3cc924bd8e876d,0xa690e6642686f338,0x67847887a184304c,0x7e422bc1e66139ed,0x70479990e05c16,0x43b190ec45976321,0x15a72184e72184e6,0x4bec9599249249a4,0x9ab324962b317249,0x35926326764accd9,0xdd261ecd0c959924,0x9aab34c6492c5649,0xb69ab325f62b26d7,0x992fb15dacf2cd59,0x834d000032000012,0x148a4520d1483562,0x9900048049237165,0xfc7678aef52dd28b,0xa421d90d90eda4da,0x4d859d75a4da4d85,0x9a75d7519b34d38e,0x38e34b73fd9aee6d,0xec65b73f458a783f,0xd0ec606a29a40032,0x2914836d6180024,0x5a05a8668522db5,0xe62d16a21ab59358,0x925682d97d77b3d,0x4b7a983ea8bd41dc,0x161b029001a68190,0xa41b4b0c04801,0x48b4048048522958,0xaa7161a5490d97c8,0x7b3d4b76a2ed5dda,0xdf8a4c0a40001b4,0x8a08000068a41b4b,0xd020002d16a0401,0x48a6961a15622c2b,0x1161c586438ef21e,0xcf52dda8bb451ed2,0xff0d86c1a0d168a4,0x520dd0a640340001,0xb4e4000024000900,0x9246e2bbc597f1d9,0xda5ba717489fb21b] := by decide +kernel
theorem a8 : Q 64 [0x11168b42,0x22d14a21a6400001,0x4a29120000529000,0x60064910da3c86c9,0xfaeced85dae3f6b4,0x7b21b4ca33b4ca64,0xf7cf5d22b14c82cd,0xa79e994924815998,0x524b47732894b0b9,0x944e07328dcca361,0xdc26df0ecd265b8,0x7272e6d90d9278e4,0x9df9db92692e9d79,0x2493a92692e926ea,0x692c9cb9bf9ba94c,0xa6cba1b0d9bb9b3b,0x2f66932db2f26d1f,0x9b074e2d1a8b4000,0x1cf850e5c6a351a8,0xd418632351a8d46a,0x2db502e0ac01a804,0x828135f64f55b,0x47aae0fd565b55e4,0xd56d1e7b0d9c7db6,0xd36d369c3d24374d,0xff5d75d4a6edb6da,0xf3b4a76db6cb290e,0x53577676ff6ff75c,0x2dd6e3eeb68f81b6,0xc27ab09eac26c9e1,0x3d584d93c27ab05b,0x7b90d93f961c26ee,0x6de6ce130984c26c,0x9af9abf30f3d309d,0x6c26130582c5613e,0x59613ad82c162b19,0xf29309d6c463311a,0x4c16cb15e0cd3cd1,0xd96582082903002b,0x2059060540220265,0xf853011de5459810,0x476082082e82082e,0x828d14c9c56580cb,0x62a2c516714cfe41,0x5c3378cab0180997,0xc04770670d8c8301,0x80c05d82357557d0,0x6983b05dc4155529,0xaaa94e08c1041741,0x1d82e823b765663e,0x61ed383f6989ba6f,0x86d3c5b4c57cf61b] := by decide +kernel
theorem a9 : Q 72 [0x124,0x8049045045265209,0x249915042acc8490,0x4f4599089410c84f,0x9778b7913f22d509,0xf04920924d60904a,0x23a1f8241a0984ba,0x86e0904824959800,0x10024120d048341,0x299048002dc80815,0x190db283ecb2d95d,0xa4cb6ca2dd097492,0x48a65215646a4914,0xce3434b032e49657,0x128948a671208ad1,0x28e1762b219b278c,0xf66e32d8cd9633c9,0xfb9bc4378270a17e,0x84959e2713909f13,0x8678917dd4c84d59,0xe66141fc13d0e19e,0x9e19e8602f43211,0x586f321339edb406,0x590e664399da2b21,0xccc8720e0b21d8c8,0x76321d8c84596430,0x9ce43086c9d592b3,0x2593c9d5926b2566,0x6d6c9598ad05c959,0x9249249b4bccd599,0x24b6492493753566,0x4d6c5649b69ab325,0xf62b24d5992fb15d,0xacf2c5681e004510,0x4b50110884519d,0x8005a9008816e840,0x44228cec122d4135,0x4b280e064904d93c,0x9d9925b24ffc9c9e,0xb9b0d86c00022880,0x91a0001108a33b02,0xd480088440c00c81,0x22d41346e27ee904,0xd93c9d9925b27264,0xa4f5cde293000005,0x28a05d00000e7ed3,0x87048d6d79a04000,0x122d14000916daf3,0x1454431504c519e2,0x7de0b6f765ecf52d,0xeb93d737a9f3ca1b] := by decide +kernel
theorem a10 : Q 80 [0x44220,0xd06800000a6b8088,0xd4220d061068a46a,0x2906836958834016,0x8040008041b4b27d,0x299f4987aafd74f6,0xe96d74670d9a6da6,0xd26d26ca98e6dbad,0x26a5f9b4db6bcedf,0x75a699699694af79,0xbb3a5bb6fbadd7de,0x6eaef36d745f6ded,0xb6d346748723b6d0,0x1f66813c8ed15c88,0x4e0b34872305908b,0x48ad93c56cbe7bf5,0x8afb69bddc21b84b,0x9f6db69a33a4391d,0xb6e6032cd02791d8,0x47159a4391849705,0x97230c16422d22b6,0xf715b2f9efd62bed,0xfbbb85270943edb6,0xd3405e90e476da03,0x2cd027918497b2aa,0xcd21c8c33b82cd21,0xc88b4e22b76715ae,0xd36ebe2b757f7770,0xa4e11bf00000128e,0xac2201a2ea000012,0xd00da52bd000120,0xd00554122900502d,0x38dac9f6b2faafd7,0x6f6ed1c7b61de50d,0xb294eca4f92d25d9,0x25b24b05a47b33bc,0x521d925ca8feca3b,0xb2ce2ce2cc2cc21b,0x46f0db263c4178b3,0xa33a2fc27364c78,0x82fdf610d82dd70c,0xb0a4f151c2939436,0x8268908844,0x221108844122944b,0x28ae000052900060,0x64904d0bc96593b,0x324b64e4edcdb21b] := by decide +kernel
theorem a11 : Q 88 [0x11d8e9,0xaabf155e1a2fb2d0,0x658682ecaa9f0d90,0x180c0602edaa8f39,0x1550602a7f04608a,0x2ca28328b282082e,0x82e82e82ebaa1f29,0xaba9ba97fb0b9627,0x28d3a4ca49948a40,0xa44a29249659944a,0x49692e6512961703,0x9946e6411dc2a4f0,0xb2e15d88cafe166f,0xf42fd90da4ca4926,0x5220a44a29249659,0x944a4904f4773289,0x488785ccab5935e0,0x5dcc82ec2a3f0a4e,0x15d88d270c97ca16,0xec86d26524920594,0x6a24d4924b2cca25,0x24b477328964d690,0xa2e655acbcf03994,0x6c2a2f0a4e15dfb0,0xb8627287fb29391d,0x90580c05da41a613,0x2030180b36cee120,0xc24154180b30460c,0x11baa1e08a290e08,0xc514164174106550,0x79596d36aff4b72a,0x2e50dca21e004510,0x88030cc001108a24,0xb000b50000c02211,0x48374211030c096,0x4f2597c9f5929fe4,0xf6f5dde21bc4e870,0xcf13867a19ae8722,0x4edb40659a04f230,0x92f68acd21c8c24b,0x82cd21c8c16422d3,0x92c5682e2b65f2d,0x7f58afb7eeee10dc,0x283e4924926a6ba6,0x3b24b30a7b924eba,0xb248ac94efd75649,0x158cc17a82fd4e73,0x1765f2cff593ff6c,0x61f768de1b4df367] := by decide +kernel
theorem a12 : Q 96 [0x924,0xcac5220b25a59625,0x240b48a44164b4b0,0xfdc9205e57dd0a2,0x5628168eaf08d535,0x128e572caa13b27b,0x8d97dc65b71963b8,0xfb69bdd82c369249,0x2c523892f2c4a492,0x48a47125e065c925,0x8a472b96174291d0,0x8b4a451c28cd93c6,0x6cbee3f58cd16332,0x77f7778a4c104504,0x5045059161051949,0x62ea08a031411415,0x779553c5241365a5,0x8a08aaaaaaa2356d,0x1551451611699696,0x28a2c22d22d34fad,0xee64f1de9b75ff5d,0x5fd1d7f45be50d84,0x4221108844221108,0xe361000000d68000,0xd400032030c683,0x71177a593e965fd7,0xd74f6e91cf643691,0x4ca24b4924814894,0x5229958a456299d6,0xa6524b477328964d,0x6961732ad64d781c,0xca37320bac9ae15a,0x784370aed265b851,0x7286fb21b0482412,0x9048246a2dccc24,0xb00002d41308ad08,0x20984602404130,0x8cc8862d42c26aec,0xd2d9a8bd435e1377,0x451451451b696566,0x4b451451255bd51c,0x26cacfa28db6c28a,0xcbdb6c3890e558f4,0x6f5870daed265b0d,0xa2c6dc33c36cb901,0xb22bfa08c06c0680,0xc02202aee1292056,0xfc955266741182a8,0x3203011de823162b,0x24904609af82ace0,0x98f80cb60e2c11af] := by decide +kernel
theorem a13 : Q 104 [0x6,0xc0e9a73b6074d39c,0x8b34041158323ac,0xeeaaf8ad75ca654,0xee923ba40fb6caed,0xb6db90458b10f4e7,0xb155e1c7c5ef8bf,0xea94fc23f83ffb73,0xb03a6da69a6e4116,0x68082e83272eaa7b,0xa70ebceb9f294bba,0x46eeafbc82b8bdf0,0x56ac0602bcf011dc,0x5df86c1d830180c0,0x5d82357557d06983,0xb05557d55529abe8,0x2082e823b04763b9,0x5a9ba5bb4dbfd37c,0x369e2da63de69aba,0xf6d349b4ae79a535,0xc7a69a4da4dc4774,0xdb6bced05fb4d389,0x4ca6c361a97b6fdc,0xdbfdd7c3a9e2ea60,0x8eb7edb4924b2c4a,0x25229158a456291d,0xa35128a4968ee49,0x6172c0e581850be1,0x40f8597dc7eb87b7,0x2eed90da49240acc,0x92b6e9148a05a456,0x29906546a4968ee6,0x512961732adc0e65,0x1b9905d84d3e15db,0x8cb70a2e50e74514,0x51451a518496b5e8,0xa28a249aabe13451,0x47df61449a61c61a,0x79732eb39b72ef2d,0xacd163bf24e93f63] := by decide +kernel
theorem a14 : Q 112 [0x48169248a290ab1,0xc269248a5966496,0x4744a4434b2b2e66,0xd61a25221e165cc8,0x4f0b9919b1fa3459,0x51a232c744f3ff11,0x98388cb62345fa23,0xe0b0da4ca4924134,0x4159909a49259664,0x963744a4968ee669,0x61a252c2e21a2703,0x99e41751b093bc29,0x38576232dc28b944,0x5f149c8ec82c0603,0x934177190180c06,0x120b36b17c241541,0x80c617757dc16696,0x1ce41145145218b2,0x82082cbac4e0ba0b,0x2cca2df29f399f97,0xffa5b95172853ca1,0xb499492481671489,0x652492cb3289492d,0x1dcca252145ccab7,0x3994682eb308bbc,0x2d1f0aefd85c3139,0x42bd90da4ca49240,0xacca2524914562b2,0xcc84d24b477334b0,0xd129617324e07328,0xd05d46c29ff0b2e1,0x5db8cb70a2e50f7c,0x437b6caec06270db,0x90285887368aff0e,0x9e30fc33754ade12,0xbc20fc361b682cda,0x6074577873f183e1,0x97aa55f093e30bc8,0x2b83b82b56030160,0xf808ee130d83b060,0x30180b30907557d0,0x6983b04da60ee726,0x82aabaaaa82d5f41,0x416411d8269aace,0x99ed368f6989ba6f,0x86d3c5b4c23cf61b] := by decide +kernel
theorem a15 : R 120 2 (p [0x49945249205,0x6642692496599256,0xdd24b47732894b0b,0x9944e07328dcca36,0x140f85970aec465b,0x85172893b21b4514,0x51451b696515e868,0xa28a248ed81c26ca,0x28db6c28db6c3890,0xe534f997c1eccbdc,0xb783c9917e6e8763]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15)))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 122 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x196686c9c,0xd9a182d9c5920f66,0x139b26b6546c9cf1,0x67166166139b263c,0x6e60bb5e35364e70,0xd4cf640f882dc69b,0x11dad931c2d384e7,0x8a8da703c5463fe3,0xee84ecb55f2da13a,0x2c21c09c7be863ce,0x3be8ee3af431cf1c,0x7c1d0c6fea75351d,0x4d477339d4dd6eb7,0x5a679cea753b9dce,0xe7731b75d9f3aef6,0x7332daed160fe03e,0x1b0d82c1635e0b21,0x82c69c868ee0b21f,0xb288ed64319f05a0,0xd0632e43ada0d06e,0x34188ed6833182eb,0x60bb582c16234dc6,0xc467305bac175b05,0xdadc71bf636e3f44,0x67305bafd8da0e36,0x31e30e9349aafccd,0x57cfdd07c05c5fe7,0x62ef5b9d8b7cec59,0xc57d33c55eb75bad,0xd6cc75b4cfadd6eb,0x66314f147e9dacc7,0x53e9dae371b2dfac,0xb65b2d96d27e385c,0x2d261b659a1b2c82,0xd9c44fd943f95984,0xe6c89bb2ce2ce273,0x67a70b309cd931e2,0xbc4e6cf4e13dc0e,0x139b263c4e60bb5b,0x8fd11dad931c37b9,0x6072c0f151897893,0xa13b2d09d76abe93,0x3ef00f11f43f117e,0x9a1f887a3b88387f,0xdec3dfa7d30efe9d,0xefa77be99ced77b0,0xe70dfbdf4e371b4c,0xfe9c0ce68beda2f2,0x68b459fbf8e27130,0xd86dd7435cf63bf6,0x595d9433dd0c7942,0xfdd0b7159ee53dca,0xecaa374c729cdd31,0xb4d3729ee5519ec2,0xbe0614ed339d4c27,0xddbdcbefb1bf637e,0xc6fd8dcaa3960729,0xce58184b8479f7a0,0xb84383fa0fc2cfbe,0x260ee6b06f319ac1,0x9de60be6b05704f3,0x198c11cc6a3319cc,0xc6a375a8cc67303f,0xbda8dd71b8d9ce06,0x6fbb02fcd81380f,0x80bc2c03e2600e1b] := by decide +kernel
theorem a1 : Q 8 [0x904,0x8241235048341201,0x20000424d0000100,0x5b900105464e9d,0x9327648fd91c7945,0x7d90ff7431c03400,0x1a0900100024914,0x840006824d3580a3,0xa02141a094cc8503,0x896be24df88dfa0c,0x65f139fc43be5047,0xd8678e5f13847866,0xae9a1c7ec4e27438,0x4734d32baabec370,0x8e0ed5f63b847217,0x62aa94d590c1cafc,0xf644e7b3873d903a,0x6c53cf61ce7b0afe,0x7937f37719caebbc,0xba6dfcc2237446ef,0x2ef253f5d11bb2cb,0xf395d74bfcade064,0x3e6ce6bf1b147818,0x6fc0c29d935764d3,0xc9668ec92d92582c,0xcfd99de266ec92e5,0x32f64c9d96716716,0x6166131f31730f64,0xc7882f16613072ff,0x84e6c98f105fbec2,0x5ee0b75c32c25df8,0xa8e12e794b7c99c8,0x5c7fd7631e5b12f4,0x584b81b92c965ae4,0xb7d92d664b2cf2c7,0x25beeb6fb25accaf,0xcadf964b7dd6dd6e,0xb2afadacde654efb,0x29f29725f3d71f73,0xe7187f5893f6c23f,0x7651e1b64a1d9a1b,0x2c93fb38b32b309c,0xd927766b6c9cf126,0xf66b78dcd939c2eb,0x64e78a0f16613dc0,0xe139b263c506e391,0xc27365d70cb09cf1,0x51c273c5464ce4be,0x84ebb4996d09d167,0xde05f5b9d92bcec9,0x3e7648e47f832372,0x2fadd6eb75b31913,0x90ff4ce75badbadd,0x783adbadd783b9da,0xee642e7aecbd9a4c,0xb6cbc9a0be6c361b] := by decide +kernel
theorem a2 : R 16 5 (p [0x12,0x4800010000008024,0x120d048341299048,0x2dc80815193576,0x4a1d93cf647bc162,0xfec88fba0ee49369,0x2692e92493a92692,0xe926da692c8ccdfc,0xdb4a65365da19e39,0xa79a3d0c79c6bc5d,0xe8622e1ae0de06a0,0x249005000048341,0x369ac0400b41a09b,0x4d60256502d42ca0,0xd16933b443144685,0x599f93f92b82c77,0xc1634e0b3bf05887,0xfa0ce01a00009441,0x341269ad00,0x6824d35a8e800,0xd16a15029905dc4c,0xdf124fc475c162df,0x889fe276f282fc8e,0xc82c06424d90180c,0x6120b30974d60aa,0xc061c7ba6de0b30,0x46ecac1145145218,0xb282082c82ebb2b9,0x4cbe524720f1cff4,0x59e51079433e53af]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk B p9u3d0 p9u3d1 21 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem a0 : R 0 1 (p [0x539ac4f98cd62,0x5de623cd621c3f98,0xcc61dcc6a3319ccc,0x6a375a8cc6730de1,0x9d46eb8dc6ce7030,0xbe15c2784707e0dc,0x1782703e05c07807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d9
def R := chunk B p10u2d9 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d9 i n := chunkSafe noNext ok
theorem a0 : R 0 3 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d9 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d9
namespace Cp10u2d8
def R := chunk B p10u2d8 p10u2d9 3 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d8 i n := chunkSafe Cp10u2d9.safe ok
theorem a0 : Q 0 [0x2e05c,0x380f01e01c03807] := by decide +kernel
theorem a1 : R 8 3 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp10u2d8
namespace Cp10u2d7
def R := chunk B p10u2d7 p10u2d8 11 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem a0 : Q 0 [0x3c,0xb82704e07c03817,0xe01c0380f00007] := by decide +kernel
theorem a1 : Q 8 [0x9c1b83f06e03c,0x1782700e0bc03807] := by decide +kernel
theorem a2 : Q 16 [0x5709,0xe15c2784708fa047] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 24 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0xf03e00781,0x700dc178208209c0,0xf81f0000000702e0,0x7000003c0001c0] := by decide +kernel
theorem a1 : Q 8 [0x11c0f84702e13c0,0x4f01e11c07809209,0xe100708e03c1383f] := by decide +kernel
theorem a2 : Q 16 [0x6f08e0000401,0xe15c3385f06e17c1,0x784704e004700057] := by decide +kernel
theorem a3 : Q 24 [0x43,0x810ef7c3f87f06e1,0xfc1785f0de037877] := by decide +kernel
theorem a4 : Q 32 [0x13e2,0x3c4fc11f04be11f0,0x104438874928a087] := by decide +kernel
theorem a5 : Q 40 [0x101,0x12e23c47c901060a,0x713e08223c538208] := by decide +kernel
theorem a6 : R 48 4 0x5f8b717e2dc5788f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 52 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x24924b03b,0x2d80300400010024] := by decide +kernel
theorem a1 : Q 8 [0x3659008020040149,0x25925b2492492581] := by decide +kernel
theorem a2 : Q 16 [0x30a,0x282fd85d823820fc,0x13807e28008a00f8,0x41060208005c000,0x3c0a0dc178148028,0xa401450413a03e00,0xb8a28a0500e28a28,0x3c000e00000380] := by decide +kernel
theorem a3 : Q 24 [0xde050c,0xe28a28a2e1451452,0x8f10e007f00138,0x7f015c01f0100904,0xf0ee00170de15c00,0x904f492419c201e1,0x7c10ae8278145005,0x2807c28a0bf0bb6] := by decide +kernel
theorem a4 : Q 32 [0x2b,0xc0004c28b36d85c2,0xcd82f811e00211c0,0xbe008700014e17c,0x3f83f017c3ba06e2,0x7c4b8a28a28a0bc5] := by decide +kernel
theorem a5 : Q 40 [0x9,0x2481408bf052050c,0x704104104116e0a0,0x41042f8208208215,0xc249209e90bf42dd,0x249038140a492408,0x42bc1492410af041] := by decide +kernel
theorem a6 : Q 48 [0x19e0518e28a281,0x45148a2dc478000b,0x7000021c0045b87f,0x50b70ee08208bf1,0x9e9248140a492481] := by decide +kernel
theorem a7 : Q 56 [0x181c0a49240,0xa070381c0a052492,0x4960002001011ae2,0x7c6b8225c1041041] := by decide +kernel
theorem a8 : Q 64 [0x3f,0xc7b9af97f200d8c0,0x918493038104778e,0x71de08df0410411c,0xe37c514514505e2e] := by decide +kernel
theorem a9 : Q 72 [0x2221e201641042,0x52443d2808492042,0xd8292492c0a2102,0xc7c0841c7f863e41,0xc0f7914380000051,0x411fe28145145145] := by decide +kernel
theorem a10 : Q 80 [0x36105020208c098,0x3063f24e411f1810,0x780c048bc841e400,0x24887c00423e3fe1,0x171fe211f22e3dc5] := by decide +kernel
theorem a11 : Q 88 [0x800020,0xb0db401050409730,0x100004030000806] := by decide +kernel
theorem a12 : Q 96 [0x12430212208a08,0x51408a0104020c1,0x4590190504106f38,0x2082083a5f8a28b0,0x514514204206280c] := by decide +kernel
theorem a13 : Q 104 [0x1,0x84dc978a49c11451,0x45828a20320a2831,0x208a2c80d670620,0x4104505020145020,0x2881012181091] := by decide +kernel
theorem a14 : Q 112 [0x2427e57d,0xd78a294f26f0afc8,0xbaf29e4bc175e55,0xca78228a29271450,0xa28028a28b0116,0x13f0082094704104,0x7f93735e6bd3793f] := by decide +kernel
theorem a15 : Q 120 [0x220002,0x964965044a2496,0x48107049248104b3,0xa04104114504104b,0x3880967142041050] := by decide +kernel
theorem a16 : Q 128 [0x2000440088002910,0x48a0800000100404,0x4003000040049020,0x502040020000800] := by decide +kernel
theorem a17 : Q 136 [0x4bfc2ee5,0xbc114514524fb6cb,0x2c0ed96cb03b6590,0x3b24100100802840,0x64db0b2448200289,0x2170012202588040] := by decide +kernel
theorem a18 : Q 144 [0x88,0x1164920045900d86,0x59682e1b18726fa1,0x6f26f81c61cb792f] := by decide +kernel
theorem a19 : Q 152 [0x134cf99fb698c,0x3e453f6db4156c76,0x75f8bb8a55c529fb,0x6db433f8cb98fdb6,0x98b7e29f92040401] := by decide +kernel
theorem a20 : Q 160 [0x2012,0x5848281100640900,0x548206849609880,0xa4920b04d6070174,0x180ca60c7f31f006] := by decide +kernel
theorem a21 : Q 168 [0x890,0xcb00000825860300,0x120a040210114205,0x20400b0830016106] := by decide +kernel
theorem a22 : Q 176 [0xa28,0xa8002082082004,0x1080058201609048,0x582696c06406530] := by decide +kernel
theorem a23 : R 184 5 (p [0x1,0x40a5924820560b1,0x3a481592481c8214,0x101b000050a28c10]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (s a21) (A (s a22) (s a23))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 189 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0x1040009385032a00,0x234041070a01030a,0x2340410400001c,0x1141540a48b85028,0xaa82001c5028a051,0x45145007542aa82a,0x8549572bb6d21334,0xdb49343703a69810,0x41d0278000080000,0x800011b8040a09c] := by decide +kernel
theorem a1 : Q 8 [0x48a4010,0x560024520082b000,0x800815000090004,0x6000900054e00058,0x40a800004000240,0x1000023700815000,0x1e0008000100800,0x1e00080910,0x825040422400480,0x10000008000237,0x81500000010405] := by decide +kernel
theorem a2 : Q 16 [0xb008500,0x80010017490490,0x1a2c6882a0894120,0x905a60a0a11200b4,0x9001000048080,0x1480a98012998810,0xd00000980000040,0x16011b9600d000,0x320000120104994,0x1200900002000024,0x1a1000d011b80514] := by decide +kernel
theorem a3 : Q 24 [0x40000013000023,0x70081500002e0000,0x48000240400450,0x200000010000001e,0x8005000004800000,0x81080000009000,0x4808040aa08b805,0xc0a48b85028a0000,0x12002400b0085] := by decide +kernel
theorem a4 : Q 32 [0x36d0e,0xd95d34c06270d866,0x50b10d09b43b730,0x19a6db95419999a0,0xb347741451645550,0x82007c5141428a2,0x8a28ba7203e15262,0xa015558a2bb6caad,0xc4e1b72050b10d,0x800006000006000,0xad4024810090000,0x2000001000046e01,0x2a00000000b0085] := by decide +kernel
theorem a5 : Q 40 [0xdb6e703a6d39db,0x6c81d94da1d89174,0xd067b62669a616d1,0x669cb30515d164d8,0x1d34e76c0e9a7381,0x1669c9b0104560c9,0xb6caed39db6e7404,0x58b10f4e70a00010,0x2029850280450403,0x102007f0233008b8,0x18402a8141505045] := by decide +kernel
theorem a6 : Q 48 [0x1b0d9,0x1b604edc8146420,0xb34d22b840212011,0xa0cc1c05120cc0db,0x6574031386dc8142,0xc43424881d305a60,0x2898416013c9b73b,0x3a68ceda69a6045,0x9a1ba02083202ac5,0x12059510a8104569,0x4804f05821301158,0x80c109808ac00800,0x50222922b011a010,0xd180a3419e0369cc] := by decide +kernel
theorem a7 : Q 56 [0x81be070380,0xbf06d607020e0450,0x4100820b0fcc0ce4,0x1c08cf0228b81870,0x2a8b05145158a08a,0x28a2eda1db2ba6d2,0x1db6e76d86608b16,0x21e9ced05da1db98,0xcd36dcaa0cccc87,0xa0cd21760a2ca2c,0x8aabb0228380bc51,0x4515d14514514514,0x5145d3902f572bca,0xa0aaae0555555555,0x76d955b4876dcedb,0x7208b1621e9ced05] := by decide +kernel
theorem a8 : Q 64 [0x249255609a4,0x9023a58515621a15,0x203f492c45588692,0x488796490a2e21a1,0x45c43198b28bb4da,0x73815b1c81037574,0x576555576cac2aab,0x9581b5732ace76e7,0x6074d39db4d34e70,0x22cd3936020ba0c9,0xb6db2db60459b404,0x59b4e70bb73b03a6,0x9ceda69a60459a72,0x6c041741936d80df,0x69ce9b455621e41b] := by decide +kernel
theorem a9 : Q 72 [0x3,0x61b0db7236c33045,0x8b10f4e76515d80b,0x80a05160ae8a2c42,0xc1704b6db91b6e60,0xb1621e9ceca2bb0a,0xe07022838184100,0x820b0fcc0ce41db6,0xdb7334d16576d95d,0xa73a022c580ff4e7,0x2bb6caed39db4045,0x8b023e9ce1773b9d,0x81d34e76c0e9a738,0x11669c9b0105d064] := by decide +kernel
theorem a10 : Q 80 [0x1b7,0x3b03a69ceda69a73,0x811669c9b0105d06,0x44b1492445588692,0x491cb24b0b826851,0x704c262c22e9a605,0x6c52a09fa2aaed95,0x855d955745763361,0xb6036028d94166d3,0x9c0edb027e8341a2,0xab10d0278d303807,0xf45b6028bb054518,0x9160b0515e144505] := by decide +kernel
theorem a11 : Q 88 [0x807d0757900542a,0x36189da6994db2ba,0xdb90285815d09b6,0xcae986dc8142c0be,0x84db6574db6e6022,0xc588732492572481,0x7d2488628b964815,0xd24b1156492443cb,0x2485172c2e19a145] := by decide +kernel
theorem a12 : Q 96 [0xce14a0,0x5065005a10b45168,0x80a2800000020ce,0xb4034106802900,0x80010083702a5008,0x5410504a82282282,0xe82011b03a69b607,0x4d3022cd0dd01041,0x936c301910162185,0x88710140d81d34db,0x3a698116686e808,0x20c9b03a69b6074d,0x3416686e0410419a,0x4826d21c34040b00] := by decide +kernel
theorem a13 : Q 104 [0xb,0x505a100042120901,0x99042c314564041,0x800005aa11342000,0x84168084c85a8584,0xb504c2d08002,0x10120213208a1610,0x2d41684001080,0x901099042c200010,0x2010094810000020,0x8100000044014e44,0x9006400180b68] := by decide +kernel
theorem a14 : Q 112 [0x16e0022001,0x804401a1006186d9,0x5db2a0e574d95db6,0x576d95072ba6ca80,0x16a13420008416,0x8084c82161012098,0x8080810810729a2b,0x249203248a2b0180,0xab24db6985c2cdb6] := by decide +kernel
theorem a15 : Q 120 [0x30c0ef823,0xd5cac062a2aaaaaa,0xab81bd5572aa8b0a,0xb01d151555555404,0x400870003f800018,0x3fec00002413021,0x20040ee0000de0aa,0x805508020134104,0xd40804504020804d] := by decide +kernel
theorem a16 : Q 128 [0x148003dc0003bc3,0x9c016ab680150cf0,0x2a155427c37d06b,0x8a155433d50aaaa8,0xa15b40a155617c50,0xa84b800016a0b420,0x84168084c82161,0x1b0180b00c28a15f,0xb0bb6d8024002db4,0x29c05831c0240b40,0x8090009804a85f8a,0x16e282282290c114,0x2bed0a70455427c5,0x55509755585f5451,0x6516914594514516,0x5140438d8003007f] := by decide +kernel
theorem a17 : Q 136 [0x8aaa20f,0x34860aac9a492063,0xc9155441e690c815,0x9349205fc915543f,0xc690c82ab042641a,0x1643a4809000029,0x148013004a80290,0x8254002d54000,0x9388f80008b801e,0xe000b75445d50a8a,0x5003bc37c502d22,0x8a05a45028a15e28,0x1690039c041ae151,0xf10702d41516808,0x2aaa16da14e950ff] := by decide +kernel
theorem a18 : Q 144 [0x1680019c0a000000,0x250882a410a0120,0x120033a04ad08002,0x8c048084ca11058,0x40b4240800000000,0xeca8c8abb09b6820,0x191db2a2ab3690ed,0xa6d34137d15d04de,0x2b20324515825f36,0x570aacda43b69b49,0xa09780001680b420,0x84048084c82161] := by decide +kernel
theorem a19 : Q 152 [0x4,0x142ae1500aa08208,0x4100804d041429e,0x854100aa0804020,0xba08044fc0068000,0x6d000008005a01b,0x40008041741428e0,0x854100aa0820113f,0x8009a000902000,0x52c854920ad43215,0x40ce8500002d416,0x8400108090109904,0x2c20000000da0000,0x1000a4020004020d] := by decide +kernel
theorem a20 : Q 160 [0x81a7041,0x2ce03bc00122180,0x2da004857c67c00e,0x7000cb8090c78141,0x121570404080414,0x31e0800814104036,0x804004d040268292,0x15242842ce080437,0xc104100134104135,0x2485592415b92192,0x945410338a2a42be,0x90ab8a08c3a4835d,0xa85ff214f485172,0xc28bbe428e28a2de,0x28b3a15f0aaa0aaa,0x867aaa82a80a856d] := by decide +kernel
theorem a21 : Q 168 [0x1a00,0x14800116f000d780,0x6820d0008f8040eb,0x8008041aa8008228,0xb781a7050208222e,0x82082a8008228b7,0x85467c50411461c1,0x4510f0410415473,0xc50451c704555510,0x7545545565145145,0x1651451651459400,0x10bf814194016800,0x405150b50b2aa32,0xe2822ca0ca28bb82,0x2ca0ca2aaa8dfaa2,0xaa2ab28a28a28b28,0xa28b68095000000b,0x420950a8068006dc,0x6bc0034e00003dc0] := by decide +kernel
theorem a22 : Q 176 [0xa1f7042a08055041,0xda01001341009a,0x10a00000410a0504,0x6c0823004002d000,0x16840500243be3de,0x52001e7c877c657,0x6d95db6010c88168,0x80a080942080,0x8100a04020504026,0x804020804d045045,0x16f008b681b70410,0x82013449c100806,0xd040201009a0804d] := by decide +kernel
theorem a23 : Q 184 [0xc2d045,0x104022807f0502,0x822820820e00106,0x42051ef141045045,0x450550410411ad0,0x419703be04190820,0xc045001040228541,0x410400128440400,0x410200381bf020,0x5241066208301147,0x9c5040a08a08a0aa,0x8200005a3000001,0x5b2494052492c0e,0x492050290efa50a4,0x3efb439429251439,0x4294d96171ca1921] := by decide +kernel
theorem a24 : Q 192 [0x36d,0xb980cb34d0ec25f1,0x59a6860b2cd05005,0xa000400104080011,0xa0830438db4191db,0xc8ed0eda607fdb4,0xdb6da1db40779b4d,0xb0f7c9b6d0406f1e,0xf1e7936840f34db0,0xffcd36c08a28045b,0x4043820820804d14,0x20134100820804d] := by decide +kernel
theorem a25 : Q 200 [0x45551bf1a432,0xaa81a016432404c,0x9881f020c841147f,0xc504114504505504,0x105521f1411485c1,0x1555483d51551559,0x4514514594514597,0x6da032cdb45669a1,0x82cd21d058aaa41f,0x348641559349205f,0xc9881d5572b01155,0x555576d95db4566d,0xa2b369b6da032cd3,0x43b456682cd21d05] := by decide +kernel
theorem a26 : Q 208 [0x6db2bb456,0x6da2b369b6db4065,0x9b68acd059a43a0b,0x5876db980cb36c2,0x6f159a6860b2cd05,0x82c200005a84d080,0x2105a0213208584,0xb505a1000421,0x20901099042c2000,0x4a82d0800210120,0x2132105840000b50,0x9a1000420b404264,0x10b0800016a0b420,0x84048084c82161] := by decide +kernel
theorem a27 : Q 216 [0x5a82d0800,0x2132085876da0,0x32cd343b45669a18,0x2cd21d0500002d41,0x6840010809010990,0x42c200004a82d080,0x210120213210587,0x6811f36c44f26db6,0x8fc083210452271,0x4104514154104107,0x6da032cd343b4566,0x98982cd21d0582c3,0xb6d019669a1da2b3,0x4c4c16690e82c161] := by decide +kernel
theorem a28 : Q 224 [0x2,0x410d50393e80917c,0x5dc2aa0e04c05d1,0x82b159240603018e,0x836c155060301145,0x9450450417410413,0x4d901b2117854022,0x2e8803785934198,0x3059249cedb40659,0xa68768acd313059a,0x43a0b05840000b50,0x9a1000420b404264,0x10b0800016a13420,0x84168084c82161,0xc36855d950300601,0x36db6d01966da2b3,0x4d0c16690e82c161] := by decide +kernel
theorem a29 : Q 232 [0x2,0x11ba0d86f2a84464,0x1b101a82c090461,0x1d249b6d34674db,0x48ecd341669b980c,0x52492c99d6a492d,0x1dc92145cb02ee40,0x9a68000006449000,0x1d400030032c0a1,0x119006c406a0b024,0x1184074914906055,0x600603058000000,0xda49609b6800034,0x268004a01140041] := by decide +kernel
theorem a30 : Q 240 [0xa4be2822,0x8228328b6822aa48,0xe2aaaaa28b28a28a,0x2ca28a2cb2820133,0x92f92bc6d91faad9,0xeaaa093d50a82295,0x40aa9238a091fafb,0x85f70451451459b7,0x1451451456d7002a,0x180446e01a0000,0x191002002111900,0x6f080d4160482309,0x1772a2c920a88dd,0x50aab91555555570] := by decide +kernel
theorem a31 : Q 248 [0x191240000750000c,0x88032c0a492c9214,0x5580c02082c924b2,0x2810564900000001,0x580b000000002b00,0x80140000029005,0x2b5780010,0x4a056afb4024,0xf015004a28005145,0x165267142b2b6c36,0xd5560aa8b45545aa,0x8b28815541555a8f] := by decide +kernel
theorem a32 : Q 256 [0x913ba492489bd404,0x248149054a00a083,0x60832086c0db070a,0x1c0980ba3056493,0x990572402c064055,0x8002a29c10920810,0x4036804004026820,0xa0dc5132a2809a08,0x208208245eb00510,0x406d50602e8009a0,0x1c01c01346002905,0x7208999303019018,0x2c00044000095000,0x312000300372b0] := by decide +kernel
theorem a33 : Q 264 [0xb0a5d50aa,0xa0d2aab155555491,0xf0560aec28f5402a,0xaa0cb15155555247,0x555000852e51f0a1,0xdb788fd556086c81,0xb72034500e04c05d,0x18039592490c9240,0x2aa0c8082ac80020,0x8287dc10a8201541,0x402e8208009a080,0x4d04144ef158093f,0x820c06026aa08208,0x20ba08245e08289b,0xc18a830154104505,0xd04104104134104d] := by decide +kernel
theorem a34 : Q 272 [0x122770,0x800029f02d00404,0xd0804100e4e08002,0x43ee282020080010,0x44de05065005a1,0x145a05a80a28b6d,0x1467292c00000680,0x4db4000100094020,0x41041a00000000,0x4a010018285451,0x45141828b2c04514,0xd000000009a00,0x54024f02086c81b7,0xa4068a01c0980ba3,0x80ccf2aa8b24921] := by decide +kernel
theorem a35 : Q 280 [0x905,0x80c80c02c9058048,0x2c06036c15506030,0x1145945045041741,0x4134d90180c063a,0xdb0554180c14516,0x514114104134d000,0x2201b400003402,0x6800520114004404,0xade4060230260c09,0x9e49398282af052e,0x12f8b019012a792,0x30128f9097e0120,0x3642b7055e011012,0xa718406034e28793,0x4e495e0339924833] := by decide +kernel
theorem a36 : Q 288 [0x1b02cfc36,0x4aa342bf1b08df5,0xb2d1d7d0b85db10e,0x481b60e14038163c,0x5d182b249c80000,0xd009b6800004002,0x500800104106ec31,0x63e11bf944a8d0af,0xc20aed8260004800,0x429f000009100109,0xfc0b44101320300c,0x9830164e6416030,0x176d155060301145,0x94504504174105d0,0x4d36491d9068c1c2,0xaa0e857fa2b24939] := by decide +kernel
theorem a37 : Q 296 [0x89509554,0x154155599505515e,0xac8951150550417,0x5540c5702a8ad554,0x821a8480d040381,0x3011860649229048,0xab0180c98190000,0x15000340008004,0xa0100000004db400,0x100094020004104,0x1a00087dc0a0ca00,0xb42028b40405150b,0x50b2c9036c1c2807,0x2cf80ba30564939] := by decide +kernel
theorem a38 : Q 304 [0x5240436,0xa030118123092280,0x8046e00200b40001,0x6f800404d0906c02,0x8041005284100005,0xae00020268010040,0xb400001684902020,0x80014a104000009,0x408000c0a200000,0x110000680401801,0x58104350901a2807,0x2602e8c26641154] := by decide +kernel
theorem a39 : Q 312 [0x6806d00000,0x8005201000201068,0x220010b5c00002,0x44004e4034410132,0x40601812308a4830,0x2a830030182c8029,0x23b106700550742e,0x700cd055000a4181,0x54180180c1601248,0x115506031580492,0x4154180180c540] := by decide +kernel
theorem a40 : Q 320 [0x1284,0x4040000410200064,0x1b101a82c0bdc11,0x8407493605ef80c0,0x95441b06c7596d06,0x6b0bb48036203505,0x8177823080e92482,0x1b036e038500e048,0x23092618bbf60d8e,0x8604aa204345b000,0x120010b7c0000100,0x1299004106c09c,0x3208aa342e70b0a4,0xf5b2d826a6176c43] := by decide +kernel
theorem a41 : Q 328 [0x61b,0x42aecac000c01804,0x191db6da1572b16d,0xb730159647600220,0x322480000ea000,0x191006581db6855d,0x958b6db980acb238,0x2205231b08000,0x6a0001901963428,0x2476098180249649,0x6446eb000a01b030] := by decide +kernel
theorem a42 : Q 336 [0xb4001208101020,0x40100002d416840,0x1080901099042c2,0x5a82dc800213,0x8404a081e46d0e,0x550c8ec09d802065,0x60c3238619100002,0xd416840010809013,0x226410b080000904,0x800009453840804,0xb5453840ca00,0x80a2d010145410b,0x2800016a08194001,0x145a02028a82165] := by decide +kernel
theorem a43 : Q 344 [0x4584446,0x109d0b9c08483860,0x29048ee10116000,0x9b68000068,0x2000010002082000,0x176d00001d40,0x100020820a412,0x2b241222a1704823,0x8009209159209115,0xb82411c00482456,0xc80488a85c1208e0,0x84c0005ae9,0x90b7202101282079] := by decide +kernel
theorem a44 : Q 352 [0x901a,0x2054020111441111,0x390aa04e2104364,0x1bc2035500e0482,0x2405dca8b224e480,0x1a00000261e00000,0x356200015000260e,0x10aaa0115020bfc,0xa28a28a28a46ebe,0xebeebee5fed6e03f,0x240ae02288222207,0x215488000000026d,0xa00001a080000400,0x8208000000c1324,0x950000c80cb0] := by decide +kernel
theorem a45 : Q 360 [0x2aa83,0x1582aad9e64e0c15,0xd145141145941145,0x94516670514582ba,0x28a64ed9e0c062aa,0xc37820aaaaa62eaa,0xaaaaaaa28a63e28a,0xc11417450456d705,0x51582aaa62eaaaa8,0x228b28b2cb52e28a,0x2cb28a2814140114,0x100820828022aa28,0xa2e180a28a85152a,0x2a1740451417f802,0xb002aa8032200400] := by decide +kernel
theorem a46 : Q 368 [0x14106ae00045208,0xaa8a082082282082,0x820814534f55516,0x8545a002aaaa8295,0x5555555523474919,0xfa141c924b2b9242,0x8b95a28ce55690df,0x628a66e282282299,0x782282a82aaaa82a,0xaa28b28b4cafb145,0x21ca28a28a2a4920,0x455a0a3359114030,0x1060228228064198,0x3303c820820aa283,0x190186792404506,0x301828a2482820c,0x60305f1504180c0,0x4570114c7c1145b1,0xda0822b04562b041] := by decide +kernel
theorem a47 : Q 376 [0x28228a0aa0aa2aa0,0x514dbc0a2822b0f8,0xa08a28b635555411,0x45141005a6660516,0x5028b28a29141045,0x14515514114106ee,0x28333028a6ce0514,0x1143628a08a28b33,0x2d228a6eea8000a,0x9515555555555514,0x536f145608a08a6c,0xe08a0cdbaa2b0555,0x45555566bc516514,0x5643145145165940,0xa42a280000004,0x2848500016814100,0x16815502d468e28,0x85148666e05a000,0x2820000528d3c0a5,0x19f8a0528517135f] := by decide +kernel
theorem a48 : Q 384 [0xaaa0,0x8540a28a8f1c114c,0x1451450457450457,0x45045166720ac504,0x180c05d9413bf060,0x301a60229c78228b,0x33a4105d05d74174,0x11452673b76d9e39,0x6e2664f0e1c97ceb,0xf466ee5b459df8a7,0x6e75e09d3aa73e05,0x55555554dfd58150,0x4104155586f90190,0x50453975493c573f,0x14dbc56b714c7c51,0x643870410452475f,0x75f7157dc536715a,0xdc538f041071c38b,0x5148fc3dd537f55,0x7dd55f755add5317] := by decide +kernel
theorem a49 : Q 392 [0xdb658,0x514f5f2cce045cb6,0xc7be12c7bf8514f3,0xc2c2e182c01402c0,0xd016000228000,0x340002140a000000,0x2d000100510a0104,0x1808aa8a05040302,0xaaaa082082082083,0xcea8a2814104520,0x83016d8a28a08208,0x208208305e00000a,0x4022b3d700e5c055,0x5029140028a853cf] := by decide +kernel
theorem a50 : Q 400 [0x310022110320,0x2211012048440c8,0x5a2948a285218068,0x21100000d4001,0x48428081041a8a24,0xb451a5119a28a24a,0x213449a4264321ca,0x220244800014,0xa09a000c00c92002,0x2000112c800014a4,0x18019205247de9,0x241648100a581000,0x4891f3a6474bb4,0xc8e8fbc100f49247,0xce284924b2041592] := by decide +kernel
theorem a51 : Q 408 [0x1fb800034030000,0x860050282a8555,0x10516c1451621455,0x60a08a00a6b97814,0x4145301145745145,0x428aa8a0100572f1,0x514c14516214514,0x1c0c04004d820a01,0x82083c82082088,0x21a01820a0107204,0x1041180200268004,0x280402083402682,0x134004100000134,0x48c028040208ac0] := by decide +kernel
theorem a52 : Q 416 [0x492040f00406c564,0x9015558009020380,0x2416406020c80010,0x4c69ee5e24804068,0x10192234f72f9000,0x602080452aab2280,0x8092092091a3c482,0x41529021209233f0,0x4508fdc241229209,0x48cfe24861423ff] := by decide +kernel
theorem a53 : Q 424 [0x340001800001,0xaa00290854082ca1,0x7820c04080026a01,0x21bc145c2804020a,0x17a040340001a013,0x400000800109d141,0xf028a02041808310,0x4d150a0a04104d0,0x41344044080f2416,0x4901041800000000,0x6ae102280052,0x1022ba00081e0001,0x1c0300000500082,0xe10ac9e00208269a,0x1a0000c00000d50,0x14842806a04134d] := by decide +kernel
theorem a54 : Q 432 [0x249040001,0x2020c00000500000,0x2000b42045158000,0xc00006806002d0,0x85010209a6aa2c14,0x504405cbc507ee28,0x828a60a28a08a282,0x28a2820cc0830490,0x4160a0100c041041,0x60230204010090f,0xe0a2e14020140820,0xd009a0000030000d,0x6002d09500d4082,0x69a01a0000c00050,0x14842806a04134d] := by decide +kernel
theorem a55 : Q 440 [0x2474104180c0672,0xa820ce4145780c99,0x8228b28a28a08208,0x20baeaaa81418081,0x6a1c5050a28a6ce2,0x8b08a2ab15457028,0x201340b330282851,0x4d9c1145145915d2,0x407010dc051a0ce0,0x362d059241b01260,0x2c42c92491590144,0xf07010dc051a0ce0,0x268c05488f2244f1,0x32340930144809a0,0x50459249ca58a447,0x48a42ac4344a4522,0x9659944a4510c5b4,0x5970b99568a2b165] := by decide +kernel
theorem a56 : Q 448 [0x249261260283,0x5045924e6493092,0x602882822c924e40,0x12637799886c9000,0x2206486efa390000,0x81000b40228,0x102001480,0x45085808ac0a2830,0x1742aaaa05050a29,0xb78228a2c91d5603,0x2028af01d2660437,0x14683380d8b4164] := by decide +kernel
theorem a57 : Q 456 [0xac05599c9157555,0x45162b015642ac05,0x5555926924c15115,0x559249cc8ac0701,0xd980a34467d0592,0x5220004064901064,0x249309301441411,0x6492732498493014,0x414116491d7e4126,0x26145120268a917,0xc516491592038086,0xe028d06701b34164] := by decide +kernel
theorem a58 : Q 464 [0x1b6cb2db6008ba,0x73a682e130868320,0x3b4d1592656480e0,0x28d11be03668ac92,0x2b24074c051a23bc,0x6cd05901a0d0000,0x6806000034030014,0x842808104d376cae,0xd16d91dd6145d119,0xf2cebe2edb237ec2,0xe88cfa675fda69a6,0x218a2c19e9859451,0x45833198901fb802,0x36482c920208300] := by decide +kernel
theorem a59 : Q 472 [0x340000,0x531c0000313e001,0x6854000a5f8041aa,0xaa00228a81094e05,0x145145a45145db64,0x2e9a3896f115d52d,0xc45c4af572a95f81,0x145581e724f8828a,0x2ba28228a28a29c3,0x94ba4bb8fb8fa53b,0xdf817ec70e51e91f,0xa3d1e8d1693e2c05,0xd49748f487551fc0,0xaaaaaaa0855537f0,0x5555592057082290,0x53a0385045924939] := by decide +kernel
theorem a60 : Q 480 [0x1b,0x43939f26fa6be9a2,0x67ec33d3415e9955,0x51fe619c55539f56,0x4000228000000a42,0x145041c0a980a08a,0x10410dcc0ce4104,0x107020e141140208,0x208320301e410703,0x30a08a0104104106,0x40603c802b000555,0x34801500e5c2b,0x203640a8044052dc,0x4520a74070b05939,0x924e6086c81b7a40,0x6aa01c0980a5b880,0xccf2aa8b236e4921] := by decide +kernel
theorem a61 : Q 488 [0x1248a2e208a020c,0x5d3c75640324ff6,0xda8bc2d43e2606e0,0xa878507d129e67b6,0xdcedb2074da73b48,0x93fb20de913fe49a,0x273880e8ae833934,0x3b7913fd3be24bc9,0x8ebe27b8324d133c,0x4066891f303af80c,0x924e76db6c0b33e9,0xb4e76da1d939f277,0xe9b44cfda243e3a7] := by decide +kernel
theorem a62 : Q 496 [0x6c0e9a73486f6,0x74dcce590559a72,0x6c0411583399b6ca,0xed39db6e4694822c,0x5949f4e45db03a6d,0x1b5f6d9007640e49,0x2481b564ca49026d,0x392428b902eac800,0x14daa720009d44,0x1802c40216201064,0x5013660a2774c051,0x5160b147e4e6480,0x1a0000da72000088,0x480412653212db9d,0x81d39766da698e98,0x11672ccc0ba0c079] := by decide +kernel
theorem a63 : Q 504 [0x50f544,0xdb0ae0155560a88,0x95915e40000a672e,0x8000300148040148,0x20838bacb4920715,0xfea1fc8bc8ce296f,0x293c922b2032414e,0x808a08b24e649cc9,0x34930b3416032491,0xb5c0000539000060,0x290080290410717,0x76e76074d3967607,0x4d39a411669c9b01,0x5d067336e76074d,0x396769a694e0459a,0x3af9a0820ba0ce79] := by decide +kernel
theorem a64 : Q 512 [0x1240db815904501,0x541164e649390000,0x51204209621014,0x82082a8208208b01,0x505141041481054d,0xe491592032458e80,0x8a08b249cc900544,0x54fe20a0a74054d,0xe215297822c93992,0x339f2088020c804,0x934985d0672693ae,0x2c8a2f015440aaaa,0xc56039504aa16555] := by decide +kernel
theorem a65 : Q 520 [0xd1b60800054,0xf0291a7220000029,0xa72e80003001480,0x4000828175249248,0x1c58f953f44f23b8,0xb0bc08e924903951,0xf167e89e46f16178,0xff6e76074d39676,0x9a694e0459a726c0,0x417419cc92056411,0x4905301141164e64,0x939d860ae196c237,0xd6d39d1d7c5145db,0x10e0d00202d01564] := by decide +kernel
theorem a66 : Q 528 [0x2418012002,0x81101200a802820a,0x8385145b810418,0xa40603cec0e9a734,0xec0e9a73811669c9,0xb0104560c9041411,0x5510515aa28a2838,0x4145330145000005,0x2272e80003001480,0x4000820e2ec760ae,0xc0602ec15506022b,0x808a29eb8a08a082,0x82082ec82c06034,0xc9cba2aa0c045701,0x21c0451555e02282,0x8243040000d1b60,0x80005470291a36c4] := by decide +kernel
theorem a67 : Q 536 [0x9,0x24804400a0c02601,0xaa0120004005100,0x9808001261338051,0x440aaa00a01a2a40,0xb6a1409202abe21,0x20434014683300d8,0xb4002a05100a0502,0xa428169145840562,0x55f02800500500d1,0x5002d228a04da002,0x1a00a34198116800] := by decide +kernel
theorem a68 : Q 544 [0xdb0596c,0x30da0ba73b653006,0x8000340300001a01,0x800a42140408269b,0xb43b0ba2b3e991da,0x69a6460b09d30b48,0xa28b092601040151,0x98080289600436,0x28d159c09a0804,0x800000a201301009,0x6026028980b24a6,0x4180980a24130164] := by decide +kernel
theorem a69 : Q 552 [0x9245870228810,0x502cab20c8361b58,0x72dabfa2c13d5fd0,0x9a17fccf60000aaa,0x520002900803006,0x85644202aef12829,0xd01c0cd273249caa,0x2145410428b0505,0xa2d228b000060b4,0x695dd2afa2da45c5,0x6f57056fc05156c0,0x6160b05770b14145] := by decide +kernel
theorem a70 : Q 560 [0x30db21b619,0x4166d39c0edb6cb6,0xc34a41166d39176d,0xb65b61a4166d0678,0x5d86d806c6db2ca2,0xb369ce070c00190d,0xb723282c5965f4e7,0x3800064a0002588,0x5128a699458e9a60,0x4582c58f9399265b,0x68b65b4174e74c0e] := by decide +kernel
theorem a71 : Q 568 [0x490115c110,0x64126930ba0ce68,0x338b0f015440aaaa,0xc80e54121655557f,0x1006d5015582aae0,0x22564000d3000001,0x401465a0125b173e,0xa47c8bcace296f2c,0xb803600000280292,0x4d24d10a08b24939] := by decide +kernel
theorem a72 : Q 576 [0x248,0x150229053a404116,0x4e649b0c15196c24,0x7d6813da0cd0a2ed,0x80101080c9048f,0xc0ac11440e42a813,0x8800000140900504,0x8261006481510452,0xa74045045939924,0xe41055481d015050,0x4105020a9bc922b2,0x3264135303b0b32] := by decide +kernel
theorem a73 : Q 584 [0x902495586d9,0xd865059b4e70380,0x68cb0052000167,0xc0d277c20001a32c,0x1480005a7034242,0x915901c043701468,0x331348924962efcb,0x4f9179f5c52de05f,0x492cb3f8bdf22f3e,0xb8a5bc0af240ac11,0x4811881c85502710] := by decide +kernel
theorem a74 : Q 592 [0x100924b3210281,0xa10292c13008402c,0x9049645204247de0,0xa40ac13052492592,0x42a47ce2e096085c,0x32036e7604e53410,0x41061000502102ae,0xe0114020e084804c,0x2c22b7838589249,0x24b229645fe96757] := by decide +kernel
theorem a75 : Q 600 [0x300000060002,0x14040a04d1205af0,0x406c90502206000,0x9cba000052a0,0x20004140ec065,0x8208850269659750,0x2690a961b2186dce,0x5a1a0e9150228104,0x403a2c7a059c8550,0x2712055481d16413,0x530b81e41da458f0,0x90000212c80000a,0x900008dc0020a09c] := by decide +kernel
theorem a76 : Q 608 [0x24126504821504,0x9908559909088214,0x2090090a824c8482,0x42a4104000000122,0x1300002948003203,0x51221a48a290ab8,0xeb62134914b2cc92,0x1b44a58e156ff321,0x3c2e66199a34599a,0x3600201161009205,0x408a2088881c8550,0x2710041800204080,0x4b6f10a0140820d0,0x5200000013974000,0xa54000040008281] := by decide +kernel
theorem a77 : Q 616 [0x4904,0x99412410a9617041,0x25e702e0894924ca,0x4c82912ca4968ee4,0x92efe17249e0732b,0x200002201a89640,0xa72000c00a724,0xe2924924854b0b9,0x24975f0b926524c8,0x2ca492d1dc925cfc,0x2e581cb029949949,0x32925a3b92585cb0,0x2ee581c12d851555,0xc2c2e0b007648249,0x24c8a85c12413d02] := by decide +kernel
theorem a78 : R 624 2 (p [0x300,0x6000214040a0,0x4d0000009cba0000,0x520c000040008281]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18)))))) (A (A (A (A (s a19) (s a20)) (A (s a21) (A (s a22) (s a23)))) (A (A (s a24) (s a25)) (A (s a26) (A (s a27) (s a28))))) (A (A (A (s a29) (s a30)) (A (s a31) (A (s a32) (s a33)))) (A (A (s a34) (s a35)) (A (s a36) (A (s a37) (s a38))))))) (A (A (A (A (A (s a39) (s a40)) (A (s a41) (A (s a42) (s a43)))) (A (A (s a44) (s a45)) (A (s a46) (A (s a47) (s a48))))) (A (A (A (s a49) (s a50)) (A (s a51) (A (s a52) (s a53)))) (A (A (s a54) (s a55)) (A (s a56) (A (s a57) (s a58)))))) (A (A (A (A (s a59) (s a60)) (A (s a61) (A (s a62) (s a63)))) (A (A (s a64) (s a65)) (A (s a66) (A (s a67) (s a68))))) (A (A (A (s a69) (s a70)) (A (s a71) (A (s a72) (s a73)))) (A (A (s a74) (s a75)) (A (s a76) (A (s a77) (s a78))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 626 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x1,0x55404ea8aa8b2aa0,0x1f15515514062aa0,0x300b80c50180c062,0xab6fa6b55557d544,0x7eaaad3eaaaaaafa,0xaaaaaaaa09a49288,0x26904d24a2c13492,0x59649667648820e5,0x484df60904824122,0xd04834131d048049,0x2b3048001a232000,0x400011b8004150,0x92566493692692fb,0x74924934934d64b2,0x49b69a4b2c3e4db6,0x59597641602e8cc0,0x1f090603241602ec,0x24180c05504d8697,0x3906034c14a72104,0x5145059664764160,0xcc18c830d901809b,0x974d60c0602a826,0xc118301a6026c941,0x1451413417417417,0x4104924924d3400e,0x6922b34924d34d25,0x961c34926920b19d,0x34e233c67fe3334d,0xa5da6d26d26ba6d2,0x6d26d26e26d36d36,0x82c674d38b0e1c61] := by decide +kernel
theorem a1 : Q 8 [0x1229a49,0xa0e44d29252a581,0xc894a54b10c115e4,0x474a5c2cb2e52ca,0x4f145ca50482412,0x904ca04f0483413,0x76090090012e802,0xec0000080002a70,0x81500b4120902d0,0x47002a012090350,0x406a2d068d502d,0x5e46a004435404af,0xa9555504501f8049,0x141141141041040a,0xa814900922822822,0x8221395030301545,0x1406e09228228228,0x2a8a294c12450450,0x450552476b307915,0x50138aaaba8229a2,0xc228a5314a653145,0x4129aa28a08ac50,0x450651405e292093,0x29ac504504505525,0x5118aa807c5555b4,0x116d16514d16115d,0x1651459459451450,0x55540602f0006480,0x49141141018228a0,0xc00c9c0301805c,0x6031807006492b3,0x249b493497492493,0x4934964936d619a4,0xb2c3e4db4162b65d] := by decide +kernel
theorem a2 : Q 16 [0x68000008000,0x1a0934d6800003,0x41269ad5300350a8,0x14c82e8009340ee0,0x9168168140009048,0xd401a8a0122d0005,0xa82294c5845a6a14,0xa685009000240451,0x8000482493580020,0x904926b00056e16,0x8b41a11267699d08,0x85500d400090291,0x4000d04816803384,0xb40b4056822ca2,0x8345a85950a49249,0x206fa49349159249,0x26b34d349658709a,0x69a4b23334d05cac,0x8ac0b4000019c000,0x5f1401a8d4123508,0x1600d400355a8229,0x4c51684294d0a924,0xb490a0acc844a49,0x4924b02b32112a2,0x1014124057490a0e,0x65129229a4850732,0x89492c0b04779956,0xa4294ca628b99453] := by decide +kernel
theorem a3 : Q 24 [0xa40069a064,0x2906d2c301200,0x522d412c50496229,0x58aa7104b8148000,0x369141298000068a,0x41b4d0d020208862,0xd4a94d0588a50a2c,0x2294c1a0d06da08f,0x68a41a01a0000da,0x7200001201049941,0x246a6510d52a9568,0x25346a4ca4902535,0x998524b2c92c2e54,0xb207fc0e46814802,0x9068006429345a00,0x480412c4520d5883,0x5628d6410e824cb3,0x3bf21b38b2536616,0x40ff8b38b30b30b2,0x6bc48623f6129c38,0xee713b03a69cedce,0x276074d39c0dbb98,0x6ee62b34e4d80823,0xb064db9db9074d31,0x389c4f26bda69a6c,0x4e11c370ae1bb98e,0xee62b34374041064] := by decide +kernel
theorem a4 : Q 32 [0x902bd29,0x5029d24a8b9944a4,0xb492c2e6512b549,0x611aa2bcc88d86b5,0x4b2a3bf702d5a0b3,0x5aaae656a0120124,0x800228c00904926b,0x900040120924d6,0xd16834224ced33b,0x90004ce012aa2353,0x2b554aa55a094d1a,0x9329240acca492cb,0x24b0b952cacf0391,0xa09048249358245a,0x9068260ec120120,0x9240004640000080,0x14804a6700855092,0x566492b3b493491d,0x924926b349349649,0x358769a4b343119b,0x682fd64760d34000,0xc80000485229148,0x34520d58a6404126,0x5048876d26d26c2c,0xebad26d26c2cd3a8,0x2f584873bfc69c71,0x3514d200190148a,0x41b6b0c001202d44,0x30910c522db5e688,0x62d58ab48609f412] := by decide +kernel
theorem a5 : Q 40 [0x1248001204,0x48241249ac12090,0x68241a098e824000,0x800011b8040a849,0x2b3249b493497492,0x4934934964936d34,0x96587c9b682e565d,0x24959924ca49a4ba,0x49249a49a4b2f324,0xdd4d25961f26eb2c,0xacba09048148b400,0xa8048240a46a0054,0x345a815eaf20d34,0x4435404a809d2a0,0x1201248048101209,0x4926b0090004012,0x924d62d16834224,0xced33b90004ce012,0xaa01a80481480a80,0x90016e05a02005a,0x814ea8345a0221aa,0x5a95067a5400018,0xe01205a0005f8000,0x4800200002e010a,0x5a05a090016e000,0x1804ea6b00d34008,0x1601368006a10035,0x40b0180806017403] := by decide +kernel
theorem a6 : Q 48 [0xd00034500006d2c,0x300d029568206a01,0x34a54034d00d34d6,0xb105622a14925664,0x93292692e9249269,0x2692c926ea692cb0,0xf937505cacba0124,0x800008c00904926b,0x48241a090682532,0x900001000046e01,0x2a0000000048068,0x4a0000480000480,0x8008a040340001a0,0x9001000048341229,0x8000d0480a9801a,0x8506825332140a49,0x2c502a9492481599,0x44a496a666512961,0x732adc0e651a9241,0x2499402493210590,0x56a482785599081b,0xe8024124acc12090,0xd704834131d0482,0x4120000131900000,0xd08120008dc02054] := by decide +kernel
theorem a7 : Q 56 [0x24124acc1,0x2091a8241a098e82,0x4120900120080000,0x9068400011b8040a,0x801a0000d0480080,0x5268a420000a980,0x2141a094cc850249,0x2b324907792692e9,0x24926ea6b0c96753,0x753496587c9ba82c,0xa6cba01248001204,0x904926b048245a,0x906825320900001,0x46e0102a0048,0x480040012012a50,0x241202005202a7,0x14a054000001ce0,0x1a02000340025,0x19c016a001201,0xa0128548500d0000,0x100000200000d04,0x9a6b54c001a2d42a,0x5320ba090492b30,0x48245a09068263a0,0x904824000e700d10,0x120120d001299000,0x8a370005f40a09c] := by decide +kernel
theorem a8 : Q 64 [0xd000009068241,0xd00d04a0000,0xd04aa6000d168a2,0xa04d4c82e8241200,0x42402495982412,0x5307f8241a090000,0x984b20008dc0020,0xa801248048048101,0x20904926b048241a,0x906825320900001,0x46e0102a0000,0x2403402404000,0x24000b70012104,0x4503dc0340001a,0x900100004834122,0x9080069a0d049a6b,0x16b004283412999,0xa04000914804000,0x34120020006824d,0x5980a9802141a094,0xcc85020000120000,0xd000068001de0200,0xd035001285010a01,0xa000002000090100,0x1a0934d602a6008,0x50682499da664281] := by decide +kernel
theorem a9 : Q 72 [0x2094d51459412459,0x4114114114062920,0x92282282282a9208,0x8c557d15556d0453,0x45118a3b16514594,0x594514591d90580b,0xb0905d80c901809b,0x90603015413608c,0x1823069809b04608,0xb28a282e82e82c82,0x120904800010000,0x34204824120d048,0x3412990480023700,0x8150120904ca10f0,0x4834120120000425,0x900001000046e001,0x5424959924da49a,0x4ba49249a49a4b24,0x9b69a4b2c3e4db41,0x72b2e82412092421,0xe090682402400008,0x4b20000200008dc0,0x20a8014c0128245,0xa0900500034120d0,0x480803402fc1a350,0x15a08344aa516506,0x8d502c5950a4920f,0xf249949349749249,0x3493496493420e69,0x2c823f936596565d] := by decide +kernel
theorem a10 : Q 80 [0x1,0x24acc926d24d25f6,0xe92492692692c926,0xda692cb0f936d965,0x65d91d90580bb090,0x602ec901809b0906,0x30154136161ce41,0x80d305964208a2ca,0x282682e82c8323b2,0xb0180c241761320,0x30180c24166120aa,0xc0699c82cc11822,0x8a0b141645941059,0x5905d0482400012,0x20048246a098e824,0x1a8049b0120008a,0x3701aa0504e482c0,0x6030990580c84b20,0xaa0c0699c82cc198,0x228a282c8a530410,0x5905d91d90580c84,0xb32030180c241541,0x80d3390598230451,0x4505916504105905,0xd24959924da49a4b,0xa4924ea49a4ba49b,0x69a4b343e4db4172,0xb2eec33dce2708f2,0xba69b1389da69a68,0x6e11c3708e0ef731,0x5f6611c674555564] := by decide +kernel
theorem a11 : Q 88 [0x825354,0x5165049141141165,0x4507b8a48248a08,0xa08a0aa48acd60f2,0x2aa0cf15556d0459,0x650278b28a68b08a,0x2ca2cb28a28b20ae,0x416580c06120bb09,0x90180c06120b3090,0x5506036c1182cc11,0x8228a2ca282c5941,0x6410590476090480,0x900400904834130,0x5609001248100002,0xd700815002402402,0x64a0024002000024,0x400a4054e02940a,0x8000002000012682,0x1a093566a980,0x345a8540a641740,0x3400012482000004,0x1a0934d6a980,0x345a8540a641749,0x2566493692692e92,0x492692692c926da6,0x92cb0f936d96565d,0xd00004a2080000,0x1a0934d680002a6,0xd16a15029905d] := by decide +kernel
theorem a12 : Q 96 [0x1200a00049206a28,0x350682755980b50,0x40d514c5068d4908,0xba64529a14000000,0x48080000240340,0x4000090100114081,0xa800924014000120,0x2005a0d04da6b015,0xa0816a945068b497,0x9a645950a492b324,0x9b49349749249d49,0x34905926da692cb0,0xf936d05cacba06a0,0xa49005000148341,0x369ac0400b405682,0x5aa5141a2d26768,0x862ca8524959924d,0xb49a48edd2493693,0x49675b6d34921bcc,0x466da0b9591d81a8,0xa511400001482,0x4236bcd0000b4121,0x1b676ad040b50aa5,0x1510c59514422e8a,0x28a36d2237514514,0x49a4260b45126d09,0xbcc176da230582e5] := by decide +kernel
theorem a13 : Q 104 [0x5a00048b412,0xa00009241a09d4,0xd6350801a83413a9,0xac05a8206a816283,0x4129916542c8ec82,0xc06030905d84c80c,0x6580c26905984ba,0x6b04060c0699c82c,0xc118228a282c8b28,0x2082c82e8009246a,0x5000048d41200a0,0xb41a09b56602218,0x205a80ae28341299,0x14a68590580cb213,0x4c82c06030905d84,0x82a8301a6720b306,0x608a28a0b2294c10,0x4164174925664936,0x92692e9249269269,0x2c926da692cd0f93,0x6d05cacba8a2fb45,0x14517dda888d1451,0x4519d92884d14512,0x6d0982c9b4273ff0,0x582fd90570771580,0xc06120bb0990180c,0x6120b309055f418,0x3b04a73905929b0e,0x8c1555541655941,0x416411d80002401,0x4000000004806804,0x8080001202002281] := by decide +kernel
theorem a14 : Q 112 [0x3400,0x4000000d049a6,0xb400001a0934d6a9,0x800345a854083cba,0x904824122d04834,0x131d048048000344,0x480000800023700,0x828270925664932,0x92692e9249269269,0x2c926ea692cb0f93,0x7596565d90580bb0,0x905d80c90580bb09,0x6720c05504d8330,0x6034c14a6294c114,0x5141e5907905d91d,0x90580ce7105d9203,0x13612e9ac180c05,0x504d82376560c069,0x82da2ca08a28a09a,0xbaecac16612083b,0x9db03a72ecaf409e,0xe76e76074e59d36d,0x34d3416621c37020,0xba08302613d86782,0x3f89d866ae988736,0x2713b08e6823d32b,0xaabec8598ac7741d,0xe8aaaac809048048,0x1090090482493,0x58244a0906824000,0x84800046e001054] := by decide +kernel
theorem a15 : Q 120 [0xaf8004,0xa00b42a28006a000,0x8503540b54a60034,0x6a886a8ec0555544,0x7e924acc926524d2,0x5d24924d24d25927,0x5d4d2416c3e4dd41,0x72b2eaaae1446012,0x4114a608a08a0820,0xe008aa8149009228,0x2282282150018a02,0xa8a28cc12450ab82,0x282282a8a294c124,0x52982282282292a8,0x51c5545555d4114d,0x14a6294ca628a294,0xc5298a2ec53dce14,0x1e668eedb138994d,0x7019a6c4e11cbf38,0xacd2dc2da2cb0dd2,0x88fe719c4c145164,0x4129aa28a092282,0x2822853c50491419,0x450450455425e2ab,0x28aaab68228b28b2,0xca28b28a2ca28a0a,0xaa80f00a78149009,0x2282282030451400,0x180180c24e030180,0xc00e28035550a3aa,0x13f2984dc5255165,0x5425e2aa2aa280c9,0x299ac525501849c0,0x6280c0603155355f,0x552982d515aaaaaa,0xfaaaaaaa5357d555] := by decide +kernel
theorem a16 : Q 128 [0x80,0x22940b208a5340,0xd04140b208a53408,0xa96485c28a0863d0,0x3810640bf820caa8,0x22822865c1645298,0x2c8a0863c5045045,0xc416458416450476,0x2aaa82d5f5511abe,0x8b88a5316114a628,0xa08ec76177905703,0xf195603011dce41,0x1dc0bfc36320c060,0x2ece417608d5d55f,0x41a60ec155529abe,0x823b57d1d85dc174,0x11d82e823be790b7,0x859c672baef2e86f,0x98446e88dde5de4a,0x7eba231dcad86ecb,0x2fce575d000000b4,0x24504000000000d,0x94080012205008,0x8000035048a0800,0x35048a08015f00,0x1a0929acd6a08ec0,0x29a298a530683451,0x452994c0d4000014,0x1000001a09b4d681,0x2d001a09b4d6ad0,0x45605aa5141a0db4,0xd685145728241209,0x48d4120d04c7412,0x904802500d10120,0x200008dc02054] := by decide +kernel
theorem a17 : Q 136 [0xd36,0x77f6d349b49b0b34,0xd349b49b8b34da43,0xb41643a1e34e3882,0x83103002902ca06,0x5402853011dc095,0x550436e81047608,0x29481bf924760b01,0x90174426023b1099,0x2410980b20040583,0x40bfa059c054288a,0x482b9056ac06021b,0x784823b84c83b060,0x30136120b30904a6,0xa83013608c761770,0x5929d0e08c1555d5,0x5f5505abe826823b,0x590477b0cf06bf1,0x3847866ae9a08f62,0x713a1c239a6995d5,0x5f61b84721660ed5,0xf63b847211dcaf43,0x1554a6ac80002906,0x8a41a28200029068,0xa41a28200d46a816,0x354aca2914ac4528,0x505d1585bc0a4000,0x5a0d141000148369,0x61806a040168b504,0xa865c5229a586821,0x41a682e869c33e0d,0x68b45229068369d,0xa640340001a0dc9,0x9000012010499412] := by decide +kernel
theorem a18 : Q 144 [0x1b9dce11e19,0x832e19ce5db0bee7,0x6e77381d396673b6,0x9a698116621ce4d8,0xba0ba0ce648ec76,0xb01939664060301,0x76720bb397443e2a,0xa0c04774823b8330,0x4516516504762ca0,0xba0ba0ba0bbb9dce,0xe442e19f0799441f,0xb98eee76e76074d3,0x96769a69811669c9,0xb0105d064dc8ce57,0x867b0cf081f07ff4,0xd04780653c238ee1,0x1c118ee57866239a,0xef4c0301873e611,0xce598030186c0724,0x8ec82c05d9c83017,0x6415c04470832c06,0xa0305d82376560c,0x5da41145298a0bb,0x2105d9082082087d,0xd514504594194504,0x5f4114062822ba08,0x8c5045055f4a6aaa,0xa94f5145298a5329,0x86c515d1446294c7,0x72b1651455550f7a,0xa1e729877c519aa2,0xcaa875c554557d14,0x7c94e56288c0603,0xe780c50180c062a,0xaeabeabefbf357d2,0x9aaaabefaaaaafaa,0xfaaabb0cf071f0cf,0x619aba621c11edce,0x11ec239a08f4ca94,0xd5f608c772b55582,0x37608c771557d564] := by decide +kernel
theorem a19 : Q 152 [0x1b9e,0x7097f03a69ceda69,0xa6d0e11c773b1ddc,0xc77720ab34e4d808,0x22b064c23c3304a7,0x8671ddcce5d95ee7,0x73cec0e9a73b4386,0x71dc338eee63bb90,0x559a726c0410d832,0xce1133c2ef2ecf1,0xf912bc2531dbbcbb,0x3c7e43ee1ef74662,0xbacbcefdd2994e78,0xe5375dc25fc257c2,0x2fe55113e9b981b7,0x437b6103e877224f,0x123cd34caab340d8,0x61d5955f63b847e2,0x311bc0d8ee57b98a,0xaa1b564dce198a53,0xc338ee19c198ee57,0xb43845fc8ba6833d,0xb4d34c28b2cc339c,0xb30516516404129a,0xa22714174662822c,0xa08a1ff141745741,0xe65958a08a08aa87,0x5c595511cbf31555,0x65b4516516594362,0x8ae8b288fe62ca3b,0x958b28a2ee70cf7b,0x8671dc338e8ec37b,0x9d877b02e8ce68ee,0xda69a60459a734c0,0x41741924764164e5,0x905d92030180bb39,0x76560c1550602ec1,0x1bb2b05da4114174,0x594594504105d05d] := by decide +kernel
theorem a20 : Q 160 [0x2d000,0x1682401400003412,0x2006ba83413a9ac,0x5a8206a81628341,0x29916542c82b9058,0xbb250602ec90180,0xbb0460c060aa8ac1,0x80bba8228a531417,0x608c174772b90820,0xaaa8a1d513f8a335,0x45b5513b8aa8aafa,0x280f914460301ea0,0x3140603018aaea23,0x35abeaaeabeaa2bf,0x7e6af2afbaaaaaaa,0x8ac86aaaa8ad5f55,0x57619e137e19ec4a,0xba621c11edce11ec,0x4cd047a6c488cd78,0x47076afb391dcaf7,0x2aab0466e9cb3155,0x476ac920b0180bb3,0x905d9cc82c0602ec,0xe4176722aa0c0457,0x4cefc1145298a531,0x4a6294c174174174,0x17649007269cc05d,0xd248ecd3404362aa,0xe82380bba08e023,0xbd3955555592491d,0x90580c05d8437399,0x180c05d9cbb2b05,0xd9c8aa83010dd208,0xa2ca2ca2ca2ca0ba,0xbaecac17417673c,0xee7738478660cb86,0x71ddcce5d0dedcee,0x703a69cee769a698,0x11669c9b0105d064] := by decide +kernel
theorem a21 : Q 168 [0xc2efc2e7,0xd855f0aa2a7d3430,0x57b138916f9af614,0xbcd34d89c2d711ca,0xd5b55f61b859e231,0x63c6713159a061f4,0x555564d867b12ae9,0xa08f6c4e87722315,0xfcd34caab348598e,0xabec7702c462b790,0x8ee57a18aab2ab26,0xe70cf0cc472bc331,0x4a78671dc339c8ee,0x57b9da1c2afe70ba,0x69ceda69a6145966,0x19ce59828b28b200,0xd5018a9c2a2eca80,0x28a3f4ca88c2aa84,0xbd516e544615150a,0xaaa27782bb95118a,0xa8aaca2aa2aa1b8a,0xe058b21564126500,0x9268230a8901ba08,0xe205506405dd0470,0x1764545936d837fb,0x8f6e72a29fd36c3,0x6c80d80a365059b4,0xe70bb9c33d867852,0xf851fa69cec488cd,0x78470a78471dc239,0xc8ee57b9c488f4d0,0x77a60180c24f308e,0x72cc0180c7603924,0x124d043449b02007,0x1ba08c488101c05,0xdd0460c80bb059a6] := by decide +kernel
theorem a22 : Q 176 [0x124,0xda08248ec010923a,0xaa0e823009ba08d,0x2ce9c8d04de8167,0x552a229249b0924,0x2120154026e8230,0x6404682307054482,0x3001209048245a09,0x68263a090090480,0x80900001000046,0xe0102a49200e4d21,0x808af491d934d247,0x45541d0470177411,0xc059d099a059e021,0xbcaaaaab24924926,0x674924d04730aa83,0x2020aa0c80bba08e,0x21bd21555555920,0x8e4db6d85de36c06,0xc312313b43b08e69,0xa60a8d94566d39c0,0xe19e270cf42ae9a0,0xcf6173e270cf4203,0xd3419e56d5428f0d,0xc3390b3056a8a1e3,0xb8672115d65f4315,0x5678eac9b6d0edb9,0x1ed21db6c23d955,0x66d3611ec235558b,0x2f4874566d03795] := by decide +kernel
theorem a23 : Q 184 [0x16800,0xb41200a00009068,0x246a100350682753,0x580b5040d502c506,0x825322ca85041980,0x30004d00822023b1,0xa0c009b214c192,0x100823b03619eda1,0xc48ba6823db62713,0x34d362708c472b8a,0x8ce69ceb417c2ea2,0xcb0dc239cb305147,0x62c920aaaa15120a,0x30185402a805d55,0x50a3a5678eace410,0x42aa8a1d2a43542a,0x15f552aad8c2a959,0x24808c1c4109923b,0x42483b15507411,0x804dd04681674e46,0x827f40b382a95114,0x1c1550a882ff540,0x4150aaa12f4a86d5,0x550aaa2774a90d5,0x542b6aa95569fe15,0x4a80e00c60f05570,0x905ee02b68055009,0xaaabeab01042aafa,0xaaa15b55542aafa0,0x2aac17f8bdc00c40,0x1ba082000f540305,0x88280c0400600603,0x93a0182c06007a8,0xd00c074ff003403] := by decide +kernel
theorem a24 : Q 192 [0x1,0x1802105ff051e82,0x9eb0c92723b24c01,0x80c009a2120884c8,0x810902f78341183,0x800c482300000006,0xd000000341208000,0x6824d59aa6000d1,0x6a141a0d40c24900,0xd000001000002848,0x341269ad53000,0x68b50a0d069a6b40,0xc249048249598241,0x22d04834131d0482,0x412000040480000a,0x900008dc02054249,0x59924ca49a4ba492,0x49ba9a4b3c9ba9a4,0xb2c3e4dd4172b2e8,0x4920900011d0090,0x4926b048245a0906,0x8263209000020000,0x46e0102a00000000,0x902d00900200024,0x1a8008001701] := by decide +kernel
theorem a25 : Q 200 [0x48ec82c0642599,0x180c06120b30974,0xd60aa0c0699c82cc,0x118228a282c8b282,0x82c82e824120000,0x424024120a609068,0x2612e80001090480,0x23700082a6db6c2,0xe866666876da6865,0xb999b65559a61743,0x34c0b2c82eba6b91,0xd90580c05d8482ec,0x26406030176120bb,0x905506026c11ba2,0x1f059a6873904517,0x516514162ca09a0b,0xa0b20ba090482412,0x3504834130974024,0x848240000400,0x11b800415247641,0x6030176120bb0990,0x180c04d8482cc241,0x541809b053ee883c,0x16690dce41145945,0x9459459413417416,0x4176476416030186,0x1320301809b0974d,0x60c241541809b046,0xecac1a67208a2da2,0xca28a09a0baecac1,0x612482493580000,0x425900120120000,0x1000046e001054] := by decide +kernel
theorem a26 : Q 208 [0x24926d24934,0x11e1550603a120aa,0xc80ba0e90aaac90,0x47b6c33c1afc4e11,0xe19aba69b1389d0e,0x11cd34cadaafb0dc,0x238ce260ed5f63b8,0x47077a18aaaac923,0xb20b0180c3399018,0xc05d9cbb2b06722,0xaa0c0699c8228b28,0xb28a282e82ebb2b0,0x419cf3cf231716b8,0xce575de5de6111ba,0x2377977929fae88c,0x76c3e5d96595d764,0x7641603018673203,0x180bb3977e60ce4,0x154180bb046ecac1,0xa67228a2ca2ca28a,0xc9cf3cf230f118c,0xe575de5de6111bae,0xbbcbbc8efd74463b,0x61f32cb2caef2090,0x4824935824132813,0xc120d04804800010,0x9640000400011b80,0x415124924b330a4,0x9240a672492c99d4,0xa485172053394249] := by decide +kernel
theorem a27 : Q 216 [0x91,0xd90580c05d8482ec,0x26406030136120b3,0x905506026c11ba2,0xbf059a6873904517,0x516514162ca09a0b,0xa0b20bbb0cf6d866,0xae831fc8c11e476d,0x84734272302791da,0x2b09c0b813c0b8ac,0x2702c462b78131dc,0xfff02d5d55f5505a,0xbeec33c1afc4ec33,0x574d047b1389d847,0x34d362708c472b57,0x557d86e11c8598ac,0xd211dd2f455529ab,0x2482c06030990580,0xc7418612080c1809,0xb066e8c5c1a67208,0xa2ea294c51413417,0x5d187820c2499240,0x1ac2491d02120682,0x30702a83a0c7c026,0xe81af074e42a2411,0x8120b0180884c930,0x21205834198380a,0x24198123b20b0180,0xc30990580c06120a,0xa0c04d82376560d3,0x3904516d16514504,0xd05d77e608309249,0x2566493692692e92,0x493a92692e926da6,0x92cb0f936d96565d] := by decide +kernel
theorem a28 : Q 224 [0x44d258440340,0x46ae0220d088,0x3400003562000010,0x201001a0d06800,0x440234f00000da4,0x96013710291a8a41,0xa0da41ab106802d0,0x80c004000002946,0x760d148345d40000,0xa41a2d200168346a,0x35155148a4522914,0xb4e269b29b49b48,0xd1cd9467e6ebad26,0xd23373465f607375,0xd75799befb4d32d2,0x44d25844000007,0x501106800006a011,0x68002a000402000,0x22692c220002ea0,0x8834002940220d,0x14002ca05122a,0x28144160a050a830,0x5158545133a04304,0x5028a15742cf1c50,0x60175160cd02c8a2,0x94c0a8590580c06d,0x84c82c0602ec2418,0x482a8301360cdd19,0x3834ce41145d4529,0x8a282682e820c249] := by decide +kernel
theorem a29 : Q 232 [0x6db6d3405e90,0xe476da032cd02791,0x8497b456682cd21c,0x8c176db69a02f487,0x23b6d01966813c8c,0x2f3d9556682cd21c,0x88b8e28a28a28a36,0xa308d9d145145127,0x57984d1451b6d851,0xb6d851865db6da68,0xbd21c8edb40659a,0x4f23092f65559a4,0x3918497059668280,0x242202288d1c0b,0x50001211000c8121,0x1000c00b72213575,0x8a28a24a33b2495,0x984d1451251351e5,0x1251349e5136d598,0x8d1158d7ed00d000,0x6d24b18dc40000a,0x403691a100000200,0x190180000340d5c,0x1a7ea33f410be80,0xd1a8086aa8d41a3,0x501055540b05a57d] := by decide +kernel
theorem a30 : Q 240 [0x14926b068000ba82,0xa41a00b4816834,0x1a8140a45200b4c,0xa28a5249205e15ad,0x57995082c6de925,0x90281781689058d9,0xd2c819816b540b05,0xe545781608af6db6,0x9a180bdb6d019668,0x13c8c24bda2b3487,0x23092e0b34872305,0xdb2c361407a43b48,0x4647601c432203d8,0x64700b6041408c03,0xc0c045018a08228a,0xa171009a030403a,0x8202041141141141,0x141608b2826aa031,0x4114115557d54554,0x5955b65798a28a28,0xb28b48b4e3b6db4d,0x17a4391db680cb3,0x6caab3487230bce0,0xb3487222d38a28a2,0x8a28d28c236f4514,0x5146936970a28a36,0xdb0a34d30a30d34b] := by decide +kernel
theorem a31 : Q 248 [0x411411411411416,0x8b2826aa031411c,0x78a08b28268aafaa,0xfaa8aa8b2ab6cb4b,0x145945a651459459,0x45a65a5eda1db4d1,0x9d070fb611ed007e,0xcd32aafb3733d566,0x11c11e11c562bb6d,0xb4d19d21c8edb406,0x59a04f23b08e2b34,0x16682c845a76d0ed,0xa68ce90e476db980,0xcb3409e47611aaac,0xd0597230c16422d2,0x8a2892d145125184,0x6fe8a28a28926d2c,0x268a28db6c28934c,0x28c348208a08a08a,0x8a0b04594114062,0x8237714194504505,0x557d555155155945,0x1651451651514514,0x5145f64926b09a28,0xa28a2493ca28a249,0x3ca24da331af84c6,0x668009048006a82c,0x330482400108091a,0x8d40413666412a33] := by decide +kernel
theorem a32 : Q 256 [0x251d58461b80000a,0x4121140000121198,0x48465205229948,0x12073e001aa085,0xf46a350004151aa0,0x58d5515abe8d7540,0xb0afaaa095f42211,0xd001a000473e02,0x235061068029001a,0xb10000080011bb80,0x46db6d3405e90e47,0x6da032cd02791da2,0xb3487230cee0b323,0x21c8c151908b4a49,0x32902f2d0579944a,0x4ca590299cca2591,0xbfa40b41364182bc,0xb2a2bc0b5a822b04,0x57b43867b6866860,0xaf6db7301966813c,0x8c24bd870f159a43,0x9184970596682c84,0x5a6125edb73b4d19,0xd39db08e41bbcdce,0xd20e5e3ba04ddd00,0x734dcc0603b020a0,0x4601e808dde020c8,0x40268a0316023970,0x4514142e2013406a,0x820134100820804d] := by decide +kernel
theorem a33 : Q 264 [0x8844221144,0x2211048470cc2200,0x4422892c002d4022,0x1144960018044220,0x906e84220618228a,0x288efd1449358613,0x45144968a249b0a2,0x8a24ea331afa24d3,0xa233a46d867813b,0x276180db2a90c8e,0xca8395d30c8e0ae1,0x9104824024003541,0x30b0edc12091a8d4,0x240d504d9809010,0x990d500c75e00b4d,0x618340b40015d40d,0x41a06a000c0a41a3,0x5b5e60d0351a8d55,0xd41602a1557d0004,0x41a00015d401a800,0x1aa02d467600d55,0xd61000d6d7980150,0xaaa00006a0d10ea3,0xa741415800034128,0x2351aea803104a8,0xad02c1a81608ad14,0x514514494611d3a2,0x8a28a249b4b85145,0x1b6d851269851869] := by decide +kernel
theorem a34 : Q 272 [0x80f8070e048,0xc00d50a8187beaa,0xadb9580ab210ada,0x2aaaaa15b550a856,0xd0481eb80001aa08,0x7fe3f7048d532350,0x18ac6a00d7543501,0x8d404006034100c7,0xde11b49611007ce0,0xf7c7ae022350,0x1eb092c1a290001a,0xa058005ba8018d40,0x18018db6da68ce9,0xe476da03ec27409,0xe476555991864391,0x8677059a439182d3,0x2116949248179682,0xbcca2524904d9053,0x29640ccca272ca8a,0xf02d6a08ad1bb6c4,0xe19e9a0af6db4065,0x9a04f23092f68acd,0x59a439182c845a6,0x125ec08281180781,0x64208321009a280,0xc5041145050b8804,0xd54204020804d041,0x141141141141608b,0x2826aa031411479e,0x8a3c704d15557d5,0x55d41628a28a2ca2,0xd228be8b28b4faf3] := by decide +kernel
theorem a35 : Q 280 [0x12090,0x2b01ba4204555227,0xcd2142130556084c,0xd0410992109e4844,0x240233800117f522,0x383443a90bd0508f,0xe06a35d50046a003,0x46a8031040323ba0,0x58d4d20fa6412378,0x12000042338009,0x2dd60000a756182,0x412990001000c482,0x3005a2900001522f,0x8035b40018168a69,0x618b4520db45a886,0x3502d5400a8555f6,0xd22bdb4db4db4913,0xc88f2dba90fedd48,0x6fadb6bcfdd6db7d,0xd7df482e8a28a28a,0x24a3090bd1451451,0x24da5c28a28936c2,0x8934c28c34edb6d0,0x584b3abc8c2139a4,0x1fdb08f6803f7d20,0xbc272336c238afb0,0x9c8c11e8ac272304,0x795b55a5511aa022,0x220000103c00002,0x38007ce00006000] := by decide +kernel
theorem a36 : Q 288 [0x1209,0x48246a06ae00001,0x2bd04d95a1000420,0x240426410b080883,0x4d6183400000495e,0x1a892c1a00009b0,0x816834520d06d20d,0x6a010002010680,0x241206a82c3304,0x9202101202130346,0xa9904a670cd04a8c,0xd144968a28a249ac,0x309a28a28a249b09,0x21d145126d851269,0x8518690110884422,0x47129c00880022,0x5a8016e01100918,0x22061c3ac06da1c0,0x9c36253e180d9543,0x222ab36908c8ed36,0x1919a0e1c6191048,0x240000d505893e35,0x1aa64130915921c1,0x209246a102602404,0xc88497c8201923f6,0xdb69a33a426921f2,0x3b6d01f66813c8ed,0x1599186439184970,0x599190e460b21169] := by decide +kernel
theorem a37 : Q 296 [0x8228228228229,0x47ca2e50f0459413,0x406032838a093fc1,0x36c8e280c0643701,0x8a3cf018a3c701ea,0x4f72778a28a2d22c,0xa2d228b48cbec0e2,0xca2d24e719b834d6,0x18340340000049be,0x5a0d14834000136,0xc8e00d4020004020,0xd499499489ae826c,0xe82b492c8260a673,0x2896499e9640ccca,0x270ad654579944bf,0x6496f99045692492,0x42935d6c51a902d2,0xc4558a4886855b15,0xae24c74855b1548a,0xb1d8aa7119ba28a2,0x8a28928c24cf4514,0x514493498e134514,0x49d61449a61461a4,0x48441211149,0x7e00d40a4120da69,0x60906d2337429001,0x235048d450091482,0x45228161148a1314,0xa28a28a28928c24b,0x745146768a24b24d,0x19b84cd25a2893ac,0x28934c28c34a2892,0xd145144935870a28,0xa28a249b08d7d145,0x126d851269851869] := by decide +kernel
theorem a38 : Q 304 [0x5a0d14834,0x134b0e57f06834d0,0x520004aee002a38,0x6820d00115c0200,0x4020d1a8069a350,0xbe800520db6960,0xa00168140a41a29,0x68b28940140a250,0x4a6095dc5f41b45f,0x41945d4194136d54,0xa7e2822947c11650,0x4d96962aaa913d51,0x5516556d969628a2,0x8a2ca2d228b28b28,0xb4cb4b2a794dfd29,0x7945ca1e4dff4ade,0x567d75d488fa82f5,0xf752afeba82f5f7d,0x5ea33f05fa55706,0x8345a0d14834520d,0x4db400010,0x940200041041a0,0x29068002a54f03,0x5b4001802d168b55,0x29068b6d7983551,0xe38d40542a3506db,0x4b068054700000a7,0xe5370291a80f5f5e,0x60d1ada000ca0e00,0x1aea43f0031a8003,0x31a8341a01a003,0x400094bc0b46a094,0x9c1a00369049fe00,0x1a8040008e3c020d] := by decide +kernel
theorem a39 : Q 312 [0x1818703,0x820a60825ff140a,0x8040c3dfc083210,0x4190804d14b5e282,0x8a28285c4026aa0,0x804d04020804d05d,0x703d7033039f45cf,0x15971c0d5c515825,0xf705b705a71e82cb,0x8d7544d704af5e82,0x5ef00117c20282f3,0x8080a2a034f42977,0xc0002211000c5d70,0x22884422892c002,0xd400440b70088441,0x20dd08440c30d810,0x4145cf04601e0402,0x88a0314104514026,0xa171009a0304100e,0xa01001341009bb6d,0xb4d2115971f48723,0xb167f686025bf991,0x8604f23092f60180,0xe43a439186770599,0x190e460b4e321169,0x849600029068000a,0x5b7005200a001681,0x40a41a29a41ab11a,0x802814520d068088,0x5af2d38089a4,0xb1a8a46a29a69635,0x1fa0d1aa2000196,0x7c0029d586006350,0x60063506834044,0x680012cb8089a4,0xb068a46a0da41a09,0x63c1a0035100c200,0x148040008e5c020d] := by decide +kernel
theorem a40 : Q 320 [0x3,0x6db69a33a4391db6,0x80fb32302791da2b,0x3221390e46125c16,0x690e46422c845a40,0x49207a82c330012,0x9010809010981a3,0xd4c8253386682546,0x609048d40e7d3209,0x82bd080092402cba,0x642d080021012026,0x44772085876db69a,0x33a4391db680963e,0x64604f23b456690e,0x46125c1664643918,0x2c845a40006baa0a,0xac0001a09401068,0xd04a00c412a2b4,0xc8353208ac000000,0x128eac230d000001,0xb482423290000090,0x8cc00242300a4532,0x901134960d168345,0x20d06d20d04c0e0d,0x89a001480012ff8,0x7ce01a08340148,0x40008041a022000,0xa0008806818000,0x5201a00080000040] := by decide +kernel
theorem a41 : Q 328 [0x1530baa2aa68a,0x5f7f4acea8ac52ef,0xfa557545545f5501,0x80ccfe03d4064770,0x18fbd501aa03f551,0x5abeaa2b57d55557,0xd55515abaaa2b57d,0x54762b19983c6708,0xaccee66f15c22b84,0xcce33247997ccae2,0xb1d78acc9e64715f,0xa2b198acc7e3315f,0xa09048241209048d,0x41200005a82d0800,0x2101202132085841,0x2480016dd0586600,0x8404824120d0637,0x4c82533866021320,0x9519801108800000,0x98dc0441a6d2c034,0x68350088b4220d,0x610680290080010,0x83422892c045100,0x8e317808a20008,0x803189c008803e7c,0x11001230440c30da,0x1c091b189f0d8603,0x683df9b48464762d,0x7c432336191c30c8,0x824123503d74c826,0xac120924000b4e9,0x90b187c004670813,0x120213208c2e60f] := by decide +kernel
theorem a42 : Q 336 [0x30cf13867a1,0x9a825f782bc4e19e,0x30fe19e860ac12f7,0xc15e86422bda0ffe,0x69a182cd21d0582c,0x23336f8ce1159b5c,0xace2b846649f23f8,0xfdc563b7159afcd6,0xe2bf45633159abc6,0x62bf457e999e4901,0x17d06030560b3211,0x59b3e404060c84b2,0xaa0c045701660cc,0x154154560b2afa2b,0x3638241209048006,0xa82c6bf048246a35,0x682412091a8d532,0x984b20213208066,0x4f24924934bce55f,0x64966135b924eba9,0xa4ebab248ac660bd,0x417e991e491d045f,0x4180c84566af0599,0x8acd4f2125c1018,0x30115c1582cc2456,0x69f055f4190662b0,0x55055f45663f0416,0xafa2b34bed89d0ed,0x5f66986786789da,0xe698673557d82b,0xc4c560af4198ae2b,0x1519a49240bc8182,0xbcca841668f492c8,0x140bcca24166874b,0x206605a27254762b] := by decide +kernel
theorem a43 : Q 344 [0x68743867a1c33d,0xc15e87230edb406,0x59b68acd21c8c24b,0x82cd21c8c16422d3,0x92d125a28a28bed,0x125184e0e8a28a28,0x926d2e1451449b61,0x449a61461a46d867,0x813b13813b0c06db,0x2a864768acdb4566,0xd02786191c4e870c,0xf13867a19ae87224,0xedb40659a04f2309,0x2f68acd059a43918,0x2c845a6125a28a24,0xb45144946137fa28,0xa28a249b4b09a28a,0x24db0a24d30a30d3,0xa1d0e19e870cf430,0x57a1c6c3b6d01966,0x813c8c24bda2b348,0x723092e0b3487230,0x545145145f6892b3,0x36137b9a8a28a249,0xb4b09a28a24db0a2,0x4d30a30d292497b9,0x4845692590299cca,0x259377a590333289,0xc815457995eb26e7] := by decide +kernel
theorem a44 : Q 352 [0xa682c8c2090,0x4824120d12a64224,0xa6723092c0010809,0x1099082c386789c,0x33d0cd74305789d8,0xc4fb43012ffcd0c0,0x9e87684079a6860b,0x34874160b0ed89d0,0x8cce4fb417d9a619,0xed00734c89389d0c,0x34529c15e44982bc,0x88cc97159a0cf456,0x2a330482412091a8,0x241a0900002d4168,0x4001026120901099,0x42c3b6d0e274233,0x38fc17d9a64466fb,0xd894f89c4c01cd06,0x786715f6699119cd,0x55f60af224c15e44,0x67ab8ac56d19bef1,0x3a1c33c4cd743057,0x89db680cb34d0ed1,0x59a6860b34874160,0xb080001a83443a9c,0x5d0060ac0001a094,0x11a803504a00c41,0x2b68ad02c5a6a058,0x268af5789d0e387e,0x270cf4305789db68,0xcb34d0ecaab34d0,0xc16690e82c321161] := by decide +kernel
theorem a45 : Q 360 [0x228,0xa28a28928c271f45,0x145144936970a28a,0x24db0a24d30a30d2,0x924924427ab48e5b,0x1252492452381972,0x492291caec524523,0x85d8ad68b4ec4500,0x442211088030cc0,0x11088005a800881,0x8044220906e84220,0x6186db619e9a0af2,0x321158d7f23b6d01,0x966813c8ed159a43,0x9184970599190e46,0xb21169451451451,0x24d84e2e8a28a289,0x26d2e1451449b614,0x49a61461a4000000,0xd04dbab08ca4d000,0x520908a0000090,0x8cc00242330a4532,0x9000088442211006,0x3878011088451258,0x5a8008816e0110,0x88241ba10881861b,0x6d867a6ba0af2321,0x158d7f23b6d01960,0x4f409e46125ecaab,0x3487230cee0b3487,0x2305a71908b4c24b] := by decide +kernel
theorem a46 : Q 368 [0x11d8e9a74,0x7873f868bec94196,0x1a0bb29cde406030,0x121c05db43739155,0x60272f80d1fe08c,0x1145960328b28208,0x2e82e80022110884,0x4018660045108845,0x1258005a80006011,0x88241ba10881861,0x89db619e9a0af232,0x1158d7f23b18bf68,0x6026079918604f23,0x92f6840f99190e4,0x6125c16690e46422,0xc845a61258011442,0x200c33000005b800,0x6011088241ba108,0x818608a28a28bed1,0x25184e4e8a28a289,0x26d2e1451449b614,0x49a61461a4001108,0xa24b088006449000,0x44220012a0110880,0x644044222d06819,0x6176d0eda686e464,0x268d7f23b6d01f66,0x813c8ed159918643,0x918497059a439182,0xc845a4001145f602,0x202206a8008808a2,0x600228808a24b02,0x9c33006b801866b0] := by decide +kernel
theorem a47 : Q 376 [0x994ca24b4ca4,0x57a9158a4416653b,0x3a352492cb336a4d,0x12925a3b9944a428,0xb995ae07328dcc82,0xeb32b4ca6513afa4,0x5228169158a44195,0x3292496599252689,0x492d1dcca252145c,0xcab7039946e64174,0x14da6b00d169,0xd4000120d00da4e8,0xe8000460d0055412,0x29005145a7104114,0x1141141645841465,0x258ba82280c50450,0x4e9f29cdc5241365,0xa58a08aaaaaaa235,0x6d15514516116996,0x9628a2c22d22d348,0x6806800036925e3,0x71000002235a0000,0x40003203048a450,0x4d228269140b48ee,0x733492d24b221ed0,0xe09a452ca2c1348e,0x53609a470b0e21ab,0x642486d13203643a,0xb880d01804021465,0x48037945240477a2,0xb2492036206c06c0,0x680e0220274f5228,0x37a02cccce05506,0x406405dd0462c564] := by decide +kernel
theorem a48 : Q 384 [0x1b,0x6db4334674db6dcc,0x276f80cb34db08e2,0xb34d0c165d8c3b18,0x4970582a6532892d,0x229140b48ac5220c,0xa8d493292cb324a4,0xd12925a3b9944a42,0x8b9956e07328dcc8,0x2ea492c597da42ad,0x89292452296065c9,0x62914b2bb15a1169,0xc2ec61d88a92492c,0x523892f2c4a49248,0xa47125e065c9258a,0x472b96174291d08b,0x4a451c2a45228269,0x141348a6533892e0,0xed12924963b0cf04,0xd22925b609a452db,0x4d2385d8921b48e,0xc60cf6db6161d210,0x5c8723b6d0196681,0x3c8c24bd9556690e,0x4613afc166c64391,0x169c76db69a180bd,0x333b6d0196699984,0xecfb2aacd3430596,0x6985c71165849611,0x884422110884423,0x8d840000035a0000,0x350000c80c31a0d] := by decide +kernel
theorem a49 : Q 392 [0x1b6db4d21c8c24b,0x86edb680cb09c8c2,0x4b9b68ac87233416,0x682ca69088442211,0x88442211148371b,0x8000006b5000006,0xa00019006e346342,0x6532892d32915ea4,0x5629106546a49259,0x666d49a2524b4773,0x2894851732b5c0e6,0x51b9905d00014844,0x5200169d40088340,0x29407a3d000140b,0x8a41b48b28a2804,0x1141171051949628,0x22822ea08a031510,0x4d969628228328a0,0xaa0b56d155555155,0x171165a6962ca2d2,0x2c348a28b28ae8a2,0xba0d00000da69601,0xb4804d940000001b,0x60001201a8016800,0x804d06822406c877,0x7411101a0300e048,0x2129200de4accce8,0x230640477a2b224e,0x49b6da1c2e90b321,0xc8edb7301966813c,0x8ec238acd21c8c24,0xb82cbb1860b21169] := by decide +kernel
theorem a50 : Q 400 [0xa9,0xe7d5159545f55155,0x155d455406787540,0x7eaa035407e80c06,0xaabeab0aaaabeabe,0xaaa88f5555555555,0x140101e7d20d821b,0x3bf80d60180c060f,0x2f00678f411028b5,0x5019e1c00c00c215,0x9477f0d80d8a9557,0x32ac1182aaaafaa8,0xaaaaaabeaaaaaaed,0xa1db0ba42cc8723b,0x6d01f66813c8ed15,0xc884e0b36321d4c1,0x6422d3b6d0ed3467,0x4ccec23da03ecd33,0x3b08e2b9909e05c2,0x4b82cd3630582fa0,0x4517d8088006449,0x8844044003d4022,0x111e8340440f7221,0x3032caa4932b1488,0x2c96965894902d22,0x910592d2c03f7248,0x1795f7428958a05a,0x3abc2354d44a395c,0xb2a9148a6522b14c,0xa24b58a44129a352,0x4b14b415e6512932,0x9699944a581d8921,0xb44e07328dd8822b] := by decide +kernel
theorem a51 : Q 408 [0x48a45229148a,0x45229106d46e6614,0x924b2ccdb79f4925,0xa3b92585ccac0e65,0x6641d81f9f0185b8,0xc6823db00dac2a,0xb902a8af6d046b25,0x55db10c5141f7c06,0x516822d542a0557,0xd14504501b055155,0x545041158a0c1451,0x45298a2ca28a28a2,0x8a28b2825304a67d,0x73e7aa7c716d17d0,0x6d17d06d165f4f7e,0xca29edc50450450,0x456ddadb05d1553d,0x78aaab3357d14594,0x5945945145945945,0x945965a3ba653289,0x2d32915ea4562910,0x6546a49259666d6d,0xa2524b47732894b0,0xb995ae07328dcc82,0xe8001a02205a0000,0x2a00088088000015,0xa2b8000180000068,0x441e9c0002b457d4,0x220f2e00007a8044,0x7aac20d007beaa3d,0x155551246623e92,0xc114180c07591186,0xfaf304060c067a0b,0xb1505ab6838cf4d7,0x9832c3672682aaaa,0xaaa94c104104105d] := by decide +kernel
theorem a52 : Q 416 [0x49,0x3291649692596252,0x4522c92d24b4f724,0xb48ac504d1d5e86,0x1a89452cae54e077,0x28dc0a4b14ca40b4,0x7f759625240b4816,0x9601fb92aafba14b,0x140bc2355128e570,0x8d65522914ca6513,0xffa21a45629104a6,0x8d499492d0579944,0xa4969992436894b0,0xb9954e07328dcc82,0x2b482202091fdc24,0x8fdea84924b4fbc2,0x42a02a0b20b55a7d,0xe10a932926522922,0xa44a29249659924,0x3689492d25cca252,0xc2e655ac9af03994,0x6e6411d800000004,0x8088800000001202,0x22515c000fae0044,0x6c00000004611,0x9457d403f38001f7,0xfd3e782423e92d00,0x3d1efb0000918cca,0x890c11edb6d0590e,0x44464b86ed847b40,0x1fbe9efe13911192,0xe6d84715f668ac87,0x222325ccaab04623] := by decide +kernel
theorem a53 : Q 424 [0x4ca65125a452,0x28169158a441951a,0x9249659924368949,0x2d1dcca252c2e655,0xb81cca37320ba082,0x29045200605008b2,0xa08822a05d0372c8,0x101b8a83a02ee809,0xcbc1808ef0b95055,0xc0e041041cc820ba,0xe6410476994ca24,0xb4ca24b46a05a456,0x2910502e8d4924b2,0xcc921b44a443499d,0xe5f9944b26b4b2b,0x9956e07328dcc823,0xb04129820ac01440,0xa08a0e161070a480,0x4d80a03f004d045c,0x3004dc004ca45329,0x944968869158a441,0x29a3526524b415e6,0x512925a66490da25,0x2c2e655381cca373,0x208ae406c41190d0,0x180440501e1482b9,0x24f44cc999c0c06,0x4060b15924823492,0x496291c497962524,0x924523892f032e49,0x6395cb0b96845a52,0x28e14008a2807088,0x4404401912422110,0x3d404a3dd0844,0x2288f460881846b0] := by decide +kernel
theorem a54 : Q 432 [0x45f845b8d45,0xa35168b754578b41,0x765453800241f86d,0x8a0ca00b42218b45,0x16808862d1454431,0x6da1b42ca28a113e,0x30a8155f60b5502,0xaa89700c1436c154,0x5555145145141828,0xb2c141a078a2ca28,0xa28a2fa03018447c,0x1a21e0340628b55,0x1a1fc00c2a0343b,0x882bb10dedb0db14,0x15550655608d5155,0x5666aaaa9ebd5555,0xf55555555f6406c8,0x86780d901a0300e0,0x4c050be249206de1,0x5580ccf411c06033,0x3cac5646dc9208c1,0x4142b820a13c101,0x8228208a84706026,0x82907f018a8301af,0xfaa0aa08a0ba0820,0x820820d1fc104139,0x7c80d9106f203406,0x110141789057240,0xdbc2c06406bfeac5,0x649208f44284c541,0xb141018a08b2a045,0x413822c428aa8b2c,0x42e2851621451502,0xe90a2d2082b10414,0xfa01a15022caa02,0x682837018a820c04,0x76282a82282e8208,0x2082082e8208272f] := by decide +kernel
theorem a55 : Q 440 [0x341a35068a,0x41a2db5e60d06df4,0x1b40000200,0x16806d1680080419,0x4104504504594136,0x5a58a08ba82a80c5,0x45941365a58a08a,0xa8b2ab6abeaa2aa2,0x8a2ca2e22ca2d22e,0x348a2ca0d068341a,0x2d068369a5834136,0x500000006d800048,0x26802d1680400682,0x6834106c763aea43,0xe241e23fc5f64a0c,0xb1d90180c063a0bb,0x6e8e722aa0c06673,0x4608a2ca28328b28,0x20ba0ba0ba0bae86,0xc104504504594174,0x5941365a58ba82a8,0xc5045045555f55f,0x55f55b4554594594,0x5945a65a58a28b28,0xb4cb70f169a4568c,0xf96595d95d47bca8,0xaf7512e877950be8,0x47417cbefa7bff7d,0xf65951df2cb2dc3d,0x1ce0d068341a2d06,0x8a41a09b28000000,0x36800004d000b402,0x2800804d06c8ec06,0xc80d911be11ae011,0x1467816032028c7,0xd3990180b6f21be4,0xd0467b7803924823] := by decide +kernel
theorem a56 : Q 448 [0x482c0602e,0xc05db5b7128f0d17,0xd8530658e82eca90,0xf868a03060363833,0x4514a62825314a6,0x820ba0ba0ba0bae,0xcf1c1a0d16834520,0xd06d34b06826ca0d,0x68941a29068a41a,0x9b2d15c1a000080,0x1f5c0200041041a,0x69a95f3693694ab9,0xb2d15d29e89f447d,0x26a15cda7df4f9fe,0xfbed34cb2cb49d1e,0x489479122e0380c8,0xa41e4923b036f40,0x66785541d127f017,0x66823562b2490372,0x237e0ae1a9374978,0x30180c05b68bf6dc,0x180c180a13e7203,0xf407a832c4939a91,0xf0520f29cde1b393,0x410180cf8e030681,0xe0304104174105d3,0x9fd33e4160320333,0x901b2245d500880a,0x3fc40dbc2c9a0cc5,0x82c924198341a2d0,0x68a41a09a5bf0000,0x516e00b403413,0x41a00b4020004020,0xd551aea8b2ab28a6,0xfb4b545545575155,0x1a1fd5f4066faf3,0x5406039980d557d5,0x7d57d57d5446acaa,0xfa6bcd5f7d3dfaa6,0xaa23d5555555557d] := by decide +kernel
theorem a57 : Q 456 [0x91982b8e83018,0xc4eb82997803018,0x3018603280d2ee0c,0xb12ce09b2c4e7832,0xc407820301fa0304,0x60829c704104d36,0x476036406c89bf09,0xb700880ba1466030,0x19019010de9ca80c,0x4378eff26823060,0xe49272026bc0840,0x4d38099f0000132e,0x2026800250801b80,0x80000906c049a042,0x104006c14822020,0x902d04505424806c,0x2492645410a825a2,0xcc856a0850411482,0x15008a60b45008b2,0x80602281f01060a0,0x8a0c04180823b041,0x7410410417406030,0x98f8034c3c0680d0,0x45501a5fc00c2a03,0x4bb89136c36c5519,0x54154105d5550655,0x608d54ae99aa0aa2,0xb55557d55555557d,0x901b225be0362088,0xc03813014b38914,0x8127946602ac0640,0x667a08e2999c0c56,0x4c03c9208e406030,0x180db3982b86832c,0xa41961a0cb0d9c9a,0x280c180cce0228a5,0x314114104104105d] := by decide +kernel
theorem a58 : Q 464 [0x2406c41,0x1018044053be1491,0xd82bbfa66702a83a,0x281e0334118b1592,0x482301106834d4ff,0x800000a69c000030,0x8148d45209353ee0,0xda41b39340168040,0x8041b248ec1603,0x202ec808ee406c89,0xef0a804405d1036f,0xb26833060b24939,0x68341a6d2c1a2d0,0x68a41a0da6960d04,0xdc400000014cf802,0xd00d04d06802d008,0x10083525536f01,0x33420180cf0e03,0x40b0033500c07a66,0x35406034bf85690,0x335501aaa80c060,0x354060e040609540,0x7e8c006902082013,0x4201a04158804dc0,0x8a0314102d201341,0x1450410a82810803,0x244f3c519913bf23,0xa0380c5248037a66,0x702a83203202ee95,0xf7162b2490460820,0x820c040268540628,0x2282280c50411650,0x2d20134504060301,0x8041040268201340] := by decide +kernel
theorem a59 : Q 472 [0x410415,0x8028814062838584,0x268a0822c052ce0,0x268b86009a0e000,0x4422110884422110,0x88a41b8d09800000,0x624000006e340006,0x40618d0948328ca0,0x8c06c068201008c1,0xd49998080c1901,0x60b2292401b9146,0xe82301b01a0300c8,0xa79c201a9333a0c,0xc101832030115e83,0x3162b2490660d088,0x341a0000d009aa3f,0x883cb8441a0c20d,0x1484c78a41a0da56,0x20d001f7c0200041,0x41b2451bc913de0,0x380c0625199006f2,0x91d4aad145e0cd04,0x72021bd159249208,0x6c9006c06030603a,0x4301b01a0300e04c,0x4e9e3004060c808,0x3a42039248633115,0x1392e44df830180c,0x4369af0dc88c50f,0x9b4b0182c07a838c,0x50b9aa0f06586c84,0xd04060c0620dc140,0xfc1982030180c10d,0x80c104104560822b] := by decide +kernel
theorem a60 : Q 480 [0x282,0xb0151028a08b2802,0xd380a08a082a5702,0x9201b45170169c00,0x901a0482b4115402,0x202a5709401bca47,0x64932154999d2106,0xb24904611088088,0x4400064490884452,0xf2fa10884510004,0xc7a098001f9c6088,0x19609948b24b4994,0x92cb129229944968,0x169158a09a3abd0c,0x35128a4968987d0a,0x252c03cadc0e5990,0x52652527a40b4b2c,0x4a4817806787d0a4,0x8a05a580697fc234,0x902f08c06894700f,0x2c03041523ac0068,0x81406280f0b0801e,0xa0317d0451406034,0xbb8003d40603c031,0x1801e003d7001208,0xa41149909293c20a,0x470932925836124b,0x6c23bfa089c82d5,0x4034ca45925a4ca,0x4965894914ca24b5,0x8a45628268eaf430,0xd44a2925a25bf428,0x94b00f2c0ee51b81] := by decide +kernel
theorem a61 : Q 488 [0x48846a091a8b510c,0x16817a100002d416,0x840010b60b404264,0x4316a16149248159,0x924369148a05a456,0x29906546a4968ee6,0x512961732adc0e65,0x1b9905dc4e8729ff,0x13867a1175d0edb4,0x65813c8c09e4612,0x5ed1590e46439185,0x4df0590ec643b190,0x8b4c845a6152fa28,0xa28a28d28c24b1af,0xa28a28926a29c268,0xa28fbec28934c38c,0x34e874394efa1c33,0xd08bee8733092f6d,0xa032c8733b456439,0x273430590ec643a4,0x22cb058412090482,0x412091a8b7330a9b,0xc0000b504c22b420,0x9088082611991,0xc5a858743a1ca67,0xd0e19e845f743998,0x54bfb6d019643999,0xa1da2b21c939a182,0xc876321d21165492,0x4b2c4a25229158a4,0x56291d0a35128a49,0x68ee496172c0e581] := by decide +kernel
theorem a62 : Q 496 [0x4ca64d52,0xfa4522959e9158a4,0x41951a924b15a159,0x9843689492d1dcca,0x252c2e656b81cca3,0x7320ba0000269d32,0x115a104824120925,0x58e0d0abf0893998,0x4960008230120213,0x2842161048241209,0x1a88504d94ce8402,0x402404cfa0982568,0x4001080901099042,0xc2012090492ab700,0xd50594ee01206a9,0x908c04824124aabc,0x1a350893886aa77d,0x8084c8201a99c120,0x9048246a09413660,0xac1200005a826168,0x400104c130120213,0x216a161000048249,0x54f81aa0b0cc0048,0x2404202404c84660,0x68d4224ec466fb41,0x2a330482412091a8,0xb504d982bd080012,0x5a82d0804808404,0x816a09826685042c,0x20000265f5457834,0x2a5f5547a0d842fa,0xd1aa0a8d4006,0x8d75543a0aaa8163,0x54afa35d551dfa6b] := by decide +kernel
theorem a63 : Q 504 [0x1329944969148a,0x5a45629106546a2,0x5149248158944a49,0x68ee652585cb0396,0x5d4924ca40b0914,0xb2482452d9009115,0xb82409140092652,0x4b42924962816533,0xa14925a3b92428b9,0x605dc8134d482202,0x902d0450542492c,0x1b0924c8a821504b,0x45990ad410a09048,0x241209048345a112,0x733092c0000b505a,0x1000420240426410,0xb08db02702768761,0x90db6855cb2b5f2b,0x165817b6e602b2c8,0xe595cacf4ca65125,0xa652295ae9158a44,0x1951a99492c56599,0x843689492d1dcca2,0x52c2e656b81cca37,0x320ba994ca2a6f48,0xa4502d22b148832a,0x3524ca4b2cc921b4,0x4a4968ee65129617,0x32adc0e651b9905d] := by decide +kernel
theorem a64 : Q 512 [0x914ca24b4,0x8a45229148a441b5,0x1b99852656292672,0x6733086d24904f47,0x7248fdf85ccac0bb,0x9959905329944969,0x948af522b148832a,0x352492cb33686d12,0x925a3b9944a585cc,0xad7039946e641753,0x29944969148ac522,0xb148e851a8945249,0x2cb1289492d1dc92,0xc2e581c8dc0a4926,0x52c42472c920914b,0x201222a170482380,0x4ca750000,0x2904846925a00000,0x908c000242334121,0x14edb6d01661bb6d,0xa032c2723092e6da,0x2b21c8cd0590e461,0x25cd0594d21106a2,0x4b08844221108844,0x520dc6c20000006e,0x36d25800000d4000,0x32032c684ca65125,0xa6522bd48ac5220c,0xa8d4924b4ccda1b4,0x4a4968ee65129617,0x32b5c0e651b9905d] := by decide +kernel
theorem a65 : Q 520 [0x2482,0x4564024524adf552,0xb8258a08a411c004,0xb2b823524994b2c4,0xa492291c49696065,0xc92cae4b14ca3abd,0x826a251c2e58508,0x8451258442211088,0x44222d08e4610004,0x42200c8c34570000,0x3a8000644019605,0x329944969948a56f,0xa45629106546a492,0xc56599843689492d,0x1dcca252c2e656b8,0x1cca37320ba994ca,0x24b48a4502d22b14,0x8e851a89452492cb,0x1289492d1dc92c2e,0x56e072c0a4ca4ce4,0xce8524994ca59625,0x24434b4972488785,0x44a381cb02924122,0x92c8048a497aaa47,0xf74902d5c1208a58,0xa08e002b95c16a92,0x49658949249148e2,0x4bc0cb924b148e57,0x2c2e5a116954e385] := by decide +kernel
theorem a66 : Q 528 [0x128,0xeac2201a2ea00001,0x20d00da51ce80009,0x6802aa091480281,0x69c41a11000001a3,0x1b6844223d088441,0xb8d840000350000c,0x80cb1a0d49949949,0x2ccc2924964ceb52,0x4968ee490a2e5817,0x7204d376db69a02f,0x48723b6d01966813,0xc8c24bd9556690e4,0x619dc16690e445a7,0x14ca65125a4522b1,0x48ac523a146a2514,0x924b2c4a2524b477,0x2252c2e56e072cc8,0x292652c42452cb24,0x9209159252780914,0x9b748f3f82411c00,0x1411411502ce1610,0xa208a1b04104558,0x288aa470602e800,0x9a0e18026e000002,0x2110064466004422,0x892c002540003008,0x844120dd08440cb0] := by decide +kernel
theorem a67 : Q 536 [0x415411411416,0x45d4114062822829,0xd7951ee29209b2d2,0xc504555555511ab6,0x8aa8a28b08b6caf3,0x145161169169a514,0x514514694611afa2,0x8a28a249b4b09a28,0xa36db0a24d30eb0d,0x208208301009a150,0x18a08b013a78a08a,0x314116029cf045a,0x45040601009a0800,0x2211068340000055,0x2e0223508834520d,0x4260d148d4520d1,0x4834141383400010,0x20100822822822,0x82e8b2826cb4b175,0x55018a08a0a73e5,0x39b8a08aaaaaabea,0xb68aa8a28b28b4cb,0x4b145165169169a4,0xd36d369369365547,0x9b6eb49b49b4b413,0x9b4db6dbeeb4d32d,0x32d2082282282282,0xe8b2834caf317504,0x5018a08a0a71e547,0x78b4826cb4b14155,0x555557d56d155145,0x145165169169a4d3,0x6da69369365543bb,0x4eb49b49b4bc4db6,0xdb6df75a69969969] := by decide +kernel
theorem a68 : Q 544 [0x1b6db4d19d21c8ed,0xb7301966813c8ec2,0x38acd21c8c24b82c,0xb91860b211690415,0x4114114164597514,0x62822829e79521e,0x29209b2abbc50455,0x5555511abe8aa8a2,0x8b08b2caae714594,0x5845a45a69041041,0x95600a2080dc053b,0xe20268b05018b015,0x7f8b0157b8149809,0xd5e0380380268c00,0x415411411502c82,0x2ac01442a0c05dc0,0x1341070c01370013,0x29944969148a05a4,0x562ad06546a49240,0xacc921b44a4968ee,0x6512961732adc0e6,0x51b9905d901b21d5,0xd046436034060100,0x84a4803792aa0326,0x6741182a83019010,0xde8238ac924763a6,0xabbe287e1a2fb2d0,0x6586832c36406030,0x180bb6b6e722aa0c,0x63a086e08c11451,0x4194594104174174,0x1741763b1d755cf0,0xd868becb41961a0c,0xb0d90180c0602edb,0x46f9c82a83018e82,0x3b82314514506516,0x504105d05d05d05d] := by decide +kernel
theorem a69 : Q 552 [0x4924855,0xb1252492291c4978,0x1972496291cae585,0xd0aa7422d2a9c70a,0x994ca24b48a4502d,0x22b14c832a352492,0xcb32486d12925a3b,0x9944a585ccab7039,0x946e641753299449,0x69948a05a4562826,0x8eac1951a9249659,0x9252689492d1dcca,0x252c2e655b81ccf3,0x7e746e641752492c,0xb1292492291c4978,0x1972496291cae585,0xd0aa7422d2a9c70a,0x8a28a28a24a308d7,0xd145145124da584d,0x1451b6d851269871,0x869492496291c497,0x96252496065c9258,0xa472b96174291d08,0xb4a451c2a28a28a2,0x8928c2a9f4514514,0x4936970a28a36db0,0xa24d309dbd18694c,0xa452493281599252,0x29140b48832a3733,0xa4904f477248178,0x5ccac0bb994ce641] := by decide +kernel
theorem a70 : Q 560 [0x451451451251846,0xbe8a28a28926d2c2,0x68a28936c28934c2,0x8c34a4910d629105,0x92d2cb129205a580,0x7ee4902f2bee11a2,0x5628168eaf08d535,0x128e572caa28a28a,0x28928c2ab7451451,0x44935e70a28a24da,0x23449a6147da5249,0x221a65220b9de589,0x49240b48a4417abc,0x3f72481795cb2be,0xe11a4708d525228e,0x5514514514492795,0x5784d145144925e6,0x1345144d279449b4,0x468fa68442200440,0x64490884422111,0x2847230800005340,0x32211032c08088,0x8808808e4610004,0x4001128044002948,0x44044a202481db6,0xda68ce90e476da03,0xecd02791da2b9109,0xc16690e460b21169] := by decide +kernel
theorem a71 : Q 568 [0x88440,0x3400000557e0220d,0x3696111a8441a0c2,0xd00006835620016,0x8040008041a92491,0x4954b24926524424,0x52c960da40244542,0xe09009e000492652,0x5560d92902d22910,0x592d2c03f7248179,0x5f7428958a05b2b0,0x7c2354d44a395cb5,0xcaa6532892d22914,0xb48ac5220ca8d49,0x24b2cc921b44a496,0x8ee6512961732adc,0xe651b9905d4ca65,0x125a65228169158a,0x441f51a924965992,0x692e89492d25cca2,0x52c2e21ab7039946,0xe9411da09a0984d6,0xe9148a09a4502d2,0x33d44a4925960993,0x3ef48a496d2e09a4,0x52db04d2385c4356,0xe9608d2493296592,0x492652452cb24024,0x4542e09047001249,0x94b2c4a481691488,0x2c969601fb9240bc,0xafba144ac502d19d,0xe11aa6a251cae595] := by decide +kernel
theorem a72 : Q 576 [0x4510880322a7,0xf011088451258002,0x57d001100f4fa101,0x1088118374211032,0xc0000008d22d3a80,0x6d29570483695,0x87a00000463d1400,0x9148a28b0816114,0x9249249aa3f4a7b2,0x4b309c1c9275d592,0x45649bff5d592456,0x3305ea0bf4dee994,0xca24b48a4502d22b,0x148832a352492cb3,0x2486d12925a3b994,0x4a585ccab7039946,0xe6417504d04d1d5a,0x9a45228268ead02,0xd2315fe8949209a5,0x9609921b48a496d8,0x26914b6503e09f33,0xff48e5704d5b8270,0x47203643aba06880,0xd018044055ee1290,0x6f291d4aa9333a0,0x8e4808ef0b159248,0x2345145145125184,0x6be8a28a28926a7f,0xc268a2893ac28934,0xc28c34a28a28ead1,0x449479563a28a28a,0x2493ca28a24929f7,0x9ddbd1275e51e4d] := by decide +kernel
theorem a73 : Q 584 [0x168,0xa40a4005d9400881,0xd8005a81168b4000,0x502c22ca2db45165,0x42c8ec82c0672683,0xd05dc6406030180,0xb3686e120aa0c063,0xa0b34b0e7208a28a,0x290c594104165d05,0xd05904ddb6556c06,0x270db90285887368,0x7778cb8b1781b54b,0x7117023e90440482,0x2902d04505424926,0x52c1b0924c8a8215,0x66425a2cc856a085,0x492c1b01208a40b4,0x114950924c8a8215,0x66425a2cc856a085,0x48241209048246a,0x2dccc24b00002d41,0x308ad08002098460,0x24041308cc8862d4,0x2c20008a21108a24,0xb0880329fc008844,0x22892c002d400440,0xb742022110483742,0x11030c313a1c33c4,0xe19e866ba1c893b6,0xd01966813c8c24bd,0xa2b348723092e0b3,0x4872305908b4c24b] := by decide +kernel
theorem a74 : Q 592 [0x2094d514,0x5051141141165058,0xab4f141445045045,0xb411555938aa8aac,0xaada08a2ca2cb28a,0x28b28a2ca2858f9e,0x7e73f39f9cfce7d6,0x9f45f0a7e0466011,0x7030805502c14115,0x55a380cf2ead8d5b,0x1ab635516a851f6d,0xed95d34c06270d8,0x66050b10e6d0f1f1,0x97167f036a96e22e,0x4ff6876e60334db,0x72a83333341669a1,0x828a2c82b65acdd6,0x5e2b0dfa5b15a2c5,0x61375550082163e2,0x8a28a28aa9e1e73f,0x39f5673eace7d559,0x3ab45f5425e28ba7,0x2b1f0a931500aaac,0x54efe3e70186c061,0xb01a4c069301a2c0,0x612749949258a071,0x489652492cb32894,0x92d1dcca252145cc,0xab702ee651b9905d] := by decide +kernel
theorem a75 : Q 600 [0x92e7d24a54,0x951710d24902d2c0,0x3c9205e54a7ee058,0x8d2ca8efda43ec44,0x6fb4aab92beea082,0xb975451650651411,0x41165045018b2823,0xb141141141155f4a,0x6aaaafba8a530476,0x2ba438b2823b1612,0x9cac594514a6294c,0xa628a2b5c7ae1d6f,0xf2caecaecb47774a,0x6b7729ba531d94dd,0x29fab6f29fbeccde,0x72cbf397e7f39650,0x28b10a08a0069565,0x4550a8a05042018,0xaa80d0a2e6458230,0x4514516514514502,0x8045041041156be2,0x9e9d59cf8b0b156c,0xe2d17c50ab8562a3,0xb4111555af854502,0xc4282286d2a2aaaa,0x145cc8b06608a28a,0x294c514514016844,0x5a0000529ad5c221,0x68e00005a8061116,0xab08b4016daa8b40,0x5554ac85386c1413,0x4180c3411de32020,0x830180b3686e120a,0xa0c064a0b36b0e08,0xc114514564594104,0x166549823b05904d] := by decide +kernel
theorem a76 : Q 608 [0x482b1410603,0x1613830180c7411,0x581e08a082e820bb,0x29eff47a35f7af1e,0x52dca8b9586f0574,0x51585ec270603010,0x55555603aaa9edc8,0xae0360f80db6035f,0x380cb6038980d6ee,0x28ac17145608a0ba,0x2822b03c154560aa,0xab01d55455451651,0x451453d790fe73f3,0x9ff673feaf7fda2f,0xfab6f5555ffaabf7,0x165545545557de2a,0xbe8b3301ea035f38,0xc50180d50180ca6,0x399abaabefabdf5,0x7557d555f5529fa1,0xb57d55554a6afaaf,0xbecced5ebaf3eda6,0xda6d5e3d3eaeff5a,0x75d6dd416bb7b6d7,0x982d75fedb682fdf,0x686eba734d9dfdb4,0xd26d26c2cd34d26d,0x26e2cd36db682c17,0x4d38e3882d869249,0xa0ad60f08949049,0x24b02b3211281057,0x1e81a14056401092,0x490a0eaeba252492,0x141c0b44a4b9f4b2,0xab9729ae1f33acef,0xd12914f0a5329e29,0x94c517328d14a653] := by decide +kernel
theorem a77 : Q 616 [0x1,0x205a492428388623,0x4924b03992436894,0x886965659586f99b,0x586894887859710c,0x6785cc8cd268d165,0xb53299497a962819,0x522594924b2cca25,0x24b47732894b0b99,0x56e07328dcc82ea4,0x92045828cd2cc6fc,0x7e7c5bd63d567542,0xbf973e0c041808a0,0x8320cc1981041158,0xce29f7d562f8b631,0x4b62cedc55cb80c5,0xf168940005a15145,0xa350000100c6a35b,0x5e62d1a836d1aaa2,0xbb40d502d51d80aa,0xaa82fd5450603202,0xec92022830180c16,0x2c5704fae0b6d55,0xeb825b06260ae3c5,0x4180c0457150418,0xc0457011582e08a,0x822b041627b11ca,0x67cf5ffaf3ca65b2,0x9c4ca6b87555062b,0x51585e0c15d1411,0x4594114594505d14,0x554f8edb6daabf75,0x587ea96d589aab7f] := by decide +kernel
theorem a78 : Q 624 [0x9329248a41344,0x159909a492596649,0xda2524b497336d0,0xd1296173289c0e67,0x94682ea35205a492,0x29622ac4309a4994,0x8a64bacb129221a5,0x95975a85165cc84f,0xb9919a4d0b2a000,0x20001200800016e,0x4040a8cb27d93ffb,0x2bb2196d945ba06f,0x323c0000001042,0x47f753ef4bb53ef4,0xc9753ef140ce0000,0x323c10001224c,0x8747ef53ef4bb53e,0xf493040be36c961b,0xd80b812b3286145,0x62be599cb022e596,0x428bb33b583c6c36,0x2e04acce4b06f0a,0x2b13f2cce581172c,0xb2145d99dabae000,0x914e29b1fc06,0x37800319ed623824,0x336d0d602d16db00,0x916cc954438c77] := by decide +kernel
theorem a79 : Q 632 [0x10d82b9056d2f,0x80c05a4f011dc01e,0xb0d04774b0e6a0d3,0x760b47e030760c1,0xd82ee2080c06bb70,0x180c074d70410411,0xd8269a9345d343d2,0x49a0e951710d33fd,0x2492c03d8ad5240b,0x5aebd2a3b05a4aa,0xbb15aaa0b05ad416,0xf355567baacef14d,0x545545559ce2aa2c,0xfdc0668a680c5018,0xd50180c074d7569,0x5476afb6bcd51daa,0xafaafaafaa8ec16a,0xaaaaaafbe820caa8,0x22b37c1158a08acd,0x704506d1e2822d23,0xb6183a8a08a08a08,0xed5d411d8aaabeaa,0xaaa2d2294c514a62,0xc388a5329820caa8,0x22822b33c1158acc,0x704d14a609a28228,0x22d208ec5a41345c,0x41345555d416cbf0,0x476aeaafaa82d5f4,0x5a45298b48a53171,0x14a669b4bb4da4da,0x596e694cda4da4da,0x4dc4da6db5e73b65,0x79a0bf69a7129800,0x120008c0012000b3,0xa000b0081519403b,0x2bb6594f896d945c,0xa077002211088011,0x16a0b088440000b,0x52168b7230d0c221,0x1445a30440c81695] := by decide +kernel
theorem a80 : Q 640 [0x290,0x1a68a40a08000a4,0x1b4b0c0408029168,0xb42540428a452b11,0x5d6cfda3c5a69068,0x345a2906d2c30682,0x5302b00d001a6834,0x305600002805229,0x8500d4c8209a681,0x4800036914100014,0x834520da58681005,0xa2d168b52a29148a,0x4534b0d0a2c2cc71,0x616cbaecd35b1f6d,0x349ad6769bd34d26,0xd26b61f1693d36da,0xbc7b5a0ece7a696b,0xfe2cd76bbaedade0,0xd068b45229068253,0x82b00d00006d20c1,0x580000a002908501,0x209a6820caa8228,0x22b59c106bfe5314,0x11411411411d8b88,0x2694d862aaafaaaa,0xa8a4357d14514517,0x114a6294ca6294ca,0x6c386c158ad5f6ab,0xb53e1a0d30560b4d,0xe96a3c15ca5bc69f,0x8b4b780c1582d378,0x2b06bfe530603018,0xc0451577e28a2cf,0xdc104106d1e09a68,0x1480290680290282,0x29345a0040b47c01,0xa840314834520d58,0x82e8ee5602145a69] := by decide +kernel
theorem a81 : Q 648 [0x2aab83d5703,0x94dbfe2d2ab7dc55,0x4555bde2aa2ccc06,0x694d862d20314060,0x354060301ccd5a55,0xf552982d5555f7d5,0xefaaa94d5f555555,0x55f7d90571bcf2d5,0x6030660b77e03267,0xd9a83011dc06030,0x46aeaafa0bb882aa,0xbeaaaaa0820ba08e,0xc11d8ee415c6ebc3,0x5580c05b9f011dce,0x61b0d06030180bb3,0x957557d06983b047,0x6536182aabe82db8,0xf1529abe82082e82,0x3b069a0000d00ca5,0xb80000a0a4522906,0x8a41ab18dbf005a1,0x2a0204134d1a8a45,0x20d06d2c30682538,0x2b069a0000d00c14,0x8d4520d148356305,0x6005eb84a808104d,0x35b6f6d26d2daf36,0x5775d693696c79b2,0xb4fe9d755e7ead17,0x67bd34e32cb4ba58,0x1a8a69005a151696,0xe0522906dac30004,0xd2f02d168b5343d5,0x148b6d798b6d5e38,0xb510d595b4f3f701,0x2aadb68345229148,0xa69798a41298340d,0x4534802900c00001,0x4005210a0204134d] := by decide +kernel
theorem a82 : Q 656 [0x35406e7f1,0x64555155998717c0,0x62a3b16661555bee,0xa8b62a3b0aaaaaa2,0xab40f5415608d555,0x7df050476aab3315,0x5555941041981060,0x41808ec18150082,0x29808ec155515504,0x1041041741068fe0,0x82e820831030020c,0x6023b0605402aaa,0xaaa2aa08208208ec,0x104104360833391c,0xef1cdf1cceac0603,0xa393386c71383018,0xc72f82ec99aae17,0x55bde0d31bbe0aaa,0xafbd556bceae8c10,0x5cae0ba0d79c199b,0x93e67248e478ab8f,0xe03202e379249056,0xac92023b92614506,0xa28b249cc3456c3,0x82b9056e2f80c05c,0x4f011dc01eb29069,0x9a822bc418094e03,0x115c1d820301af9,0xc060301b6c104104,0x7609a6820820c041,0x801a419050603330,0x30453011d804062,0x80c180c041764118,0x20820ba0387c0168,0x9400e170a8a00a46,0xa00080606a351aa0,0x5aa53148d46b6bcc,0x6aa94fd015555d75] := by decide +kernel
theorem a83 : Q 664 [0xa28ba72e,0xdf76be579541c0aa,0xaaaab01d0de54701,0xbb3c06db01b6c06d,0xb01c4c061cfdb655,0x6db6dcedb7208b16,0x21e9ce16219e36e3,0xb1e379d585c89c0e,0x3edb2db6c08ba0ba,0x217e68e579e377d5,0xe1c9dbc75fc923ad,0xe49a4cc49843641d,0x830180c80bba4cc2,0xa22a0ab249cc15c7,0x5580c04570115c86,0x3abe3a0380c05cef,0x115cb1aae1f55c1,0xe0d30560aaaaffd5,0x56fbead8c1041741,0x15822b15d65e491d,0x1c9202ee92483b9,0x955418aaa0e82380,0xb8de693355556490,0x371d6f1d5eab9fe0,0x31d05cdf1d065933,0x86c35d4ee9f06030,0x180c99ab6abe834c,0x74b8edd1e0b9be96,0xa3c1dc99ba1c1555,0x5fbaaaaa08208208,0x6dbaf0d82b175948,0x34cb411594e47458,0xc05ccf0115c1583,0x180c060228b28a2,0x8b28208208ac134d] := by decide +kernel
theorem a84 : Q 672 [0x7020e045041041,0x98104578579b8a89,0xf55c3e2c2c57938b,0x8b143ee083a60450,0x4104198105dc08a8,0x971746ab85c52d8a,0xf1f1676e2bcbc105,0xe4ea8a2822822bc7,0xc11650681e280c50,0x45045045741118aa,0xfa5355557dd4514a,0x6294c5298a53298a,0x28ae8a3b16514765,0x395e046781145c0c,0x381555828a08a2b0,0x5d578b80d11ead8d,0x5707ab635626a87b,0xf6d0ed95d368eefd,0xb6e76d86608b1621,0xe9ce16221e36e3c3,0xe381d585c89c0f3e,0xd0edcc0669b6e550,0x66663bbf0a0cd051,0x6516415b6de0eeff,0x15b7ffd858ae262b,0xefaaaec08a0e76f,0x8a28a28a28ac0f55,0xff4c7a63ab4c755,0xbeeabbdd5ab3aa1d,0x7572aeefc08b81e7,0x3b5c5828a08a2b03,0xc5550efa3d1aba35,0x5bdeae8d545aaee7] := by decide +kernel
theorem a85 : Q 680 [0x6dcec0e9,0xb69a69b904598104,0x1741751deedf3dca,0xed7f94b6ea2dd7e3,0xc8ec82c0602eca1b,0x90180c05d9cbafcf,0x5db747391550603,0x33a66608a2ca2ca2,0xca2ca0ba0baebf1c,0x175dd182ef3cbefd,0xf6efaf95d7797436,0xfa785eceebaef2eb,0xe7f9797bb9dd75fb,0xe5e66f8f76594372,0xbaf87764763b0580,0xc05dc64e5d90180c,0x602ece45541808e,0xe08c114594504762,0xca0820ba0ba0bae8,0x6f6d9eefb6da2ab1,0xf6617c46fc7afc6,0xdc7bfb6e17227040,0xe0bddf03b3b7f261,0x3a35deaedb717c2d,0xedf130ffedced81d,0x36d33b5f309f4467,0xc7a7cd1c713e8cb7,0x1171ecf20ae3d7e3,0xd5e03017a7c05d8f,0x471dbcfe1a3b80c0,0x4a70190463b0180d,0xd9e0c1dce4d04060,0x360f80c11d80e504,0x105d047608ec772b] := by decide +kernel
theorem a86 : Q 688 [0x120ae40,0x3dd8ac0602fdf926,0x63b90180c0602ec1,0x1aaafa0c1dc118ec,0x1555f550476aca08,0x20ba08ec11d8ee56,0xf77574576576cac2,0xaab95cae655cdb6d,0x80dcfe0380380e16,0x37ff80e26031138,0x2094d57ff8a282ed,0xa2822ca08b282c57,0xb78a0ba2822822bb,0x6b6c1e4555dee2aa,0xacced99822314594,0x594594596514515d,0x95b628ec59451dcb,0x2b91d90580c05d9c,0x9a0bb8c80c0602ec,0xe4176d6dce455418,0xcce9998228b28b2,0x8b28b282e82e82eb,0xadb05d05d776074d,0xb03a6e4156680822,0xb064e5d7fbba90f7,0x3bb63ca65b7516eb,0xeff6d95db6dce045,0x8b3fbc5d120f3471,0xcdf1fcea96e22e3e,0xdf6074db6c0e0747,0xefc47fcd1c7338a5,0xb98b8fafdb9d81d3,0x6c0e9811668082e8,0x3272ea3ddd7ebb97,0xdb0f296dd45bafcf] := by decide +kernel
theorem a87 : Q 696 [0x36d95db6c08b1683,0x7e9ce1624de41fe3,0xa9e415d585c89c12,0x7ee773b03a69ced8,0x1d34e7022cd0105d,0x647525eec1dc76e,0x9f9616ec4dd123a4,0x92552492837a1455,0x9fde85c927d71fd1,0x3ce97d04f5617847,0xe9419d24b11567f7,0xa49221e592428b88,0x68514594549fa47c,0x4771f11c4c46e8ff,0x6162311bedcec0e9,0xb69a69b90459a020,0xba0c9cba7377746e,0x376a3ca5b7516ec1,0x7e490072480bb249,0x5781b7a03335550,0x74827c05fcf15555,0x91b72481b9047903,0xf9202e6ab00780c3,0x417f3c3411de323d,0xfc180c0602ec0ddb,0x7395550603338178,0x2aaac3f555955f41,0x417604edb04760b,0xa08ee03f2bdb6c0a,0xd8ec0c807c48bca4,0xbc80b8b0b913822f] := by decide +kernel
theorem a88 : Q 704 [0x120ae391e0ad58,0xc05c6f011dc99c3,0x60ec180c0602ec11,0xabaabe834c1d82aa,0xbeaaa94d5f410417,0x411d823b1dcae52e,0xc764160301764e5d,0x82b83b06594832c7,0x41b63b39a4501830,0x11dc118228ac5714,0x11d8b282082e82e8,0x2e82ebb2b576141c,0xe04507030820833,0x208af0b0a7152be,0xab6dc5858b0b7162,0x62899f6074db03a6,0x9ce0459a0208ac19,0x1d84fba95715b6bc,0xa65b7516ec2be0ee,0xac5853ca41963a0,0xbb6c27e3b20b0180,0xbb272eb6c5541808,0xae0cc11456278a08,0xac52982082e82e82,0xe82ebb3c78438aed,0xa6da6d7fbd2eb6e1,0x2ef3778bca3b298e,0xedb6d623da53b6db,0x6594872c23f6db6d,0xccd965636e36e3ad,0xe411c070b913825f,0xdb6576c08b16833e,0x9ce56421e251e3ab,0xe40fc070b9138257] := by decide +kernel
theorem a89 : Q 712 [0x4106206,0x4180c04760c0a8,0x4114c05c6e08a60,0x23b8155555455410,0x410411d820820820,0x9b2449e447e1aac0,0x6030986c34180c06,0x445c184834ab0cf0,0x6990bf04da6443e7,0x2682aab6aaaaa083,0x10704104d3649077,0x21b1587fc064061e,0xf24920ad59240599,0x1004506006682a15,0x4021b05720ae1df0,0x1809b011dc075948,0x34cd4136983b059c,0x61a0c04a70180b30,0x76080c07a80c0603,0x498208208ec134d0,0x41041808200320a8,0x268018229808ec0,0x2003004030603102,0xcc823408004a00a4,0x4a00a40a080291a8,0x20401a84a94c52,0x3514d23514765300,0x5145a69555873ab0,0xdf169561ae2aa2ab,0xcf155166603345a,0x406280c06a80c060,0x3d55a55f55b6961a,0xbeaa0b05aa6aaaab,0x6faf355505abeaaa,0xaaaab6db20ae431e,0x5aac060cc185fc06,0x130d9a83011dc060,0x30907557d04da60e,0xc16718682aabaaaa,0xaa0820b208ec134d] := by decide +kernel
theorem a90 : Q 720 [0x2,0x4923a039240457a4,0x83b926907720ed55,0x41d0470187bcd090,0x550640668aaaac92,0x49249a4924caaa0c,0x5506406690aaaab,0x2492192490424440,0x43641d830180c40b,0x2212151009804aa8,0x415c75580c04570,0x115c260ae3a0380c,0x624f0115c241955,0x873834c15826d305,0x73934155562faaa9,0xd5b182082c822b0,0x4d36415ab0180c47,0xe030986c34771370,0x6030180c241a55f4,0x1a608c7712f04da6,0xee08c760aaadaaa,0xaa8208208269b0d8,0x2b17594834cb4136,0x961c15822b29c364,0x74580c04d808ae0a,0xc180c06030114594,0x5145941041045609,0xa680d51645550acc,0xc43be03151da0155,0x61ae08a62a3b0a80,0xa82150aa5436a82a,0xc11856d881655566,0x6950010419810400,0x41808ed00a804114,0xc0476003002a84aa,0x410502c820d1fc0] := by decide +kernel
theorem a91 : Q 728 [0x22ee34d96,0x3f944db86c370ef2,0xdc5bd1628f488692,0x490ab10d12924965,0x9944a40b05a59529,0xe67544a40bc294f0,0x2c4785cca345951b,0xb0145d82aa8c48b0,0x593914510519ab16,0x701a63d5b1ab0e75,0x6c6ac4d5143ec369,0x14fdb7236c330458,0xb10f4e7489878db9,0x15f90df561722704,0xfeaec05c05028b05,0x145160b0aa97fa63,0xd31d52dab0d7562a,0xead59d513bab8453,0xf017602e160b2722,0x8b05845552efa3d1,0xaba35619eae8d59d,0xbab147c12db6e46d,0xb982c5887a6912df,0x127267218eac2e44,0xe09bf6c16c36da0b,0xa6d344b3cafbcaf3,0xc85fabc397b7913f] := by decide +kernel
theorem a92 : Q 736 [0x1b0db45,0x66d303a477e279e4,0x49e58c065b88b91a,0x7180006db9d058b4,0x75f4c0e89df8cb91,0x1f81b54b7117233f,0x86c3682cda60744e,0xbc8e7c88bcae7aa5,0xb88b91bfdb6db604,0x5985d139f347221f,0x238ea96e22e46df6,0xdb6da0b3698589c7,0x94ef9107946f54b7,0x117235f249016649,0x348dfc01bd016415,0x419017748dbc0437,0xa42aaaaab248d7c9,0x5f79b469f627467f,0x72ae9a08d9d89d0e,0xe669a465f2aacd21,0x663aac51e3ba27f2,0x18c7caf431556556,0x461e6db45df61b0d,0x155887a26fe06e06,0xe45fd265b88b8297] := by decide +kernel
theorem a93 : Q 744 [0x248,0xbe489e48ff9aac7b,0xe030d061a08ef192,0x2fe0c0603016643e,0x1b8482a830192170,0x59907ce415555552,0x1abe82082cc81d26,0x8ec1641376e7607,0x4d39db4d34e7022c,0xd0105d064753feed,0xc9c771379616ec4d,0xd15fa58a49222ad1,0xd749248e592585c1,0x3428a2c22a81d3ee,0x23bff88e2623897f,0xb0b118adf6db02b6,0x3a47de27be525e47,0xfc52dc45c157c82b,0x91f7762b0180bb20,0xccd90180c0602ec1,0x1aaafa0c1d82ec11,0x8ec1555f550476ac,0xa0820ba08ec17411,0xdbb2b562efa2aaed,0x95855d9557657638,0x36cb01c7bc061b01,0x96c071e701a2c062,0xa701aa038f3a5450,0x1555242c5bc401bc,0x955564e9555599e4,0x48aaab1571551458,0xa8ef0a235455628a,0xa4e2b05864924c22,0x9249a00de1550640,0x5905506405d808ef,0x4855555564912724] := by decide +kernel
theorem a94 : Q 752 [0x6c313b4db2,0xd197037245f03603,0x2dc45c177ed95d86,0xdc8142d24f9b4937,0xc51bc913cb180cb7,0x11705cfb6caed86d,0xc8142d2579b4513c,0x933c923cae7aa5b8,0x8b82dfdb6576db6e,0x7022c58873450fc6,0xdc92fc91faa5b88b,0x82d74924aa49495d,0x2488628b92ca17d4,0xefc8bd237d46f54b,0x7859e9493d24b115,0x6492443cb2485172,0xc2e443145517a83c,0x474ef11a2c4746ff,0x4b623163edb2bb6d,0xb6e41162c43d39c2,0xc41bc6dc723c90ba,0xb0b913816792401c,0x90115c9248f200de,0x9248fd5541d246e0,0xc9010de555912724] := by decide +kernel
theorem a95 : Q 760 [0x3803,0x947c1550155249fc,0x20880550554a90d5,0x9c820aaac51d2a43,0x5554aabea5486aa4,0x2c7c24a4f,0x41b41b45b528748b,0x17f82de4002a9552,0x386c369349a2c5ef,0x27f924c045248104,0x402a83102ce9cc07,0x489fa059c9550271,0x249948a492071489,0x452492cb3289492d,0x1dcca252c2e655b8,0x1cca37320ba24de1,0x903b02b00011df11,0x963b00b0b471881d,0x830c1d82988b3894,0xec5b6a29c1d8018,0xce0100020a047786,0xc36d059b4c0e874f,0x8cb90f781b54b711,0x724ef2480d901a03,0x1045249006f2aa83,0x202c82a83203011d,0xe90aaaab224e4921] := by decide +kernel
theorem a96 : Q 768 [0x4994924b225,0x2496281353289a52,0x4b4772252145cb02,0xee409a6820c00140,0xc0822010602ea1ac,0x4283019254e81664,0x8502c8296036dced,0xa68a578cb93f7929,0xf14b7117254f20ae,0x416030194fc05d84,0xc80c06030166120a,0xa2b06026c1d82ceb,0x39045175145058b2,0x82082c823b04d342,0x2110110880005a82,0xc22111685a3e8422,0x11440022ce826800,0xc6f1822064806932,0x9328a48a40ca5d66,0x426932925966490d,0xa2524b48afe66144,0xa595cca270399e52,0x68d05d46a40b4914,0xb14955886134914a,0x50e965894910f2ab,0x27d884d2cac55f62,0x337dacae19a569fe,0xa41260348448a7e8,0x2c05960ca5c10d80,0xcb60a2c11838328f] := by decide +kernel
theorem a97 : Q 776 [0x4900924824725990,0x89092cc840a06840,0xa4b04c0200000001,0x229ccc200005a090,0xcdb4398000121180,0x168466428ce10e1,0x4ca6524920714896,0x52492c99ccda8949,0x2d1dcca252c2e655,0xb81cca37320ba932,0x8a452490291cc84d,0x24920566490da252,0x4b47732894b0b995,0x6e07328dcc826a48,0x492482452592611,0x212cb3a10281a102,0x92c1300c00900900,0x212c8048004259,0x6884ba1b0000,0x8dc0020a09c48869,0x2490ab10d129248a,0x5acb32894816960,0x194f33ab0d12902f,0xa53cc84f0b99468,0xb2a3524904926500,0x24902c5410ab321,0x2423162cc8493400] := by decide +kernel
theorem a98 : Q 784 [0x1,0x90452492d88492,0x95f8a85210a92585,0x5990895990284ca6,0x524ca48148965249,0x158acb321344a496,0x8ee6512961732adc,0xe651b9905d00000,0x1200009040200456,0x4adf4cb4bb45b52b,0xf48b141de9328a49,0x22902b32134924b2,0xcc921b44a4968ee6,0x51296173289c0e65,0x1b99468088088000,0x19109808808808e4,0x426000064490d800,0x75528041340a402,0x4a56e924124b6212,0x494a2a1484992e92,0x218a90ab3230ab32,0x11a2800000000000,0x80c8f04040a957a0,0xda5da2da95ba458a,0xe74ca65252af4b1,0x40ca912ca4cac524,0xce4ce66144a4904f,0x47732894990f85cc,0xab702ee651b9905d] := by decide +kernel
theorem a99 : Q 792 [0x4804,0x800425da0b804800,0x109640000548000,0x46e0010504e24924,0xb2b328949248167,0x14896524b4773289,0x4851732adc0e651a,0xbaca4ca49248965,0x2492c99c89492d1d,0xc89485172c0bb902,0xeb34174932932920,0x59c52492cb2492d1,0xdc92145cb0390269,0xa932924902ce2893,0x52492c435912925a,0x644a42ccb0392490,0x920914b25990894,0x82599094a1d45bd6,0x6425a7a4b04c24c4,0x8ec90088180c0442,0x502c884c80840b22,0x4ff34e502ce40350,0x271249248a652152,0x371492299c686960,0x65c92cae44a45338,0x9045689470bb1585] := by decide +kernel
theorem a100 : Q 800 [0x90580c044260,0x23b92011041102cd,0x3940b390aa04e249,0x24924c8baacb1492,0x499c5f4fad592492,0xaae490b2ac85a614,0x6b20000014da2dd5,0x2e80001197b5f3e,0x826886c528100041,0x3168a0041321a4c5,0xa28a8864340ba082,0xa40e06005641340,0xc0a80440631f01b9,0x5055065af81e4104,0x1d81924ee0520000,0x1b48a6d14100000d,0x14a21b06a0400110,0xc5a9596780b1c666,0x2942ac7140bb18f8,0x2fc8ec82c0604dd0,0x5d94192030181307,0x921a4e04c180aa0c,0x8c3baf87079c6673,0x9060a28a33165045,0x741e790414994924,0x8166144b29249621,0xac89492d8cc89665,0x8e90a2e4cee41c82,0x219168445a294434,0xc8000029b512c800,0x14a400180192059] := by decide +kernel
theorem a101 : Q 808 [0x34d97fdb4d26d2,0x694e5ef4d349b49b,0x88ee9b6db417ed34,0xe253c4a6c3d81d34,0xdb03a69a0b34dc82,0x820c8ecbbdd573d,0x5feafe532dba8b74,0x61f23b20b0180c24,0xd05dc64160301848,0x2eda1b0550603237,0xeebf3c166961ce41,0x145145218b282082,0xcbb5cf05d0596649,0x2611492680378554,0x180e927780b20aa0,0xc0748dbc0437a42a,0xab224e4923b20b01,0x80ce4d05dc640603,0x19c82edadb9c8aa,0x830191b7760be086,0xe9618228a28b28b2,0x82082ebadb05d05d,0x7647641603019c9a,0xbb8c80c06033905,0xdb68df3905506032,0x35eebf1c11dd2c39,0xc8a28a28b28b2820,0x82eba9305d764160,0x3018482eda1b9058,0xc741849a0bb8820,0x30603234eebefc16,0x699dfce411451450,0x58a5304105976c60,0xba0b2cc9200c0114,0x923a10446919f40b,0x381541d25ce0e92d,0xf40b3a7295502712] := by decide +kernel
theorem a102 : Q 816 [0x8a28a28a36d,0x21365968a28a24ea,0xf309b28a36db0a36,0xdb0e243941041881,0x80180c04760c0a80,0x440638e08a6023b8,0x155455410411d820,0x820b208209bb6cae,0xc06270db90285887,0x3687578cb931781b,0x54b7117035f20ae0,0xee0ad580c06023b8,0x4c360ec180c0602c,0xc241d55f41a60ec1,0xa60ee72682aaaaaa,0x4357d04105904760,0xb209a0820c40c00c,0x6023b0605402203,0x1c75551550410476,0x82082e820821b02,0x900006d228200001,0xa2906d2c3408000b,0x45a95005229a5868,0x5588b08b0cc3d87b,0x3a69b6074d3022c,0xd3730104191d983b,0xaaef15cbfca65b75,0x16e8c5e415c92fc1,0x5ab0180c04770370,0xd83b06030180bb04,0x6aeaafa0d30760d3,0x760aaaaaa94d5f4,0x10417411d82e823b] := by decide +kernel
theorem a103 : Q 824 [0x11011011011c,0x88ce760220000644,0x900001120001d54a,0x104d02800022880,0x8dc4000221146860,0x5a90011088180190,0x245a89c596850884,0x42211168a7429900,0x2202288b42259000,0x440a52011030029c,0x99408000168a6d05,0xd9400008efdaff70,0x481ddb3074080002,0x45a2800122db65de,0x28a88628a439597b,0x1821914b10d68eb,0xa5886858aff8cb88,0xb81b54b7063f25cf,0x861b6dcec0e8af78,0xcb931f81b54b7117,0x25be0820a5015902,0xc83150602ee808ee,0x395045c0823b041,0x73208208ec00001,0x4da817400008e7da,0xfd7048d6d79a0400,0x122d14000916daf,0x314544314519cacb] := by decide +kernel
theorem a104 : Q 832 [0x49048a42,0xa59269009249048a,0x592cc844a0503420,0x5258260109248a42,0xac9325269248a290,0x2c55886134816960,0x194f33acefd12902,0xf0a53cc84f0b9911,0xd8d1a294d1a32da6,0x436c09d86411c2e1,0x4acb0bb6591d3959,0xab0a00049200009,0x356058048005a826,0x886c22b004816a09,0xb30120209b29308c,0xc886114a81a814d2,0x2dd6602900014,0xa21b06ac05a05a88,0x643586602c487331,0x6ac8862d4a8cc673,0x2748269249409f29,0x1252492ccac91492,0x9710f648a5b9d922,0x2eca5d847b6c13e4,0x5d0663b9b6d82734,0xe5949e09cdb0ce2b,0x2ce48733c139a0b2,0xce7998662cb99828,0x442211088b423a10,0x880114400112c800,0x14a400182206481] := by decide +kernel
theorem a105 : Q 840 [0x228a,0x28a28db484d965a2,0x8a2893abcc26ca28,0xdb6c28db6c3890c1,0x606a29a400320291,0x68d6d798002405a0,0x5a86685a2db5e62d,0x16ab4866b0124adb,0x599dfdb4db4db4c2,0xceb4ebadba82d9b6,0xdb6d0590edb41789,0xc86c30000300000,0x3000048560248109,0xccbc26b0709d5fc2,0x68b0596ca6117492,0x1249048a592cca4,0x82452c960d844a05,0x342052582601090,0x2d24914521562184,0xd24914b2c1b24369,0x10d2cacb99b58689,0x488785973213c2e6,0x46763468b2a35205,0xa49628a42ac4309a,0x4962965992692e89,0x488696565c43b586,0x910f0b2e218cf0b9,0x919d25d1a2caad48,0x1692496288ab10c2,0x69249639609933ef,0x48a4910f2b2e09da,0xf348a443c2e218cd,0x27859710c662caad] := by decide +kernel
theorem a106 : Q 848 [0x20aa08a08b682c,0x8a0b20bb28a03141,0x14904762823b9611,0xe2822aaacd3c1b55,0x5455452459451459,0x45148643905720ad,0x580c0663f011dc26,0x41d830180c059848,0x2a8301360ec164a7,0x3905557555505abe,0x82082c823b04d342,0x4920824822822932,0x9040249322a08559,0x909209e8124d0428,0x4904520924106d24,0x9915042acc84904f,0x409268214008a202,0x202d668e0221108a,0x343000b5201102dd,0x80884519978245a,0x8d99fa4c0c92a124,0x8049045045265208,0x492645410ab3212,0x413d022504024900,0x9208a41249322a08,0x559909209e8106d0,0x40008a200096a022,0x1108a33b000b5201,0x102dd080884519d8,0x245aa999bb2c0c92] := by decide +kernel
theorem a107 : Q 856 [0x9248a,0x2816855886134924,0x5215621a25221a59,0x585be64673bf44a4,0x43c2ad9f3213c2e6,0x51a294d1bb03a69b,0x6074d3022cd37301,0x4191d9c3bab0f15,0xce3ca65b7516e8c9,0xe416030184ba0bb6,0xc82c06030905d848,0x2a83018337615e0b,0x34cefe7208a28a28,0x2c52982082c82e82,0xcb2924ca453292a9,0x32c16902d229905d,0xd2c03853e4902f2,0xab5fd0a252299c4a,0xa3b44a395c0b5950,0xa45a2905d94,0x1ddb09f0481d,0xdb387141000048b4,0x5000b45a28a88628,0xcc519ca994686994,0xccdfe6ee9158a641,0x66d9b7a653299534,0x74cac5320ca99492,0xd1dcca252c2e656b,0x81cca37320bacd0d,0x99b3cd7d9c59966a,0xece20bc598477097,0x859c416c7f5abc20,0xb865871865002211,0x110005a82c22110,0x11000b52088445a2,0xd01102dc8c206495] := by decide +kernel
theorem a108 : R 864 1 (p [0x244349245215621,0xa2524914502d6599,0x9a25205a580653c,0xceac344a40bc294f,0x3213c2e651a2ca8d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26)))))) (A (A (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32)))) (A (A (s a33) (A (s a34) (s a35))) (A (A (s a36) (s a37)) (A (s a38) (s a39))))) (A (A (A (s a40) (A (s a41) (s a42))) (A (A (s a43) (s a44)) (A (s a45) (s a46)))) (A (A (s a47) (A (s a48) (s a49))) (A (A (s a50) (s a51)) (A (s a52) (s a53))))))) (A (A (A (A (A (s a54) (A (s a55) (s a56))) (A (s a57) (A (s a58) (s a59)))) (A (A (s a60) (A (s a61) (s a62))) (A (A (s a63) (s a64)) (A (s a65) (s a66))))) (A (A (A (s a67) (A (s a68) (s a69))) (A (A (s a70) (s a71)) (A (s a72) (s a73)))) (A (A (s a74) (A (s a75) (s a76))) (A (A (s a77) (s a78)) (A (s a79) (s a80)))))) (A (A (A (A (s a81) (A (s a82) (s a83))) (A (A (s a84) (s a85)) (A (s a86) (s a87)))) (A (A (s a88) (A (s a89) (s a90))) (A (A (s a91) (s a92)) (A (s a93) (s a94))))) (A (A (A (s a95) (A (s a96) (s a97))) (A (A (s a98) (s a99)) (A (s a100) (s a101)))) (A (A (s a102) (A (s a103) (s a104))) (A (A (s a105) (s a106)) (A (s a107) (s a108))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 865 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x22f43087841,0xf75e0ffa183dc1df,0x83073837ea75351d,0x4d477339d4dd76b7,0x5e0ed60d7b9d4ee7,0x73e79067f20c7e4d,0x6e31194c56ef2efa,0xdf9e4c7c98e171ba,0xe377977929c6f9bd,0xbaa3e6f67b4dbae3,0x3dded46e94ca7c8f,0x29bae9a6b0cd3753,0x6936905f9af394d3,0x4da4da4da546698f,0x1369d69369519a63,0xc6a6eeaeb51a0fdc,0x65c4e72c0f5d416f,0xadba82bed35ea0a7,0xb75b5e7ecbaaad56,0x6351827ed31aaed5,0x5825d568355ea63d,0x5d7aebaea0b7594f,0xd8dfb83d5d6a341f,0xb1b41fa53047821d,0x7efa07f97d97d95,0xc673940ee8341a0d,0x68341b8e5719cd0,0x66341a0d068371da,0xca7c8f719cd0606f,0x41a0fd8dc6fdf5c6,0x7341c6ca606702fa,0x6fdf40af2bcfd97d,0x97d964604f9198e5,0x31c8e591b4e472a6,0xcc7c8f02394ef723,0x4d80fe469b4dbaca,0x7ea8fdc1fbec6fd8,0xdc6fdf596686cb3e,0xb38b203795984e6c,0x80bd967167139b30,0xb309cd931e283c59,0x86e6ec27364c78a0,0xfdf6139a0dd67301,0x3ca7339bae807cf6,0x3bf659402ee9ae57,0x6574567b94f72a8f,0x80e00f74c72bb2ba,0xd34db4d4783003bb,0x7b94f6d3a9bbec6c,0x578397df7d94e673] := by decide +kernel
theorem a1 : Q 8 [0x121af24,0xd64926b2490d3926,0x92e92498c9319a19,0xf24c6c9cc9319249,0xa49a6351b249aab3,0x496547c9aab41b4d,0x97596432ecb218f6,0x7166566139b21876,0x59c5078dcd974c75,0x3c5078b30d4dd84e,0x6c98f141b8e4709c,0xd06eb86584e78a8c,0x90bf926b24935924,0xca49a4bbbf724931,0x98c2ee498d571b24,0xc6698d4616f24c64,0x92ab24d25d31d4cd,0x559a4b2a3e4d55cb,0x2b2e9a6b0cd37536,0x9519af3a4d699a69,0xb49b4a8cd31d26e2,0x6eac361d26e3733d,0xd3aa0e474a8cd31e,0x2733de0f169eba85,0x9f50afda6bd6d79e,0xa157b75b53614f55,0x98ed31eaab0a3aae,0xd55aad06abd547ab,0xad0613f4ddef561b,0xf5d4176b4debaa0,0xd3603f41a6cd3586,0x69ba9b49b4a8cd35,0xca69a6d26d26d2a3,0x34c789b4ea698d47,0x8d4dda75a547abad,0x723c65c4e72c0c9,0x24d6484dc9359249,0xaf524d26767b2493,0x19263249319a49a6,0x325924d51eaeb64e,0x6e3bd9ba9a6351b2,0x73719baa0d36c9ed,0x96686c9cd909782d,0x9c5969b309cd9093,0xb2a364e78b38b30b,0x309cd931e37305da,0xf1a9b2733dded478,0x82dc69b84e60b759,0xcc23f0b4e139e2a3] := by decide +kernel
theorem a2 : Q 16 [0x498c935926324d76,0xbac935ba2af24d64,0x922a7249b4934d64,0xb749249349349649,0x36d3499db343e4db,0x5e72cac80ddd75d1,0x4f9ec77ecb2baeca,0xf66e2b3dca7b95d9,0x5ddfbca7374c6297,0x147b4d3729eda60f,0x777d6ed3399ec50f,0x2fbefad339fa27f9,0x6594e7289dc91379,0x26b244ce6312f926,0xb944ae24f12392f3,0x3447e49ac92446e4,0x93292692ecaf66e4,0x92692692c926853c,0xd259077f26cb2cac,0xba4926b24924c649,0xaf524d2456492633,0x19a49a4b249ba9a4,0xb2a384d51eaeb354,0x6498d939c37b3754,0x1c8d9159222f24d6,0x4926b24c64889c93,0x493d926887c9319a,0xa324c6c9cc931926,0x3319a49aa325924d,0x55851cd24c6c9cdc,0x66aad0604f64f669,0xa21734d1079b4881,0xcd0ffd26ca69a6aa,0xcc663a437e6e2aba,0x5574a8cd3187dc3d,0xf49b8837dda55683,0x91d2a334c789cc57,0x83c65243ce49ac92,0x4d64936877c93493,0xd92498c9319aa324,0xc6838d9263249559,0x8cc66928324db4d2,0x59a9b8cdb5072b27,0xb34d619a6875cda4,0xda439e6871e534d3,0x547486fcd34c6a3c,0x6e66d2aba4d31d2a,0x334c6a30dbe35376,0x955825e951aadd68,0x391e27397139cb03] := by decide +kernel
theorem a3 : Q 24 [0x24d6b32,0x49d4934974924934,0x934964924c6498cd,0x10393533439e498d,0x9399238737534964,0x22fc9ba94ca6cba4,0x98c935ea37f24d66,0xa8c935ba37724d64,0x9ad6649234724d25,0xd24935926b3442e4,0x9acd61926b6432e4,0x9acdd4d259a1f26e,0xa08f033b2e9ad663,0x6f59b0d66367599a,0xd6633f1778b7c54e,0x29f11bb0c2cec335,0xd0c21e0cf6182dc1,0xe05fa1807c924d6,0x49af71fa926927b2,0x4924c6498c93198c,0x6be692692c926ea6,0x92c9cdc66a8f5759,0xaa326b6631abb273,0x71decdd5069b64f6,0x498c935daeb24d66,0xa8c9358ec69e49ac,0x9256649af71f6926,0x923b24924d24d259,0x24db5e66926b6425,0xe2336df7d6477a8d,0x1c67fadb68b9cd7a,0xdbecba889c41f687,0x7f51038cdcc632f1,0x93875c34e18f975d,0x42afaa8f5318c7c6,0x2faea0b08394f5d4,0x14fe81ffdd417fa8,0xc3cc6307059cfd17,0xffbe926324d6498c,0x9359aa324d728bdc,0x9799248bbc926d17,0x39acd26524924d24,0xd25924db4d259dd7,0x8acdb6595994d345,0xbe69ba9a69ac9729,0xa69b49b49b4873cd,0x318b5c59f89b4eb4,0x9b4a8cd318b1c57f,0x883fdda75a417fab,0xafdf7197139ca2b7] := by decide +kernel
theorem a4 : Q 32 [0x3ae,0x947ca2e3bf6595d9,0x4a1ee941e5eabbad,0xb159ee53dcaecb03,0x76f72c0ddbdc8d37,0x29eda61ba986e5f7,0xd8dfb1bf637ec6e5,0x81cb0396072c0c9f,0xe4f7277939c9be4d,0x7267931c97e4b70d,0x92bf064a724fc0e0,0x77b81dec92e48f81,0x921c85e1b23fc0e3,0x71b0dc6e07030412,0x982d304a60304504,0x523b82c8ad305915,0xa6091bc1a41698a0,0x8a08b882c8b082c8,0xb2827b1556034d8b,0x682d3171b6a609ed,0xa642f04f74a8c501,0x80d06034d80dc603,0x4d8ad301a6da6467,0x17115a62c22b4c59,0x4569827b3d917e9a,0x48afadb6d36913e9,0x223da1ba6672321f,0xdb6db4db53a5476d,0x4e95190da76ebaba,0xf57582ed7abad069,0xb21bdb53b6a643b9,0xdb5321c8da703217,0x909ca641f20baafd,0xf65f65f481f2901f,0xd9556ab55aad56ab,0x55a8d566341caab5,0x58ffd56ab55a8d56,0x638d8fdd06eb29f2,0x3d56ab8da0e37ec6,0xd56a355a8fdf7d8d,0xc6ca63ef1f3a6fdf,0x47bf29afd1ebcbec,0xbecb231e7c8cc729,0x8e472c8da7239646,0x634d8f1e469b91a6,0xd36eb29faa3f637e,0xc6e37efbec6fd8df,0xbe9a6b0cd37d3693,0x691df9a3b794d34d,0xa4da4da546698f13,0x6955d26d2a334c6a,0x31d7e35376955d2a,0x355bafdf7139cb7b,0x96f70375d1d39ec7,0x7ecb28e7dd35cae8,0xe5e574567b94f72a,0x8dd31cb0376575a6,0x9b95467b1c7ca7b6,0x9d4ddf637ec6e5f7,0xdf65bd9ce5bdcb03] := by decide +kernel
theorem a5 : Q 40 [0x69a62f34df4da,0x4da4c4e6987e534d,0x36955d26e2eb74c7,0x4aae9369519a6351,0x985f1a9bb4aae951,0xaadd683f6951d2a3,0xc6574c66324c1e49,0xac924d649260724d,0x25d0d92498c931aa,0xcbfe498cd5192637,0x4c67324955926a8c,0x974c6498cd559a4b,0x2a3e4d55b4da6cba,0x825304154116507,0xd14114bee09a2b4c,0x13410450459413d8,0xa08b48268b882680,0xca65314116904f6d,0x329b8b8aaee609ec,0x555555ab235506ac,0x8c59413d8b4caa30,0x4f67b2f78b8b4ce6,0x9ec578316915a62,0xe22b4c06032f380c,0xbbea8ec06afa032e,0xbaa0354065cf57d0,0x1a6d549ed1dd54f6,0x3da3971f68eaed1,0xf68e0355ed1d57b4,0x741aaab01ca034d8,0xd572c0c069b4d8f,0x1c06834d86c069b7,0x6f6032994c060301,0xea034da6ca5e0305,0xa6ed6034d80c0603,0x55a6c7fe034d80d0,0x6034da6f8ee03558,0xd36034180d3720e,0xe16fe0ee41d80e03,0x46096de1209ee13,0x1d87b90f60c04f70,0x136120b30905a603,0x4d826caa38e33d8e,0x3c165a6738e376f6,0x80c13dca09b1c67,0xb29382cb4ce71c60,0x80c06ab01a6c0683,0x1a6c13413d82c82,0x7b34d619a6ea6d26,0xd2a334b5f29a69b4,0x9b49b4a8cd31e26d,0x3ad26e35376f74eb,0x4a8f575a0fda5474,0xa8f195dbddee41dc,0x2d3c1dc3dc1d80e0,0x3012cfc11827b893,0x8ec3dc15c3d83018,0x9ee38c13dc7180e,0x46034d832c3d827b,0x699cc16980d360cb,0xf609ee581827b69,0x86e38c5783040603,0x4d80d36034d80d36,0x9ec13d827b04f65,0x9711963cb0e57f11,0x9adc65771195bcac,0xfe957c467b0d955d,0xc6637198dc783719,0x53ca8ee33db8cf6e,0x34d94fd363c73da8,0xdc638f3de0ce67b2,0x9ba6ca5e7b81b8ca,0x4e7bc190bc36e3c1,0x9ed369b0da6cf67b] := by decide +kernel
theorem a6 : Q 48 [0x10,0x6504154114105dc4,0xd0e2ca330d82e820,0x8a08a08b282e8b28,0x2ecb0316505d1406,0x2822ca0967e52878,0xb2827b9606286ed0,0xd82e8aaabeabeabe,0xabeabeabe8b28b28,0xb28b2cb031651650,0x5d7526eba6e736f9,0xb5fd965765337ba9,0x31598de596576531,0x3ba633679b1e5766,0x65f72e7ca5b79546,0x6bf35b9abcd4e477,0x227ba9397df481fe,0xc6fdf651dfcb0334,0xf9a5e595d499a3e3,0xb1d87b83b17d83b0,0x658e82eca1b91d90,0x580c05dc4d0e0bb0,0x9752720301809b09,0x598482a83013608,0xdd28382cd21b9c82,0x28b28b28b28b2826,0x82e82c82e926324d,0x6498c935cb1b24d6,0x6a8c935ba1b33f92,0x499dc926524d25d0,0xd926472493493496,0x4937d3496488fc9b,0x2cb2b2e820ca082a,0x822822ca3333782e,0x82ecbb3704114114,0x116505d16505d165,0x5d94cce280c5045,0x9413dca4b715a768,0x6c174569827b1555,0x7d57d57d57d15a6a,0xfa2ca2ca2ca2ca2c,0xa2ca0bae997e3b1d,0x8e9ee071d15df4ca,0xf1d0658e82eca64f,0x91d90580c05d84ba,0x64705d9766f20301,0x809b090598482a83,0x136155dd25782cd,0x3339c8228b28b28b,0x28b282682e82c82e,0xc760ee41dc3dc31f,0xc060263784827b84,0x832387b06587b04d,0x9547093d98c165a6,0x7384ba6383b3d830,0x169c04d8482cc241,0xda3971c187b04d8e,0x33d953c165a6738e,0x30768fb4755ed1c7,0x9fb4741ed1d2609a,0x9ec16413d820ca0,0x82a822ca0ba2822c,0xa09a2ca09a08229e,0xc562fa08b482ab17,0x105562ed1c59413d,0xcb0314116904a8f2,0x927c5c6d0d82e8aa,0xaaab5646aa0d5918,0xb2822b169954608a,0xc578317194e608ac,0x5783169165171165] := by decide +kernel
theorem a7 : Q 56 [0x10f70762c,0x8e0ec1963a0bb2c0,0xe12e9ac17650dc25,0xd35c75d90580c05d,0x8482ec260ae0ec19,0x60ec1963a09b298b,0xe12e9ac1665d9fc2,0x5d35820306026c11,0xba4f7059a6873904,0x51483e28fbc50d8a,0x9304d05d05905d1d,0x8ace1e2b95d94e0e,0xeace5d9fbab31d8a,0xe46d395d94dcee99,0xde5d9fbb6329979e,0x51dcac31d963ca3e,0x4ef29d0c8af6377f,0xf2c8e46417918f9,0xe47b3f91d8e561ca,0x3a796872ecfe41dc,0x1dba0380c04dbf09,0x4f70990f70571d3,0xd9bfc180c04d8482,0xcc2410183013638c,0xf6577059699ce38c,0x194069b0658e33d9,0xbdc136551c719ecd,0xde0b2d339c71bb7b,0x406035580d36034,0x180d3609a09ec164,0x13dc760ed591c1d8,0x32c1d823b9607091,0xd9ac11db4c370974,0xd720ae0edd560301,0x36bc2411dc264060,0x30136120b309055f,0x4183b04d8231d95b,0xc164a61b82305557,0xd57d57d57d04d047,0x60b208ec51646035,0x459476a8aafa2caa,0xfa2caa98fd516556,0x515df606a8aafa29,0x81d50d8b2aa032eb,0xab280cf7ec6d501a,0xba80cacfe935c060,0xbd436294d557d57d,0x57df47aeafbe86d5,0xf55955f4f71b575f,0x481eafa7b8daa0b6,0x99cd5f7d49abeabe,0xabeabec760ee1ee0,0xec1960ec19658dc2,0x4766b0656986e12e,0xbce469c82ca3b060,0x32c2419613203018,0x9b090598482a830,0x1367b2933c166ddd,0x7c158228b28b28b2,0x8b282683282c8328,0x20ca082a820bb08b,0x28268b28268208a0,0x8a08b282ecb03169,0x4d17104d1406282,0x2ca09ee5818b4825,0x5f9498e2e36ccc17,0x45545955f55f55f5,0x5f55f45a45945c45,0x945a651df8b2cb03,0x17194e62cb2fabe3,0xb1d87b83b17d83b0,0x5d96070974d60bb2,0xf63e12e9ae476416,0x2ec20bb0905d84c,0x80c06026c2416612,0xaa0c11826c11ba4,0xbf059a6873904594,0x5945945945941341,0x75d1cb82cba9305d] := by decide +kernel
theorem a8 : Q 64 [0x8,0xa28a1fc968774496,0x8a33b45155a286f4,0x33a28bed125a28d6,0xd144955a17c268a2,0xfb4496ab75aace3e,0x8a35b55aad0aee3a,0xdf4d56ab71a29b4d,0x9249249249a49ab3,0x24962b4279249249,0x26d2f33566492d66,0x847669249d753566,0x4d6c56abb696f315,0xda2bb456767b507f,0x4d3ad36bee925daf,0x3a6da7d41bd36aae,0xd7dd282fb69b6979,0x90e9d5d7abaedd75,0xd536abf504f69c5e,0xda5bcfd3ebdbedb0,0xc233846708ae115a,0x7e115a05e1258cd,0xc6338501e2b4039f,0xfc5708af97092c66,0xe33fba6d362b718a,0xcfdee3ad9f9cfbe2,0xbf4fae337df93c57,0xe8acecfebcd14514,0x517deacf9e892d14,0x49a4667c7c514517,0xda24b4512693df84,0xd146b6892d14556a,0xb19a36bced38bdb6,0x8cdf7e4f19db0c23,0x3846708ae1159ede,0x1159ebe1258ccf4e,0x33845679f3cb8ae1,0x15f2e1259e3cf0e3,0x34da6d362b4d8ace,0xfe9bad9ddcede2bf,0x45633159d9c66fbf,0x775fbafa69f69b69,0xb56675f3abd24bb6,0x93a7fa747a6d55db,0x4dab3a4e7f6d2737,0x3979c9c874aad56a,0xb31d271f55aad369,0xbb56769c5edb7db7,0xddd7eebe3aec82c0,0x602ec24176132030,0x1809b0905984c15c,0x3d832c941963a09b,0x2989e12edec16653,0x9c25d99820306026,0xc2cbba4ff059a437,0x3904514a6294c529,0x8a5304d05d05905d] := by decide +kernel
theorem a9 : Q 72 [0xc34dfa6dde,0x6f3a5bce969af4d3,0xa67d32e98f79a61d,0x2fe97779badd68df,0x75a21d0bef3799ff,0xcf7e7973979c9c26,0x130984c261364262,0xb4b784f9e584c961,0x309f4c2613e5b38a,0x59e125f2c2613650,0x62b09f3cb09d6f96,0x95f64862b09f3cb0,0x9bec5643e796434a,0xbf2d29e892c96947,0x44968a24b451451a,0x518527e8a35b4496,0x8bed125d2f334e7e,0x8a28a349a9378497,0xcb45155aae1469a6,0x1461a51451451451,0x7da24b25119a4bd1,0x45145145f6892c9a,0x5e613451adbec9d4,0x6689368cd125676b,0xcc667ef46b63355a,0x28a24b7da49d125a,0x28a291f4494522e9,0xf45125a35b45145,0x12556eb09a3abcf5,0x75b8d20e892d1adb,0xec975eae346b64ea,0xe33fba29b5592492,0x49249b69ab324968,0xff47bfa4928ef249,0x35568e775a37cd59,0x924b75a35d955924,0xbaf575bad36abd75,0x35664bed36ab4daa,0xd3677f4da33f5463,0xea4bb497adbadbad,0xa8bf45bfba92d568,0xafd557aaaf555bad,0x6abd5f7abad368a,0x7559c7f5d7575bad,0x36ab42bebaa6d569,0xb55c308ce119c22b,0x845689f845689784,0x9633718ce115a23d,0x10e2b8457cb84963,0x371a6d36e3adf4c5,0x69b158cc567ef19b,0xec569b159dfd36eb] := by decide +kernel
theorem a10 : Q 80 [0x14cea,0x4751ba8bd43e9f74,0xd3a5bd27eac755fa,0xadd25e90f47ba2dd,0x13e867557aa9d53e,0x84f41ba07cf8ea97,0x5479edce8ea8753f,0xa9dd125a24b46b68,0x92d17da24ba5e689,0x2d14514514694612,0x5a9bd14514493533,0xe1345147df61449a,0x61c61a514514517d,0xa24b45125119a99d,0x145f6fb4512694eb,0x84d145127519a28b,0xed12592b3a54be13,0xe5a35b26d19a233b,0x5125a24b45152ba2,0x8a28928a93d48e8a,0x2fb46b64bcd568af,0x71a8fd125a2fb7da,0x2892ab4e784fa68a,0x28928ef55b8d1ad9,0x2ab71a27a755a28a,0x28a28a2fb44964a2,0x3351ba28a2892df6,0x4d2f309a28a28bed,0x1ad93a8cd126d19a,0x24aced7984f968be,0xc676a24b44968a24,0xb45144968928c2a2,0xf4517da35b25666a,0xbe1513a24b45144,0x96fb24d4e384f968,0xa2892ab851269850,0x1e8c349249249249,0xa49ab324962b50f9,0x24924934b0de6cd2,0x4926ea6acc9ad8ac,0x936d35664bec5648,0xaed67976a85cd259,0xa4b35866a83d40e6,0xd26d26a7fd3ee6aa,0xd3deab457d2fb350,0x5e9e74ef9a73fa53,0xaeab4e7d2f33538f,0x4b0de78a59cd49bd,0x2ab55a39d5688f55,0xd34a01e93cfd2737] := by decide +kernel
theorem a11 : Q 88 [0x22bb744968bed12,0x592b344970aebd12,0x5a24b25a28a2fb44,0x946159ba28a2a574,0x5125926a83c26892,0xd1449463c28934c2,0x8c34a28a24b25a2b,0x874494466b2f4514,0x517da24b5d3ae7d1,0x449503a6dc268a28,0x93a8cd145f6892c9,0x59eac319a25d15cb,0x93a8cd119fa892d1,0x25a2fb44964bcd12,0x5c2b8f44968a2892,0xc968a24a30ac9d14,0x5145124d7984d145,0x126d8519d934c28c,0x34a28bed15c3a289,0x2df64a2fb19ac7d1,0x45145125a2fb4496,0xfb5bf934bcc268a2,0x8a47d17da35b2751,0x9a24daf319a24ace,0xd798cd02e435bb8c,0xed4496892d15b7a2,0x4b2566892e15b3a2,0x4b4514514496fb25,0x18562e8a28a28926,0xd2c268a28936c289,0x34c28c3492492492,0x4d24b598ad61f492,0x49249b4bccd59924,0xb59ad7d9a4924dd4,0xd59935b15aacdb4d,0x5992fb15922bb456,0x7afb56ae892d125a,0x2b4f44968bed125c,0x2b4744968a28a28b,0xed1a496b38560e8a,0x28a28926d2c268a2,0x8db6c28934c34c34,0x9d3e159fc2b3719a,0xcbe15938cd63f0ac,0x5c56b0f8560f092d,0x4de335278ce115a7,0xfd35e2b8457cb849,0x6aff57b8cd22e8ff,0x45f8ad0de2b44bab,0xbeb6ae756f8afd15,0x8cc5681719bec57e,0x8acf5febcd5aeacf] := by decide +kernel
theorem a12 : Q 96 [0x241a41a2c974,0x8a4502d06c8f4834,0xca33b48348aa9b5e,0xa4b16590e994994b,0x2c932526ad58a652,0x5a5807ee05ad562,0x9957d57d481795f7,0x2e1b5e5702d6bbd,0x57dd0e84959e2753,0x937b5c33d48beea6,0x422b63fe66963bed,0xb6d34873321d5279,0x9db680cb21ccc2c6,0xf90e67655590e05c,0x877a2bb2c8763211,0x6590c29390c21b06,0x5065a58ce0d20d2a,0xa6c1d4597d62f82c,0xd24b17d05da58ae2,0xfa0d20822822e20b,0x22ca08a08b2ea1b0,0x5d14062e20b13c50,0x4506515a609ed5f5,0x5f45555545f55f45,0x961498b2ca1b15d9,0x45965498b28b28b2,0xe87430b11f43a1ce,0x3d0e8466c3fd08be,0xe8733092f6db69a4,0x2ca4f3321ccedb73,0x196439990e67611,0xc564381721c0b858,0x6f0597630fafe422,0xcb2116558ac71617,0xa4522906915890d8,0x4e8869944962faa9,0x4925884d83e994b2,0xd8921b46a4b14ca5,0x8197628d58a652ca,0xec56ba1165c2ec61,0xf5fec459743a1858,0x2fa1d0e4de870cf4,0x22c3eb03f4399858,0xfb6db4d2105a4f3,0x321ccedb406590e6,0x64399857ffb2aac8,0x77b21c0b857ef059,0xec643b116586060,0xca0cb4afbc1a41a5,0x54d83e8be8348b2f,0xabe717d059a57be0,0x822822822c20b5eb,0x82c8a0b22cba86c1,0x745018a08b082bcf,0x1415e3cabbf15a60,0x9ec55551183eaaa8,0xbeabe8b08b28a28b,0x28b28b2c30344964,0xb4514512518567e8,0xa28a28926b0c268a,0x2fb46b68bed12592,0xb3369613e5a24b45,0x1275851269851869] := by decide +kernel
theorem a13 : Q 104 [0x75c8eeb8fdc6ee2,0xf713b87dc2ee0ff5,0xc0f2b7fe56fbbade,0xf95bceddf6ebbadc,0xf15b71e596576576,0x56db6fdb6eccdb6e,0xdaf95b4ed9f99b65,0xdb72fbeb39fdf770,0xfeb6e59656dcbb87,0x95b72f55d77e1bd0,0xe8427cbd084f97a1,0xce3c13c33c1315b1,0xfb1ccc24bdb6da69,0xb21bccc8733b08f,0x68602d87ccc273da,0xe4381721c0b85a,0xff0590ec643b1908,0xad3908ad7785ade9,0x94ca24b4cb24b4ca,0x65125a41a4562910,0x5ace8d4cb2d5f4ca,0x4ca4965992526895,0x8a656299d0c5e7a4,0x968d57ccc2734b00,0xf32b5c0e651b9904,0xf6b158a2fb48a452,0xd22886915890da9,0xe9946762fab54924,0x96299cb624a4d1a9,0x24b14ce065d8a350,0x2f1caec56b85d8aa,0x7422cbb18436a9c5,0xd7b116548348345a,0x8e9148a6506d3f4c,0xa24b40b41b4dd229,0x68868ced54dad52,0x4ce2d2f4ca49a4eb,0x2c1b2436ad4ca05a,0x49601fb816b55655,0x7dc0b85a3eb564c6,0x8178ef55c0b5a82d,0xd795c0b11a4d6bbd,0x57dd23d2368bb43f,0x13b5c9bdae4ded55,0x4d8bac11a6da0f99,0xf59ffb6db4164399,0x81bd437a5d99efb4,0x1b3bfd673c8733e,0xb37e38f26f6f55f7,0xd9eef555643b19ee,0xf55f55f67b086e7a,0x23df78b231646cd7,0x66780d56aeaafa9b,0x6638acea4b57d4db,0x2fc5d554d8baaa9b,0x1755596eab22b2a8,0xaa8aa8aa86f50d8b,0x2aac80d95ea80d50,0x1aa03f4069b01a6d,0x5c55f55f61f57abe,0xfa1b55557df55f55,0xf7d49aaaabeabeab,0xeabee87430b29f43,0xa1d0b8d93fa1c33d,0x8a9bd0e6619dedb,0x6d348590de664399,0xdb680fb21ccc8733,0xb45702e1b5c1643b,0x190ec6422fb2117d] := by decide +kernel
theorem a14 : Q 112 [0x4bedc97d792f,0xa725f3e4be5c97c7,0xeaf87b5eff0bddde,0xdef6724924935cde,0xdbf64364a4d985eb,0xe493aeac86c9498a,0xc97abebab2932436,0x2b1982d27a86c17e,0xbd3d32cbd1d32994,0x4969148a05a45629,0x906546a6532b14ca,0xc533a14ca4925966,0x49f6fa4968ee6512,0x961732adc0e651b9,0x905d58ac517da452,0x29069158a2fb4ca3,0x3b443488af3f54a4,0x92c532965b124368,0xd58e29605cbfb146,0xa595d8ad56299d08,0x2f37d8c27354e2eb,0xc2ec553b115a6906,0x9068bcbd3283793a,0x65125a4510d19da0,0x5a0de3e914834880,0xde2eb54ca652787a,0x4965836486d5ab14,0xbd280d95f817086,0xd6ac98d638a5806e,0x57c0b11dad6a9667,0xb80f02d6a0b75e01,0xe05ad724c069b58a,0xc517da4522906914,0x4348ac517da65125,0x8beaa5249258a672,0xd8921b46a499c703,0x2ec51a92c502f2bb,0x15ae1762a9d08b2e,0xc6139aa7151ec459,0x5329944969965e0e,0x994496914ca24b48,0x348ac504d1d582ef,0xf46a653293292656,0x59924368958a05e8,0x6313f330ccd12c98,0xd24ce3a393f3309c,0xd129601e656b81cc,0xf33346e6413de874,0x24acf13a9ce3c4e1,0x9e245f7532135679,0x9a5defb6db4d21cc,0xc84d0de676d8115c,0xb21cced1590e05c8,0x702e0b21d8c87632,0x116590c27390c3f9,0xf8eef8ee735dbf1d,0xaeecf763c64d25c7,0x5f9aeb78eaf35d4e,0x374fcd4174bc341,0x747ba1dcff0d8cc6,0x60ae39dc180c0602,0x1b73786e38c06e67,0x1b2bc1c6313c199,0xc3338e35e786c172,0xf80dcae0cb1c9e08,0xae504f6d870dc71b,0x55d26080c06cef01,0x821b01a6c1041498,0x27b052609ed78e1b] := by decide +kernel
theorem a15 : Q 120 [0x4cb,0x309f4ca24b4ca651,0x25a65125a45425d2,0x2b1488308f46ac53,0x2b14ce8533998436,0x8964c69965258acb,0x33086d1293c3d267,0x473be6512c98d2cc,0xb7cca55e07328dcc,0x827b58ac51843a45,0x22a0fe915890e0ee,0x99460de8869117d5,0x8a4996510d65b119,0x86d1a92c5338c19d,0x2c0cbb146a595d8a,0x55ac533a10457b18,0x436a9c66785d8aa7,0x622ca99660be9944,0x96994ca24b48a453,0x20b82ba45629107d,0x46a6532b14ce9533,0x9984368964c69265,0x94b2cc921b44a496,0x92e6512961732ad6,0x6a781cca373209ed,0x62b145f69148a827,0xa4510d22b121c11d,0x338c0fc5f5529628,0x869338e58ec4661b,0x46a4932b14ce3037,0xc0cbb146a4d2758a,0x5e5762957859762,0xa9d08b2ec610daa7,0x1df7ec459532cc0b,0xd32892d329944969,0x148a813a45629106,0x546a6532b14ce853,0x39985268964c6924,0x99c72ccc29344a49,0x68ee651296173295,0x781cca37320bba1d,0xd301fc4ea726f6b,0x8678917dd4c84570,0x17ccd300fdb6d816,0x6190ea1bccedb406,0x590e661803c8733b,0x4564381721dec164,0x3b190ec6422cb218,0x43721877de9965ff,0xe994496994ca24b4,0x8a453fdd22b14682,0xccafef46a65329fc,0xe9958a67330a4d12,0xc98d2496281661cc,0xc21b44a4968ee651,0x290a2e652af03994,0x6e6417590de2617e,0xfe8617b7e87439fa,0xfa1c33d08bee8733,0x92f13a1c33c4e19,0xe866ba1cc93edfdb,0x680cb21ccc87330b,0xf3f68ac8724e4381,0x70bf1e0b21d8c876,0x321165908b2c2fbf] := by decide +kernel
theorem a16 : Q 128 [0x63890f121e24,0x3823e24b8b3c57c6,0x788cdf2f890d0643,0xc486fbc4971578a7,0x8cdd2edf719e2434,0x190da9e83ada6d36,0x33418cfd19b0fc86,0xfb19b1ffd7990df6,0xfb19fa994ca65328,0x16990654ce66149a,0x6532cc51d229140b,0x48a67125832a3524,0x92cb32486d129241,0x3d1dcca25221e173,0x2adc0bb9946b26bc,0xc82ea24b4496892d,0x125a35b44974bcd1,0x25c24b89fa28a28a,0x28926c2f8f651451,0x475649adef09a28a,0x33bd75851a6962bc,0x24b44970d20ca0cb,0x2c4dc18978312755,0x360fa2fa0ca0b32c,0x2bc1045045045059,0x1610599623e2cba8,0x6c1745018a08a0ba,0x3e56f38b08311796,0x21e286c1498aaaaa,0xaa2357d17d57d145,0x1611659620e2ca2c,0xa2cb0a4c59459650,0xd94e11fefbecbeca,0xfeff602f292e1ff0,0xf7f5f0f2bcfde2fe,0xbbffd743b9fdbbed,0xd7f5670ef873c37e,0x1aed8f6b3fa9b4da,0x6d36d074dbad369b,0xf7df58ffebce19f0,0xc7f7df581fef11fd,0xe23c2fd32994ca65,0x7a9958a67330a4d3,0x2993616e8d46af53,0x2b14682ccb0af492,0x4b2ccda1b44a4968,0xee651290a2e654b8,0x1cca37320bac86cd,0x259a4b3496692f57,0x59a4ba5f6692e149,0xc29cd37136936936,0x17bf9b4eb49b49ad,0xcfc4dd75d7587da6,0x986985274af7d329,0x944969148a65125a,0x65125a41a4562910,0x4a68d4cb29259664,0x90da2524b415e651,0x2b140b58a67431dc,0xcc27344b2634b2b9,0x95ae07328dcc822b] := by decide +kernel
theorem a17 : Q 136 [0x114496892d1,0x2592e41e8a28a24a,0x30bedd145145124d,0x75b84f96cee3d17d,0xa35b45f68eac9720,0x725666c7fd9dc792,0xd144955c28934c28,0xc34a65328169958a,0x64195339984e6994,0xca24b4cb24b40b48,0xac5220c49d1a9249,0x6599243689488693,0x3a3abf328964d696,0x5732adc0e651b990,0x476892d125a35b44,0x968bed125d2f3449,0x7092f968a28a28a3,0x4a30bebd14519da2,0x892e935d4f092d12,0x5a28ebac28d34c28,0xc34a41a41c7de3de,0x9068169905c63d20,0xd02d54daf5249958,0xa64171e74b2c1b24,0x36ad4816b14c82e3,0xbe9601fb816b5481,0x795f702e10dad562,0x816cc75f08d5f56a,0xb75e5702d6bbd57,0xd41c25e0fe0b82ba,0xe0ef1cf25c71e37,0xf04f813a6dfeefd7,0x7d382d068378fa0d,0xf68325c6de35e834,0x1b8dd3ee0771a0d0,0x68369ba6d36cbf71,0xb27d066341b53d07,0x1a725c67dc6d074d,0xbad0663ada6d36e3,0x41a6d36994ca6532,0xb14c832a6733086d,0x32994632e9148a64,0x1718f58a441f5329,0x2496599243689492,0xd25cca252c2e655a,0xcbcf039946e64195,0x125a24b4496892d1,0x7da24bd5d6892e19,0xdc61d14514514754,0x617cfa28a28a24ea,0xdff09a28a3aeb0ce,0xd19debac28c3eac5,0x638c5fd62b148358,0xa671258beac52492,0x58a6718bbe5b1252,0x68d49258a6718b7e,0x65d8a35258a05e5,0x762b5c2ec6149aa7,0x422caa9c547b1165] := by decide +kernel
theorem a18 : Q 144 [0x1b0cf,0x49bf13b0cd5d310e,0x6c4e27611cd047a6,0x57557d8ac774c238,0xaaaac8c4f4179ed9,0x67b0d9ec369be19e,0xf65e7b1c7a65925a,0x65329069958a6419,0x5329249659924368,0x94ca65629958a674,0x29944b263492d1dc,0xca252c2e656b81cc,0xa37320bacb38b38b,0x30b30bf7d959b24b,0x64978c1dd99de304,0x764970c05d9a5b2b,0x325e283c5985ddee,0x47859c5072391c28,0x38658718654ca654,0x99d32b14c832a673,0x3086d32c92d22915,0x1f748ac5320ca8d4,0xca65629958a67429,0x9ccc21b44b26b492,0xd1dcca252c2e656b,0x81cca37320bacb32,0x5f6716656610dc95,0xc36c92d925a0e3de,0xcc65f18bfb314796,0x26ecc2df141e2cc2,0xee771fc34364d78a,0xe47238767e83b1c,0x32c363c767f0d8e5,0xd9fa24b44968c93d,0x125a2fb44974bcd1,0x25c24b923a24b449,0x68c21d125a2fb449,0x74c07d125c24b7b7,0xef3d125a28a28926,0xb8dc268a28b45d9a,0xf0a24d30e30d24b2,0x5c8fc96fb25c8dc9,0x6f6fde7c8bdf6f2f,0x7d92d66edf717f2c,0x96fb6a3b43d99eca,0x764bacd8cec47617,0xb05d7de994ca24b4,0xcb24b48348ac5220,0xc4bd1a932994cb32,0x27492cb32486d129,0x25a3aff3309cd12b,0x140b58a09b321fd0,0xc90ba25931a58079,0x95ae07328dcc827b] := by decide +kernel
theorem a19 : Q 152 [0x2aaa0,0x3c256e05240248a0,0x8a08a03145000600,0x60394780c0603003,0x80365ba31f68e1bd,0xa386f68e1bda3a4f,0x68e93da3a2f68e3c,0xf555957ab2a729ca,0x7c52551655652e2a,0xa2aa280c9299ac52,0x5501ca3c06280c06,0xa80d5355f5515aaa,0xaaaabeaaaaa53f55,0x555657a2bc36cb4d,0xa4d361b4da4d368b,0x4d8f1d2652492052,0x4925966512c9ad24,0xb477328964d69617,0x32adc0c2c7f85270,0xaec465b851728efe,0x1498241209048b41,0x20d04c7412012000,0xd10d0000020000b,0x720020a9cb328765,0x8eecb2d95dcb0b65,0x16e8edc925664932,0x92692e9249269269,0x2c926ea692c88e56,0x6eb2cacbac6f4239,0xcd26735dc6e16734,0x5c0c75f20b017612,0xbb01920b0176120,0xce4180aa09b0660c,0x63a294c5298228a,0x283cbb2c9fe56339,0x4ec723e2fcbb3f97,0x65f28e9e47641603,0x39c419cc80c04d84,0xba6b060301541360,0x8dd9583018e8b68b,0x28228a282682ebb2,0xb05d05d041958bf2,0xb2c37b6ff4b72c9d,0xe545ca39fdced81d,0x397657a04dddb73b,0x3a72ce9b69a69a0,0xb310e6e4105d0417,0x765eeb15dde338ef,0xbef296dddf3ba397] := by decide +kernel
theorem a20 : Q 160 [0x1066cea8a2ca0,0xca2822822ca08a03,0x1650476282282282,0x2abe94d554529823,0xb15effc59411d8b0,0xca294c514a628ace,0xf473c8d969b9afc8,0xc37232dc8f65f239,0x7b8ae6af34f9a3cb,0x2bb2bb2ccfdd29cc,0xdca6e94c7728eca7,0xeccbca7ecb2fce59,0x59ce8df6db6e64f3,0x1f8d96e37138dcbb,0xc92566493292692e,0x92492692692c93ae,0xa6920b11cacdd417,0x2b2eb37d1ae736d9,0xce62f1b2d9ce2703,0x1fb94e61f30741fb,0xecbecbecbeefbe50,0xda0d068341a0d06e,0x369b8ce68331a0d0,0x72ff41a0dc69b97b,0xc6e5dee339bac368,0x331a0d071b71fb1b,0x8db8e371bf7d719c,0xd06a3f6371b555c2,0x88c02482294c1141,0x141041c011550292,0x1245045045042a0,0x806022cb9c566b8a,0x1b01aec5498a9315,0x1628fbd514519824,0x8b2df04504505514,0x5298248a53045045,0x452559578aa8aa8,0xaa94c5345298a28a,0x53298a2cb5e59f23,0x667d8d7723b1c8ec,0x723e1bc8c7cfb14f,0x73850799a6e76c4e,0x26535c0669b13847,0x2fce2b34d28b68b2,0xc374a23f9c7708e0,0xa28b27acc70db2c3,0x6bbf658fe96fd45f,0xa3df04129aa28a09,0x22822822cadc5049,0x1419450450455652,0xe2ab28aa8aaca28b,0x28a2ca2ca28a2fac,0xbfd8bec5f62ebbf6,0x17ecaffddebfa3d7] := by decide +kernel
theorem a21 : Q 168 [0x35,0x240a450003412,0x5a274e1002d02d0,0x12b28a2ca0d16a21,0x8a8505b4dfc1fe0f,0x5aec17e0f05cedc,0x17e7ff414e492493,0x3afa493491592492,0x6b34d3496447bff3,0x4d349646669a0b95,0x915b4bd24e735d9c,0xd97732d9cd17c8f0,0x4f81680009d38027,0x3e280351a8246a10,0xd40d40035403298a,0x294c5a102c542b49,0xd23e83db3a0d7683,0xdb3a0d2683db3c8c,0x12e92490a0ac4308,0x94904924b02b3211,0x281066ae82254050,0xd397cd17c1bcbbc5,0xbd131483fa61e924,0x90a0e05a25249214,0x1c0b44a536f4b2b3,0x6729cd3f328929ac,0xd2298a53298a2e65,0x1b38f9c3c8da1f63,0x5dc8cb72389c8c82,0xf23983a40b492485,0x52492c0e6512433,0x5a4434b2b2cb33fc,0xca24866b48878597,0xb994690cd623683,0x86d96235d88cb623,0x45fa40f11cdfc120,0x9048246a09068263,0xa090482401280688,0xe80000100005b901,0x2a33377659fecb2,0xd95dca5b6626e901,0xd29b7a494a92a2e2,0x1a49205a58079240,0xbca94fd4b2a3bf77,0xff9940b555c99ee8,0xef71b2dc65b7186d,0xc7cdf4d8ffdc72ff] := by decide +kernel
theorem a22 : Q 176 [0x835,0x3f54514116506514,0x116a6e08a0314115,0xd0446282282afa53,0x555145298a5314a6,0x2ba288c529cbf314,0x4628adb74cbc8db6,0x9ba43c8e1723a97c,0x8f172324baaad49d,0x5a8f94ea2e28cd51,0x6556a1e2aa2ab507,0x1407c94e56288c06,0x3a7f80c50180d50,0x1aaeabeabe94d555,0x5555f7d997aaaaad,0xaf4c7b6db69b6da6,0xe8fe9b6da6e269b2,0x47ec33d4f7c33d86,0x6ae988729dfb7384,0x7b08e6823d32a535,0x7d555823762aafaa,0xc8da74c39edb67bd,0xc39ee8ee9be19ef8,0x6e7b243d39c774df,0xa6bd33c774c7a5ff,0xb4b71dd2be94e3b6,0x9b6e93f333da8cf7,0x497a479eda67b699,0xeda7033dccd37487,0x4dd1fda7533dd1dd,0xa69b4dcc9d369bdc,0x3a6db6d369b4e06d,0x3dc3b4c3746f0dd1,0x9e8bf457a27d11e8,0x7f437a17d09e83f4,0x17a07d01ea75351d,0x4d47739ffd4dd6eb,0x98fbae7ef3efa9d4,0xee73e79efaee7ae0,0x1a00000200000068,0x24d35a00000d049a,0x6b51d00d42a05320,0xbb8b53f149e2bb05,0x96f145e2939417e0,0x24d9e78245a05a0,0x5000241235006a28,0x48b40012a5315d1,0x4a62d3514c54282e,0x78e836a382d760bb,0x182ec60bf3fc8c16,0xe0120004808a3000,0x904926b00040120,0x924d6000b4a2d168,0x34224ced33846021,0x5465a7ecb2d95db3,0x3bf0596d945fa0af] := by decide +kernel
theorem a23 : Q 184 [0x6e70cf7b8671dc,0x338ebbf3c33d877b,0x2e8ce68eeda69a6,0x459a020ba0c92b6,0xe56ffb6db7ed11e5,0x6dcbc379499f23b2,0xb272c82ec90180c,0x5d9cbb2b060aa83,0x17608dd9582282e,0x8b28b28a0820ba0b,0xb2b7de56dd2de87f,0xec2e589cadb9498f,0xb9dce11e19832e19,0xce5d95ee76e77381,0xd396673b69a69811,0x6621c05d05d064e5,0xddc3badef75b63ba,0x1bcb0b7770ee92fe,0x476416032726c80c,0x602ece417672eca,0xc5541808a2ca2ca2,0xca2ca0ba0ba0ba0b,0xaecae56efcadba57,0xd0bfd85cb1394a1f,0x2d69f9e6b3f597ac,0x7caebbcc354f75d7,0x79779ac3d4dea0ee,0xd3bdd96599fcaebb,0x57f6f3b75f47a3a5,0x3d09f465bd1a2eae,0xf56fdcee708f0cc1,0x970ce3bb9db9dce0,0x74d393769a698116,0x68082e8323b56775,0xb9eeb6c7741f9616,0xec4dd283ee4672bc,0x33d867aabfaaafa6,0x954fc0329e11c770,0x8f0cc47341de9806,0x3a7fcc2380301cc,0xdc072371d37e7baa,0x39edb67ba4bb6e16,0x7b899ec94f23b20b,0x176720c05d90570,0x111c20cb018280c1,0x7608dd9583011452,0x98a0bb2105d90820,0xca9b795b748fa03c,0x8e172b6e589ca49f] := by decide +kernel
theorem a24 : Q 192 [0x120ee5afe,0xee1ee0ec070180d,0xade027b93387b87b,0x87b87b060301809e,0xe38c069b01a6c169,0xc3d82d301a6c169c,0x3d827b69c719ef06,0x80c069b0180d360,0x34d820827b04f609,0xecf783b578eed4e7,0xbb4f8eed2f68ff6d,0xe3bb3fd9dc76d30,0xdd9be667b519eecc,0xf65f3db4cf6d33db,0x4ce67b31b4ecae9b,0xb27b4ea67bb23b4d,0x47533dd8fcf77b51,0xb4d369b9afa6d361,0xb4da4da6d3699cda,0x61b69a8d47b9e758,0x3f03a69ceda69a6d,0xe11c773b1ddcc77,0x720ab34041158323,0xae4775b6eb6e9cf4,0x6729c2dd89ba4ffc,0x23c3304a78671ddc,0xce5d95ee773cec0e,0x9a73b438671dc338,0xeee63bb90559a020,0xcd5c191db1bbae37,0x75b63ba2fb6e16ec,0x4dd27b8ce1b17c2e,0xf2ed89f9b03c2531,0xdbbcbb59fe6a7f52,0x77466e94ca734f29,0xbaed87ec2ee3f717,0xd37e8af6385d8e26,0x51f277eb07eb03ea,0xe3f2ad6df4dccacb,0xee76aafe87735ffa,0xfbcd34caab32b2ab,0xec7757bc475e7959,0x776bbf847155668e,0xac8e2770fb6db74d,0x7a67d75eb9edb85b,0x6e26517273ee70cc,0x529e19c770cf6875,0x71f9174d2b1fb69a,0x6985165986705165,0x1641dd6fdc2ee0f1,0xdb6c774c7f6163bc,0x58ec9be0825356b6,0xe282e8cc50459411,0x6aae282e8ae83ccb,0x2b141141155a878b,0x2aa2397e62aa28b2,0x8b28b28ae8b288fe,0x62cb2ccfc5118a2f,0xae076db6e97f44ff,0x617ed6bfd89fa4d7] := by decide +kernel
theorem a25 : Q 200 [0x1249309249a68,0x231550602a83202e,0xc05dd046aaaaab24,0x90460ba1c1658367,0xf043603e1838b04b,0x3e0dd1f6b9fec4eb,0x9bee55d36c4e8773,0x34d35cbd55668eab,0x6d78eeb63c85dd72,0x78aab2ab25c7dd1e,0xe7f0db2ed6f6770d,0x86fade5b0da2ee2f,0x70fdce19ec33d707,0xd6ffd34e7624466b,0xc23853c238ee11ce,0x5dc23c488f4d077a,0x60180e51f308e00c,0x63b01c8e775079e,0xc367b0d9eecce932,0xd9ed167b2a7c8249,0xa08689360400e037,0x41188080e02ee823,0x640459a60540e0b,0x2c1b2f821bda396c,0x10d828b04a8e05a0,0x2d048028000068,0x240400d750682753,0x580952981aa14a60,0xd04a058a2342b99d,0x3de8365a0d76832d,0xa0edee83d97c8ca7,0xf20ae41602ec9418,0xbb240602ec11830,0x182aa2b060228a53,0x1417608c175d8230,0x4172fa75da7ea769,0xd95e470b69ee1da7,0x8b6994dd556ddead,0xb9c519aa2daadb7c,0x554556dae280f914,0x460301ea03140603,0x5406aea2335abeaa,0xeabeaa2b7656afaa,0xfbaaaaaaaaaa8afd,0xdffaaaaae574e7b6,0xdb69b6da6ec9e9b6,0xda6e269b297ec33d,0x6cfc33d89574c439,0x6c7db9c23d899a08,0xf4d89119af08e0ed,0x5f672ee11aaac119,0xba2aa8ed591c9e9c,0x73da4cf7b873dd91,0xd37c33df0dcf6527] := by decide +kernel
theorem a26 : Q 208 [0xdb6bdf8db01b0c4,0x8c4ed0ec239a6982,0xa34566d018eef8cb,0x81b96af81b0196e6,0x2e165f0cf13867a1,0x574d067b5edf1386,0x7a101e9a5cff2b6a,0xb2af86e19c15ab6e,0xf8ee19c85d8aab36,0x75641ddf5ddceedf,0x1dda9c7763b1f17c,0x778b1d963f6da1db,0x7203db6db611ecaa,0xb36c23d846aab160,0x5e97cfd159b4563b,0x3e32e5afe5f1e06c,0x7c398b8587d7bfd,0x7b7daecf0ab757d3,0x4334389c4debcd7b,0x5c1e69a6c4ebd388,0xe56adaafb0dd79f1,0x1de5e3b847159a6b,0xc7c55556476bbb1c,0x36cbbc3ddfc361b4,0x996c368b2d395ff6,0x19ec4aba69737db1,0x3a1dc88eeef34d32,0xaacd1d57d8ee0588,0xeedf217708e2aaca,0xac8ebf75b9efd3e7,0xbb4f9efaae9b859e,0xe267b2bbee70cf0c,0xc472bc3314a78671,0xdc339cbb2bc33da1,0xd767e70ba69ceda6,0x9a614596619c1459,0x45907775f757ba9c,0x76db1dda5fd2d8ef,0x163b2b780d501dd5,0xc2a2eca802dbff4c,0xa88c2aaca5d516e5,0x4461515556dbf057,0x72a2315514554556,0x2b8162ab2e01ba7c,0x36cb01da3c061b01,0x96c0774f01e2c065,0x679049940249a08c,0x2a2406e823055064,0x5dd047018a8b202,0xe9705260da1c1998,0xf860e2c1498255f] := by decide +kernel
theorem a27 : Q 216 [0x241205,0x22d002a012090291,0xa8000601a2d4eab2,0xaf069a0256dde029,0xb7aa9505e07d06f2,0xf05d8c176305d8c1,0x7b2f2f3859c02402,0x4900902601c02412,0x49ac024001004824,0x9358b45a0d08933b,0x4ce118002d6e7012,0xaa32f276596ce05d,0x90d82cb6ca2cbbe1,0x5f03500902901500,0x1205fdc0b40400b5,0x2b297068b404adb7,0xc0b510d54a82de3e,0x1b6582cb60b0d82f,0x1e0b45975c2ae03,0x803c03c155024bf7,0x8415b415415502ca,0xaafa082aab6d74aa,0xbeaa9521aa9557d0,0x1bc5c36cb01a4c06,0x1b01a4c07b2f0197,0x3c077ff02d02d048,0x17f7005fbc027535,0x8069a0043504da00,0x1a8400d500e51e02,0x580d00de1ea5741,0x86d061b41a4d0693,0x41a2cb8e14700900,0x9240011460048249,0x3580480020090492,0x6b068b41a1126769,0x9c230005ad9e0255,0x465e0ecb2d999b33,0x30596d94596fc26f,0x2498092408424154,0x188167411c074b63,0xad046955208c177f,0x82cb04360ccc07c3,0x786e096dc1bf382,0x41209048b4120d04,0xc74120120900010d,0x20000b72020,0x5466fbecbbdd965b,0x2bb2196d945ba5af] := by decide +kernel
theorem a28 : Q 224 [0x124a,0xcc926524d25d2492,0x4dd4d259e4dd4d25,0x911cacdd4172b2ec,0x1d6be73659cd771,0xb2d9cd170330b804,0x9209000101209049,0x26b048245a090682,0x63a090000200005b,0x90102a32fff670ce,0xcb2d9db790cb6ca2,0xdd30780000000090,0x2d00900000901000,0x6a0804000b0727fb,0xac23a0da5da85ac2,0xfa898a6070090090,0x240000001a2,0x12090005b9001054,0xe597f7b383f6436c,0xedbd265b6516ee15,0xc0b40005a0900500,0x483412350801a8,0x3413a9ac04032981,0xaa14a60d04a058b0,0xa15fceb4f41b2d06,0xbb4196d0784f41c4,0xe465ff659a1b2ce1,0x1d9c599707ecc273,0x6526cb283671b9b3,0x2a8dd6cb263a9e28,0x3c5984f70384e6c9,0x8f141c8e4709cd06,0xeb86584e78a8e551,0xa8c106000c080268,0x20c05d5011da1418,0xc982f40b3214d02,0x8ec579f8acb176d,0xea96c50d8a8b14be,0xe2e0df619eda1c48,0xba6982fdb6271334,0xd362708c472b8a8c,0xe69ce118ba8b2c37,0x8e0a28ec591e6ea,0x5f3db2cf7b6f3de0,0x9e470b3de2cf65ef] := by decide +kernel
theorem a29 : Q 232 [0x1a00068a0,0xda58601a05281,0x940d402694a8069a,0x1a69ad022b42ca8,0x521ae1c86bb4196c,0x861b21a2c86cbf43,0x7e492b3249949349,0x7492493493496493,0x7534964472b37505,0xcacbb0375bf9cc36,0x735dc6cb67345c0c,0x36e0124800008c00,0x904926b048241a09,0x682532090000100,0x5b90102a3302f6,0x526ca4d95d90cb6c,0xa2dd0d7800000004,0x806804a000048000,0x482010022b2813a,0xda49a5da2dac3fa,0xd978a1a700d00006,0x824004000120d048,0xa420003412028e80,0x6a141a094cc85038,0xadbf149e2bb4196f,0x149e28b9433e9249,0x29949248159944a,0x4968ee6512cacd2c,0x2e655b81cca361c3,0xbc301f8577232dc2,0x8b94c5f0d8d26524,0x920524925a12925a,0x3b9944b26b4b0b99,0x56e07328d64d70c0,0x5e165c2bb1196e14,0x5ca6278436090492,0xb3048245a0906826,0x3a09048240000868,0x10240016e404,0xa8ce1bd9807b2cb,0x6577296d945ba61f] := by decide +kernel
theorem a30 : Q 240 [0x482495,0x9824123504834131,0xd048241200240100,0x120d080002dc80,0x81519c5bb306f659,0x6caec165b6516e87,0xfc0340001a090010,0xa4d14840001474,0x42834129990a071,0x5d3e2cbc576832de,0x21bc517287dc9256,0x64938af24d25d249,0x24dd4d6192cea6ea,0x692c88e566ea0b29,0xb2ec19d73e73659c,0xd76932d9cd17030f,0x7804920004810024,0x1249ac1209168241,0xa094c82400004000,0x16e4040a8cc17d9c,0x53b2cb6576432db2,0x8b743ce012012001,0x4804a04800904,0x80801480b3a05281,0x51982bb25b6436ca,0xec8789f65172877c,0xc47800006800,0xd0009450274e0,0xb45001201a012a0,0xa85504f41b4bb45b,0x589748b41b543ae0,0x1a00000200000400,0x1a0934d6a3a003,0x45a8540a64177182,0x3e2cbc5760b2de28,0xbc4372873c120925,0x6609048b4120d04c,0x7412090480311e01,0xa23a00241a002502,0x400115b90273e815,0x396710ecc0fd90db,0x2bb4996d945ba1c7] := by decide +kernel
theorem a31 : Q 248 [0xcb38f7659f59c,0x59971dfc4765949e,0x39d9671671661661,0x39b263c5378b309e,0xeacf09cd931e3efb,0xec273f5d70cb09cf,0x151ca1bc6f804920,0x1201204740241249,0xac1209068241a094,0xc8240000400016e4,0x40a8cc27d90db2c,0xb6436432db28b744,0x5e0000000900d009,0x10000009005fdc0,0x48b7f895b801159,0x425d06d06d06d16d,0x635d22cc7e22791d,0x92000c0602212816,0x44264042109bf7cd,0x395a08d00d482306,0x11e086c10d821b49,0x96c145826370719e,0x1a0000d04800800,0x241a0914840034d,0x6824d3580a14c04,0x2834129982340e2b,0xb7c5978aed065bc4,0x378a2e4621f00024,0x520100000d048008,0x1a093566028e80,0x8506825332140e38,0xc7c610f8aec165bc,0x767f8a2e510b8000,0x48000340001a00c,0x578a0500d0350012,0xa0085507f4cb4bb4,0x5b58bf41b48b5441,0xe01a000002000090,0x10001a0934d6028e,0x80850682499da664,0x281c60ef8b2f15d8,0x2cb7886f145ca207] := by decide +kernel
theorem a32 : Q 256 [0x123b20b019,0x393640603019c82e,0xce5df982a8301971,0xf76afe0bb046ecac,0x5145145945941065,0x867cbc67df3f7dfd,0x2dca8b94d3f2e55f,0x9e72ee2319caebbc,0xbbcc22375d779779,0x1dfae88dd11cae59,0x6595d7620f0c781f,0x19f7cfdf78d96e06,0x8b819a5c10650415,0x4114105d94597d0d,0x8208a08a08a0ba2c,0xa0bb2e5bc59750d8,0x2e8a03141141b8bc,0xb577165072cf2e57,0xc50dda1b05d15555,0x557d57d57d57d145,0x165165972ae2cb2a,0x4c594596549baee5,0x3f28f93ff6595d95,0xdc7ff73e50de4dc5,0x78cf96595d95dc2b,0xca1bc9786dd31e0d,0xefff2df9e5ba3dc3,0xeb4f56fc939cf23e,0x1b76f72fbefbe86f,0xd8dcb2ca93c8ba4e,0x581ca93c87824120,0x424024120a609,0x68240000849a000,0xb720020a8ce41d9c,0x7bb30b76576d385b,0x31374cee01201200,0x12000000000812,0xb720020a9cb38,0xef6615ecfcdd95dc,0xa5b6516ee3fc0000,0x4010680020,0x6a068080a2a00837,0x1e23e3f0fc7b5e0b,0x85e3dcfc4d0f2f73,0xd32994ca657a9958,0xa652652492059c51,0x2ca4d2492cb32894,0x92d1dcca252145cc,0xa9703994682eb21b] := by decide +kernel
theorem a33 : Q 264 [0x49200c01248e842,0x13a5cdd682305507,0x4cef83a675d02ce9,0x9af4aa90460c4bc1,0x65821b0436032d82,0x8b04dbe0e51e4160,0x301109920010848b,0x34e5683342a90660,0xe73c189382cb076d,0xea96c145826d7072,0x7f23b20b01909364,0x1603018482a83019,0x72f76b0e0b3046ec,0xac1145145218b282,0x82c82ebbf3961ff,0x2e71fa8fb6ff4b72,0xa2e5367cb96f2495,0x9924da49a4ba4924,0xea49a4ba49b69a4b,0x223959b6cb2b2ec4,0x7e1ee73cdf9cf6df,0x6b2d9cd1703363c9,0x24c24934d0462aa0,0xc074be782a8301d2,0xe4f0175556482306,0x1de0b2c1cdb821b0,0x196c145826bf072c,0xfb0cf66bf1384786,0x6ae9a6c4e2743847,0x34d32b6abec3708e,0x3b847076afb1dc23,0x8ee11c55556488bc,0x39cf6cb3de69cf61,0xb4d96cf68b3d9ade,0x476416032726c80c,0x6033905d9cbb2b1,0x5506032e4eed77c1,0x1451459459410417,0x4175d95cb0df95b7,0x99fccbfa5b951729,0xabe5caff3ce63ef4,0xe3395d7797798446,0xe88dde5de4a7eba2,0x374472b76596575d,0x887c35e06dbcc3e5,0xfe365b81a2e066a7] := by decide +kernel
theorem a34 : Q 272 [0x1201201301201200,0x100001202005202c,0xe814a05464b6cc63,0xd9f47b3e8f21e7fd,0x945ca2e700000100,0x934100000d049,0xab351d001a2d42a0,0x5320bb8e7df18bfe,0x2bb4196f145e3639,0x45be01a000092410,0x200000d049a6,0xb51d001a2d42a053,0x20bb8c59f149e2bb,0x596f145e293945a,0xe492b3249b493497,0x4924934934964936,0xd34964472b36d965,0x65d8bbc57ce69339,0xaed265b39a2e062c,0xf00d00004a208000,0x1a0934d6800028,0xe800d16a15029905,0xdc62af8a4f15d82c,0xb78a2f149ca2c724,0x959924da49a4bedd,0x24924d24d25924db,0x4d25911cacdb6595,0x9762df14f39a4ce6,0xbbb596ce68b818af,0xc120900004880120,0x91a8263a09006a01,0x26c7400022b7206a,0x81539673dececfd9,0x8a3b2bb4196d9d9f,0xba2a790580c06132,0xb018ec24d04060c,0x65cfddacf82cc19,0xbb98f04514514162,0x94c104164175dcbb,0xcb9e79626f63b1c8,0xcb72a2e5373cb94f] := by decide +kernel
theorem a35 : Q 280 [0x124,0xacc926d24d25d249,0x27524d241649b69a,0x4b223959b682e565,0xd8f3c6fce7a7f39a,0xeed65b39a2e06327,0x35005248028000a,0x41a09b4d602005a0,0x256502d42ca0d169,0x33b44314468505c6,0xdf81fc0f05e9dc16,0x5b05e93c168bf463,0xe492b3249b693499,0x4664926d2692ceb6,0xda6924311fccdb41,0x72b23b8efc6bce7c,0xf39e9bed65b39a2,0xe3631703500014a2,0x2800002904846d79,0xa00016824236ced2,0xb2816a150b2a218a,0xb05c69f6cfc6f05,0xaec168b0596c17a4,0x7f461e8a3a674514,0x51b6994868a28a24,0xd21305a2893684c1,0x7f3b6d1182c172c7,0x5e33fd3e37f4d77d,0x345dacb71b183a48,0x34910f14955816e3,0x39a4910d02d697c1,0x7a574b2c1b2436ad,0x48168168160bd27a,0x5807ee05ea1b5aa4,0xbcafb816230da05,0xa0582f48f846afb9,0x5c0b11a4d6aafab5,0x5e8ff46e0b2182c,0x879ff9d82c87eca2,0x3b5f4c178d7c5f90,0xf13f897c3ffb85fd,0x1786f44e1b2198c1,0x60bc0782c1623ba7,0xd6bc4673d0f86c16,0x630582e76fefb2bf,0x1186f42fefa2349e,0x83d260b51fa9305a,0x8c12090012008012,0x9068263a0900124,0x8100002c3b0102a3,0x3a0766c6cc65d95d,0x90f8bececbda62ef] := by decide +kernel
theorem a36 : Q 288 [0x24959,0x924da49a4ba49249,0xa49a4b249b69a4b2,0x23bbb9b682e565d9,0x13c83ce6cb3986ed,0x65b39a2cdfe35f45,0x17da28a28beed473,0xbe8a28a28cec9442,0x68a2893684c164da,0x1305ddbc17ec87e4,0xfd365f4d17d30dd,0xacb66f71abec33d9,0xafc4ec33574d33af,0xb1389d84734d3627,0x8c472b57557d86e,0x11c56690e11c5552,0x9ab2485e3fe7b659,0xef56e7b0da6e167b,0x899ecddecb34364e,0x64b6416ce2ce73d9,0x64d64b659c59c598,0x5984e6c98f105daf,0x164e709eeebec98c,0xe7882d369b84e60b,0x75c2d384e78a8e13,0x9b4c360000900500,0x1201a01202,0x482010022b2d,0x57a8fba0da5da2da,0xd1fa458a34700024,0x140009240d45006,0xa0d04eab30100ca6,0x6a85298346a4e99,0xd02c519a1754fa9f,0x41c7bd06bb4196d0,0x7a3741a2e4633f00,0x1202000009,0xd0100002410080,0x1159473d6a5d06d2,0xed16d697d22c519b,0x81a8009240140001,0x202005a0d04da6b0,0x12b2816a165068b4,0x979a218a234282e3,0x8fa8fd4382d760b2,0xd82f4ae0b45fa32f] := by decide +kernel
theorem a37 : R 296 6 (p [0x2,0xd000245a09005000,0x4920d04ea6b1a84,0xd41a09d4d60201,0x94c0d50a53068251,0xc511a164cf24f41,0xb2d06bb4196d07b0,0x741a2e4637f64e74,0x36686cb3aaf67166,0x56590d9cd939b273,0xc718ec9cf1b9b273,0x870eec9cd9319cf1,0x41e2cc27bb1bc273,0x64c78a0e72f2e784,0xe68375c32c273c54,0x709ce50d8009246a,0x5000048d41200a0,0xb41a09b5660256c,0x5e05a8596f834128,0x1628cd0a0bd73c97,0xe47e0b5d82cb60bd,0x7f82d1670f1b7c82,0xc06425d90580c061,0x20bb090550603066,0xed89c1660cddd7b8,0x228a28a0b14a6082,0xb20bb2eb7e591b9,0x4ec7232dca8b94e0,0xf2ebbd939b34305e,0xb9d9a1e37366872e,0xb7d9a1b2cea9d9c5,0x99596437430de20b,0xc59847761f8686c9,0xaf105ce3e5af0d0c,0x176386586878b0e1,0xa1cbb3f39d0f53fa,0x7cfbe7bf3cf907d,0x6bb2f59f73c0fdcc,0xe783bebd85f0673b,0x9cf1e70f2cfc1eb1,0xf0727fc1dcf07abf]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18)))))) (A (A (A (A (s a19) (s a20)) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (A (s a26) (s a27))))) (A (A (A (s a28) (s a29)) (A (s a30) (A (s a31) (s a32)))) (A (A (s a33) (s a34)) (A (s a35) (A (s a36) (s a37)))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 302 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x5356755f41,0xfbecbecbecbeaabc,0xaa9e8341a0d06834,0x1b8da6e339a0cc68,0x341aa3a0d06e34da,0x9fc6d4ddc6734198,0xe36a5e8341c6fd8d,0xc6fdf5c67341a8cd,0x5c95c36cb0daee6f,0xcb737f139bf11f9b,0xf52729a8fa8ba6fd,0xf543e535faa0f2fb,0x2fb2c8d3fe466394,0xc7239646d3f5a723,0x31a6d3de469b91a6,0xfd4dc6fd51fb1bf7,0xdf6371bf7d34f24f,0xdb2c36bb9bf49cd,0xfa4e6fea7e6fc45d,0x96686cb3eb38b32b,0x30a77b29cecb38b3,0x8b30b309cd931e28,0x3c5984f70384e6c9,0x8ce69bf8a0fdf613,0x9a0dd72dee0666e4,0x6f38e939c75dcdfc,0x2e71d1731e21f38e,0x9375d4d73d8efd96,0x54cf74d72ba98f2b,0xa2b3dca7b9546e98,0xe581bb2bad34dcaa,0x33da5fca7b94f703,0xf637ec6e5f7df65b,0xdc0ccbc8be63d961,0xb9d79bfe1cc786e6,0x3e65e63c41d2dd2b,0xd29d27d25d23d21d,0x1fd1dd1bd19d17d1,0x5d13d11d0fd0dd0b,0xd09d07d05d03d01c,0xffcfdcfbcf9cf7cf,0x5cf3cf1c3677e1b3,0xb7999d79d39cf9cb,0x9c79c39bf9bb86cd,0xbd266ce6be6ae69e,0x68e1b33f4999b997,0x993a4cc7c3662e93,0x30f0d98397f97b97,0x797396f96b967963,0x95f95b95795394f9,0x4b94794393f93b93,0x793392f92b927923,0x91f91b91791390f9,0xb9079038ff8fb8f,0x78f38ef8eb8e78e3,0x8df8db8d78d38cf8,0x6c65d2795e31e30f,0x31f31f57f31e2ff5,0x7e2ef31e1babf998,0xb78b3cc78afcc78a,0xb8a78a389f89b897,0x86c49c3757e9398f,0x9bf9bf11f9bf1179,0xbf0dcdfa4e63c43e,0x63c41e63d2731e1b,0xff0f70ef0e70df0,0xd70cf0c70bf0b70a,0xf0a709f09708f087,0x7f07706f06705f0,0x5704f04703f03702,0xf02701f01700f007] := by decide +kernel
theorem a1 : Q 8 [0x6bab7,0xfeadef69af5b5e7a,0xb77dbadadcfeaacc,0x7698f555b6faaed5,0x5aad06abd547abad,0x7034da7beac361e,0xba82d36c9faea835,0x474da0d3674e54e1,0xb65d07a4e83c3741,0xe93a0f99716705f3,0x4d619a6ea6d26d2a,0x334d729a69b49b49,0xb4a8cd31e26d3a9a,0x6351e27b81d3ad2a,0x3d5d68391e32e273,0x960673e53f3cecb9,0xe75dd0796e79d173,0xce1b98f057249359,0x2dae49ac924d7a92,0x6933b6cf24931926,0x3249319a49a63259,0x24d51eaeb64e6e34,0xbf37534c6a365c6c,0x8e6ea834db27b397,0x297fdb2ff61bfdcc,0xe83f87fba9f15f04,0xf659a1b2c82d9c59,0x95984e6cb63b2ce2,0xce2cc2cc27364c78,0x82f164f78381e20b,0x71fb09cc16eb8658,0x4e78a8ce3ca3e71d,0x9738ebbaff2dce3a,0x2e63c55e71c36d7e,0x236b76af6a7119ad,0xc6d3e2369768ff5a,0x1c46cfecee237198,0xdc66371e0dc6cdec,0xcee33db8cf6e34db,0x2fa6d3dcf6a371a5,0xf9ed95d36c9e7b81,0xb8d91cf783819ed3,0x69b53f4d9ecf670e,0x50e1b65b1fb1b86c,0x3693e186f1629e28,0xec5ec4ec3ec2ec1e,0xc0ebfebeebdebceb,0xbebaf835cf5c781c,0xef703bdadfadbc0,0xd6be071b8da9bc6e,0x70337f27f6db6d6,0x9d67db70b6dc4c4f,0xc4dcd358669ba9b4,0x9b4acb9af394d34d,0xa4da4da546698f13,0x69d69369519a63c4,0xf703d5d6a341fb8c,0xb89ce5819b3933cf,0x3a4e79d7741e5b9e,0x745cf3a4e63c0bf5,0xd563f5b75587b4d7,0xaabfdbadaf3f65d5,0x56ab31a8d5ded31a,0xaed55ab7aad06abd,0x4c7abaf5d75d4169,0xb8dfb03f637abad4,0x6838dfa83f4d7c97,0xc36cba0f5dd0786e,0x83d2741e1b9bf027] := by decide +kernel
theorem a2 : Q 16 [0x25fdc9359,0x249ac93192fde49a,0x4bf3926bef926335,0x46498d939926324c,0x66334935464b249a,0xab6df34931b2e366,0xf3556834ff64f67f,0xe5fffb0dfec37fb0,0xda4cb7fb458c784f,0x9a6beb9a6be79b4b,0xe39af7f49b29a69a,0xab3198e977f37155,0xd2aba546698dedde,0xbe93716675c7a556,0x8391d2a334c789cc,0x5783c653f72f70db,0x2c36bb4996c361b0,0xda2c61c25c97a724,0xd64926b249b5e7c9,0x34994924c6498cd5,0x1926341c0c931924,0xaacc66334941926d,0xa692cb8e066da839,0x593d9f7977fed27f,0xb0dfed77ade93fda,0x2e63c23cd358669a,0xf2e6d26d2f1e6bc3,0xca69a6a8e977f34d,0x31a8f135474aae93,0x4c74a8cd31a8dddf,0x13dc0e955ab7d2a3,0x55bad0723c6581e2,0x7396067ce5cf3ce1,0xb9e75da4cb73ce8b,0x9e70dcc784392ede,0x49ac924d6492ece4,0x9a4ba4926324c66b,0xaf926364e6498c92,0x4d24d31a8d924d55,0x9a4b2e3bd9aab41b,0x4d974f7cb7ff61bf,0xda4ff6bb49a4ff73,0x2f57e0fecb2eaecb,0x3eb38b32b30ba7b2,0xe8ecb38a0f165d31,0x9cf141e2cc27b81c,0x27364c67373fc506,0xe3f6139a0dd70cb0,0x9cf1519eb96bce3b,0x2e71d7737e5b9c74,0x5cc78bfce386c973,0x724d64926b24972f,0x24d25d7272493192,0x6355b8f926335464,0x98c9255649aa325d,0x319ccd559a4b2e3b,0xd9aab69b4d974f3c,0xb3ff6e2ffb0dfee7,0x5d270bfdc4eafc5d,0xcd358669ba9b4a8c,0xd79d26b879a69b49,0xb4a8cd31d26e26ea,0xc361d26e27b657a7,0x541c8e9519a63c4e,0x67b707c5a675e55f,0x3cecb9e75dd0796e,0x79c373ce8b16f067] := by decide +kernel
theorem a3 : Q 24 [0x126324d76bac,0x9359aa324d63b819,0x26b24959926b9f7b,0x4934987724924d24,0xd25924db5e66926b,0x6446d2e6dbefac8e,0xce724e8ee8de7365,0x9cd776b2d9cd163c,0xe1bfac8fc8beb6db,0x17e6bd6df65d5fbd,0xf3ed79fd5f1e43cc,0x720f1fef2eecfeb9,0x7ebab77eaa3d4c71,0xef1dfaea0b68f607,0xd7557ff7d507d565,0xf58e731c6f82d55f,0xd8dfbea33a2f86d9,0x61b5da4cb71af19e,0x1b458ef86b926324,0xd6498c9359aa324d,0x72c6c935924c6392,0x4db17e6b34994924,0x934934964936d349,0x67d5ff36d965665b,0x5a4d15d13c36cbb5,0xaeed693b5ccb8eb8,0x679a6c5b9a6ea69a,0x6b25ca69a6d26d26,0xd2f1e698e2be29f1,0x369d69369519a638,0x9f897c5a1d7de9d6,0x9597d5d7efb8cb8a,0x77cb0344743f49a4,0xe66bb4996c368b49,0xa4c73c31c931926b,0x24c649aed75926b7,0x60649ac92623c926,0xd24d3592dd24924d,0x24d25924db4d2676,0xc88d7bcdb5e72cac,0xba98e730da1ba179,0xcd96735ddacb6730,0xd8e385fbaec43c3f,0xc3bfb2caebb02f01,0xe2b7e796595d95d7,0x2795d3dd31c37c33,0xb87b73cad9f2b3fb,0x3baf3aefca7385f8,0x5784f84797df7df5,0x55fd8dcb2ca9df2c,0xe0fe0dd09d07c36,0xcb0dceba4cb61b45,0x8df8dbc17c139263,0x24d6498c935cb1b2,0x4d66a8c935924c0f,0x924ca49a4bb02f01,0xe492692692c926fa,0x692c88d75cd96595,0x97601dffd05d03c3,0x6cb0daed270b0dc4,0xc6bc69c924d64924,0x98c935ea49a48ac9,0x24c6633493496493,0x7534965c7833547a,0xbacd51926364e70d,0xecdd50723645680e,0x60ffb65fed77fb0d,0xd0796ff68bcaf0a7] := by decide +kernel
theorem a4 : R 32 4 (p [0x935acc927524,0xd25d24924d24d259,0x24931926335f1c9a,0x99af1e498d974f26,0xf66ea692cb5fb179,0xba94ca6cba96e95e,0x1b6586c361b5da4c,0xb61b4590387f9263,0x24d7acb7926b3546,0x49add81926b24d6b,0x324991f24d25d249,0x35926b35f5c9359a,0xc324d6cbab926b37,0x53496446c4e6eaac,0xea3ecba739674a74,0x973986ce6bb4996c,0xe68b1ff0f735ace5,0x7d66c359cabaccd6,0xb39178c78b788f88,0x781f61b7fb0cd743,0x6b761f61ac7aafa8,0xbd0d35e53e51d27d,0x23ec6bbb196ec68b,0x1f70ef24935926b9,0xf7d4934987f24924,0xc6498c93198e4fcd,0x24d25924dd4d2597,0x1b4f9aa3d5d66a8c,0x9ad98e4dd939b8e4,0xbcdd5069b64f690e,0x8fffb65fec37fb0d,0xd0796ff68b1ef0e7]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4))))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk B p10u2d0 p10u2d1 36 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem a0 : R 0 1 (p [0x23e45,0xc879071fe3dc778e,0x71be35c678c717e2,0xdc578a713e25c478,0x870fe1dc378670be,0x15c2784707e0dc17,0x82703e05c36cb0da,0xed265b0da2c07807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [9]⟩, ⟨.not, [7]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872034942181441620 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127556__k13

open PEqualNP.Outside.V_meta_127556__k13 in
theorem PEqualNP.Outside.V_meta_127556__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872034942181441620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872034942181441620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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

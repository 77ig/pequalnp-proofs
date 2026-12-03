import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130090__k13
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
def target : Nat := 14757450822959696394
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
    have cert : Matrix.binateCliqueM (rootState 7 u).words 49 (rootState 7 u).bin = true := by
      change Matrix.binateCliqueM roots 49 7 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 1) (xs := [33, 41, 57]) run (by decide +kernel)
    have two : successiveDrops target 1 [33, 41, 57] = 2 := by decide +kernel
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
def B : Codebook := ⟨[], #[0x7,0xb,0x13,0x23,0x43,0x83,0x107,0x87,0x47,0x103,0x8b,0x10b,0xf,0x4b,0x27,0x63,0x20b,0xc3,0x93,0x123,0x17,0x183,0x143,0x113,0x33,0x504040,0x203,0x1b,0x1440004,0xa3,0x213,0x39a6180,0x207,0x155c70c,0xda6180,0x187,0x18b,0x2b,0x1545924,0x39a6104,0xc7,0x504080,0x53,0x759440,0x283,0x3db6590,0x303,0x25b4d24,0x243,0x659440,0xd25840,0x38a6104,0x2183040,0x403,0x39a4504,0x21a4d24,0xa7,0x1840004,0x459440,0x38a6180,0x1c3,0xa69840,0xcb,0x10f,0xb3,0x223,0x8f,0x145870c,0x2181440,0x1441824,0x147,0x38a4504,0x193,0x1841458,0x117,0x163,0x1441868,0x504048,0x70c248,0xd248a0,0x155c504,0x3cb6590,0x30b,0x3db4d24,0xe3,0xdb6590,0x39a4d24,0x559440,0x75d544,0x869840,0x1da4504,0x2159440,0x1443080,0x31ce388,0x1a3,0x3145924,0x97,0x1da4d24,0x3cb4d24,0x67,0x2591440,0xd3,0x55d544,0xfae388,0x21cb040,0x144820c,0x70c288,0x1841480,0x23cb040,0x383,0x506180,0xd25848,0x31a6180,0x38a4d24,0x37,0x313,0x14b,0x1440080,0x31ce30c,0x127,0xd24840,0x9b,0x19a6104,0x31ce180,0x1db4d24,0x1db6590,0x2104040,0x4f,0xab,0x19a6180,0x1da6180,0x2359440,0x30ca388,0x35b6590,0x11b,0x41458,0x41868,0xd25804,0x1868a2c,0x194555c,0x230c758,0x3cb4504,0x3db4504,0x28b,0x825944,0xd24880,0x2181448,0x2183048,0x2590504,0x121,0x1d5c70c,0x30821a4,0x31a6104,0x39b6590,0x1f,0x2f,0x20c75c,0x65d544,0x825840,0x82594c,0xd24868,0xe59440,0x3041824,0x3082104,0x35de798,0x25,0x45,0xc1,0x133,0x2c3,0x61a4,0x430c8,0x481440,0x4821a4,0x4830c8,0x824da4,0x824db4,0x1546104,0x15471cc,0x184820c,0x1c78f2c,0x23a8e78,0x2590404,0x3041c78,0x38a0824,0x3da4504,0xd,0x343,0x455c,0x14438a0,0x1445924,0x1458504,0x1840080,0x1868824,0x18a6180,0x1c5870c,0x1ca4504,0x1ca4d24,0x1d7cf2c,0x34da798,0x39a6190,0x3da6104,0x3b,0x61,0xa1,0x153,0x20e3cc,0xe69840,0xf2caa8,0xfbe798,0x14418a0,0x14430c8,0x154c70c,0x154e30c,0x155e388,0x1841490,0x18a6104,0x1924ca0,0x1924cb0,0x19a4d24,0x1c78ea8,0x1ca1840,0x1ca6180,0x1cb4d24,0x1cb6590,0x235d544,0x238b040,0x23acf2c,0x23cf144,0x2559440,0x3080004,0x3080504,0x30ca30c,0x31ce3a8,0x3490504,0x35de590,0x38a2180,0x2d,0x35,0x57,0x77,0x85,0x91,0x12b,0x141,0x61cc,0x504248,0x70e388,0x145c504,0x1480004,0x1545824,0x1546180,0x155870c,0x1840490,0x1843080,0x1944504,0x19a4504,0x1c78ca0,0x1c78d24,0x1c7cd24,0x1dac70c,0x2104558,0x215d544,0x21a0c78,0x21cf144,0x25a4d24,0x25b0c78,0x30a6180,0x30ca180,0x30ce180,0x314e30c,0x315c70c,0x31a4504,0x31ce1a0,0x3459440,0x3490404,0x34925b4,0x38a2104,0x38a4548,0x38a6148,0x38a6190,0x38b6590,0x39a6590,0x39ae30c,0x3cb2590,0x31,0x5b,0x6b,0x281,0x404040,0x404080,0x70c280,0x7cb040,0xca2180,0xca6180,0xd24480,0xda2180,0x145860c,0x1544504,0x1547080,0x155e180,0x15a4504,0x15a4d24,0x15a6180,0x15ac70c,0x15ce180,0x18a4504,0x18a4d24,0x1904580,0x1da4580,0x1dacf2c,0x21b4d24,0x27bcf2c,0x3040004,0x304a30c,0x3080824,0x30a6104,0x314c70c,0x31ce104,0x31ce798,0x34b6590,0x34da590,0x34de590,0x35a6180,0x38a1840,0x38ac70c,0x38ae30c,0x39a450c,0x39a4d04,0x39a610c,0x39a6188,0x39ac70c,0x3db6180]⟩
def E : Array Nat := #[0xfffffffff0f0f0f0,0xffff0000ffff,0xccccffffccccffff,0xaaaa0000aaaa,0xffffaaaaffffaaaa,0xcccc0000cccc0000,0xffffffffffff0000,0xffff00000000,0xffffffff,0xffffffffff00ff00,0x5555555555555555,0xff00ff00ff00ff,0xf0f0f0f,0xf0f0f0f0f0f0f0f,0x3333333333333333,0xffff5555ffff5555,0x3333000033330000,0xaaaaaaaa00000000,0x8888aaaa8888aaaa,0xaaaa0000aaaa0000,0xcccceeeecccceeee,0xccccffff00000000,0xffffccccffffcccc,0xffffffffaaaaaaaa,0xffffff00ffffff00,0xffffffffcccc0000,0xffffffffff000000,0xff000000ff00,0xff000000ff000000,0xffff000000000000,0x555500005555,0x5555ffff5555ffff,0xff00ff00ff000000,0x333300003333,0xff00aa00ff00aa00,0xaa00aa00aa00aa00,0xff55ff55ff55ff55,0xffccff00ffccff00,0xff00ff0000000000,0xffffffffffff,0xffff,0xffffff00ffffff,0x55555555ffffffff,0xfffffffffcfcf0f0,0xccccffffcccccccc,0xffffaaaa00000000,0xaa00aa00aa00aa,0xffffaaaaf0f0a0a0,0xfffffffffff0f0f0,0xccccffffcccc0000,0xff00ffaaff00ffaa,0xff55ff5500000000,0xfffffffffff0fff0,0xcccc8888cccc8888,0xcccccccccccc0000,0xffaaffaaffaaffaa,0xffffff00ff00ff00,0xffffff00ffff0000,0xfffffffff0f00000,0xf0f0f0f0,0xeeeeaaaaeeeeaaaa,0xfafafafafafafafa,0xffff0000ffffffff,0xfffff0f0fffff0f0,0xffffff55ffff0000,0xffffffffaaaa0000,0xffff00aaffff00aa,0xffffffff0000ffff,0xffffffffcccccccc,0x3333ffff3333ffff,0xaaaaaaaaa0a0a0a0,0xccccffccccccffcc,0xf0f0a0a0f0f0a0a0,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffff0000f0f00000,0xff550000ff55,0xff00ff00000000,0xccccaaaaccccaaaa,0xcccccccc00000000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xfcfcf0f0fcfcf0f0,0xffffaaaaff00aa00,0xfffffafaf0f0f0f0,0xfffffffff0f0a0a0,0x55550f0f5f5f,0xaaaa00000000,0xaa00aaaaaaaaaa,0xffaaaa00ffaaaa,0xf0f0f0f00000000,0x5555ffff00000000,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaaaaffffaaaaffff,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccccc00cccccc00,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f0fffff0f0f0f0,0xf0f0fffff0f0ffff,0xfafafafaf0f0f0f0,0xfcfcfcfcfcfcfcfc,0xff00ff00ffffffff,0xfff0f0f0fff0f0f0,0xfff0ff00fff0ff00,0xffffaaaaaaaaaaaa,0xfffff0f0f0f0f0f0,0xffffffaaff00ff00,0xffff0000f0f0,0xff00ff00ffffff,0xff00ffffffffff,0xffffff00fff0ff00,0xfffffffffffff0f0,0xaaaaaaaa,0xcccc0000cccc,0xf0f00000f0f0,0xffff0000aaaa,0xa0a0aaaaa0a0aaaa,0xaaaaaaaa0000aaaa,0xaaaaffff00000000,0xccccc0c0ccccc0c0,0xf0f0ffff00000000,0xfaaafaaafaaafaaa,0xfafaaaaafafaaaaa,0xff00ffff00000000,0xff00ffffff00ffff,0xffaaaaaaffaaaaaa,0xffaaffaaaaaaaaaa,0xffaaffaaff00ff00,0xffffaaaaffff0000,0xffffffff55555555,0xff00ff,0x5555ffffffff,0xaaaaaaaaaaaa,0x555555555f5f5f5f,0xf0f0f0f0ffffffff,0xf0fff0fff0f0f0f0,0xff00ff00f000f000,0xff00ff00ff00f000,0xffffffff0f0f0f0f,0xffffffffaa00aa00,0xffff0000,0xaa0000ffff,0xff0000ffff,0xff00ff00ff00,0xffff000fffff,0xffff0f0fffff,0x33ffff0033ffff,0xaaaaaa00aaaaaa,0xff00aaffffaaaa,0xffffff00000000,0xaa00aaaaaa00aaaa,0xbbbbaaaabbbbaaaa,0xcccc4444cccc4444,0xccccccccc0c0c0c0,0xccccfcfcccccfcfc,0xccccffffccccfcfc,0xfcfcfcfcf0f0f0f0,0xff88ffaaff88ffaa,0xffcc0000ffcc0000,0xfff0fff0f0f0f0f0,0xffff0000fff00000,0xffff0000ffffaaaa,0xffff00aaffffaaaa,0xffffffff33330000,0xffffffffa0a0a0a0,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xfffffffff000f000,0xfffffffff0f0ffff,0xfffffffffafafafa,0xfffffffffcfcfcfc,0xaa000000aa00,0xaaaa00aaaaaa,0xffff00005555,0xffff0000ff00,0xffff00ffffff,0xaa00aa0aaa0aaa,0xff00fff0f0f0f0,0xaaaaaa00aaaaaa00,0xaaaaaaaaa0a0aaaa,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaaa0000,0xcc00ff00cc00ff00,0xcccc0000ccccffff,0xccccccccccc0ccc0,0xccccccccccccc0c0,0xccccff00ccccff00,0xccccffffccccffcc,0xccccffffcccfffff,0xeeeeeeee00000000,0xfafafafa00000000,0xffaaffaa00000000,0xffaaffaafaaafaaa,0xffaaffaaffa0ffa0,0xffff0000ff000000,0xffffaa00ffffaa00,0xffffaaaafafaaaaa,0xffffffff0000f0f0,0xffffffff0000ff00,0xaa0000aaaa,0xaaa00000aaa,0xfff00000fff,0x33330000ffff,0x33ff000033ff,0x3f3f00003f3f,0x55550000ffff,0x777700007777,0x888800008888,0xa0a00000a0a0,0xaaaa0a0aaaaa,0xeeee0000eeee,0xfaaa0000faaa,0xfafa0000fafa,0xffaa0000aaaa,0xffaa0000ffaa,0xffcc0000ffcc,0xffff5555ffff,0x22aaaa0022aaaa,0x55ffff0055ffff,0xaa00aaffffffff,0xff00ff0fff0fff,0x505ffff0505ffff,0x1111ffff1111ffff,0x3333111133331111,0x3333bbbb3333bbbb,0x4444555544445555,0x7777555577775555,0x8800aaaa8800aaaa,0x8888aaaa00000000,0x8888ffff8888ffff,0xa8a8aaaaa8a8aaaa,0xaa88aaaaaa88aaaa,0xaaaaaaaa8888aaaa,0xc0c0f0f0c0c0f0f0,0xc0c0ffffc0c0ffff,0xcc00ffffcc00ffff,0xccccececccccecec,0xcccceecccccceecc,0xcccceeeecccccccc,0xccccffff0000ffff,0xccccffffcccceeee,0xeeee0000eeee0000,0xeeeeffff00000000,0xeeeeffffeeeeffff,0xf0f0fafaf0f0fafa,0xfafa0000fafa0000,0xfcfcffff00000000,0xfcfcfffff0f0f0f0,0xfcfcfffffcfcffff,0xff00ffffff00ff00,0xffaa0000ffaa0000,0xffccffff00000000,0xffccffffffccffff,0xffff0000aaaa0000,0xffff5555ffffffff,0xffff8888ffff8888,0xffffc0c0ffffc0c0,0xffffcc00ffffcc00,0xffffccccffff0000,0xfffff000fffff000,0xffffffff0000aaaa,0xffffffffccccffff,0xffffffffff00aa00,0xccccffff,0xaa00000aaa,0xff00000fff,0xffffffffff,0x333300003f3f,0x3333ffffffff,0xaaaa0000a0a0,0xaaaa000aaaaa,0xf0f0f0f0f0f0,0xff000f00ff00,0xffaa0000faaa,0xffff0000cccc,0xffff0000fafa,0xffff0000fff0,0xffff0505ffff,0xffff0f0f0000,0xffff3333ffff,0xffffffff0000,0x550055ffffffff,0xff00aa0fff0aaa,0xff00ff00ff0fff,0xffffff00f0f0f0,0xf000f000f0f0f0f,0x11111111ffffffff,0x33330000ffffffff,0x3333ffff33330000,0x50505050f0f0f0f0,0x555555555555ffff,0xaaaaaaaaa8a8aaaa,0xcccc5555ccccffff,0xcccceeeeccccecec,0xccccffffc0c0f0f0,0xccccffffc0c0ffff,0xccccffffccc0fff0,0xccccffffccc0ffff,0xccccffffccccfefe,0xccccffffccccfffc,0xf0f0fafaf0f0f0f0,0xf0fffffff0f0f0f0,0xffccffffff00ff00,0xffff0000cccc0000,0xffff0000fafa0000,0xffff00aaffff0aaa,0xffffcccc00000000,0xffffccccffffc0c0,0xfffff0f000000000,0xfffff0f0ffff0000,0xffffff0000000000,0xffffff00fffff000,0xffffffff0000a0a0,0xffffffff0000aa00,0xffffffff0aaa0aaa,0xffffffffc0c0f0f0,0xffffffffcc00ff00,0xfffffffff0f0fafa,0xfffffffffcfcffff,0xffffffffffaaaaaa]
def p8u4d0 := pageBank E 12 1 9 #[0x1fc]
def p8u4d1 := pageBank E 11 9 13 #[p [0x3dc9fdcbecbf6,0x57bcddf76ffd77f3]]
def p8u4d2 := pageBank E 10 42 22 #[p [0xf04fabc1,0x2eaf017abc056af0,0x66abc1dca105f4c0,0x21f3b04fcac12f2b,0x17cac0572b066ca,0xc1dd2b07f88001fa],p [0x2025cc81,0x37a2049e8005fa10,0x666f013bac04aeb0,0x5bac014eb813dae,0x4b6b805dae0156b,0x8199a107f2c023eb],p [0x6f6c4,0x12db004fe8405db0,0x1fac009f3204fe8,0x812fa10156cc056b]]
def p8u4d3 := pageBank E 9 82 31 #[p [0x182fc56020,0x4fc6c040978882c0,0x55230580ac400b01,0x7c44160cc9004019,0xb200803ba560e017,0x444160fe100401fe,0x2005847c560f0178,0x400001ed000005f9],p [0x7813c5e020,0x4fa441e02a578080,0x96200780bd220f06,0x6280220cd500441d,0xca005837a4001087,0x4c00004f9082c12d,0x2008027e401004bc,0x841602e900400572],p [0x183b9400e0,0x274b80409ec98380,0x54ae01012a400e01,0x76781809ccf03005,0x990078379400108f,0x2c00003f5083c12c,0xa008827d401104ba,0x841e02e50044056a],p [0x202026e46020,0x49a8808093900040,0x5da001027f200c06,0xe68418094d083005,0x9a0018335400c026,0xcb00409dc8830051,0xa30600a55802024c,0x80000ded00241ada],p [0x80f960030,0x15a800011f500040,0x9d3001012e400008,0x7c8404096d000c13,0xea002027e400304b,0xa8008097900081b5,0xa10180a962020254,0xc404092d1808136a],0x2096d00081bda]
def p8u4d4 := pageBank E 8 62 37 #[p [0xc1,0x60970c060b015080,0x10580ba200840199,0x20001c04e88060b0,0x7704010803f84000,0x3c09e10041611e10,0x305f860b0780b,0x820803c056102c22,0x2b0800010176400,0xfd20000009f1],p [0x42,0x202a50020f027080,0xf02027c307808094,0x20041e02e4802110,0x6628000183b92000,0x401bd20000204e90,0x21004b480002027,0xe2058081bd100420,0x2a90020305f0a0b,0x1025a20182c13e1],p [0x41,0x804c94180204a640,0x306027520601013b,0x180c180285418020,0x2448030702792070,0x1013d1000040dec8,0xc06e640307033,0x1207030099100022,0xde50000101f2801,0x8825940000c13e9],p [0x1837940080c054,0xa0000211e5000040,0x6f480101012a4000,0x421d20040609650,0x20404b480301036,0x94010101b5280c04,0x92540404049480c,0x1037320080c198a]]
def p8u4d5 := pageBank E 7 14 37 #[p [0x30603712060101b9,0x180c180944c18040,0x4a44000183792000,0x101bd100c160de0c,0x60b04b040107813,0x820080c17c18401e,0x2a0c16110150400,0x80f920000409d1]]
def p9u3d0 := pageBank E 12 1 9 #[0x1fb]
def p9u3d1 := pageBank E 11 22 14 #[p [0x37aeffba,0x7ecbf34fe92fa17e,0x857a67e99ba77e9d,0xda7fe9fea5fe97f2],p [0xf7ecf,0xfb57ec3fb0f6e5fb]]
def p9u3d2 := pageBank E 10 150 26 #[p [0x87e80,0x4bfa0b04fe42c05,0xf91e05fc81c17f20,0xa05fc80417f20105,0xf4a1417f20605f88,0x5c17f21005fc8002,0x1f22505fc82c05f1],p [0x1e07fa81,0xc1fea0a07fa8041f,0xea0107f28481fea1,0x407fa8141fe20f08,0xfa80023ea0f017a4,0x2817fa0105f68481,0x7f20042fe85017f2],p [0x1e077681,0xc1dda0a07768481d,0xda0e2df68011dda0,0x6077285c1dda1407,0x768141dd20e01764,0x3819d90107f685c1,0xfea0008fe83c05f9],p [0xc04fe43,0x5f91e066e81c19,0xba01066e804199a1,0x2066e8309dba0606,0x6a85c19ba14066e8,0x1419b20c17ee8041,0xdda002dfe83805f9],p [0xa015e80,0x4057a01015684805,0x7a02045e910057a0,0x3015e80c056a0202,0x5e808097200017e4,0x2819ba0106768009,0xdfa05067c8005ffa],p [0x2047e80,0x11fa00227e81805,0xea06015a85c057a1,0x4015e81405f20501,0x5c80007fa03017a8,0x7ea00027e8080,0x9f200027c80813f9],p [0x1704be85,0x12fa0504bc82520,0xfa3f04be9a412fa0,0x91e36a2812fa093a,0x3e878057a07017e8,0x1c057a0a017e8040,0x5fa01017684805fa],p [0x104f680,0x412fa0104b684812,0xfa0604fa85c13fa1,0x404fe81413f20048,0x7e8007ffa0034fe8,0x2479da001e768011,0x5fa003a7e81812ea],p [0x6f680,0x57fa07037ac040d,0xcb00237a8042fdb0,0x117e80429db0010,0x7e8280bf30102f4c,0x140de3000ffc8781,0x2fa0704be82812fa],p [0x147e8,0x53fa00437e8001,0xbfa0700b6c041bda]]
def p9u3d3 := pageBank E 9 290 35 #[p [0x1a02fe4142,0x505ec8044a0be903,0x82c05f10a0580be2,0x20b017c4041602e,0x8c282c05f10b0102,0x3e20c0b017840020,0x2f89282c05f1000,0x182fe2060b017840,0x60bf0800083ff1],p [0x70082da4000,0xb3a7c41c0c0bf100,0x81817c2010b82fa4,0xb117c404200be,0x90002c09f1000384,0x3e4000a087c80002,0x10f90000421d2000,0x8273c40010037880,0x2004f88000009f1],p [0xd3f4000,0xa12ee8000225ed05,0x2c12f90105825b2,0x1004fe4004a09f,0xc8000057f90a0580,0xbf2020b017644816,0x2f88021405f9001,0x280bf2000305fa40,0x20fc8002c53f1],p [0xa0780bd2020,0xf017a4041e02e489,0x3c05e90f01023d2,0xa0f01784002202f,0x48003c09e90f0101,0x3c2000f02784008c,0x2f48002c1bd9010,0xa02fa40000087c80,0x210ed0000009f9],p [0x1003fd2140,0x507f88040a0fe100,0x83c23ca000183fd2,0x708fa8001411f,0x50000423ea000084,0x794001208fa8014e,0x11f50001423e2004,0xd847c4000308fa40,0x3f48383c05e9],p [0x7013b21c0,0x202744001c04e885,0x381999000713bb2,0xa0e06744001c2fe,0xc8085c1fca000004,0x7d4000108f680000,0x3fc8083c05d9000,0x7813e20000117e41,0xc020f65008501fca],p [0x1003bb2140,0x507748011c05e902,0x8181dc2070700bb2,0x140e01764481c02e,0xc8716c05d9004700,0xbb21c0204764001c,0x8ec8303805c9050,0x700ba20003077640,0xc1c02e48000c1dc9],p [0x10b83334021,0x406668040a0cc902,0x8309db2050303344,0x20c17e6800860cd,0xd0000003da010700,0xbb2005b017e40006,0xef48003809f1000,0x70a3b2002b077641,0xc0c0ee50003845d9],p [0x106025b20a0,0xc04fc4005e09fc80,0x83005d9002700bf2,0x3067a4005e02f,0xc8003009f100060a,0x772000c06ee41c02,0xc4d008301b99000,0x603732008b066681,0xc0c0cd500818198a],p [0x80bb2001,0x2017e4000408fc80,0x11f9000300bd2,0x5017c4000602f,0x48000809f1000603,0x7b2000045f68280a,0xcd90081419d2000,0x293be4000a17ee80,0x22fed0000087fa],p [0x10180ad4020,0x3015280c2c02b501,0x848056a0301022d4,0x61301588040404a,0xd050080972010101,0x2e40202025480810,0x4b9018080962150,0x1012c40007017e40,0x1402fc8000405f9],p [0x2048f3b2000,0x21e764011402fc80,0xc13f90301027d2,0x304fa4000809f,0xc8101013f1000202,0x7e200023a7e40004,0x29fc8000051f9010,0x1020b40002485e40,0x40602ad0500c056a],p [0x1813c4000,0x7027c8001404f900,0x409f20000813a4,0x602788002a04f,0x10380812f9070102,0x4f2020204f640810,0x97c8002012f9060,0x1027d20a0204fc40,0x7e02fc801a405f9],p [0x10180b94000,0x3047a8140602b100,0x1c07ea000500fd4,0x101fa8000203e,0x50000c2dea000184,0xbd4000501f880006,0x13f10000409da070,0x1012e40202027480,0x1004f9030080962],p [0x10300b94000,0x1fa8040c02a500,0xc056a010b80ab4,0x21401568040a02e,0x90001411f2000001,0x3e40a0601588280a,0x2b9008140552050,0x1022e40002025c80,0x203ed0380c056a],p [0x503025c4001,0xf04bc4147e097902,0x9a412f205048f1a4,0xa504be8000486f,0xc800081bf9070080,0x9b40e01011680404,0xdec800081bd9001,0x580bf20202043680,0x2086d03818056a],p [0x703025d4020,0x604b28042e096d00,0x8813f9010a025b4,0x2004fe4280a097,0x90081412d2050302,0x7c4001f04fc40002,0x3f6d000147ff2000,0x29a7e4000104b680,0xa3ce9000014bfa],p [0x30a7d40e0,0x10332c000c0de500,0x1c8dea000091b94,0x1706f68000222e,0xd000501bda000088,0x3b40005437c8000a,0xde9008140dc3000,0x291bc4000a0ffc80,0x21fe9000183fe2],0x2296d0001c1ada]
def p9u3d4 := pageBank E 8 286 40 #[p [0x2c9bf100080c,0x17d110182c05c100,0x182c11e100380c17,0xe100500c17e10008,0xc17e100080c17c1,0x185817e104280c,0x17e100004007e101,0x280c17e100000dcb,0xe10008083fd10000,0x203ff100000c3fe1],p [0x1809e1000054,0x9e100010417f200,0x8d016d270082c04,0xd100002d63f11058,0x810d170302c0561,0x10302c05c100000c,0x17e1003840057100,0x84005d100801805,0x6101a02c05f1a128,0x2c05b111282c05d1],p [0x29417f100302c,0x53e170081816c200,0x82c45d100082c09,0xd100004053f10038,0x420d200084139c2,0x8400dc2000840,0x9d100027009e100,0x402be100001c09,0xf100002809f10000,0x409f100000409d1],p [0x84012d90000d0,0x12f900089412d900,0x163f90000d005,0xf900509405b90008,0x9405d90000009bf9,0x500c17e900080c,0x17c900184817e100,0x21407e900009407,0xe900000441d90000,0x9f100082c52d1],p [0x782009e100383c,0x9e100503c09e100,0x83c09e100083c09,0xc100004409e10003,0x9009e100091805c9,0x11809e1000004,0x21d20000401bd900,0x409d900000083,0xfa000001bff90000,0x468da0000941bd9],p [0x2807e9000004,0x7e900000407c900,0xc2de900000c25,0xe900001407e10000,0xc27e170083c04c9,0x10780810c910283c,0x5c100003c09e100,0x3844056900084405,0xc900284405610008,0x3c09c910780809c1],p [0x423ca000004,0x7d900083c09d100,0x445d900000007,0xe90008801fc90008,0xc1fc900380422ca,0xa9c22ca000814,0x23c2000a6c23c200,0x80c23c900029c07,0xe900004c23e10000,0xd37e100001c07e9],p [0x1838b7c9000238,0x7c900280c1dc100,0x184c1dc100702009,0xd100183809c10038,0x3809d100503809d1,0x716c09d1000238,0x9d100303809c100,0xa83809c1a0283819,0x910028389dd10050,0x385f9900010c1dd9],p [0x90c199a000030,0x9bb900000405d900,0x80c1dc900000cb7,0xe900083809d10001,0x6c09f100000c1dc9,0x283811d1000038,0x9d1503038054100,0x183811c900380c1d,0xc900500c1dc90018,0x581dc90018481dc9],p [0xc9de90008bc,0x5d900000c5fe900,0x83009d100013809,0xf100083052990038,0x301a990004841999,0x303053a9700818,0x188a0030301b8900,0xb8301b9900a0301b,0x990028301b911028,0x1819820060bc1b99],p [0x81405d1000014,0x11f100080c05c900,0xc11e900080809,0xd100002009f10000,0xc09e10028301bd1,0xbc1bd9000028,0x87ba00000487da10,0x283012d10008bc12,0xd900010c13f90002,0x2c05d900080c19c9],p [0x1079d1000228,0x9f100a81013e100,0xce9e900000c53,0xe900001053f11018,0x58044a101808104a,0x10184c0542101020,0x852101808094210,0xa808094200380404,0xd900080810d90000,0x410d900081805c9],p [0x280c13e10000fc,0x7e90001a407e900,0x182479c900000c79,0xc900022807e90018,0x4c13e100000e17e9,0x7010101271004010,0x12f100181013e100,0x81013d100301013,0xe10000fc09f10001,0xa409f100202479d1],p [0x101bf1003804,0x8d20008101bd100,0x101bd100081809,0xc200085409c20003,0x8c09e17030081269,0xc13e9002820,0x12f100001013f170,0x1808126900182012,0xe900380c12e90008,0xc13c900185812e9],p [0x80c1bc900000c,0x1bc900080c2cca00,0xe47e900000c57,0xe900081407c20008,0xc27c200000dcde1,0x101bd9700808,0x8520010101bd100,0x82008d210300809,0x4200380c09620008,0xc09c20000110df1],p [0x80c054a002808,0x1bd100081410d200,0x409d210281805,0x420028081b511028,0x810520008080952,0xc1bd970080c,0x44a0018081bc900,0x80c10ca10280c05,0x4200000d0de90000,0xc1be900380406ca],p [0x307c13e1000814,0x7ed20000fc3ff100,0x307c12e101f87c12,0xf103487c12f100f8,0x2478d10002c412f9,0x38081ad9003808,0x1a590010201ad900,0x201ad970081804,0x4a0030081bc90000,0x407ca0030081b49],p [0x177ea00,0x81852ca0038181a,0xca00000249ea0038,0x48cca0000881bd9,0x801bd9002818,0x1bc20008148dc200,0x7c1bd10008183f,0xc210281812c20050,0x7c12f100087c12d1]]
def p9u3d5 := pageBank E 7 100 48 #[p [0x10801805410002,0x82c05710011a02c,0x4d10000502c9bb1,0x82c9bd10010,0x182c10c10070080c,0x16c10010185816c1,0x384007610000,0x84007c10001a00c,0x17e100a1280c17a1,0x11280c17c10000,0x80dcbc100000820,0x3ed10000080c3fc1],p [0x509407a90000,0x89407c900000004,0x9d1000002ec17e1,0x10302c52c10000,0x84052d100000a70,0x9c1000008402bc1,0x380408d10000,0x81809c100000854,0x9c10000002d23f1,0x90416d2e010,0x302c04410000080c,0x17c1007008400451],p [0x10284405410010,0x782008c10070083c,0x8c1000038440961,0x84409c10000,0xb9009c100000918,0x9c10000000123f9,0x482da0000,0x5bed9000000d0,0x1ad9000001040579,0x8d004d90000,0x289bb900000004,0x9bd9000000d007e9],p [0x10303052890070,0x30301a8900503030,0x1b81000218301b99,0x8309b990000,0x510c1d9900000004,0x7c900000a9c06c9,0x84c23c10000,0x80d37c100003804,0x6c90000080c2cc9,0x81407c10000,0x80c27c10000083c,0x9c1007008440449],p [0x70080c08420000,0x18101bc100003010,0x1bc10000a8101bc1,0xb8c09c10070,0x1810126100000814,0x10d10000080c10c9,0x82008d10000,0x80c09c10000010c,0x1bd90000090c12d9,0x22c07c90000,0x80c5fc90000022c,0x9d1000002ec19a9],p [0xc1bc90000,0x28201ad100000010,0x1bd1005030081b41,0x5010201a510070,0x18081a4900001820,0x1ac9005018081b41,0x380c1ac90000,0x18581ac90000280c,0x1bc10000184c1bc1,0x80dcdc10070,0x10101a5100004010,0x1ad1006010101b41],p [0x307c1bc10010,0x307c12c1000008fc,0x3ed1007030081a49]]
def p9u3d6 := pageBank E 6 12 39 #[p [0xe0302,0x34820184d06e638,0x422042080000522,0xd900120808b20004,0x101da40046803648,0x82d22d12410580,0x8a3c021001904104,0x60bb091a00c16c1]]
def p9u3d7 := pageBank E 5 2 37 #[p [0x1,0x2080c932080c1641]]
def p10u2d0 := pageBank E 12 1 9 #[0x1fa]
def p10u2d1 := pageBank E 11 34 16 #[p [0x29fa0bfa0bf2c9fa,0x97fac3fa95fa49fa,0x71fac1fad1fabdfa,0x7dfabbfac7fa05f9],p [0x4ffa15faa5fa03fa,0x3daa1fa8bfa25fa,0x31fa3bfa33faa3fa,0x81fa0dfa0dea2ffa],0x3dfa0ffa]
def p10u2d2 := pageBank E 10 241 26 #[p [0x5e017e4f,0x805f9023b7e59805,0xf95d017e58c05f90,0x23afe40c05f90001,0xfe40c05e90001fa4,0x809f900027e4080,0x9f100027c57c05f9],p [0x6017a45,0xc05f914017e41405,0xf905017c59005f94,0xb017e58405f94a01,0x7e49005f938017e4,0x839f9000e7e6000,0x5f960017e5a005f9],p [0xa017e54,0x805f901017e40405,0xd950017e51405f91,0x2017e46005f90204,0x7e40011f944017e4,0x7405f919017e5440,0x5f940017e41805f9],p [0x1347680,0x4bdda00547e8287d,0xfa00617e8047dda3,0xe097c801f3fa012e,0xf680207fa0131f68,0x183fa007afe8780,0x5f907017e49c05f9],p [0x1257680,0x145fa05257c82849,0xba0112768011ffa0,0x6127a81449f20063,0xfe80187fa0a1c7e8,0x471da007f7e804c,0x1da0054fe80209fa],p [0x50efc86,0x40bf20528fc8140d,0xf205037885c0bf20,0x1327680157fa0083,0xfe800fbf2001afe8,0x497da0525fc804c,0x3da00557e8020bfa],p [0x1b7a81,0x43bfa05037a8145d,0xf2050f7c81c0bf20,0x513fc8280bf20529,0x7c8040bf20102f48,0x14a1f20511fc8144,0x7b20524f48146de2],p [0x70a7e82,0x829fa010a7e80429,0xda420a7e80085fa0,0x60a7a85041f90010,0x7e4005dfa0513fe8,0x280bfa0102f68142,0x5f20011ee80093da],p [0x6097a86,0xdea1d037a8640d,0xea40037a8980daa5,0x303728f40de2009b,0x7e81c2ffa0a0bfe8,0x42ffa010bf685c2,0x5fa17117e40045f9],p [0x3dfa81,0xc0dfa0103769140d,0xea000d7e80034fa0,0x136e800a7da001e,0xfc8780dea07037a8,0x280dea01037a8040,0xdca1a037a8680cea],p [0x40fc80,0x55f9009d7e81c33,0xfa0a0cee80433da0,0x317a8016dfa190e,0xee804a3da001dfe8,0x76fa0035ee800f,0xdf2009c7e80481da],p [0x427e80,0x107fa670976800cf,0xda1215fe40057f90,0x80fe8604ffa0a0c,0x7e80431da18097c8,0x37fa000dbe8043,0xbda180efe800d5da],p [0xae00f680,0x48fdaad00f68043d,0xda0700f681c02da0,0x113f682803da0128,0x768020dfa0050768,0x267fa0722be8048,0xbda0a097e80425da],p [0x51f680,0x105f20038fe4298d,0xfa00637e82971fa0,0x7053e80273fa0026,0x7e81c02fa0129768,0x499da7300f68051,0x9da3500f68053bda],p [0x1cee9b,0x43dda0036f69b03d,0xf200367c87851f90,0x147e41c43ba0010,0xee81c6fea001bfa8,0x173fa070f7e81c3,0xd7a070f3e80075fa],0xe43dba]
def p10u2d3 := pageBank E 9 604 36 #[p [0x18409f10012809,0xf1000115ff1000cc,0x9f10018009f1001,0xa009f100011a9f10,0x3e009f100011a7f,0x10005409f1000540,0x9e10097c05d9001e,0x805f90017c11f900,0xcbfe90017c09f1],p [0x409f10000409,0xd10014009f100114,0x9f100010b1f1004,0x2009f10007409f10,0x6409f10014409f,0x10010009f1000180,0x9f10001809e10005,0xc09f10001409f100,0x19009f10012c09f1],p [0x1405f10007009,0xf10020009f119808,0x9f1001d809f1001,0x9809f1001d409f10,0xc09f10180809e,0x10000c09e10a8080,0x9e10007809f10001,0xc09f10009c09f100,0x2809f10014809f1],p [0xe009f10017809,0xf1000f809f100174,0x9f10018c09f1000,0x5409e9000002be90,0x380809f10500809f,0x10080809f1008080,0x9d10102009f10002,0x9f10011009f101,0x10b1f10300809e1],p [0x900809f10002009,0xf900008b1f9000cc,0x5f90000c09e9000,0x5405e90001c09f90,0x2809f90000409f,0x90000409d9000480,0x9f10006009f10000,0xb1f90001809e900,0x5009f10009009f1],p [0x1407e10019007,0xe90012c07e90000d,0x75e90040007e9000,0xc49e9000e007e90,0xddbe9003f007e,0x90000cbde9000f80,0x7e90000c27e90000,0xc27e1003dc07e905,0x809f90080809d9],p [0x9c07e90002807,0xe90014807e900004,0x7e90000407c9000,0xc2de90042407e90,0xc25e90006007e,0x90007407e9000640,0x7e90014407e90010,0x7e90000c0de900,0xc29e90001407e9],p [0x80c05e90080c05,0xc90185805e901848,0x5e90180811e9000,0xc11e90011007e90,0x1805e90280c05e,0x10000c39e9002000,0x7e90000cede90019,0x807e90184c05e100,0x7807e90001c07e9],p [0x2df90000ca1,0xe90011407e90000c,0x25f90005c07e9000,0x1407f10000cc3e90,0x12807e90000cc1e,0x9001a007e90000c2,0x7f10000027f10000,0xcbbe90018c07e903,0x80c05e90500c05e9],p [0x97405d900001d3,0xf90098c05d900304,0x5f900001adf9008,0x8ebd90080c05d90,0x5805f90000c11f,0x90004c05f10000ce,0xbe90001c07f90002,0x807f90000407f900,0x407d90000c2df9],p [0x2a405f900001dd,0xf9009a005d900978,0x5d9002a005f9050,0xf805f90030805f90,0x8f805d900001b1f,0x900808edd9003240,0x5f90027805e9001f,0x5f90099805d900,0x19811f9001e005f1],p [0x500839b90080839,0xd90002039f900328,0x5f90012005e9000,0x2839b90000439d90,0x6039f90001839e,0x90001439f9000143,0x9f10000091e9001f,0xc05f900a0005d900,0x26805f10098005d9],p [0xd405f90092c05,0xd90098405d9002a8,0x5f900001dff9009,0x2805d900001b7f90,0x509005b90089005d,0x90023c05f9000901,0x1f90030c05f9050e,0x5f9008e005d900,0xe011f900001b5f9],p [0x28b805f10381405,0xf10501405f100814,0x5f10081405d1028,0x811f10001411f10,0x288c05b10292405d,0x1028d805e1000080,0x9f10000009f10281,0x805e10099005d900,0x2ac05f9001f405f1],p [0xc05e90000007,0xe90085c05d90005c,0x11f90085005d9001,0x805f90005011f90,0xb805f90501405f,0x90081405d9028480,0x5f10001411f90008,0xc05b90012405d900,0xd805e90000009f9],p [0x9805b90014c05,0xd9000f405f100000,0x7f90381805e9050,0x1805e90081805e90,0x81805c90d01805e,0x90d01804e9030480,0x5e90300811e90001,0x811e91301805a929,0x81805c91e81805e1],p [0x20405f10386405,0x790506405b900864,0x5d90018805e9009,0x4405d9000ec05f90,0xec04f9001ac05b,0x9001f805f1009000,0x5d90010011f9001e,0xc05e90081805d900,0x6805f90006804f9],p [0x410f90000410,0xd90011410f90001c,0x11f90019411d9000,0xb411e9000005be90,0x1e405f10091005d,0x90011011f9001101,0xf90006c05f90006,0xc04f90087405d900,0x7411f9001a805d9],p [0xc09c05f90506005,0xf90086005d905008,0x10f90080811d9008,0x810f90080810d90,0x1c05f9003f405f,0x93280811d9001940,0x5d91680811e9000b,0x405e90007810f900,0x2810f90000411d9],p [0x380405d90380404,0xd90089c05d905004,0x5d90094005d9002,0x8005d900001e7f90,0x22df90091405d,0x90504805f9008480,0x5d90021005f90020,0xc05f93384805d900,0x19c05d900000eff9],p [0x382804f900000df,0xf90380404f900948,0x5d90093005d9398,0x405d900a3005d91,0xa80405d900a7405d,0x95700405d90091c0,0x5d95680405d90080,0x8dfd900004dfd956,0x405d90087805d9],p [0xe405b9001b405,0xd9001b005f103884,0x5b90008405b9038,0xdc05e9000dc05e90,0x2e405f90000811f,0x90000011f9000e80,0x5790028c05d90020,0x805f1052e005f900,0x2965f90000165f9],p [0x81449d2000298f,0xba000058fda00002,0x3bf900005fdda000,0x1bdf90000609da0,0x1a1f90000003d,0xa00005f3da00001c,0x3f90000607da0000,0x1a5f90000245f900,0x5ebda00001c5f9],p [0x85c0bd20001445,0xf1000060fda00001,0x9bf900004fbd2000,0xd40bf20081497d20,0x60bda000019ff,0x90000545da000012,0xdf90081495d20001,0x545720501849aa00,0x81849ca0501449b2],p [0x8640bd2000ec0a,0xf2008140dd200068,0xaf2028b80de2038,0x140de2050140de20,0x8140de2008140dc,0x20d0140de20d0140,0xce20288c0da20292,0x40dc2028740d6202,0x8980da20294c0dc2],p [0x4280bf20081447,0xd28501447b200814,0x47920501493d2001,0x580bd2050146de20,0x8146dc2000140de,0x2028b83bf20006c0,0xbf20006c0af20081,0x43bd200014d5d200,0x1455f1050640bb2],p [0x150ff10001451,0xf10001443b200014,0x6fe200014e3f1000,0x14a9f2038280af20,0x1461d20081499d,0x20081519d21a8040,0xbd2008143dd20380,0x40ad2008144fd205,0x40bd20501447b2],p [0x10ff900014e3,0xf900000a9fa00000,0x61da0001457f1000,0x4479a00000adda0,0x46dca0006c0af,0xa008143bda000145,0x5f9050140dea0081,0x40dca0281825e200,0x1b80bf2001540bd2],p [0x90828da0000484,0xda0081829ca00850,0x41d90010841f9000,0x50b9f90001c41f90,0x2841f90000441f,0x90000441d900080b,0x9f900000b9f90001,0x841e90008009f100,0xddfa00000abda],p [0x8980d8a0394c0d,0xca000b00dca038f4,0xde2008f40dc2000,0x221f9038042eda0,0x5c57f90085c45d,0x90001c45f9000284,0x5f90000445f90000,0x445d90004845f900,0xc45e90380428da],p [0x38040cca0001c0d,0xea008680cca03868,0xcea160680cca002,0x100dea0001857e90,0x6c0dea0006c0ce,0xa008740dca001a80,0xdca0001855e90506,0x40daa008640dca00,0x9000dca038980daa],p [0x4d79a00004fd,0xd200004f7ca03804,0xcda0000434da000,0xb034da0001c4dba0,0x44d9a0000059d,0xa000047bd2000185,0x1e9038840daa0382,0x80cea038040cea39,0x8040dca038040dca],p [0x6055f90000133,0xf90000132f900001,0x2ff1000021df9038,0x2832ba0380432da0,0x1cc5ea00004c5c,0xa000296dba000056,0xdda0006c33ba0006,0xc32ba008643b9a00,0x64d59a0000476da],p [0x457d90000205,0xf9000ae4bd9000ac,0xe9f100001b9f9000,0x6075fa00060e3f90,0x603da008604ed,0xa000c436da0050c3,0x6fa0006c02da0006,0xc30fa0000063da00,0x503d20000455d9],p [0x4439a000046f,0xca03804429a03804,0x6eca0380498da000,0x475da0000505d20,0x4e3d9000058dd,0xa000060dda000019,0xdf90000237f90000,0x1a3f90000507da00,0x19c57d90002857f9],p [0x51b9a000057b,0xca001cc99da00006,0x77da0000589d2000,0x5c1d90000549da0,0x579ca000066fd,0xa000d48fda000058,0xbda0000513d90000,0x669da00004739a00,0x4d9d20000451d9],p [0x1ce1b900000e1,0xb9000024df90001c,0x73ba0001c51f9000,0x1c72ba0001cdada0,0x125f900000b3f,0x900000b3f1000296,0x7f90000167f90000,0x12bf900004e59a00,0x591d2000052bd9],p [0xe451b9001,0xb451d9001b051f10,0x7927b90007911f,0x1000a010f9000a12,0x179000a127b90000,0x127b9000a227d900,0xa111f10000111f1]]
def p10u2d4 := pageBank E 8 655 42 #[p [0xf002,0x784000be009d1000,0x20469f4400085409,0xd1000e1502784005,0x5409e1000215027,0x8400085409c10000,0x6027840000142be,0x100027a013640009,0x7c10d90002032ff2,0x400000cf5e900025,0xf027440001e809f1],p [0x3502,0x7c400092c09d1000,0x261027440002a809,0xf100024a02744005,0x115fb100020457f,0x440004f409f10000,0xf1027840038cc09f,0x1000233027440009,0x8009d10000a9027c,0x40009a009d100020,0x46a7440004f009f1],p [0x340602,0x78400d01808e1004,0xc060268402981809,0xc100004f03784000,0x13c09e1000217027,0x440000b809f10014,0x5027c400081409d,0x10000052c7c40000,0x8c09b10000490274,0x40000d809e100026,0x4027440002ac09f1],p [0x6202,0x78400094409d1000,0x3b027c40000ec08,0xf100006b026c4000,0x90009d100007b027,0x8400081809d10000,0x1a027c400006808f,0x1000026026c40001,0x4c09d1000e060278,0x400501809e100020,0x60278400081809c1],p [0x22702,0x74400500409d1000,0x2500274400028009,0xd100024502744000,0x810b1d1000084027,0xc40004c009d10000,0xf202784000c2009d,0x100001b027c40000,0x6c08f100021d0274,0x40001a809d100141,0x9026c400086409d1],p [0x3702,0x78400028c09d1000,0xe0a023c400380408,0xf100025202744000,0x93009d100e601027,0x44000a3009d1006a,0x102744000a7409d,0x1015c01027440008,0x1223d10282010274,0x400087809d1000e0,0x10274400380408d1],p [0xe0302,0x78400500c09e1000,0x2030278400080c09,0xc100061602784001,0x810b1e100000501f,0x8401980c09e1042a,0x20270400a82009e,0x1000003027840000,0xe409b100006d0274,0x400388409b100002,0x1026c40038dc09e1],p [0xca02,0x7c400012009e1000,0x7f027c4000a0009,0xd104660202744019,0x82009f1000276027,0x4400032409f10000,0x9e027840001f009f,0x1000266027440009,0xd409d10002030274,0x400005809f104060,0x20270400182009e1],p [0x20802,0x74400082008f1000,0x2080234400001c09,0xf100ca0802744000,0x19409d1005a08027,0x840000b409e10002,0x440274410300809c,0x1000c08027840008,0x1405d1000005047c,0x400000009f100141,0xc026c400087009d1],p [0x8f02,0x7c40008e009d1000,0x25e027440002a009,0xf100023e02744000,0x97409d1000263027,0x4400085409c90000,0x70afa40000042bc,0x9000008027c40009,0xbc09d10158010274,0x470080808d104040,0x80234400502008f1],p [0x21501,0x72400005411e9000,0x1fa400005409,0xe1000e0a023e4000,0x91c09d1015a01027,0x4400380408d90002,0x120274400019c09d,0x1000218027440008,0x1809c90002140274,0x400010809f100142,0x4026c400089009d1],p [0x20309,0xf8400080c27c1000,0x61609f8400184dd1,0xe100000609f84050,0x80c27e10002f701f,0x240003d807e90014,0x8023e400082008d,0x9000233017640050,0xc09e90002030272,0x400184809e100000,0x32c7a40000cc07e9],p [0x13f01,0xfa40003e807e9000,0x2fc01f2400000dd5,0xe10002032f724000,0x2a007e900143e01f,0xa400030807e90002,0x3e01f2400500c27e,0x900020309f240018,0x4827e1000003747a,0x400028407e9000e0,0x309f8400500c27e1],p [0x7d01,0xf840000d407e9000,0x24b01f2400500d75,0xa90002035d724000,0x50007e90000ff01f,0xa4000c0007c90000,0x375f8400500c49a,0x9000203127240002,0x3c07e90000c301fa,0x40050e007e900023,0x801f2400080ddbc9],p [0x20501,0xf2400280c25e1000,0x2301ea400012407,0xc9000a2e01f84003,0x81407e100140501f,0x8400081407e10002,0x501f0400280c2de,0x1000a2301e840029,0x2407c100000527f8,0x400000c9fe100026,0x401f240002ac07e9],p [0x25101,0xf240000ec07e9000,0x3b01ba40001ac07,0xa900007e01f84000,0x90007c9000203037,0x2400006807e90000,0x1a01ba400009807a,0x900005301f240000,0xf407e10002030a72,0x400010807e900002,0xe01fa400501407e9],p [0x8401,0xfa400020c07e900c,0xe030972400019c07,0xc900302701fa4005,0x6007e900021801f,0x2400006c07e90000,0x1b01ba400087407c,0x900006a01f240002,0x407e1000e1901da,0x400506407a900021,0x901f240000017de9],p [0xe0101,0xf2400380406c9000,0x22701f2400500407,0xc90014030b3a4000,0x80c2dc90002030b3,0xa400080c2cc90000,0x701fa40004c807e,0x901f6030b7240003,0xec07c90000037678,0x4000c2407c900140,0x3097a400080c25c9],p [0x3a01,0xda400028c07c9000,0x8201f8400500d71,0xe9000e0a01ba4003,0x80406e900025201f,0x2400093007c900e6,0x101f24000a3007c,0x9006a0101f240008,0xe55c902840101f2,0x400080c8fc9015a0,0x101f2400087807c9],p [0x2033b,0x72400032407e9000,0x7c01fa400099807,0xc90000033c784101,0x84c05c1000613047,0x840000e407a90000,0x6d01f240001b007e,0x1000e2101ea40000,0x8407a9000007197a,0x400000c65e900000,0x197a400000d73e9],p [0x20304,0x3a400080c10c9000,0xfd01fa403280c11,0xc900006501f24000,0xcf3e100024401f,0x2400081805c9040a,0x30170400280c11e,0x10014030e6a40008,0xc39c90000ca01fa,0x40001fc07e900028,0x1f2400000d35e1],p [0x26801,0xf2400080c27d1000,0x1609fc400000427,0xd10002032ef24000,0x98c07c90000c101f,0xa40000c805e90002,0x337f2405600407c,0x91c0203013241018,0x5804c9000003047a,0x410180810c900140,0x3043a400080c11c9],p [0x2033a,0xf2400080d3bc9015,0xc0101f2400380406,0xd90002030b364000,0x42cd9000203287,0x2400028007c90002,0x4501f2400085c07c,0x900020501f440008,0xcc3c90000aa01fa,0x400092807c900020,0x3307240002a407e9],p [0x177,0x764000005b1d9000,0x101764000a7805,0xc900027c01364000,0x99810d9000278017,0x440001e011f10000,0x174f64000005add,0x9000216013640000,0xc2de90002030436,0x400084c05d100001,0x3047c400000c27e1],p [0x16d,0x76400502038b9000,0x2080e36400092005,0xc9000048047a4005,0x1839a90002060e7,0x2400501439b90002,0x50e7640028b839f,0x10014050e6c40008,0x1439d10000012472,0x400001491e100027,0xf01364000a6805d1],p [0x20202,0x74400002809f1000,0x1027c400000409,0xd11c0a0601584102,0x81805c1000a06047,0x840009f405d10000,0x6bfc4000005dfd,0x900000073fc40000,0x5b7d9001424042e,0x400089010d900008,0xf043e40008e010d9],p [0x20537,0xf4470081404d1040,0xa02043440028b810,0xf1001405043c4000,0x81411d1000205043,0xc400081410d1000a,0x65047440028b411e,0x1040a23016440028,0x8c11b100ac050174,0x400292411d1040a3,0x6017040028d811e1],p [0x21704,0x36400090804d9000,0x214043640001b805,0xf900005501764000,0x15005f9000030017,0x6400081410d90002,0x230166400015805d,0x9000236017240000,0x409d900dc05017c,0x402a81405d1000a5,0x4017c40028c005d1],p [0x23d01,0x74400000407d91c0,0x2060132410d01804,0xc9b0340601324042,0x180569040c02043,0x2400081810c9044c,0x60162401601805c,0x9047a06017040008,0xc05c900000a01fa,0x400000407e900000,0x101f2400000c25e9],p [0x21d04,0x3640000c405d9000,0x6a04764000a0405,0xd11c1419010e4700,0x8640459000262017,0x240008ec04d90002,0x6b016640009f805d,0x1000240043640009,0xec05c900021a0136,0x401606804d900022,0x6016640000b005d9],p [0x22d01,0x7240000e410b9000,0x6d0436403980410,0xd9000021046e4003,0x80410d9000001043,0x640008b410c90000,0x716fa40000045bc,0x9000279017440001,0xe411f10002440436,0x401886c04d900360,0x10136400006c10f9],p [0xe0137,0xb640008e80559000,0x2820174400000565,0xd900000179f64000,0xa0c05d90000007a7,0xa400009ceff90030,0x3a015e4000028eff,0x90000013bf6410c0,0x9c04d90158010436,0x400380404d900020,0x20436411680810c9],p [0x2bc01,0x72400000631d9000,0x195f6401a91c05,0xd90002c501764000,0x62fd900029f017,0x240000053fc90002,0xb7017440008e4059,0x900026c017440008,0x8405990002370172,0x470088404991c023,0x7013247009300459],p [0x6e,0xfc40008154552000,0x54b5c4000005bd,0xd900000168764000,0x5c3d9000001697,0x64000005c5d90000,0x6cfc40000297fe,0x90000005ffa40009,0xc805990002c80174,0x4000a3405990002b,0xd01724000b1005d1],p [0xa3003,0x7087008140cc2043,0x4050330ac0d0140c,0xc2040a230360802b,0x140dc2145c1d035,0x881028740d42000a,0x6155841028980d8,0x2005805037080008,0x1445d100000166f6,0x400000199f100000,0x167f640000052dd9],p [0x20552,0x54800081451d1000,0x20538f440008140d,0xc2000a1d43fc4018,0x86c0ad2000a300ef,0x4800d8040ad20000,0x3102f480028b855f,0x1000205157440000,0x14b5f100dc050378,0x802a8140dc2000a0,0x643f840029500de2],p [0x12e,0x36400081841c9000,0x2200274400017009,0xf10000004c7e4000,0x14b3f10000002bf,0x6400081455d9000a,0x615f8400001605f,0x1000005386c40000,0x1531f10000004c7c,0x4000014afd100020,0x54af44000815c1d1],p [0xe0103,0x328000019a3e9006,0x21b0332800d8040c,0xca00003103728000,0x81855c90000064bf,0x847008980c8a000e,0x2c033287008f40cc,0x2000e01113640008,0xc45c90002421036,0x4000850b8d9000e0,0x110364000880b8d9],p [0xa515,0xfc400006125f9000,0x182cfc4000005b9,0xd90002181d368000,0x860e2d9000000907,0x6400000532d90001,0x314cb640000052fd,0x1000e01313280188,0x6c329a0000310ce6,0x80038044c9a000e0,0x6386a47008840c8a],p [0x187,0xf640002908fda000,0x3544f6400000633,0xd900000149e64000,0x511d1000001386,0x64003804e099000e,0x1392680038052ad,0x9000001497640000,0x16bd90000012cf6,0x4000004b3d100000,0x159f640000059dd9],p [0x239f9000,0x7447c400000197,0xf1000000537e4000,0x298b3f1000000537,0xc400002961f10000,0x587c4000006299,0x90000016af440000,0x63f9900000186f6,0x400000569d900000,0x15a74400000529d9]]
def p10u2d5 := pageBank E 7 225 48 #[p [0x93c09c10000,0x15409d100000150,0x9f1000000c009d1,0x88c09910000,0x15809d1000008d8,0x9c100000bc409c1,0x7008cc08d10000,0x409d100000bc0,0x9c10070085408c1,0x81809c10000,0x8142bc10000080c,0xf4c9000009e808d1],p [0xd80408d10000,0xc409d100000988,0x9c1000008ec08d1,0x9ac09910000,0x9ec09c100000868,0x8d10001606808d1,0x89809910000,0xb009d100700818,0x8c10010d01808c1,0x2c0d01808c10011,0x3018098100016018,0x9c10000093c0dc1],p [0x81407c10011,0x980c09c10010a820,0x8c10000080c09c1,0x9c809910000,0xa34099100000af4,0x9c100000af009c1,0xca409c10000,0x8e4099100000884,0x991000008dc09c1,0x70088408910070,0x8dc08c100000bc8,0x9c10001886c08d1],p [0x380408d10000,0x82008d100116820,0x8c1000008b409c1,0x10302008c10000,0x81410d100000920,0x9c1000009fc08d1,0x11982008d10000,0xa7809c1000009f0,0x8d10000085808d1,0x10182008c10000,0xc809e10070080c,0x8c10010185808c1],p [0xbe806c90000,0x80dd5c100000a84,0x7c9000000c827e1,0x70080c26c10010,0x185826c100000818,0x27c10015080c27c1,0xbd806c90000,0x8cc07c900000854,0x10c90000000407c9,0x85409c10000,0x90808d100003804,0x2ac900000a7c09c1],p [0x88c07890000,0x15807c900037014,0x7e10002a81407c1,0x295007e10000,0x28c007c100700814,0x6c10010280c2cc1,0x10288c07810002,0xb01407c100005014,0x9fe1000008149fc1,0x80c9fc10000,0x9f407c100000bfc,0x6c90000080dd7c1],p [0x70086406490000,0x297da900000005,0x7dc9000008ec06c9,0x9ac07890000,0x9f807c100000868,0x6c90001606806c9,0x89807890000,0xb007c9000008f4,0x7c10000090806c9,0x1b807e90000,0x15407c900000150,0x7e9000000c007c9],p [0x80c64c90000,0x464c900700930,0x649000008e80749,0xa0807c10000,0x380406c90000080c,0x2cc90000080dd9c1,0xa0c07c90000,0xc0e807690010c09c,0x6c90001886c06c9,0xd80406c90000,0xc407c900000a04,0x7c1007050640629],p [0x80cf1c10010,0x184c10c100000084,0x65a9000009c80789,0xb2007c10000,0xa34078900000b10,0x7c10000000659c9,0x80e4fc10001,0xa80c8fc900000b14,0x7c9000008e40789,0x9b007c10000,0x884078900700884,0x6890000380464c9],p [0x3701439b10000,0x295039b1000028c0,0x39d10000081491c1,0x9e010d10000,0x84c10d10000080c,0x27c10000085826d1,0x80d6fc10000,0x8c804c90000080c,0x10c90000080cf3c1,0x10280c10c10000,0x9fc06c90000080d,0x35c1000009f006c9],p [0xa3410990000,0x884109900003804,0x5ac9000009e410d1,0xc410d90002,0xa81410d1000028c0,0x10d1001028b410c1,0x10288c10910002,0xb01410d1001028d8,0x10c1e01028180441,0x10281810c10000,0x5afd100000005,0xcfd10000092010c9],p [0x599d10000,0x5bbd100000815,0x2d51000000062bd1,0x65bc90000,0x65fc900000006,0x5dc9007009c80419,0x38053ec90000,0x5b3d100000005,0x7fc9000000e8ef79,0x5e9c90000,0x89ceed90010c0e8,0x45900000adc10d1],p [0x8192fc10000,0x97008d100000006,0x3dd1000008152951,0x156bd10000,0x531d100002874,0xafd1000028c055d1,0xb8b5f10000,0x814b5d100002818,0xafc10050e8190f61,0x5180740d420051,0x7018556100102818,0x554100002818b561],p [0xcf968d10000,0x66bd100000005,0x81c90000000625d1,0x11d29d90000,0x29113d900000006,0x34d900003805aad1,0x597d10000,0x54dd100000005,0x61d10000086124d9,0x616ad90000,0x860b2d100700818,0xe0890000000251e9],0x619d1]
def p10u2d6 := pageBank E 6 13 39 #[p [0x3008fc900044,0xa53b000a2a2bf400,0x605ae8d0e818af,0x41a30030aa8205c0,0x62d5848140c5aa08,0x8846489e013900,0xc124303a01924004,0x6413608008c808c1]]
def p10u2d7 := pageBank E 5 3 39 #[p [0xc044f20000,0xb457e85030a8af40]]
namespace Cp8u4d5
def R := chunk B p8u4d5 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d5 i n := chunkSafe noNext ok
theorem a0 : Q 0 [0x24025,0x1249409008000043,0x4d00000080080] := by decide +kernel
theorem a1 : R 8 6 (p [0x24,0x249201249249049,0x2490490094480512]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp8u4d5
namespace Cp8u4d4
def R := chunk B p8u4d4 p8u4d5 14 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d4 i n := chunkSafe Cp8u4d5.safe ok
theorem a0 : Q 0 [0x124a117,0xcf1c01787bfbc680,0x9c0000027001c000,0x1101adc800254040,0x82680220200e659a,0x4003f300b88b01,0x1a9222c000001f00,0x1c0000d009a68002,0x20083649005c50,0x74d24cae9a6174d3,0xbc8a6cc03018080,0xa152500210a1000,0xd041007e000e0000,0xf001c0001101a,0xdc8002c020413400,0xe00380001a3,0x8e900042808140d] := by decide +kernel
theorem a1 : Q 8 [0x43081,0x4a40000240008768,0x4220414421dbc107,0x820f005c199a0270,0x100142a4a0042142,0x75a082027c04600,0x8a3d19fa8da8d82,0x27c43000000441c0,0x340184748002140,0x40d04249240e8914,0x94a8b9b98928ac40,0xb2a20524a1b7c11f,0x805f007f113c2180,0x5e00380001a3,0x8e900042808140d] := by decide +kernel
theorem a2 : Q 16 [0x40204,0x747302b11b005f08,0x7148b1a7e39e7582,0x67f847e10c208247,0x30005920828c8480,0x20a5077372904a21,0xdc5952e28a2807e0,0xab549801152d3ad0,0xac46c00fc2180020,0x80fd01ba10751b5e,0x3c01e94512510ee2,0xc9d7128628a01b82,0xad524b02082406e8,0x96410519090041] := by decide +kernel
theorem a3 : Q 24 [0x4d001b,0x57b978b5c1017933,0x9e30100b56843c74,0xc70c003c11f08209,0x878002c90414642,0x4010400883d1a382,0x1702b005e807c088,0x8039966801000e6,0xe588b002f5244580,0x265f4bbe8b5c1ef,0x88dcf1a49240e891,0x494a8b9b98929a20,0x595102a212634fc0,0x8fa960947e36f843] := by decide +kernel
theorem a4 : Q 32 [0x4,0xa0ee6e5209443b8b,0x245c5145013c1408,0xea44a5492d1530a9,0x5248bd224a488551,0x6c0000008e811440,0x340d01a00d005460,0x220440d0000a,0x9840010340805122,0x12639ed5e65f048b,0xe027cf180020813d,0x1cd4cd46d78f013c,0x51498e7b97977c1f,0x1c39cf1841048e68,0x96410519090041] := by decide +kernel
theorem a5 : Q 40 [0x206740a,0xe056386001d46d28,0xa288771443b4a250,0xc5017e20575b492c,0x8240be801824905,0x1909042408240ae0,0x2002490519090424,0x5108c1f2668b5d08,0x3c99a8d8011bfa15,0x821702b11b51b104,0x800c843268a29102,0xc809f0208048420,0x2c904120a0238041] := by decide +kernel
theorem a6 : Q 48 [0x49,0x281287393380bf0e,0x6081ba00f4944143,0x9a15a057421f8868,0x1e6422c13f983f6,0xac53b7809f266804,0xa1cd1bfa20f408f2,0x96857148a609fd33,0xdcb1441e1ce4cd24,0x9439a15a3474738e,0xb42b4a0ee6e52110,0xee288769451406f8,0x819d6d20000081bd,0x2fa998e188da00f] := by decide +kernel
theorem a7 : R 56 6 (p [0x4804a2873813f,0x1be6ac103f401ea,0x21027e4ce4ce72c1,0x107401e9253570e7,0x397387bc6803d00a,0x250e6a96819d6af4,0xad00380152d0ac0a,0xc74c003a75a4a4ae,0x10e003c75e8dc11f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp8u4d4
namespace Cp8u4d3
def R := chunk B p8u4d3 p8u4d4 62 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d3 i n := chunkSafe Cp8u4d4.safe ok
theorem a0 : Q 0 [0x49203b4d2,0x5076e6680edccd30,0x20cda569afe82ffb,0x4b09bfbfa9dfe90e,0xe00e4905074677,0x32580380381b0192,0xbc0de341f49a5ea6,0xe4c33d37319d34,0xdcc74360ae2c1752,0x47de3bb9dca49691,0x248b4b48929013e0,0x1fa80c512ccebd66,0x6b02f44f599d3da6,0xb94872480ed013f4,0x769b980ed373302,0xcd8a7ca7fd047f4,0x9c2674fea77fa43,0x492480fc1d12494d,0xca5158a0314059f1,0xa7386c07c36abe1b,0x3af09f8dd0378038,0x392402f141d3732,0x5803803803803c68,0x3e9204f837e80fc0,0x1c9867a6e63385d3,0x7319d05d491f78ee,0xdee437530000340,0x29000d0014850760,0x2884a5b94e602e2b,0x952729aed21a8542,0x92402e90a0c6522a,0x150a85429d86e69d,0x8483ea32349280c6,0x51a9416328d8a328,0x97403c5099200e89] := by decide +kernel
theorem a1 : Q 8 [0x12e00,0x3800022035b90004,0xa808104d010e0fee,0x943badb7415ddf18,0x4c03d001a83b1048,0x11e001306d08524a,0x21dc40a75c83b4a1,0x8a28a60da8a043c4,0x2ad50a2c8cc8c884,0x422110801c284e00,0x62108c2eb48b83b0,0xc42a000001,0x88522e0000621018,0x3fa00d8546214306,0xc00c000040000043,0xb0000800903ba458,0x1da1b8ec85c0642e,0x344f44560de4349,0x20774850624928ac,0x494162159429a8a1,0xdbfc3650e1b5370d,0x80f82e66e81ba854,0x29240de90a0c6522,0xa150a85429d86e69,0xd8683e92eb492833,0x8ca35282c651b146,0x512e81b8ba923ee8,0x9000022029000885,0x2000678804929503,0xe54bf8d90ba274e8,0xa4e521800000ce00,0x38006807000d00e0,0x1028140f4a775b6e,0xb6c97f724e9c2643] := by decide +kernel
theorem a2 : Q 16 [0x94a9240e54c29,0x2954c18f125058a2,0x8810794cf0a7437e,0x503f93afd4b7290d,0x25031e05bc0bf813,0xf819e0278000017e,0x380001a308e900,0x42808140d0af559,0x22b25b6482f9208f,0xe90d249207494769,0x2954c16f15294162,0x8a2041e533c23c85,0xf94bfe4d7a9ce521,0x8030044c16e06d36,0x8083b73b6042bc17,0x58a81e0cac129f00,0x148400005216000,0x42809160a08aad17,0x59a94e8a6ba253e4,0x32180800a1525002,0x10a1004fa082097c,0x462053c08f91b80,0x5e080b8000013e00,0x380001a0134d0004,0x41024b75badd15,0x92db26964813fa43] := by decide +kernel
theorem a3 : Q 24 [0x7b,0x800e000068c23a40,0x10a02050343bca9,0xc9e993c327564803,0xfa53e852b22c61b1,0x47800607d8006924,0x8152e0796b445c40,0x3d34d303ec15077c,0x145db73b6dcedc80,0x8000009160001,0x10738c0068b38f,0x45a63d272e8a2780,0xc561be6b0000e700,0x88000048001240d,0x40de9a579272e49c,0x7922b2411dd02780,0x38039240df141d37,0x325803803803803c,0x483ea323c1bf7970,0x726074dcc670ba6,0xe633a0a132411e3b,0x837b90dd4c0000d0,0xa400340006035c6,0x80023095a7e5637e,0x19cba274e8a4d666,0xb0000d7000d0000d,0xd0001400d546dc3e,0xdba8ae4a8792abe4,0xb6c37e39240769a4,0xb26dce9b69a60790,0x66cd5e3ffeeafd50,0xf099d786c33c37e3] := by decide +kernel
theorem a4 : Q 32 [0x48b3901da44,0x580e4d847847e69b,0x69a68083b12ca3f5,0x671e4b69fd4ebf92,0xdaccd6925047e087,0xc0ff81af80fd08b8,0x22e003800022,0x35b900058040826,0x810755bb3375b6e8,0x67bbe30981bc9203,0xb4cb345c9b08f087,0xcd117b69a68083b1,0x2ca3ca3d31c96c6f,0xa9af939accd62082,0x410f004d145372a0,0x20c9b97b879abc5f,0x1c10700002950000,0x5000122e0003416,0xa57be9edd23fe6a7,0x380d5665fe302202,0xe659a004003983,0xfc45807ba9222f6a,0xf147ee18205f005e,0x4903fc5074d24c0e,0x9a6174d30bc8a6cc,0x301f2d7bfd457f7,0x560b01f0dccc37e3] := by decide +kernel
theorem a5 : Q 40 [0x24,0x9240e891494a8b9b,0x98929a2059510285,0x3c7fc3643e1b12f0,0xdeac260aee807800,0x220e001a00c23,0xa40010a020682051,0xc7fc9a59224e4eac,0x9007f656852b22c6,0x6001e07d8006,0x9648bc8152a5a22e,0x201e9a69853f4150,0xa3c145db613fdb73,0xb73248283a4ba498,0x1d341799a0b05366,0xc43e43febd3fbab0,0x5a9b86e661b0cf00,0x11022000012000,0x35035082963fe49a,0x39271e48ac905f76,0x97007007248283a3,0x3b992c01c01c0d80,0xc95e06f120fa8c8f,0x5300726074dcc674,0xd3731d0d8678b050,0x9920bf1ddcee5429,0x950a8512a14ea961,0x34f0427a94ca4a54,0x81d1948a494d1946,0xa4aa8ca341519e44,0xdd1a092c125a8542,0x9249320e8ca453b0,0xdcd3a894ec37350a,0x8414752925346512,0xe897a43351d2449d,0x1a0a8ca34125824b] := by decide +kernel
theorem a6 : Q 48 [0x18700088008,0xd201b1000240d112,0xa05bfb6eccc912f2,0x7864b6dd00f00017,0xf000880068015308,0x2402068a059fb6,0x48ac912727864803,0xbadb4006a0ec482e,0xe000089836842944,0x3b8a21da520ed286,0x29836a282df1442c,0xea2db69199190000,0x10000010ec000242,0xbe02157080ed3fc7,0x62b84e5e1217018a,0xe36934857d24b489,0x24a48932b4554356,0xd3399baf4eea2bba,0x50e1b99badb0055c,0x88000048000d,0x40d42015f6c93472,0x4e5c91592db75b69,0x4a9240e54c292954,0xc238929a28a2041e,0x4e627f4be44df9d5,0xeb2b962724e6606d,0xd25d24c0e9a69a68,0x28a28a7339fac3fe,0x94782d33f92df273] := by decide +kernel
theorem a7 : Q 56 [0x2090cb80800828,0xc849042442b54b5d,0x3415f1d6000000a0,0x917000c60210,0x8614cce921fa57bc,0x96ff01aae6733000,0x48000043b4042,0x42840843db847fe,0x14af855603758ac5,0x6020028549400842,0x84003410422f805f,0x8827f0e7237037c1,0x6f4006a0ec4121c,0xc00260da10a49443,0xb88152c83b4a18a2,0x8a60da8a083c42a0,0xaf428b23323294a9,0x25a2a6152a4917a4,0x494910aa2db961f1,0x8f4ff65a7d940fe4,0xb72a4d2492d24a3b,0x52a4917a454a5244,0x2a8b6e587c5dc56c,0xb1bb297fc9ce5498,0x800a15250842821,0x8082187405fc490,0x63e0bbae1a8dc017] := by decide +kernel
theorem a8 : Q 64 [0x2082436e,0xb241051909004,0x142b42ce851d0778,0x24300010c2052900,0x900021da10881,0x1ccc07db018ff8,0xd56683f88380780,0x840a6148000048,0x10ed010a08422b,0x87b708ffc254e890,0xc2bc01d24928234a,0x18524a2892906be2,0x834ea288467345a7,0xfa2ce3d943713f2d,0x8ec56a2106be0cfc,0x15f81fe083ba1170,0x21a7432e055c073,0x80bf413e92494507,0x63b4928a24a419f8,0xa0cba8a0ed08ce68,0xb15a2d31d9217399,0xcc762b104833f001,0x845372a4485164d3,0x3c43fb96a943c107] := by decide +kernel
theorem a9 : Q 72 [0x2087b,0xd0dfa1e7430e877f,0x4ba490f3a428312,0x4940624a0b10aca1,0x4d5339986e661b21,0xf0df2c1650ee807a,0x49243be0e8924a6e,0x529a280c50164cbd,0x561be586f861bd58,0x4fc6e807808043ae,0x86dc0e7817f01ef0,0x71c00073c0022000,0x120004803503456,0x2b24564d2c9e9920,0xeebae4901da0e3e,0x80ed37301da6e660,0x703b10c87e803fae,0xb09b6fd95fa53e94,0x512510ee2c917128,0x628a0df8286dd492,0xcc73c2ef8a3c508f,0x802e104121bf4004,0xb20828c848020c99,0xc16f829f0cbc5087] := by decide +kernel
theorem a10 : R 80 2 (p [0x492481d251da4a5,0x5308e2a529a28a20,0x41e4e67315f293e4,0xa3f521cb134a0ee6,0xe5209443b8b245c5,0x14507bc143aea4c7,0x3c31fb562853c017]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10)))))
end Cp8u4d3
namespace Cp8u4d2
def R := chunk B p8u4d2 p8u4d3 82 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d2 i n := chunkSafe Cp8u4d3.safe ok
theorem a0 : Q 0 [0x1429950a654,0x2a56429d42a114d0,0x4d4924ca8084fc65,0x22925158ca35282c,0x679a9a3628ca345d,0x45d41dcadc36930d,0xcac366b0596e1861,0x861b9c2034425c76,0xcc30c3080c91dbb0,0xc203347677ee80e1,0x1dc2c920deccfb35,0x47d9abbecd61cf6a,0xb2190d42a149208f,0x48506329150a8542,0xa14ec3734ec341f4,0x90874928338ca352,0x82c651b146512e83,0xf8ba9252e8907706,0xf29b6ca606e53017,0x61803c30c30833c3,0x9a88ee186186101,0x923b861840668ee1,0x1c23b7417d9a992,0x56eccfb32b7d9a6b,0xecd3bcf62b057219,0xa89a88279a89a8f3,0x29a89aa324d2411f,0x994d34d35964d359,0x6596526a8edb2b73,0xd9779ed11cf69341,0x90d9959959975b79,0x94c3d9959a9ba1bf,0x40ff995967905f2c,0xf2cf2ceaccad5dc0,0xdd35f465dfa344fa,0x1b2d064366566566,0x502fd6de65665665,0xdfa04e1b01f9596,0x7905f2cf3af2cf2c,0x9ad61c05d3bf4688,0xfa344fa19ad06433,0x5135135100f351d6,0xd35135135464bb6d,0x8cd34d359259a6b3,0xab2696d5600e2b41,0xa4d06cb419ae8643] := by decide +kernel
theorem a1 : Q 8 [0x100,0x7398039cc01c59f2,0x24e2920a3a980392,0x4c0db847e6e64b26,0x74dcc670ba6e496,0x63f19d05d45d773b,0x90f7e9fbc3f545c1,0x66b0d96c06030180,0xe944c3e911701a2f,0x90180e946901a2c3,0x749b480d167ee1ba,0x406e9a8ba4d1d53c,0xebd9dcebd9fcf6b0,0xfb35596f9ae00e00,0xe49043c5074dcc96,0xe00e00e00f120f,0xa8c8f06fd1078039,0x303a6e63385d3731,0x9d0509921ff1dc1b,0xdc86ea61ee68f6be,0x1daf56c301729803,0x80c0603018779a8d,0x2034580c0603a51a,0x4068b01d26d20345,0x80e901ba1ce6fb49,0x7bf4d53cebd0dceb,0xd0bcf69dfb31586f,0x9acd44d4435cd44d,0x4496b33512519192,0x19e892d6669a69ac,0xf269a0b34966f0d9,0xdf8686e7b5af3da2,0x39ed27a335f2b3e5,0x67ada4b5992d671d,0xfcacfdb6c7e863ac,0xc96b32592c97c92f,0x925f3af24b25a8bb,0x3fead0bcb9d6be86,0x89fa365e8cd60000,0x68052001a00290a0,0x5b80814250bf9429,0xc23c19e504f940be,0xd00f924076816fa0,0x3b4dcc0769b9981c,0xec13e12fe857fa1,0xe13047f40ffd027] := by decide +kernel
theorem a2 : Q 16 [0x4308d3c30c30d2,0x31dc30c30c20301,0x8ee18610180c76e8,0xcf930ba32f0a2e91,0x5f6eb67cf5b437ad,0x95becc56db49c01c,0xe600e73007006292,0xa3bd9280cfbe49c,0xcc0dba6e64b26074,0xdcc674d37319160b,0xa8baee7918fdc8b7,0xd2fd14ff545c172b,0xd96c06030197b80,0xe944c3e901a2f901,0x80e946901a2c3748,0xe901a2c06680dd3,0x7d187a4a7ca7cebd,0xb1cebd9fcf6aefb3,0x55b2d97007007248,0x283a33b992c01c01,0xc0d80cbde06f120f,0xa8c8f5300726074d,0xcc674d3731d0d8bf,0x8b0509922ef1ddce,0xe45bca7ed628f6bd,0x5b0c0dca600e0301,0x80c066a3480cfbd1,0x6030180e946901a2,0xc07480e901a2c362,0xce680dd15f35174d,0x2ca7cebcf9cebd0b,0xcf69afb3158abb2c,0xd44d44d44d44c3c9,0x6b335464928c8cd4,0x496b334d34d67934,0xd059a4b3453db1c5,0x1cf9cf6b5e7b2ef3,0xda4f46cb492d2249,0x1696912520ee09ba,0x922896627eb31271,0xf0ef5986bda05f2,0x807a492426e0e892,0x4a6e529a280c5016,0x447c45c3620e1b0c,0xf0d86384c07dd12f] := by decide +kernel
theorem a3 : Q 24 [0x85,0xc002200001200048,0x350347fc7bc9197,0x2457c90e7242bdd0,0x8750a1da850ec764,0x1ea150a854304680,0x6924945076a14928,0xa0ec4677ea14a420,0x783b50c1ff51946c,0x1da01a2c568ba5a2,0xfa6e95b8ef96e186,0x1861840708ec770c,0x30c2038476c8e3b8,0x610180c7dc77080c,0x7be11dc223a533fb,0x699e53e99ea9f5b6,0x6755aac562b50a85,0x24879d21418ca454,0x2a150a853b0dcd3b,0x907d4646925018c,0xa35282c651b14651,0x2e8978a13242bd12,0x3beab29b6ca62ae5,0x30df6182b8000110,0x1480044290000e20,0x12044a3af28e78e3,0x8d3a21ae8827ca01,0xea14ca854ac8e7a8,0x5428950ef600d24c,0xa4a5d23291492923,0x3cd4d1a9491946aa,0xa328ddcee46bc56e,0x8a7bbc375261b2dc,0x30c37386184fbe90,0x18ed98618610180c,0x7677eec3080c063b,0x84985d87da7b7dba,0xdb63d6d9deb6a8fb,0x355a4d26a150a438,0xe925a46522a150a7,0x61b9a75129d86e7a,0x980349292328d4a4,0x8ca25d1bf19a8e92,0x36e8ddcee46bfb78,0x8a3e3c3c5b653007] := by decide +kernel
theorem a4 : Q 32 [0x1429950a65,0x42a564a3d42a1149,0x514924ca80db194,0x8a49406328d4a0b1,0x9e6a68d8a328d175,0x1751df1586d261b6,0x586cb7c164301001,0x42a4a0042142001a,0x8227fc099c42878,0x49f071e0878211e0,0x13f800e000088,0xd6e40016010209a,0x91c8ddd277746fd,0xd17f749bc260fe00,0x133800e000068c,0x23a40010a0205034,0x8fc8bc925f246dc9,0x177243ffd2574006,0xa0ec4121278004c1,0xb4214928877102a5,0x907694314514c1b5,0x14247885447e8516,0x4664670d7e16fc1e,0xea83b88442211080,0x1c298e0062108c27,0xde91707600000018,0x85400000310a45c0,0xc4203237401b0,0x9178850c1b003a7b,0x7494fd268e48378e,0xf803800008000008,0x760001001221f442,0xe07644e3b20f018d,0x380c3bd10671e700,0xf49221f485062492,0x80c494162159429a,0x881c7dc3633e1b16,0x70d88382c17dd12f] := by decide +kernel
theorem a5 : R 40 2 (p [0x94a9240e54,0xc292954c238929a2,0x8a2041e461ca1c89,0xf91d7e44ff50bf94,0x3d2492074947692,0x954c238a94a68a28,0x8107918724f20fe4,0x73f9127d429e500f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp8u4d2
namespace Cp8u4d1
def R := chunk B p8u4d1 p8u4d2 42 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d1 i n := chunkSafe Cp8u4d2.safe ok
theorem a0 : Q 0 [0x1429950a6542a,0x56451d42a1149051,0x4924ca80db1948a4,0x9406328d4a0b19e6,0xa68d8a328d175175,0x11f0f70d86b86c2d,0xc360fe0b03f86186,0x186e7080d11cf1db,0x30c30c2034476ec3,0x80cd1d93fba0384,0x770ba688b877ecc3,0x3f6615fb30773d81,0xb89f803a85429242,0x6e90a0c6522a150a,0x85429d86e69d8483,0xea32349280c651a9,0x416328d8a3289744,0xbc5099224e8911f1,0x172986394c29ca60,0xdec302f86186110f,0x8613511dc30c30c2,0x344770c3080cd1d,0xc2038476e883ba1f,0xe687b877ecc2ff66,0x13fb30673d813873,0x8039a89a886f9a89,0xa8f329a89aa32494,0x647cca69a69acb26,0x9acb20b3435c33c3,0x1c2fcf612e7b05f3,0xd80fa0c01d995995,0x9975b799473d9959,0xa9ba1bb6c7ccacb3,0xc92f967967967564,0x2dc2bc29c27f4612,0xfa3057a180ba0c01,0xd99599599423f5b7,0x995995994376d8c3,0x610f2b2cf24be59e,0x75e59e5907f07706,0xf067d182fe8c15e8,0x601e830073513513,0x5104f351d6d35135,0x135464bbe8239a69,0xa6b20b34d67564d0,0x3f03702f0274180f,0xa0c05d0601f43007] := by decide +kernel
theorem a1 : R 8 1 (p [0x1a0,0x148006800a4283b0,0x1442514f9451c4dc,0x43e50df9423ed04f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp8u4d1
namespace Cp8u4d0
def R := chunk B p8u4d0 p8u4d1 9 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d0 i n := chunkSafe Cp8u4d1.safe ok
theorem a0 : R 0 1 (p [0x6a26a2,0x6a208e6a3ada6a26,0xa26a8c976db19a69,0xa6b24b34d67564d0,0x3f03702f0274180f,0xa0c05d0601f43007]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp8u4d0
theorem close8u4 : ¬Possible full target (MorningSuffix.rootState 8 4) := Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d7
def R := chunk B p9u3d7 (fun _ => none) 0 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d7 i n := chunkSafe noNext ok
theorem a0 : R 0 2 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp9u3d7
namespace Cp9u3d6
def R := chunk B p9u3d6 p9u3d7 2 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe Cp9u3d7.safe ok
theorem a0 : Q 0 [0x3c0,0x780f00e944003807] := by decide +kernel
theorem a1 : R 8 4 0x12414 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp9u3d6
namespace Cp9u3d5
def R := chunk B p9u3d5 p9u3d6 12 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem a0 : Q 0 [0x4934,0xca00bc8120178842,0x9003807e1b003c00,0x530026c008000a4] := by decide +kernel
theorem a1 : Q 8 [0x1800a0,0xf80003c07c00082,0xe080081004a048,0x290005005c0020] := by decide +kernel
theorem a2 : Q 16 [0x4000140a4,0x202804e25604e03e,0x19e6b09709249408,0x20249a4824017] := by decide +kernel
theorem a3 : Q 24 [0xc05e020000,0x1160401280250245,0xc924524002800482] := by decide +kernel
theorem a4 : Q 32 [0x11f04703f0cf35,0x90f605020ec08208,0x8f8a28228380a28a,0x7e001b81f800104,0xbc1008800bc0df0] := by decide +kernel
theorem a5 : Q 40 [0x124d20900,0x10000000027a0060,0x278cb0009e1452,0x10028000028011c0] := by decide +kernel
theorem a6 : Q 48 [0x494,0x5800101000290004,0x800204944842a000,0x2010124d14c013e4] := by decide +kernel
theorem a7 : Q 56 [0x2480,0x48211a4124824024,0xc0924082b82002b,0x977e000400000010] := by decide +kernel
theorem a8 : Q 64 [0x200000,0x9f002894054c0800,0x800020000118800] := by decide +kernel
theorem a9 : Q 72 [0x1,0x4cd02f809f009f00,0x5d205f402532404c,0xa61d840298050049,0x484004922112812] := by decide +kernel
theorem a10 : Q 80 [0x929424a4492590,0x1321221dc9a24025,0x1089241205f41,0x25924024024941d8] := by decide +kernel
theorem a11 : Q 88 [0x4804a,0x2db68b0080512c0c,0x1b2d81db48940601,0x241dcc140502fc93,0x290004183683bcb6] := by decide +kernel
theorem a12 : R 96 4 (p [0x480512d,0x30ec65925105a61d,0x80200a4124132890]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12)))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk B p9u3d4 p9u3d5 100 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem a0 : Q 0 [0x2380001800,0x12c0208c00c0898,0x6905d24807e283a0,0x1be82aba6e4d4171,0x41d372ce14517602,0xf004e03e28555162,0xa02a155725550000,0x5c007000034d5b,0x90004a92c04092c0,0x300116000780005,0x77133ac0c0000700,0x3c0200c08008,0x2d0400680410000,0x1c007000034ddc,0x92c0012a4b01024b] := by decide +kernel
theorem a1 : Q 8 [0xce0be28a150a,0x8355088215542155,0xb5541054d0553450,0x220000001880,0x352104904945ba,0x5015c249432699a0,0xb00070124815c258,0x241044b408201a00,0x1107000004f0009,0x80fc000000800000,0x40138000001c00,0x1000160000068,0x2780011c6800a4,0x6a01b80807f00b8] := by decide +kernel
theorem a2 : Q 16 [0x4900904ba52,0x5014801fd210208f,0xc3360000008f001c,0x1101adc800254,0x408268c30340181,0xa303819821f6db0d,0x80fe08a4810f310d,0x480460400ff36920,0x1b800000fe01a0e0,0x4d34000d42806,0xa04164960de01dc0,0xa045028178aa82,0x814000ce04e0806,0xf1500002f80407c1] := by decide +kernel
theorem a3 : Q 24 [0x16e01a0e000dc92,0xc000d42806a04164,0x9682e0000057800e,0x68dc92c0010a,0x20427c0c430a707,0x749cacd69bd827c1,0x7020822cac1bcd1,0xc5218a9314d62c4d,0x24a4a82012412e84,0xc10e820813f01181,0x81581c11c0541020,0xda80288209a0a914,0x510ee2c0bad48628,0xa02bc04007a41141,0xa124904ba492810] := by decide +kernel
theorem a4 : Q 32 [0x249495c21c0b780f,0xfa37087245248868,0x33c45077b49031c,0xcf001c0000d,0x1b9258001a8500d4,0x8269b2480ed031f,0x40769b9341da6e66,0x4107600d0000680,0x700000bf18080000,0x8000030400000,0x70000100002c000,0xd000bf000d0001,0x6e20ec06020500af] := by decide +kernel
theorem a5 : Q 40 [0x1b4c0608ec,0x110a6d32cc101241,0xbe80c024112d2102,0xe70410004120df5,0x2b412e8e3d10f1ab,0xa090420080411e86,0x9a6d34c048002810,0x10d480301660d710,0x6d369b03b9db6dca,0x4924a06bc95c0bf8,0x10e0c6e1e7a49495,0xc21c0cf8ebd1b843] := by decide +kernel
theorem a6 : Q 48 [0x80400ffd34c,0xe9a6c228220f7c3,0xc30386c15001341,0x403b0c00c08c0cd,0xb49308380ff0f714,0x2aa8b1501500a555,0x72aaa0949428104,0x10c03bc00000ef00,0x1c0000d184748002,0x14040a06a8524903,0xa4a9241bea60d754,0xc2941629628a5041] := by decide +kernel
theorem a7 : Q 56 [0xdb4c9,0x394ab4076d308e0,0x336d81b3aaa8a150,0x8854420014021555,0x5555555155150208,0xa90228a082903059,0x28a2838514605604,0x6c3208106d401441,0x408f81270002850,0x28838aa820814002,0x2e1fe0811f150000,0x878043dc111710f1,0x450a8541a15042aa,0x842ab6aa820a9a90] := by decide +kernel
theorem a8 : Q 64 [0x14f1080700,0x34ddc92c006842,0x8342052525708703,0xbe3af46e1e7edb48,0x10394ab4076d308c,0x19b6da69b4d30800,0x700881010d489f80,0x6ce28e24e934d9ac,0x8608a08a26e01150,0xa2828114542e150b,0x2840515107613f04,0x1c0e04512f11f158,0xa26e2a4c5358a431,0x45544bd020821022,0x8a0a40c828a0e145] := by decide +kernel
theorem a9 : Q 72 [0x5dc200600000,0x9680340208068000,0x340380000b78c00b,0x3c00000004000018,0x2000000380000800,0x16000006800b780,0x680015f10760301,0x280ab802ce0002b,0xe0038003724b0004,0xa808105925a0b800,0x2ae00380001a37,0x24b001a10a0d0811,0x34424517d32cd082,0x63ff9b96a2580a7a] := by decide +kernel
theorem a10 : Q 80 [0x16d3,0x20723ffc0f2d4c03,0xd0102ef36cb3d208,0x808039af6a48063c,0x1130bfc074933600,0xc7800e000068c,0x23a40010a0205036,0x4e648283349061f4,0x8a02059e4922920c,0x3c9bc6a4d30bfc53,0x15f5222f6141070,0xbf8381c292f024bc,0x92cd04514514504,0x104104964bd34da6,0x82001e8048081264,0x580000145c017700,0x1cb1300c0400a78] := by decide +kernel
theorem a11 : Q 88 [0x4,0x210000001,0xc000001000160000,0x6800d780069c680,0xa406a0cf80a6197,0x34e000060000,0x4b0083b0076592a0,0xa009a08224905074,0x19fd05e66e66e4d4,0x17141d3724bc28a2,0xec00000cb800e000,0x69ab72000950103,0x2499670442680073,0xc3c8b016f524357] := by decide +kernel
theorem a12 : Q 96 [0x92494a0f87,0x39cb91bde3438e92,0x4a473c39c67f82fe,0xc4bc19fc92523be,0x1ce72e44fe847436,0xe92092f1a410e3a5,0xc490586fd2c86dc,0xd00000e0001c7,0x8124921bf0744,0x9253729456280c40,0x92d9000006dc0070,0x34d5b900046e0,0x132082692c034000,0x220e000035e000a0] := by decide +kernel
theorem a13 : Q 104 [0x925,0x3570e7397387bc68,0x73c0000088000000,0x620000d484000000,0x400008208241,0x802010e7a000000,0xe7800e0000880d6e,0x40016010209a2293,0x2cd45148b018f912,0x41252a4128824905,0x916944124a250e72,0x79e0c3c8def1a1af] := by decide +kernel
theorem a14 : Q 112 [0x18000,0x408011006440000,0x1a00111076030102,0x82200001a0220e00,0xdc92c0340428068,0x3c92db5c10000000,0x8838006803724b00,0x428008c05030230,0x3a6db6041046c082,0x8305170a083b6db,0x2235410050403b0,0x2083875c1050eb8a,0x2aab2aa542ab8471,0x2a0aa2eb15545555] := by decide +kernel
theorem a15 : Q 120 [0x24424d14,0x5228080110064400,0x1a002901a9280a,0x6444920a0e9a4a2f,0x3372cb6bee60a0ee,0x497a0a28b3649248,0x1d122926599b9892,0x8ac510280000400c,0x1a1006820810,0x300001107000d340,0xdc92c0012a002003,0x40068001c0000602,0x200000c10] := by decide +kernel
theorem a16 : Q 128 [0x180040336da6,0x801076c23db08c00,0x1107000d00611,0xd2000850103411b0,0xa0838960e5983852,0x5e049781259a08a4,0xb170ba8a0824b049,0x64b041120ca4ca45,0x10648ca4ca4a507,0x44925024a449240a,0x8924824815124940,0x92592408302372c0,0x83a68a820a06028d] := by decide +kernel
theorem a17 : Q 136 [0x30f3a,0x4c77d77c34999b8e,0xf8a28a1506854500,0x8555415415344414,0x54040050a9280108,0x508006820873f00e,0xf09249039449046a,0x5104121820925904,0x21cf48204000000,0x1c00068020000180,0x1800007780102,0x924903a245252a2e,0x6e624a688165440a] := by decide +kernel
theorem a18 : Q 144 [0x243feb0080482,0x41103a0a24400000,0x87fd0fbac18e1838,0xf46ae90fba52a5a2,0xa61487bf48929649,0x62445516c92012ca,0x2492494a02492922,0x49245a40e4038522,0xd028b511690f7a04,0x58a0310208000c90,0xf7ac5ac5a8d8c583,0x9b14104542ca0814,0x1160f38b12428b05] := by decide +kernel
theorem a19 : Q 152 [0x209,0x2490a824120887d2,0xa8210a000bb0485,0xc10536c85c5542a2,0xe552aaaa060aa0aa,0xa00000000000c004,0x800100000000800,0x140041e0014150a,0x492d24a90ffa4917,0xa2a614a48a515453,0x4aa549695450a1f7,0x4922f48a54a48855,0x16c022000053a044,0x1481a0002800a36] := by decide +kernel
theorem a20 : Q 160 [0x504115,0xb28205141845e2a,0x590b10b0596fcdb5,0xf1175d8eb9adb60,0x2c45e44e21ebb499,0xaccdc107038140a0,0x4182e14117204107,0x20820822a150a28,0x3089c1152c858858,0x28a26e2a50f2270b,0x204555554050a519,0x8428614a0820,0x887c1041e1241249,0x4920504a04810b8] := by decide +kernel
theorem a21 : Q 168 [0x48220200e62,0x4f52401de0899e70,0x1d2419fc00331278,0xdb69a0041db08f6c,0x23490491afa5091c,0x249432633f416046,0xe024912384b04820,0x8968104000018300,0x8fc0000ac4c03000,0x46e000011f8400c,0x12c006804102,0x600046e00380001,0xa6ee496000950102,0x8381d8028106022,0xe141150208381041] := by decide +kernel
theorem a22 : Q 176 [0x282,0x1a7c99c99ce58333,0x432e0054b02b1d30,0x47e0560bac008d3d,0x4cc4cc72c11be998,0xa969d61d620dc05,0x7a75a4949504024b,0x6a4003410435f80,0x5f85228a21dcd92e,0xd48628a123c0411f,0xa492481c92954c49,0xea98529a28a29410,0x424804b069494042,0x679a420439f805b8] := by decide +kernel
theorem a23 : Q 184 [0x249240e41deca4,0x9958468b89282c4c,0xc4cc501640000030,0x40082091cc00,0x1605041464200838,0x11803b2d90408208,0x4124730024a60904,0x4b41020a09239800,0x259048225a090468,0x20a821a7c99ce5c9,0x98a76e869e0c69fa,0x67b9629dbc247933] := by decide +kernel
theorem a24 : Q 192 [0x84,0x2004210900908122,0x5740215240a50000,0x2460014280004091,0x2b841239a0025815,0x190828c840105465,0x24920728904121b0,0x41048e6101814120,0x9464405168020800,0xe630001a00340,0x3840000000000400,0x68005c00a1451240,0xa8739a451491020c] := by decide +kernel
theorem a25 : Q 200 [0x30,0x180a26398236c917,0xa6074145db9db000,0xe60000d0016c1,0xc040000000000280,0x68015c005148902a,0x1ce4d14524408312,0x4920721cf65252a2,0xe6e624a689905951,0x4059000000030000,0x20041048e6800964,0x10519080208491cd,0x12c82089682041] := by decide +kernel
theorem a26 : Q 208 [0x104,0x1239a00259041464,0x2401041041001072,0x400140069041001a,0x40010412398002c9,0x414642401060018,0x241d8134496510a,0x895e490151601011,0x1ca00004210024c8,0x924a64840828ca4,0x9240e4a208243648,0x205000048c0a0000] := by decide +kernel
theorem a27 : Q 216 [0x241009,0x2c904904a0212401,0x4000040239a3df1,0x8311b02df0869249,0x39046a8904121b2,0x47be9240e48c2922,0x6f58468b89282c51,0x133c40820050290a,0x26f47302b11b029f,0x86028899d1cc3ac,0x46c12fc0c7000009,0x7c0070000346e496,0x85010209a6c10,0x80009228a6594480] := by decide +kernel
theorem a28 : Q 224 [0x41c0ec015922f25a,0xa9440ca08208200,0x4fe12f3a2971,0x830a2e02ff043a48,0xa5d228f40249143a,0xc0a2e249244eea20,0x400228f02b11b02,0xee0e78860000050a,0x28742b02b1cb016e,0x81fc018004fe3299,0xa25710310302cf80,0xfc027f002889dd1c,0xc4cc46c0afc03748,0x2012052102412085] := by decide +kernel
theorem a29 : Q 232 [0x249240e48235288,0x2090d922bf4915ba,0x72461494a8b98ab,0xe24a68812a751020,0x8020456ea66a36bc,0x68e608238491cd04,0x92c820a32128083b,0x403b2c950502c8,0x410082928908548,0x55f0e7001e19f831,0xb8cfe0009153a39a,0x99a8da1bfc53e000,0x14f800e000069ab,0x7200095010209a4b] := by decide +kernel
theorem a30 : Q 240 [0x124,0xca48049245ac9248,0x195451449250a882,0xc09fe4ce16bc35f8,0x30e0c5ba1af9216b,0xc98b3d212483bd81,0x2c7d2280a2775225,0x250b3e4ce46e78c,0x1057473936914306,0x2c7c67f8cfc133fc,0x2ff067d209009215,0x502412081482402,0x4964124128084900,0x41000a4001208e68,0xafd1afa8daf1e04f] := by decide +kernel
theorem a31 : Q 248 [0x14421a7c9,0x9c99ce58276e873d,0x2c8bc097bc836c8b,0xbf0ab025cfa6141d,0xb157ed24884c5ef8,0x3f2ec1c5ebdc398,0x8045de8e6056236,0x63e10e49a413498,0xb9f3cf2bb831bc7f,0xf336924942df4807,0x4a45a48b40a2e971,0x1692154408258f14,0x5240650b7e2ed2e,0xd1ffe24f4bb002a5,0xa158158e980ef4eb] := by decide +kernel
theorem a32 : Q 256 [0x926e429218,0x3cd922e48a2857e0,0xa3df5221da43b496,0x1d88e28524a4892d,0xb5e214a5d45300f,0x4d047810616fcc3b,0x669a62cfc2a28f9,0xb0124e6604bde4a3,0xbd24c0e9a69a73a0,0xa28a2e0180c24925,0x21179e183cc1c51,0x70425d1aba90c1e4,0xdca4145812e7ca45,0x942ff40a26f52000,0x208bfd1cd4cd46d7,0x8f047a490ed28238,0xa18521da5244922e,0x22cd3e286143c8b2] := by decide +kernel
theorem a33 : Q 264 [0x2082462e,0x1005648205040a8c,0x880a2d0041492494,0x39c30f849f177b17,0xefc0000061e3000,0x1a00340384db0108,0x530a40010808a4,0x42022876800d155,0xf480685010842108,0x4160500403020080,0x90a8210a002a92a9,0x2b124876922c7724,0x49252c910ed21dc5,0x10a2c488ed1fc000,0x11400840010] := by decide +kernel
theorem a34 : Q 272 [0x9372909945,0x1440a2ef92442406,0x4c73c63f8b9c51ef,0xdab99b5144843941,0x3570e73370ffc1c5,0xccda56a49039230a,0x48c7d695db12505b,0x628ad88106d10008,0x8a428c7d18b8577,0x18b19b99b92280a9,0x31cf18be798b8bc7,0x399b002002492050,0x152162492481d6c6,0x4769231758876c46,0x1e9416d8a2b62041] := by decide +kernel
theorem a35 : R 280 6 (p [0x1160408d9d4cd1,0x3a65af1821ce128,0x250245c39c5e783,0xff0e6086fa357422,0x50439c30783ef356,0xcad1ab808532210,0xd9e72e70e6ac1f1a,0x2da4a52a25008739,0xab8a2f3878868d5e,0x44845928942ff8a4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (A (s a34) (s a35)))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk B p9u3d3 p9u3d4 286 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem a0 : Q 0 [0x40072480c,0xf084312910ee2045,0x75a90c51451409c5,0xcf14745000f428,0xaa140c749205fa4e,0x8a0c651a894ea853,0xb0360fa4827d249d,0x8338ea252760b194,0x4c1436897416e284,0xc97da276dee057aa,0x283814e0e0487b95,0x4660e07dc0fa4a3d,0xd524524127120fa4,0x827f7a0aa0aaa84d,0x50982083e83e83e8,0x3efa02f0012e811e,0x87555150cdd1982,0x46609000cc123303,0x304a490cc6607f55,0x1a3319831554660b,0x19aaaaa3319809d5,0x1982d5000000ee0d,0x88241a2820000da,0x4134a55c1281f400,0x6834120943306834,0x1209428a4eaa306a,0x74129d4e97492037,0xa428300ce8d4ea75,0x3a9d4ebb7381b07d,0x9ccd24a0ce3a894,0xa0b1d448aea14264,0x801d124817c902b9,0x204f02380fcd0980,0xdc924924951a55dd,0xf405e492492e809c,0x925d0984c03e4824,0x4a00001700003c1a,0x2820904824120925,0x68e0907d09bac000,0x120943309800904a,0x1426090492007409] := by decide +kernel
theorem a1 : Q 8 [0x4504507382080,0x778a2820516d0284,0x4004516d14515521,0x825d22ea90d549ab,0x2b54d6aa6d5045b4,0x1072041176c0e045,0x8178a43047a45c56,0xd8b2b14d62a6c11b,0x208a0e71b0c0838,0x621656290c10e9,0x171520e2a41c5358,0xb1349d4924ea1415,0x194a149037d20910,0x804818e860415e82,0x8202f822d093a14,0x29242a5026122028,0x524a320210808428,0xa1d608f52508208,0xae287d80a10a149,0x2141519091014292,0x8c8010850850850c,0x2969209405494245,0x404f045a142a149,0x20749552a150837d,0xabe9240e92833c86,0xa950a8502fe156ba,0x48bc47029d67eeb4,0xa021e4a918a4a80e,0xe06f023836805f36,0x88613a0145240a40,0x8a0d7c91030281c0,0x8441181aa8a28,0x2082082037041b41] := by decide +kernel
theorem a2 : Q 16 [0x4901e6693732480,0xa814f924c157c43c,0x11fc0af15b7a5793,0x3fa0b36d81da4d30,0x24304860845c5758,0x24306560a67e4901,0xda49a29149a4d2bd,0x2bc10fd4b05b7a57,0x97de925a4492414f,0xd22d2051d69027ea,0x695cac864309b841,0xc14eeb21c6c8699f,0x9240768147d01da0,0x3b4dccc0e079db92,0x190fd097faeb09b6,0xfd95fa4392407681,0x3fd390768083a607,0x3cedc90c87e83ff,0xd04f84db7ecafd21,0xef76bb0a083826e0,0xe0427b9149042609,0x3bd07d2425f89141,0x703eec1bf6c608a,0x8a284c50982083e,0x83e83e83efa12724,0x23e4845c9087841c,0x934164b249249241,0xfe4fb6391924924b,0xa0b2497426e920f7] := by decide +kernel
theorem a3 : Q 24 [0x5,0x205205234148000d,0x16f0a053c040a,0x12861e595837dabf,0x2a57e535da927041,0x545141b45045d4d0,0x41b5154514117504,0x504262b2085fc554,0x554554162b2a9a28,0xa28a2b22ea28a2b2,0x29a2eba8068001c0,0x2de200905dd10,0xd031d24d4ad10c14,0xd800014e8005bc00,0x29d005027e052815,0x9172cae52182fd5a,0xf2a4e521db130000,0x200252b44341674,0x91751b46bd134924,0x82ce90a0c6522924,0x9985407d48c29250,0x671946a5058ca362,0x44ba0b78ca2648a4,0x910d052241349a57,0x88782bf967e0c6f1,0xaf44c1055145042b,0xe282284c1d45d41b,0x5514504509822926,0x83e836a22aa2aa29,0x2a82d5655058a28a,0x48a1315917514914,0x915914d09a8c5249] := by decide +kernel
theorem a4 : Q 32 [0xcc0a85428,0xa1500001075c50df,0x8a05400381c0e001,0x441c0e045d700084,0x4141d785302383ad,0x681cf1454a204104,0x36e08215f055a083,0x683032e002811410,0x141a2a10821100,0x8250cd555215d145,0x1521451435e08228,0xba8a89145d4509d0,0xa2920520450450f,0x3e488181041c0000,0x8441185385141041,0x410d3820ea0801d,0xf41d70e7aaa8a866,0xe8cc123304800660,0x9198198252485833,0x19871d5468cc6628,0x2aaa33058cd55551,0x98cc33ea8cc16a82,0x8cc37e2821b7141,0x1435e092c509821a,0x7198cc5045d49629,0x20fa2ba0fa28cc66,0x3319920fa2ba330c,0xf8a28a48a1315d14,0x26284c5245098a4a,0x4924197485063291,0x4924ea80da8c7494,0x9280c651a9416328,0xd8a328d14264863d,0x430a4994a56430e9,0x42282918524905dd,0x4042ae918524a2b1,0x946b28f74a0b1946,0xc51946b2a3175175] := by decide +kernel
theorem a5 : Q 40 [0x8a08a20f,0x141021f145040a2d,0xa05088081c28a2aa,0x1f70ef8ad510baa9,0x35536a9ad521aa08,0xb6820ec0822ed81d,0x9022fec556f875dd,0x62b6c54d8a6b1486,0x8d810451078d860,0x41c0640e82881c50,0xf7873dd62a41c548,0x38a6b14860054054,0x1a842a835085542a,0xa85828a956558aaa,0xadf5554ac5554a25,0x5555504154514117,0x506d17506d175655,0x145d4114860da2ea,0x87fc506d1555590,0x4962f2a87bd55456,0x45645e45645145d4,0x5d45d45d4108820d,0x8146043fe0020d,0xc2942a0414ca0602,0x2eb81b4107036838,0x5c28a082083e8208,0x208208213041f42a,0xa8cc3ee84205555b,0xe05543de00141a85,0x5551551524858ac6,0x555416aaa282aaa0,0xb55555505aaaaaaa,0xa0b54105514506d1,0x41141b5117525514,0x5045d41141b45741,0xb455455550556550,0x58a28a2ea2b3ad4c,0x5345145645345d75] := by decide +kernel
theorem a6 : Q 48 [0x1215d,0xe0002870009fc1a2,0x8209048241209279,0x60907d09c8c00012,0x943300120942a74,0x12488fd024913b92,0x26f244ce25f24d05,0x92c924924912b93e,0xd8e46492492e82c9,0x25d09ba4893e00e2,0xbbe49048e2839173,0x731984c0dc01c0de,0x241f4269cfc1bf79,0x726073b306e3b85d,0xecdcc745760a1324,0x47f1d041d5514504,0x5d41b45d41b41b51,0x545175045958368b,0xa8222f1411555590,0x4962f2a881d55456,0x45645e45645145d4,0x5d45d45d40000a40,0x8001208dd4ad10d3,0xad46d267c10c189c,0x9203b411be80ed37,0x301da6e660703b10,0xc87e863fd7584db7,0xecafd4cfc9149221,0xa0a4452283bca4c2,0x2fc1ffc227ceb063,0x78d7886082a8a282,0x2271411416092c5d,0x41b5514504509822,0x920fa8c8c1b51155,0x15554907d5595416,0x28a292284c5645d4,0x52452456453426a3] := by decide +kernel
theorem a7 : Q 56 [0x9036,0x200e41669304d494,0x803924dca1000c0,0x284e7cdcb1a659a,0x885026f524944018,0x8039050749b95250,0x200e49b940400380,0x630a66e58922c0e,0x932cd49410267524,0x9600e00e40769967,0x1170070062c7573c,0x80ed32cc57e6b88b,0x803803dd3c2b7a53,0x9f853fd3e5c01eda,0x659c9740451e2871,0x2fcb71af2cc48f13,0x1060a080000423,0x85208445579630cd,0x5545d050d8a28a28,0x2c5d05175163a28a,0x2ea853b6c2bf1000,0xf258105273f03cb5,0x300f4d34d304c502,0x7f828bb6e76c1bdb,0x7ba9545070adc1c0,0xdef08d5f703ee07d,0xc0fa48abd5058a48,0x28ea41f426297de8,0x2aab9505aa130410,0x6d06d07d07df5f70,0x37054f24829f141d,0x378e330370370370,0x37bd07d098a5e4c0,0xe98371dc2e98371d,0xc286c509922578ee,0xd86ea6082a8a282,0x28f1416092c5045d,0x41b55145045241f5,0x1918a13041b51155,0x54907d5415795416,0x292284c5145e45d4,0x5245245e45e42753] := by decide +kernel
theorem a8 : Q 64 [0x249691243474b4,0x8867e94833792298,0x65ea2fd5f8ce629f,0xe5f8f87e3f18c9c5,0xdfb2d34541881641,0x808aab179633e18b,0xab17c62f8c516fa4,0x93292072490cfd48,0xa28be28be72e70e6,0xac1f1a18fc920a0e,0x8337d05e66e60a0e,0x985145d9d6eabf58,0x9fe8a5c16e67f60b,0xfe8b5d249219783a,0x24929b94a33a29c8,0x313afd561be586dc,0xde1b83384dc2ee8c,0x3d2492193af1a645,0x63a863e9249d76e,0x701f524ea76031d4,0x4a753b058ea24574,0x263174ec74509ba3,0xf2460e48bfc917b,0x8bbc5ce68b7c9649,0x24924a8d2aeefa2d,0x724924977d249742,0x61316793206e4828,0x3306e4dcc803920b,0x1f4525100d85330a,0x9e4510204eea489b] := by decide +kernel
theorem a9 : Q 72 [0x249241ab8a0ee,0x64ba492606d9706d,0xdc1b926077319d30,0xbb98ce8284c9157e,0x9b9dce82cd819b69,0xb68082a77054ee0d,0xec54e7837b0591e0,0xbed0ed25a449243b,0xd22c3b5076819066,0xeb211a9dc4698f11,0xdec56e9cfbdafdc4,0x79b8a29145117108,0xa28a688bdabc98fd,0xd3cd6f04d7227069,0xe92490d3d32a5141,0x8ea35249328b80fb,0x1d448ed24ca66031,0xd44a6533058ea245,0x775a9a663a1b8ea2,0x5265240e49243478,0xa45145f145f054f3,0x873560f8d0c1d248,0x151249240c4a28be,0x28be72e78e6afc7e,0x342ff49207449249,0x44a6894517c517ce,0x5ce1c6d783e342f7] := by decide +kernel
theorem a10 : Q 80 [0x924,0x90dfc1d12494dca5,0x345018a02ca8bd56,0x1be586f861bd584f,0xc6e8d7d2412482a5,0x85449088259530b,0x70e73a72370d6090,0xd0ddc00001bb8342,0x209068a080003690,0x4d295704a07d001a,0xd04825020d06824,0x1285149d5460d4e8,0x2409228808039229,0xb940400393a630a6,0x6e9a10c9145a4cb3,0x5069f10206dea41b,0x3c928000036f0483,0x4120d14100004824,0x120906d440048241,0x2094a824120904a1,0x53a094e82524921b,0x3a42831948a49266,0x1501f5230a494063,0x28d4a0b1946c4897,0x46bf1944a45a48b5,0xa445a48b49691252,0xee0d1d49144b34c,0x7acda0e2c7573acd,0xadf69ae5493c5228,0x8b8a4516d5e4c7ee,0x9ee18299fc357913] := by decide +kernel
theorem a11 : Q 88 [0x4154514114,0x16092c504962ea0d,0xaa8a284c114907d4,0x6462820da88aaaa4,0x83eaa0abcaa0b149,0x14914517915909d4,0xc5098a48ba8bc824,0x40c0000340f7c1a2,0x8209048249523824,0x120907d09c8c0001,0x209433001209247a,0xe8129d048a091e79,0x23c724d1df9a3b70,0x592c92491d792493,0xed8e46492492e82c,0x925d2474e132606e,0x230d8b314d88e25c,0x472cc9722ce4141d,0x1179671671673023,0x9fd3445e9a682c14,0x71f369398038b391,0x5174967327330a39,0x7d37325939cae25c,0x92acf4d37319562a,0xb575dcee79a9820,0x8a08a0b0473e2822,0x83a8a39707514260,0xd2284c1142608a13,0x446a82c1f55058a,0x282284d5058a88a1,0x314262a228a2da28,0x4c5098b6aa2aa28e,0x3d5155175545d550,0x58b2aa0b155058cd,0x51426a8aaf2331c3,0xaaa82d535535505a,0xaa92cd5555555795,0x595416aabcabca49,0x24a2506fe929ab87,0x386b9d39c3c6b513] := by decide +kernel
theorem a12 : Q 96 [0x26542994902ca8ca,0xa542a14920749552,0xa150a661527a661b,0xb9a556e94d2548c5,0x2546b23f7049668e,0xdd1a853b0064003c,0xb245e0414ab7054c,0x3d34d3109f4c1b1,0x40f7e0a2edb60dc0,0x1c01c9cc803141de,0xc9649ccc090ff492,0x80e4c0e9b98ce9a6,0xe633cd4c582ea2eb,0xb9dcf35380390392,0x40d8a0e8cee63309,0x81bc483e84c85fbd,0x803903781d306e3b,0x85f74763a1b2238b,0x509923af8ee0dee,0x76deea55141c0ee4,0x121fe11abee07dc0,0xfb81f4921baa0b14,0x907d0990bf7a0a3a,0x9055572a0b542608,0x20fa0fbe8fbc1b41,0xb524932a54ea6450,0x623524cca9d954ae,0x9d80fb1265329d4e,0xc06215dd6a6999ca,0x6606d3b0369d1540,0xdc4cbc920a0e8ce2,0x13c6606e06e06c36,0x957de83e84dcffbd,0x81b9303a60dc7450,0xdcd058284c91ebc7,0x706f06dd20fba417,0x207b2407258ffd91,0xfbbaebb5352b86fd,0x1f786dd75d0dfa1b,0x74263e77436e84dd] := by decide +kernel
theorem a13 : Q 104 [0x49248283b,0x992e8cc90373036c,0xb836ee926077319d,0x34dcc6741426490d,0xc59b9dce82cd819b,0x69b68083eb051fe0,0xbec555b8239f0591,0xe0bed0ec76f47496,0x1da8924b48b0ed41,0xda064954c237d88e,0x76237df2ab7d56ce,0x23d5c920a0e9ce92,0x8bccdcc175074c2f,0x22cdb9f5a3ffd7df,0xa42f05ad9fdd5faf,0xb9037240dc141d26,0xe6401c9945251248,0x1cd8520451420f82,0x79ea49036200e41,0x669304d494080391,0x4dca1000e001c028,0x55b81a659a8a105c,0x503c752000c04504,0x141a28042385208,0x440c33555d051452,0x38a28a0b170b1d1,0x45d458e8a281a98b,0x3ec030a70042206,0x14c003d34d34c3ff,0xc28a077f36db9db9] := by decide +kernel
theorem a14 : Q 112 [0x1006200,0xe49050669b952502,0xe28ecdca02001c,0x1853000d08628a28,0xa119c140822ba925,0x9250200d49836800,0x2001c00846001a10,0xc512846f8a28a117,0xe0a28227a9199194,0x924ea233a428308b,0xe8d493a9d4ca2e03,0xec75129d4ea5018e,0xa253a9d81b14262b,0xaa3a891426890000,0x4822b80089e0d141,0x1209048048241b,0x51048240048252a0,0x904a745098241281,0x2284c13200f99241,0x41d25dcd324e6607,0xdd3734c981d3726a,0x8e33a69b98c8b05d,0x4d51c6773cd4f720,0x82a8a2822836ca2e,0xae8a0daa8a2ea08a,0xda286c1b4504555,0x5055e5505aa08a28,0xbc8ac8a28baea2ea,0x28baf35317949940,0xe8924a08a08cb8cb,0x903894f9ab065693,0x724920a0e8cee64b,0x24e407303ee92501,0xc981d37319d348e8,0x6c88e2cdcc7773b9] := by decide +kernel
theorem a15 : Q 120 [0x400044a749351b,0x4eb1c311b5130000,0x2900009224fa49a1,0x58e188d88dc89801,0x8000d00000606800,0x6300c02478c0ac8b,0x24ba2f168bc5c6d7,0x74afdd3bf9b07600,0x8208205050a0a00d,0x20a02f6c5c5aabb1,0x56ce2afdc555f8b8,0xb0000091e01a2820,0xd0a9a00145d40350,0xa856717db7716eb6,0xc95b3938b05bef60,0x403b0201a41c0a23,0xf828002921c549c6,0xdd62f0c54838a907,0x1520e0823f8a280a,0x8440aa8a551514a8,0xbac5414aaaa849f6,0xc6647719aec6694f,0x19f0c669319fec00,0xd00a4003400521,0x41d80a21296e5399,0x1bc572a4e535da43] := by decide +kernel
theorem a16 : Q 128 [0x50c29295926ba5,0xa5bd89185244bf4,0x94ba246149292328,0xd4a48ca35951aaa3,0x28d8cee5951a4ca6,0x6152a4968918532a,0x54ca4a5d232914ca,0x6532999cce51aca5,0x24651aaa8ca3773b,0x9148148025205200,0x2204b70000e2012,0x44a4d79499f1bc1,0xa2d6f452bf2a49d3,0x2a54ca9532a5c4b8,0xb34a5492d1532c8d,0x4a9245e92554a524,0x95222a92a472cf2c,0xd99499eccacca4b5,0x9ca96f527b24af25,0x3927e524b92d67cc,0xacb3cf3cb2487679,0x64964b0110290008,0x8008802988002201,0x21433db8078acd26,0x39bc33526cab1c00,0x43400012dc40004,0x4bf4c3f503094f1c,0x309349b000a40880,0x25b8148110048f88,0xa52a411292be549,0xc6c568f0d149cb13] := by decide +kernel
theorem a17 : Q 136 [0x124e62,0xce4545dcc97728b9,0xcc59ce6614a4fb99,0x2e92c6673896ab38,0x9739d37319d1528f,0xc6555773b9140145,0x4822f6c022949c0,0x155ed820d150a28b,0x8505505515514142,0xa145141628b8b045,0x145058a08a28a28b,0x3b145058540aaab7,0xc0aa947c00283550,0x4a55955516145d51,0x55552052aa82d556,0x255505ab12aaaaa8,0x2d55632aaa217024,0x8a20200e48a6e540,0x38007000e0142ee,0x1a10a994cb3525,0x8a2850727ba14139,0xd492c9281006a498,0x36a001802001c0a8,0x5dc0034219148a33,0x14287c514509fe33,0x15504df523323292,0x7536d2283a433561,0x3fd1a9d4ea49945c,0x1982e3a8944a753a,0x9d81b19929419c75,0x1233754751233277,0xa2406d93dd519a54,0x5198240033048cc0,0xcc13000c66335d8c,0xc669029554660b19,0xc4aab12a331993bd,0x51982d554660b19c,0x7400486d804e7001,0x37c1aa8a09048009,0x9048cc26482412,0x904a75505800904,0xa541209409541609] := by decide +kernel
theorem a18 : Q 144 [0x1273398b3915177,0x3259280e73167399,0x852a3ee64ba46673,0x896ab389739d3731,0x9d1529fc6555773b,0x9011000a40070000,0x442c230005800414,0x19ed943c56ca4d98,0x5bb26bd48780a061,0xb03a6db604105b60,0xf6c16d8abb0473e0,0xdec17ded34da6986,0xc8180e0469812a38,0x2527053be2aec1bd,0x8236041041828b85,0x41db60447b0bdb1,0x557eaaec5c58a397,0x16f62ced50410010,0xec0820e29b822b6,0xc556fb6dd628e3c5,0x358adb1537b0201d,0x8100d2083914bc10,0x2040529f8a51f27b,0xbac54838a6b1520e,0x2c4c105372978aa8,0xc02a1102ab846a82,0xa8baa55554554a2e,0xab19871c66bb19a4,0xc66387199ac66c17] := by decide +kernel
theorem a19 : Q 152 [0xa150,0xa4903a4aa950a84b,0x3f8349207494b2e5,0x8f54a85428b0f08a,0xd3ae0af15fe95da5,0x34952314950ddcad,0xe2ef0444e55f083a,0xb400414282000283,0x4500846001821183,0x355516215d145885,0x14516f8a282c5145,0xd4544a0039242cb8,0x4218948877302976,0xa43145145027142b,0x3c51d14155d0a2a8,0x54293294ac963d28,0x450524932a025774,0x8c2925018ca35282,0xc651aca3de28ca35,0x9518ba8baa8540d2,0x48b0e93a2831946a,0x253aa14ec241f426,0xf349276031d44a4e,0xc1632898286d12e8,0xd7c509920ff44edb,0xdd4aa2838afe0e04,0xaef846afb81f703e,0xe07d2431ea82c524,0x147520fa1379ef41,0x54155505aa130410,0x6d06d07d07df45ae,0x9d49974922b7a428,0x30ace8d4ea753a9d,0x4ebb7381b07d09a4,0x3d24a031d44a5058,0xea245750a1324a9e,0x8904881800157c00,0x557068a082412090,0x48249158241f4272,0x3000048250cc0048,0x250a09049254f409] := by decide +kernel
theorem a20 : Q 160 [0x8,0x80000002402a5aa5,0x8158a58e98087aa5,0x80001100002db888,0x1200b5e8169e97,0x4b158ac562b15f4c,0xabe10775bac005b7,0x20000c8001a20a,0x8560562963a60aae,0x562bac000b5e000,0x88a0800009500042,0xcce664ccc948f93c,0xb24a9e1399800169,0xc002200001200048,0x35d6eb25d64d2c9,0x703920f775d693a9,0x249d4282a3294292,0x2cfa4122100940d4,0xc29410410c1c1011,0xf093a1429242a502,0x6122028524a32021,0x8084280a1771494,0x208217f8a022e028,0x4285248505464244,0x50a4a3200421421,0x421430a5241280a9,0x2848a085ee080878] := by decide +kernel
theorem a21 : Q 168 [0x924283124a249,0x406242247e247e4c,0xe247e72c54c3a17b,0xa4903a249173d03a,0x171d25344096fd02,0x5af491f48fcce673,0x399f2f97334c395b,0xc5de922e7a492496,0xa851621267267123,0xf397266aa61d0b9c,0x1054545885645150,0xa2a56663399aa91f,0x5796aa61d5998a2d,0xf92171c211453580,0x5174cf4cf247f72d,0x54c3c2b3c99a4916,0xfd21418924a2b125,0x5885354ce661b99,0x86d23e1be582e66e,0x8b3d241215009000,0x1414204a5c75a75a,0xe9a59f822274eb00,0x2000008042b42b,0x2b14b1d301174eb] := by decide +kernel
theorem a22 : Q 176 [0x142926ea,0x147350a3139cce6a,0x1508a4828a49230f,0xa06d963a8c2e9251,0x58ea307a5058e981,0xcbfe8bef117be3a8,0x91416284d2045028,0x20849215322a054b,0x20ec14bb05556214,0x5828a28a5e788514,0x1628a2eb0576001a,0x921cc44214144a48,0x1cc0a9548628a04e,0x28a285df8a3a2a2e,0xba1454a16524a548,0x50632034924ca80f,0xb1901a49406326a8,0xd1a941633cd4d1b1,0x4651a2ea6a8d1a92,0x49489259449485c7,0x8876296dd4423a5a,0x2c568be9b29172cb,0x963c762b4921da49,0x601a2d2847692494,0x9076a14928a0ed42,0x9681b83b50aaea83,0xb468eee780603012,0xa10940124211128,0x252e0ae0ae74e74c,0x548ba1bba490aa24,0x928a4424ce4ce4ce,0x247e72e6698742ff] := by decide +kernel
theorem a23 : Q 184 [0x1122e611ac92170,0x3ec43b98e726823d,0x18b3d84720ef6d3,0x4da6333e82c303c1,0x45db73b73b41dc1d,0xc920a0ee64b08de1,0xb83b83b81b1da87e,0x6f3a0fb2aef08e0,0x6e4c0ee633a06f4d,0xcc743665fd0509ba,0x5ff8ee1437b9c1b0,0x142924a3a0042142,0x1010850042292090,0xa9464235041195c5,0x5f701041239a4ea,0x10a10a10809248b4,0xa0924824928e842,0xb29464236251d089,0x145800721a9c4121,0xce002634fa10c924,0x83bc08a90f9836a4,0xce28a29836a442a3,0x17a14590bbf23aa1,0x469750a39a851a3c,0xe6734687508aab05,0x14924ca2e0267f8e,0xa33ba494063a8cde,0x94163a66732fa32b,0x8a64f50c8e8914bc,0xe284c0a15008a730,0x504821114120844,0x540a9414282818aa,0xaaa160a28a131528,0x85645145141628a1,0x3145d4517542148c,0x7e1048e602463742,0x101249215a045954,0x74215a4824a3a124,0x62f48285d7089145] := by decide +kernel
theorem a24 : Q 192 [0x10ee1593a8542a14,0x3b8564ea150a870e,0xc470768b4924a48a,0x14928a08d429686a,0x78a154c7ea298060,0x34a29836a0ed41dc,0x920a0cdca92a510e,0xe2c91720ed28628a,0x2868f88146274083,0x24b24ba4da08f022,0xc5dcc3b40a2e6804,0xd00c68334c69f030,0xc2a8c6f00c300c0,0x92481b98535bc647,0x78774c924c2e01c2,0x74764cae01c3436a,0x3dec774c039086ee,0x7a42a92a9aaab806,0x3400721b1c4121c,0xc40260da10a8a204,0x579cc1b4a1914522,0x9836b286bf885461,0xf428b216e4641082,0x281942a302730011,0x4d6f8520820828d5,0xe0e552408af30419,0x2e4bb54555504104,0x1f4104104cfe0820,0x836820fa9050a491,0xcd20914927524ea1,0x415194024215305d,0xa08208cee0830b80,0x1429249474210a10,0xa108010850542ed2,0x7524330546423524,0x11a8208cdea83078] := by decide +kernel
theorem a25 : Q 200 [0x71700038780,0xe000069bb925800,0x25404098bd564ccc,0x96d923d7244afe80,0xbc0340001a01c000,0xdee3010045d7493,0x71030db03cf0277c,0x4300000100000608,0x2383a3981586d81e,0x381378243000001c,0x40000b046ff4,0x7314b0db04570267,0xd2b00003400dee00,0x1a000dbe20ec0602,0x5036b9bbcdce627,0x39957c564e78d8db,0xc4be13721800006d,0xf00d070006e49600,0x6a14035020b24b4,0xf3987d5648ac96d9,0x23af2447fe90c000,0x36b800e000068dc,0x92c0010a0204bde9,0xff25d64b6c91d392,0x6cff424f000c0100,0xc01306e251290d8,0xf302a59077225165,0x1434ba1524dd4919] := by decide +kernel
theorem a26 : Q 208 [0x6c01d964a828026,0x820815562ccc66db,0x1480e2f8c50d78a7,0x5f924141d0eafa0b,0xccdccdc9a9e7141d,0x3724bc28a2ec67f5,0x5fa007f521e0b6df,0xa3eff589e00001d3,0xc007000034d5b900,0x4a8081327aadd99,0xbadb747cee8c5c26,0x747d34da69840038,0x4408086a4139f82,0x7305d62c6c114782,0x15fd1300d0000680,0x2020039b800100e2,0xe140d18fc40c40c2,0xbbc047c105780000,0xe6e01c9c0001c7c,0x4c03000070f08e5e,0x8e6236050f814e00,0xe4e1003000004b,0x1a010518dc0ac3,0x6c0f7c09fc185c12,0x18001c7c03408800,0xd01200d012069a8,0xd6565e2b15922b25,0x48e4f2c907fba09f] := by decide +kernel
theorem a27 : Q 216 [0x248248f,0x6e943d38492864c7,0x9f416070f10f5f0e,0x7237053e081bc249,0x1e9c258241044b40,0x830d3f2671b7084f,0x3c62819d19df6141,0x71e7c1c0e149781,0x25e0496cacbc1259,0xa08a28a28a082082,0x90f5584d21e0b487,0x84dcfe1314bfa2d7,0xd000088380001e,0x1c001408bbe8d2e9,0x32e9b6883ebc6081,0x7c00000400000002,0x1047974735334db4,0x4175e30df815c000,0x70000004000582,0x3c7a39a48fa6da23,0x3af18204f0000340,0xf0e003b78d00148,0xd43ab80a63a783b,0xf9ddcd1e732b7ccc,0xa0f1b193f8c36e04,0x70003b7800018000,0x12c020a343a99a6d,0xa207af1a3b38a03f] := by decide +kernel
theorem a28 : Q 224 [0x1f9c00700,0x34611d20008501,0x281a6af55922b25,0xb6490dc9157fa43d,0x85041c7df0712c1c,0x292f024bc092cd04,0x5045258ba8a0824b,0x4104964b79aac26,0xb4705b6c2642f09a,0x73fd7d8000008002,0x82976976976,0x176156e139e2bec0,0xc00060000023e78,0x30006300cf8e00,0x2363cfa2cfae8b5d,0xa2d76bb5dd29cf2b,0xfe6d248f9e004900,0x82082a4141531771,0x76976956e939e095,0xdd2ec000f8e00110,0x90002401a81a,0x2b15922b26964f4c,0x90c7baeb00000220,0x18800035210,0x47bf47342b51b513,0x434f040ee932924a,0x114151247b749040,0x838bc99c353c4cbc,0x4cbc1538ae974307] := by decide +kernel
theorem a29 : Q 232 [0x92,0x1240fa52501098f,0xbe9081203f036f88,0x81787391b8247041,0x7e0000203c007000,0x4406b72000b0081,0x4d06bf55bb3375b,0x6e911ddf184c16e0,0x1080900042021da,0x2101200068067ff,0x471f43b4038ec560,0x31580f968ab5cb0f,0x134923ffa4283124,0x940624a0b10aca14,0xd5339986e661b48f,0x86f960b4c3ba35f0,0x8000924252e3ae,0x3ae3ae74c148ba89,0x800087000400054b,0x42b02b1d30eb02b9,0x1390440401cc7ef5,0x2407e7044c7df80e,0x921d5f1fdf1cf005,0xc58de15be00198fd,0xe36da6801076c23d,0xb08c135b8200f057,0x62e2c121f837bd3b] := by decide +kernel
theorem a30 : Q 240 [0x49292a08049,0x207d480068208f0f,0x81bdc439c41fc8dc,0x163820df10810810,0x802423b000024200,0x120223db8273703,0xb5db8ed06e03c180,0xd5ce8b57cb3e9275,0x76a0ee4905066e5,0x495283b9b94a3a94,0x43b8b245c83b4a18,0xa28a1dfe2051bbd0,0x20c92c92c1dc1da0,0xfd06f248283b9417,0xa09e4b1901c1dc1d,0xc40b8ed00f297a96,0x9fde53ebe11c1dc,0x981dcc674d3730f7,0xe7af3bbe829cfce5,0xe6e79a8a2ee77200,0x20a150a08000a0d1,0x4021180d0423066a,0xaa2c143685162145,0x14ebe28a28a0b145,0x1751632a451443b9,0xb23e7a90c5143d3c,0x41c9d6417e8de15,0xf8a0cf873492481c,0x92954c7ef54c294d,0x14514a083ca09cb2,0xe2be527c9af521ca,0x7341141005249207,0xd249408481c363c8,0x1c81c5778a0c749b] := by decide +kernel
theorem a31 : Q 248 [0x290,0x29008068016000a5,0x2a0529160a05168a,0x19d15593db451fe8,0xaae76fb861861850,0xcf0a243518ed0bf0,0xc30c20325463b42b,0xc3080cd518ed09e0,0xb01c2a31dc2c82c0,0xdb6030a46148d803,0xb6050be09adc14e3,0x8bdb051fe0b83f4e,0xc5028a280aaa08a2,0x9c00a2e42aa85719,0xa71d5edabdb551fe,0xaa9dc59da45a48b4,0xe88b48b4922d4d1,0x250589171452a13e,0x555bbdb9534f6bed,0x173b000840108005,0x22a0000804238558,0xed847f84d384ff82,0x5b4a0ee09306d20a,0x21da510ee2552ee4,0x1da813d372948a28,0xa1e5e2551c1d4164,0x66475283b824c1b4,0x82510ee21dc43b88,0x152c83b4a19228a4,0xc2cdca8ca9143c7c,0x42a37fa145919919] := by decide +kernel
theorem a32 : Q 256 [0x180c051322,0x5c6db4174c28bb6e,0x76c0a1fc179ab8b0,0x7d60ced42b550a44,0x7a855baa21d42a11,0x4d075492487f4090,0xf58ea437a4945758,0xea55fa505d63babe,0xd6b16b1d448ba8ba,0x8451000034005234,0x521443b80a2129,0xce52c79cc572a4e5,0x4c7da4392499443b,0xc92480e98472611c,0x9938f90df8aef976,0xe2f7af5ec104107,0x60602083b0a28384,0x7340411538e2aafd,0x55d8aabf17162fac,0x553ba49240e928ed,0x252a984715294d14,0x51020f273398af94,0x9f298fd4872c4e49,0x1da41d88c111cc2,0x398470462edccd30,0x38111ed6aaed7dfa,0xbb05e2edbd88df63,0x6980c11d82201984,0x78480aac10f382bb,0x15260b2c1358217f] := by decide +kernel
theorem a33 : Q 264 [0x4210000,0x964905041126f0d8,0xf187f197126e290d,0x26d2492941d251da,0x53225e2a529668a0,0x2b3891041e4e6731,0x5f293e4e7a90e589,0xa49251449410e70e,0x71d71270e6090d44,0xc410487300080068,0x4310294514514c1b,0x4a1afe2885164664,0x6628a64a28a492e3,0x9e15e49e4c78a43c,0x73913104121cc002,0x60da10c054514514,0x5306d4510a8d5e28,0xb233232080002002,0x81041c2e0410459d,0x8a88f55762f6c547,0xf8aa7705f7047240,0x7698468b0447308e,0x682ec8979a21df02,0x83b5a73b510e735,0xd949f176a63c479b] := by decide +kernel
theorem a34 : Q 272 [0x2,0x94942810410c0fc,0xf117f0e705723706,0xae090e44c1046c01,0x41066141808381c,0x8b3b152ceaaec56,0xd8beb154ee0bee49,0x460ed20ec06088e,0x611cc2382ec8b79a,0x6041076b4e76a29c,0xfee7d72a3925ed53,0xb88f36924b288b78,0x897889f87df0491f,0x115f248283a22bf5,0x305e66e66e4d4f38,0xba83a6e4978514d9,0xb9d3b55fafbf539e,0xbc5fbabf5f60000,0x200000c010424b3,0xa44785d86d87d8bd,0x82fb000034118023,0xd00089f1046e2,0x301022340476a29e,0xd443805d769dfc5d,0xb7b11e6c000044f8,0x68381a00dc9a000,0x6a549601a812582c,0x92d3ce87f43392b4,0x727164bec97dfafb] := by decide +kernel
theorem a35 : Q 280 [0x49,0x239d018048225a42,0x48ef04189379038,0x4bf8cb85b142ee93,0x60008248e748df48,0x1f44b748cfc16f49,0x1be9252839530a53,0x22de24a59a280ace,0x244107939a05d00f,0xc92bf9d5eb2b9626,0x9329207288d74924,0x8cf9141042dc49bc,0x577ce1cd5824349b,0x492d22cd248cf4b4,0x8b349488af837f01,0xc9295a94b3d5acce,0x6247e5acf87690e5,0x89a4804a289290e7,0x118f297094f3560c,0xad44d04821004024,0x7a1118f0e71d723,0x70d60859d44e4525,0x42651452639ea5e2,0x4fed58b2bc8bf913] := by decide +kernel
theorem a36 : R 288 2 (p [0x28,0x524903a4a9248e75,0x308d530a53452c51,0x4a083c9cce6bb7e4,0x9afca63f50c3ca92,0x752a52a07450a491,0xbea611c52a534514,0x4083c9cd07e837e4,0x99fcb41f595ca927]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36)))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk B p9u3d2 p9u3d3 290 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem a0 : Q 0 [0x234a34a34da2346,0x907fa34a34da2346,0x9441ce0dfb419e0a,0x7451940df2a32b95,0x90c8604f49b90d26,0x4335c4e2789d68a6,0xe441375a09b91d85,0x41c23070369a282,0xe06dc0e25822822,0x822ea082082083a8,0x3df521811d26e0b4,0x9eb2bd4d7aa6cd07,0x79a89a8839cd4547,0xada492692efa0973,0x4d34d51ba0b34d51,0xb3ab3ad4c864301b,0xabdd069341cad064,0x3a1a6c2211000001,0xbe00381a11068453,0xa110000880d60d80,0x2198081408643c4,0x1af8a4df16de32bc,0x4d6e34deb75bb0a0,0x83819e0e07dc4b14,0xd042609bad07d354,0x7911410703ee07d2,0x41141141f4509820,0x83e83e83e83e90c8,0x6e3063b8d6bec36d,0xb8e56e335b8d361b,0x2586c17e1305bfa0,0xaf053fbc84fdf437,0xe827c3613f7d0dfa,0x970dfa13f427efa,0x4321823c10e02f75,0x90db72b9590d37ea,0x8aa81fc5455140ee,0xa8a06f545545d466,0x48a1354162aa2aa0,0xb19aa284d5355355,0x3553555416aaa0b5,0x496caaaaaa82d554,0x8643013a4dda6c37,0x69b0dda72b699ada,0x69bc526e0676cbe2,0x5fc40ae04fc5d61,0x811c07e4375b4f8d,0x6f1ade35bc6b7880,0xdeb6af7c526e533d,0xb8c05eb5f75e38e3,0x894c04e5341e27bc,0x7129b0ca683c4f65,0x3c4a683c403e0170,0x7b0e860077de243] := by decide +kernel
theorem a1 : Q 8 [0x1ad,0xd6ec2820e0c78381,0x9ee4534109826eb,0x41f4d51e441f5d14,0x10703ee07dc1bb6c,0x608a08a284f06c10,0x41f41f41f41f42ae,0xa1f71861dc6eb61b,0x6dc69b719adc6435,0x45542fe2a2a8a177,0x5450b7aa2aa2ea33,0x24509aa0b1551550,0x58cd51426a9aa9aa,0x9aa9aaeacaaa82d5,0x5416aeaa92d55555,0x416aaa14f50f847d,0xd6d3fdb4ff6d34db,0x4cd6d3218a68a0b1,0x998d50b3aa48ba82,0xc2bea9229aa82cc6,0x431753546a82c93d,0x8ba92a1f19aaa8aa,0x82c554862eaa82c5,0xabaa0b1755466a8,0xcc66e8a135436330,0xa78cda633573aaaa,0xaeaa0b5436a82d50,0x582e86a82d575575,0x50daaeaa0b5416a8,0x2c160f754160ba1a,0xa0b05d0d50582c28,0xe29a29b0b09faa28,0x4dd51550978a1355,0x862849d5058bac2c,0xc70b31aa48a6aac3,0x24f62b0d5c4c6eb1,0x5c66e4d529927b15,0xc66375ab0b56170b,0xc4571aa5385847e1,0x6d385b4d5555c556,0x1aa535586a82d505,0xab8ab8aa53571541,0x6ab0d861175586c3,0x63aa0bc686a82d8,0x743558653087844d,0x440070000342c,0x1b06845191834228,0xc8c1a114ce59db63,0x4a808141d21e2,0x9377486ea4dd95ba,0x6b09a6c226a8c220,0xd08844d518441d75,0xa11340440a5107f8,0x883800003bc2c0b,0xf000428081419083,0xb243033b65d949b3,0x2b64d7aa6c121106,0x8441a11175088088,0x451029005040a400,0x884082dc0010a077,0x10a83243648605f,0x49bb2436656c9ad3,0x69b068441a110684,0x41d75a0220044d00,0x1c004452110b02bc,0x2211010a1108a941,0xb506656ccac0aeaf,0x76526ccad935ea9b] := by decide +kernel
theorem a2 : Q 16 [0x4,0x9248267141c1b8ce,0xe64b24981f63a039,0x3038371ddcc670b8,0x371ddcc6706e3bb9,0x1750dd4d2be9c7b5,0xf4ed7037b5ead866,0xb29a6ca625f744ae,0xe893dd12388fc46e,0x4b0d88bdd75d7437,0xe889dd7437e86dd0,0xd84c36e86c2621f5,0x27aac39fcbf1f0e0,0xcfabf1f8c42e20f2,0x9f4c40eb0f2987fc,0xa61f70f7879c276b,0xd877cd61b51394f,0x6653d994f6653d9d,0xafa6e30ebe4d3df6,0xb0e7f4f9653d994c,0xa76b71daca76bd19,0x4d076b61daca76bd,0x194d076b29b0c38e,0x1bf0db94e876b35d,0xaf461af4d8cc1145,0x145145d40288a2ea,0x144514504504504,0x114028102a22a145,0xbb8150a020afed5,0xb384fdd6ab6d54d,0xaa6bd85041c0db84,0x60db847b5a2820e0,0x6dc2306dc2314106,0xdc0867f08c1b7063,0xc1145472cc19450b,0x7828828832828ea1,0xa7d42be13775a49d,0x27a9ac105514506d,0x14114906d5451411,0x75045341b4504262,0xaa2aaa9aa82c5545,0x145345375518a2ea,0x29a29a28a0db682c,0x8612f49bb4d260b9,0x582cd60b2182d378,0x9d68a6e441375a09,0xb9106dd761410708,0xc1c0dbad14107036,0xe0708c1141145cb3,0x41041041d4b7aa8,0x7c24eeb05a4f565e,0xa6bd4860000067c0,0x684450400012112,0xfa0000d06a54006,0x8350a0d06a00fbe8,0x65c8643c5d78b6f1,0x95e29bf3190d869b] := by decide +kernel
theorem a3 : Q 24 [0x29594,0x92941d12494c1b8e,0xa4ca96553ba654b2,0xa9de739676d8e72a,0x54a68a031441b4e3,0x94fa61b3586f861b,0xd584cd6ea6d4acd4,0xd4a995283aeb64bc,0xd4d4aa565295245c,0xa28f074e52494c23,0x8257494d140628b9,0x4aff295f103ac3f9,0xe1f3abd4d6ca6d3a,0xa54ca945d54b3952,0xa52a965491628312,0x48b4a02277824f49,0x4598b141628b94af,0xf295f0fff4f935f3,0xab359ad94da654a9,0x95283aeb672a54a5,0x494ac83a2494a917,0x308e091d2954b345,0x1660db166a58b94a,0xff295f0fbf4f9e1f,0x2b97d4d6ca6e545c,0xa8bb446b345ca8b1,0x47ca8bb446b345ca,0x8b14388c4de26711,0xfa2d66b359cab395,0x2bfab35a6bc3dfd3,0x35f0cd66b89c4c10,0x5514506d06d94505,0x514504506d17906d,0x1446e08aaaa0abca,0xa0b541145d45e456,0x75a98a28a28bc8ac,0x82d38e1e7e9b4f86,0xbd582cd60b3582d,0x3724920a1c507732,0x5d24901b65c1b926,0x77319d30bb98ce9,0xa6e63295f4e3dafa,0x76be1daf56c34dfd,0xac4fe534d88c461b,0x1182c4ef688c4df6,0x88c276311db6311d,0xb631182fdb447e88,0x9c37684c26b3b6d5,0x4ba71f777b0eba7b,0xef6c17ddb2bf76fb] := by decide +kernel
theorem a4 : Q 32 [0x92,0x4905077325d19920,0x6e036cba4981dcc6,0x74d37319d059b98c,0xb2d23f6ba5dad2df,0x6bd5b0e576b1bf94,0xd36231186c460b1b,0xbda23b44636f09d8,0xc476d8c476d8c460,0xbf7d1b386ed11da1,0x309acedb7d691fdd,0xbec63ead716bae1f,0x76cafddbeca74b1a,0xfc0ca63572986c69,0xe131a386c67e3371,0x9786d9653d994f66,0x53193ecd4ce53a5d,0xae96e318fe4d5af6,0xb51794f665329dad,0xc76b29daf465341d,0xaca76b29daf46531,0x8b8c3c60ec329b0c,0x5fe2f717794e876b,0xd1daf461be437a3e,0x45ce1be5a60bf79a,0x9fa2dfe6a61bd1f2,0xcdf0de8ca76b618b,0x5fde7dd1f2a170d9,0xec37a3f52ced33df,0xa9670d9efd0dfa1b,0xf7461b41b4c36d31,0x6786d07ee8fdd1a4,0x929522c1d2554a52,0xa4a548b074955292,0x950b1e611c15baa5,0x4aa59a4a918b352c,0x9523c96f9398a9c5,0x7ca4f521a954a924,0x90b1c1d12654a995,0x2c0da963a1b15fa4,0x94c1b8ea6529a280,0xc51257d56533594f,0xa653e194f56e335e,0x29b4924856e9d4c8,0xa0c65229249d86e6,0x9d80fa92753b018c,0xa353a9d82c651b03,0x69d44bb191757546,0x5b5594fa6536d94d,0x965335b0c8788abe,0xe00e49054f0a70,0x36a8b8a71dc1b8cc,0x1c01c01c01c2980,0xf670a653e9e318ae,0x337278a76be9cc40,0x75b9214e14f0b8a7,0x31c1b8ec29c29e57,0x14e638371dd6b853,0xc1bb5e8e625312fe,0x29cc556198c53f31,0xc53298a5f06ca683] := by decide +kernel
theorem a5 : Q 40 [0x14aca4903a2,0x4524ca983712654b,0x2a9dd32a59ce59db,0x639ca46591a53451,0x440a0da47ca74b0d,0x8e7c3696f0deac27,0x2b7536a566a6a552,0xb3535283aeb672a5,0x52b294a94a0e9caa,0x52438f5308e24a68,0xa28815cb2f9658d7,0xe07ca5bf9d5eb2b6,0x5369d52a654a2eaa,0x59ca952954b2a428,0x3152922d4aa02377,0x8928b31628a21572,0xcbe523e357a5f22e,0x7e7569b95b29b041,0x54514106d94506d5,0x4517504506d17906,0xd141155541579541,0x6a8228a2f22b228a,0x2ea28bc8bab2a305,0xb97c69f4b69a5bc1,0x7ab05cac1639705a,0x6e4e64905064a039,0x2733036e9b992c98,0x1d37319d34dcc645,0x9b9175f523e347a5,0xfa96ff7560b9586d,0x361b2d9b4a298fa5,0x1a6d4c7d28d28d28,0xd3688d1a514c79ac,0x88c6de8a32ace546,0xa69b2db1dc67f4ba,0x9a5bea7ab48bcad9,0x1c7b32b32d4f5b79,0x9531eeba1bf46ce1,0xb95966a61b25f2cf,0x3aa67f96547ab2cb,0x48f8c9d4cfa34b7e,0x8f574395a0d36a55,0x2a49240e88d4ca96,0x6d4b3952a4a545c,0xc1b8929a28a20532,0xd23e531c394e9653,0x4b794f56e395e29b] := by decide +kernel
theorem a6 : Q 48 [0xd2079a8901cd,0x45466a3cca692492,0x3df0dba69aa334d6,0x5934d51b2ca8c166,0xa4fb6db159ed2de7,0xbe19ed26834d8442,0x20003ff000881a11,0x684672110023480,0x4c400090090cc24f,0xb78b6f17598d2de6,0x3e198db78a6c0007,0xee0000d08e800240,0x461d00001a0d5000,0x68354542663293ed,0xe22b31a5bcc7c331,0xb6cc6db29a6e9a49,0xa51a47de8d23e7d5,0x191d28c8e909c8e9,0x469247be484c168a,0x3284e509e2fb6a17,0xc5b6d77935c3e4d8,0x2e9877daa2aa28f5,0xd5155175545d5505,0x8a8aa2aa0b19aa28,0x4d5058aab2331e7a,0xaaaaa82d55416ab2,0xa9aaaaaaa0b55954,0xd54d3527db6dbada,0x696f69f0da6c3769,0xfeda7fb4ca9532a5,0x4ca941d75b25e529,0x52481d2554cb2349,0x4aa611c955294d25,0x48c52548836a4796,0x5f291f1dfd2f94b7,0xf2b97d656ca6d265,0x250a9521414924ca,0x80db1948a4940632,0x8d4a0a919478f146,0x51b191750da47c76,0xe2b0da4c36cb0d9a,0xc164374b70070072,0x429c1dfc8a8b876f,0x1dc1b8cc01c01c29,0x80f670a603d9c298,0xf670a78c62b8cdc,0x9e29d3b39880eb70,0xa70a7261714e6383,0x71d853853d6b5587,0x8376bd1c74a683d3,0x14e6383731298ebd,0x561cc556198c74f3,0x1c1b29a0f06ca683] := by decide +kernel
theorem a7 : Q 56 [0x100703,0x703603d9ce437db8,0x39c86c8ff007006,0x3331aa4e0ddafb71,0x901dce06e73240dc,0xca91df06e3383719,0x8ec0dc7606f7a337,0x706fdd1c74369393,0xcf06e3b837ee8e3,0xba60dc7706e3a332,0x37c7466d319b4f06,0xc365bc1b0da0e00e,0xe14e36e4233c90,0xb19e22fc7706e330,0xa603d9c2980f6700,0x70070a603d9c29e3,0x1c2da6635de29d3b,0x39880eb73185398c,0x29eb5c2f1c1bb5e8,0xe3a5341c9a178a73,0x1c1b8ee98a731c1b,0x9894c8af0b227cc6,0x16d331911e638365,0x341e0d94d0611340,0x440022001a002620,0x6845191834220d08,0xa3234ca465918002,0x4024a877b788add4,0x99296f27864a4dd4,0xd834221135461106,0x84623ca8c2211340,0xa512178088139400,0x2078029880012012,0x143243f658bedb81,0x9a96f37866a4d94d,0x834220d088342339,0x52808844d0008822,0x2908802988221108,0x8454aa5012143243,0x76526db159a96f37,0x866a4d94da34a34a,0x34acd168d242f469,0x46959a2d12038ffc,0x7ef48fbd668b4519,0x651eba242720fa4d,0x271b15a4f869349a,0x49e2600088011855,0x1400680110684551,0x4000d06834d51a54,0x68352aa85416ab,0x2ef6db62b252de4f,0xc949929369a6e4e,0x6459c8a8b2501c93,0x99851f3ee66664b2,0x657467330de482fa,0x68ce661aac5416a9,0xbef6db62bf52dfef,0xd26930dab9c3693] := by decide +kernel
theorem a8 : Q 64 [0x4922a7a49d5aa,0xa2c6522924894ec5,0x768949129d8a0ed,0x1a8944c5417076a1,0x76e6a9a4badd78ba,0xf1a5e3d3c56bec30,0xc3e2eb24a8e494fc,0xa6e49a52f3437a92,0x4924924bae924924,0xbae924949dd24a3e,0x2b158ac574ba58af,0xa64c7043badd788a,0xca2f03c4a1f8941c,0x9ff8ba4f70993bc9,0xceea6f1ade35bc6b,0x78d6f126fd6c578b,0xaca62b71935f26bb,0xc71c7129b8ca683c,0x4f78e2536194d078,0x9eca7894d0788abc,0x99e20f61861c98e0,0x87c6869d48a354a8,0xd528a6a464bca52a,0x48b485064aa5494a,0xa024af8a94a0b145,0x10a4975cb6f9edb6,0xc57c8b9f935b6c86,0xca6d252a45a42832,0x554a52a9522d2141,0x92aa54a916a55012,0x53c95529152c598a,0x8c525488a48f48f2,0x4bfe48fe46715f26,0xb49390d26542a54a,0x54951532924ca829,0x27e32914994998aa,0x4654a2b1946b24b7,0x8a328d5416aea1be,0xd917c561b4986c5b,0xe1b35ab9c86e96c1,0x4504505824af141,0x2538a08a49f07514,0x260d2284c1142608,0xa130446a82c1f450,0x55058a284d5058a8,0x8a13151142628a2d,0xa284c5b450991dd5,0x6c34c3b4d76c316b,0xb0ef6a8aa8a49754,0x5247aa2aa2eaa82c,0x5455058aa8aa82c6,0x6a8a1355919921d5,0x5416aaa0b54d54d5,0x4966aaaaaa82d565,0x5355555655348dea,0x1f227bada7fb698b,0x3da66b69b0dda69b] := by decide +kernel
theorem a9 : Q 72 [0x8442211,0x834430162110c20,0x42000876000000c2,0x1d800040048b0e8a,0x8e0762b1d8ac062b,0x1d2c07d375a4dca,0x1e9b108844221068,0x450ec42008610004,0x3b02110800202110,0x8018450ec4202457,0xf453f03ba58ee960,0x31580e9603e99aaf,0x7283a6e1861851a4,0x770c30c30a348ecb,0x3f0c3080e91dc203,0x847658f2bb953ca6,0xe8d2e962b158ac56,0x2be9bad26e4ff898,0x22004614000000,0x304a00006801884,0xdb9a000018852a56,0x74e84c835d1598c5,0x64d2c9e992937245,0x64f74da43b48763b,0x2cfa4034a4203492,0x4b283b50a4949076,0xa11da8d290abf076,0xa11ddcd5297a8ca3,0x4462b458ad174b45,0xf4dd49b93bc9ce3b,0x1588442211088442,0x2136e62100084002,0x4203000012000400,0x89914d03b2cb8ec5,0x6031580e9603e99a,0x937753692458f50a,0x853a9954589250a8,0x53a9d82c4a150a75,0x3b1589574db9a860,0x6d3b1161b54942b1,0x594c5653a594fa65,0x3e9b4d26f88abdd2,0xc3ba57f2bb95bd92,0xb3ea55f65d75d743,0x6130dbaeba1b0586,0xdd05955dd05949dd,0x99cce673349fa4ff,0x97cb99a69c99e20f] := by decide +kernel
theorem a10 : Q 80 [0x29a41672f469,0x393a349c7e926474,0xa323a5191d213919,0xc5d125124164a28c,0xa884c266ef5daad4,0x2ebb5daef26ad7c9,0xa7bc9aefb00000e1,0xe0d088241a282000,0xda4134a5dc1281f,0x4006834120940834,0x1a0904a145275518,0x353a092f3aaf115e,0x2dbc462f8a6f112f,0xb0c03e9d47074923,0x7fa42830dee8d4ea,0x753a9d4ebb7381b0,0x7d099bbd24a031d4,0x4a5058ea245750a1,0x324cfe892efaaca6,0xdb298c3ca61cf618,0x5c9373926df24da,0xe6cf3639a6bf2592,0x492492a34bbbbe9a,0xdc924925df4925d0,0x984cd5e4975d564c,0xf99915db63af1838,0x85fc6117007820aa,0x28a09a9c50450582,0x4b17506d54514114,0x2608a483ea32306d,0x445545555241f556,0x55058a28a48a1315,0x917514914915914d,0x9a8cb9ea1f61bad,0xa6db618bfd861c76,0x1831dc69b04834f8,0x1a5c0068f068a0,0x8241209048249343,0x8241f42723000048,0x250cc0048250a090,0x49267f4092e3aacc,0x6db318bdcc61bf71,0x80bc933b9266f24c,0xce65f24d0592c924,0x924932b93ed8e464,0x92492e82c925d09b,0xa4993cb7eab2638a,0xc88edb1d38bbc53e,0x1b704790e0ec062b,0x83b32398fe00e1ce,0xe18dce67380380,0x3555629b83662f31,0x3c6406ab83b83b83,0xb83b861f1d8ae3af,0xac530bb2bbc5311,0x965e183c762b924c,0x2e0dc7714e181e4c,0xae0dc7714cbfe5f7,0x85efd306e179cbbe,0x5d7c5398aa5cf2e3,0x96fe02d52dbaac3c,0x5af0d96f14c365a7] := by decide +kernel
theorem a11 : Q 88 [0x2003924,0x3cb8421894887730,0x28e3ea4314514502,0x71437bc51d141a3d,0xa2e317e6de19be0,0xefaa03f860f50a85,0x26529593c7a508a0,0xa49265404e8e9185,0x24a031946a5058ca,0x35948bc51946b2a3,0x1751750d989c9de2,0xb0da4c3632f0d9ac,0x164364b611341a11,0x68441a11051d546,0x11088440029001c0,0xd0b08c0016010,0x28329b6556e8ad96,0xdb2cb6544fab69d4,0x28f0e92477f49d14,0x18ca35129d50a761,0x20fa1339ba493b01,0x8ea252760b1944c1,0x4368974eee284c93,0x2ba24c3eab29b6ca,0x63272986bd860378,0x618613b7c30dccd4,0x476cc30c30dcc945,0xd76186e6033476e8,0xcd4bbba9773b3ba,0x68774562bd98af66,0xa67d9f2cf6af726f,0xa6d42a14923afa42,0x83128542a150c354,0x3191da4940624a0b,0x145194e8a4a75aac,0xa6eb29baca74b29f,0x4d86937c53600075,0x700000310e800000,0x1885000000310a0,0x188540da261b0,0xd34562b318acc74b,0x31f4cc6eb318aca6,0x9bdb7ba9545071d3,0xc1c09d1f08d5f703,0xee07dc0fa49cfd50,0x58a4828ea41f4267,0x37de82a82aaa0b54,0x260820da0da0fa0f,0xbe9adcc2eab71801,0xda6db718c7dc61d7] := by decide +kernel
theorem a12 : Q 96 [0x24927525aaa,0x2c1da3eba4924ec1,0x9c1da8524a06d583,0xb46a51583b50aa6b,0x2ab75e3dbc5978a5,0x7f150f82cb6ea87c,0x21000403488844,0x30dcc422186e6211,0x8018a5191a46100,0x2000048049d149,0x3b1580c56031580,0xe9603e99a937c536,0x93a9249d4282a329,0x42923dfa41221009,0x1e1d4c29410411b9,0xc1067710b5f0c8f1,0xb706bf040e2819c4,0x30dcc4221108861b,0x98841a11908ec084,0x8613db810812110,0x8000090002004470,0x714d3e077031d98f,0xc070301c0c06b0f3,0x5b2e5174da4e850a,0x490a940984880a14,0x928c808420210a02,0x8397c52508208dbe,0x28337887cf8738db,0x835781ff09f817c2,0x8428524850546424,0x4050a4a320042142,0x1421430a5241280a,0x92848a08dae08333,0x887c78738db83bf8,0x1f7140aea150a490,0x3a4aa950a84f7e7b,0x749207494f2e78f5,0x4a85428eff09dbd1,0xd7e1d5f1d3e9393a,0x534952314951c3cd,0xfe6cf04d4e69732f,0xab4f5e7a731b9cc8,0xcf1b15387bc26e04,0xf001050a08000a0d,0x140211800608460c,0xd554588574516214,0x514d7e28a0b14517,0x51512aaae16db546,0x9ea879d5097aa79f] := by decide +kernel
theorem a13 : Q 104 [0x8442211080,0x18850ec420002184,0xa5200001200043b,0x4020800d56035580,0xfb60348f80d56690,0xcb69b00000301185,0x40000000c42a0000,0x188522e00006214,0x1043bc1ba4574f6e,0x948fd29c724874aa,0xcb69b3531f4a298f,0xa514c7d3ad24a28d,0x289ffe994fde89a8,0x9ae9f9d14653efeb,0x2a2a33fbaad56abe,0xda8d23ea34e3cedf,0x6924876929632034,0x924a483b50a49411,0xc83b50a5141da855,0x50768d1ddcd16ab4,0x5f6d1691f45a71dd,0x2186d363b55a851a,0x9986e6914cc37350,0x8a4828a49265404f,0xdf1901a494062352,0x82ce51b14468a286,0xcc4e9e74f386fb61,0xb48f86dc5e0b50fb,0x25b50a353a924ea8,0xa9f9e2353b0dcd3a,0xa1508cc919a293a9,0x3b0671975283381b,0x51443319a79d3ce5,0x3ed94fb65348f94d,0x2be9574abba5b1d8,0xec76a3f1da2e53ef,0x88f9118ec763b45c,0xa230d88c76a3f458,0xec463b118ec360b1,0x1b2a3f558adc1fdb,0x707a71d06432da6d,0x47ec77494291493a,0xa0bac46a853a9250,0x58942a154d50a515,0x88b1dc512aaa79d3,0xce53ed94d23e5348,0xf94d2bed34abba5b] := by decide +kernel
theorem a14 : Q 112 [0x285329252a42,0x8291652493aa036a,0x49406328d4a0b194,0x6c51946c645d5951,0x86d56532cb86db61,0xb6586d44e0b6d3b2,0x9b069a0d08808814,0xa282f01107034221,0x1354611089aa3088,0x3aeb400022164138,0x2c02050653cec9,0x39cc1e2b6526cb2d,0x935ea4300d069a0d,0x880880a8a0d0883,0x4000d08540f834d5,0x18341a0d5416a92c,0x340352a02550753,0xce60715baae77526,0xeb2dd4afab9c8707,0x73983b9cc1dc1d8a,0xe83ac97940bc9399,0x81b77325d24c0ee6,0x33a73a6e633a0ba8,0xbae1792ff8afd49f,0xa95f0590f92db32b,0x32b32eb6ca3c7a9b,0x32b35374376a03f9,0x75967925f2cd4f96,0x79679d6a65b5597d,0xc57a349e8cd74321,0xd4d3601a00351088,0x440141001a11001a,0x10368341a0008106,0x8345d41a0215074b,0x65ef15ba937536e9,0x6dd4af82c86082a8,0xa28368a08ba82883,0x6a2a8a2822ea08a0,0xda2b20a01c554555,0x504962b2a9a28a28,0xa2b22ea28a2b229a,0xb50f96ddd6d3498,0x2d960b4af82c1efa,0xa6e1861840689ffc,0x76cc30c30dcc0688,0xedd861b980cd1da8,0xfdd019a9771dba97,0x774d558af67dbd9a,0x47f66ab3d90cb69b] := by decide +kernel
theorem a15 : Q 120 [0x492481,0xd25e6a69952a654a,0x995283aeb5252a98,0x472554a534952314,0x95220da0dbc96cc6,0xe2be527c9af521a8,0x522a14ca854229a0,0xa3191da49952a654,0x6d8914ca65280c4,0x994cce45d633cd4d,0x3314428a1b2d9ce9,0x61b4986d23e1b4af,0x82e56ca6d9959959,0x975b79a9a8fd9959,0x43ba1bd0bf6a11f9,0x9505ecb3c92f9679,0x679675d4e673398a,0xc8fe9339a6bc2be4,0x32dc4c0001200d40,0xc6aa8a000000182,0x50cc000900310937,0x34eaa00018852a9d,0x54d54d35562b31f6,0xcc6e5f31a71cc643,0x31aac169b50a43fa,0x8532a152b287750a,0x6452414524a0283f,0x8ea45249980c651a,0x933058cf35346c17,0x98ca345d45d4c3e2,0xb0da4c36cb0d96c1,0x6434214210820921,0xbc00124a25190914,0xb20828e840106219,0xe3ae24e32e257c52,0x18820910be001000,0xd46602a28a28a60d,0xa8a2145919919c2b,0xc93ccbc95f548790,0xafadd4ea75a2920a,0x13c14708ed423828,0xea45b7036e06dc0d,0xb846a820e0507f81,0xb7209c1141145058,0xa81f04106db501e0,0xda0da0dbaa0dcc2e,0xbb23be2f5f5eaa97] := by decide +kernel
theorem a16 : Q 128 [0x924922fd21418,0xca452493aa036a31,0xd2524a031946a505,0x8ca3628ca3450992,0x73f42baaca62b29b,0x6ca637f2989fd864,0x329a6f4166db6da6,0xda020a2dc1427828,0x9714e5e092bc11bb,0x8227743b49691249,0xef48b0ed41da064,0x453a98468af11a11,0xc4688f3a79c9c94e,0x3ef1189be4905074,0x453e9c8bccdcc175,0x74c2e179db941f9,0xfffd443fa737058f,0x7fd1b3fa89f26d25,0x12e4da88f24dd6d2,0x492492510e4fa197,0x48b924924ba0b48b,0x924bbaa45dd2522e,0x8373fb801d76987c,0x5d0df743bdeedf60,0x2100528068d108,0x861537884430a9bc,0x422100314a298f46,0xb200002400087680,0x4050031580d5603e,0xd80d23e034e39a43,0x75369986e69150a4,0x5330dcd422920a31,0x91da49243fa80db1,0x94ca49406235282c,0xe51b14468a286d2a,0xe64731f86d8be1b6,0x586d2be0b21b29b5,0xa45429950a85535,0x43191da52a499505,0x427c48a494e558ca,0x6528ace54512aa86,0xcb6731586fb61b48,0xf86d2be16721b29b] := by decide +kernel
theorem a17 : Q 136 [0x332a41d99599,0x75b654c7a9bd9959,0x477a35d18f6a2bf9,0x95967925f2cf2cf2,0xceba96ce67a7a592,0xfc83e5bd5869e565,0xb89820aa28a0da28,0x22836a22ea4aa28a,0x8ba8228368ae836,0x8aa8aaaa0aacaa0b,0x145145d45675a98a,0x68a28ac8a68baea0,0xb559e7c56d34982c,0x72e0b3582c860b4d,0x8068001c00011ee2,0x923fd21fd1e1d1,0x3d0e3d239c10778,0x14e8023dc0029,0xd005114e052a2c8b,0x951df2a1dcefe76f,0x9480f2a37ed073b2,0x8e766566546feb6f,0x297795d7597437ea,0x27c362bf4bbb2c86,0xc97ca8d9e75e533e,0xceaa364b6ab0d7f2,0xf47c3d1eae864341,0xa6c000008009235d,0x21bd233d1d7d0ffd,0xb1f037d2492467a,0x42831948a4926615,0x1f5230a49406328,0xd4a0b1946c48974e,0xef1944a19d565375,0x94db6531c394cd6c,0x306be29b4120a950,0x2084463c42fc3abc,0x1fbc1438219f88bf] := by decide +kernel
theorem a18 : R 144 6 (p [0x1,0x28594929521418c8,0xd24932a03ec6406,0x925018c9aa346a50,0x58cf35346c519468,0xba9aa34686d56531,0x586d261b1cf86cd6,0xb21ba9b50c29265,0x2959487a508a0a46,0x149248ff501b5230,0xa49406328d6522e9,0x416328d8a328d654,0x62ea2ea1b4ab96be,0x61b21f86d961b4a,0xf82c20eca6d26533,0xa4a549515230a52,0xa49950545bc657a9,0x2539551aca5158ca,0x3628ca3632aea1b2,0xd9f3c561b6d86d96,0x1b4affec86ca6d26,0x524cc2a548505230,0xa49952a65406d8ca,0x4532994a031946a6,0x5333917546b31465,0x1a2ea2ea1b2d9f1e,0x961b21b86d961b4a,0xf82e56ca6c520520,0x5234148000d0008f,0x70a0ec05109521f2,0xa41cf7e7b79485f2,0x8a3ed07fa654a995,0x2a654a0ebad4a549,0x2072a6591a4a5530,0x8e4aa94a692a4629,0x2a441b41b79399eb,0xe97c909f94afeb2b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18))))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk B p9u3d1 p9u3d2 150 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem a0 : Q 0 [0x7597506c913b,0xac90fbacb4c161b2,0x176546ea0d95b775,0x97507894d8641e1b,0x41b39374f6ea0dd3,0xdba830de8da67b75,0xd0db4c368374f61b,0x74368374f6d32077,0x4f63feab1f715ad7,0x893ad79aff6431ef,0x1e73d8ef8eb9ed46,0x39ea31c7a99ef267,0xb1bf1b71afc98d3e,0x8d6dcf67b3d9ed06,0x833d9ed068319f3d,0xa4fb6db15a87a87a,0x4f869349fed36eb2,0xeb2ea0d919775905,0xea1b18f6546eb2ea,0xd95b77507894f5d,0xd86d06ce4dd41ba8,0x375d0d84c368374f,0x6ea0dd4186f460ba,0x186dd0da0dd3d82e,0x86e9ecb697e30f4b,0x5af50f5af5c757f9,0x58bf8bba0c5bd075,0x31674b715fa98aba,0xd6dd0629e28e27f,0xbb137d1adba0d07a,0x3507d1a0f4683d1a,0xe868365a5f897d2,0xc49d43d97ab4dcad,0x369b75975975911f,0x7506cd4c17a86d06,0xca8dd65d65d41e22,0x2e53d7765310f672,0x6ebaea0dd4186c26,0x1b41ba7b7506ea0c,0x360b0da0dd3d86f4,0x6ea0c368374f65b5,0x58838ad6bd26b5ec,0xb57f2187f87ba0c3,0xbd061ce1be1ae96f,0xa3a9a0d6dd06b6e1,0x9fbb0c70bf0b75b7,0x41a0f46a0fa341e8,0xe87a341e8d069fea,0xce15fd335f0d71f5,0x66b35a6d3613d5a6,0x14e0bd427c17a82c,0x25f54b705d0f508f,0x69b0c17a82e86e36,0x1843ebbb05d0dc60,0xfe0b6982da6d33d8,0x4d41c16836983b82,0xc160b3d82e860b41,0x82e860b3d82cf60b,0x4182cf60deb7e0ce,0xebfda4d5fd36afe6,0xb05f0573d8279ec1,0x1c0fcf6a3a181b9e,0xf267bc99ec0bc09e,0x8603e02e7b3d9ecf,0x68300f3d9ed07434,0x19ec86430074d721,0xa4e572b219ad369b] := by decide +kernel
theorem a1 : Q 8 [0x6a379a89a8a339a8,0xa8f5b4924d25df50,0x9cd34d3546e92cd3,0x546ceaceb533df38,0x72e72df418dfa0c5,0x3d068bf4302f0884,0x40000457001c0d08,0x834229d088000440,0x6b06c0016010281e,0xb9bfe289f896be23,0x6f88a3e222ee3027,0x4924911d21418ca4,0x52493a81b5149280,0xc651a9416328d8a3,0x28d3cf3772996794,0xc6bca627e530cf61,0x84394d0fc46230d8,0x8c1686f688d0bed1,0x184ec623b6c623b6,0xc62305fb688fd427,0xdda13b4276da78e,0x6dfbb41f2c72bf20,0xf1a7dd89beec31dd,0x4176503ddadb280e,0xed6d93ff3f73ef76,0xb6cdcc167cfaa8dd,0x65d65d3df3d73cfd,0x4f1c3677ec9dbbae,0xbae86c261b41ba75,0xeeba1b0586d0674e,0x73ee9cb86dd0da0d,0xd3d82ce3c1743287,0x158ffa4cb6cb2da7,0xf83790eb773addce,0xb670e6fe6eea336f,0x36735fadd6eb75bd,0x9e4d91cd5eb75bd9,0x9ed91cd3cd1f675b,0x647ad99f9ed562b5,0x5f6d2fd2fd56aceb,0x7e432da6f133732f,0x327c4c7f131730fc,0x5d3070997f97bba5,0xdf8d6f1ade35bc6b,0x78973d6cb7f12d72,0x9967b8cb1f2657f8,0xe38e2537194d0789,0xef1c4a6c329a0f13,0xd94f129a0f12b72a,0xf2a76194f94b947e,0x343287558fbb6c61,0xc4bc41c2bc19c01e,0xb64ff5b27726fadd,0xcc99d464be4af5ba,0xdd6eb7b3c9b23d6e,0xb75bd99ed91eb7b3,0xadb2392792391f91,0xb9ec562b158ae974,0xb15f4dd69ae45e9b] := by decide +kernel
theorem a2 : R 16 6 (p [0x2268002200380001,0xa160d834228c8c1a,0x1146460d08a672ce,0xdb18002c02050750,0x5f1337752bdd1ef7,0x45fdd0ff0982f844,0xd518441a11089aa3,0x883aeb422680881,0x4a291e0220e00008,0xde16118002c02050,0x6529d940f32f3276,0x479d9177643df505,0x7048441a11068445,0xd42202211440a401,0x41029002210286e0,0xa514042a0ca4fb,0x280e63e4fec913b2,0x2dec877853827834,0x220d08834220ebad,0x1100226800e0022,0x290885846110880b,0x4422a506d419497,0x64fdcc5c9dd91df6,0x465d90e7d411d1a5,0x1a51a6d11a34a47a,0x34a34da234694519,0xd15d11c4685e8a32,0xace54521d1fcffcf,0xbcc3c9bc87c75c47,0xc37c27c0fc105514,0x506d14106d455145,0x45d41141b45641b,0x4554555505565505,0x8a28a2ea2b229baa,0x8c514564534167ce,0x60e4ced31cf058b3,0x82c35c1612e0b477]) = true := by decide +kernel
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
theorem a0 : R 0 1 (p [0x15e14e7,0xb09f3d84b8479ed4,0x610e16e7bc99ef26,0x7b07f07706fdd833,0x9ecf67b3da0c41cf,0x67b41d0d067b05f0,0x5704f04703f03702,0xf02701f01700f007]) = true := by decide +kernel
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
theorem a0 : R 0 3 0x19bb37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk B p10u2d6 p10u2d7 3 8
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem a0 : Q 0 [0x1538070a9c,0x12000c00080010] := by decide +kernel
theorem a1 : R 8 5 (p [0x5c,0xb80f00ea9c07807]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk B p10u2d5 p10u2d6 13 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem a0 : Q 0 [0x800,0x1000000280050290,0xa49210a800880100] := by decide +kernel
theorem a1 : Q 8 [0x209008a2c004,0x18088288400210,0x820000829080a0] := by decide +kernel
theorem a2 : Q 16 [0x10000080000502,0x9080005028030a05,0x60051484050280,0x34100d20806a20a1] := by decide +kernel
theorem a3 : Q 24 [0x204000008100,0x1010601003008000,0x2100000080000080] := by decide +kernel
theorem a4 : Q 32 [0x4000800040840,0x1080400042000,0x10802000000810] := by decide +kernel
theorem a5 : Q 40 [0x1251210a814e,0x980014e0050600,0x2000084000420080] := by decide +kernel
theorem a6 : Q 48 [0x10004,0x100000014f300,0x708002018000,0x1c00005000029e6] := by decide +kernel
theorem a7 : Q 56 [0x80,0x40000029e00005,0x380800001300001e,0x61dc922100500080] := by decide +kernel
theorem a8 : Q 64 [0x8005,0x3850048001001400,0x2000002000538080] := by decide +kernel
theorem a9 : Q 72 [0x40000100,0x1e1010600000,0xf0004801000a0521] := by decide +kernel
theorem a10 : Q 80 [0x928842a2490312,0x10a873e00494fc24,0x1210a50000001849,0x2414490002000010] := by decide +kernel
theorem a11 : Q 88 [0x90002,0x10c9449210a873f,0x125128a7e944941d,0xa490862924800732] := by decide +kernel
theorem a12 : Q 96 [0x306000800,0x100a049410800,0x400002020992914] := by decide +kernel
theorem a13 : Q 104 [0x400000,0x180006006000400c,0x8651240000002,0x9002400000a40090] := by decide +kernel
theorem a14 : Q 112 [0x17,0x170000001820000,0x608000000608,0x2892400000000010] := by decide +kernel
theorem a15 : Q 120 [0x5001803c,0x14e8000a0ec0,0x536000c000f84800,0x1700601449000,0xa40012000800010] := by decide +kernel
theorem a16 : Q 128 [0x20000205104800,0x2001200002780001,0x24000009c6800012] := by decide +kernel
theorem a17 : Q 136 [0x825020000270041,0x8003e0010251,0x480002414490002] := by decide +kernel
theorem a18 : Q 144 [0x402482414,0x8006821800384a04,0x8001092443b99400,0x400014e00400100] := by decide +kernel
theorem a19 : Q 152 [0x10b90b90ba4924a,0x2802500480010100] := by decide +kernel
theorem a20 : Q 160 [0x1244249244349221,0x249a49209a492405,0x4920ec0400082802] := by decide +kernel
theorem a21 : Q 168 [0x94,0x224940205800290,0x4940124902048a,0x4922124922124914] := by decide +kernel
theorem a22 : Q 176 [0x1480,0x240200008bfc000,0x205fe0bfc00ba802] := by decide +kernel
theorem a23 : Q 184 [0x8100020000420000,0xb008000040008008,0x9240a90a4100f8] := by decide +kernel
theorem a24 : Q 192 [0xc06e09f,0x2f92293023c84,0x6e0aaf3608f1b03f,0x67f0370701fec0ec,0xe02f1b6c06e2817,0x8a28a45141145145] := by decide +kernel
theorem a25 : Q 200 [0x2810100001030,0x102001080016da2d,0xb020e801030102c0,0x8f015e027c03f057] := by decide +kernel
theorem a26 : Q 208 [0x301000229949b40,0x1604107020e044db,0x69801008001209b6] := by decide +kernel
theorem a27 : Q 216 [0x9b6da65149949b4,0x3380001820020,0x6705f041d817c,0x2052421800000010] := by decide +kernel
theorem a28 : R 224 1 0xc04000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (A (s a21) (s a22)) (A (s a23) (s a24))) (A (A (s a25) (s a26)) (A (s a27) (s a28))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk B p10u2d4 p10u2d5 225 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem a0 : Q 0 [0xf8068,0x38003724b000350a,0x1a8105925bffc92,0xa0e802fa0bccdcc,0xdc9afff05074dc92,0xe614517601041085,0x4219852820803d4,0x9402001c24a25808,0xa240000000f0024a,0x208000000f000432,0x8025a0010400000,0x380040000000001c,0x2006000009600041] := by decide +kernel
theorem a1 : Q 8 [0x2f00,0x1c0000d184748002,0x14040a06e009b303,0x803309a000103209,0x53054a010000000,0x98000200d0001,0xa807000002718098,0x40000008210,0xe0000260005,0x80000d00027000d0,0x3e200bb938081] := by decide +kernel
theorem a2 : Q 16 [0x8e00,0x380001a3724b0004,0x2808140d140a2820,0xfc5801c07f00384,0xc0e0044080000200,0x2c00000037001c0,0x20000068001000,0x40020124920a20,0x8068241017800000,0xdc0070002020000] := by decide +kernel
theorem a3 : Q 24 [0xd00800003009,0x1a00140000006,0x20800000008000,0xb000000020000400,0x182002092,0x4924082152924124,0x120410a951241023,0x8000000380010820] := by decide +kernel
theorem a4 : Q 32 [0x1bc2a3600000820,0xc80cf208a40200e2,0x8017e4009e01133c,0xe03a4802f84db6d0,0x20ed847b6118000,0xbe00380340068c,0x23a40010a4b01028,0x1a000002b800e000,0xa41a308e90004280,0x81e5034000004f00,0x1c0000d06e11d200,0x850102816496ffe,0x8005308c000,0xdc0070000800] := by decide +kernel
theorem a5 : Q 40 [0x4783800000,0x14e003a6016a4000,0x9f070006e49600,0x6a14035020b24b7,0x870000025c0341c0,0x1b925808500d408,0x2c92ef9c000008f0,0xd070006e4960006,0xa15020b24b787492,0x4821c1d116a965e1,0xd24b724b4a0b2548,0xb37cf0188b48b2f0,0xfb0a08381fc1c0eb,0x8062aa0e04dc4bdc,0x92c1145145945d41,0x41458348000110e,0x20028069301a900,0x8801dc006611e836] := by decide +kernel
theorem a6 : Q 48 [0x2,0xdc0340380000019e,0x701000000031c,0x1a01c0000d06e11d,0x200085010281a000,0x5f800e000068c2,0x3a4006842808140d,0x2dc00700003,0x4611d20008506840,0xa068068001c00002,0xbc69805806000002,0x4108206900,0x1c00004c00016,0x58060000047e8005,0x7800053e804cdbcc,0x9740e08707f93f] := by decide +kernel
theorem a7 : Q 56 [0xef,0x1c0000d1847480,0x1a8501028125804,0x39c40000df026,0x4580000001b800e0,0x73800e02040,0xe7001c00068,0x34611d2000850132,0xa06800001be0038,0xd068c23a40010,0xa0264140d00d0001,0x35c281000,0x6b800e000068,0xc23a40010a01a814,0x92c00005b800001,0x9e04c00002fd05a9] := by decide +kernel
theorem a8 : Q 64 [0x21e0038,0x1a308e9000428,0x81041a241000203,0x34434000340003dc,0x41000340003fc0,0x1410304000680041,0xc014100d001a15d7,0x50004c8a02150340,0x3dc00007f80010,0x501014580000f706,0x800504000d068549,0x6680021404c8a81a,0x1a0000000210000,0x1de14004030] := by decide +kernel
theorem a9 : Q 72 [0x800600101,0x688b000006000004,0x800000221e0002c,0x1b800e00006,0x8c23a40010a02050,0x3400001800020269,0xb45300d0390c21f8,0x6126c0dc06068066,0x118040c0ea20d800,0x37001c0000d18,0x474800214004140d] := by decide +kernel
theorem a10 : Q 80 [0xa38c00008004080,0x800016000c,0x180406074da61a,0x6980681c8613f100,0x24d244340020001,0x370141d800012f00,0x938d000001a0080,0x1ce008f8022e341,0x6ae0003400057888,0x783b018080fd0027] := by decide +kernel
theorem a11 : Q 88 [0x49c0341c0000d06,0xe11d20008500d40a,0x49600006e001a00,0x3444580c001401,0xa81a01a00000000,0xc1000d0000001800,0x200005800040000b,0x3016ae000e70a0,0x57c05076001570,0xa78d0002008000,0x300080b4458] := by decide +kernel
theorem a12 : Q 96 [0x3a3802de000,0x562672700002ce0,0x5bc2006040001,0x2c00682081030001,0x67001c0000d37724,0xb0004a8081000340,0x137001c00002c003,0x40ab344040a06800,0x6e01a001a00000a0,0xd107603010281a,0x6807000011f18,0x806000068025e00,0x380001a308e900d0,0x10a4b010281a01a0,0x70000117180806] := by decide +kernel
theorem a13 : Q 104 [0x1a000,0x65c1c01a0018f18,0x980000040103,0x2e4e100000,0xe02060000098001,0x600003401d1c63dd,0x1c0030e340000f8a,0xe0bfb938085dc000,0xc380800040f0200,0x960820ec01d81c,0xbd7a54140136490,0x507417fd05e66e66,0xe4d7ff141d3724bc,0x28a2ed03c1517714,0x65458aaa00215c95] := by decide +kernel
theorem a14 : Q 112 [0x6dc00700003,0x4611d20008501028,0x1a00035e30030000,0x4b0010400012c02,0x1af00080000000,0x980080000183,0x69c000002b1300,0x20000069c080018,0x25800d041000,0x747000cf80001,0x5cce4e0000019f08,0x2078100004b041] := by decide +kernel
theorem a15 : Q 120 [0x8,0x800000039e003,0x80001a3724b00042,0x808140d0001c7180,0x100000e400700000,0x71c00001800860c,0x6fc2486008bb81bf,0x81455550060000,0x4000006dc2c0000,0x37001c00020030] := by decide +kernel
theorem a16 : Q 128 [0x400,0x60c003be009,0x9e6000059e61d800,0x1df080030200000,0x258032f0145820c8,0x220200e61d752400,0x6e0899e701d2417f,0xc00330eb8db69a00,0x41db08f6c2300000,0xdc007000034611d,0x200085010281a000,0x4101000000,0x208040039e16] := by decide +kernel
theorem a17 : Q 136 [0x3060000e00400000,0x79c6c00400030000,0x2040000001c001,0xdf007ff07875d760,0x86fc01ef405bc1,0x40340001a01c000,0x7fc6020000007dc,0x200c000012c0208,0x6e003800012,0xc611d20008500105,0x2580001ef080103,0xc000012c02081030,0x1e7001c0000d18,0x474800254040820d] := by decide +kernel
theorem a18 : Q 144 [0x8800044038000107,0x81000001a0041e00,0x1a00290a00b80a6a,0x400001f708018000,0x25800d008200180,0xc1803ee001300002,0x71b000000601000,0x7dc0000030626,0x1800018f0000000,0x2b0060f02bb00003,0x3e00000000200400] := by decide +kernel
theorem a19 : Q 152 [0xe00042082052042,0x4400900000000003,0x8000025a90000001,0xb800e00040400000,0x1366c01984d00008,0x1800000053000025,0xa9000000800034d3,0x69a613393cc22070] := by decide +kernel
theorem a20 : Q 160 [0x9a6c2001c001036,0xda9000000dc00700,0x34611d20008500,0x1050344820004066,0x8869b4d36d34133c,0xe6c22046d8460000,0x10b8800002d48000,0x3800085c61000,0x29c0240000,0x14e0200025a9] := by decide +kernel
theorem a21 : Q 168 [0x82082747508bc00,0x84284ce4e8241113,0xe043e00491178580,0x41048a411a082000,0x113800e0000880d,0x6e40016010209a00,0x21f001c0000d1,0xb9258002140408a0,0x4303a6d84c2001c,0x1036da91000249,0x10d36da69b4d3610,0xe01139f808620f] := by decide +kernel
theorem a22 : Q 176 [0x110381c0,0x8c17781c0682800c,0x40917820820e0c50,0xb0048dc104022,0x6e4e169a6ce8e0e,0x9a6c26727984446f,0x80d903860f5f810a,0x8009a08201041341,0xd81db029505004d0,0x60782a46e28ca8b1,0x50010a826e572555] := by decide +kernel
theorem a23 : Q 184 [0xe0000008000,0xb00001a004be0025,0x71a00093c56a0bf8,0x891c00095c04001,0x800012c107600ecb,0x254140134000024f,0xd070002dc92c00,0xd42806a0502cdaf,0xff82a48e28ca8b15,0x10ae4a800023f0,0x458100180008fc,0xc00009600208] := by decide +kernel
theorem a24 : Q 192 [0x9b30380301,0xc26900986040202d,0x34c0e9a6c2282226,0xf1b640e1b054004d,0x4100820826ec0ec,0xb2541401341c1526,0xf1465458a8008541,0x372b92aa80680002,0x6707000025f1800a,0x8000000042] := by decide +kernel
theorem a25 : Q 200 [0x89c0070000,0x20000009fc00060,0x4b00104000960,0x4004fe00108100,0x189dc0000009dc00,0x7000034d5b90004a,0x808104d092492094,0x4100800000089c00,0x7000040080000020,0x180001a00208] := by decide +kernel
theorem a26 : Q 208 [0x50e0038000220,0x35b90004a808104d,0x920924902024824,0x9049028280200000,0xe000080906900,0xda40a880d0403373,0xb2a3681483212458,0x4100000000020016] := by decide +kernel
theorem a27 : Q 216 [0x12480,0xed0a5f4936e74cb3,0x45eda698104d9a00,0x1a0100000000808,0x2000340015000000,0x2020100000000,0x21000000000000,0x8016000000040000,0x1000014780008000,0x39001c0000028f00,0x2b000231438010] := by decide +kernel
theorem a28 : Q 224 [0x8b5d279a0,0x74492459e0e858e8,0x12bf50a9ca7e4fc1,0xd336f3041c0598b1,0xe0db0a74c0e828bb,0x6e649050742bfd37,0x33726bff8a2e9b92,0x5e145176924141d0,0xadf41799b935ffc5,0x74dc92f0a28bb4b,0xd78039152afd0a9f,0x457945ffe73b9a5f,0xfe00d5574dc92f2a,0xaabb0000053e2914,0x83800132ca677202,0x94229548b08a0400,0x4014c52e0000,0x44e00380000100] := by decide +kernel
theorem a29 : Q 232 [0x9,0xc1e48a49a280bfe,0x4c239a60549a6db0,0x36e074155db73b00,0x5fe00380001a6,0xadc8002dc808104d,0x17b800e0000,0x880d6e400160103c,0x8268922d249af5e4,0x14bbf285cfa4d241,0x799a4c239202a167,0xc92001e98b7e0b30,0x381041d850412af1,0x4e0410649398283a,0x49b48a001c534064] := by decide +kernel
theorem a30 : Q 240 [0x8400,0x1a3844038034008,0x80d33b9000580408,0x268020600067e003,0x81a000880d6e4006,0x858040826800000c,0xdc007002101101ad,0xc8002c1108104d09,0x24919783a249288e,0xe64a3b4a68a03103,0x69affe9049d1d208,0xc9d2990080000000,0x38000c9c02041a03,0x30c0c7c4062e0806,0x6e749b1878d00041] := by decide +kernel
theorem a31 : Q 248 [0x4000d9c,0x10006be0298d5c0,0x89c00700000,0xd9c007002040000,0x367001c00068440,0x6b72000b03426410,0x4d000001af800e00,0x3422035b9000581,0xa132082689240768,0x6afa49b73a659a2f,0x6d34dc8209b3400d,0x295004,0x66e00c1808,0x8001a780a6798000,0x33f1893c298cbc08,0x4000033701100e00,0x34f0003800a0] := by decide +kernel
theorem a32 : Q 256 [0xd001d380a8,0xa01a6800d352ba80,0xd0995404aaa6800,0x397000073e00001,0x805a1c780003970,0x6801514000d069a9,0x5d40012a0d099555,0x3449203b438fd24e,0x41da659a2c1e6698,0xd9b03b600d000000,0x38700dfc0080001a,0x70e0006ee8,0xc0000006fe0006d,0xea000600000ddc03,0x6f005041a000884a,0xea01a01a85010a85] := by decide +kernel
theorem a33 : Q 264 [0x18,0x6930370181b419b9,0x5702a6d82a77e28c,0xa8b1500100e552aa,0xec81d964a8208200,0x227001c000110,0x1adc8002c0020826,0x83af3b7900c04820,0x1843afd348940003,0x4000e5c0070001a0,0x73e02aa8000210] := by decide +kernel
theorem a34 : Q 272 [0x68000441c00,0xf5c00140000000,0x500004040000f3c,0xc00041000008,0x9c00700004406b72,0xb00082092c000,0x78e00380001a6a,0xdc80025404082680,0x108031e3800008,0x2130336d14477fb0] := by decide +kernel
theorem a35 : Q 280 [0x105c014e8000,0xd0009006ce0207,0x8080e7fe7efa03ef,0x1a006fe1cff06,0x9d1e16780a625f00,0xebc000f9c0040,0xb43df0000060000,0x18200000014008,0x1c001001b0,0x60000020400,0xe00234807aeb,0x1638002c092b8041] := by decide +kernel
theorem a36 : Q 288 [0x22b8029d000000,0x100000000000400b,0x444f000088e30000,0x4370000304000000,0x1e780008001b010,0x80321f8006000432,0x1be9b0330da2890b,0xf6020184d3491280,0x100109c04a20f8] := by decide +kernel
theorem a37 : Q 296 [0x2348,0x7ce02a76e0d0004,0x40695d40340352a0,0x2555340001138006,0x80001101a8c80028,0x298d12480ed0f7f,0x493907699668b066,0x98d9b03b60803400,0x1100000e1c040840,0x340000440000002,0x8000b0000020002c,0x1803ef001b3801,0x47980119c04a22f8] := by decide +kernel
theorem a38 : Q 304 [0x44e01a00846,0x800002800a406a32,0x298d1248283a20f,0xe92722cd31b05074,0xc2345e1451760004,0x6f07000040f00050,0x4000068082e00380,0x340069ab7201a02d,0xc808104d00237800,0x1c000101c0014000,0xffc010800d0000,0x30b000000025804,0x99c020884008814a,0x27ee0220e0000885,0x846000b008a04107,0x60403b2cb0280208] := by decide +kernel
theorem a39 : Q 312 [0x9249,0x40940904b0000008,0x9c00700000200000,0x121c000600004b00,0x10400012c0040090,0xe00004000191fc00,0x11fc007000034,0xd5b90004a808104d,0x920927474a23b84,0x9215c99c9d0c059c,0x492477012c12082,0x258208005cb9a021,0x38840a0800008100,0x52034292c0428a68] := by decide +kernel
theorem a40 : Q 320 [0x4922923a3e9927,0xd4887700b383a679,0x820e1859927c6d92,0x2f4070330a2edb94,0x9249248109248249,0x492042496000000,0x40000020000092e,0x40001c800e00,0x1d1c0497000000,0x80324780801030,0x48f001c0001101,0xadc8002540408268] := by decide +kernel
theorem a41 : Q 328 [0x4124b0492501,0x512492481c929517,0x324fa3d77474a688,0x1477408200000000,0xa000080824924af4,0x9609040820000113,0x800e0000880d6e40,0x160010412580000,0x129c007000034d5b,0x90004a808104d000,0x64a70000024,0x24804b069494042,0x679a420444f800f8] := by decide +kernel
theorem a42 : Q 336 [0x24924e8e,0x944af094ce4e120b,0x60000064bf000c00,0x824925ba895e920,0x92583933a3a0b018,0xf09209250a49d1e6,0x5c9d04a2578040c,0x38092495e12c1208,0x225a0419229241de,0xc0b93a8e8f14040c,0xfa08248509449249,0x3a3a4903928120b6] := by decide +kernel
theorem a43 : Q 344 [0x1a000,0x4000010802000521,0x4c7000000,0xac40004000131c08,0xc00011001a0820,0xd00a40034001,0x278507602050a504,0x904a208240000008,0xb004000a40c00006,0x680082028524,0x92dd20a148242153,0xa5048208d040cb8] := by decide +kernel
theorem a44 : Q 352 [0x8400,0x523000008000000,0x14a002124514984,0x6a2905314d33cd03,0xa0200000000802c0,0x8000020000,0x56000081484,0x40000002001600,0x113800e000020] := by decide +kernel
theorem a45 : Q 360 [0x8248,0x2502412000000004,0x5808400052300,0x600040001100000,0xc18500006a42,0x291800002,0x98e0040000007000,0x52110b08c0016011,0x414000001000b00,0x44e0038000220,0x35b9000580408268] := by decide +kernel
theorem a46 : Q 368 [0x104a,0x4a10844490482227,0xc290824128006020,0x1054e006e0241009,0x42842a614a094942,0x8f3c1034e0000f3,0xc0000c0000960105,0x24924916b0492481,0x4d75144820828544,0xd700202b42601a09,0x499f801b801249a,0xe02c0208245208d0,0x410000133c007000,0x34d5b90004a8081] := by decide +kernel
theorem a47 : Q 376 [0x44010810,0x1138d48ca6c81,0x9a001c1104353b01,0xbe0100142a4a0042,0x142001a082227c00,0xdc00800a14a4a004,0x2142001a082227c0,0x6dc0080010850850,0xc294149420921c10,0x35e1249248bc0249,0x20537d24104142a2,0x6f8010a508006820,0x91ff00370024937c,0x58041048a08d041] := by decide +kernel
theorem a48 : Q 384 [0x13,0x4e9280c0627f820c,0x8b789ee282083b20,0x41041062de0053bc,0x1d903b2041050201,0x62de00640539c00,0xd00a4003400521,0x44e7014424905074,0x4e7d05e66e66e60a,0xe9b925cc28a2ec0,0x201285042142001a,0x928410492f80e380,0x100960d494008428,0x4003410491f801b8] := by decide +kernel
theorem a49 : Q 392 [0x98698,0xd000e00814353b0,0x1be42282a4849225,0x22820a921248a283,0xc0644104142a2838,0x908509976820889,0xf01cf0024941c2c0,0x208245046820a492,0x49020c5b84a046ee,0x92412482408316e1,0x2811b7ad58e92041] := by decide +kernel
theorem a50 : Q 400 [0x517001c0000d,0x18474800214040a0,0x6800084044002102,0x44e32878000,0x143c0070000342c,0x2300042808140d41,0x2012800602082a50,0x10405212291480c4,0x84ca4524090580c9,0x24b28b690240acb6] := by decide +kernel
theorem a51 : Q 408 [0xc1803,0xee00005626018000,0x167000000200000c,0x10000001c0000400,0xb0000034007fc0,0x340000f883b0180,0x814087f6c292f03b,0x3819949f6db6181,0xdb49245245279328,0xfa9000f83a020c82,0xff8616651fdb682e,0x9b0a2edb73b08c08,0x808039966801000e,0x1c8b0517524297] := by decide +kernel
theorem a52 : Q 416 [0x6c,0x19875f6db4d0020,0xed847860665471b6,0xd34c083b611c8220,0x200e653f52005f04,0x4cf380e9215fe001,0x994fc6da6801076c,0x23db08e41140200c,0x5994dd49002b8226,0x79c07490adf000cc,0xa6e36d340083b611,0xed84720880803994,0xbd48013c1133ce03,0xa482ff8006652f1b,0x69a0041db08f6c23] := by decide +kernel
theorem a53 : Q 424 [0x2,0x400c100730eba922,0x64436920ee4930e,0xbc8229201ff074ca,0x4f01064859fb6d36,0xc07dc558179e9806,0x283b649fdb6d3000,0xccaae2611e836040,0x201041c2e19020c9,0x20803076924510da,0x483bc011b4da6830,0x3b6db454f9203b40,0x54fe652f9a0bb28f,0xc83b01e041076547] := by decide +kernel
theorem a54 : Q 432 [0x800,0xa152d00214a1000e,0x20822ffc017c0080,0xa15149400842840,0x341045ef802b801,0x152a4a00421420,0x1a110444f80278d,0x34da698400380440,0x8086a40228d810f3,0x4ff2ef80401ccaae,0xa41149003b822679,0xc07490b9c020de28,0xdb079a7b96fc8040,0x1cca9ea49819e089,0x762679c4efd242d7] := by decide +kernel
theorem a55 : Q 440 [0x4928a24a04920,0x820a152500214a10,0xd041193e042e22,0x992914512440a802,0x158e63e0a0142a,0x4a0040042142001a,0x82317c01dc01505,0x81000ac730f06f40,0x6a6606d804d2fdc6,0x14e06001cd383b63,0x7d819f6d6ed32b7,0x652a076ca0066db6] := by decide +kernel
theorem a56 : Q 448 [0x24804b,0x69494042679a102,0x33fc025c04804b06,0x9494042679a42046,0x6f80478124424c1c,0x996684133ce45800,0xfa90cbd24124e8e9,0x44af09250c99c9d0,0x580b380000010000,0x840000007000,0x40005800001a0,0x7ae003cf1a00290,0x1a82fe029933c6c0,0x1d964a8280268208] := by decide +kernel
theorem a57 : Q 456 [0x11,0x100732cd002001c,0x3914c00dd490cb,0xc000008800000062,0xd48412525492,0x949949d21023d7c,0x2bc24124804b06a,0x4a02133cd210234f,0xc029c04804b06a4a,0x2133cd2102347c0,0x27c0581c08211042,0x1812582811410410,0x41041d549149b02f,0x3530722ca257a896,0xe081df4932925283,0x929947d39fb294b3,0x450159a4653f7041] := by decide +kernel
theorem a58 : Q 464 [0xa105494,0xa152500210a100,0xd0411afe01be000,0x620200e659a00400,0x3800722c00dd490d,0x5d0852082494aa65,0x1252c0100900142a,0x4a0042142001a082,0x227c035c24024005,0xa52501210a1000d,0x411a7e019e00480,0xa14a4a024214200,0x1a082347c031c008,0x4b06a4a00421420,0x1a410467f805f80,0x1200285494008428,0x4003410466f805b8] := by decide +kernel
theorem a59 : Q 472 [0x924abe92,0x14091280eb4273f4,0x824820a14a2af808,0x417a02b4010bb8a2,0x2c208e5c101ee004,0x957d2090a020918a,0x4a10468a28110100,0x735a8400302001c9,0x1bada4871e91a9,0x2492852494482387,0x104924124b06204,0x92411bf80100960d,0x4940084284003482,0x889f00ef0028415,0x2500285494008428,0x400341046cf80738] := by decide +kernel
theorem a60 : Q 480 [0xd000,0x8807000056f0005,0xd0056f00223,0x40052141d80a6082,0x8285456700214a1,0xd041253e006e0,0x492b380b0010412,0x2823410524924920,0x559d252c01209208,0x28528abe02505e80,0xad0042ee288b0823,0xa704083849050a52,0x508240246a02b401,0xbb8a22c208e7c10,0x1fe0049255f09214,0x8a4a1048a08d145] := by decide +kernel
theorem a61 : Q 488 [0x48049d1d29284,0x108548006820889f,0x1e7000000090021,0x22a98400129404,0x2114000000252802,0x10000d5308002402,0x10821257f494a81c,0x92493300402495dc,0x2580590412282341,0x52495dd252a0720,0x124ca9000d0412b7,0xec9249039252a987,0x5d530a5345145282,0xa49240e494aa654,0x74adeca53440a041] := by decide +kernel
theorem a62 : Q 496 [0x5a75,0x8f001db828041019,0x41a9597c0a0659a0,0x1c110432cfec06f,0x82cb858f00104ebc,0x14924902b0e92052,0x6600924a4a820125,0x8352001a0823d7c0,0x7fc2914510ee6c97,0x6a4314512be0207d,0xd2914510ee6c976a,0x3a3c5144af040f7a] := by decide +kernel
theorem a63 : Q 504 [0x1,0x2952525094212092,0x6548006020825bfd,0x8048050a4b1ea4a8,0x42108400400d2490,0x47ce008808039966,0x8400302001c816dd,0x6d243df402852928,0xa0082096bf00000,0x220000001a80000,0x89c6a40140006009,0xdf8200002cf800e0,0x885b900058040,0x82685975a7036580] := by decide +kernel
theorem a64 : Q 512 [0x1041050a8b0e0042,0x942001a0824bfc00,0xdc00804a15116104,0x10850c2941213e02,0x6e008808039846a0,0x803800dd022001c0,0x749107d04820a159,0x457701214a1000e2,0x82417c04bc00900,0x1429494048428400,0x3410444f809384b2,0x8aee824024b06a40,0x38820903f011f09,0x292a090092c1a900,0xd0411ebe022e004,0x920548404971d290,0xc041047df85ab8] := by decide +kernel
theorem a65 : Q 520 [0x40050a928010,0x8508006820977f01,0x470100a152501400,0x3010412ebe000000,0x44000001c0000089,0xc6a40ac102800028,0x6e08205000180285,0xe08ca0d4e40cb340,0x38220865cfd80df,0x48049d1d2928410,0x8548006820889f02,0x7000006802df801,0x11a00290a0ec0530] := by decide +kernel
theorem a66 : Q 528 [0x2db800e000068c23,0xa40010a020503400,0x4000000108000,0x5af001c000110b7,0x2000b00810400a91,0x54458092e3a88b08,0x2410850c2941233e,0x2be201101007308,0xd41007001ba04400,0x380e9222fa090414,0x2a2bf8010a508007,0x104122be02ae0048,0xa152500210a100,0xd041113e029e008,0x8080399668400302,0x1c8179d6d2444f] := by decide +kernel
theorem a67 : Q 536 [0xbee00,0x380001a1611d2000,0x8501028232492459,0x69de39ecd82bdfa3,0x7aa1c0068017bc04,0x6806806806854d34,0x148159002d40a2e,0xa82525014082410c,0xdc048241080208,0x2227c01412928502,0x821801b80824101,0x4020889d008252,0x50940821105801b8] := by decide +kernel
theorem a68 : Q 544 [0x30b8a2ea08a,0xb078a0ea29a08ba,0xaa2eaaaac0e68a28,0xa2ea2eba8a2ea2ea,0x28a2ea924b49dc39,0xccdc79838b99b492,0xca4ee1ce66e3cc1c,0x5ccdc9148a48a652,0x6905fc2412014010,0x415382ff8000017f,0xc007000034611d20,0x1a68085010281a80,0x50a010802410444f,0x8252509292841204,0x2f7a0a2810582fb8] := by decide +kernel
theorem a69 : Q 552 [0x49,0x24987d455ccdc62f,0x8f37f7c5ccda4925,0x9439cb5f951f149c,0x1a97951e92492ca4,0xee1ce66e3cc1c5cc,0xda4b293b87399b8f,0x30717336925949dc,0x39ccdc79838b99b4,0x92052ca4ee1ce66e,0x3cc1c5ccd83956fb,0x6276db0bfaf49d87,0xf6db6db033b04e79,0xbcd831b0583c1d1f] := by decide +kernel
theorem a70 : Q 560 [0x1249248b,0x69de39ecd82bbd1b,0xd7bcc7e283b30bc6,0x470418288e020c14,0x4701058dc530020b,0x7e40830163f0556,0x37d950682a844154,0x1a30555607050aac,0xca88c1c282ab77f7,0xdbcdb7eb7da49259,0x455cd2f99b8f3071,0x7337869b2db60589,0xf4c2c6bedb9db031,0x56fb77f79b6fd6fb] := by decide +kernel
theorem a71 : Q 568 [0x924922da778e7b36,0xb33e8debdc9b912,0x61d7920a641800d4,0x9a60597f69b03b60,0xcae81064db48924b,0x293b87399b8f3071,0x73360b13c6b820e1,0x64924916d4ff8e7b,0x7fc15dee07d7b918,0x7d579b64f5dc6d91,0xef6a2924916c73d6,0xbfaa3c15dea97d7b] := by decide +kernel
theorem a72 : Q 576 [0x69b,0xdb6045d30aaedb9,0xdb4922924901d308,0xe4c2390000001800,0x9b85205201a4d787,0x340a2809160a0,0x4107606020d04106,0x8208342aaec08208,0x330223db00052032,0xb802820d00034207,0x501100d528202645,0x42411c8230769a0e,0xc111cc2398476b27,0xecc5f34c0820ed04,0x98401cc3aea48290,0x648b001a934d81d3,0x2db066f408326da4] := by decide +kernel
theorem a73 : Q 584 [0x9249039252a98471,0x5294d14510392092,0x92899048443001f0,0xcee0010000000,0x677080180000258,0x1041045045caaa,0x1408a28150b80a8,0x594101014544114d,0x41d818084410422,0x821100abb020e9b,0x6db5a2820e0708c1,0xd4dfb820db81c230,0x70228b8514104104,0x1b419a7d92041064] := by decide +kernel
theorem a74 : Q 592 [0x1048e69f1d60,0xd3bba73fc434924a,0x1ce3e3cc1c777c43,0x8e7e924120929024,0x23d74104904a048,0x2412094954082086,0x42f14c9451254a4,0x9495209409208603,0xff14ca0514408677] := by decide +kernel
theorem a75 : Q 600 [0x41239a7c75,0x834eee9cff10c607,0x200d80295049608,0x2802082d0e082000,0x1824a1dd1cd0ad,0x5a3ac6f048600000,0x18248e6a1fd0ad3b,0xba73f048600000c1,0x245b47342b51b513,0x486929284929284,0x810583d05148860c,0xfe0000067f00d070,0x2dc92c000d4280,0x6a0502c800248e69,0xf1d60d3bba73fc43] := by decide +kernel
theorem a76 : Q 608 [0x1,0x24932a036c48a494,0x624851628851400,0xd00a400340033f,0x8507602050000010,0x4734f8eb069ddd70,0xfe21800041287747,0x3568ea0bd1af10c0,0x2093f7a39a8da8,0x2f46bc4300001047,0x34f8eb069ddd647e,0x2180008680034788,0x200080041250fe9,0xf1d60d347a73fc43] := by decide +kernel
theorem a77 : Q 616 [0x6d,0x30db033080e4286a,0x7c08040008181c0b,0x4b828107020c4025,0x250a049043003713,0x85dcfda9d63dddcd,0x6e7eb0208ad3e0a0,0x45041d8104104105,0xa5d2952481d3954a,0x4a55308e24a68a28,0x810524920724a553,0x8e2a529a28a2041] := by decide +kernel
theorem a78 : Q 624 [0x200111cd6f3addf,0x4b8eb7bc1dd74925,0x1b3d040a81252a90,0xd2411610c1b1c0,0x48049353a8104810,0x1209054821afc252,0xa48b48505a7e2a54,0xa94aa02cbf1252c1,0x6245c510a2e07030,0x1c0e05a5c1808208,0xcb02015004000006,0x380a4001800e69,0x714814859adc0a50,0x2825250125250820,0x528a04306af01009,0x28020200820889f0] := by decide +kernel
theorem a79 : Q 632 [0x9048,0x2100410444f8020e,0xd9562b6df8d9ac86,0xdaedae0838114107,0xc0ec0a041040280,0x50a9285024821801,0xb800002202900088,0x520001c402500000,0x1a0148006800a428,0x3b0144000008b340,0x520014c950a40003,0x880481a40a40a401,0x4ca5662900011668,0x3478000710090348] := by decide +kernel
theorem a80 : Q 640 [0x357800e,0x685846000850,0x1028000011008b00,0x88520001c402500,0x1a00d8e001a00,0x290a0ec051000002,0x2cd0148004429000,0xe20120690124124,0x1058048241520870,0x7181070301c0e060,0x2230411960402a00,0x800000e9001c0520,0xc00737f8a40a42,0xcdee052814024dbe,0xa00a14a4a1040866,0x74a28104ddf83738] := by decide +kernel
theorem a81 : R 648 7 (p [0x4104a5,0x50a04000842261,0x4a40208841004100,0xd000088070000a40,0x200004406bf0050,0x41a00068575d4034,0x350a6808540d076,0xc0e0460423810880,0x4547611aaa823020,0x820820820820ec0e,0x422082110410885,0x5504020820820820,0xec0820e59839adc1,0xc0eb81d703ae175c,0x822ea0820ea083a,0x8208000008000032]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19)))))) (A (A (A (A (s a20) (s a21)) (A (s a22) (A (s a23) (s a24)))) (A (A (s a25) (s a26)) (A (s a27) (A (s a28) (s a29))))) (A (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (s a38) (A (s a39) (s a40))))))) (A (A (A (A (A (s a41) (s a42)) (A (s a43) (A (s a44) (s a45)))) (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50))))) (A (A (A (s a51) (s a52)) (A (s a53) (A (s a54) (s a55)))) (A (A (s a56) (s a57)) (A (s a58) (A (s a59) (s a60)))))) (A (A (A (A (s a61) (s a62)) (A (s a63) (A (s a64) (s a65)))) (A (A (s a66) (s a67)) (A (s a68) (A (s a69) (s a70))))) (A (A (A (s a71) (s a72)) (A (s a73) (A (s a74) (s a75)))) (A (A (s a76) (A (s a77) (s a78))) (A (s a79) (A (s a80) (s a81))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk B p10u2d3 p10u2d4 655 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem a0 : Q 0 [0x9,0x24901bd21418ea25,0xa4927503e84d12ea,0x8d24a2b1d44a5058,0xea24525d000000ce,0x160d013068a0800,0x2412090483e84c0,0x482412094a82412,0x904a14525d240be,0x4815c9027811c166,0x82c96492492480fc,0x9f406f4972492497,0x416492e84d049001,0x22900bd280270824,0x2b520ae614c48448,0x200f82001e142124,0x2f49050a00210a8,0x68430108c48448,0x268448200b8a2a8c,0x8448a000e0049009,0xc24a24081121120b,0x5890448a28000001,0xf00005c1a2820000,0x9253aea741f40013,0xa0940809d04a153a,0x914900000003c00,0x7068a080002402,0x4906d4400012094a,0x800904a141209409] := by decide +kernel
theorem a1 : Q 8 [0x1de0024039c,0x504000120120906d,0x4400492950012094,0x2a04a74509800906,0x824000df01514120,0x9009001206613241,0x2094e824004929d5,0x404aa04a49035d20,0x67a4a8b1d40c74ea,0x493a8660b05a25d5,0x1a4ea4eabeba9456,0x3a8989d8ea25d05f,0x8cc16ea82c535505,0x8aa8a0af545545d4,0x3aa48beaa284d515,0x5058cc6613255255,0x255255255555555f,0x5d55555505aaa82c,0x538009009f1,0x41000048048241b5,0x1000048252a09250,0xa8129d1426000090,0x6800970050400482,0x40241201b5104824,0x12a9d0482494e8,0xa8129249023d2141,0x8ea043a49d49d40d,0xb2a25d91a4ea5158,0xea2527450dbb13b1,0xd44ba07f04154514,0x16092c5040ee2822,0x82c154514907d141,0xf4509820da8aa4aa,0x48aa8aaaaa82c524,0x52451450dba28a13] := by decide +kernel
theorem a2 : Q 16 [0xfb82407b,0xc90f380282002490,0x4806d4400482490e,0xf8095013a2824122,0x86c2753409048258,0x1d7001c09048,0x2490e78253bbd001,0x24824611d2012021,0x402503ea04800001,0xc70483412037e486,0xdc50400012483e84,0xc00482412092435e,0x950482412092434e,0x854e82457426a324,0x33e4865c90c7861c,0x90bf85dc164b2492,0x49f5f6f32492490b,0x7ba0b2490b3ba130,0x9857c2af95f04834,0xc77800053c00702,0x4120904a74120000,0x92706fd000433010,0x2813828f897bdd48,0xcc27e0e09b838109,0x7e118cfd2424fbd0,0x7d2423fbd07d2422,0xf891982c664828ea,0x41f426f3de823304,0x6633058cc260820d,0xa0da0fa0fbe80dc0,0x87824041c014,0x1000048241201b51,0x492025404282412,0x9d143613a3fa0480,0x900ff048001ee02,0xa282412012012090,0x3309920904a74120,0x92404eaa02755409] := by decide +kernel
theorem a3 : Q 24 [0x2412,0xc1201fe09068213c,0x4b005ce0016f9200,0x38001f701d7018f1,0x84748087807b8085,0xa70097408f040e,0xe8013c5ae2cf1638,0xafc56e2af1538a7c,0x52e28f14389fc4ee,0x26f12f895c46e21f,0x103871c30e14f09b,0xe6d760ef06f833c1,0x5e06f033811c0000,0x1378361141000048,0x48249c77836a200,0x904a5400482491,0x33a15009a7450982,0x41a09068241a084c,0x1a01200025f06c20,0xe000068c23a40010,0xa020503410551450,0x44ae2820d9fd1545,0x141141608212f058,0x224f05d4fc554555,0x5555755058a28a28,0x2c57452416247145,0x58ae8a482c47f89,0xc4b14904d049c4b0,0x49c6ede8a083846e,0xe06cfe88a083812,0x5ec23a4114114517,0x50e0820820824b00,0x12012045e4889c01,0xf80a8a092400481,0x982c160009d54120,0x92442e0904abe82e,0xa0e0255024120960,0x20f0040e00a082,0x41209243fe094e83,0xe82490012067e920,0x1201285098085409] := by decide +kernel
theorem a4 : Q 32 [0x4,0x8a8f8000e3c00387,0x68a082412090482,0x491583e84e92e000,0x904a19800904a14,0x91bfc0c91bb9236f,0x1b38d7cd1ab92c92,0x4924901f8afd1a7d,0x25c924925d1a3924,0xba13048818000cfc,0x337068a0824120,0x9048249158241f42,0x7497000048250cc0,0x48250a09049232f,0x14ff2400052e0038,0x12306fd048249,0x1938241248c7c120,0x9c1bf6c600086602,0x50240c5c9187825,0x82412c0c1c917f83,0x4105e258a7f9200b,0xbc01478b9c50e012,0xef4000067c63bf0,0x8e900040b7010280,0x17c006a2009fc054,0x5048048240048198,0x2c16012012950582,0x41248bdc12094eaa,0x13f6a0e025502412,0x960900ff0483450,0x983401778351004e,0xe00a08020f00065c,0x4fdf6bb00040d71,0x4042a005700002df,0x2401410000482412,0x1b51001209012a0,0x21412094e8a13409] := by decide +kernel
theorem a5 : Q 40 [0x1b6f752a8,0xa0e213838120fe11,0xabee07dc0fb81f49,0x20baa0b149051d48,0x3e84de7bd0550555,0x416a84c1041b41b4,0x1f41f7d1a7800103,0xc0203800903ff545,0x482400480492330,0x582c0240252a0b00,0x12094a8241248fdd,0x253aa84c003ef06,0x824003e701514124,0x8241200240cc2648,0x2412090480027550,0x12a8123381820663,0xdf1ebaaa844829d4,0x334ea4334e8cc663,0x32400151426a8255,0x1982d5052aa8cd51,0x98cc68e330000079,0xe00240f1c5040048,0x24120124836a2012,0x2412950094284c,0x12092477e8129d14,0x26000076e0d0075e,0xa0800924120904,0x806d4412090004a8,0x2412027454090000,0x74e00241a282000,0x904824907d09800,0x24129500120942a,0x4a7412040c00073,0xe072e0d048345040,0x1248249158241f,0x4260024120904a19,0x824120904a153a09] := by decide +kernel
theorem a6 : Q 48 [0x90190000,0x2601a280040c000,0x121c002960002b02,0xaed760103c200003,0x770012032000004c,0x34504010300023b,0x80001580eb005630,0x348000000f3c01d7,0xa040036f00561d60,0x94e093e0e02b1,0x8324be0c00011fc9,0x1e46f043f070158a,0x5821b8ac561d7884,0xebb5d80080e07ce8,0x7be074e073e38f1b,0x3a033f0210002478,0x21400000ac01030,0x455d800000009800,0x70e00240a288440c,0x2438047f23b91bc,0x845065000042f00,0x8cf030483ebb0000,0x4805a1eb80090132,0x2f915d0a0904913c,0x88e80cdc5058a130,0x69209068241a0906,0x8341200043f001c0,0xd06e11d200095,0x10281a28a08a082,0x2490581b14115760,0x8b53f55543314515,0x149145146ae2a02,0x920910300021b804,0x8217834504120904,0x8241f426f3000241,0x209433009048250a,0x92465e286c275df] := by decide +kernel
theorem a7 : Q 56 [0xdb02f1aa8,0xa0e27b8381cb3c4e,0xf55141c0fbb2ce90,0x49c4824e24154155,0x525aa0820824b041,0xf40000277800904e,0x7141001201201209,0x46460da880480090,0x4a540250a1b24120,0x94094e8ae84d4608,0x2a8a282c1258a093,0x7c5045d415451490,0x7d14114260836a2a,0x920922aa2aaaaa0b,0x1491491451791451,0x4260000135c00482,0x58a0800024024124,0xa8c1b51000048252,0xa00241285429a4a7,0x457426a30000099e,0x160d00504000120,0x904806d440048240,0x4a82412021452412,0x82a8a2824c71411,0x416092c505836aa2,0x8a08a13045241f42,0x749707d098aaaaaa,0xa483eaacaa0b1451,0x4914262b22ea284c,0x524925f9a89a892d,0xcd475b4d24d24951,0x92efa03734d34d67,0xd34d675d54668048,0x24004af141009,0x125c0009040000,0x818c0d2000001bf8] := by decide +kernel
theorem a8 : Q 64 [0x82a8,0xa28208a13c092c11,0x75c0da08228381c0,0xe04614e008a32141,0x4024ef04126fa06,0x5041b40401476141,0x702557c54f06dc2,0x3d8a8e2820e04a7f,0x8a5e0db846282094,0x9f0251fc137a5778,0x4748228a507c4f71,0x6516260935c12678,0x32828931c96e082a,0x8a28253f141141b6,0x5545141141608a48,0x224f46a7e0da88aa,0x8aaaa4aa0b555145,0x1491490594dc5175,0x149149145058a0b1,0x7509a8f138962938,0xd049c4b049c6ec28,0x20e2978381b70a08,0x38125ec23a411411,0x4517504104104125,0x820aa28a0da28228,0x36aa28a08ba82282,0x12f06d4455455550,0x55655058a28a2ea2,0xb229baa8c5145645,0x37551820aa28a094,0x9c50426282c1258b,0xa836aa3314114907,0xd09bcc1f4262aa2a,0xa1354907d55d5416,0x28a1314914262b22,0xea292284c50984e8,0xfe0000147c004828,0xb8a0800024036a20,0x904a540048250,0xa0904a048ae84d46,0x50f00a0e00241,0x3fd5141200048048,0x249518cc26480480,0x4a57d240048252a0,0x904a04a7557426a3] := by decide +kernel
theorem a9 : Q 72 [0x1,0x4504504189242a74,0x5089045a9f822a20,0x66aaa00a48a28a00,0xa28a597145141628,0x245145750a5bf045,0x2dba141141488a01,0xbb045040055562a,0x514514270500514,0x509c4295dc514162,0x8a13145d45142685,0x4114149215322a0,0x52ec115155583314,0x516215d14514b1f1,0xae8a282c5103050,0xccb5eaaaaa108211,0x33048033048cc0c,0xc129243315d05514,0x26aa3418a8cc16a8,0xcd5555198ccb0ea8,0xcc16a820c0c665a7,0x1412cf8a08a59704,0x962963c1258cc662,0x82284fd14907d09d,0x25c1f42628cc6633,0x19920fa337466587,0x14514914262ba284,0xc5098a4a7540d248,0xafe90a0c2bba3542,0x8950a253a4dcd3b0,0x907d09d25d24a031,0x944a5058ca245754,0x7512e95bc5099256,0x74482a84c1141045,0x98208a0bc092c11,0x75c0da08255fc095,0x1c1070381b410461,0x4e0324d805020200,0x92fc6608a28a28a2,0x84c0268a284c0a89,0x57c5141141141045,0x13f0bb04014a1e2,0xa165140a85010151] := by decide +kernel
theorem a10 : Q 80 [0x33b8340337802,0x8200249b98048249,0x40fa090480020452,0x4266670482494e8a,0x2921249232fa4283,0x1d4657493a9328b8,0xfb1d44a4ea5018e,0xa2527450dba292a3,0xa8904119993c5323,0x824b14131f8a08b7,0x8f04663314907d14,0x1175e4507d199209,0x228cc66331983e8a,0x131491451436e8a1,0x3141046663714131,0x78a08a6270496298,0x7c1258cc66282284,0xfd14907d15d07d14,0x6633198cc907d19b,0xa3330b8a28a48a13,0x15d14262921324c1,0xe4981c92ff97dcbd,0xe6979c9649249249,0x77c56efa34f24924,0x974bae492e84c000,0x2e782e383401410,0x49353049281f4,0x48240408241202,0x1452426334281451,0x540cb7e905d802c2,0xd3a00a070381c082,0xe0c1c08a5b7c0e4,0x8142b04215e05778,0x1a4614585af00104,0x12cfc4095fc1000f] := by decide +kernel
theorem a11 : Q 88 [0x75,0xfe436757059d3fd3,0xa39cfce6fc82ce5e,0x1bf4e4e1bf4e3e71,0x7caf82c27e86fd7d,0xbcfd0582c17efa00,0x1c3c120e0e00a0,0x800024120d01a07d,0x492020404282412,0x9d17d099bfc52400,0x906f704800dde00,0xcd5048240240241a,0x343305824129d04,0x82490484e8cc1213,0xa3319920000dce01,0xb7c004836b8cd504,0x800124824128660b,0x90492866002412,0x8663324274661300,0x1b3c1a09001b1c01,0x9aa0924560120024,0x9433058241233242,0x66bf048009253a33,0x10cc664849235ba,0x46af4866ac751a9d,0x3a924ebb0660b8ea,0x2527527467e92941,0x9c7512332547513b,0x634fe3466697071a,0x3c1c0ee713bd198c,0xc1c092d660e0d824,0xe24109e241198cc6,0x633f49041041f41f,0x4100000d0e002419,0xfc504004806d2090,0x4a07d00900120940,0x8249428a484e8a13] := by decide +kernel
theorem a12 : Q 96 [0x62712,0xd5271a093896084f,0x1bb217d0ae0e4278,0x381b3fa2aaa0e06d,0x5983b90555555772,0x82082092c100120,0x12108e4a0fc041b8,0x33541248009250c,0xc160024274660904,0x9282f048253a3309,0xfa827010cc664804,0x8258081f0102e020,0x3c019aa090482494,0x3a7467e82490012,0x4a1984c0240250cc,0x4331992000003ff,0x8241fdc93f780282,0x2490680d03e800,0x904927e701020909,0xd1412094e8be84cf,0xbe29201209600001,0xf5c0070241209254,0x69dde800924124ac,0x1b00901600940824,0x80031030003e7834,0x1a0907c724f7e282,0x9048018253a0fa1,0x3798009048241249,0xedd020d048241249,0xebd0a292132ef825,0x3a286c267a74a069,0x2479f485063a8f2e,0x9249d741f4269250,0x18ea25282c751229,0x2a3a89c78fc4bd86,0x6787071dfc1c09dd,0xf7233f493b7ef41f,0x493b3ef41f42747f,0x198cc1c0fa1307d0,0x98233198cc660bc1,0xb04107d07d07d07d] := by decide +kernel
theorem a13 : Q 104 [0x35,0x1011de00cd0be090,0x9049297f001a034,0x3305804804a19824,0x124a5dc12094e8cc,0x27ea5bc043319920,0x120960906f701306,0xa59c260d012be0d4,0x40473846f8447a15,0xc040b801101a3c39,0xd3c006e708d6e697,0x1193cc6e6070000,0x129e480282000090,0x48340681f4004824,0x408085048253a28,0x4c52402412c120de,0xe0260d0427896025,0x5c0094f24233c038,0x7ff07d70880d63,0xa38387837780b034,0x38337a32f8263f04,0xbfe128e93f49ba4b,0xd24e91f48ba43d20,0xe8ff47ba3bd1ce8d,0x7463a25d10e84f41,0xba03cf9f13159e7c,0xefe73f36f9b1cd5e,0x68f31797dcb9e210,0x237c046ba33d18e,0x34df08a080003690,0x4845fa04e6e00009,0x8b7408009013457,0xa29d0a297bc0a61f,0x14260d2456090682,0x41a09a1344f83402,0x400112e34df08380,0x1a6adc8002c020,0x41340208cd11e282,0x88714106cfe88cc6,0x62822ea4b1413bb8,0xae8287f146633198,0xcc119ba3343b8a28,0xa2de3c5745250de8,0x6714c4e28a61f149] := by decide +kernel
theorem a14 : Q 112 [0x3,0x6deea8faa283947e,0xe0546fb957dc0fb,0x81f5daef83e9232f,0x5416284c109ef41f,0x426f30555555416a,0x82c1041f41f52494,0x5e9289d219ab1d4a,0x1f4ea7524ebb0660,0xb44ba93a93b06694,0x19c7512337547466,0x1302a3e142e0d048,0x141e00cd5049209,0x48009250cc16090,0x482412332426a070,0x4800909d19808663,0x324249249ff48506,0x3a93ee92753a9945,0xc07d44ba93a94063,0xa8949d828aea8e8a,0x1300009ef06809e7,0x50400492090482,0x4940fa0904800204,0x120914909a77c120,0x909d14524275547d,0x2493ae90a0c4e7a3,0x53a9d4ea753ae8ae,0x6c1f42749749283,0x38ea25282c751228,0x4c9197a24641c900,0x4838840380001a0,0x358360904929c704,0x82494df8241a9dc1,0xbf536e000b008104,0x90135e4a69c12c12,0x96133e9974c7829,0x87c4b19072404af8,0x8ff4aba3dc0241c,0x207c009b81a81e3,0xab8002c020413078] := by decide +kernel
theorem a15 : Q 120 [0x127,0x52d5248505409846,0xa4aa3e92514fe124,0xa94e94cd28660692,0xe920940544ff849e,0x74081b7854a75334,0x9207455fa55ba99a,0xa5baabe96e92553a,0x74543aa5d4ee949,0xea66a94e948e2b15,0xc99e51fd25e92e94,0xd144e941e0a75d02,0x59f1c78d9d007d21,0xda492a9d24142924,0x94293a9547e022d2,0x5d2412413410a2a8,0xa9f089140d7c0a28,0x20a141198cd51455,0x4d5411692f150d82,0x2d47e0cc66331621,0x5d145145428a5971,0x4514b1e2a26001c9,0x22a5c210c92483bc,0x8b49752a3f14514,0x5027050387428aa1,0x551f4951e92a1d4f,0xea774a11414924ca,0x2e02a3748bfa8fa4,0x94063a94de94163a,0x826a6752f8a9cf42,0x963c509834904834,0x120d0483413426a5,0x70683412000a4f10,0x807006800d3533b9,0x58040826850a8,0x1a49291d27450632,0x8d44a75429d8483e,0x84de6924ec063a89,0x49d82c6513050da2,0x5d2b78a132407e89] := by decide +kernel
theorem a16 : Q 128 [0xb0f,0x12160e2820000d,0xa4120940fa000090,0x4a040350a29213a2,0x84c000120d015fe0,0xa0800986e609009,0x680d03e82412000,0x810692a304a74120,0xd242745149000002,0xbdc2bbc2209068a0,0x800024904922b04a,0x7d001a0d048250c,0xc1a0d048250a9d04,0x9289a89a8ab9cd47,0x5b4d24d4492ef92e,0xfb6334d34d641669,0xaceae9aa3492495b,0xe90a0c7512d24932,0x8b80fb1d44a49406,0x3a894a0b1d448aea,0x94000056b8567834,0x141000049353048,0x24940fa002412020,0x41209010a0d25460,0x9149d424ea492563,0x8a0a8a9f49d492ab,0xd20894924a073035,0x1f4104081bf849d4,0xb549215281308d49,0x547d249454784952,0x9d24a182d25e92ea,0x28a2f0822d381bb8] := by decide +kernel
theorem a17 : Q 136 [0x300,0x1a0226ad5c044062,0x820000d08834206d,0x1a0d01020d069b,0x47f010a0d069aa31,0x751754000005a780,0x88a0800036904825,0x3e8000241281001,0x2092568e8514909d,0x14262124560d0483,0x4120d0892a306821,0x3068048002cfc230,0x80700004406b7200,0xb008104d008a08a,0x820504504960828,0x1555146686628a28,0xa2a029228ba8a28b,0xa814d14542ba0524,0x120d0000166e0038,0x120904824124a8d3,0xa090000880d60d80,0x2c02041246db2a2,0x83965e0db8460fbb,0x957dc0fb81f49518,0x3ee0daa28381f426,0xfa1379e0d82aaa0,0xb54260faa82c1b41,0xb41f41f400005938,0x90b1f14100006d,0x20904a07d0003502,0x24128514909d14,0x2600241a09002c5c,0x19aa09245609009,0x1a034330582412,0xd2546094e824006,0x9213a33010cc6648] := by decide +kernel
theorem a18 : Q 144 [0x249,0x2e7d210a42149245,0xa042492412490413,0x42ae3d44a3a11228,0xa9d50a492e5d2141,0x8b8f48a8512a150a,0x74915a76120fa139,0x1a49419c65129416,0x328d89d8ea25d5c3,0x8a132482e8949249,0x6fe90a0c751a9249,0x945c07d44ba92501,0x8ea25282c75122ba,0xa3a8900900006804,0x8068a080005b3801,0x1001200020616000,0xa2100000026,0x2201201a2800000,0xd000000018140440,0x80000a884000003,0x4044024034504000,0x1a00000000630000,0x2202202c3c057f,0xa040288400002229,0xb770b6f0700b670,0x22b5f5ab8a42d3c,0x2cfc1c0046907cfa,0x456166eb2cbc2211,0xb270b1758157bda,0xae708a56f856b800,0x2d7c001802100002,0x9008000000002600,0x155de00240245150] := by decide +kernel
theorem a19 : Q 152 [0x22880,0x88c5372808007061,0x4c0035177144a451,0x5be0826ba9259177,0xe92492efd21418ca,0x452493b0dcd4241f,0x6323b49280c651a9,0x416328d8a58ca25d,0x2b78ba92a3448092,0x245253500202b4,0x21411430a524145d,0xb848a88256b82099,0xe004920000842822,0x84280211490493a8,0x2428aa3211282567,0x8a016124925dba42,0x831948a492753b01,0xf5191a46149280c6,0x51a9416328d14951,0x946baa314264905d,0x12a45129307372a2,0x5221dc58179a8eb8,0xa2516fe081d3a892,0x4924125834975e92,0x5173e124a1485693,0xae60576924820572,0xea2516fe081cf80a,0x14925d7a48201a01,0x210a50a10a808452,0x4124134124e8a2a8,0xc844a0974e281cb8] := by decide +kernel
theorem a20 : Q 160 [0x105514505,0x7ee282282c115906,0xd545141445098228,0x3ea32306d4455455,0x5507d55954d14514,0x9145645d45145645,0x3426a314261320b8,0xbaa83b5245254a0e,0xe6e54c9288771648,0xb5218a28a27fe28b,0xe7040f3d40428428,0x52492fbd21415190,0x910142928c801084,0x210a185290482450,0x49f7040f1c285429,0x24be748506329150,0xa85429d4ec3734ec,0x241f5191a4940632,0x8d4a0b1944c51944,0xba56f142648efd12,0x142124bdf482a404,0x2142101085004229,0x209209a428aa3211,0xa82093de281db841,0x42904d0aa321050a,0x4bdf4a2f5c009429,0xad0c294904902bc,0xf4824f382075e004,0x908525eb84924a50,0x40490490abc75104,0x6a0891454ea85249,0x79e90a0c5e3a4542,0x8944a853a6a8d3b0,0x907d464692506719,0x44a5058ea3628ea2,0x5d4ef8a132482e89] := by decide +kernel
theorem a21 : Q 168 [0x14214292,0x497de90a0a8c8488,0xa14928c80004214,0x30a504820960e080,0x4f8000017fe00342,0x228200840261b980,0x680d03e8000341a8,0x1009068350a0d049,0x256f405275518240,0x50a4ea4855190028,0x524a320042142142,0x1430a52422525091,0x412bfc100970200c,0x4922928100714dca,0x2001c1853000d0a,0x628a28a197c104ef,0x524b25a142142924,0x97de90a0a8c84880,0xa149451900210842,0x1430a52092091411,0x95c104e7033090a2,0x8a1500008514193c,0x5012480084284202,0x10a0084524124ea4,0x28aa3211a8208c8e,0x28058010aee04507,0xa285c0822eb80,0x4057852084411852,0x96145481057ee0a4,0x4104131f820937c1] := by decide +kernel
theorem a22 : Q 176 [0x249315,0xd2627a4eaa2c655a,0x9d4ea50660b05d89,0xd12ea4ea4ec55276,0x2b1944c543689750,0xf1d575c1f8ac476,0x1f8cd5170cd32331,0x9a64519a750ce338,0x6768cc0cd505aaa8,0x2066335466a8cc10,0x555410467e8cd505,0x8233b586eaaa2aa2,0xb0bd51584ea8aa82,0xc511aa0b19aa0b19,0xaa0b155058cc46a8,0x2c52551550582ec4,0xe28be92aaa0b5550,0x5aaaab6ab6ab6abe,0x82d82e4a26a26a2c,0x1f351d6d34935125,0x464bbeb05cd34d35,0x9f4d359d5d342852,0x4981e9048a10a50a,0x210a1852924bd4,0x850546422504104a,0x17040fbc00924025,0x834981e928c84a14,0x84290ad0142ed240,0xb01d452541283c50,0x3e70a1503492603a,0x42831946a2542a14,0x4a761b9a76120fa4,0xc8d24a0ce3a8d4a0,0xb1944c51944baa07,0x14264905d1202400,0x50a4a32004214842,0x93ac614a4820961f,0x1525097fe080538] := by decide +kernel
theorem a23 : Q 184 [0x1206d491,0x496283b9331dd449,0x442b8855daed4862,0x8a28be0a081ea452,0x28a283b9331bd451,0xee442b8855daed4,0x86292c5144f14633,0x8a080ea02948c779,0x18dea28cc1154909,0x228cc5198a28ec51,0x8bea8ce0b233204d,0x2842852492152813,0x914142928c80804,0x11430a504104a1f0,0x40ffc27542924c67,0x48506317d22a14ea,0x85429d26e69d8483,0xe84d76925018ca25,0x282c651b147512e9,0x5bc509923f744a75,0x252a528a9295245a,0x4283251da49315d4,0x623b0bd530a5058a,0x28a5928a9248b485,0x64aa94a5491690a,0xc9552a550a627a8,0xc3f613aa614a582c,0x52548cac1f928b6a,0x15242a42c6724410,0x4542e140aa820514,0x504104116d14116d] := by decide +kernel
theorem a24 : Q 192 [0x91440401c8a664b,0xa80062015c0285dc,0x341e7328a44e28,0xa1abc50507524b24,0x4d27428524921415,0x261220285251464,0x78000411430a7208,0x208d4e0827f80246,0x4fc8c97114647c82,0xc48480a8a02e28a3,0x3145195559199350,0x1d9039084108800,0x21104614a19ac9d,0x485c0fa08bae44aa,0xa8208208209a7c10,0x41608cc0cd0208a0,0x1540000a0534b8a0,0x6534035394c0b21e,0x202bc29030a70800,0x696058ff12390a2e,0xd8d1fb13df000a57,0x2c8719020ec1248,0x1175c8d052aa8208,0x2092c10412582082,0x4b04154514163f8a,0x8a092c5d4145519,0x92282284c1141f51,0x91836a22aa2aaa92,0xaacaa0b14514509,0x8ac8a68a28ac8a68,0x4d46284c26417175] := by decide +kernel
theorem a25 : Q 200 [0x93a14293a85,0x4a3a122028525190,0x1084210a10a0285d,0xa8a4a22928411bdc,0x500ff00285275243,0x3519002852494642,0x10a1084214214050,0xbb4a25250918a4a1,0x46ef1403dc00924,0x50a4a320042148,0x42952c614a482096,0x4f015250996e0807,0x780a10a14924854a,0x32122028524a3200,0x10850c29410412c,0x7c100e70042000cb,0x7001a11141108001,0x30dcc0340681f400,0x9068350200341a8,0x50682492b7a02921,0x3657834049200285,0x24a321015a108421,0x4214050bb8946538,0x48a5149420962e28,0x6f84924994e90a0,0xc652294292753b01,0xf5191a46149280c6,0x51a9416328d8a328,0xd75471d44c81b122,0x8a4a0401c93327d0,0x100ae0142ec20f38,0xa286b714143d492c] := by decide +kernel
theorem a26 : Q 208 [0x36de,0xea55141cd1f0702d,0x17c2357dc0fb81f4,0x908faa0b149051d4,0x83e84de7bd055055,0x5416a84c1041b41b,0x41f41f7d393edbdd,0x4aa2839a1e0e05a0,0xf846afb81f703e92,0x11754162920a3a90,0x7d09bcf7a0aa0aaa,0x82d5098208368368,0x3e83efa34f048818,0x33fc004af068a0,0x8241209048249158,0x241f427230000482,0x50cc0048250a0904,0x9232f409248ce4b3,0xdc9677b39c934164,0xb2492492407e4fb6,0x391924924ba0b249,0x7426e92567db7b99,0xbea8a0e66b83bd05,0x99fb957dc0fb81f4,0x901faa0b1426084f,0x7a0aa0abeaa0b541,0x6083e83e83e83efa,0x34f0120028525190,0x210a16e7421430a,0x504a60598ea4a15e,0x9d0470f04043c050,0x850a4925f7a4282a,0x32122028524a3200,0x10850c294820823,0x8382020e353a9d85,0x41ccc707024bcb3,0xd4ea41241f519182,0x8ea41f5191ef4104,0x1c0e0497b9045070,0xa132597f8360e049,0x6092c12583efa6ff] := by decide +kernel
theorem a27 : Q 216 [0x36035,0x3302d679b6d810a3,0x8de8d4aad9f0666c,0xb83b0212f9846bb0,0x605e7986e0edb63,0xafed95f703b03eec,0x907f6d48b335df6,0x9847b6c08ce28206,0x59bf85176db1d5d,0xb1f85541635208a0,0x8a283ee149600b53,0xf14104155abf8514,0x509f867b8a087980,0x28af30451585e082,0x8a28a74fdb6f46a,0x55141d81f661181a,0x9c0e05a9f369b067,0x78a30a6001e05e7b,0xa283b6c23d847b6,0x3a3c6c3c8f380314,0x1d335fe0ee48bb80,0x36bbd7dc5074cd57,0x6b7b51e0ec5697cc,0xd0f9826ecff6738a,0xbb05e799aef379c5,0xde1456138b9bd9bc,0xb2f51f9cfc141105,0x5c0b5bc614820820,0x82578395428208af,0x307034aa2aaa8208,0x2083e82082a37041,0x7dcd67da9d48a0b,0x57c1cd576a7b51c1,0xd48ad27c0b45f02d,0x7c084bf08d5041c,0xb33f611d208a08a,0x282c509820836836,0xb4fec60da0dad37b,0x1edbdd4aa2839a5e,0xe05a4f8460fb81f,0x703e921275416a92,0xa3a907d09bcf7a0,0xaa0aaa82d5098208,0x3683683e83efa72f] := by decide +kernel
theorem a28 : Q 224 [0x375d0c,0xc0381040a92143cc,0xac473c384fc1d9b,0x9fb0d34d80d4e981,0x6e3cc9b7fb26d7ac,0xb69d76302f3d81a,0x458c3f076db1dff6,0x9bec23040c0e041,0x41045058cc0008a,0xf304108e14aa3319,0x8a0820fa08208208,0x209ddc10425e0836,0x820ea0802e05b8e0,0x1c0ad41053208299,0x408bae06d041580b,0x85141041041b4104,0x1041b410425e0836,0xa4542924dbf48506,0x6a9150a2542a14e9,0xaa34ec241f5191a4,0x9407d8ca25282c65,0x1b147512e9dbc509,0x9212744a8542924d,0xb748506329150a85,0x42914ec3734ec241,0xf5191a49406328d4,0xa0bec6513146512e,0x9d9c5099211f44a8,0x522924daf4850632,0x8d44a2542914ec37,0x34ec241f5191a494,0x63a894a0b1944c1,0x4371944ba56f1426,0x4845d12082a8a282,0xda71411416092c5d,0x41b5514504509822,0x920fa8c8c1b51155,0x15554907d5595416,0x28a292284c5645d4,0x52452456453426a3] := by decide +kernel
theorem a29 : Q 232 [0x13aaa3e924e27,0x485062a7d1a9d4ea,0x753a9d76e70360fa,0x13a4ba494063a894,0xa0b1d448aea14264,0x8cbd124a2fc970f9,0x2e17707ae9cd7039,0x2c924924951d37dd,0xf469e492492efa49,0x2e84c26b87252490,0x49255f751bfe1289,0x49524a1932ed0412,0xcdf00a7842141249,0xbfe124a25190914b,0x4820bd411208304,0x5149307146fbccde,0xf40402b981a628a2,0x8a1e7c1051f495a9,0x3a14292490a0a8c8,0x48a5084937dd0a82,0x440010450c294104,0x11e5c1051702491b,0xde2280a5228a28a0,0x4e28a3a28a91a002,0x8ec0822eb8284028,0xa6f3ac9bbe90b81f,0x41175c91b8380010,0x8822e14e0fc50410,0x410413c7820851c1] := by decide +kernel
theorem a30 : Q 240 [0x50a,0x5034924e37141519,0x8d0a14a069249cc,0xe90a0a8c8448410c,0xbcd2090811f1c10,0x17f0a150349272f8,0xa0c651a894ea853b,0x907d09bcd249d80,0xc751293b058ca260,0xa1b44ba7bf142648,0x5dd1205045050a08,0x19814022bce00182,0x2b95c5833546628b,0x10ae8a28b0514570,0x38a282c5145d4544,0xa003924727c42191,0x4c08af35207228a4,0x51409e5153ea2b1c,0x5042f428aa14ea4c,0xa52b2e4749914149,0x26602ccf49b75249,0x980c651a933058ca,0x359a3fc17946b298,0xf17517550a81a493,0x8fd274506328d44a,0x75429d8483e84de6,0x94063a8949d82c65,0x13050da25d3db8a1,0x3242de8950a81a49,0x38dd274506328d44,0xa75429d8483e84de,0x6924ec063a8982c6,0x513050da25d3d78a,0x13242ce898039039,0x247178a0e81bdcc6,0x6130370070378907,0xd09bce4c0e81bc1b,0x8ee1740dee63a284,0xc901fc7706c367a7] := by decide +kernel
theorem a31 : Q 248 [0x5,0xa81a493a3d21418,0xca3512a150a253b0,0xdcd3b0907d464692,0x754063a8d4a0b194,0x4c51944ba7b71426,0x486bd12a150a493a,0x1d21418ca4542895,0xa853b0dcd3b0907,0xd4646925018ca253,0xaa0b1946c51944ba,0x7af14264869d1300,0x7007248e7f141d37,0x32580384c01c01e2,0x41f5191e0dd34df8,0x1b9303a6e63b85d3,0x7319c1b8284c920b,0xc77738361b3d3800,0xe7706844120d14,0x100006d209a69be0,0x940fa00341a0904a,0x41a0d048250a293,0xaa8c1a9d04a4ea48,0x50546528524e6f48,0x22524a6059be9048,0x40917e080cf849d4,0xb549215281308d09,0x40d249464049e610,0x15e6f351462b8484,0x9c3e280cb80a14b,0x549214151908d094,0xd24a32024214a9f,0xe302f34920940549,0x42bd3c09c2e080c7,0x850ac1a4938dc1d2,0x551350ac1b9bf069,0x24e6707495c9ee47,0x51342b4f382bccd7,0x79bcd271fcd189ea,0x2701717a3e7b89dc,0x1e0949c86e187513] := by decide +kernel
theorem a32 : Q 256 [0xa,0x150a493afd21418c,0xa4542a150a749b9a,0x761b9a76120fa8c8,0xd24a031946a50362,0xc64375344c51944b,0xa7e714264877d13a,0x9d4ec2820e75b838,0x125e59ea7520920f,0xa8c8c147220fa8c8,0xf7a0820e07024bdc,0x83e8a0e14264905f,0x6c1c092c1f41258,0x3efa7df49d493a12,0x4152924142a3abc2,0x493a9d4ca4a0254f,0xf42001a0823ebe01,0xd7084280493abc24,0x932a02a32122924c,0xe01209048a089041,0x50a85249d4e90a0c,0x6522a144a85429d8,0x6e69d8483ea32349,0x280c651293b058ca,0x360b1944ba56f142,0x64873d1212492743,0xa012c1a49274fa8c,0x809284605e69249d,0x1e844a4a11f3e605,0xcfe139dc101c7014,0x21429249d0e93a85,0x546424428428524,0x93a7d24282a32122,0x1008428614a08208,0xf8e080df850a8524,0x9d2e9d42831948a8,0x53aa150a761b9a76,0x120fa8bcd24a0319,0x44a5058ca3628ca2,0x5d3df8a132436e89] := by decide +kernel
theorem a33 : Q 264 [0x64753b0a0839,0xdce0e075cb3c4ef6,0x9918a6824828ea41,0xf5191ef45f70381c,0xfa4905f72082082,0x2ea284c104125824,0xb04960fbea09d274,0x852740093a00492,0x8424edf49dae9201,0x28188124920903e1,0x2752742482a52093,0xb7d292851494049e,0x68021e6820902e08,0x107848048241276b,0xa525093b3d4ca4a9,0x567d279a00879a41,0x528240782040e142,0xa06924ecf4850632,0x8d44a8542894ec37,0x34ec241f5191a493,0xb018ea35282c6513,0x58ca25d2b78a132,0x43fe8901422a8c80,0x14292763a8c80108,0x50c29493afd04a60,0x5d6e122823ff8203,0xee02842852492fbd,0x21415190910a10a1,0x4924ec7485054642,0x44008428428614a1,0x1494208fee080f78,0x50a85249d8e90a0c,0x6522a150a853b0dc,0xd3b0dcd3b0907d45,0xe6925018ca35281b,0x16321ba9a3628ca2,0x5d3f78a13243ce89] := by decide +kernel
theorem a34 : Q 272 [0x2482094,0x292481797a4142a3,0xc7c24856a4003410,0x4a4fc087e1249249,0xaf2748421421049,0xe3e00a02012754c2,0x9010412282341044,0x3081081081088400,0x84014a46100001,0x2000499010845093,0xa14293a924ef7485,0x546424522428527,0x5249e1e90cc66a3c,0x1c2442559f01015a,0x285dc5250820908,0xe2811784ea853a92,0x78ba433563c1d22a,0x14ebb59f50a853a4,0x8ad3b091982d76bb,0x49281b19c6437534,0x4a50671946c51d44,0xba83f1982c9113a2,0x5049277ba0828524,0x9e1ea3bfc2559f40,0x5680abb5dc525094,0x73b9c2450483714,0x87c009249e0e93b,0xfc24950228c8493b,0xbd28283a849b411a,0x8225519a754293bd,0xd3a9219ab1dde915,0xa85429d26b3e9d2,0x4569d848cc164aed,0x24a0ce328d4a06c6,0x7190dd4d13147512,0xea0bc660b2442e89] := by decide +kernel
theorem a35 : Q 280 [0x1429265284,0x50524ca757a65405,0xa9e918532994a031,0x26533391758cf299,0x8a26451597b3b32b,0x32eb6bbfe565c8ed,0xff6f7b71da8ef57a,0x57e0d96592ec87e5,0x9e75e597a3eba884,0x108108000021005,0x2918400004800126,0x40908845093d7d24,0x932850528524f574,0x10093aa614a08245,0x4f3f0414ea85265,0x29597a7a4c8a0a49,0x265405a7e918524a,0x31946a428b14651,0xacd1fc5d45d5429d,0x4994a565e8e94228,0x29249950169ba79f,0xba925018ca35282c,0x651acd1fc542ea2e,0xa6bcfcd44d45e6e6,0xa3ada4a26926a8cd,0x76db19a69a6b24b3,0x4d675d4d4ea85249,0xe5e90a0c793a4542,0x8950a853a6a8d3b0,0x907d464692506719,0x44a5058ca3628ea2,0x5d52b8a132482e89] := by decide +kernel
theorem a36 : Q 288 [0x249241285085,0x2108084282a09492,0x15281308d8a32104,0x129bd500b0a0ee49,0x1f1f146625221dcc,0xa5da90c51451453,0x3c50262822fa1455,0xa852497de90a0c6,0x522a150a85428270,0xa8d04e120fa8c8d2,0x4a031946a428b194,0x6c51941309a97c50,0x984c8aeb54007248,0xf87084312910ee60,0x52ed4a8fc5145140,0x9c5153e28227a145,0x50aa8fa493dfd214,0x18ca353aa150a753,0xb0dcd330360fa8c8,0xd24a031d46a5058c,0xa24551944ba56f14,0x264911d120002100,0x528d8408617bb810,0xc2f6f02102946b2a,0x300001200049d010,0x8450a14932942aa4,0xa54932a0ad5f48c2,0x925193eac9476928,0xac4cc5132aaa9249,0x3932a17abe0d32a,0x54ca941d75a92954,0xcd5754c294d2548c,0x52548caf3706d06d] := by decide +kernel
theorem a37 : Q 296 [0x20fc70fa701f,0x7e00bb0b90be2a4a,0x80410504fb700500,0x2857056036990ac,0x6a524b02faf8a903,0x52fa7c0e06d80614,0xe1000e020ed909fb,0x14bf400350442191,0xed4887732a976a4,0x3a663ba8a2914547,0xc2df8243a5225077,0x260e490505478fc5,0x10ee6c976a431451,0x4543c51efe0823fa,0x414007208843144,0x3b91d710ee6056bf,0xd48648a4c2cdca8b,0xd79a4514ff050477,0x50771d7248283b98,0xf9f82b83b8e4f1d8,0xae3af0ac16b7aed7,0x71f2f83c1c981cc6,0xf8ce9a6e62e7d52e,0xa77d1f0e296dc91e,0x46f802714549d492,0x4ea1415194a1493e,0x5d20910804a06a61,0x4a0820917e082338] := by decide +kernel
theorem a38 : Q 304 [0x9009,0xa10a14814a4a15,0x20285252500210a1,0xd0412cff012f8,0xb8781450a800082a,0x4478a28030380051,0xc0822eb80042208c,0x2980078531fae28b,0x10208288704129f8,0x2083682ad0502360,0x7029d052053a85c0,0xfa08ba8cc660022b,0x95c1170a46633041,0x4104143f820893c,0x10014337ebaaa8a8,0x1208440cc1200cc1,0x23303304a490a0aa,0x284d546c54660b54,0x66aaaa8cc6687754,0x660b540041828200,0x283450084600182,0x1183355514516214,0x5150de28a0b14517,0x51512a150a492fbd,0x21418ca4542a150a,0x853b0dcd3b0907d4,0x646925018ca35214,0x58ca3628ca25d433,0x8a1324a6e8904145,0xf8efb71417d78a08,0xb67f045641b46633,0x141142608a0fa8c8,0xc1b51146628cc660,0xfa33646668a28a28,0xac8ba8a28ac8a484,0xdf9e284c26417175] := by decide +kernel
theorem a39 : Q 312 [0x124a04e9280fa,0x7292a08250a4903,0x947ab85484960d48,0x682091ff80a3c2,0x763a50174a01e81d,0x1eaef8f7a7a803a8,0x52481d1ffea950a7,0x6ba737e0f06abef3,0x79aef4d7dd29a4a,0xa95f14a57a5b3aab,0xd1ee0951c92e2875,0x68090014293e9d46,0x4210842149fee842,0x80a1769048a501cf,0xef5250a26824778a,0x4fe124856142902,0x947f385480900142,0x9292808428428021,0x771445841239c102,0x7700200285251900,0x210a4214abee30a5,0x24104b4f80a9284f,0xdf0409bc28542924,0xbef48506329150a8,0x542a14ec3734ec24,0x1f5191a49406328d,0x4a0b1946c51944ba,0xb4714264899d1200,0x60001fbe0d088068,0xa08003001b48269a,0x6f84e83e800d0680,0x8106834042834124,0x95bc52755182504a,0x14929521418ca452,0x4a14ca6603ea4614,0x9280c651a9416328,0xd8a328d65462ea89] := by decide +kernel
theorem a40 : Q 320 [0x1240050a49464008,0x4290852758c29492,0x825bbc054942837,0x82056e0284285205,0x29285480a1481525,0x28549400842840,0x34104b6fc055e00,0x2888338381070368,0xa381408bae0010,0x88230a6001e14c82,0xf8a2c40820a45c10,0x4aae0820da0ab721,0x58d4a496060af152,0x60740353b036c03,0xa70800701076c90,0xfd8a9f941dc91495,0x49839b9533e3d451,0xee6c0aed48628a2,0x8abf8a413c104a74,0x829950a52a52839,0x285fff8349207497,0x97a7aa5252a99afe,0xa98529a4a918a4a9,0x19608e0da0da9429,0x248181fa41420a92,0xa0a151f3e0048568,0x40034104ab7c093e,0x24128546420842a,0x40bb4940dd29340b,0xc2a5041241f014b8] := by decide +kernel
theorem a41 : Q 328 [0x4,0x9d4928ca50849048,0x849dbe0250350515,0x3f8a4a1041257cab,0xe05de128524a5485,0x632914932a14ca8,0xfa9185265280c65,0x1a933058ca359a3f,0xc51946b2a3175175,0x49d4924a32922124,0x1221210a10a50353,0xa5241280a92848a,0x92ae08173801001,0x42a3200421421421,0x430a5241280a9284,0x8a0929e0816f84b0,0xae0a8c809401d24e,0xc751908210a933cd,0x250a74a4d09f0a94,0x104947c05ae1284b,0xa4a11e81ca4a9615,0xd24152828547b380,0x12c1a1000d04124f,0xf0167801240050a4,0x9464210842142dce,0x84280a1769048a50,0x1d0875250a268249,0xb8a058e1215850a5,0x7f40a520ee15202,0x852833a928014294,0x9404214214010bb8,0xa22c20925e0815f8] := by decide +kernel
theorem a42 : Q 336 [0x800e491f1e1086,0x25221dcc0a5da90c,0x51451409c5153f14,0x74504af428aa150a,0x4ca52b2f4f4a1141,0x4924ca80907d230a,0x49406328d4a0b194,0x6b347f8a328d6546,0x2ea2eaa150a4cca9,0x3fdd219befe3293b,0xdcd42a150a761b9,0xa86123305a3238c8,0xed2752760ce329d4,0xa0ce28a225d4bf8c,0xc94a150a4bef4920,0x746522a150a85429,0xd86e69d84e0dd34d,0xf4929a328d4a68ca,0x3628ca25d4bb83e9,0x22f744ea753b0a08,0x39fde0e049796789,0xded32314d051051d,0x483ea323de8b81c0,0xe07d2617fb904104,0x1175175041049609,0x2c12583efa96fb87,0x8428a150001054b3,0x8a2841429242a0a1,0x4928c84214281149,0x4208285b8a128524,0x9fce90a0c6522942,0x9209a80fa918524a,0x31946a5058ca362,0x8ca24270af142689] := by decide +kernel
theorem a43 : Q 344 [0x4942a,0x9feed3fd281ba4a8,0xb2501bddd1a9d50a,0x494163aa950a253b,0xdcd3b0954266a8d,0x28ac9513149512ea,0x71d5099232744a4b,0xef50a85da7fa4903,0xa4a037b7aa542a14,0x929a4aa950a853b0,0xdcd3b09c1ba69be9,0x4d2548c52544ba9b,0xf07d2463e89db53a,0x95450740bc1c0db8,0x47bdd4fb23570381,0xc0fa4905f08d5058,0xa8828ea41f5191ef,0x4154155505aba820,0x83683683683efa9b,0x7492750a0a8f5f4a,0x149405d20910804a,0x6a614ac820824d7,0x82062e13aa149d4a,0x4e90a0c7afa4542,0x9d50a853a6a8d3b0,0x907d457693a9407d,0x8ca25282c651b147,0x512ea69c5099230f,0x44a4ea4850546528,0x52500f4824420128,0x1a98528241048bf0,0x40c1c2854292501f,0x49d1418ca45429d5,0xa853b0dcd3b0907,0xd45e6925018ca252,0x760b1946c1632897,0x4ade284c917fa245,0x822a141000141a,0x280423012084602a,0xaa2c428b10a28a98,0x7145058a28ba8a89] := by decide +kernel
theorem a44 : Q 352 [0xd00a400340052141,0xd80a21296e539afb,0xc572a4e535da4300,0x1000a440000a645a,0x2da39a15a8da86ba,0x35832b4924a1ae90,0xa0c65229250a7540,0x6d46324a49406328,0xd4a06c58ca3628ca,0x3450992417468000,0x1484a0ec04822,0xda39a867a5da8da3,0x5e21a49250cf4850,0x632914924ec2a00c,0x1f5230a49406328d,0x4a0b1946c1498ca2,0x5d2b78ac92894924,0xa54a114186324a49,0x265406d8ea4524a0,0x31946a5058cf3534,0x68aa328d17514d00,0x29024000a42991,0x6916d1cd0ad46d43,0x1d1ac121a49250c7,0x4850632914924ea7,0x603ea3192524a031,0x946a5058ca362cd4,0x651ae8a132482e8d] := by decide +kernel
theorem a45 : Q 360 [0x6996,0x996981064d2025b0,0x4e60c4c55d8348f0,0x6f60d23c03400000,0x14022aafaaafa6da,0x79ab03a358243000,0x1480290a41d80,0x40916d1cd523d3c,0xd24d1ac121820aa2,0xea28368a08a0da88,0xba92a8a2822ea08a,0xda2ba0da2aa2aaa,0x82ab2a82c5145175,0x159d6a629a28a2b2,0x29a2eba8a6800014,0x80a00025116116d1,0xcd0ad439d46d1af1,0xd2492873a428319,0x48a50a49d501f518,0xc929251d06328d4a,0xb1946c519468a13,0x2482e8d000000005,0x2140122da39a86fa,0x75a8da35e21a4925,0xdf4850632914942,0x93b0a80fa918524a,0x31946a4ec16328d,0x8a328974ade2ea89] := by decide +kernel
theorem a46 : Q 368 [0x94292510f,0x48506329150a493b,0xa80fa9185249d80,0xc651a9416328d8a3,0x28974ade284d1200,0xa40005200001d0f7,0x520521688b0916,0xd1cd0ad441d46d5a,0x3c521a49d49441d2,0x5458c80ee69149d8,0x524ea760cc164c3b,0xe324a49d5036ac64,0x368d4a2b190dd4d1,0xb14651aeaa13261f,0xe8dca6ca6cb60643,0xdd4052067609cc1c,0xd8abb06ace0d59c1,0xbfbec0ed4125e074,0x3dc1c092f024bc09,0x2f0bb907722ea283,0x8111e0419daac26f,0xb05c3bc26db09fac,0x277f749049204282,0x16e16e0ae32e26c5,0x21c6da48249040a0,0xa08842dc39c15ca4,0x7c898a43948fc2ed,0xa6d818096c12d829,0xb15760b2c1bd82db] := by decide +kernel
theorem a47 : Q 376 [0x4924924,0xa49493b87391279,0x9b8bb06372f7b6ca,0x8a0e8938381b708d,0x5f703ee07dc0fb84,0x6a8a0e07d09ec1bf,0x41541541f5509820,0x83683683efa34f00,0x521283b012,0x2da39a88fab73a49,0xa35e21a492511f48,0x506329150a50a4ea,0x80fa9185275d4a03,0x1946a5058ca3628c,0xa35d518a132622e8,0x9492d22491696912,0x520ee22d49144b32,0xdacf61ecc715acd2,0x7690d666bd30a4b9,0xb08f6d36d203819d,0x833b05f62aec16d8,0x3eb06f7b20517303,0x903365b02a033033,0xb04e60e6c55d8356,0x70744e0dec0000a4,0x290a001045b473,0x510f54b51b46bc43] := by decide +kernel
theorem a48 : Q 384 [0xa2fe920,0x74512f4928bb83a2,0x8b78315f40c51f40,0x626f3b9dcece79bc,0xdb35de7567c5e6f3,0x724828394897c920,0xa0e522df3480c9a7,0x7a779f79e62e2f7a,0xf3ee49050748b38b,0xccdcc175074c2e17,0x9db99daafd7dfaf3,0x5e2fdf5fafb9241,0x41d22bfa73b982ea,0x2e985c2f3b733b55,0xfafbf5e60bc5fbeb,0xf5f7248283a455f4,0xe45e60ba83a6170b,0xcedcced57ebefd79,0x82f17ebefd7dc53c,0x51750450751418a3,0x8a0ea2eaa8baaa28,0xa28ba8a2ea28ba8a,0x2eb3b55bedf60b6d,0x82e27e0bf582f52f,0x248283a44df4e45e,0x66e60ba83a6176e6,0x76abf5f7ebcc178b,0xf7d7ebee49050748,0x97e9c8bccdcc1750,0x74c2e1799daafd7d,0xfaf305e2fdf5fafb] := by decide +kernel
theorem a49 : Q 392 [0x8a28,0xb28a41da922d34ef,0x1cf559f66c179ec5,0xebdc9203b41de808,0x8e611cc238283a0e,0xf7330381dad55daf,0xbf5e60bc6bdb8dfb,0x723f228a0ee45141,0xdc8815203341de9d,0xe39ecde798b8bdc0,0x7d9b92407683bc23,0x8088e611cc238283,0xa6e660703b5aabb5,0xf7ebcc178bb7d76e,0xebe48a49241633f9,0x48cbe914f932af3e,0xf463f3ce9df8bdeb,0xcfb920bccd2480a9,0x1779203269de9de7,0xde66f8b8bdebcfb8,0xc3c045d660702083,0xb020820e04116762,0xcedf6fb15e62b6c5,0xf58afb924141d24d,0x2440c5019269de9d,0xe7de798b8bdebcfb] := by decide +kernel
theorem a50 : Q 400 [0x1,0x248283a479f4e45e,0x66e60ba83a6170bc,0xedcced57ebefd798,0x2f17efafd7de1760,0x629f956fb8efaedb,0x71b7f5def4166044,0x7b4d1bfdb6076075,0xc0cd1c7076da020c,0xec19d82fb15760b6,0xc1f5837bd85c0eb8,0x1d1d70703ae075c0,0xeb85079070ba8208,0x20820837ef55e27f,0x13e0b5d82f1ae0bc,0x6f82ef71cf041901,0x8df820c80c71c106,0x20418a3c0459d8a7,0x3cde6c55d8b1b163,0x5e2def61703a37e0,0xeb81c092f024bc09,0x2f0b85dc8ba82082,0x820833b5584df60,0xb5d84f54e136d84e,0xf71b7555155058aa,0x8b1af54556d269ee,0x2eaa82c66a82c66a,0x82c519c69c951aa2,0xfa4aa2aa0b05c4fc,0x55426eaaaaaaaa0b,0x5aaaab682df6a84,0xd5b5505c8b390192,0x4ca4936d1bed1be6,0xdeddf82f3dbdfd7b] := by decide +kernel
theorem a51 : Q 408 [0x1,0xa0b30223db6db604,0x19a6d0106760cec1,0x7d8abb05b60fac1b,0xded34da68a606030,0x19a6067609cc1cd8,0xabb06ace0d59c1bd,0xe82cdb6db020cda0,0x20cec19d82fb1576,0xb6c1f5837b43b49,0x6912490ef48a0ed0,0x32457d4c239d88ce,0x623cdb4bd77567c5,0x88ef7a0b36db6d36,0x80833b06760bec55,0xd82db05f60ded0ed,0x25a44876921de25c,0x8b0ed41da0648aba,0x98473b119cc479b6,0x8faeeacf8b11def4,0x166db6da6d010676,0xcec17d8abb05b60,0xfac1bda1da4b4892,0x4877a4587681923c,0xea611cec467311e6,0xda1ebbab3e2c477b] := by decide +kernel
theorem a52 : Q 416 [0x24921,0xda487690294d1171,0x49dc39ccdc79c907,0x8b1b97bd36996cb0,0xef03203a2067609c,0xc1cd8abb07160c81,0xc1bdc5018ffa9077,0x249a4916d567d3bc,0x73d9b0577a37af69,0x24949117149dc39c,0xcdc5dc8fb838b97b,0x43b4961da83b4876,0x90ed69161da83b40,0xe91775308ce623c6,0x788effed77afbe01,0xf00e23bde9b4db2c,0x3bc0cc0e8819d833,0xb07362aec1c5831e,0xf06f6a440a924934,0x8b6ab3e9de39ecd8,0x2bbd1bd7bd059b6d,0xb4da020cec19d82f,0xb15760b6c1f5837b] := by decide +kernel
theorem a53 : Q 424 [0xdada76b45041c2,0x307036ca2db81b75,0xa0db81b758ef820e,0x631f81b748dc114,0x1145058b64704106,0xdb5f60da0da0dbb6,0xd4da2820e8fb8381,0x20fa22fb81f703ee,0x7d2546a820e07dc,0xdb28228228a1326,0x479660820dbed8c1,0xb41b41b64901dae8,0x3bd0111c11e11cc2,0x38283a6e66075c0e,0xd6aaed7dfabb05c8,0xbedf5db7b9240768,0x3bd046088e611cc2,0x38283a6e660703b0,0x8ed55dafbf5e60bc,0x5dbebb6bfe082282,0x2824bb45063de282,0x2d91c9141608a0b0,0x4505822c89c990f8,0x223541608a0aa0b1,0x55f41058a282c514,0x16282c1628a2da0b,0x7d8b68b68b6e9b69,0xa6d8598111edb691,0x8705560bec1a77b6,0x3d760b6c1f5837bd,0xb5db6c2edb6c0837,0xef06fde0e27c5a9f,0x838d7071be0ded21,0xda43b4877a45876a,0xed25a451cf922fe,0xa611aac479b11c85,0xdb0ebbab3e2c477b] := by decide +kernel
theorem a54 : Q 432 [0x208381c08441,0x4220820d1950402,0xea08208208aab16,0xb5e335d8b5bf16b8,0xe29ac5ad7dc5f600,0x10622d9ce26bb8dc,0x91cd713c1f8a3392,0x38cd5042208cd323,0x319a64519a750cc6,0x60b040cd505aaa8a,0x951982c663319aa3,0x3046768aaaa08cc1,0x19fa0ab68215d000,0x4b65b4dbcdb6cb4d,0xa6e411c914924500,0x8e033405498b78e7,0xa279e748f49e89e8,0x9e9b6c2e985576db,0x9d8155829b05e633,0xc582cb05360c8fe6,0xdb4d059b6db6d233,0xe0aac1a7782fb6cf,0xaec16d83eb06f690,0xed24877a4487692d,0x22c3b5076819232e,0xa611aac47a9f11e6,0xdb2ebbab3e2c477b] := by decide +kernel
theorem a55 : Q 440 [0x41d551,0x4506d141141b5117,0x566d0e28a08ba822,0x8368ac8368aa8aaa,0xa0aacab64f145145,0xd45675a98a68a28a,0xc8a68baea29a28a0,0x8208a08a054c8a2a,0x645153285564bf92,0x233198a810451451,0x4514514116d04514,0x1045164ae08b6e00,0x83b0c08441000076,0x11e07030115562fe,0xdbae2b15b62b2c53,0x58a4392990460ed3,0x41dc80ed341ddc5f,0x611cd07781066d6a,0xaed927b73c5748f4,0x9da6bb487b5bb0a0,0x838460e06d945b70,0x36eb41b7036ea330,0x41c0c8ff036e91b8,0x228228a0b1426082,0xdb6bec1b41b41b4,0xd00a40034000,0x8c283b01445a1296,0xe539b6fc572a4e53,0x5da4300003402908,0x8034b00148507602,0x884a5b94e6db715c,0xa9394d7690c0000d,0x118006800a4283,0xb0145917296e539b,0x6bc572a4e535da43] := by decide +kernel
theorem a56 : Q 448 [0x12492,0x1415190914928c84,0x9608248250152509,0x14010cef492481d2,0x554a528f49207496,0x50f27f54a4a4eea6,0x11d32d9529a4a918,0xa4a9105b4f26f673,0x8924a1c042180a82,0x28a28a28138a2144,0x99c5054292652959,0x93fa508a48292499,0x501b6329149280c6,0x51a9416328d668ff,0x14651a2ea0da9249,0x49dd274506328d49,0x280fa138e92924ec,0x63a8d49d82c6513,0x50dc6512284c901,0xf8000126f00499c1,0xa28200009009241b,0x51000048252a0024,0x1285048250270041,0xd860000760720455,0x58bfb6f38ac56d8a,0xcb14d6290c0a40a4,0x34000034005214,0x1d80a212aae5c0fb,0x77c572a4e535da43] := by decide +kernel
theorem a57 : Q 456 [0x241,0x28104257be1ce0ae,0x46e1ac121c94f8a4,0x1a0148006800,0x118507602884b5ef,0x94e6df715cb4e794,0xd7690d2092084732,0x42210b70e7057237,0x226090e49de28a45,0x253f34a5d4d20962,0x8a2881051f492492,0x14151949294fa150,0x48ac104104010517,0x12494b81000d4054,0x5145145027144282,0x92293a9249d4282a,0x32924a51e904b049,0x41004119d249215,0x2813091492519090,0x2108a4a104050cf7] := by decide +kernel
theorem a58 : Q 464 [0x1241248251,0x25024500966e824e,0xa492650a0a8c848a,0x492957a412292982,0x4100917e8249242a,0x51d0914924120281,0x1040270fa092490a,0xa8c848a490490c0,0x248250152509109c,0x2e8249240e92aa52,0x957a4903a4aa9494,0xb0a9a24ea98529a4,0xa918939de54ee0f9,0x2ab41050a08a0180,0x8220cc5545885745,0x1621457038a28b19,0x151292494a9d2141,0x8ea35249328b80fa,0x897524a031d44a50,0x58ea245754751292,0x48250208439ca9bc,0xc1c8dc358243928f] := by decide +kernel
theorem a59 : Q 472 [0x29d0,0x96380053a00a44d,0xd45917296e539b8f,0xc572a4e589da4300,0xd000380004afc409,0x16d52fd40d24d32d,0x26c1218006804afc,0x29d005225e052a,0x2c8b94b729cdc6e2,0xb95272c4ed21a4ca,0x481c924a56ea250b,0x7297f20712719609,0xe26d24b4891694a,0xdd2d2245a52479e4,0x8916b32dacce6e2f,0x15acd27690d67134,0x9949295284506320,0x34924ca80db1948a,0x49406328d4a0b19e,0x6a68d8a328d17546,0x8000000080012473,0x553752af55f751b4,0x6bd9a7041d802150,0x45045050ae805107,0x6590cc140ba10041] := by decide +kernel
theorem a60 : Q 480 [0xd,0x4bbc0345040340,0x4aea0006a64500d4,0x2a159af3aadd15bb,0x5bf76b8eed6bc164,0x300096f800012e70,0x20c51c201688b4,0x8b68e6856a36a5ae,0xa26290c0025be0d0,0x1a2820006a57500,0x350a01a99150ac9,0x6d56e8addb53badb,0x75360b21a49d494b,0x5d2755163203b9a3,0x5275d4a0cc160b89,0xfc7494927606d58e,0x86d2762b190dd4d1,0x3150dc6512a84c99,0x67a340a40000002c,0x12aafaaafa6da79a,0xb03ab4fda7c86000,0x1403048b68e6a,0x91e9e6926a271321,0x8148000000000510,0x48b68e6ad4ea9fe9,0x2693788601a00070,0x96388122daa5f,0xa81a49a65a4d8243] := by decide +kernel
theorem a61 : Q 488 [0xa40,0x9838d022000257fa,0xa45dc0963a8b4a,0xdebde73af7d4ddcd,0xf83a73d39e95f4af,0xa5790c034000e000,0x12ff10048b6a97ea,0x6926996936090c5,0x229000148a74025f,0xe06802916f029516,0x45ca5b94e6e6715c,0xa939627690c03400,0xe00012bf80245b5,0x4bf5034934cb49b0,0x486001a012bf0340,0x148b3814a8b22e52,0xdca7372f8ae549cb,0x13b487869a606e00,0x19b91419b6c0aac1,0x97b82e5719a4c165,0x829b0486082a8a28,0x368a0ea2836a22ea,0x4aa3314114191f8a,0xe8368aa8aaeaa82a,0xb2a82c5175145d45,0x675a98a68a2ea2b2,0x2ea2eba8001a0012,0xdf001c00068004b9,0xc01410084122da2d,0xa15a6da65a4d8a43] := by decide +kernel
theorem a62 : Q 496 [0x148d00a4003400,0x52141d80a21296e5,0x39ba1c572a4e5c3f,0xda43492d22491696,0x912520ee22d49144,0x5a5996d667373f8a,0xd6693b486b3cdfa4,0xcb29252a4c8a0c64,0x6924cc07d8e80d2,0x49980c64d51a3526,0x60b19e6a68d82f31,0x9468ba9aa346800e,0x13071008122da,0xa5fa81a987a65a4d,0x824300d000000210,0x4abcea97ea06ab7e,0xab8eab5f5af21808,0x8000000100002c91,0x6d673d40d56fd571,0xd26c19580231a000,0x1048b68b68e6b0,0x6926a27886000231,0xa000000688245b45,0xb45b583493513c43] := by decide +kernel
theorem a63 : Q 504 [0x29000d6c0290,0xd0014850760288,0x4bbf794e6ebf15cb,0x1b94d76cad24b5b2,0x2491696912520ee2,0x2d49144b32dacce6,0xeb715acef9f6cad6,0x77b000029d00a400,0x340052141d80a2d2,0x96e539ba9c572a4e,0x5debda4300000002,0x902000098ba0a645,0xa39aa9bac1aa73ac,0xffaa578243148a40,0x52340290052340,0x52141d80a21296e,0x539ba7c572a4e5d2,0xbda43000148d00a4,0x148d00148507602,0x884a5b94e6e9715c,0xa939778f690c0340,0x2201c000262e00,0x8116d52fd40d24d3,0x2d5a3c12180001a0,0x1317000d00148507,0x6290a21296e539ba,0x3c572a4e5b47da43] := by decide +kernel
theorem a64 : Q 512 [0x6804,0xcbc00340052141d8,0x14a8b4a5b94e6ecf,0x15ca939701f690d2,0x4924b0955f955f82,0xb960786b14871b69,0x4904b20a20842dc,0x39c15c49c358a439,0x48f00d004c7c0148,0x1c800e084555f,0x555f4db559f56074,0x6b04860d00013270,0x1c0034267000d0b,0x7202050af3aaddad,0xfbb59f76b8ee9ac2,0x75af004c7c003908,0x411557d1cd46d567,0xd697d1ac12183400,0x4c7c007000d099c,0x342dc808142abe,0xab75b6ed67ddb03b,0xa6b09da7c0a40035,0xb00a400340052141,0xd80a212d7be539bb,0x1c572d39e535db2b] := by decide +kernel
theorem a65 : Q 520 [0x428a99485481575c,0x9114115021104102,0xaa28145145045b45,0x45045b4150a6542,0x9950a9599a3a8542,0x2920a292499501b6,0x329149280c652294,0x16328d66f4f14651,0xa2ea2eb0c30c30dc,0xe101a34f71db30c3,0xc2034476cc3080c,0xd1dbb33f01c23b85,0xd34944d44d4666e6,0xa3ada6926a24cb3c,0x977db19a69a6b20b,0x34d67574d4994a59,0x529525458c80d3a9,0x24ca8282e3291499,0x4998ac67946a5158,0xcf35346c51946aa0,0xb35468d00d000148,0x40655e755e755,0xbf4edf55c746bad7,0xd6bc0000000132f0,0xa000608e6aa6ea9c,0xe9daea9ce8d74afc,0xd380680004403800,0x4cbc01022daa5fa,0x81a49a65ac078243] := by decide +kernel
theorem a66 : Q 528 [0x604100cd7c1c08,0x20822edfc589be9d,0xd62a4c59ab8a6b17,0x22e00a40a40380a4,0x5200070132712ef0,0xb475c048b05096bc,0xf29cde2e2b9716f2,0x9af3be4300821100,0x1001c08c0e04116b,0x5e2d53d5758b5bf1,0x6b8e29ac5ad78a45,0x2052290003801480,0x1c07225ce168e38,0x9160a129ce5af7b,0xc3c572d39e535d2b,0xc863220838100104,0x2200206070208b54,0xf16b5e33758b5bf1,0x6b8e29ac5ad78029,0x2900e029148001c,0x4c7c4b7c2d1bf01,0x22c14252dca7377b,0x8ae58dca6b8990d2,0x4b489245a5a4490e,0xf488b5916a291673,0xb599cddce2b5990e,0xdcd7accd69295242,0x8325e669ea94a552,0xa485064bccd1d529,0x697e152d75248f1a,0xf9280d28b3164ab3,0x8a4a9116d4666e91] := by decide +kernel
theorem a67 : Q 536 [0x3614107,0x38460dbad1ff6b4,0x5041c0e11da0dba8,0xa0836e0708c1b708,0xc1145c2ca2c4c104,0x1941441b6dd6dbb0,0xa0838460e0708c53,0x41098369aa3c8836,0x9aa3c8836ea2820e,0x6dc0e91b8228228,0xb8104106d0410415,0x45141141b7917574,0x506d54517504506d,0x14360da2822aaa82,0xaf2a82c557514517,0x9159145175d45175,0x41545141b45045d,0x5d06d355145045d4,0x1141b45066fe2aa2,0xaaaaa0b155145175,0x1451751451454a14,0x929b3a42831948a4,0x9275407d46323b49,0x280c651a9416328d,0x8a328914264905d1,0xa309afed13754f9b,0xbbefd26cb35dbdd0,0xa921521550582282,0x2cd5c582aa28a082,0x8a28a28a08b6820,0x8228b36f04000014,0x840001283b45b473,0x42b536751b46bc43] := by decide +kernel
theorem a68 : Q 544 [0xa40000a40001,0xc040c1da45b4,0x7342b538f51b46bd,0x6f90c0000a400001,0x485000922da39a9c,0x3aafba8da35e21a8,0x52494e1d28450632,0x914a1493b0a8483e,0xa46149280c651a94,0x16328d8a328974ad,0xe2ea894a16524a54,0xca1418c80d229250,0xa650ee03ec640692,0x5018c9aa346a5058,0xcf35346c51946b22,0xea6a8d1a0a20aa28,0xa0da28228368ba82,0x88cc662822cbdc11,0x4060da0da88aa8aa,0xaa08acaa0bd68fe2,0x8a28ba8ac8a68a28,0xac8a6eaa3175d452,0x60070300384c0e03,0x44296c539bf5c562,0xd23c58d8a6b14860,0x82a8a28368a08a0d,0xac8ba92a8a2822ea,0x8a0da2ba0daaaa2,0xaaa82ab2a82c5145,0x175175d6a628a2b2,0x29a2ebada1c11451,0x45141155058a2aa0,0x8228aa8228281150,0xa2d93c542ca10145] := by decide +kernel
theorem a69 : Q 552 [0x1481a0148148,0x1a08c00230a0ec05,0x11684a5b94b70271,0x5cb3cf94d7690c00,0xa74029000a7400,0x52141d80a2d296e5,0x39c07c572a4e5a63,0xda43148148d04629,0x52068009838507,0x60288b425af7cb53,0x780be0e59e3ca6bb,0x486290291a0a4000,0x53a0025fe141d80a,0x2d29ce5a9bc03f07,0x2d39e5c47da43000,0x3000221283b004e,0xfc04a0ed1cd579d4,0x1d4edd46d1af4ac,0x148004d7c0a4,0x14840c1d800608b,0x68b6a75e9fee9268,0xd71321a49691248b,0x4b48921de9116b28,0xa459e4fd67b1f7f7,0x8ad6643b526b335a,0x4922d214192f33a7,0x4a549172a4283357,0x92f2a54a55018f7c,0x89aa52960b2559c5,0x25488b39f4672e91] := by decide +kernel
theorem a70 : Q 560 [0xa428,0x245b47353ff4eb5,0x1b46bc439fb820e0,0x41c303b02811691e,0x2ec5e0ceeb163629,0xac5218b3ef801c0c,0xe130380d10a5b1,0x4e705f758b48f163,0x629ac521e25e1419,0xf783ad0708ed06dd,0x76b45041c0e11836,0xea45041b7038460d,0xb84608a2e1651783,0xe0820ca0a20db680,0x301480290a000250,0x768b68e6856a7cea,0x368d7a5600006800,0x30340005000c28,0x8b411755f459cd16,0x9381b8ad166bb486,0x925a449243bd2248,0x779440c83b5308e7,0x6233988c8702f15d,0xa93119ad24920749,0x79a3fa50ca9240e9,0x2f2f4f494aa68fbc,0x940694d25467be91,0x8a4a9106d467ae91] := by decide +kernel
theorem a71 : Q 568 [0x29034,0x29000d000230a0e,0xc0511684a5b94e70,0x9715cb42794d7690,0xc0000a74029000d0,0x1485076028b4a5b,0x94e708f15ca93969,0x8f690c0c00148400,0x8c245b473585759d,0x751b587fdb2f0000,0x5200a4290760,0x8116d1cd507d5b9,0xd24d1ac121a49691,0x248b4b48921de911,0x6b28a459e4fd67b0,0x78438ad6643b526b,0x335a4922e5485064,0xbca52a48b485064a,0xa952a52a80c81e44,0xd5294b0592ace292,0xa445a0ba340f4880,0xa44fdc0a401480,0x3a3fe000181484,0xc1da45b47342b54,0x751b46b8990c000,0xd00a40034005214,0x1d80a21296e539c1,0xfc572a4e5c07da43] := by decide +kernel
theorem a72 : Q 576 [0xa8aa8baa,0xa2ce7d5155058b36,0xf54162daa82c5545,0x541633549164aeab,0xa2d17d55416aaa0b,0x54d5416ab2a92d55,0x5535505aacabaaa6,0xaa6aacaa69a89a8d,0x3dcd4672e6a20b9b,0x79aa344d44d5192e,0xd15e89e69aa334d5,0x1b20b34d6416c9a8,0x28524b2fe9409850,0xa49464210a1528a4,0xa14942028a2384a1,0x653a929c7a597f56,0x320348a4ec292754,0x1982e323b49281b1,0x9c64368d4a0ce321,0xba9a3628ca246613,0x2687e8d4a17524a5,0x48506320348a493b,0xa65407d8c80d24a,0x31935468d4a722c,0x67946c519468ba9a,0xa34680008c0d6c00,0x9df81a000061400,0x30a22d045d57d167,0x345c6e14e2b459ae,0xd95a1da4b4892487,0x7a4490ef28819076,0xa611cec467311cae,0x13e2bb6f9e23bda5,0xe75d2481d749794,0xa19dbd4d2481d25e,0x5e9ea9494aa6907c,0x940694d254686e91,0x8a4a9106d4685e91] := by decide +kernel
theorem a73 : Q 584 [0x6844226a8c22,0xd08c47951844d02,0x94678e02204e5002,0x61e00a6200052a01,0x21510ea26a33cf35,0x1351e69bf29a89aa,0x32494645e1b94d34,0xd359a9b269acb20b,0x519a082a8a28368a,0x8a0da2ea0a2a8a2,0x822ea08a0da2ba0d,0xa2aa2aaa822b2a82,0xc514517515914d14,0x515914d175d40340,0x5201c000000180,0x2e006555f555f493,0x54ff560746b14869,0x3a924994282a51dd,0x249252a4282a0402,0x4ca9852921285250,0x80228de052001480,0x700000b00290b2cc,0x40a12aae5c37bb4,0xff9712f2e21f5bb3,0x80290291a00000a0,0x290a0ec05109557,0x2e25dda7fcb86f97,0x10f6dd9d42926654,0xa75e90ce6ef1948a,0x761492753b0660b4,0x8c293a93b0671946,0xba9419c651b14651,0xaea8c660b268ce89] := by decide +kernel
theorem a74 : Q 592 [0x1a6,0x8002200380001a16,0xd834228c8c1a114,0x6460d08e59db6300,0x58040a000000600,0x450ee98c80c00005,0x885400048b10a81,0xb01085001a842a00,0x60000074a8406,0x84400002909,0x2421100ec034d,0x1100006c3a000d0,0x129d8740004cb35,0x306a802641aa264d,0x5183703653519ef9,0xa89a8f329a49aa32,0x494647cca69a69ac,0xb269acb3c9b20ef9,0x924141dca2f49649,0xccc0fbb9a749303b,0x966a719d34dcc674,0x175354719c28069a,0x8800d84504000,0x1a13b0a07d000069,0xaa306a040069aa30,0x6a141a0d40da379a,0x89a8cf5cd475b494,0x4d24d5192efb6334,0xd34d77d34d675649] := by decide +kernel
theorem a75 : R 600 4 (p [0x12,0x49995245a4283250,0x1bddd249280c94d5,0x1a4a550109c74069,0x4164ab3aefa46292,0xa445d5191a452952,0x8654920749406f6f,0x4924a692f353494a,0xa60dc940694d2546,0x46918a4a9106d464,0x691db6a6d1410708,0xc1c0da8ede8b81c0,0xe06d3546a820e06d,0xc0da88228228baa3,0x23cb304106db6c60,0xda0da0da0d340440,0x22001a002620684,0x5191834220d08a32,0x348cb230004804a0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18)))))) (A (A (A (A (s a19) (s a20)) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (A (s a26) (s a27))))) (A (A (A (s a28) (s a29)) (A (s a30) (A (s a31) (s a32)))) (A (A (s a33) (s a34)) (A (s a35) (A (s a36) (s a37))))))) (A (A (A (A (A (s a38) (s a39)) (A (s a40) (s a41))) (A (A (s a42) (s a43)) (A (s a44) (A (s a45) (s a46))))) (A (A (A (s a47) (s a48)) (A (s a49) (A (s a50) (s a51)))) (A (A (s a52) (s a53)) (A (s a54) (A (s a55) (s a56)))))) (A (A (A (A (s a57) (s a58)) (A (s a59) (s a60))) (A (A (s a61) (s a62)) (A (s a63) (A (s a64) (s a65))))) (A (A (A (s a66) (s a67)) (A (s a68) (A (s a69) (s a70)))) (A (A (s a71) (s a72)) (A (s a73) (A (s a74) (s a75))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk B p10u2d2 p10u2d3 604 10
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem a0 : Q 0 [0x1,0x8c94e6324f98c92e,0x48f24391fc95198c,0x8ee491bc8ce13319,0x8cc663319ee7fe63,0x18bcffc566322fe2,0xe322b98cc6633d98,0xcf66322798c88f8b,0x8cc67b319ecc643f,0x3190df161b0c85f4,0x321398cf78907cc6,0x417c66640f9c3e24,0x7c47fe3f71f7ba3,0xe7098f7c7aee8f3f,0x199e330fc661f8cc,0xf11e38ac565399b8,0xc77f2ff97fe38e38,0x94dc6531dbe23afc,0x7129b0ca63a7c473,0xec31cbe2c312f84f,0xc26f8803c71e3871,0xbf8ddc6de3671af8,0xd5c69e34719f8cdc,0x65e32718f8c5d362,0xb1878c1c5fe2f717,0x78b9c5be2d71678b,0x1c57e2b71578a9c5,0x3e29715862c0e162,0x8f545143aa2aa27f,0x1426a89dc509aa26,0xf14270bc6178ab88,0xb8aac3c4562b0d53,0x1e22b15c6c35d8ae,0x361e4d585ab0b859,0x8c571c2da70b69c2,0xca70b133aaaaa635,0x586ab0d561aa5355,0x86a98d531aac3558,0x6c312faa53571618,0x95d56198c00ee312,0x7b4c48ec311f88dd,0x86136988bc262276,0x9887c269b69b0d86,0xe361885dc6c3107b,0x8c12f935db8f7793,0x61b4d86d369881dc,0x61ff69a0da65b61b,0xd861f76187bd868,0x361d0d861e761877,0xd8683619ec3ae1cf,0x318ac38f033186fc,0xc61b70d798c90d38,0x67c90cb863c26631,0x598e96631598dd66,0x30c38ac566375b8c,0x2febb5d98cc66331,0x98c2ee630b7e2167,0x3198cc615f31855f,0x16198c29e630a384,0xfc26f898c25e1270,0x8f845c21e10707f8,0x3dc1de0e706f835c,0x19e0c705f82dc15e,0xa704f825df6bb04,0x7821c0fe07703781,0x9c0be057027811c0,0x7e037017ac51a924,0x2749007d3aa8b00,0x2e8958a31a251ab1,0xc456b1853298ae14,0xc5719b9349285358,0xc16628c69429ac62,0xb3146385358c5314,0x63c401eab0cc6007] := by decide +kernel
theorem a1 : Q 8 [0x401c01c9215,0x9e4545c53855fc1b,0x8cc01c01c2980f67,0xd85301ece14f18c,0x5719b93c53a76731,0x3727214e4c2e29cc,0x706e3b214d5b594f,0x6e6253a1e98a731,0xc1b9894c56eab0cc,0x61f798e0d94d078a,0x653a18a68a6c2caa,0xea953c509aa2951d,0x5155afb8aa82c5d6,0x16638598d5c4c62b,0x15c66e4d52453556,0x1927b1586a98c571,0x9b9385e22e2ac2d5,0x85c2c571c2da70b6,0x9ab8ab8aac36194f,0xd505e27b55556d65,0x35416a82d555505a,0xac3618abd561b0c3,0xdea82e0ee0ee490a,0x6f22a2e0dc6714e1,0x4be0ee0ee14c7747,0x78538531dd1de14f,0x622b8d99d3cc4a75,0xb90a7261706e3b8a,0x73190a7959894d07,0xa60dcc4a63a7c539,0x894ca4eab0cc615f,0x98e29aac358a8524,0x51f4ea4517495161,0x43d1aa146358e35b,0x58ac61adac7115ac,0x618c5719b9358ac5,0x24a0b1d46358ac55,0xc58650758a50a6ac,0xc4a6838a628c788e,0x7d56198c2ae8c700,0x70d92427fc8a8b8a,0x70278371d8638638,0x386c2980f670a78,0xc62b8cdc9e29d3b3,0x9894d7724985c539,0x8e29cc64cae29cc7,0x6e62ae3ce0dcc4a,0x641f5586630f3cc7,0x6ca683c532993dd,0x1a8d492277a273a7,0x5254580b44a8518d,0x428d5898c56b186b,0x6b124f6b186315c6,0x6e4d258ac5282c75,0x18d62b14a2b1d463,0x9894c9be89c4f6ae,0x3ccc518f120baac3,0x31877d18e0ee40e4,0x909af22a2e0dc771,0x4e3b3185383b8538,0x531dd1de14f622b8,0xd86f39894dd72498,0x5c5398e29cc64cae,0xdcc714e63a4c4a6,0x4af5586630a7cc71,0x4e62b1503492267a,0x263a75629d54584b,0xf44ac562b158ac71,0xadac7115ac7175c2,0x98ae361aed258ac5,0x62b182cc518d62b1,0x58ac62b314635716,0x192dd630a6b19894,0xc95eab0cc6147463] := by decide +kernel
theorem a2 : Q 16 [0x142,0xa158a75629232ba5,0xb19c751ab1318ad,0x630d6d42b186b6a1,0x50ac61adac618e16,0xd331aed62b185358,0xcc4a664f44e27b49,0x638c29c2e3a5341a,0x25290b8ea2628ea3,0x1e244785b4cc6077,0x46385380390c8f21,0x8fe4858cf14e18df,0x18be330a603d9c31,0xc01c01c2998c570a,0x78c70b6998d778a7,0x4ece626379c85390,0xa70b71e38373129a,0x6e4d0bc5398e0dc7,0x74c5398e29cc4a62,0xd785b4cc620798e0,0xd94d078a6534d82e,0x305104c4e0bb0b30,0xf8a0985c504507d1,0x4c1e092c1c4c62b0,0x5c68e4e16638598c,0x5341445719b9305c,0x6298c1b5a33ff171,0x7117107115c6c33,0x383ee27b16162c2,0xe16e3c616d385b4c,0x514515c6284c5098,0xa28a1315c6e31678,0xae37187fc509c29c,0x1dc85ff90bef242c,0x678bdf19c5385e78,0x531dd1de14e0ee0e,0xe14f115c29ec616d,0x35daee6253adc853,0x90a7a173129a0e4d,0xbc1b8ee29cc74c5,0x39894c76f8a73129,0x977e16d33185de63,0x8a70b61e2cbac975,0xdd64b9eeb2d32e38,0x6d06ca6dd41e35b7,0x59c4b7f894cb6e5a,0xfc7275b75d41baea,0xc36d375d0db4c36,0x8374f65374368374,0xf6832d386d06d3a1,0xa8540d167d3ab149,0x165d2858ce3a8958,0xe35b58ac61ada851,0x8d6388ad630c70b6,0x998d76b158ac5630,0xbc58658f58a49429,0xc2e625341a52171d,0x4638a628c788ebe1,0x6d33185bd18d42a1,0x4922c3a4b1457f54,0x58ea3542a150a856,0x30d6d62b186b6b1c,0x5d70c62b8cdc9a49,0x2c563058ea25638c,0x563a898a3a8c7890,0xfe14d561c74a6834,0x63c4aeeab0cc605f,0x46350a85258a7522,0xb7a4a8b1d46a8542,0xb186b6b186b6a158,0xc35b58c35b58c318,0xae33726b158a4941,0x63a8985358c74a68,0x344e27b58e30a6ac,0x74a68344c51d463c,0x486eab0cc6057463] := by decide +kernel
theorem a3 : Q 24 [0x188acf,0xbf03c4faf89f3cf8,0xf89efcf6e7af099e,0x9cf3eea6f115e2f3,0xc6b78cd9ca62b719,0xa7de6f3c71c713cb,0x94dc6532dfe29bc7,0x13c794d865341e36,0x8f29b0cf0f88c5ce,0xfe77761885c30e0a,0x7c536b14eac54e9d,0x248ede90a0c3b3a2,0x562b158ac614d633,0x129a0d62b158ac56,0x38d6e14c1b5b8d76,0x9250198a31a50598,0xa31c531463c48be2,0xb8cc609f46385390,0x39243afc8a8b8a70,0xeaf8e9f1d8638638,0x63863853318ae14c,0x571b0f2724985c53,0x98e29cc64cae29cc,0x714e63a629cc714e,0x6253187aac331883,0xe6331c68609d1c10,0x982e3051859cfc50,0x4e6e28229cbc1f45,0x393836c2dc789c7c,0x1718ae3c4e2e0b8c,0x571e270f07115c6c,0x3383c2d770b318a6,0x8288ae361bcc1718,0xae361e4c5858b0b8,0x5b4c1b5c2cb6f0b6,0x18a28ae315c62ea2,0xea2b8c5718ae315c,0x6e31838ae371825c,0x5d5c7bb37ffb6b5d,0x9bde74ed3377b8cd,0xce6df71fa6d7367f,0xafb699b1ed6e335f,0xdadc66b7b5b8c12e,0x6af353b4d76c379b,0x8de76b9ffb8cd3ef,0x379dad76e369b8da,0x6d32d7b4df6e371b,0x8df6e3ddb8df6e32,0x2b8efc5fea150a49,0x1a5d628d1e92a2c7,0x51aa150a8542b186,0xb6b131d53d630d6d,0x630c62b8cdc9ac71,0x4a0b1d44a5158ea2,0x562b185355c6c334,0x3c74a683463c6d1f,0x147518f117baac33,0x1823d18d42a158a3,0x3fac5246774a1633,0x8ea35630d6d630d6,0xd42b186b6a158c35,0xb58c35b58c31c2da,0x6639d3ac5630a6b1,0x8e94d0689c4f6b1c,0x5285385c74a68344,0xa50a70b8e94d0689,0x8a3a8c788bbe16d3,0x31821d18d42a1492,0x337a4b146675458e,0xa3542a150a85630d,0x6d62b186b6b1c697,0xc62b8cdc9a4b1c6,0xb1d44a4b158c563,0xa898a3a8c78913e1,0x4d561c74a683463c,0x4cbeab0cc607f463] := by decide +kernel
theorem a4 : Q 32 [0x10760315c81c896,0x7912be9574a7c803,0x54588b701a2be0ae,0xee0ee3ae1e9c762,0xb8ebc2b14daebb5d,0xc4a3c0e0724985c5,0xef8ee29c49fc995c,0x1b850fc538c349ba,0x4bf4c1b84bf1ef8f,0x5f14e6292748faa2,0x770d3867e005d513,0x7aac37522e8e781b,0xaca43dd6520e8ff4,0x7bbaca3bc17aa23d,0x97504ee9e7cece74,0xf3939b3d1ce9b81b,0xaebae98bcc1e1b41,0xba9b75d0d82c3683,0x76868dfb0786c161,0xb41ba7b46ba33c16,0x21f05d0d3b88ad62,0x9d58a75629d15d61,0xa31d3a9d50e30349,0x245fa4283116e034,0x57a853aa150a75d1,0x5a7606c1f515da49,0x40632894a0b1946c,0x51d44ba3cf142648,0x65d12b150ac52c52,0x29f144fa48974a16,0x33888f46ac71a03a,0x8542b1318ad630c7,0xb69aed769250a70,0xb8e94d068c6b158e,0x288758ac614e16c3,0x71a1fd18f13da521,0x71d44c531463c466,0xf0b6998c19e8c6b1,0x41350a43ba486f49,0xce942c671944ac5,0x62b1c50beb185385,0xb8e625341ac71a03,0xa8518d638bcd630c,0x70b6198de6962963,0x2173146e3934a42e,0x328c714c518f1197,0xc2d8663063a31a85,0x4292485758a427e2,0x847495163a8d50a8,0x5638d6d630d6d630,0xc62b8cd79a4b158e,0x283f4a0b1d44a50a,0x6ac74a68346358ac,0x614d571b0d06e8c7,0x89ee28ea31e23275,0x5866305fa31ac504,0xd62a1492417a4283,0x104e9158ac5638a0,0x7d630a60b8e62534,0x1a8518d638d6d638,0xcd9d630c60dad19f,0xfa58a5018ca31a58,0xc16628dc72714c51,0x8f118f8ae33182dd,0x18d42a0692481758,0xa7562901f8a01d51,0x63a8946358a8562b,0x1c6b70c62b8d86f3,0x4962b158ac713ffc,0x16628c6b158ac563,0x89fde2b1d4638535,0x8c74a683463c462f,0xa6adad867ef463c,0x4fceab0cc60af463] := by decide +kernel
theorem a5 : Q 40 [0x21,0x5e22b5084d46b146,0x7f58a7552ec34ec5,0x47b0d50e917546a1,0x50a9fe069d6524f3,0xa49b74bbc652ce90,0xf48a8521be1a5a85,0x428faf08ad3ae0ac,0xe7e6ef5daed24a19,0x1cc3f192ff975d1a,0x942abc651b146512,0x7c80e377147891c3,0x7e10f49b50a8524a,0x67c525458ea3542a,0x150a85630d6d630c,0xd9d630d6d630c62b,0x8cd5da4b158a5058,0xea2528ac7512b158,0xc29aac38e94d0689,0xc6d1f147518f11b7,0xaac331841d18d438,0x8ad421351ac519fd,0x629d1586084e32c3,0x53ba45d51a8542a6,0xf81a494cf8a42831,0x94aba3fd22a150a4,0x2bc22b482f85d68f,0x9f08ad52e52c1373,0xa2bb469746774a03,0x1946a2c3a2b7c2b3,0x8a5478c94dd368d2,0x8bd83e28ca24b8ff,0xc6ce288fc36e0ff5,0xaa97c56a5775a93d,0x48ea3f51ba8bd44e,0xa1f50ba83e26a071,0x5a7ff069f7c1a7bd,0x3ce9df4dfa6bd2de,0x95f483a53d1ee8bf,0x89a25c56867a5a05,0xcf8e2b159dbdd675,0xf159cdcdbebb5d99,0xbccae63f30b97dcb,0x9e5978993fc9de4d,0x789933c91e3f71af,0x8a1c46e1af07b809,0xe26a150a49277d3a,0x3b5458ea3542a150,0xa85630d6d62b186b,0x6b1c674f0c62b8cd,0x5da492c563058ea2,0x5258ac714ebc563a,0x898a3a8c7891de14,0xd561c74a683463c5,0x39eab0cc60ef4635,0xe22b50bb7358a75,0x629d15869d8c94d3,0x8e917546a150e303,0x4924dfa747628319,0x1a3bd22a150a854,0x29d84569d81b07d4,0x646925018ca35282,0xc651b146512e91bc,0x509920e7448a68a6,0xc2d36ea8a9af5451,0x69cecaa0b1758598,0xe166354914d54f5e,0x48ac575aa6314e5e,0x6aed52993b31534e,0x6ce9d585ab0b858b,0xb29c2d33f0b69c2,0xda6aaaaab5f754a6,0xae29974c7aa0b541,0x6aaaa94d5c5505aa,0x4671f38d1d56989f,0xc45ea82d50589bc4,0x3ea82f14d8213c45,0x60a213518cf105d1,0x7104262e20ba284d,0x8698706d75460a20,0xa297f4bb8a0a5bc5,0x45a73b22ea0da33,0x758cc914d0511426,0x68ac1098a0b07d46,0x4628cc5198cc1f46,0x65c71982c5145145,0xd45d45145d450984,0xc67e284c26227175] := by decide +kernel
theorem a6 : Q 48 [0x249240e9,0x2aa52b52481d2554,0xa4a55308e4a964e9,0x4d2548828a2f92df,0x27327f8af949f313,0xd487cc4c22110000,0x164e00381a110684,0x4126a8c129dc1bb6,0xc6000093426706c0,0x16010281a4b6abc,0x563f8aef16de2cbc,0x4d6e321800044520,0x380b40088a40070,0x161e29168584611,0x880b028a2d92db2,0x732778ad949b3136,0x4d7ac4c000044001,0x8a080c0001a2d068,0x40da00341a02041a,0xd354602141a0d17,0x5175143aab2738ad,0xd49bacb7562ee9ac,0x16430000161e0d08,0x802820000904a07d,0x59800d0680810683,0x4042824d518353a2,0x86f5a9a9416d5788,0xaf16de2cbc560f89,0xad86435367c66ce9,0x24a07485063a0348,0xba2562a150ac5630,0x8ad630a60dadc6bb,0x58ac7157fac5638a,0xbdd62b185306d6e3,0x577a25d4da494066,0x2894a0b1d4638a3a,0x8c788e3c57198c24,0xe8c695cf8ab7d04d,0x6282695af8ab3d3a,0x2ab1c109c473aafd,0x56ea6cf8cd9d253f,0xa49ff537a7dd2c45,0x6239d238a6d4290,0xeea150a3efc0e06a,0x74f20609bdd19d3a,0x4940632936941632,0x8d8a26d129c81e38,0x71449e1c708fad54,0x2a14eb2927bd285a,0x5fe3a8d58c35b50a,0xc61adac71557a854,0x2b186b6b186385b4,0xd76bb4b14b190b8e,0xa2714dac5638aa9d,0x62b185385b0dc6a9,0xf8e94d068c78a6d2,0x90b8ea2628ea31e2,0x37f85b4cc6117463] := by decide +kernel
theorem a7 : Q 56 [0x1100226a8c5211,0x3403ae011002268a,0x40070011148442c2,0x3088440594a11419,0x2db25b2b78ad949b,0x2cb64d7acad32929,0x52941d2a52a4903a,0x4aa9494aa611c950,0x8d29a4a918a4a91e,0x4b7c96caceebe527,0xc9af521f29b06844,0x1a11068a5159f834,0x220ebad011068068,0xa40059c00440442c,0x2301101601140a28,0x325b64b655f75b29,0x36596c9af5218cc1,0x29a014451451451,0x7504514500822820,0x114102a205140895,0x2daa5b2ab8ad56da,0xa9b5596a9ad54d80,0x89a00a09a0034,0x220034206d068340,0x1020d069aa30683,0x45d45d4014541d55,0x953c56ea4dd65bac,0xb74d60b21ec2820a,0x3aa8f08c1c0dbaed,0xad141051d708c1c0,0xdb8504159be11836,0xe0708c5472208a2e,0x59828828820ea5bd,0x4e6547a5cbdd27ac,0x4f535eb797041545,0x141b4506d1415451,0x41b45045d41141b5,0x5045545555541628,0xa28a2f22ea28a0bc,0xabd7df29ed3b1b82,0xe560b6582f31e0bc,0x6f8000342202cdc0,0x141000a4121036a2,0xd068002041a0d06,0x8353a2fbacdbc04e,0x8a816d5788af16de,0x2b2fc59789ad872b] := by decide +kernel
theorem a8 : Q 64 [0x4422000b7701,0x6de00a0824d51844,0x1a11049aa308a741,0xf6db1824d0002422,0x41f40240250a1b01,0xa816d578fef179e,0x293c59789ad8643d,0x9514960e598381cb,0x3371bad54507024b,0xc0e59aa6aa0b04dd,0xc9aa304dc683aee4,0x9736f05505557020,0x82092c10426ab313,0x8ac26b6769a4c26c,0xb099ac264319e155,0x58c88228228aa92,0xf0a2aa4b02aa0820,0x104504000114554b,0x6a96cc3eeb5536ab,0x6d565aa6b5537245,0x9ca45074d11722ce,0x2ce52283a688b8b5,0xf823141cb39a22f2,0x311c28ab34762596,0xc967330bbac97139,0x7ba4c966b25c4c00,0x68440016be003804,0x40048583768341a0,0xd068341a9dc1b25c,0xdbc001138040a05b,0x55e22bc56af8b6f1,0x65e26b7190c00004,0x41c0220001114838,0x880885a7ac2300,0x221159052836b25b,0x64e658715b293667,0xeecc4f521834220d,0x8834528acfc1a11,0x75d6808800d1483,0x4038000221611800,0x2c022814192db25b,0x2bf8ad949b2cb667,0xefa90c2211000016,0x9e00381a11068441,0x26a8c129dd6800d0,0x9342c1b00058025,0x2816d578ad1f175,0xe2dbc59789adc643] := by decide +kernel
theorem a9 : Q 72 [0x88a422001,0x41011088a4220014,0x10bb714814844205,0x74ead088451528a8,0x325b64e665715b32,0xf7665eecd3de2643,0x1a11254609002e,0xdc05450094400482,0x50cc16135cf83412,0x6a8c1a0935460935,0x460d4eaa1325cdbc,0x484eaa025502da,0xaf115e2bafc5b78b,0x2f1a7bb4c8608228,0x22acc1258a0b0450,0x574e282284c1118a,0x130450982284c154,0x17eae7c111aa0fa2,0x82a82c516d142628,0xa2ace51459daad86,0xfb69aed8735761cd,0x5d87eb61d97d3a92,0x9529450514a54916,0x90a0c9524972ea02,0xb87896ee941628a2,0xe4b7c96cc8e2be59,0x7c9ad3643e5b6924,0x8b485064aa94a549,0x1690a0c9552a5497,0x1ea02b7f92a5b7a5,0x28ab346292a4792d,0xf27331f8af997bf2,0x6b8990f997b82422,0xd08834220d0883a,0xeb40441a01a29001,0x670000b42c230004,0x2acc040a0c96d92d,0x98dc56cb6d965b26,0xbd486924b974971e,0x93aa8b1956a75250,0x660b8ea252752755,0xf4d49d8ac6513150,0xdc65125b5594c565,0x3fd94d96534db4c8,0x653fd8208a08a0ae,0x1c5056fe282282c1,0x118a1306d142608a,0x130550582282a82c,0x556d07d145098a28,0x4c5145b45b45b45f,0x4b6ab61a6da6bb61,0xfed86cb61ded87fb] := by decide +kernel
theorem a10 : Q 80 [0x221,0x1000017de00381a1,0x106844126a8c229d,0xc1bb6c60d00d0090,0xb06c024901601028,0x16d578af9f1aa7e2,0x93c59789adc643e5,0x67cacf5b496b35ef,0x92d67cacfdb6c64b,0x5992e6de1b2592c9,0x7c92f925ea4be497,0xc96d5668715ccdd2,0x74321ccdf24f3373,0x5824221135461117,0x5088088440148028,0x2052052110815eb8,0x4400a5140528a832,0x5b64b667f15b2db6,0x596c9ad364301108,0x9aa314844d000a0b,0x40442268a422001,0x41088a40a422102b,0xcf088454a11014a2,0xa0c96d93999dc56c,0xcbdd9c47b26b8990,0xc10450455982bd71,0x41608a0af3c50450,0x98223142608a1304,0x50982a82c111aa0f,0xa283eaa0b145b450,0x98a13b451451676a,0xb61beda73a761cd5,0xd86db61fad877870,0x88088a41c0220,0x11148380088088,0x5e3ac2308a2b20a5,0x6d64b6c9cccde2b,0x6526c9ad989ea430,0x68441a11068441a1,0x1075088088440148,0x3403800022161180,0x2c0205064b6c96c,0xcce2b6526cb2d935,0xea43088440440017,0x8e00381a11068441,0x26a8c129dd684400,0x9342c1b00025601,0x2816d578aeff1a5,0xe2dbc59789adc643] := by decide +kernel
theorem a11 : Q 88 [0xcb755515505,0x8aada2b2bc16ca75,0x4564faa2aa0b19aa,0xb19aa0b145f436a,0x8aa82c16c1715555,0x5555b550584d92ea,0xdaa82d55676ab7db,0xeda6bb69b6da6c8f,0x69fada77bc13c23d,0x81041cc870731fc1,0xdbdc2306dc2307db,0x6c78460fb81f703e,0xe17d0d8b85098208,0x3e820fa0833b55b8,0xe6aee37db0de6e3c,0x5b8fd6e3bdedb0a0,0x838460db8476b1dc,0x1c2db81b7036e545,0xc234583ee04506d1,0x4276d8c1141041b4,0x1b7555eafb71bcda,0x6dbd721fabef5bc3,0xedb2a28398de0fbb,0x906dc23f58ceafb8,0x1f703ee0daa0b141,0xd837e82a83eaa0b0,0x6d5427ed8c1f41f4,0x1b41b7db1ced56e3,0x7db8de6d3c5b8fd6,0xe3d3bb8df6c5fe43,0x6c5705b13fd623b0,0xffd61bb0bc16c270,0xdfac1f0d82d82e13,0xf437e82fd05b03fd,0xf580f3b55bedf669,0xf79cd5f16fbf5bed,0xf7047047248283a2,0xfff481b823141704,0x7ad8231437306e60,0xdc141d306fdc2e17,0x69daaed6bf7b5bee,0xd6bb61b6ed7ebb5d,0xec0011001c022004,0x452003800885f784,0x42c23016088454a0,0xaced5efa0c96d92d,0x9a5c56ca4d989b26,0xbd4860d08834220d,0x14a2b3f068441d75,0xa0220d00d14800e0,0x88584602202c0,0x205064b6c96cd1e2,0xb6526cb2d935ea43] := by decide +kernel
theorem a12 : Q 96 [0x6db0a0e11da0e16,0xdc0db81b708c1b72,0xa08381b708c1f702,0x28368a1304504106,0xd06dd557abedc6bb,0x69e2f57deafbd6f7,0x47047037046084f,0x2f5f5b0472482307,0x611dba0223984707,0x784705d847077988,0xf308c15e7e0708f0,0x8ed9ddb3bb5f66e7,0x5dcd5f176faedbd8,0xeda8e3b69f8eda6e,0xd2f118ec763b6938,0xeda3ed1768788c76,0xcf76738ec46cc71d,0xb27d8fec6f61faff,0xc46ba79dcee7673c,0xde6cdbebb9e7e2f3,0x77bdb61410708f08,0xe916dc0db81b7036,0xe11aa08381f7036e,0xd8228228368a130,0x4106d06db6c7aaaf,0x57db8d76d3c5ebeb,0xd6f7abec10450450,0x582d0714160b3fc5,0x59ee282088fd142,0x608a130550583eaa,0xb07d141541628b6,0x8a1316d14262da28,0x4c5b45098a2ced56,0xc37db4d76c39abb0,0xe6aec3f5b0ef6231,0x186c460b677da236,0x73da23b6c623b6c6,0x2305fb688fd61386,0xed09da13b6d9daaf,0x76fb363aee6af8bd,0xdfaf777b1188c362,0x305b37ed11b35ed1,0x184ec623b6c62305,0xfb688fd60f86ed09,0xda13b6d9daaf76fb,0x35faee6af8bddbef,0x777b1188c362305b,0x33ed11b31ed1184e,0xc623b6c62305fb68,0x8fd65f86ed09da13,0xb6d9daaf76fb35ba,0xee6af8bddfaf777b] := by decide +kernel
theorem a13 : Q 104 [0x1b69a,0x89a8b71cd475b492,0x4d24d5192edb6334,0xd34d749669aceace,0xb532daace1e2b41a,0x4d06cb419ae8643b,0xeb8a3304119b6fdb,0x6e3354660d198cc1,0xa28cc1201c335416,0xaaaa8cc163304662,0x84c119aa0da33cb3,0x5466aaa5b55c2d37,0xb5dc2db70b6d7c2,0xd970b35c2d37adc4,0xbd866da707367c1d,0xe82d97dc8cfd265c,0xfbd07d3547bd1982,0xc660e07d09823304,0x67e8cc17836083e8,0x3e83e83e83e96d56,0xe34db8de7fb49b8d,0x96e32db8d3704623,0x90460ed077a02239,0x847047847206e08c,0x105e6c7eb60ec46d,0x87d6c11b2df6998b,0xf30381dad55dafbb,0x5afe6ff5dcd5f176,0xfaedbdc9046b3141,0xd1a4fa0a1b983730,0x6e2a0e983735a084,0xfd9b7eb63a23a07e,0xb608f0b85da76abb,0x5beed6bbb5b5dda7,0x8bb5faed77b82382,0x304460b6b7c11eb6,0x8f08ed6b3c11c11,0xc82359839a9fa0ec,0x46d1fd046088e611,0xcc238283a662bcc0,0xe076b6776ceed7d9,0xbde74f357c5dbebb,0x6f6082282092ed14,0x168b8a08a0b04505,0x822305d8c5058228,0x2c1541608b68a131,0x41541628a282c514,0x162da282d6744716,0xd156628b3b55bedf,0x6d35db4f16d36afb,0x4fd6d3bde6abe118,0xa0bc2306dcbd706d,0xc4bd81cd4f049768,0x39a1e0e05a0f8166,0xfe0599f85cc87070,0xac4f041041041067,0x73b9dcedf6fb377a,0xee6aedb7dfadf77b] := by decide +kernel
theorem a14 : Q 112 [0xc5c,0x9f8b91f171fb8df1,0x75a613717b89dd51,0xe38e38e2e1fc4a6e,0x3dde4ca74341e38e,0x3894dc65341e27bc,0x7129b0ca683c4f65,0x3c4a683c4f6c3383,0xb85cd4fb5a2820e1,0x18381c23b71bad14,0xd05c1e09b8468b81,0xc137220eb8476d8e,0xfae08381b7038460,0x8a08a2e041041b41,0x7555eadff3a38af,0xf693d597a9af5218,0xa282082282283451,0x41b85b45068a2834,0xcc1198cc5028a28,0xa08b9660e145058b,0x96628a28aaaad54d,0xc2d76aa4d56fbaac,0xb54d6aa6c105bde3,0x2233c0820820836e,0xc230410410703810,0x8820844104223369,0xc10082b870410410,0x452d8a5b153673f5,0xd8adb159629ac54d,0xc1188dbcf047203b,0x4c2383b823823904,0x60ed308e0ec111a2,0xdd7823c2345b8f29,0x6dbecd9f98474e04,0x15bfc45e11e11da5,0xbb4e76c4ce6ebb97,0xba4ed35db13dadd8,0x5041c23070b6e06d,0xd6836e19820e05b2,0xf81b708c11411450,0x58a1304106d06db6,0xc60da0dbaaaf54d9,0xcbd77fbc5eacbd6f,0x7ab77c944d44d45b,0xae6a3ada6926a24c,0xb9c976db19a69a6b,0x24b9b79a6b3aba69,0x6d5671f15a0d2683,0x65a0cd743219a89a,0x89a8b73cd475b4d4,0x4d24d5192edb6334,0xd34d649669aceb36,0xf64d2daace2e2b41,0xa4d069b419ae8643] := by decide +kernel
theorem a15 : Q 120 [0x49d4,0x924ea1414924e874,0x8258208210b7264f,0x2071b71970d6290e,0x393d24921528e848,0xa49209148111048a,0x842dc39c15c6dc6,0x5c35aa438e474924,0x8505464245248245,0x2582482501525091,0x4216e1ce52e36e32,0xe1ac595c71fa4924,0xe92aa52743a4903,0xa4aa973fb9dd24e6,0xf58474a534952314,0x95225b2d96ce675f,0x15cbde371335c4c8,0x6e6771ba492490a0,0xa4939fd0aa32b041,0x4216e16e0ae36e3,0x2e1ac521c72f8242,0x20d08834220d0883,0xaeb41a00440a5173,0xb80883ae00016858,0x46000b00814192db,0x25b3ab8ad949b2cb,0x64d7a90d2492737a,0x4e8a0c655a9240fa,0x1349276031d46a4e,0xc1632898286e3289,0x2daaca62b29b6ca6,0xcb29a6d864329b87,0xe4924733c8a8b8a7,0x1cbf9caf1d924853,0x82ebce2998d07249,0x85c5398e29cc64ca,0xe29cc714e63a629c,0xc714e62ab0cc620f] := by decide +kernel
theorem a16 : Q 128 [0x8800520420e068,0x241a11068a519183,0x42299d68000442c2,0x300058040a0caad9,0x76be22b6526cb2d9,0x35ea430090110090,0x880700880000e,0xcf00008001445b53,0x274eb753a74db4cb,0x46b0486012022000,0x20000000040000,0xa45b4734eaf4eb4d,0xb4cb46b4d90c0440,0x4400000700000004,0x40a500008000b22d,0xa39a753aa5a6da65,0xa35832b148a40000,0xd0522901d9e001a0,0x4452ad14802901a8,0xbff01440b65b2d9c,0xdd7ee9f3b7bae5ef,0x1b899ae2643041d8,0x2a08a08a0a15900a,0x20ecb219828024a0,0x2aac574b8aeb85a4,0xc5658a6b14862bb1,0xd629d49249d7e90a,0xcc512b158ac5630,0xa6b14924ca2e036b,0x463c4f69250198a3,0x1a50598a31c48c78,0x917e628c78badf17,0x57e2ea774fe2eba5,0xc265341ba9bc71c7,0x1c5075bc4a6e35fb,0xe393ade38e3894dc,0x65341e27bc7129b0,0xca683c4f653c713f,0x3ba3ceee5341e343] := by decide +kernel
theorem a17 : Q 136 [0x20aa28,0xa0da283a836a2a8c,0xc504505b2e2b20bd,0x5c55455755415595,0x41628ba8a2ea2b22,0x9baa8c5175159175,0x5aacf5e2b69a4c1,0x6cb05a6c164305bd,0x3f138962939104dd,0x6826eb761410708c,0x1d6836a22aa0e077,0x208a08b68b966083,0x6820820dbaa6f59d,0xb84c57fb49eacbd5,0x37ad57c00480687a,0x392f3f01e6e012a8,0xa092404330582d82,0xe0004a7550682497,0x97834129d54264b9,0xb7804a552ae96d57,0x88af16de2f27c597,0x8a6da64308825800,0x3c7c078b8048cd50,0x68253a33f4124808,0x6613009009433009,0x43343374b6abc7f7,0x8bcf149e2cbc5369,0xb2184412c1a0001e,0x1e0120e048253bbd,0x126ac1b0090095,0x8025028174b6abc5,0x978cd9f149e2cbc5,0x36e3219af0735135,0x177f9a8a8f5b4924,0xd25df581e69ae92c,0xd3546ceaceb532da,0xacf2e2b41a4d06cb,0x41a6e864335dee6a,0x26a2eef35151eb69,0x249a4bbeb01cd34d,0x3546e92d9d59d6a6,0x5b559e3c568349a0,0xd96834dd0c86cbb9,0xd995995dbfadbccb,0x5375d65d0dfacbf6,0x590d92f966a7cebc,0xb3532daacf0e2bd1,0xa4f46cba190f469b] := by decide +kernel
theorem a18 : Q 144 [0xccaccacca,0xfb7d6de6565d6650,0xddb63e6a6eb2cf24,0xbe59e75e59e6a6e9,0x6d567ef15e8d27a3,0x65d0c87a3c13834d,0x440341c0006ac,0x1b06845191834228,0xc8c1a0d4ce59db63,0x35600d40a0597,0x55788add7d7ba937,0x596ea6c26430fa72,0x65ce0960d04b075c,0x4b069a03e7c07c3b,0xe5defe03d9c1c000,0xb315c001e0eb00ef,0x740a05dce5b2d96e,0x64e7df81fed269b6,0x5a6d369b2182412c,0x1a11068445d42203,0xe7c2288148088a08,0xf1f01369d89e000,0x8a5cb8a0228542ca,0xc96d92d9f5c56cb6,0xd965b29b4d90c1a0,0x960d08834220ebad,0x1f2e0044d011070,0x110f0f5988e1108,0x808ac1108a941b50,0x32b25b64b67cf15b,0x2936596ca6f595a2,0xf8f469469777da23,0x45f0ef7f4694697b,0x7da2379bbc5dcded,0x9f61fa28bbfd71eb,0x396d76f96cb65b39,0x9f1c572f749c4e27,0x13218343ddc1a110,0x68a5177783aeb41a,0x1ece0d08834528bd,0xbc22683aeb400166,0x1b80022b008a0503,0x2b25b64b67bf15b2,0x936596ca6f5219af,0x673513517afeb692,0x49a4bbeb0bcd34d3,0x546e92cd3546ceac,0xeb532daacf6e2b41,0xa4d06cb41a6e8643] := by decide +kernel
theorem a19 : Q 152 [0x6,0xa26a26a2fef351d6,0xd34935135464bb6d,0x8cd34d359259a6a8,0xd9d59d4b6ab40f8a,0xd069341b2d07567a,0x190c0240001a0222,0x820001fce0024008,0x8180003f3c000228,0x280ca8b6a64ea069,0x26996b23e936290c,0x2229088a517df,0x83807f3801114844,0x528bf7c1c00a406b,0x31bc22110884517e,0x3aca516a94159daf,0xb764b6c9cd02e2b6,0x526cea7d989ea430,0x68441a11068441d4,0x220120014844220e,0x5b90004560114,0xa0656751ece57dd,0x15b2936596ca6f52,0x1834220d08834528,0xbefc226a8c220eba,0xd068441a11068a51,0x7ef844d0883aeb40,0x2216118002c020,0x5064b6c96d01e2b6,0x526cb2d99fbea433,0x513513517eb9aa34,0x75b4d24d44d5192e,0xdac6734d34d64966,0x9aceac925b55a01c,0x568349a0d9683c5b,0xd0c866bf3cd44d45,0xf8e6a3ada4a26926,0xa8c976db19a69aa3,0x35d259a6b3ab2496,0xd567ff15a0d26836,0x5a0e9ef43219a89a,0x89a8befcd475b4d2,0x4d44d5192edb6334,0xd34d64966a8cd675,0x6492daacfee2b41a,0x4d06cb41db9e8643] := by decide +kernel
theorem a20 : Q 160 [0x24000409c980f810,0x170050400484e820,0x24207d0092601e0,0x1285f4042a13c755,0xe2dbc680f8d41f1a,0x37e26b61d41c0440,0x1d7008801114a3,0x7001c00442c230,0x884517ff80b04422,0xa505676bfdd064b6,0xc9cd0ae2b6636cc4,0xd935eb2b068441a1,0x1068a5159f834220,0xebad068441a11068,0xa51803834220ebad,0xa42216118002c,0x29414192db25b42,0x78ad949b2cb64d7a,0xcacd44d44d4600e6,0xa3ada6a26a323354,0x64bb6b1dcd34d359,0x259a6b353d5934b6,0xab4238ad0742741d,0xbd073f7a1cacd44,0xd44d45ffe6a3ada6,0xa26932335464bb6d,0x8cd34d359259a6b3,0x53d5934b6ab41f8a,0xd06db41d1bd073f7,0xa1caf959f2b3d6d2,0x5acdfee4b59f2b3f,0x6db192c364b9b786,0xc964b25f24be4973,0x6fd497c92f92daad,0x6e2b99bd8de872b,0x99bfae66f7b01100,0xa51001c0d088342,0x20d14a3230684533,0xad0000885846000b,0x8141955b2cbc45,0x6ca4d965b26bd486,0x29a64629149200a4,0xa7414d229029000,0xd0222914a2fef14a,0xb608c00f0f0a0ec0,0x51094b729ce5a87a,0xbdd72a4e535da43] := by decide +kernel
theorem a21 : Q 168 [0x36b3e567ada4b,0x59c23c96b30dacec,0x7afa4b5992e6de1b,0xd66dfc92f925f24b,0x2592c964b25ced56,0x87f15ccdc8743c0b,0xccdfd733735e2cba,0x8365d6610eeb2d38,0x3f86e0efb3837b2a,0x3771a83d6dd67179,0x3e2536d7b23ca683,0xd9baebae86f46d30,0xda0f46eba1b6986d,0x7a34dba7b29ba1b,0x41ba7b69d0cf7067,0x74f6022053481480,0x2820d04834528c8c,0x1a2946460d08a641,0x25db630480022102,0x1301101142808541,0x955b305fc456ca4d,0x965b26b4d90c0240,0x4402400012050404,0x4000415c08278000,0x82385800010116d4,0xc9d7ed21dd24d32d,0x1ad364314d323029,0x2401481482053480,0x20ae000c00700290,0xa06f800f1f0b321c,0x40a12cf1e59e3ca,0xdb437d2e5a37ca6b,0xa8390c5229000018,0xe148a408278003,0x1c294607e29502,0xfc23101701878b85,0x98fe052814252dca,0x73965ee867a5ca93,0x94d713219b047351,0x35181f9a8eb69289,0xa49aa325db6c669a,0x69aa3749669aceac,0xea5b55a17c568349,0xa0d9683b3bd0c869,0x250374a05e92a2c6,0x5229d49275414271,0xd44a4ea4ec549719,0x46a5158ca3628ca3,0x4b6ab298aca69329,0xb2ca66b6990ca7fb] := by decide +kernel
theorem a22 : Q 176 [0xc88c8ab8,0x104104106dc01042,0x200200208a2e045c,0xe04114b62a6c52d,0xa5ddd62b6c5658a6,0xb16abf29823901da,0x611c90c782305194,0xe4653208c185fed3,0x8ed07611cd07781,0x622f6b4b76c4ed3,0x9a5bdd72f749da6b,0xb6effb5a2e075a0e,0xd85041c23070a083,0x81b70384608a08a2,0x8ba820820da083a9,0xf5ccfd39c560b49,0xeacbd4d7ade5c121,0x1089aa308834528c,0x25c1a1117506d048,0x44226a8c220d14a3,0xa7068445058309f,0x204e007a3840b2b,0xc0014a280854192d,0xb25b4538ad96db2c,0xb64d69b219289aa3,0x44d4616e6a20b857,0x9a4c07cd44979f92,0xeb6fd94e69a69acd,0x4c1669ac82dd3689,0xeab44f8ad0742741,0xd0bd066ba0b90c00,0x88088a5184b80282,0x221101114a30a70,0x504405c061e6e13,0x6dd93e0294508845,0x4a2dab3847a0c96d,0x939a25c56cc6d984,0x3b26b8990c0a2834,0x20dc2da05005041,0x1613e08a01c2aa28,0xa08a2ea08a08b966,0xaa6d59db8cdd6ab6,0xd583faacb54d6ad5,0x7c944d4612e6a8d1,0x35105ea6a269300f,0x25e5e4ba1364b9a6,0x9a6b20b34d66a60b,0x74d2daad10e2b41d,0x43d06db419ad3643] := by decide +kernel
theorem a23 : Q 184 [0x6,0xb723adc2820e1183,0x81c2316d3547ad04,0xdc88369aa3c883ae,0x11db63198cc1c0bd,0x5f028e118228228b,0x8104106d041d557a,0xc47d34f3a7fda4f5,0x65ea6bd486a8aa92,0xc5455058aa8b1175,0x45545d55245b5514,0x26a8aa82c66a8a13,0x54d54d54d54d5755,0x496aaaaaaab2aaaa,0xaaa82d554b6ab4cf,0x8ada7fb69b6da6cb,0x699ada6430415451,0x41b45041b5954514,0x117504506d15906d,0x5551555415595416,0x28a28ba8a28ac8a6,0x82d5699715b4d260,0xbb4382cd60b2182e,0x21e6a26a26a2b3f3,0x51d6d35135135464,0xbb6d8cd34d359259,0xa6ebab2696d5698f,0x15a0d2683b43a0cd,0x743218a28cd5545d,0x55145d436a82cc68,0x319aaa8aa82c5545,0xd55058baaa0b1755,0x466a8cc6628cda63,0x3698cda63369aaaa,0xaa82d505aa0b05c4,0x3d50582d36a82d55,0x5505aa0b5416a82d,0x50582cb613d5a710,0x705eb0ff05ea0bd6,0xf2ea305d0d06d361,0x82f505bd3dd8ed3d,0x5bbe0b4deb0f705b,0x4c16d36984da6836,0x9d2dc160b0582f1b,0xe0b41c3bd360b3d8,0x2c160b4182cf60b2,0xdc39c0441a110008,0x63800e0000485837,0x6834220d08834129,0xdc1bb6c6000b0081,0x40b6abc4578c37f1,0x6de2cbc4d6e32181,0x40028008a08b0bf1,0x50a0c35c50451450,0x45cb3070a2e59aa9,0xb5676e97f75aa935,0x619eab2d535ab55f] := by decide +kernel
theorem a24 : Q 192 [0xe011005,0x28838008808889ba,0xc230022115905283,0x6b25b64e69df15b2,0x9364d6cc4f521844,0x220d000113702107,0x34220d08824d518,0x253bad0110012684,0xee0d8002c020502d,0xaaf1897e33a7c5b7,0x8b2f135b8c866a26,0xa26a2b3f351d6d35,0x135135464bb6d8cd,0x34d359259a6b3ab2,0x696d569d715a0d26,0x8365a0cd74321808,0x9a0d089aa3000441,0xa01c000883442b06,0xc1a1146460d08a32,0x3069aa308a672ced,0xb18002c020507557,0x88add893ba937596,0xecfdc264308a2a30,0x1100046100e089a0,0x4404410000090b0,0x8c001601028325b6,0x664f8c0d949b2cb6,0x716fa90c52290001,0x48d02229088a75a2,0x902900528e800a42,0x83b0144252dca5b9,0x4b69bf15ca939717,0xf690e9de08a28a28,0xa08a2aa082282282,0x81150b28a2a02a28,0x2a5b5699e9b715aa,0xdb5596a9ad521ab1,0x7d85041c0e11ed6,0x8a083b08ed14106d,0xc0e11832e118228b,0x8594588b82083282,0x8ea5bd4b69af15cb,0xdd27a9af521eb0ff] := by decide +kernel
theorem a25 : Q 200 [0x2229088a75a2,0x902900528eb60148,0x6800a4283b0144,0x252dca5b94e6a371,0x5ca9394d76caf12f,0xa0c6dc1d6e11dbb,0x5a2820e0708c1b75,0x22820db81c23065c,0x23045170b28b1af0,0x41065051d4b7a9cd,0x45eeb97ba4f535ea,0x43d634f233f0460a,0x329c8ca640769847,0x6c823076984701d8,0x47341de04188bdad,0x89da5bb4e6a27a5c,0xbdd2769aedbbf800,0x1a0a51000d00088,0x51a4e1114d319708,0x8a54b116238c780a,0x20c96d939a81c56c,0xc61d949b26b2590c,0x522914a317f148a5,0x18bb8a75b0462900,0x1a0a51088a42229,0xd6c11801f0e141d8,0xa21296e52dca5b4,0xffe0e549ca6bb487,0x4c01e9462df4a316,0x7a6d11c57d474a34,0xa34da234609efe77,0xbfbb3dd0e2368fa2,0x8cab3b6da2b9ce8a,0xf39f4fbe0e69f34f,0x98b9ae62e43000a4,0x14101114a200a0c,0x2fc2202222ae1108,0x168b808a14221152,0x8b6ace29e8325b64,0xb69ef15b2936628e,0xc9ae2643148a444f,0xc5211148368a4014,0x8001c05229440070,0x314859a1e02458,0x284b2f794b729cd3,0xce2b963729ae2643] := by decide +kernel
theorem a26 : Q 208 [0x44906844d51800,0x2200380009441a16,0xd834228c8c1a114,0x6460d08a672cedb1,0x8002c0264141d55e,0x22b7643eeb6dd65b,0xa6b09cac228a8c04,0x4044d14844038224,0x8011011070011148,0x7cb85846110880b0,0x4422a506d4192db3,0x837537c0d9a13b34,0x2f667efacac00000,0x70088000380088a4,0x2216118442202c11,0x8a941b5064b6c9c,0xd4ce2b6526cb2d93,0x5ea4314c7bc00312,0xe014c57d461114a3,0x7000d0008851a7,0xe1114d3217088a54,0xb1162390780a20c9,0x6d939a97c56cc81d,0x98db26b25cac528c,0x7fc5229463ee29d6,0xc118a63de052053a,0x1480068007c7850,0x7602884a5b94b729,0xcd4aeeb952729aed,0x2180294401410110,0x29088a4014108808,0x88f3844205a6e022,0x85088454a2dab38e,0xfa0c96d939a93c56,0xca4d98ebb26b8990,0xc473c52294638e29,0x6d148148a510018,0xdbe029148001c000,0xc5216697809160a1,0x2cbde52dca735238,0xae58dca6b8990c00,0x528838044002908,0x8a41c004404446fd,0x61184404422b20a5,0x6d64b6c9cd47e2b,0x6526ce9fd989ea43] := by decide +kernel
theorem a27 : Q 216 [0x1a89a8a,0xcfcd44d4496b3351,0x35135464bab3a239,0xa69a6b3c9a6b3cb2,0x696d56aa715a0f22,0xe8349a0cd733721f,0x2b3e567ada4b59c5,0x3c96b30dacec7ada,0x4b5992e6de1bd792,0x5f24be4964b2592c,0x964bbd3aad53e2b9,0x9b90e869399be49e,0x66e6b759759a9d4d,0xd6628eeb2d386786,0xe96fb37506cbacba,0x83c4a6df76af94d3,0x6ce4dd7506eba830,0xdb4c3683d1bae86d,0xa61b41e8d36e9ec3,0x6e86d06e9eda723f,0x3dc8ddd3d8148005,0x3bc0088011000148,0x140148029010a0da,0x916d1cd0ad48bd36,0xd32d1ae9de430113,0x41a112546090044f,0xc0a77aa012880090,0x8660b06825191834,0x128c8c1a094e8cc1,0x76d8c0013a33010c,0xd02daaf115e3227c,0x5b78b2f135a6c874,0xef045145140b48a2,0x8a08228045050228,0xa859451504152daa,0x5b54b8ad56daacb5,0x4d6a90d5fd845151,0x808a200088141089,0xa0044044500415c0,0xf9f0816a7800294,0x5010a83344f6664e,0xa7f81b34276685ec,0x9ae82e4308844220,0x2944007034220d,0x8844d518453bad0,0xc0242c2300058,0x40a0caad965e336,0x76526cb2d935ea43] := by decide +kernel
theorem a28 : Q 224 [0x4a26a2a3351,0x8bf9a8eb69a49a89,0x32e725db5ade69aa,0x334d649736f34d67,0x574d2daad5be2b41,0xc9dd06cb419ae864,0x3089aa308834220e,0xbad089a0220528c5,0x9c0441c0001eee16,0x118002c0228140b2,0x5b6664ead781b293,0x6596cccbf5219a89,0xa89a8c5dcd4547ad,0xa6926a26a8c976d6,0xb39a69a6b24b34d5,0x1b3ab3a96d56acf1,0x5a0d268365a0e65f,0x4321820aa28a0da2,0x8228368ba828aa28,0xa08ba8228368ae83,0x68aa8aaaa0aac824,0xb145145d45645345,0x1456453416ab5638,0xada69305b2c166b0,0x590c1726f0090000,0x6807000044007000,0x685308c0126700,0x520298468b6b03ea,0x6cea4be9269968d6,0x90c220008807000,0x5200380340a40584,0x6000b008141915b3,0x81f766ceca4d9d33,0xb26bd4860d000340,0x380001a1659808a3,0x2570114649e022b2,0xcc0016010283aabc,0x66ceed73ddb6bbb6,0xff76dde13ae78442,0x20d001b481157006,0x70d7049aa3088342,0x2093546114e8cc17,0x6d8c126800120943,0x309804804a198086,0x6816d578c91f1557,0xe293c59789ad3643] := by decide +kernel
theorem a29 : Q 232 [0x1,0x4d28c99e4ae8d319,0x7469d6d269469469,0x76d44946464ba4b9,0xb7a28cbaca4cf1d5,0x73e749abfc573e7a,0x37cf9cd743218088,0xa51000d000005000,0x8851d088a699a384,0x452a588b11d03c05,0x106556cd43f115b3,0x2d76526c9ac9643a,0x6959fa34c93d1a51,0xa6d11a34a34a34ca,0x2346946464ba23a0,0x7a28cab39512daae,0x7cf50f57b8ae7ce9,0x39f39af76439208d,0x66283a22f490362c,0xd34541d32ce6b41b,0x6db1eb622c4740fd,0x6c11e170bb12d564,0xb21dac564b96782d,0x264bf592cd62311a,0xcc47adb688e31f68,0x8c3623b1ea23b447,0x688c176da23b6c61,0xbb75b75b6d9daaf7,0x6435778ae8693ddf,0xaf766b4eba924ca4,0x2831d01a45d2493a,0xa036b9880d369d4c,0xb32df4ea65996ba7,0x533036092f5967a4,0x94063a4cb1d12941,0x63a1b4da2628ea24,0x509932bf44bb25f9,0xb3d73dd65d6630ee,0xb20bd436ab795be2,0xcbb8bafafc4a6e36,0xbb94d372af75d75d,0x29b8c3683953ca7d,0xd3dbae86c161b41c,0xa5d36e9ec37886d0,0x6e9ec1743947ca1d,0xd3d8342211354611,0x75d6844d0110294,0x62de0220e0000fa7,0xb08c04405966020,0x5064b6ccc9d5cf03,0x664fecb2d935ea43] := by decide +kernel
theorem a30 : R 240 1 (p [0x3510,0x2900504000040801,0x108109844534cd1c,0x22295283692ec602,0x1506556ca4f115b3,0x2df668dec9ac1643]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (A (s a7) (s a8)) (A (s a9) (s a10))) (A (A (s a11) (s a12)) (A (s a13) (s a14))))) (A (A (A (A (s a15) (s a16)) (A (s a17) (s a18))) (A (A (s a19) (s a20)) (A (s a21) (s a22)))) (A (A (A (s a23) (s a24)) (A (s a25) (s a26))) (A (A (s a27) (s a28)) (A (s a29) (s a30))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk B p10u2d1 p10u2d2 241 9
abbrev Q i w := R i 8 (p w) = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem a0 : Q 0 [0x16b25f,0xa46e4b51b4c8bc26,0x4b2270992c264b81,0x7b590f92f76d3618,0x4c96137dfb5b8c97,0x6ae133dfa7b099ef,0xd3d84da61369b4df,0x7cf6130984c26fbe,0x130996e25c2bdd75,0x8e9bfda4eb1d9758,0xe6bac74d92692692,0x690b926927b3483c,0x17a926926927b319,0x27b31903e3aeec92,0x492493d927b74264,0x9ecf6e82dd25d418,0x2e865b558478afe6,0x93f9b2fe713ff34d,0xc2b90c93493493d9,0xaa324d1ff24d05ea,0x49a49ecdc9926e4c,0x93d98f1d77649ec9,0x3d924924ba137506,0x49ec93d9edd4182d,0xd24b75de10f1bff3,0x7e7f9a6fe69bf99a,0xe15e56eb2eb2eb23,0xeeeb20bd43683647,0xbdd65d41e2ea0f12,0x9ebbb0da0f1ddbae,0xa0dd7436130da0dd,0x3dbaea0c17a34186,0xdd0da0dd3d96e25c,0x1fdd710efcf10f65,0xf10f13f0ae438874,0xd84f5698f382c77f,0x578f05ea3ae0bd41,0x639fab4d86c31c7d,0x7760bd4174371b0f,0x5ddb4cf6133d82da,0x60b69b4c26fbe0b3,0xd82cf60b0582f468,0x30582cb75de0ef4b,0xfda4e15d370aecb8,0x5735c2ba6ddd5d65,0xd646fdd6417a86d0,0x6cbc7e38bb8ba83c,0x4a7aeec3683c46dd,0xd75d74a6130da0dd,0x3dbae86c161b41ba,0x7b059eea65b5582f,0x8ae21d2710ecb887,0xf3f85721c43a6cc7,0xa9269268d79234e6,0xa8c93417a926324c,0x66319f372663a198,0xf1d77649249ec93d,0x924ba1324f649ec9,0x25d0582cf7532dc4,0xb82b8afe693f9b2f,0xe69bf99ae15d3632,0xe2b18f818c38bf8b,0xb8b78b38af8ab8a7,0x8a389f89b897a6c4,0x9c5623f4b1171588,0x7bac41c3fc562b0f,0x7758778ac39c37d7,0x6bb0d70cf0c70bf0,0xb70af0a709f0974d,0x84784383f83b837a,0x6c19ecdc17c15c13,0xd3608e07e06e05e0,0x4e03e02e01e00e9b] := by decide +kernel
theorem a1 : Q 8 [0xc4ff,0xf13f7c4fbcf9f175,0xa61329a0cf7cf5f1,0xc71c713cfc5c7bbc,0x9e38e3894dc65341,0xe27bc7129b0ca683,0xc4f653c4a683c4f6,0x5b558778aff6db4d,0xb2d366b4d90cf1ce,0xfed3b7b5e3ed769d,0x79d3eb69cfeb6ea7,0x2f6d8d87bb3d9c7d,0xbbbd7767b387b777,0xaeecf66ff6e4cddd,0xc7adae336fb5b8f7,0x793d587ab0d8648e,0x4bb57d75d777aeef,0x5ddebbb2daae8dd3,0x61cebbfda4e8dd97,0x46e6ba374d9b3d8c,0xd7cd5cd3cd1ccfcc,0xdccbcc9ec663e62f,0x45fbb30fa2fdd983,0xd1797f97b977d179,0x7396f96beeca7f76,0x4dfbbddced56fb7d,0x86faedfff16fbf5b,0xeef649a49a49a59e,0x49ecd2c724d05ea4,0x9a49a49ecc657e49,0xecc78ebbb24f67b2,0x497426492e82c93d,0x927b75060b7dfa19,0x5bba496d561ae2bf,0x9a4fe7b7ff34dfcc,0xd70ae4324d24f669,0x57927b34934a9c93,0x5a60b24f66e4c937,0x2649b9324f663c58,0x653e49ec93dba832,0x4f649ecf6492ea0d,0xa6492ea0da6e925b,0x55867c6ffcff7f36,0xdfcd97f389f4df5b,0x92692692694b9269,0x27b34a3c17a92692,0x6927b31927b31943,0xe3aeec92493d9edd,0x9924927b24f6e82,0xdd25d4182e865b55,0x8638afe693f9b2fe,0x66bf9a6e15c8649a,0x49ecd51927b34934,0x9fc935a60b3193b9,0xb9324dc9926927b3,0x1e2c326f24f649ef,0x1a1927b24924f67b,0x7506d324975a6e92,0x5b5585f8afe7fbf9,0xfefe6cbf9ccfa6c8,0x78b2eb24ceeb24be,0xeb2d30586d06c92b,0xba83c5d67124fc4a,0x6c32470da0f123f7,0x5d41baea0da6fbe7,0xb75d0db4c368374f,0x65374368374f65b5,0x585b8ae21ff710ec,0xb88735a6c8710ffb] := by decide +kernel
theorem a2 : Q 16 [0x1eae7daf1e0b3dda,0xa3d4f76bc7ea7bb5,0x464bb571d6ff5b56,0xdf5b755af51ac784,0xf5b75477f4276d8f,0x505ea0b0592e05f5,0xd75d75d6869b2dc2,0xf8a3baff693a1b2e,0x866ba1d0398cd24f,0x66927b3569cf6b3e,0x49ab2e49ad358f31,0xa9fc5392698d1bcc,0x789bb97f924924ba,0x8369927b24f67b58,0x724f649edd41b4e8,0x6fbeafe492eb4f12,0x4b6ab12715fcdb7f,0x3577f9b2fe66b4d9,0xd156f45e3cd5673,0x5155f35155735161,0x84cd3da39337267b,0x54f47278aa3b8f76,0x6353f8a734c66346,0x731e2e32f734dc99,0xa6e4f1619a6b2c3c,0x4c65b55cb3fec47e,0x972ce9396765cb39,0xad364324d24d24d5,0x3724f66a979ed49c,0x93417a92698f27b3,0x24f663c752ef2492,0x4f649ecf6a3e492e,0x84c925d4182c93d9,0x27b75060b7dfa1a8,0xbba496d5622e2bf9,0xb6fe736ff34dfce2,0x7e15e568a87a2f1e,0x6344d44d4541cd47,0x5b4d3da39337267b,0x4ff47278d0eddd9a,0x6331e4f666345f31,0xe36d179a6e4cd359,0x259a6e4f1d713196,0xd572cecb10f75cb3,0xa4e59d972ce6ba37,0x21929ee49a49a9de,0x49ecd4e724f66a6f,0x9ed35c17a98cc649,0x8cc793d9e2e32e72,0x4924f649ec93d927,0xb3da67e21324f649,0xec93d927b3da63ba,0xb750663a1ba8305,0xe8e8697e5b558838,0xafe693f9b2fe7b8f,0xf34dc2b90d2dd2bc,0xf694e7b49f4973da,0x47a43a3fa3ba37a3,0x39ed17cf3cdbcb7c,0xf67b3d9ed15c93df,0x7cf67b44f41d0d07,0x434472daac3fc57f,0xb49a6d969b4da6c8,0x66343f2546634373,0x1a1798d09d07cc64,0xa0bfa633d98f2663,0x3d98f278d0cc7933,0x198cc66331e4f678,0xdacb5cc6633198f1,0xb598cc78b8f13196,0xd5681e80e1eeebfd,0xb6d36cb4d9ad3643] := by decide +kernel
theorem a3 : Q 24 [0x1269a,0xa351926b27926b4d,0x71c93d9a49ecc6e0,0xe49a49ecc789d79a,0x79249ec924f6eb4c,0x93d927b3db7f927b,0x24f6ea0da7437df6,0xf724975a6e925b55,0x8c38afe693f9b77f,0xcd97f335a6c86dce,0xdbe8bc79a7b44abc,0xd3da2a36d7a1a2a3,0x3516cf3546a33516,0x4735160f5bf35155,0xf3513529d0bcfdce,0x9cd1cd34d3592672,0x2f34d6479d934b65,0xb2d96c5fc57fb6da,0x6d969b35a6c8649a,0x49a6b579ec93417a,0x926926927b35b1c9,0x3d98f1d4cfc92493,0xd927b2497426492e,0x82c93d927b75060b,0xa1ba496d562ee2bf,0x9a4fe69bf9a6fe66,0xb857219ad7e8bc79,0xa7b44abcd3da2a3d,0x6876bc79a8b5b9a8,0x9ad5e7b351d6d351,0x354dd15073527d09,0xcfbed33734b3cd2a,0x734d6496690b9a3f,0xec8fbea3aec9a5b2,0xd96cb62df4bfda4d,0x36cb4d9ad372b6a7,0x69f69768f68767f6,0x7766f66765f65764,0xf64763f6176075b7,0x5975574ef49741f3,0xe739f32f29727f25,0xf2271bf1af2d96cb,0x67316715bcfa4e26,0x6b8990c934934935,0x8fcd51dcc17a9269,0x26927b31927b31b1,0xbe3a993924924927,0xb24f6e84c92493d9,0x27b3db17ba0b7497,0x5060ba196d562be2,0xbf9a4fe6cbf99afe,0x69b857219ac4e8a8,0xcd3da2a334f68a8f,0x5a1a2a335161f351,0x351617354773d6d3,0x513513539c976db1,0x9a69a6b24b34d675,0x64d4196cb65b1571,0x5a0d268365a0e27e,0x864309ead360f05e,0xac0e0bd755af51b4,0xd860bd4168fe82ed,0x3d4e5c1683d57fc1,0x6d305b4da61369a0,0xda6bee0b0582c163,0x9e0b4182cf6bdebc,0xe0b0582d060b3d96,0xd5629e2bfda4d36c,0xb4d9ad36435df5d7] := by decide +kernel
theorem a4 : R 32 2 (p [0x71,0xf71770f24d24d667,0x24d0992cc6692632,0x52dcc78dacd7c93d,0x9af0f9377f24f66b,0xbbe4ddbc93d9b937,0x5064b767ddbaf924,0x924e36b2497426e9,0x8cb6ab19715babba,0x7fed269b65a6cd69,0xb219ae8e7b73f45e,0x3cd3da2f1e6b9b9e,0xdcbd151eae4f6bc7,0xb8fb8bb879a8b679,0xa8b2fb5bb2b9a8b0,0xfeb69aace6a29ee9,0x5e86e7ff69ab9a69,0xa6b24b34d675d752,0xd96cb6f9e31f03fd,0xa4d36cb4d9ad3643]) = true := by decide +kernel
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
theorem a0 : R 0 1 (p [0x8788387f87b877,0x87386f86b8678638,0x5f85b85785384f84,0xb84784383f83b837,0x83382f82b8278238,0x1f81b81781380f80,0xb80796d5600e2bfd,0xa4d36cb4d9ad3643]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757450822959696394 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_130090__k13

open PEqualNP.Outside.V_meta_130090__k13 in
theorem PEqualNP.Outside.V_meta_130090__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757450822959696394 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757450822959696394 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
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

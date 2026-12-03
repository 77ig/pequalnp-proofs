import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127870__k14
namespace jm
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def b5 (d:Nat) (conj:Bool) (a b:Nat):Nat :=
 if conj then (a&&&b)&&&d else (a|||b)&&&d
def b6 (d a:Nat):Nat:=d^^^(d&&&a)
def g5 (d a:Nat):Prop:=a&&&d=a
def c6 (d a:Nat):Prop:=a≠0/\a≠d
def b3 (s:Finset Nat) (keep:Bool) (a:Nat):Finset Nat :=
 if keep then insert a s else s
inductive Run (d out:Nat):Nat->Finset Nat->Prop
 | done:Run d out 0 {out}
 | unary {s:Nat} {tail:Finset Nat} (a:Nat) (keep:Bool)
  (notTail:a∉tail) (fresh:b6 d a∉insert a tail)
  (useful:c6 d (b6 d a))
  (c9:Run d out s (insert (b6 d a) (b3 tail keep a))) :
  Run d out (s+1) (insert a tail)
 | binary {s:Nat} {tail:Finset Nat} (a b:Nat) (conj ka kb:Bool)
  (distinct:a≠b) (aNew:a∉tail) (bNew:b∉tail)
  (fresh:b5 d conj a b∉insert a (insert b tail))
  (useful:c6 d (b5 d conj a b))
  (c9:Run d out s (insert (b5 d conj a b) (b3 (b3 tail kb b) ka a))) :
  Run d out (s+1) (insert a (insert b tail))
inductive Read (d:Nat) (bank:List Nat):Nat->Prop
 | zero:Read d bank 0
 | full:Read d bank d
 | mem {a:Nat}:a∈bank->Read d bank a
theorem Read.old {d v:Nat} {bank:List Nat} (r:Read d bank v) (nc:c6 d v):v∈bank:=by
 cases r with
 | zero=>exact (nc.1 rfl).elim
 | full=>exact (nc.2 rfl).elim
 | mem h=>exact h
theorem Read.valid {d v:Nat} {bank:List Nat} (r:Read d bank v) (all:∀ x∈bank,g5 d x):g5 d v:=by
 cases r with
 | zero=>simp [g5]
 | full=>simp [g5]
 | mem hv=>exact all _ hv
theorem gg (d a b:Nat) (conj:Bool):g5 d (b5 d conj a b):=by
 cases conj <;> simp [g5,b5,Nat.and_assoc,Nat.and_self]
theorem gr (d a:Nat):g5 d (b6 d a):=by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [g5,b6,Nat.testBit_and,Nat.testBit_xor]
 cases d.testBit i <;> cases a.testBit i <;> decide
theorem cb {d a:Nat} (nc:c6 d (b6 d a)):c6 d a:=by
 constructor
 · intro e
   apply nc.2
   simp [e,b6]
 · intro e
   apply nc.1
   simp [e,b6]
private theorem gl (d a:Nat):(d|||a)&&&d=d:=by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [Nat.testBit_and,Nat.testBit_or]
 cases d.testBit i <;> simp
theorem cp {d a b:Nat} (cmp:Bool) (ha:g5 d a) (hb:g5 d b):c6 d (b5 d cmp a b)->a=0\/a=d\/b=0\/b=d\/a=b->b5 d cmp a b=a\/b5 d cmp a b=b:=by
 unfold g5 at ha hb
 intro nc h
 rcases h with h | h | h | h | h
 · subst a
   cases cmp
   · exact Or.inr (by simpa [b5] using hb)
   · exact (nc.1 (by simp [b5])).elim
 · subst a
   cases cmp
   · exact (nc.2 (by simp [b5,gl])).elim
   · exact Or.inr (by rw [b5,if_pos rfl,Nat.and_comm d b,hb,hb])
 · subst b
   cases cmp
   · exact Or.inl (by simpa [b5] using ha)
   · exact (nc.1 (by simp [b5])).elim
 · subst b
   cases cmp
   · exact (nc.2 (by simp [b5,Nat.or_comm a d,gl])).elim
   · exact Or.inl (by simpa [b5] using ha)
 · subst b
   cases cmp <;> exact Or.inl (by simpa [b5] using ha)
inductive Step (d:Nat) (old:List Nat):Nat->Prop
 | existing {a:Nat}:Read d old a->Step d old a
 | unary {a:Nat}:Read d old a->Step d old (b6 d a)
 | binary {a b:Nat} (conj:Bool):Read d old a->Read d old b->Step d old (b5 d conj a b)
theorem Step.valid {d z:Nat} {bank:List Nat} (h:Step d bank z) (all:∀ x∈bank,g5 d x):g5 d z:=by
 cases h with
 | existing a=>exact a.valid all
 | unary a=>exact gr _ _
 | binary conj a b=>exact gg _ _ _ _
private theorem gk {S:Finset Nat} {a z:Nat} (hz:z∈S) (ha:a≠z):b3 ((S.erase z).erase a) (decide (a∈S)) a=S.erase z:=by
 ext x
 by_cases i:a∈S
 · by_cases e:x=a
   · subst x
     simp [b3,i,ha]
   · simp [b3,i,e]
 · have no:a∉S.erase z:=fun hm=>i (Finset.mem_of_mem_erase hm)
   simp [b3,i,Finset.erase_eq_of_notMem no]
theorem pull {d b4 z s:Nat} {bank:List Nat} {S:Finset Nat} (all:∀ a∈bank,g5 d a) (h:Step d bank z) (contains:∀ x∈S,x∈z :: bank) (nz:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=s+1/\(∀ x∈R,x∈bank)/\(∀ x∈R,c6 d x)/\Run d b4 q R:=by
 by_cases old:z∈bank
 · exact ⟨s,S,by omega,fun x hx=>by
    rcases List.mem_cons.mp (contains x hx) with rfl | hm
    · exact old
    · exact hm,nz,run⟩
 by_cases active:z∈S
 · have useful:=nz z active
   have prev (w:Nat) (hw:w∈S.erase z):w∈bank:=by
    rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
    · exact ((Finset.mem_erase.mp hw).1 eq).elim
    · exact hm
   cases h with
   | existing r=>exact (old (r.old useful)).elim
   | unary r =>
    rename_i a
    have nna:=cb useful
    have ma:=r.old nna
    have az:a≠b6 d a:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp ma)
    let R:=(S.erase (b6 d a)).erase a
    refine ⟨s+1,insert a R,le_rfl,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hi
      · exact ma
      · exact prev x (Finset.mem_of_mem_erase hi)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hi
      · exact nna
      · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    · refine Run.unary a (decide (a∈S)) (by simp [R]) (by simp [R,Ne.symm az]) useful ?_
      rw [show b3 R (decide (a∈S)) a=S.erase (b6 d a) from gk active az,
       Finset.insert_erase active]
      exact run
   | binary cmp ra rb =>
    rename_i a b
    have va:=ra.valid all
    have vb:=rb.valid all
    have clean:¬ (a=0\/a=d\/b=0\/b=d\/a=b):=by
     intro hs
     rcases cp cmp va vb useful hs with eq | eq
     · have na:c6 d a:=eq▸useful
       exact old (eq.symm▸ra.old na)
     · have nb:c6 d b:=eq▸useful
       exact old (eq.symm▸rb.old nb)
    push Not at clean
    have ma:=ra.old ⟨clean.1,clean.2.1⟩
    have mb:=rb.old ⟨clean.2.2.1,clean.2.2.2.1⟩
    let r:=b5 d cmp a b
    have an:a≠r:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp ma)
    have bn:b≠r:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp mb)
    let R:=((S.erase r).erase a).erase b
    refine ⟨s+1,insert a (insert b R),le_rfl,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hm
      · exact ma
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact mb
      exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hm
      · exact ⟨clean.1,clean.2.1⟩
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact ⟨clean.2.2.1,clean.2.2.2.1⟩
      exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
    · refine Run.binary a b cmp (decide (a∈S)) (decide (b∈S))
       clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R,r,Ne.symm an,Ne.symm bn]) useful ?_
      change Run d b4 s (insert r (b3 (b3 R (decide (b∈S)) b) (decide (a∈S)) a))
      have restoreB:b3 R (decide (b∈S)) b=(S.erase r).erase a:=by
       by_cases hb:b∈S
       · have hb':b∈(S.erase r).erase a :=
          Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2,Finset.mem_erase.mpr ⟨bn,hb⟩⟩
         rw [b3,if_pos (by simpa only [decide_eq_true_eq] using hb)]
         exact Finset.insert_erase hb'
       · have absent:b∉(S.erase r).erase a:=fun hm=>hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
         simp [b3,hb,R,Finset.erase_eq_of_notMem absent]
      rw [restoreB,gk active an,Finset.insert_erase active]
      exact run
 · refine ⟨s,S,by omega,fun x hx => ?_,nz,run⟩
   rcases List.mem_cons.mp (contains x hx) with eq | h
   · exact (active (eq▸hx)).elim
   · exact h
end b0
namespace b0
theorem Run.agree {d out s:Nat} {ws:Finset Nat} (run:Run d out s ws) (p n:Nat) (pd:d.testBit p=d.testBit n) (agree:∀ w∈ws,w.testBit p=w.testBit n):out.testBit p=out.testBit n:=by
 induction run with
 | done=>exact agree _ (Finset.mem_singleton_self _)
 | unary a keep an fresh good c9 ih =>
  apply ih
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · have h:=agree a (Finset.mem_insert_self _ _)
    simp only [b6,Nat.testBit_xor,Nat.testBit_and,pd,h]
  · apply agree
    cases keep
    · exact Finset.mem_insert_of_mem hz
    · exact hz
 | binary a b conj ka kb ab an bn fresh good c9 ih =>
  apply ih
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · have ha:=agree a (Finset.mem_insert_self _ _)
    have hb:=agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases conj <;> simp [b5,Nat.testBit_and,Nat.testBit_or,pd,ha,hb]
  · apply agree
    cases ka <;> cases kb <;> simp only [b3,Bool.false_eq_true,ite_false,ite_true] at hz
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    · exact Finset.mem_insert_of_mem hz
    · rcases Finset.mem_insert.mp hz with rfl | ht
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
    · exact hz
inductive f5 (d:Nat) (h5:List Nat):Nat->List Nat->Prop
 | raw:f5 d h5 0 h5
 | step {p:Nat} {bank:List Nat} {z:Nat} :
  f5 d h5 p bank->Step d bank z->f5 d h5 (p+1) (z :: bank)
theorem f5.valid {d p:Nat} {h5 bank:List Nat} (h:f5 d h5 p bank) (raw:∀ z∈h5,g5 d z):∀ x∈bank,g5 d x:=by
 induction h with
 | raw=>exact raw
 | step _ new ih =>
  intro z hz
  rcases List.mem_cons.mp hz with rfl | inBank
  · exact new.valid ih
  · exact ih _ inBank
theorem f5.reduce {d p s b4:Nat} {h5 bank:List Nat} {S:Finset Nat} (h:f5 d h5 p bank) (raw:∀ z∈h5,g5 d z) (active:∀ x∈S,x∈bank) (nontrivial:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=p+s/\(∀ x∈R,x∈h5)/\Run d b4 q R:=by
 induction h generalizing s S with
 | raw=>exact ⟨s,S,by simp,active,run⟩
 | step prev new ih =>
  obtain ⟨q,R,cost,support,nt,short⟩ :=
   pull (prev.valid raw) new active nontrivial run
  obtain ⟨r,T,smaller,atRoot,final⟩:=ih support nt short
  exact ⟨r,T,by omega,atRoot,final⟩
end b0
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def d6 (d:Nat) (w:List Nat) (g:Gate):Nat :=
 match g.op,g.inputs with
 | .and,[]=>d
 | .or,[]=>0
 | .not,l=>b6 d (w.getD (l.headD w.length) 0)
 | .and,[i]=>w.getD i 0
 | .or,[i]=>w.getD i 0
 | .and,i :: j :: _=>b5 d true (w.getD i 0) (w.getD j 0)
 | .or,i :: j :: _=>b5 d false (w.getD i 0) (w.getD j 0)
 | _,_=>0
private theorem h6 (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (i:Nat):Read d bank (w.getD i 0):=by
 by_cases hi:i < w.length
 · rw [List.getD_eq_getElem _ _ hi]
   exact .mem (inBank _ (List.getElem_mem _))
 · rw [List.getD_eq_default _ _ (by omega)]
   exact .zero
theorem cn (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (g:Gate):Step d bank (d6 d w g):=by
 cases op:g.op
 all_goals try exact .existing .zero
 case and =>
  rcases h:g.inputs with _ | ⟨i,_ | ⟨j,js⟩⟩
  · simpa [d6,op,h] using (Step.existing Read.full:Step d bank d)
  · simpa [d6,op,h] using Step.existing (h6 d inBank i)
  · simpa [d6,op,h] using Step.binary true (h6 d inBank i) (h6 d inBank j)
 case or =>
  rcases h:g.inputs with _ | ⟨i,_ | ⟨j,js⟩⟩
  · simpa [d6,op,h] using (Step.existing Read.zero:Step d bank 0)
  · simpa [d6,op,h] using Step.existing (h6 d inBank i)
  · simpa [d6,op,h] using Step.binary false (h6 d inBank i) (h6 d inBank j)
 case not =>
  simpa [d6,op] using Step.unary (h6 d inBank (g.inputs.headD w.length))
 all_goals simpa [d6,op] using (Step.existing Read.zero:Step d bank 0)
def l5 (d:Nat) (gs:List Gate) (w:List Nat):List Nat :=
 gs.foldl (fun l g=>l++[d6 d l g]) w
theorem w8 (d:Nat) (raw:List Nat) (gs:List Gate):∀ {p:Nat} {w bank:List Nat},f5 d raw p bank->(∀ x∈w,x∈bank)->∃ finished,f5 d raw (p+gs.length) finished/\(∀ x∈l5 d gs w,x∈finished):=by
 induction gs with
 | nil=>intro p w bank prev supply; exact ⟨bank,by simpa using prev,supply⟩
 | cons g gs ih =>
  intro p w bank prev supply
  let out:=d6 d w g
  have step:f5 d raw (p+1) (out :: bank) := .step prev (cn d supply g)
  have kept:∀ x∈w++[out],x∈out :: bank:=by
   intro x hx
   rcases List.mem_append.mp hx with hm | h
   · exact List.mem_cons_of_mem _ (supply _ hm)
   · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
  obtain ⟨fin,ready,values⟩:=ih step kept
  refine ⟨fin,?_,values⟩
  rw [show p+(g :: gs).length=p+1 + gs.length from by simp; omega]
  exact ready
private theorem p4 (w:Option Nat) (k:Nat):(w.getD 0).testBit k=(w.map (·.testBit k)).getD false:=by
 cases w <;> simp
theorem dt (d:Nat) (g:Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (hop:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) (len:g.inputs.length<=2):(d6 d w g).testBit i=g.op.eval (g.inputs.map fun j=>(w.map (·.testBit i)).getD j false):=by
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 rcases hop with op | op | op
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d6,op,h,GateOp.eval,hi]
   · simp [d6,op,h,GateOp.eval,p4]
   · simp [d6,b5,op,h,GateOp.eval,Nat.testBit_and,hi,p4]
   · simp [h] at len
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d6,op,h,GateOp.eval]
   · simp [d6,op,h,GateOp.eval,p4]
   · simp [d6,b5,op,h,GateOp.eval,Nat.testBit_and,Nat.testBit_or,hi,p4]
   · simp [h] at len
 · cases h:g.inputs with
   | nil=>simp [d6,op,h,GateOp.eval,b6,List.getD_eq_default,hi]
   | cons a rest=>simp [d6,op,h,GateOp.eval,b6,Nat.testBit_xor,Nat.testBit_and,hi,p4]
theorem bw (d:Nat) (gs:List Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (fan:∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2):(l5 d gs w).map (·.testBit i)=(⟨gs,0⟩:Circuit).wires (w.map (·.testBit i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih =>
  have good:=fan g List.mem_cons_self
  change (l5 d gs (w++[d6 d w g])).map (·.testBit i) =
   (⟨gs,0⟩:Circuit).wires _
  rw [ih _ (fun t ht=>fan t (List.mem_cons_of_mem _ ht))]
  simp [dt _ _ _ _ hi good.1 good.2]
end b0
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem y8 {C:Circuit} (fan:FanInTwo C) {d out k:Nat} {raw:List Nat} {q4:Fin k->List Bool} (domain:∀ i,d.testBit i=true↔i < k) (rawValid:∀ v∈raw,g5 d v) (rawBits:∀ i,raw.map (·.testBit i.val)=q4 i) (b4:∀ i,C.eval (q4 i)=out.testBit i.val) (masked:g5 d out) (nontrivial:c6 d out):∃ p S,p<=C.size/\(∀ x∈S,x∈raw)/\Run d out p S:=by
 obtain ⟨bank,arrived,supplies⟩:=w8 d raw C.gates f5.raw (fun _ h=>h)
 let root:=(l5 d C.gates raw).getD C.output 0
 have target_eq:root=out:=by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i < k
  · have step:=bw d C.gates raw i ((domain i).mpr hi) fan
    have output:=congrArg (fun ws:List Bool=>ws.getD C.output false) step
    rw [rawBits ⟨i,hi⟩] at output
    have bits:((l5 d C.gates raw).map (·.testBit i)).getD C.output false=root.testBit i:=by
     simp [root,p4]
    rw [bits] at output
    exact output.trans (b4 ⟨i,hi⟩)
  · have off:d.testBit i=false:=by
     cases e:d.testBit i
     · rfl
     · exact (hi ((domain i).mp e)).elim
    have root_masked:g5 d root:=by
     by_cases rvalid:C.output < (l5 d C.gates raw).length
     · apply arrived.valid rawValid
       apply supplies
       dsimp [root]
       rw [List.getD_eq_getElem _ _ rvalid]
       exact List.getElem_mem _
     · have zero:root=0:=List.getD_eq_default _ _ (by omega)
       simp [g5,zero]
    have both (a:Nat) (m:g5 d a):a.testBit i=false:=by
     have h:=congrArg (fun a=>a.testBit i) m
     simpa [Nat.testBit_and,off] using h.symm
    exact (both _ root_masked).trans (both _ masked).symm
 have root_member:root∈bank:=by
  by_cases rvalid:C.output < (l5 d C.gates raw).length
  · apply supplies
    dsimp [root]
    rw [List.getD_eq_getElem _ _ rvalid]
    exact List.getElem_mem _
  · have zero:root=0:=List.getD_eq_default _ _ (by omega)
    exact (nontrivial.1 (target_eq.symm.trans zero)).elim
 have active:∀ x∈({out}:Finset Nat),x∈bank:=by
  intro x hx
  rw [Finset.mem_singleton.mp hx,← target_eq]
  exact root_member
 have nc:∀ x∈({out}:Finset Nat),c6 d x:=by
  intro x hx
  exact (Finset.mem_singleton.mp hx).symm▸nontrivial
 obtain ⟨p,S,cost,atRoot,run⟩:=arrived.reduce rawValid active nc Run.done
 exact ⟨p,S,by simpa [Circuit.size] using cost,atRoot,run⟩
end b0
namespace g7.f6
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f7 (d out:Nat) (src:Finset Nat) (wire row:Nat):Prop :=
 d.testBit row=true/\∃ q,d.testBit q=true/\out.testBit row≠out.testBit q /\
  ∀ t∈src,t≠wire->t.testBit row=t.testBit q
def j5 (d out:Nat) (src:Finset Nat) (i j:Nat):Prop :=
 i≠j/\∃ x y,f7 d out src i x/\f7 d out src j x /\
  f7 d out src i y/\f7 d out src j y /\
  (i.testBit x≠i.testBit y\/j.testBit x≠j.testBit y)
def l9 (rel:Nat->Nat->Prop) (src:Finset Nat) (k:Nat):Prop :=
 ∃ c:Nat->Nat,(∀ t∈src,c t < k)/\∀ i∈src,∀ j∈src,rel i j->c i≠c j
private theorem h9 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {S k} (h:l9 R S k) (a:Nat):l9 R (insert a S) (k+1):=by
 obtain ⟨c,lt,diff⟩:=h
 refine ⟨fun i=>if i=a then k else c i,?_,?_⟩
 · intro t ht
   by_cases e:t=a
   · simp [e]
   · have mem:=(Finset.mem_insert.mp ht).resolve_left e
     simpa [e] using Nat.lt_succ_of_lt (lt t mem)
 · intro i hi j hj hrel
   by_cases x:i=a <;> by_cases y:j=a
   · subst i; subst j; exact (ir a hrel).elim
   · have mem:=(Finset.mem_insert.mp hj).resolve_left y
     simpa [x,y] using Nat.ne_of_gt (lt j mem)
   · have mem:=(Finset.mem_insert.mp hi).resolve_left x
     simpa [x,y] using Nat.ne_of_lt (lt i mem)
   · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
      j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem m0 {R Q:Nat->Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (h:l9 Q B k):l9 R A k:=by
 obtain ⟨c,lt,diff⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem jx {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ
 apply sep
 apply run.agree r q (dr.trans dq.symm)
 intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
private def bop (c a b:Bool):=if c then a&&b else a||b
private theorem d1 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem f1 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem v3 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem r7 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem j4 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
private def t3 (a:Nat) (tail:Finset Nat):=insert a tail
private def x3 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
private def h3 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
private def q2 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
private theorem h8 {d a b c ka kb tail v}:v∈q2 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q2,Finset.mem_insert,j4,or_assoc]
private theorem j7 {d a keep tail v}:v∈x3 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x3,Finset.mem_insert,j4]
private theorem r3 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j5 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j5 d out S i j):j5 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge
 obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def l3 (d a i:Nat):=if i=a then b6 d a else i
private theorem n3 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t3 a tail) i row):f7 d out (x3 d a keep tail) (l3 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h
 refine ⟨dr,q,dq,sep,?_⟩
 intro z hz ne
 rcases j7.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l3,hit])).elim
   · have base:=same a (by simp [t3]) (Ne.symm hit)
     simp [f1 dr,f1 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e
   subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l3,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _)
   intro h
   have v:=gone h.symm
   simp [kept] at v
private theorem x4 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t3 a tail) (pal:l9 (j5 d out (x3 d a keep tail)) (x3 d a keep tail) k):l9 (j5 d out (t3 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq
  subst i
  rcases j4.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t3 a tail:=by
  rcases j4.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m0 (l3 d a) _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l3,hit,x3]
   · have it:i∈tail:=(j4.mp hi).resolve_right (fun h=>hit h.2)
     exact j7.mpr (by simp [l3,hit,it])
 · intro i hi j hj edge
   apply r3 (K:=K) (l3 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l3,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l3,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l3,ua,va] using ne
   · intro u hu p sp
     exact n3 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l3,f1 sp.1,f1 sq.1] using diff
     · simpa [l3,hit] using diff
private def h7 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
private def r6 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
private theorem k7 {a b ka kb tail i}:i∈r6 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r6,j4,or_assoc]
private theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q2 d a b c ka kb tail)) (h:f7 d out (h3 a b tail) i row):f7 d out (q2 d a b c ka kb tail) (h7 d a b c i) row/\(h7 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h
 have others:∀ z∈q2 d a b c ka kb tail,z≠h7 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases h8.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [h7,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [h3]) ai
      have eb:=same b (by simp [h3]) bi
      simp [d1 c dr,d1 c dq,ea,eb]
  · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
    intro eq
    subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [h7,inside])
  · subst z
    apply same b (by simp [h3])
    intro bi
    have drop:=goneB bi.symm
    simp [keep] at drop
  · subst z
    apply same a (by simp [h3])
    intro ai
    have drop:=goneA ai.symm
    simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
 have change:=jx c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [h3]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h7,d1 c dr,d1 c dq,←eb] using change
   have fact:=v3 c _ _ _ g
   exact ⟨by simpa [h7,d1 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [h3]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h7,d1 c dr,d1 c dq,←ea] using change
     have fact:=r7 c _ _ _ g
     exact ⟨by simpa [h7,d1 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h7,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
private theorem v7 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉h3 a b tail) (c9:Run d out s (q2 d a b c ka kb tail)) (pal:l9 (j5 d out (q2 d a b c ka kb tail)) (q2 d a b c ka kb tail) k):l9 (j5 d out (h3 a b tail)) (r6 a b ka kb tail) k:=by
 let K:=r6 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈h3 a b tail:=by
  rcases k7.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [h3,eb]
  · simp [h3,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases k7.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases k7.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
  · exact (bn ti).elim
  · exact dropped
  · exact (ab ea.symm).elim
 have other (v w:Nat) (hv:v∈K) (ne:v≠w) (vi:v=a\/v=b)
  (wi:w=a\/w=b) {r} (sv:f7 d out (h3 a b tail) v r):w.testBit r=c:=by
  have tr:=f9 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m0 (h7 d a b c) _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [h7,inside,q2]
   · have ti:i∈tail:=by
      rcases k7.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact h8.mpr (by simp [h7,inside,ti])
 · intro i hi j hj edge
   apply r3 (K:=K) (h7 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
       have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [h7,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [h7,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [h7,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1
     have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1
     simpa [ep,eq] using neq
inductive l2 (d out:Nat):Nat->Finset Nat->Prop
 | done:l2 d out 0 {out}
 | unary {b tail} (a:Nat) (keep:Bool) (an:a∉tail)
  (fresh:b6 d a∉insert a tail) (useful:c6 d (b6 d a))
  (c9:l2 d out b (insert (b6 d a) (b3 tail keep a))) :
  l2 d out b (insert a tail)
 | binary {n tail} (a b:Nat) (c ka kb:Bool) (ab:a≠b) (an:a∉tail) (bn:b∉tail)
  (fresh:b5 d c a b∉insert a (insert b tail)) (useful:c6 d (b5 d c a b))
  (c9:l2 d out n (insert (b5 d c a b) (b3 (b3 tail kb b) ka a))) :
  l2 d out (n+1) (insert a (insert b tail))
theorem l2.oldRun {d out n S} (h:l2 d out n S):∃ s,Run d out s S:=by
 induction h with
 | done=>exact ⟨0,.done⟩
 | unary a keep an fresh u _ ih =>
  obtain ⟨s,run⟩:=ih
  exact ⟨s+1,.unary a keep an fresh u run⟩
 | binary a b c ka kb ab an bn fresh u _ ih =>
  obtain ⟨s,run⟩:=ih
  exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
private theorem n4 (d out:Nat) (S:Finset Nat):∀ i,¬j5 d out S i i :=
 fun _ h=>h.1 rfl
theorem l2.color {d out b S} (h:l2 d out b S):∃ k,l9 (j5 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_⟩,by simp⟩
  intro i hi j hj e
  have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
  exact (e.1 eq).elim
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih
  have hcore:=x4 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t3,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h9 (n4 _ _ _) hcore a
      simpa [t3,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih
  obtain ⟨s,run⟩:=c9.oldRun
  have hcore:=v7 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [h3,r6,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h9 (n4 _ _ _) hcore b
      simpa [h3,r6,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h9 (n4 _ _ _) hcore a
      simpa [h3,r6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=h9 (n4 _ _ _) (h9 (n4 _ _ _) hcore b) a
      simpa [h3,r6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end g7.f6
namespace c3
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open g7.f6
inductive j0 (d out:Nat):Nat->Nat->Finset Nat->Prop
 | done:j0 d out 0 0 {out}
 | unary {s u:Nat} {tail:Finset Nat} (a:Nat) (keep:Bool)
  (notTail:a∉tail) (fresh:b6 d a∉insert a tail)
  (useful:c6 d (b6 d a))
  (c9:j0 d out s u (insert (b6 d a) (b3 tail keep a))) :
  j0 d out s (u+1) (insert a tail)
 | binary {s u:Nat} {tail:Finset Nat} (a b:Nat) (conj ka kb:Bool)
  (distinct:a≠b) (aNew:a∉tail) (bNew:b∉tail)
  (fresh:b5 d conj a b∉insert a (insert b tail))
  (useful:c6 d (b5 d conj a b))
  (c9:j0 d out s u (insert (b5 d conj a b) (b3 (b3 tail kb b) ka a))) :
  j0 d out (s+1) u (insert a (insert b tail))
theorem j0.binRun {d out b u:Nat} {S:Finset Nat} (r:j0 d out b u S):l2 d out b S:=by
 induction r with
 | done=>exact .done
 | unary a k na fresh useful _ ih=>exact .unary a k na fresh useful ih
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  exact .binary a b op ka kb ne na nb fresh useful ih
theorem jj {d out s:Nat} {S:Finset Nat} (r:Run d out s S):∃ b u,b+u=s/\j0 d out b u S:=by
 induction r with
 | done=>exact ⟨0,0,rfl,.done⟩
 | unary a k na fresh useful _ ih =>
  obtain ⟨b,u,n8,run⟩:=ih
  exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  obtain ⟨bb,u,n8,run⟩:=ih
  exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem gn {d out s:Nat} {raw:List Nat} {S:Finset Nat} (r:Run d out s S) (sub:∀ w∈S,w∈raw) (essential:∀ x∈raw,∃ i j,d.testBit i=d.testBit j/\out.testBit i≠out.testBit j/\∀ w∈raw,w≠x->w.testBit i=w.testBit j):S=raw.toFinset:=by
 ext x
 simp only [List.mem_toFinset]
 refine ⟨sub x,fun xraw => ?_⟩
 by_contra missing
 obtain ⟨i,j,dom,diff,other⟩:=essential x xraw
 exact diff (r.agree i j dom (fun w hw=>other w (sub w hw) (fun eq=>missing (eq▸hw))))
def b2:List Nat->Bool
 | []=>true
 | [_]=>true
 | a :: b :: rest=>Nat.blt a b&&b2 (b :: rest)
theorem y2 {a b:Nat} (h:Nat.blt a b=true):a < b:=Nat.le_of_ble_eq_true h
theorem kf {a b:Nat} (h:Nat.ble a b=true):a<=b:=Nat.le_of_ble_eq_true h
theorem v0 {l:List Nat} (h:(!l.isEmpty)=true):l≠[]:=by
 cases l <;> simp at h ⊢
private theorem d7 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):∀ x∈l,a < x:=by
 induction l generalizing a with
 | nil=>intro x hx; cases hx
 | cons b rest ih =>
  simp only [b2,Bool.and_eq_true] at h
  have hab:a < b:=y2 h.1
  intro x hx
  cases List.mem_cons.mp hx with
  | inl eq=>subst eq; exact hab
  | inr mem=>exact Nat.lt_trans hab (ih h.2 x mem)
theorem d0 {l:List Nat} (h:b2 l=true):l.Nodup:=by
 induction l with
 | nil=>exact List.nodup_nil
 | cons a rest ih =>
  cases rest with
  | nil=>exact List.nodup_cons.mpr ⟨by simp,List.nodup_nil⟩
  | cons b tail =>
   have hlt:=d7 h
   simp only [b2,Bool.and_eq_true] at h
   exact List.nodup_cons.mpr ⟨fun mem=>Nat.lt_irrefl a (hlt a mem),ih h.2⟩
theorem f3 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):b2 l=true:=by
 cases l with
 | nil=>rfl
 | cons b rest=>simp only [b2,Bool.and_eq_true] at h; exact h.2
theorem f0 {a:Nat} {l:List Nat} (hlt:∀ x∈l,a < x) (hl:b2 l=true):b2 (a :: l)=true:=by
 cases l with
 | nil=>rfl
 | cons b rest =>
  have hab:a < b:=hlt b (List.mem_cons_self ..)
  have hblt:Nat.blt a b=true:=Nat.ble_eq_true_of_le hab
  simp [b2,hblt,hl]
def c8:List Nat->Nat->List Nat
 | [],_=>[]
 | w :: ws,m=>match Nat.beq m 0 with | true=>[] | false=>match Nat.beq (Nat.land m 1) 1 with | true=>w :: c8 ws (Nat.shiftRight m 1) | false=>c8 ws (Nat.shiftRight m 1)
theorem g8 {ws:List Nat} {m:Nat}:∀ x∈c8 ws m,x∈ws:=by
 induction ws generalizing m with
 | nil=>intro x hx; cases hx
 | cons w ws ih =>
  intro x hx
  simp only [c8] at hx
  split at hx
  · cases hx
  · split at hx
    · cases List.mem_cons.mp hx with
      | inl h=>subst h; exact List.mem_cons_self ..
      | inr h=>exact List.mem_cons_of_mem w (ih x h)
    · exact List.mem_cons_of_mem w (ih x hx)
theorem g3 {ws:List Nat} {m:Nat} (h:b2 ws=true):b2 (c8 ws m)=true:=by
 induction ws generalizing m with
 | nil=>rfl
 | cons w ws ih =>
  simp only [c8]
  split
  · rfl
  · split
    · apply f0
      · intro x hx; exact d7 h x (g8 x hx)
      · exact ih (f3 h)
    · exact ih (f3 h)
def full:Nat:=18446744073709551615
def b4:Nat:=12302516365513740608
def h5:List Nat:=[12297829382473034410,14757395258967641292,17361641481138401520,
 18374966859414961920,18446462603027742720,18446744069414584320]
def q4 (r:Fin 64):List Bool:=List.ofFn (fun i:Fin 6=>r.val.testBit i.val)
private theorem dom:∀ i,full.testBit i=true↔i < 64:=by
 intro i
 have mask:full=2^64 - 1:=by decide
 rw [mask,Nat.testBit_two_pow_sub_one]
 simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem jr {C:Circuit} (fan:FanInTwo C) (rep:∀ i:Fin 64,C.eval (q4 i)=b4.testBit i.val):∃ b u,b+u<=C.size/\j0 full b4 b u h5.toFinset:=by
 have rawValid:∀ x∈h5,g5 full x:=by unfold g5; decide
 have rawBits:∀ i:Fin 64,h5.map (·.testBit i.val)=q4 i:=by decide
 obtain ⟨p,S,le,sub,run⟩:=y8 fan dom rawValid rawBits rep (by unfold g5; decide) (by unfold c6; decide)
 have ess:∀ x∈h5,∃ i j:Fin 64,b4.testBit i.val≠b4.testBit j.val /\
  ∀ w∈h5,w≠x->w.testBit i.val=w.testBit j.val:=by decide
 have equal:S=h5.toFinset:=gn run sub (fun x hx=>by
  obtain ⟨i,j,ne,other⟩:=ess x hx
  exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
 obtain ⟨b,u,c,r⟩:=jj run
 exact ⟨b,u,by omega,equal▸r⟩
end c3
namespace c3
open b0
def f4 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>if w<=h then w :: h :: t else h :: f4 w t
private theorem cm {w x:Nat} (l:List Nat):x∈f4 w l↔x=w\/x∈l:=by
 induction l with
 | nil=>simp [f4]
 | cons h t ih =>
  by_cases le:w<=h
  · simp [f4,le]
  · simp [f4,le,ih,or_comm,or_left_comm]
def c9 (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 f4 w (l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)))
theorem w7 {l w a b ka kb x}:x∈c9 l w a b ka kb↔x=w\/(x∈l/\(x≠a\/ka=true)/\(x≠b\/kb=true)):=by
 simp [c9,cm,Bool.and_eq_true,Bool.or_eq_true,and_assoc]
private theorem hy {S:Finset Nat} {l:List Nat} {a w:Nat} {keep:Bool} (eq:l.toFinset=insert a S) (missing:a∉S):(c9 l w a a keep keep).toFinset=insert w (b0.b3 S keep a):=by
 ext x
 rw [List.mem_toFinset,w7,← List.mem_toFinset,eq]
 cases keep <;> by_cases same:x=a <;> simp_all [b0.b3]
private theorem hn {S:Finset Nat} {l:List Nat} {a b w:Nat} {ka kb:Bool} (eq:l.toFinset=insert a (insert b S)) (ne:a≠b) (na:a∉S) (nb:b∉S):(c9 l w a b ka kb).toFinset=insert w (b0.b3 (b0.b3 S kb b) ka a):=by
 ext x
 rw [List.mem_toFinset,w7,← List.mem_toFinset,eq]
 cases ka <;> cases kb <;> by_cases sa:x=a <;> by_cases sb:x=b <;>
  simp_all [b0.b3,or_comm,or_left_comm]
private theorem hg (l:List Nat) (w a b:Nat) (ka kb:Bool):c9 l w b a kb ka=c9 l w a b ka kb:=by
 simp only [c9,Bool.and_comm]
private theorem fl (d a b:Nat) (op:Bool):b5 d op b a=b5 d op a b:=by
 cases op <;> simp [b5,Nat.and_comm,Nat.or_comm]
def d8 (d:Nat) (l:List Nat) (z:Nat):=z != 0&&z != d && !l.contains z
private theorem fw {d z} {l:List Nat} (nc:c6 d z) (new:z∉l.toFinset):d8 d l z=true:=by
 have h:z∉l:=by simpa using new
 simp [d8,h,nc.1,nc.2]
def g0:=[false,true]
def m1 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>match Nat.ble w h with | true=>w :: h :: t | false=>h :: m1 w t
theorem cc (w:Nat) (l:List Nat):m1 w l=f4 w l:=by
 induction l with
 | nil=>rfl
 | cons h t ih =>
  simp only [m1,f4]
  cases hb:Nat.ble w h with
  | true =>
   have hle:w<=h:=Nat.le_of_ble_eq_true hb
   simp [hle]
  | false =>
   have hnle:¬(w<=h):=fun hle=>by have:=Nat.ble_eq_true_of_le hle; simp [hb] at this
   simp [hnle,ih]
def m3 (a b:Nat) (ka kb:Bool):List Nat->List Nat
 | []=>[]
 | v :: vs =>
  match (ka || !Nat.beq v a)&&(kb || !Nat.beq v b) with
  | true=>v :: m3 a b ka kb vs
  | false=>m3 a b ka kb vs
theorem cj (a b:Nat) (ka kb:Bool) (l:List Nat):m3 a b ka kb l=l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)):=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have h1:(ka || !Nat.beq v a)=((v != a)||ka):=by
   have:(v != a) = !Nat.beq v a:=rfl
   rw [this,Bool.or_comm]
  have h2:(kb || !Nat.beq v b)=((v != b)||kb):=by
   have:(v != b) = !Nat.beq v b:=rfl
   rw [this,Bool.or_comm]
  simp only [m3,List.filter_cons,h1,h2]
  cases ((v != a)||ka)&&((v != b)||kb) <;> simp [ih]
def gh (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 m1 w (m3 a b ka kb l)
theorem dc (l:List Nat) (w a b:Nat) (ka kb:Bool):gh l w a b ka kb=c9 l w a b ka kb:=by
 simp [gh,c9,cc,cj]
def n9 (z:Nat):List Nat->Bool
 | []=>false
 | v :: vs=>match Nat.beq z v with | true=>true | false=>n9 z vs
theorem ch (z:Nat) (l:List Nat):n9 z l=l.contains z:=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have hbeq:(z==v)=Nat.beq z v:=rfl
  simp only [n9,List.contains_cons,hbeq]
  cases Nat.beq z v <;> simp [ih]
def l1 (d:Nat) (l:List Nat) (z:Nat):Bool :=
 match Nat.beq z 0 with
 | true=>false
 | false=>match Nat.beq z d with
  | true=>false
  | false => !n9 z l
theorem m4 (d:Nat) (l:List Nat) (z:Nat):l1 d l z=d8 d l z:=by
 have h0:(z != 0) = !Nat.beq z 0:=rfl
 have hd:(z != d) = !Nat.beq z d:=rfl
 simp only [l1,d8,h0,hd,ch]
 cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
private theorem bt {z x:Nat} {l:List Nat} (h:x∈f4 z l):x=z\/x∈l:=by
 induction l with
 | nil=>simp [f4] at h; exact Or.inl h
 | cons a t ih =>
  simp only [f4] at h
  split at h
  · cases List.mem_cons.mp h with
    | inl e=>exact Or.inl e
    | inr m=>exact Or.inr m
  · cases List.mem_cons.mp h with
    | inl e=>exact Or.inr (e▸List.mem_cons_self ..)
    | inr m =>
     cases ih m with
     | inl e=>exact Or.inl e
     | inr mt=>exact Or.inr (List.mem_cons_of_mem _ mt)
theorem r4 {z:Nat} {l:List Nat} (hl:b2 l=true) (hni:z∉l):b2 (f4 z l)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [f4]
  split
  · rename_i hle
    have hne:z≠a:=fun e=>hni (e▸List.mem_cons_self ..)
    have hlt:z < a:=Nat.lt_of_le_of_ne hle hne
    apply f0 _ hl
    intro x hx
    cases List.mem_cons.mp hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact Nat.lt_trans hlt (d7 hl x m)
  · rename_i hnle
    have hlt:a < z:=Nat.lt_of_not_le hnle
    have ht_ni:z∉t:=fun m=>hni (List.mem_cons_of_mem _ m)
    apply f0 _ (ih (f3 hl) ht_ni)
    intro x hx
    cases bt hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact d7 hl x m
theorem x9 (p:Nat->Bool) {l:List Nat} (hl:b2 l=true):b2 (l.filter p)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.filter_cons]
  split
  · apply f0 _ (ih (f3 hl))
    intro x hx
    exact d7 hl x (List.mem_filter.mp hx).1
  · exact ih (f3 hl)
theorem z8 {ws:List Nat} {z a b:Nat} {ka kb:Bool} (hl:b2 ws=true) (hz:z∉ws):b2 (c9 ws z a b ka kb)=true :=
 r4 (x9 _ hl) (fun hm=>hz (List.mem_filter.mp hm).1)
theorem m6 {d z:Nat} {l:List Nat} (h:d8 d l z=true):z∉l:=by
 simp only [d8,Bool.and_eq_true,Bool.not_eq_true'] at h
 intro hm
 have hc:l.contains z=true:=List.contains_iff_mem.mpr hm
 rw [hc] at h
 cases h.2
private theorem bd (b:Bool):b∈g0:=by cases b <;> decide
def p1 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a =>
  let z:=b6 d a
  if d8 d l z then g0.map (fun k=>c9 l z a a k k) else []
def l0 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a=>l.flatMap fun b =>
  if b < a then g0.flatMap (fun op =>
   let z:=b5 d op a b
   if d8 d l z then g0.flatMap (fun ka=>g0.map (fun kb=>c9 l z a b ka kb))
   else []) else []
private theorem jy {d l a} (ha:a∈l) (k:Bool) (pass:d8 d l (b6 d a)=true):c9 l (b6 d a) a a k k∈p1 d l:=by
 apply List.mem_flatMap.mpr
 refine ⟨a,ha,?_⟩
 simp only [pass,if_true]
 exact List.mem_map.mpr ⟨k,bd k,rfl⟩
private theorem fv {d l a b} (ha:a∈l) (hb:b∈l) (lt:b<a) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l0 d l:=by
 apply List.mem_flatMap.mpr
 refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
 simp only [lt,if_true]
 apply List.mem_flatMap.mpr
 refine ⟨op,bd op,?_⟩
 simp only [pass,if_true]
 exact List.mem_flatMap.mpr ⟨ka,bd ka,List.mem_map.mpr ⟨kb,bd kb,rfl⟩⟩
private theorem kg {d l a b} (ha:a∈l) (hb:b∈l) (ne:a≠b) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l0 d l:=by
 rcases Nat.lt_or_gt_of_ne ne with lt|lt
 · have h:=fv (d:=d) hb ha lt op kb ka (by simpa only [fl d a b] using pass)
   rwa [fl d a b,hg] at h
 · exact fv ha hb lt op ka kb pass
theorem jc {d out b u:Nat} {S:Finset Nat} {l:List Nat} (r:j0 d out b u S) (repr:l.toFinset=S):(b=0/\u=0/\l.toFinset={out})\/(∃ u',u=u'+1/\∃ t∈p1 d l,j0 d out b u' t.toFinset)\/(∃ b',b=b'+1/\∃ t∈l0 d l,j0 d out b' u t.toFinset):=by
 cases r with
 | done=>exact Or.inl ⟨rfl,rfl,repr⟩
 | unary a k na fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fw nc (repr▸fresh)
  exact Or.inr (Or.inl ⟨_,rfl,_,jy ha k pass,(hy repr na).symm▸run⟩)
 | binary a b op ka kb ne na nb fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have hb:b∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fw nc (repr▸fresh)
  exact Or.inr (Or.inr ⟨_,rfl,_,kg ha hb ne op ka kb pass,(hn repr ne na nb).symm▸run⟩)
end c3
namespace c3
structure State where
 words:List Nat
 bin:Nat
 inv:Nat
deriving BEq,DecidableEq
def c2 (d out:Nat) (s:State):Prop :=
 ∃ b u,b<=s.bin/\u<=s.inv/\j0 d out b u s.words.toFinset
def y0 (out:Nat) (s:State):Bool :=
 s.words.contains out&&s.words.all (· == out)
def n5 (d:Nat) (s:State):List State :=
 (if s.inv=0 then [] else (p1 d s.words).map fun t=>⟨t,s.bin,s.inv-1⟩) ++
 (if s.bin=0 then [] else (l0 d s.words).map fun t=>⟨t,s.bin-1,s.inv⟩)
theorem dy {d out:Nat} {s:State} (fits:c2 d out s):y0 out s=true\/∃ t∈n5 d s,c2 d out t:=by
 obtain ⟨b,u,bfit,ufit,run⟩:=fits
 rcases jc run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
 · left
   have has:out∈s.words:=by rw [← List.mem_toFinset,term.2.2]; simp
   have all (x:Nat) (hx:x∈s.words):(x==out)=true:=by
    rw [← List.mem_toFinset,term.2.2] at hx
    exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
   exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
 · right
   have nz:s.inv≠0:=by omega
   let z:State:=⟨t,s.bin,s.inv-1⟩
   refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
   · simp only [nz,ite_false]
     exact List.mem_map.mpr ⟨t,mem,rfl⟩
   · change u'<=s.inv-1
     omega
 · right
   have nz:s.bin≠0:=by omega
   let z:State:=⟨t,s.bin-1,s.inv⟩
   refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
   · simp only [nz,ite_false]
     exact List.mem_map.mpr ⟨t,mem,rfl⟩
   · change b'<=s.bin-1
     omega
end c3
namespace b7
open b0
def fx (s:Finset Nat) (r q:Nat):Prop :=
 ∀ w∈s,w.testBit r=true->w.testBit q=true
def w1 (d out:Nat) (s:Finset Nat) (nots:Nat):Prop :=
 ∃ h:Nat->Nat,(∀ r,h r < 2^nots) /\
  ∀ r q,d.testBit r=true->d.testBit q=true->fx s r q →
   h r<=h q/\(h r=h q->out.testBit r=true->out.testBit q=true)
theorem gq (d out:Nat):w1 d out {out} 0:=by
 refine ⟨fun _=>0,by simp,?_⟩
 intro r q dr dq sub
 exact ⟨le_rfl,fun _=>sub out (Finset.mem_singleton_self _)⟩
private theorem gf {s:Finset Nat} {b:Bool} {a w:Nat}:w∈b3 s b a↔w∈s\/(b=true/\w=a):=by
 cases b <;> simp [b0.b3,or_comm]
theorem fj {d out a b k:Nat} {ss:Finset Nat} {op ka kb:Bool} (prev:w1 d out (insert (b5 d op a b) (b3 (b3 ss kb b) ka a)) k):w1 d out (insert a (insert b ss)) k:=by
 obtain ⟨h,rng,prior⟩:=prev
 refine ⟨h,rng,?_⟩
 intro r q dr dq sub
 apply prior r q dr dq
 intro w hw
 rcases Finset.mem_insert.mp hw with rfl | mem
 · have A:=sub a (Finset.mem_insert_self _ _)
   have B:=sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
   cases op <;> simp [b5,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
 · rcases gf.mp mem with mem | ⟨_,rfl⟩
   · rcases gf.mp mem with base | ⟨_,rfl⟩
     · exact sub w (by simp [base])
     · exact sub _ (by simp)
   · exact sub _ (by simp)
theorem gd {d out a k:Nat} {ss:Finset Nat} {keep:Bool} (prev:w1 d out (insert (b6 d a) (b3 ss keep a)) k):w1 d out (insert a ss) (k+1):=by
 obtain ⟨h,rng,prior⟩:=prev
 let f (r:Nat):=(if a.testBit r then 2^k else 0)+h r
 refine ⟨f,?_,?_⟩
 · intro r
   have hr:=rng r
   simp only [f,pow_succ]; split <;> omega
 · intro r q dr dq sub
   have mono:=sub a (Finset.mem_insert_self _ _)
   by_cases same:a.testBit r=a.testBit q
   · have c9:fx (insert (b6 d a) (b3 ss keep a)) r q:=by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | mem
      · simp [b6,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
      · rcases gf.mp mem with h | ⟨_,rfl⟩
        · exact sub w (by simp [h])
        · exact mono
     obtain ⟨le,stable⟩:=prior r q dr dq c9
     simp only [f,same]
     exact ⟨by omega,fun eq=>stable (by omega)⟩
   · have ar:a.testBit r=false:=by cases e:a.testBit r <;> simp_all
     have aq:a.testBit q=true:=by cases e:a.testBit q <;> simp_all
     have hr:=rng r
     simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
     exact ⟨by omega,fun eq=>False.elim (by omega)⟩
def d2 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>(if out.testBit r && !out.testBit q then 1 else 0)+d2 out q rest
def k6 (d:Nat) (s:Finset Nat) (r:Nat):List Nat->Prop
 | []=>d.testBit r=true
 | q :: rest=>d.testBit r=true/\fx s r q/\k6 d s q rest
theorem w5 {d r:Nat} {s:Finset Nat} {xs:List Nat} (hc:k6 d s r xs):d.testBit r=true:=by cases xs <;> simp_all [k6]
theorem z5 {d out k r:Nat} {s:Finset Nat} {xs:List Nat} (rank:w1 d out s k) (chain:k6 d s r xs):d2 out r xs < 2^k:=by
 obtain ⟨h,rng,stable⟩:=rank
 suffices h r+d2 out r xs < 2^k by omega
 induction xs generalizing r with
 | nil=>simpa [d2] using rng r
 | cons q rest ih =>
  obtain ⟨dr,sub,tail⟩:=chain
  have sum:=ih tail
  obtain ⟨le,eq⟩:=stable r q dr (w5 tail) sub
  by_cases drop:out.testBit r=true/\out.testBit q=false
  · have ne:h r≠h q:=by intro e; have:=eq e drop.1; simp_all
    simp only [d2,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
    omega
  · have zero:(out.testBit r && !out.testBit q)=false:=by cases a:out.testBit r <;> cases b:out.testBit q <;> simp_all
    simp only [d2,zero,Bool.false_eq_true,if_false,zero_add]
    omega
end b7
namespace b7
def y9 (w r:Nat):Bool:=Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem x2 (w r:Nat):y9 w r=w.testBit r:=by
 simp [y9,Nat.testBit]; rfl
def j1 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>Nat.add (match y9 out r && !y9 out q with | true=>1 | false=>0) (j1 out q rest)
theorem s5 (out r:Nat) (xs:List Nat):j1 out r xs=d2 out r xs:=by
 induction xs generalizing r with
 | nil=>rfl
 | cons q rest ih =>
  simp only [j1,d2,x2,ih]
  cases out.testBit r && !out.testBit q <;> rfl
def bc:List Nat->Nat->Nat->Bool
 | [],_,_=>true
 | w :: ws,r,q=>(!y9 w r||y9 w q)&&bc ws r q
def x1 (d:Nat) (ws:List Nat) (r:Nat):List Nat->Bool
 | []=>y9 d r
 | q :: xs=>y9 d r&&bc ws r q&&x1 d ws q xs
def t9:List Nat->Nat->Nat->Bool
 | [],_,_=>true
 | w :: ws,r,q=>(!w.testBit r||w.testBit q)&&t9 ws r q
private theorem fz {ws:List Nat} {r q:Nat} (ok:t9 ws r q=true):∀ w∈ws,w.testBit r=true->w.testBit q=true:=by
 induction ws with
 | nil=>intro w hw; cases hw
 | cons u us ih =>
  simp only [t9,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
  intro w hw hr
  cases List.mem_cons.mp hw with
  | inl eq =>
   subst eq
   cases ok.1 with
   | inl h=>rw [h] at hr; cases hr
   | inr h=>exact h
  | inr mem=>exact ih ok.2 w mem hr
def v4 (d:Nat) (ws:List Nat) (r:Nat):List Nat->Bool
 | []=>d.testBit r
 | q :: xs=>d.testBit r&&t9 ws r q&&v4 d ws q xs
theorem dk {ws:List Nat} {r q:Nat} (ok:t9 ws r q=true):fx ws.toFinset r q:=by
 intro w hw hr
 exact fz ok w (List.mem_toFinset.mp hw) hr
theorem gb (ws:List Nat) (r q:Nat):bc ws r q=t9 ws r q:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp only [bc,t9,x2,ih]
theorem gj (d:Nat) (ws:List Nat) (r:Nat) (xs:List Nat):x1 d ws r xs=v4 d ws r xs:=by
 induction xs generalizing r with
 | nil=>simp only [x1,v4,x2]
 | cons q xs ih=>simp only [x1,v4,x2,gb,ih]
theorem fd {d:Nat} {ws:List Nat} {r:Nat} {xs:List Nat} (ok:v4 d ws r xs=true):k6 d ws.toFinset r xs:=by
 induction xs generalizing r with
 | nil=>exact ok
 | cons q xs ih =>
  simp only [v4,Bool.and_eq_true_iff] at ok
  exact ⟨ok.1.1,dk ok.1.2,ih ok.2⟩
end b7
namespace b7
open c3
theorem t5 {d out b u:Nat} {s:Finset Nat} (run:j0 d out b u s):w1 d out s u:=by
 induction run with
 | done=>exact gq _ _
 | unary _ _ _ _ _ _ ih=>exact gd ih
 | binary _ _ _ _ _ _ _ _ _ _ _ ih=>exact fj ih
theorem m9 {d out b u r:Nat} {ws xs:List Nat} (run:j0 d out b u ws.toFinset) (h:v4 d ws r xs=true):d2 out r xs < 2^u :=
 z5 (t5 run) (fd h)
end b7
namespace b7
def p0 (scope w:Nat):Bool :=
 let yes:=scope&&&w
 yes != 0&&yes != scope
private theorem ck {w:Nat} (nz:w≠0):∃ r,w.testBit r=true:=by
 by_contra! no
 apply nz
 exact Nat.eq_of_testBit_eq (fun i=>by simpa using no i)
theorem r0 {scope w:Nat} (ok:p0 scope w=true):∃ r q,scope.testBit r=true/\scope.testBit q=true/\w.testBit r≠w.testBit q:=by
 obtain ⟨yes,ne⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨r,hr⟩:=ck (bne_iff_ne.mp yes)
 rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
 have neg:∃ q,scope.testBit q=true/\w.testBit q=false:=by
  by_contra! no
  apply (bne_iff_ne.mp ne)
  apply Nat.eq_of_testBit_eq
  intro i
  cases e:scope.testBit i <;> simp_all [Nat.testBit_and]
 obtain ⟨q,hq,hv⟩:=neg
 exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def k0 (a b:Nat×Nat):Bool :=
 let shared:=a.2&&&b.2
 p0 shared a.1||p0 shared b.1
end b7
namespace b7
def m2 (mono:Bool) (pos neg:Nat):=if mono then pos^^^(pos&&&neg) else pos^^^neg
end b7
namespace b7.c4
open c3
def tile (s:Nat) (f:Nat→Nat):Nat→Nat
 | 0=>0
 | n+1=>2^s*tile s (fun x=>f (x+1)) n+f 0
theorem n7 (s:Nat) (f:Nat→Nat) (bounded:∀ k,f k < 2^s) (n a p:Nat) (hp:p<s):(tile s f n).testBit (s*a+p)=(decide (a<n)&&(f a).testBit p):=by
 induction n generalizing f a with
 | zero=>simp [tile]
 | succ n ih =>
  rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
  cases a with
  | zero=>simp [hp]
  | succ a =>
   have eq:s*(a+1)+p=s+(s*a+p):=by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
   have ge:¬ s+(s*a+p)<s:=by omega
   simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
   simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem dg (s:Nat) (f:Nat→Nat) (n w:Nat):tile s f n*w=tile s (fun x=>f x*w) n:=by
 induction n generalizing f with
 | zero=>simp [tile]
 | succ n ih =>
  simp only [tile,Nat.add_mul,Nat.mul_assoc]
  rw [ih]
def jt (s:Nat):=tile s (fun _=>1) 64
def clip (w:Nat):=w&&&full
def w3:Nat :=
 let a:=1|||(1<<<66)
 let b:=a|||(a<<<132)
 let c:=b|||(b<<<264)
 let d:=c|||(c<<<528)
 let e:=d|||(d<<<1056)
 e|||(e<<<2112)
def q6:Nat :=
 let a:=1|||(1<<<65)
 let b:=a|||(a<<<130)
 let c:=b|||(b<<<260)
 let d:=c|||(c<<<520)
 let e:=d|||(d<<<1040)
 e|||(e<<<2080)
theorem bj:w3=jt 66:=by decide +kernel
theorem z7:q6=jt 65:=by decide +kernel
def rows (w:Nat):=w3*clip w
def cg (w:Nat):=(q6*clip w)&&&w3
def cols (w:Nat):=cg w*full
private theorem s1 (w:Nat):clip w < 2^64:=Nat.and_lt_two_pow w (by decide)
private theorem dz (w r:Nat) (hr:r<64):(clip w).testBit r=w.testBit r:=by
 have f:full.testBit r=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 simp [clip,Nat.testBit_and,f]
theorem fn (w:Nat):cg w=tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64:=by
 apply Nat.eq_of_testBit_eq
 intro j
 let q:=j/66
 let p:=j % 66
 have hp:p<66:=Nat.mod_lt _ (by decide)
 have pos:66*q+p=j:=by dsimp [q,p];omega
 simp only [cg,z7,bj,jt,dg,Nat.one_mul,Nat.testBit_and]
 rw [←pos,n7 66 (fun _=>1) (by intro; decide) 64 q p hp,
  n7 66 (fun t=>if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
 by_cases hq:q<64
 · by_cases z:p=0
   · rw [z]
     have align:66*q+0=65*q+q:=by omega
     rw [align,n7 65 (fun _=>clip w) (by intro; exact lt_trans (s1 w) (by decide)) 64 q q (by omega)]
     cases h:(clip w).testBit q <;> simp [hq,h]
   · have one:(1:Nat).testBit p=false:=Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
     cases h:(clip w).testBit q <;> simp [hq,h,one]
 · simp [hq]
theorem dj (w:Nat):rows w=tile 66 (fun _=>clip w) 64:=by simp [rows,bj,jt,dg]
theorem gm (w:Nat):cols w=tile 66 (fun q=> if (clip w).testBit q then full else 0) 64:=by
 rw [cols,fn,dg]
 congr 1
 funext q
 split <;> simp
end b7.c4
namespace b7.c4
open c3
def b9:Nat:=rows b4&&&cols (full^^^b4)
theorem z4:b9=(rows b4&&&cols (full^^^b4)):=rfl
def bad (mono:Bool):List Nat->Nat
 | []=>0
 | w::ws=>m2 mono (rows w) (cols w)|||bad mono ws
def kc (mono:Bool) (ws:List Nat):Bool:=(b9&&&bad mono ws) != b9
private theorem rbit (w q p:Nat) (hq:q<64) (hp:p<66):(rows w).testBit (66*q+p)=(clip w).testBit p:=by
 rw [dj,n7 66 (fun _=>clip w) (by intro;exact lt_trans (s1 _) (by decide)) 64 q p hp]
 simp [hq]
private theorem km (w q p:Nat) (hq:q<64) (hp:p<64):(cols w).testBit (66*q+p)=w.testBit q:=by
 rw [gm,n7 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),dz _ _ hq]
 have f:full.testBit p=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
 cases h:w.testBit q <;> simp [hq,h,f]
theorem witness {mono:Bool} {ws:List Nat} (ok:kc mono ws=true):∃ p q,full.testBit p=true/\full.testBit q=true/\b4.testBit p=true/\b4.testBit q=false/\∀ w∈ws,(if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q))=false:=by
 have ne:=bne_iff_ne.mp ok
 obtain ⟨j,hj⟩:∃ j,(b9&&&bad mono ws).testBit j≠b9.testBit j:=by
  by_contra! no
  exact ne (Nat.eq_of_testBit_eq no)
 rw [Nat.testBit_and] at hj
 have h:b9.testBit j=true/\(bad mono ws).testBit j=false:=by
  cases h1:b9.testBit j <;> cases h2:(bad mono ws).testBit j <;> simp_all
 let q:=j/66
 let p:=j % 66
 have hp0:p<66:=Nat.mod_lt _ (by decide)
 have eq:66*q+p=j:=by dsimp [q,p];omega
 have hit:=h.1
 rw [←eq,z4,Nat.testBit_and,Bool.and_eq_true_iff] at hit
 have raw:=hit.1
 rw [dj,n7 66 _ (by intro; exact lt_trans (s1 _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
 have hq:=raw.1
 have hp:p<64:=by
  by_contra! ge
  have no:=Nat.testBit_lt_two_pow (x:=clip b4) (i:=p) (lt_of_lt_of_le (s1 b4) (Nat.pow_le_pow_right (by decide) ge))
  exact Bool.noConfusion (no.symm.trans raw.2)
 have dom (r:Nat) (hr:r<64):full.testBit r=true:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 have neg:=hit.2
 rw [km _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
 refine ⟨p,q,dom _ hp,dom _ hq,by simpa [dz _ _ hp] using raw.2,by simpa using neg,?_⟩
 intro w hw
 have clear {vs:List Nat} (h:(bad mono vs).testBit j=false) (inc:w∈vs) :
  (m2 mono (rows w) (cols w)).testBit j=false:=by
  induction vs with
  | nil=>simp at inc
  | cons x xs ih =>
   simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
   rcases List.mem_cons.mp inc with same|rest
   · exact same▸h.1
   · exact ih h.2 rest
 have dl:=clear h.2 hw
 rw [←eq] at dl
 cases mono <;> simp only [m2,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,km _ _ _ hq hp,dz _ _ hp] at dl ⊢ <;>
  cases a:w.testBit p <;> cases b:w.testBit q <;> simp_all
theorem gx {s:State} (ok:kc (s.inv==0) s.words=true):¬ c2 full b4 s:=by
 obtain ⟨p,q,dp,dq,op,oq,agree⟩:=witness ok
 rintro ⟨b,u,_,fit,run⟩
 by_cases h:s.inv=0
 · have eu:u=0:=by omega
   subst u
   obtain ⟨rank,bound,stable⟩:=t5 run
   have le:fx s.words.toFinset p q:=by
    intro w hw wp
    have f:=agree w (List.mem_toFinset.mp hw)
    simpa [h,wp] using f
   have eq:rank p=rank q:=by have bp:=bound p; have bq:=bound q; simp at bp bq; omega
   have cq:=(stable p q dp dq le).2 eq op
   simp_all
 · obtain ⟨_,path⟩:=run.binRun.oldRun
   have eo:=path.agree p q (dp.trans dq.symm) (by
    intro w hw
    have f:=agree w (List.mem_toFinset.mp hw)
    cases a:w.testBit p <;> cases b:w.testBit q <;> simp_all)
   simp_all
end b7.c4
namespace b7.c4
open c3 g7.f6
def p8 (stride:Nat):Nat->Nat->Nat
 | 0,x=>x
 | n+1,x =>
  let a:=p8 stride n x
  a|||(a>>>(stride*2^n))
theorem y1 {stride n x j:Nat} (hit:(p8 stride n x).testBit j=true):∃ q < 2^n,x.testBit (stride*q+j)=true:=by
 induction n generalizing j with
 | zero=>exact ⟨0,by decide,by simpa [p8] using hit⟩
 | succ n ih =>
  simp only [p8,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
  rcases hit with h|h
  · obtain ⟨q,hq,yes⟩:=ih h
    exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
  · obtain ⟨q,hq,yes⟩:=ih h
    refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
    simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def c5:Nat:=rows full&&&(rows b4^^^cols b4)
theorem br:c5=(rows full&&&(rows b4^^^cols b4)):=rfl
def c7:List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,rows w^^^cols w) :: c7 ws
theorem y7 (ws:List Nat):c7 ws=ws.map (fun w=>(w,rows w^^^cols w)):=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp [c7,ih]
def d9 (i:Nat):List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>if p.1==i then d9 i ps else p.2|||d9 i ps
def f2 (ds:List (Nat×Nat)) (i:Nat) :=
 p8 66 6 (c5^^^(c5&&&d9 i ds))&&&full
private theorem jf {w i p val:Nat} {ds:List (Nat×Nat)} (mem:(w,val)∈ds) (ne:w≠i) (h:val.testBit p=true):(d9 i ds).testBit p=true:=by
 induction ds with
 | nil=>cases mem
 | cons cur tail ih =>
  cases List.mem_cons.mp mem with
  | inl eq =>
   subst eq
   have hne:(w==i)=false:=beq_false_of_ne ne
   simp [d9,hne,Nat.testBit_or,h]
  | inr later =>
   simp only [d9]
   split
   · exact ih later
   · simp only [Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem q3 {w r:Nat} {ws:List Nat} (hit:(f2 (c7 ws) w).testBit r=true):f7 full b4 ws.toFinset w r:=by
 simp only [f2,Nat.testBit_and,Bool.and_eq_true_iff] at hit
 obtain ⟨q,hq,yes⟩:=y1 hit.1
 have dom (i:Nat):full.testBit i=true↔i<64:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
  simp
 have hr:=(dom r).mp hit.2
 change q<64 at hq
 have atBit (v:Nat):(rows v).testBit (66*q+r)=v.testBit r/\(cols v).testBit (66*q+r)=v.testBit q:=by
  have bound (n:Nat):clip n < 2^64:=Nat.and_lt_two_pow _ (by decide)
  constructor
  · rw [dj,n7 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
    simp [hq,clip,Nat.testBit_and,hit.2]
  · rw [gm,n7 66 _ (by intro;split <;> decide) 64 q r (by omega)]
    cases e:v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
 have good:c5.testBit (66*q+r)=true/\(d9 w (c7 ws)).testBit (66*q+r)=false:=by
  rw [Nat.testBit_xor,Nat.testBit_and] at yes
  cases a:c5.testBit (66*q+r) <;> cases b:(d9 w (c7 ws)).testBit (66*q+r) <;> simp_all
 have yesPair:=good.1
 simp only [br,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit b4).1,(atBit b4).2,hit.2,Bool.true_and] at yesPair
 refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
 · intro eq; simp [eq] at yesPair
 · intro v hv ne
   have inside:(v,rows v^^^cols v)∈c7 ws:=by
    rw [y7]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
   by_contra diff
   have d:(rows v^^^cols v).testBit (66*q+r)=true:=by
    rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
    cases a:v.testBit r <;> cases b:v.testBit q <;> simp_all
   have falseBit:=jf inside ne d
   rw [good.2] at falseBit
   contradiction
theorem p5 {i j:Nat} {ws:List Nat} (ne:i≠j) (pass:k0 (i,f2 (c7 ws) i) (j,f2 (c7 ws) j)=true):j5 full b4 ws.toFinset i j:=by
 let shared:=f2 (c7 ws) i&&&f2 (c7 ws) j
 have both (r:Nat) (h:shared.testBit r=true):f7 full b4 ws.toFinset i r/\f7 full b4 ws.toFinset j r:=by
  obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
  exact ⟨q3 x,q3 y⟩
 change p0 shared i||p0 shared j=true at pass
 rcases Bool.or_eq_true_iff.mp pass with l | h
 · obtain ⟨r,q,hr,hq,diff⟩:=r0 l
   exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
 · obtain ⟨r,q,hr,hq,diff⟩:=r0 h
   exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def h4 (ds:List (Nat×Nat)):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,f2 ds w) :: h4 ds ws
def q7 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>k0 a b&&q7 a bs
def q1:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q7 a rest&&q1 rest
private theorem t8 {a:Nat×Nat} {bs:List (Nat×Nat)} (h:q7 a bs=true):∀ b∈bs,k0 a b=true:=by
 induction bs with
 | nil=>intro b hb; cases hb
 | cons b bs ih =>
  simp only [q7,Bool.and_eq_true] at h
  intro x hx
  cases List.mem_cons.mp hx with
  | inl eq=>subst eq; exact h.1
  | inr mem=>exact ih h.2 x mem
private theorem w6 {ds:List (Nat×Nat)} {vs:List Nat} {w:Nat} (hw:w∈vs):(w,f2 ds w)∈h4 ds vs:=by
 induction vs with
 | nil=>cases hw
 | cons v vs ih =>
  cases List.mem_cons.mp hw with
  | inl eq=>subst eq; exact List.mem_cons_self ..
  | inr mem=>exact List.mem_cons_of_mem _ (ih mem)
private theorem cy {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:q1 (h4 ds vs)=true):∀ i∈vs,∀ j∈vs,i < j->k0 (i,f2 ds i) (j,f2 ds j)=true:=by
 induction vs with
 | nil=>intro i hi; cases hi
 | cons v vs ih =>
  simp only [h4,q1,Bool.and_eq_true] at hp
  have hlt:=d7 hord
  intro i hi j hj hij
  cases List.mem_cons.mp hi with
  | inl ei =>
   subst ei
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; omega
   | inr mj=>exact t8 hp.1 _ (w6 mj)
  | inr mi =>
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; have:=hlt i mi; omega
   | inr mj=>exact ih (f3 hord) hp.2 i mi j mj hij
def l6 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 b2 ws&&Nat.blt (budget+2) (ws.length+vs.length) &&
  q1 (h4 (c7 ws) vs)
theorem s7 {s:State} {mask:Nat} (pass:l6 s.words mask s.bin=true):¬c2 full b4 s:=by
 simp only [l6,Bool.and_eq_true] at pass
 obtain ⟨⟨ndb,highb⟩,hp⟩:=pass
 let vs:=c8 s.words mask
 have nd:=d0 ndb
 have nvb:b2 vs=true:=g3 ndb
 have nv:=d0 nvb
 have high:s.bin+2 < s.words.length+vs.length:=y2 highb
 have included:∀ i∈vs,i∈s.words:=g8
 have covered:=cy nvb hp
 rintro ⟨b,u,hb,hu,run⟩
 obtain ⟨m,⟨c,small,proper⟩,fit⟩:=run.binRun.color
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i < j):c i≠c j:=by
  have edge:=p5 (Nat.ne_of_lt lt) (covered i hi j hj lt)
  exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (i:vs.toFinset):Fin m:=⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
 have injection:Function.Injective color:=by
  intro i j equal
  apply Subtype.ext
  have eq:=congrArg Fin.val equal
  change c i.val=c j.val at eq
  rcases lt_trichotomy i.val j.val with lt|e|gt
  · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
  · exact e
  · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
 have n8:=Fintype.card_le_of_injective _ injection
 simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at n8
 rw [List.toFinset_card_of_nodup nd] at fit
 omega
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def s0 (b u:Nat):State:=⟨h5,b,u⟩
end b7
namespace g7.f6
def y4 (d out:Nat) (S:Finset Nat) (w:Nat):Prop :=
 ∃ r q,f7 d out S w r/\f7 d out S w q/\out.testBit r=out.testBit q/\w.testBit r≠w.testBit q
namespace z3
open b0
def q8 (R:Nat->Nat->Prop) (P:Nat->Prop) (S:Finset Nat) (k:Nat) :=
 ∃ c:Nat->Nat,(∀ t∈S,c t<k)/\(∀ i∈S,∀ j∈S,R i j->c i≠c j)/\(∀ i∈S,P i->0<c i)/\0<k
private theorem h9 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {P S k} (h:q8 R P S k) (a:Nat):q8 R P (insert a S) (k+1):=by
 obtain ⟨c,lt,diff,positive,nonzero⟩:=h
 refine ⟨fun i=>if i=a then k else c i,?_,?_,?_,by omega⟩
 · intro t ht
   by_cases e:t=a
   · simp [e]
   · have mem:=(Finset.mem_insert.mp ht).resolve_left e
     simpa [e] using Nat.lt_succ_of_lt (lt t mem)
 · intro i hi j hj hrel
   by_cases x:i=a <;> by_cases y:j=a
   · subst i; subst j; exact (ir a hrel).elim
   · have mem:=(Finset.mem_insert.mp hj).resolve_left y
     simpa [x,y] using Nat.ne_of_gt (lt j mem)
   · have mem:=(Finset.mem_insert.mp hi).resolve_left x
     simpa [x,y] using Nat.ne_of_lt (lt i mem)
   · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
      j ((Finset.mem_insert.mp hj).resolve_left y) hrel
 · intro i hi mark
   by_cases eq:i=a
   · simpa [eq] using nonzero
   · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem m0 {R Q:Nat->Nat->Prop} {P V:Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (forward:∀ i∈A,P i->V (mu i)) (h:q8 Q V B k):q8 R P A k:=by
 obtain ⟨c,lt,diff,positive,nonzero⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
  fun i hi hp=>positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem jx {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ
 apply sep
 apply run.agree r q (dr.trans dq.symm)
 intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
private def bop (c a b:Bool):=if c then a&&b else a||b
private theorem d1 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem f1 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem v3 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem r7 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem j4 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
private def t3 (a:Nat) (tail:Finset Nat):=insert a tail
private def x3 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
private def h3 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
private def q2 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
private theorem h8 {d a b c ka kb tail v}:v∈q2 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q2,Finset.mem_insert,j4,or_assoc]
private theorem j7 {d a keep tail v}:v∈x3 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x3,Finset.mem_insert,j4]
private theorem r3 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j5 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j5 d out S i j):j5 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge
 obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def l3 (d a i:Nat):=if i=a then b6 d a else i
private theorem n3 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t3 a tail) i row):f7 d out (x3 d a keep tail) (l3 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h
 refine ⟨dr,q,dq,sep,?_⟩
 intro z hz ne
 rcases j7.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l3,hit])).elim
   · have base:=same a (by simp [t3]) (Ne.symm hit)
     simp [f1 dr,f1 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e
   subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l3,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _)
   intro h
   have v:=gone h.symm
   simp [kept] at v
private theorem x4 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t3 a tail) (pal:q8 (j5 d out (x3 d a keep tail)) (y4 d out (x3 d a keep tail)) (x3 d a keep tail) k):q8 (j5 d out (t3 a tail)) (y4 d out (t3 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq
  subst i
  rcases j4.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t3 a tail:=by
  rcases j4.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m0 (l3 d a) _ _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l3,hit,x3]
   · have it:i∈tail:=(j4.mp hi).resolve_right (fun h=>hit h.2)
     exact j7.mpr (by simp [l3,hit,it])
 · intro i hi j hj edge
   apply r3 (K:=K) (l3 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l3,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l3,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l3,ua,va] using ne
   · intro u hu p sp
     exact n3 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l3,f1 sp.1,f1 sq.1] using diff
     · simpa [l3,hit] using diff
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark
   refine ⟨r,q,n3 an (gone i hi) sp,n3 an (gone i hi) sq,yo,?_⟩
   by_cases hit:i=a
   · subst i
     simpa [l3,f1 sp.1,f1 sq.1] using diff
   · simpa [l3,hit] using diff
private def h7 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
private def r6 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
private theorem k7 {a b ka kb tail i}:i∈r6 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r6,j4,or_assoc]
private theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q2 d a b c ka kb tail)) (h:f7 d out (h3 a b tail) i row):f7 d out (q2 d a b c ka kb tail) (h7 d a b c i) row/\(h7 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h
 have others:∀ z∈q2 d a b c ka kb tail,z≠h7 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases h8.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [h7,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [h3]) ai
      have eb:=same b (by simp [h3]) bi
      simp [d1 c dr,d1 c dq,ea,eb]
  · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
    intro eq
    subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [h7,inside])
  · subst z
    apply same b (by simp [h3])
    intro bi
    have drop:=goneB bi.symm
    simp [keep] at drop
  · subst z
    apply same a (by simp [h3])
    intro ai
    have drop:=goneA ai.symm
    simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
 have change:=jx c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [h3]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h7,d1 c dr,d1 c dq,←eb] using change
   have fact:=v3 c _ _ _ g
   exact ⟨by simpa [h7,d1 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [h3]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h7,d1 c dr,d1 c dq,←ea] using change
     have fact:=r7 c _ _ _ g
     exact ⟨by simpa [h7,d1 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h7,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
private theorem v7 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉h3 a b tail) (c9:Run d out s (q2 d a b c ka kb tail)) (pal:q8 (j5 d out (q2 d a b c ka kb tail)) (y4 d out (q2 d a b c ka kb tail)) (q2 d a b c ka kb tail) k):q8 (j5 d out (h3 a b tail)) (y4 d out (h3 a b tail)) (r6 a b ka kb tail) k:=by
 let K:=r6 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈h3 a b tail:=by
  rcases k7.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [h3,eb]
  · simp [h3,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases k7.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases k7.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
  · exact (bn ti).elim
  · exact dropped
  · exact (ab ea.symm).elim
 have other (v w:Nat) (hv:v∈K) (ne:v≠w) (vi:v=a\/v=b)
  (wi:w=a\/w=b) {r} (sv:f7 d out (h3 a b tail) v r):w.testBit r=c:=by
  have tr:=f9 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m0 (h7 d a b c) _ _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [h7,inside,q2]
   · have ti:i∈tail:=by
      rcases k7.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact h8.mpr (by simp [h7,inside,ti])
 · intro i hi j hj edge
   apply r3 (K:=K) (h7 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
       have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [h7,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [h7,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [h7,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1
     have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1
     simpa [ep,eq] using neq
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark
   have vp:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sp
   have vq:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sq
   exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem n4 (d out:Nat) (S:Finset Nat):∀ i,¬j5 d out S i i :=
 fun _ h=>h.1 rfl
theorem dl {d out b S} (h:l2 d out b S):∃ k,q8 (j5 d out S) (y4 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
  · intro i hi j hj e
    have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  · intro i hi mark
    have eq:=Finset.mem_singleton.mp hi
    obtain ⟨r,q,_,_,same,different⟩:=mark
    exact False.elim (different (eq▸same))
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih
  have hcore:=x4 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t3,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h9 (n4 _ _ _) hcore a
      simpa [t3,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih
  obtain ⟨s,run⟩:=c9.oldRun
  have hcore:=v7 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [h3,r6,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h9 (n4 _ _ _) hcore b
      simpa [h3,r6,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h9 (n4 _ _ _) hcore a
      simpa [h3,r6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=h9 (n4 _ _ _) (h9 (n4 _ _ _) hcore b) a
      simpa [h3,r6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end z3
theorem l2.markedColor {d out b S} (run:l2 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j5 d out S i j->c i≠c j)/\(∀ i∈S,y4 d out S i->0<c i)/\m+S.card<=b+2:=by
 obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩:=z3.dl run
 exact ⟨m,c,fit,apart,pos,cost⟩
end g7.f6
namespace b7.c4
open c3 g7.f6
def j2 (m:Nat) (pos:Bool) :=
 if pos then m&&&b4 else m^^^(m&&&b4)
private theorem y5 {m i:Nat} {pos:Bool} (high:(j2 m pos).testBit i=true):m.testBit i=true/\b4.testBit i=pos:=by
 cases pos <;> cases a:m.testBit i <;> cases b:b4.testBit i <;>
  simp_all [j2,Nat.testBit_and,Nat.testBit_xor]
def p9 (w m:Nat) :=
 p0 (j2 m true) w||p0 (j2 m false) w
theorem z9 {ws:List Nat} {w:Nat} (hit:p9 w (f2 (c7 ws) w)=true):∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q/\b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
 have take (p:Bool) (pass:p0 (j2 (f2 (c7 ws) w) p) w=true) :
  ∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q /\
   b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
  obtain ⟨r,q,hr,hq,diff⟩:=r0 pass
  have a:=y5 hr
  have b:=y5 hq
  exact ⟨r,q,q3 a.1,q3 b.1,a.2.trans b.2.symm,diff⟩
 exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def g4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>p9 a.1 a.2&&q7 a rest&&g4 rest
private theorem t2 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g4 (h4 ds vs)=true):(∀ i∈vs,p9 i (f2 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k0 (i,f2 ds i) (j,f2 ds j)=true):=by
 induction vs with
 | nil=>exact ⟨(fun _ hi=>nomatch hi),(fun _ hi=>nomatch hi)⟩
 | cons v vs ih =>
  simp only [h4,g4,Bool.and_eq_true] at hp
  have hlt:=d7 hord
  have hsub:=ih (f3 hord) hp.2
  refine ⟨?_,?_⟩
  · intro i hi
    cases List.mem_cons.mp hi with
    | inl ei=>subst ei; exact hp.1.1
    | inr mi=>exact hsub.1 i mi
  · intro i hi j hj hij
    cases List.mem_cons.mp hi with
    | inl ei =>
     subst ei
     cases List.mem_cons.mp hj with
     | inl ej=>subst ej; omega
     | inr mj=>exact t8 hp.1.2 _ (w6 mj)
    | inr mi =>
     cases List.mem_cons.mp hj with
     | inl ej=>subst ej; have:=hlt i mi; omega
     | inr mj=>exact hsub.2 i mi j mj hij
def g2 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 (!vs.isEmpty)&&b2 ws&&Nat.blt (budget+1) (ws.length+vs.length) &&
  g4 (h4 (c7 ws) vs)
theorem t0 {s:State} {mask b m:Nat} {c:Nat->Nat} (bfit:b<=s.bin) (small:∀ i∈s.words.toFinset,c i < m) (proper:∀ i∈s.words.toFinset,∀ j∈s.words.toFinset,j5 full b4 s.words.toFinset i j->c i≠c j) (marked:∀ i∈s.words.toFinset,(∃ r q,f7 full b4 s.words.toFinset i r/\f7 full b4 s.words.toFinset i q/\b4.testBit r=b4.testBit q/\i.testBit r≠i.testBit q)->0<c i) (fit:m+s.words.toFinset.card<=b+2) (pass:g2 s.words mask s.bin=true):False:=by
 simp only [g2,Bool.and_eq_true] at pass
 obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩:=pass
 let vs:=c8 s.words mask
 have notEmpty:=v0 neB
 have nd:=d0 ndb
 have nvb:b2 vs=true:=g3 ndb
 have nv:=d0 nvb
 have high:s.bin+1 < s.words.length+vs.length:=y2 highb
 have included:∀ i∈vs,i∈s.words:=g8
 obtain ⟨hboth,hcov⟩:=t2 nvb hp
 have used (i:Nat) (hi:i∈vs):0<c i :=
  marked _ (List.mem_toFinset.mpr (included _ hi)) (z9 (hboth i hi))
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i<j):c i≠c j:=by
  have edge:=p5 (Nat.ne_of_lt lt) (hcov i hi j hj lt)
  exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (v:vs.toFinset):Fin (m-1):=⟨c v.val - 1,by
  have h:=List.mem_toFinset.mp v.property
  have p:=used _ h
  have q:=small _ (List.mem_toFinset.mpr (included _ h))
  omega⟩
 have injection:Function.Injective color:=by
  intro v w equal
  apply Subtype.ext
  have eq:=congrArg Fin.val equal
  change c v.val - 1=c w.val - 1 at eq
  have hv:=List.mem_toFinset.mp v.property
  have hw:=List.mem_toFinset.mp w.property
  have pv:=used _ hv
  have pw:=used _ hw
  rcases lt_trichotomy v.val w.val with l|e|r
  · exact False.elim (distinct hv hw l (by omega))
  · exact e
  · exact False.elim (distinct hw hv r (by omega))
 have n8:=Fintype.card_le_of_injective _ injection
 simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at n8
 rw [List.toFinset_card_of_nodup nd] at fit
 obtain ⟨w,hw⟩:=List.exists_mem_of_ne_nil vs notEmpty
 have positive:=small w (List.mem_toFinset.mpr (included _ hw))
 omega
theorem n0 {s:State} {mask:Nat} (pass:g2 s.words mask s.bin=true):¬c2 full b4 s:=by
 rintro ⟨b,u,fit,_,run⟩
 obtain ⟨m,c,small,apart,pos,total⟩:=run.binRun.markedColor
 exact t0 fit small apart pos total pass
def jv (w:Nat):Nat:=Nat.mul w3 (Nat.land w full)
def jw (w:Nat):Nat:=Nat.mul (Nat.land (Nat.mul q6 (Nat.land w full)) w3) full
theorem kh (w:Nat):jv w=rows w:=rfl
theorem kl (w:Nat):jw w=cols w:=rfl
def r9 (scope w:Nat):Bool :=
 let yes:=Nat.land scope w
 match Nat.beq yes 0 with
 | true=>false
 | false=>match Nat.beq yes scope with | true=>false | false=>true
private theorem bf (scope w:Nat):r9 scope w=p0 scope w:=by
 have h0:(Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0:=rfl
 have hs:(Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope:=rfl
 simp only [r9,p0]
 change (match Nat.beq (Nat.land scope w) 0 with | true=>false | false=>match Nat.beq (Nat.land scope w) scope with | true=>false | false=>true)=((Nat.land scope w != 0)&&(Nat.land scope w != scope))
 rw [h0,hs]
 cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def r1 (a b:Nat×Nat):Bool :=
 let shared:=Nat.land a.2 b.2
 r9 shared a.1||r9 shared b.1
private theorem bh (a b:Nat×Nat):r1 a b=k0 a b:=by
 simp only [r1,k0,bf]; rfl
def p3 (m:Nat) (pos:Bool):Nat :=
 match pos with | true=>Nat.land m b4 | false=>Nat.xor m (Nat.land m b4)
private theorem x5 (m:Nat) (pos:Bool):p3 m pos=j2 m pos:=by
 cases pos <;> rfl
def v5 (w m:Nat):Bool :=
 r9 (p3 m true) w||r9 (p3 m false) w
private theorem cw (w m:Nat):v5 w m=p9 w m:=by
 simp only [v5,p9,bf,x5]
def r8 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>r1 a b&&r8 a bs
private theorem z2 (a:Nat×Nat) (bs:List (Nat×Nat)):r8 a bs=q7 a bs:=by
 induction bs with
 | nil=>rfl
 | cons b bs ih=>simp only [r8,q7,bh,ih]
def s3:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>r8 a rest&&s3 rest
private theorem ff (xs:List (Nat×Nat)):s3 xs=q1 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [s3,q1,z2,ih]
def j9:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>v5 a.1 a.2&&r8 a rest&&j9 rest
private theorem w0 (xs:List (Nat×Nat)):j9 xs=g4 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [j9,g4,cw,z2,ih]
def v2 (x:Nat):Nat :=
 let a:=Nat.lor x (Nat.shiftRight x 66)
 let b:=Nat.lor a (Nat.shiftRight a 132)
 let c:=Nat.lor b (Nat.shiftRight b 264)
 let d:=Nat.lor c (Nat.shiftRight c 528)
 let e:=Nat.lor d (Nat.shiftRight d 1056)
 Nat.lor e (Nat.shiftRight e 2112)
private theorem cv (x:Nat):v2 x=p8 66 6 x:=rfl
private theorem bz (a b:Nat):a|||b=b|||a :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_comm]
private theorem p6 (a b c:Nat):(a|||b)|||c=a|||(b|||c) :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_assoc]
private theorem t6 (a b c:Nat):a|||(b|||c)=b|||(a|||c):=by
 rw [← p6,bz a b,p6]
def m7:List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>p.2|||m7 ps
private theorem m5 {i:Nat} {ds:List (Nat×Nat)} (h:∀ p∈ds,p.1≠i):d9 i ds=m7 ds:=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have hne:(p.1==i)=false:=beq_false_of_ne (h p (List.mem_cons_self ..))
  simp only [d9,m7,hne,Bool.false_eq_true,ite_false]
  rw [ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))]
def g6 (ds:List (Nat×Nat)):Prop:=∀ p∈ds,p.2=rows p.1^^^cols p.1
theorem cf (ws:List Nat):g6 (c7 ws):=by
 induction ws with
 | nil=>intro p hp; cases hp
 | cons w ws ih =>
  intro p hp
  cases List.mem_cons.mp hp with
  | inl e=>subst e; rfl
  | inr m=>exact ih p m
def bg (w:Nat):List (Nat×Nat)->List (Nat×Nat)
 | []=>[]
 | p :: ps=>match Nat.blt p.1 w with | true=>bg w ps | false=>p :: ps
private theorem dh (w:Nat) {ps:List (Nat×Nat)} (h:g6 ps):g6 (bg w ps):=by
 induction ps with
 | nil=>exact h
 | cons p ps ih =>
  simp only [bg]
  split
  · exact ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
  · exact h
def b8:List (Nat×Nat)->List Nat->Nat->Nat×List (Nat×Nat)
 | _,[],_=>(0,[])
 | pds,w :: ws,m =>
  match bg w pds with
  | (pw,pd) :: ps =>
   match Nat.beq pw w with
   | true =>
    let r:=b8 ps ws (Nat.shiftRight m 1)
    match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,pd) :: r.2) | false=>(Nat.lor r.1 pd,r.2)
   | false =>
    let d:=Nat.xor (rows w) (cols w)
    let r:=b8 ((pw,pd) :: ps) ws (Nat.shiftRight m 1)
    match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2)
  | [] =>
   let d:=Nat.xor (rows w) (cols w)
   let r:=b8 [] ws (Nat.shiftRight m 1)
   match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2)
private theorem s6 {pds:List (Nat×Nat)} (hp:g6 pds) (w:Nat) (ws:List Nat) (m:Nat):∃ pds',g6 pds'/\b8 pds (w :: ws) m=let r:=b8 pds' ws (Nat.shiftRight m 1)
 let d:=rows w^^^cols w
 match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2):=by
 have hsv:=dh w hp
 cases hsk:bg w pds with
 | nil=>exact ⟨[],(fun _ h=>nomatch h),by simp [b8,hsk]⟩
 | cons p ps =>
  rcases p with ⟨pw,pd⟩
  cases heq:Nat.beq pw w with
  | true =>
   have hpw:pw=w:=Nat.eq_of_beq_eq_true heq
   have hpd:pd=rows w^^^cols w:=by
    rw [← hpw]; exact hsv (pw,pd) (hsk▸List.mem_cons_self ..)
   exact ⟨ps,(fun q hq=>hsv q (hsk▸List.mem_cons_of_mem _ hq)),by simp [b8,hsk,heq,hpd]⟩
  | false =>
   exact ⟨(pw,pd) :: ps,(hsk▸hsv),by simp [b8,hsk,heq]⟩
private theorem bv (ws:List Nat):c8 ws 0=[]:=by
 cases ws <;> rfl
private theorem m8 {ws:List Nat} (hnd:ws.Nodup):∀ {pds:List (Nat×Nat)} (_hp:g6 pds) (m:Nat),let r:=b8 pds ws m
 r.2.map Prod.fst=c8 ws m /\
 r.1|||m7 r.2=m7 (c7 ws) /\
 ∀ i∈c8 ws m,r.1|||d9 i r.2=d9 i (c7 ws):=by
 induction ws with
 | nil =>
  intro pds _ m
  exact ⟨rfl,by simp [b8,m7,c7],fun _ hi=>nomatch hi⟩
 | cons w ws ih =>
  intro pds hp m
  obtain ⟨hw_ni,hnd_ws⟩:=List.nodup_cons.mp hnd
  obtain ⟨pds',hp',hstep⟩:=s6 hp w ws m
  obtain ⟨ih_map,ih_or,ih_ex⟩:=ih hnd_ws hp' (Nat.shiftRight m 1)
  let r':=b8 pds' ws (Nat.shiftRight m 1)
  let d:=rows w^^^cols w
  rw [hstep]
  change
   let r:=match Nat.beq (Nat.land m 1) 1 with | true=>(r'.1,(w,d) :: r'.2) | false=>(Nat.lor r'.1 d,r'.2)
   r.2.map Prod.fst=c8 (w :: ws) m /\
   r.1|||m7 r.2=m7 (c7 (w :: ws)) /\
   ∀ i∈c8 (w :: ws) m,r.1|||d9 i r.2=d9 i (c7 (w :: ws))
  cases hbit:Nat.beq (Nat.land m 1) 1 with
  | true =>
   have hm0:Nat.beq m 0=false:=by
    cases hm:Nat.beq m 0 with
    | false=>rfl
    | true=>have h0:m=0:=Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
   simp only [c8,hm0,hbit,List.map_cons,m7,c7]
   refine ⟨congrArg (w :: ·) ih_map,?_,?_⟩
   · rw [t6,ih_or]
   · intro i hi
     cases List.mem_cons.mp hi with
     | inl ei =>
      subst i
      simp only [d9,beq_self_eq_true,ite_true]
      have hni_r:∀ p∈r'.2,p.1≠w:=fun p hp' hpw =>
       hw_ni (g8 w (ih_map▸List.mem_map.mpr ⟨p,hp',hpw⟩))
      have hni_d:∀ p∈c7 ws,p.1≠w:=fun p hp' hpw=>by
       rw [y7] at hp'
       obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp'
       exact hw_ni (hpw▸hu)
      rw [m5 hni_r,m5 hni_d,ih_or]
     | inr mi =>
      have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
      have hbf:(w==i)=false:=beq_false_of_ne hne
      simp only [d9,hbf,Bool.false_eq_true,ite_false]
      rw [t6,ih_ex i mi]
  | false =>
   simp only [c7,m7]
   have hmw:c8 (w :: ws) m=c8 ws (Nat.shiftRight m 1):=by
    simp only [c8]
    cases hm0:Nat.beq m 0 with
    | true =>
     have h0:m=0:=Nat.eq_of_beq_eq_true hm0
     subst h0
     exact (bv ws).symm
    | false=>simp only [hbit]
   rw [hmw]
   refine ⟨ih_map,?_,?_⟩
   · change (r'.1|||d)|||m7 r'.2=d|||m7 (c7 ws)
     rw [bz r'.1 d,p6,ih_or]
   · intro i mi
     have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
     have hbf:(w==i)=false:=beq_false_of_ne hne
     simp only [d9,hbf,Bool.false_eq_true,ite_false]
     change (r'.1|||d)|||d9 i r'.2=d|||d9 i (c7 ws)
     rw [bz r'.1 d,p6,ih_ex i mi]
def k5 (pt out:Nat):List (Nat×Nat)->Nat×List (Nat×Nat)
 | []=>(0,[])
 | (w,d) :: rest =>
  let (suf,acc):=k5 pt (Nat.lor out d) rest
  let ex:=Nat.lor out suf
  (Nat.lor d suf,(w,Nat.land (v2 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
private theorem t4 {ins ds:List (Nat×Nat)} (hnd:(ins.map Prod.fst).Nodup):∀ {out:Nat} (_h:∀ p∈ins,out|||d9 p.1 ins=d9 p.1 ds),(k5 c5 out ins).1=m7 ins/\(k5 c5 out ins).2=h4 ds (ins.map Prod.fst):=by
 induction ins with
 | nil=>intro out _; exact ⟨rfl,rfl⟩
 | cons p rest ih =>
  rcases p with ⟨w,d⟩
  intro out h
  obtain ⟨hw_ni,hnd_r⟩:=List.nodup_cons.mp hnd
  have hrest:∀ q∈rest,(out|||d)|||d9 q.1 rest=d9 q.1 ds:=by
   intro q hq
   have hne:w≠q.1:=fun heq=>hw_ni (heq▸List.mem_map.mpr ⟨q,hq,rfl⟩)
   have hbf:(w==q.1)=false:=beq_false_of_ne hne
   have h1:=h q (List.mem_cons_of_mem _ hq)
   simp only [d9,hbf,Bool.false_eq_true,ite_false] at h1
   rw [p6,h1]
  obtain ⟨ih1,ih2⟩:=ih hnd_r hrest
  have hni_r:∀ q∈rest,q.1≠w:=fun q hq heq=>hw_ni (List.mem_map.mpr ⟨q,hq,heq⟩)
  have hex_w:out|||m7 rest=d9 w ds:=by
   have h0:=h (w,d) (List.mem_cons_self ..)
   simp only [d9,beq_self_eq_true,ite_true] at h0
   rw [← m5 hni_r,h0]
  simp only [k5,m7,h4,List.map_cons]
  change (d|||(k5 c5 (out|||d) rest).1=d|||m7 rest) /\
   ((w,v2 (c5^^^(c5&&&(out|||(k5 c5 (out|||d) rest).1)))&&&full) :: (k5 c5 (out|||d) rest).2=(w,f2 ds w) :: h4 ds (rest.map Prod.fst))
  rw [ih1,ih2,hex_w,cv]
  exact ⟨rfl,rfl⟩
def l7 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length)&&s3 (k5 pt out ins).2
def l8 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 match ins with
 | []=>false
 | _ :: _=>Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length)&&j9 (k5 pt out ins).2
private theorem x7 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l7 c5 pds ws mask budget=l6 ws mask budget:=by
 have nd:=d0 hnd
 obtain ⟨hmap,_,hex⟩:=m8 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp'
  exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t4 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l7,l6,hnd,Bool.true_and,ff,hlen,hsens,hmap]
 rfl
private theorem y3 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l8 c5 pds ws mask budget=g2 ws mask budget:=by
 have nd:=d0 hnd
 obtain ⟨hmap,_,hex⟩:=m8 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp'
  exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t4 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l8,g2,hnd,Bool.and_true,w0]
 cases hins:(b8 pds ws mask).2 with
 | nil =>
  have hmw:c8 ws mask=[]:=by rw [← hmap,hins]; rfl
  simp [hmw]
 | cons a rest =>
  have hmw:c8 ws mask=a.1 :: rest.map Prod.fst:=by rw [← hmap,hins]; rfl
  have hlen':(a :: rest).length=(a.1 :: rest.map Prod.fst).length:=by simp
  rw [hins] at hsens
  simp only [hmw,List.isEmpty_cons,Bool.not_false,Bool.true_and]
  rw [hsens,hlen']
  rfl
theorem s8 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l7 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 s7 (x7 hp hnd mask s.bin▸pass)
theorem t1 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l8 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 n0 (y3 hp hnd mask s.bin▸pass)
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem gc {b u:Nat} (run:j0 full b4 b u h5.toFinset):10<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g2 (s0 9 u).words 59 (s0 9 u).bin=true:=by
    change c4.g2 h5 59 9=true
    decide +kernel
   exact c4.n0 cert ⟨b,u,by change b<=9; omega,by rfl,run⟩
 · have bound:=m9 (r:=8) (xs:=[10,14,15]) run (by decide +kernel)
   have two:d2 b4 8 [10,14,15]=2:=by decide +kernel
   rw [two] at bound
   by_contra! small
   have cases:u=0\/u=1:=by omega
   rcases cases with zero|one <;> simp_all
theorem kd {s:Nat} (ok:HasCircuitSize 6 (fun x:Fin 6->Bool=>b4.testBit (tableIndex x)) s):∃ b u,b+u<=s/\10<=b/\2<=u/\j0 full b4 b u h5.toFinset:=by
 obtain ⟨C,fan,size,eval⟩:=ok
 have sampleTarget:∀ r:Fin 64,b4.testBit (tableIndex (fun i:Fin 6=>r.val.testBit i.val))=b4.testBit r.val:=by decide
 have rep (i:Fin 64):C.eval (q4 i)=b4.testBit i.val :=
  (eval _).trans (sampleTarget i)
 obtain ⟨b,u,total,run⟩:=jr fan rep
 obtain ⟨binMin,notMin⟩:=gc run
 exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end b7
namespace b7.dd
open c3
open b0
def mask (mode:Bool) (w:Nat):=m2 mode (c4.rows w) (c4.cols w)
def bank (mode:Bool) (ws:List Nat):=ws.map (fun w=>(w,mask mode w))
def rest (ds:List (Nat×Nat)) (a b:Nat):=ds.filter (fun p=>p.1 != a&&p.1 != b)
def k8 (ds:List (Nat×Nat)):=ds.foldr (fun p r=>p.2|||r) 0
def w4 (pred:Bool) (x:Nat):=if pred then x else 0
def n8 (n:Nat) (a b:Nat) (ka kb:Bool):=n+1+(ka&&(a != b||kb)).toNat+(kb&&a != b).toNat
theorem dm {s:State} (pos:c2 full b4 s):s.words.toFinset.card<=s.bin+1:=by
 obtain ⟨b,u,fit,_,run⟩:=pos
 obtain ⟨m,⟨c,bounds,_⟩,total⟩:=run.binRun.color
 by_cases em:s.words.toFinset = ∅
 · simp [em]
 · obtain ⟨w,hw⟩:=Finset.nonempty_iff_ne_empty.mpr em
   have h:=bounds w hw
   omega
theorem gp (mode:Bool) (ws:List Nat) (a b:Nat):(rest (bank mode ws) a b).map Prod.fst=ws.filter (fun w=>w != a&&w != b):=by
 induction ws with
 | nil=>simp [rest,bank]
 | cons w ws ih =>
  by_cases hit:w != a&&w != b
  · simpa [bank,rest,hit] using congrArg (List.cons w) ih
  · simpa [bank,rest,hit] using ih
theorem hh {ws:List Nat} {z a b:Nat} (nd:ws.Nodup) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (ka kb:Bool) (mode:Bool):(c9 ws z a b ka kb).toFinset.card=n8 (rest (bank mode ws) a b).length a b ka kb:=by
 let tail:=ws.filter (fun v=>v != a&&v != b)
 let S:=tail.toFinset
 have lengthEq:(rest (bank mode ws) a b).length=tail.length:=by
  simpa [tail] using congrArg List.length (gp mode ws a b)
 rw [lengthEq]
 have seteq:(c9 ws z a b ka kb).toFinset =
  insert z (b0.b3 (b0.b3 S (kb&&a != b) b) (ka&&(a != b||kb)) a):=by
  ext i
  by_cases ea:i=a <;> by_cases eb:i=b <;> cases ka <;> cases kb <;>
   by_cases eq:a=b <;> simp_all [List.mem_toFinset,w7,b0.b3,S,tail]
 rw [seteq]
 have na:a∉S:=by simp [S,tail]
 have nb:b∉S:=by simp [S,tail]
 have nz:z∉S:=by simp [S,tail,fresh]
 have nza:z≠a:=by rintro rfl;exact fresh ha
 have nzb:z≠b:=by rintro rfl;exact fresh hb
 have card:S.card=tail.length:=List.toFinset_card_of_nodup (nd.filter _)
 by_cases eq:a=b
 · subst b
   cases ka <;> cases kb <;> simp_all [b0.b3,n8,Finset.card_insert_of_notMem]
 · have neB:(a != b)=true:=bne_iff_ne.mpr eq
   simp only [n8,neB]
   cases ka <;> cases kb <;> simp_all [b0.b3,Finset.card_insert_of_notMem] <;> omega
private theorem gv {x:Nat×Nat} {ds:List (Nat×Nat)} {j:Nat} (mem:x∈ds) (high:x.2.testBit j=true):(k8 ds).testBit j=true:=by
 induction ds with
 | nil=>simp at mem
 | cons q ds ih =>
  rcases List.mem_cons.mp mem with same|tail
  · subst q; simp [k8,Nat.testBit_or,high]
  · simp only [k8,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inr (ih tail)
def k2 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 base|||zmask|||w4 ka amask|||w4 kb bmask
private theorem gw {ws:List Nat} {z a b j:Nat} {ka kb mode:Bool} {v:Nat} (mem:v∈c9 ws z a b ka kb) (high:(mask mode v).testBit j=true):(k2 (k8 (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true:=by
 simp only [k2,Nat.testBit_or,Bool.or_eq_true]
 rcases (w7.mp mem) with hz | ⟨hw,sa,sb⟩
 · exact Or.inl (Or.inl (Or.inr (hz▸high)))
 · by_cases ea:v=a
   · have k:=sa.resolve_left (not_not.mpr ea)
     exact Or.inl (Or.inr (by simpa [w4,k,←ea] using high))
   by_cases eb:v=b
   · have k:=sb.resolve_left (not_not.mpr eb)
     exact Or.inr (by simpa [w4,k,←eb] using high)
   have hm:(v,mask mode v)∈rest (bank mode ws) a b:=by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
   exact Or.inl (Or.inl (Or.inl (gv hm high)))
private theorem jn {ws:List Nat} {z a b maskAll:Nat} {ka kb mode:Bool} (cover:∀ (v j:Nat),v∈c9 ws z a b ka kb->(mask mode v).testBit j=true->maskAll.testBit j=true) (cut:(c4.b9&&&maskAll) != c4.b9):c4.kc mode (c9 ws z a b ka kb)=true:=by
 apply bne_iff_ne.mpr
 intro bad
 apply bne_iff_ne.mp cut
 apply Nat.eq_of_testBit_eq
 intro j
 rw [Nat.testBit_and]
 by_cases yes:c4.b9.testBit j=true
 · have eq:=congrArg (fun n:Nat=>n.testBit j) bad
   simp only [Nat.testBit_and,yes,Bool.true_and] at eq
   have locate {xs:List Nat} (ok:(c4.bad mode xs).testBit j=true) :
    ∃ v∈xs,(mask mode v).testBit j=true:=by
    induction xs with
    | nil=>simp [c4.bad] at ok
    | cons v vs ih =>
     rw [c4.bad,Nat.testBit_or,Bool.or_eq_true] at ok
     rcases ok with first|t
     · exact ⟨v,by simp,first⟩
     · obtain ⟨u,hu,ok⟩:=ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
   obtain ⟨v,hv,on⟩:=locate eq
   simp [yes,cover v j hv on]
 · cases bx:c4.b9.testBit j <;> simp_all
def s2:List (Bool×Bool):=g0.flatMap (fun a=>g0.map (fun b=>(a,b)))
def r2:List (Bool×Bool):=g0.map (fun k=>(k,k))
def q9 (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):List State :=
 let tail:=rest ds a.1 b.1
 let base:=k8 tail
 let zm:=mask (inv==0) z
 let nd:=b2 ws
 pairs.filterMap fun k =>
  if nd&&Nat.blt (bin+1) (n8 tail.length a.1 b.1 k.1 k.2) then none
  else if (c4.b9&&&k2 base zm a.2 b.2 k.1 k.2) != c4.b9 then none
  else some ⟨c9 ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem kk {ws:List Nat} {bin inv a b z:Nat} {ka kb:Bool} {ps:List (Bool×Bool)} (mem:(ka,kb)∈ps) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (pos:c2 full b4 ⟨c9 ws z a b ka kb,bin,inv⟩):(⟨c9 ws z a b ka kb,bin,inv⟩:State)∈q9 ws bin inv (bank (inv==0) ws) (a,mask (inv==0) a) (b,mask (inv==0) b) z ps:=by
 apply List.mem_filterMap.mpr
 refine ⟨(ka,kb),mem,?_⟩
 simp only [q9]
 split
 next denied =>
  obtain ⟨nd,large⟩:=Bool.and_eq_true_iff.mp denied
  have card:=dm pos
  change (c9 ws z a b ka kb).toFinset.card<=bin+1 at card
  rw [hh (d0 nd) ha hb fresh ka kb (inv==0)] at card
  have greater:=y2 large
  omega
 next good =>
  split
  next cut =>
   apply False.elim
   exact c4.gx (s:=⟨c9 ws z a b ka kb,bin,inv⟩) (jn (fun _ _ m h=>gw m h) cut) pos
  next=>rfl
def n5 (s:State):List State :=
 (if s.inv=0 then [] else
  let u:=s.inv-1
  let ds:=bank (u==0) s.words
  ds.flatMap fun a =>
   let z:=b6 full a.1
   if d8 full s.words z then q9 s.words s.bin u ds a a z r2 else []) ++
 (if s.bin=0 then [] else
  let ds:=bank (s.inv==0) s.words
  ds.flatMap fun a=>ds.flatMap fun b =>
   if b.1<a.1 then g0.flatMap (fun op =>
    let z:=b5 full op a.1 b.1
    if d8 full s.words z then q9 s.words (s.bin-1) s.inv ds a b z s2 else []) else [])
private theorem t7 {ws:List Nat} {z:Nat} (h:d8 full ws z=true):z∉ws:=by
 have:=(Bool.and_eq_true_iff.mp h).2
 simpa [List.contains_iff_mem] using this
private theorem cl {ws:List Nat} (mode:Bool) {a:Nat} (ha:a∈ws):(a,mask mode a)∈bank mode ws :=
 List.mem_map.mpr ⟨a,ha,rfl⟩
theorem jz {s t:State} (member:t∈c3.n5 full s) (pos:c2 full b4 t):t∈n5 s:=by
 rcases List.mem_append.mp member with un|bi
 · apply List.mem_append_left
   by_cases zero:s.inv=0
   · simpa [zero] using un
   simp only [zero,ite_false] at un ⊢
   obtain ⟨l,hl,rfl⟩:=List.mem_map.mp un
   obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl
   apply List.mem_flatMap.mpr
   refine ⟨(a,mask ((s.inv-1)==0) a),cl _ ha,?_⟩
   by_cases al:d8 full s.words (b6 full a)=true
   · simp only [al,ite_true] at h ⊢
     obtain ⟨k,hk,rfl⟩:=List.mem_map.mp h
     exact kk (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (t7 al) pos
   · simp [al] at h
 · apply List.mem_append_right
   by_cases zero:s.bin=0
   · simpa [zero] using bi
   simp only [zero,ite_false] at bi ⊢
   obtain ⟨l,hl,rfl⟩:=List.mem_map.mp bi
   obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl
   obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp h
   apply List.mem_flatMap.mpr
   refine ⟨(a,mask (s.inv==0) a),cl _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),cl _ hb,?_⟩⟩
   by_cases ord:b<a
   · simp only [ord,ite_true] at h ⊢
     obtain ⟨op,hop,h⟩:=List.mem_flatMap.mp h
     apply List.mem_flatMap.mpr
     refine ⟨op,hop,?_⟩
     by_cases al:d8 full s.words (b5 full op a b)=true
     · simp only [al,ite_true] at h ⊢
       obtain ⟨ka,hka,h⟩:=List.mem_flatMap.mp h
       obtain ⟨kb,hkb,rfl⟩:=List.mem_map.mp h
       exact kk (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (t7 al) pos
     · simp [al] at h
   · simp [ord] at h
theorem jl {s:State} (pos:c2 full b4 s):y0 b4 s=true\/∃ t∈n5 s,c2 full b4 t:=by
 rcases dy pos with done|⟨t,h,p⟩
 · exact Or.inl done
 · exact Or.inr ⟨t,jz h p,p⟩
def r5 (d:Nat) (conj:Bool) (a b:Nat):Nat :=
 match conj with | true=>Nat.land (Nat.land a b) d | false=>Nat.land (Nat.lor a b) d
theorem fm (d:Nat) (conj:Bool) (a b:Nat):r5 d conj a b=b5 d conj a b:=by
 cases conj <;> rfl
def p7 (d a:Nat):Nat:=Nat.xor d (Nat.land d a)
theorem dv (d a:Nat):p7 d a=b6 d a:=rfl
def w9 (mono:Bool) (pos neg:Nat):Nat :=
 match mono with | true=>Nat.xor pos (Nat.land pos neg) | false=>Nat.xor pos neg
theorem z6 (mono:Bool) (pos neg:Nat):w9 mono pos neg=m2 mono pos neg:=by
 cases mono <;> rfl
def jd (mode:Bool) (w:Nat):Nat:=w9 mode (c4.jv w) (c4.jw w)
theorem fk (mode:Bool) (w:Nat):jd mode w=mask mode w:=z6 mode _ _
def ft (mode:Bool):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,jd mode w) :: ft mode ws
theorem fs (mode:Bool) (ws:List Nat):ft mode ws=bank mode ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp [ft,bank,fk,ih]
def k1 (a b:Nat):List (Nat×Nat)->Nat×Nat
 | []=>(0,0)
 | p :: ps =>
  match Nat.beq p.1 a with
  | true=>k1 a b ps
  | false=>match Nat.beq p.1 b with
   | true=>k1 a b ps
   | false =>
    let (cnt,msk):=k1 a b ps
    (Nat.add cnt 1,Nat.lor p.2 msk)
theorem bk (a b:Nat) (ds:List (Nat×Nat)):k1 a b ds=((rest ds a b).length,k8 (rest ds a b)):=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have ha:(p.1 != a) = !Nat.beq p.1 a:=rfl
  have hb:(p.1 != b) = !Nat.beq p.1 b:=rfl
  simp only [rest] at ih
  simp only [k1,rest,List.filter_cons,ha,hb]
  cases Nat.beq p.1 a with
  | true=>simpa using ih
  | false =>
   cases Nat.beq p.1 b with
   | true=>simpa using ih
   | false =>
    simp only [Bool.not_false,Bool.and_self,ite_true,List.length_cons,k8,List.foldr_cons]
    rw [ih]
    rfl
def bl (pred:Bool) (x:Nat):=match pred with | true=>x | false=>0
theorem fh (pred:Bool) (x:Nat):bl pred x=w4 pred x:=by cases pred <;> rfl
def jk (n:Nat) (a b:Nat) (ka kb:Bool) :=
 Nat.add (Nat.add (Nat.add n 1) (ka&&(!Nat.beq a b||kb)).toNat) (kb && !Nat.beq a b).toNat
theorem gy (n a b:Nat) (ka kb:Bool):jk n a b ka kb=n8 n a b ka kb:=rfl
def v1 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 Nat.lor (Nat.lor (Nat.lor base zmask) (bl ka amask)) (bl kb bmask)
theorem cr (base zmask amask bmask:Nat) (ka kb:Bool):v1 base zmask amask bmask ka kb=k2 base zmask amask bmask ka kb:=by
 simp only [v1,k2,fh]; rfl
def v6:List (Bool×Bool):=[(false,false),(false,true),(true,false),(true,true)]
def x6:List (Bool×Bool):=[(false,false),(true,true)]
theorem cx:v6=s2:=rfl
theorem dn:x6=r2:=rfl
def k3 (st:Nat) (ws:List Nat) (bin inv tlen base zm:Nat) (a b:Nat×Nat) (z:Nat) (nd:Bool):List (Bool×Bool)->List State
 | []=>[]
 | k :: ks =>
  match nd&&Nat.blt (Nat.add bin 1) (jk tlen a.1 b.1 k.1 k.2) with
  | true=>k3 st ws bin inv tlen base zm a b z nd ks
  | false =>
   match Nat.beq (Nat.land st (v1 base zm a.2 b.2 k.1 k.2)) st with
   | false=>k3 st ws bin inv tlen base zm a b z nd ks
   | true=>⟨gh ws z a.1 b.1 k.1 k.2,bin,inv⟩ :: k3 st ws bin inv tlen base zm a b z nd ks
theorem dw (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):k3 c4.b9 ws bin inv (rest ds a.1 b.1).length (k8 (rest ds a.1 b.1)) (mask (inv==0) z) a b z (b2 ws) pairs=q9 ws bin inv ds a b z pairs:=by
 induction pairs with
 | nil=>rfl
 | cons k ks ih =>
  simp only [k3,q9,List.filterMap_cons,gy,cr,dc] at ih ⊢
  cases h1:(b2 ws&&Nat.blt (bin+1) (n8 (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
  | true=>simpa [h1] using ih
  | false =>
   have hne:((c4.b9&&&k2 (k8 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2) != c4.b9) =
    !Nat.beq (Nat.land c4.b9 (k2 (k8 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.b9:=rfl
   cases h2:Nat.beq (Nat.land c4.b9 (k2 (k8 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.b9 with
   | false =>
    simp only [h2,hne,Bool.not_false,ite_true]
    exact ih
   | true =>
    simp only [h2,hne,Bool.not_true]
    exact congrArg _ ih
def x8 (st:Nat) (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (nd:Bool) (pairs:List (Bool×Bool)):List State :=
 let (tlen,base):=k1 a.1 b.1 ds
 let zm:=jd (Nat.beq inv 0) z
 k3 st ws bin inv tlen base zm a b z nd pairs
theorem db (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):x8 c4.b9 ws bin inv ds a b z (b2 ws) pairs=q9 ws bin inv ds a b z pairs:=by
 simp only [x8,bk,fk]
 exact dw ws bin inv ds a b z pairs
private theorem j6 {st:Nat} {ws:List Nat} {bin inv tlen base zm:Nat} {a b:Nat×Nat} {z:Nat} {nd:Bool} {pairs:List (Bool×Bool)} (hord:b2 ws=true) (hz:z∉ws):∀ t∈k3 st ws bin inv tlen base zm a b z nd pairs,b2 t.words=true:=by
 induction pairs with
 | nil=>intro t ht; cases ht
 | cons k ks ih =>
  intro t ht
  simp only [k3] at ht
  split at ht
  · exact ih t ht
  · split at ht
    · exact ih t ht
    · cases List.mem_cons.mp ht with
      | inl e=>subst e; simpa [dc] using z8 hord hz
      | inr m=>exact ih t m
def n1 (st:Nat) (ws:List Nat) (bin u:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest =>
  let z:=p7 full a.1
  let cur:=match l1 full ws z with | true=>x8 st ws bin u ds a a z nd x6 | false=>[]
  cur++n1 st ws bin u nd ds rest
theorem df (ws:List Nat) (bin u:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):n1 c4.b9 ws bin u (b2 ws) ds xs=xs.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then q9 ws bin u ds a a z r2 else []):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih =>
  show (match l1 full ws (p7 full a.1) with
   | true=>x8 c4.b9 ws bin u ds a a (p7 full a.1) (b2 ws) x6
   | false=>[])++n1 c4.b9 ws bin u (b2 ws) ds rest =
   (if d8 full ws (b6 full a.1) then q9 ws bin u ds a a (b6 full a.1) r2 else []) ++
   rest.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then q9 ws bin u ds a a z r2 else [])
  rw [dv,m4,dn,db,ih]
  cases d8 full ws (b6 full a.1) <;> rfl
private theorem s4 {st:Nat} {ws:List Nat} {bin u:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈n1 st ws bin u nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht
  simp only [n1,List.mem_append] at ht
  cases ht with
  | inl h1 =>
   cases hal:l1 full ws (p7 full a.1) with
   | false=>simp [hal] at h1
   | true =>
    simp only [hal] at h1
    rw [m4] at hal
    exact j6 hord (m6 hal) t h1
  | inr h2=>exact ih t h2
def n6 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)) (a:Nat×Nat):List (Nat×Nat)->List State
 | []=>[]
 | b :: rest =>
  match Nat.blt b.1 a.1 with
  | false=>n6 st ws b1 inv nd ds a rest
  | true =>
   let z0:=r5 full false a.1 b.1
   let c0:=match l1 full ws z0 with | true=>x8 st ws b1 inv ds a b z0 nd v6 | false=>[]
   let z1:=r5 full true a.1 b.1
   let c1:=match l1 full ws z1 with | true=>x8 st ws b1 inv ds a b z1 nd v6 | false=>[]
   c0++c1++n6 st ws b1 inv nd ds a rest
theorem fr (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (a:Nat×Nat) (xs:List (Nat×Nat)):n6 c4.b9 ws b1 inv (b2 ws) ds a xs=xs.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d8 full ws z then q9 ws b1 inv ds a b z s2 else []) else []):=by
 induction xs with
 | nil=>rfl
 | cons b rest ih =>
  simp only [n6,List.flatMap_cons,ih]
  cases hlt:Nat.blt b.1 a.1 with
  | false =>
   have hnlt:¬(b.1 < a.1):=fun h=>Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
   simp [hnlt]
  | true =>
   have hlt':b.1 < a.1:=y2 hlt
   dsimp only
   simp only [hlt',ite_true,g0,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    fm,m4,cx,db]
   cases d8 full ws (b5 full false a.1 b.1) <;> cases d8 full ws (b5 full true a.1 b.1) <;> simp [List.append_assoc]
private theorem v9 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} {a:Nat×Nat} (hord:b2 ws=true):∀ t∈n6 st ws b1 inv nd ds a xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons b rest ih =>
  intro t ht
  simp only [n6] at ht
  cases hlt:Nat.blt b.1 a.1 with
  | false=>simp only [hlt] at ht; exact ih t ht
  | true =>
   simp only [hlt,List.mem_append] at ht
   rcases ht with (h0 | h1) | h2
   · cases hal:l1 full ws (r5 full false a.1 b.1) with
     | false=>simp [hal] at h0
     | true =>
      simp only [hal] at h0
      rw [m4] at hal
      exact j6 hord (m6 hal) t h0
   · cases hal:l1 full ws (r5 full true a.1 b.1) with
     | false=>simp [hal] at h1
     | true =>
      simp only [hal] at h1
      rw [m4] at hal
      exact j6 hord (m6 hal) t h1
   · exact ih t h2
def q0 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest=>n6 st ws b1 inv nd ds a ds++q0 st ws b1 inv nd ds rest
theorem fq (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):q0 c4.b9 ws b1 inv (b2 ws) ds xs=xs.flatMap (fun a=>ds.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d8 full ws z then q9 ws b1 inv ds a b z s2 else []) else [])):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [q0,List.flatMap_cons,fr,ih]
private theorem v8 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈q0 st ws b1 inv nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht
  simp only [q0,List.mem_append] at ht
  cases ht with
  | inl h1=>exact v9 hord t h1
  | inr h2=>exact ih t h2
def k4 (s:State):List State :=
 let st:=c4.b9
 let nd:=b2 s.words
 (match s.inv with
  | 0=>[]
  | u+1 =>
   let ds:=ft (Nat.beq u 0) s.words
   n1 st s.words s.bin u nd ds ds) ++
 (match s.bin with
  | 0=>[]
  | b1+1 =>
   let ds:=ft (Nat.beq s.inv 0) s.words
   q0 st s.words b1 s.inv nd ds ds)
theorem fc (s:State):k4 s=n5 s:=by
 simp only [k4,n5]
 congr 1
 · cases hs:s.inv with
   | zero=>rfl
   | succ u =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,fs]
    exact df s.words s.bin u (bank (u==0) s.words) (bank (u==0) s.words)
 · cases hs:s.bin with
   | zero=>rfl
   | succ b1 =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,fs]
    exact fq s.words b1 s.inv (bank (s.inv==0) s.words) (bank (s.inv==0) s.words)
theorem hf {s:State} (pos:c2 full b4 s):y0 b4 s=true\/∃ t∈k4 s,c2 full b4 t:=by
 rw [fc]
 exact jl pos
theorem s9 {s:State} (hord:b2 s.words=true):∀ t∈k4 s,b2 t.words=true:=by
 intro t ht
 simp only [k4,List.mem_append] at ht
 cases ht with
 | inl h1 =>
  cases hs:s.inv with
  | zero=>simp [hs] at h1
  | succ u=>simp only [hs] at h1; exact s4 hord t h1
 | inr h2 =>
  cases hs:s.bin with
  | zero=>simp [hs] at h2
  | succ b1=>simp only [hs] at h2; exact v8 hord t h2
end b7.dd
namespace g1
open c3 b7 g7.f6
def kj (acc:Nat):List Nat->Nat
 | []=>acc
 | w :: ws=>kj (Nat.lor (Nat.shiftLeft acc 64) w) ws
def p (ws:List Nat):Nat:=kj 0 ws
inductive T8 where
 | z
 | l (v:Nat)
 | n (a0 a1 a2 a3 a4 a5 a6 a7:T8)
def T8.get:T8->Nat->Nat
 | T8.z,_=>0
 | T8.l v,_=>v
 | T8.n a0 a1 a2 a3 a4 a5 a6 a7,i =>
  let j:=Nat.shiftRight i 3
  match Nat.beq (Nat.land i 4) 0 with
  | true =>
   match Nat.beq (Nat.land i 2) 0 with
   | true=>match Nat.beq (Nat.land i 1) 0 with | true=>T8.get a0 j | false=>T8.get a1 j
   | false=>match Nat.beq (Nat.land i 1) 0 with | true=>T8.get a2 j | false=>T8.get a3 j
  | false =>
   match Nat.beq (Nat.land i 2) 0 with
   | true=>match Nat.beq (Nat.land i 1) 0 with | true=>T8.get a4 j | false=>T8.get a5 j
   | false=>match Nat.beq (Nat.land i 1) 0 with | true=>T8.get a6 j | false=>T8.get a7 j
abbrev Z:=T8.z
abbrev L:=T8.l
abbrev N:=T8.n
structure fy where
 lengths:List Nat
 symbols:T8
def y6:Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>Nat.land v 63 :: y6 k (Nat.shiftRight v 6)
def l4 (pt:Nat) (pds:List (Nat×Nat)) (s:State) (code:Nat):Bool :=
 let tag:=Nat.land code 3
 match Nat.beq tag 1 with
 | true=>c4.l7 pt pds s.words (Nat.shiftRight code 2) s.bin
 | false =>
  match Nat.beq tag 3 with
  | true=>c4.l8 pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
   let p2:=Nat.shiftLeft 1 s.inv
   let rs:=y6 (Nat.add p2 p2) (Nat.shiftRight code 2)
   x1 full s.words (rs.headD 0) rs.tail&&Nat.ble p2 (j1 b4 (rs.headD 0) rs.tail)
theorem j3 {pds:List (Nat×Nat)} {s:State} {code:Nat} (hv:c4.g6 pds) (hnd:b2 s.words=true) (pass:l4 c4.c5 pds s code=true):¬c2 full b4 s:=by
 unfold l4 at pass
 dsimp only at pass
 split at pass
 · exact c4.s8 hv hnd pass
 · split at pass
   · exact c4.t1 hv hnd pass
   · rintro ⟨b,u,_,ufit,run⟩
     obtain ⟨chain,high⟩:=Bool.and_eq_true_iff.mp pass
     have hp2:Nat.shiftLeft 1 s.inv=2^s.inv:=by
      change 1<<<s.inv=2^s.inv
      simp [Nat.shiftLeft_eq]
     rw [gj,hp2] at chain
     rw [s5,hp2] at high
     have lo:=kf high
     have hi:=m9 run chain
     have le:2^u<=2^s.inv:=Nat.pow_le_pow_right (by decide) ufit
     exact Nat.not_lt.mpr (Nat.le_trans le lo) hi
def n2:List Nat->List Nat->Bool
 | [],[]=>true
 | a :: as,b :: bs=>Nat.beq a b&&n2 as bs
 | _,_=>false
theorem dx {xs ys:List Nat} (h:n2 xs ys=true):xs=ys:=by
 induction xs generalizing ys with
 | nil=>cases ys with | nil=>rfl | cons _ _=>simp [n2] at h
 | cons a as ih =>
  cases ys with
  | nil=>simp [n2] at h
  | cons b bs =>
   simp only [n2,Bool.and_eq_true] at h
   rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def q5 (o:Option State) (t:State):Bool :=
 match o with
 | none=>false
 | some s=>Nat.beq s.bin t.bin&&Nat.beq s.inv t.inv&&n2 s.words t.words
theorem ct {o:Option State} {t:State} (h:q5 o t=true):o=some t:=by
 cases o with
 | none=>simp [q5] at h
 | some s =>
  simp only [q5,Bool.and_eq_true] at h
  have hb:=Nat.eq_of_beq_eq_true h.1.1
  have hu:=Nat.eq_of_beq_eq_true h.1.2
  have hw:=dx h.2
  cases s; cases t; simp_all
def j8 (pt:Nat) (pds:List (Nat×Nat)) (syms:T8) (next:Nat->Option State) (split ebits emask:Nat):List State->Nat->Option Nat
 | [],s=>some s
 | t :: ts,s =>
  match Nat.beq (Nat.land s 1) 0 with
  | true =>
   match l4 pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
   | true=>j8 pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
   | false=>none
  | false =>
   match Nat.beq (Nat.land s 2) 0 with
   | true =>
    match l4 pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
    | true=>j8 pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
    | false=>none
   | false =>
    match Nat.beq (Nat.land s 4) 0 with
    | true =>
     match l4 pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
     | true=>j8 pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
     | false=>none
    | false =>
     let r:=Nat.shiftRight s 3
     let code:=Nat.land r emask
     let tail:=Nat.shiftRight r ebits
     match Nat.blt code split with
     | true =>
      match q5 (next code) t with
      | true=>j8 pt pds syms next split ebits emask ts tail
      | false=>none
     | false =>
      match l4 pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
      | true=>j8 pt pds syms next split ebits emask ts tail
      | false=>none
theorem cd {pds syms next split ebits emask ts s rest} (hv:c4.g6 pds) (hord:∀ t∈ts,b2 t.words=true) (later:∀ i t,next i=some t->¬c2 full b4 t) (ok:j8 c4.c5 pds syms next split ebits emask ts s=some rest):∀ t∈ts,¬c2 full b4 t:=by
 induction ts generalizing s with
 | nil=>simp
 | cons t ts ih =>
  have ht_ord:b2 t.words=true:=hord t (List.mem_cons_self ..)
  have hts_ord:∀ z∈ts,b2 z.words=true:=fun z hz=>hord z (List.mem_cons_of_mem _ hz)
  simp only [j8] at ok
  split at ok
  · split at ok
    · rename_i hcut
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h=>subst h; exact j3 hv ht_ord hcut
      | inr tail=>exact ih hts_ord ok _ tail
    · cases ok
  · split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h=>subst h; exact j3 hv ht_ord hcut
        | inr tail=>exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h=>subst h; exact j3 hv ht_ord hcut
          | inr tail=>exact ih hts_ord ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hfound
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h=>subst h; exact later _ _ (ct hfound)
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h=>subst h; exact j3 hv ht_ord hcut
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
theorem fg {pds syms next split ebits emask s code rest} (hv:c4.g6 pds) (hnd_s:b2 s.words=true) (past:∀ i t,next i=some t->¬c2 full b4 t) (hnd:y0 b4 s=false) (ok:j8 c4.c5 pds syms next split ebits emask (dd.k4 s) code=some rest):¬c2 full b4 s:=by
 intro run
 rcases dd.hf run with terminal | ⟨t,mem,r⟩
 · rw [terminal] at hnd; cases hnd
 · exact cd hv (dd.s9 hnd_s) past ok t mem r
end g1
namespace g1
open c3
def jh (dictionary:T8):Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>match Nat.beq v 0 with | true=>[] | false=>T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: jh dictionary k (Nat.shiftRight v 9)
def cz:List Nat->List Nat->List Nat
 | [],acc=>acc
 | w :: ws,acc=>m1 w (cz ws acc)
def fp (dict:T8) (total code:Nat):State :=
 let u:=Nat.land code 7
 let xs:=c8 h5 (Nat.land (Nat.shiftRight code 3) 63)++jh dict 6 (Nat.shiftRight code 9)
 ⟨cz xs [],Nat.sub total u,u⟩
def g9 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬c2 full b4 t
theorem A {bank start a b} (x:g9 bank start a) (y:g9 bank (start+a) b):g9 bank start (a+b):=by
 intro i lo hi
 by_cases cut:i < start+a
 · exact x i lo cut
 · exact y i (by omega) (by omega)
theorem jb (_i:Nat) (_t:State) (h:(none:Option State)=some _t):¬c2 full b4 _t:=by contradiction
end g1
namespace g1
open c3 b7
def jg (pages:T8) (width i:Nat) :=
 let word:=T8.get pages (Nat.shiftRight i 4)
 Nat.land (Nat.shiftRight word (Nat.mul width (Nat.land i 15))) (Nat.sub (Nat.shiftLeft 1 width) 1)
def d5 (dict:T8) (total n width:Nat) (pages:T8) (i:Nat):Option State :=
 match Nat.blt i n with | true=>some (fp dict total (jg pages width i)) | false=>none
def x0 (pt:Nat) (syms:T8) (bank next:Nat->Option State) (split ebits emask:Nat):Nat->Nat->Nat->Bool
 | _,0,_=>true
 | start,len+1,code =>
  match bank start with
  | none=>false
  | some s =>
   match y0 b4 s with
   | true=>false
   | false =>
    match b2 s.words with
    | false=>false
    | true =>
     match j8 pt (c4.c7 s.words) syms next split ebits emask (dd.k4 s) code with
     | none=>false
     | some rest=>x0 pt syms bank next split ebits emask (start+1) len rest
def k9 (book:fy) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x0 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fb {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:x0 c4.c5 syms bank next split ebits emask start len code=true):g9 bank start len:=by
 induction len generalizing start code with
 | zero=>intro i lo hi; omega
 | succ n ih =>
  simp only [x0] at pass
  cases e:bank start with
  | none=>simp [e] at pass
  | some t =>
   rw [e] at pass
   dsimp only at pass
   cases hnd:y0 b4 t with
   | true=>simp [hnd] at pass
   | false =>
    rw [hnd] at pass
    dsimp only at pass
    cases hord:b2 t.words with
    | false=>simp [hord] at pass
    | true =>
     rw [hord] at pass
     dsimp only at pass
     cases he:j8 c4.c5 (c4.c7 t.words) syms next split ebits emask (dd.k4 t) code with
     | none=>simp [he] at pass
     | some rest =>
      rw [he] at pass
      dsimp only at pass
      intro i lo hi z get
      by_cases eq:i=start
      · subst i
        rw [e] at get
        exact Option.some.inj get▸fg (c4.cf t.words) hord later hnd he
      · exact ih pass _ (by omega) (by omega) _ get
theorem d4 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:k9 book bank next split ebits start len code=true):g9 bank start len :=
 fb later pass
theorem d3 {dict total n width pages} (safe:g9 (d5 dict total n width pages) 0 n):∀ i t,d5 dict total n width pages i=some t->¬c2 full b4 t:=by
 intro i t get
 cases h:Nat.blt i n with
 | true =>
  have hlt:=y2 h
  exact safe i (by omega) (by omega) _ get
 | false=>simp [d5,h] at get
end g1
end jm
open jm jm.c3 jm.g1
namespace w2
abbrev f8 (a b c d e g h i:Nat):T8:=N (L a) (L b) (L c) (L d) (L e) (L g) (L h) (L i)
abbrev q (w:List Nat):T8:=L (p w)
def B:fy:=⟨[],(N (N (N (L 0x7) (L 0x97) (L 0x3e79a60) (L 0x181) (L 0x230490) (L 0xef) (L 0x3638a80) Z) (N (L 0x103) (L 0x127) (L 0x89) (L 0x12610c0) (L 0x173) (L 0xb38a20) (L 0x3cd0718) Z) (N (L 0x93) (L 0x109) (L 0x38e6984) (L 0x19638c0) (L 0x1a610c0) (L 0x22a3880) (L 0x16f) Z) (N (L 0x143) (L 0x2a3) (L 0x13ce384) (L 0x369a384) (L 0x22a29c0) (L 0x38e4984) (L 0x2238c0) Z) (N (L 0x2f) (L 0x3b) (L 0x501) (L 0x22b) (L 0x329a280) (L 0x3a3) (L 0x1154590) Z) (N (L 0x183) (L 0x18f) (L 0x9f) (L 0x13b) (L 0x19e69a0) (L 0x718454) (L 0x22b2d90) Z) (N (L 0x187) (L 0x29a3860) (L 0x14f) (L 0x3f) (L 0x218794) (L 0x1354718) (L 0x2db3c90) Z) (N (L 0xc3) (L 0x3cd3618) (L 0x3c30418) (L 0x1a638c0) (L 0x22b2d94) (L 0x29e5960) (L 0x361a280) Z)) (N (N (L 0xb) (L 0x32ce384) (L 0xeb) (L 0xd94718) (L 0x530418) (L 0x189) (L 0x3658220) Z) (N (L 0x4b) (L 0x63) (L 0xd7) (L 0x29) (L 0x333) (L 0xd338c0) (L 0x51) Z) (N (L 0x53) (L 0x117) (L 0x241) (L 0x22a2980) (L 0x55) (L 0x279b2c0) (L 0x17b) Z) (N (L 0x283) (L 0x38a2984) (L 0x141) (L 0x25b) (L 0x2794518) (L 0x3cd1418) (L 0x2a38c0) Z) (N (L 0x18b) (L 0x40b) (L 0xaa2984) (L 0x343) (L 0x3cb2d90) (L 0x601) (L 0x1154790) Z) (N (L 0x2aa2984) (L 0x1c7) (L 0x1b3) (L 0x1db) (L 0x3218280) (L 0xf18220) (L 0x2790454) Z) (N (L 0x123) (L 0x217) (L 0x287) (L 0x77) (L 0x518220) (L 0x1954d30) (L 0x3238a80) Z) (N (L 0x193) (L 0x1869a0) (L 0x163) (L 0x2984120) (L 0x22b3c70) (L 0x2d90718) (L 0x36592c0) Z)) (N (N (L 0x13) (L 0x14b) (L 0x1a3) (L 0x10638a0) (L 0x1271454) (L 0x1b7) (L 0x3659220) Z) (N (L 0x47) (L 0x12b) (L 0x413) (L 0x7b) (L 0x481) (L 0xd759c0) (L 0x65) Z) (N (L 0x2b) (L 0x307) (L 0x483) (L 0x279a2a0) (L 0x69) (L 0x2aa29c0) (L 0x1af) Z) (N (L 0xa3) (L 0x718280) (L 0x218430) (L 0x2c3) (L 0x2980020) (L 0x3cf6d94) (L 0x555060) Z) (N (L 0x135c718) (L 0x503) (L 0x279b658) (L 0xd30454) (L 0x3cd3658) (L 0x829a0) (L 0x11610c0) Z) (N (L 0x1974d30) (L 0xe7) (L 0xd30490) (L 0x205) (L 0x3618a20) (L 0xf38a60) (L 0x2798280) Z) (N (L 0xd30418) (L 0x28b) (L 0x38b) (L 0x157) (L 0x594718) (L 0x19610c0) (L 0x3279a60) Z) (N (L 0x3618220) (L 0x135c730) (L 0x603) (L 0x32c6384) (L 0x279a284) (L 0x2db3cd0) (L 0x36ce384) Z)) (N (N (L 0x83) (L 0x57) (L 0x301) (L 0x3c71418) (L 0x19e78c0) (L 0x34b) (L 0x3820984) Z) (N (L 0x87) (L 0xa7) (L 0x3c71454) (L 0xf3) (L 0x120080) (L 0x10c38a0) (L 0xa1) Z) (N (L 0xf38a20) (L 0x1cb) (L 0x111) (L 0x3618280) (L 0x29b) (L 0x2d90454) (L 0x1d7) Z) (N (L 0x403) (L 0x105) (L 0x596798) (L 0x794554) (L 0x2984920) (L 0x61) (L 0x590418) Z) (N (L 0x4f) (L 0xdb) (L 0x15) (L 0x19e6980) (L 0x3e79a20) (L 0x184920) (L 0x11cf2c0) Z) (N (L 0x8f) (L 0x383) (L 0x19e6984) (L 0x211) (L 0x36d1454) (L 0x1154730) (L 0x279a220) Z) (N (L 0x30b) (L 0x12f) (L 0x1154718) (L 0x263) (L 0x79a280) (L 0x23a2280) (L 0x329a384) Z) (N (L 0x303) (L 0x73) (L 0xd94554) (L 0x31) (L 0x29e78c0) (L 0x3218220) (L 0x3861018) Z)) (N (N (L 0x43) (L 0x1f) (L 0x738a20) (L 0x1ab) (L 0xd) (L 0x718020) (L 0x3871454) Z) (N (L 0x10b) (L 0x147) (L 0x85) (L 0x233) (L 0x555160) (L 0x12638c0) (L 0xb1) Z) (N (L 0x107) (L 0x24b) (L 0x1154d30) (L 0x32c3820) (L 0x384920) (L 0x2d94518) (L 0x1f3) Z) (N (L 0x20b) (L 0xa20080) (L 0xa20984) (L 0xd55160) (L 0x29a2280) (L 0xc9) (L 0x759a60) Z) (N (L 0xd75960) (L 0x6f) (L 0x3638a20) (L 0x23c72c0) (L 0x3ebaaa0) (L 0x21b6d0) (L 0x11e6984) Z) (N (L 0x67) (L 0x23cf2c0) (L 0x555458) (L 0x227) (L 0x121) (L 0x11638a0) (L 0x27baaa0) Z) (N (L 0x9b) (L 0x20f) (L 0xaf) (L 0x220984) (L 0x135c794) (L 0x2718280) (L 0x32c1060) Z) (N (L 0x223) (L 0x759260) (L 0xf79a60) (L 0xb7) (L 0x3c90418) (L 0x3259260) (L 0x3c71458) Z)) (N (N (L 0x23) (L 0x11b) (L 0x423) (L 0xd90418) (L 0x45) (L 0x71a280) (L 0x3874984) Z) (N (L 0x1b) (L 0x2280020) (L 0x247) (L 0xf38a80) (L 0xd79a60) (L 0x1a61154) (L 0xbf) Z) (N (L 0x17) (L 0xb3) (L 0x3e38a20) (L 0x31b) (L 0x718080) (L 0x369a284) (L 0x2b3) Z) (N (L 0xcb) (L 0xab) (L 0xe3) (L 0x135cd30) (L 0x2aa2980) (L 0x1cf) (L 0xa38718) Z) (N (L 0x213) (L 0x1c3) (L 0x718a20) (L 0x3659454) (L 0x137) (L 0x2a2984) (L 0x13ce380) Z) (N (L 0x369a280) (L 0x19b) (L 0x920218) (L 0xaa38c0) (L 0x167) (L 0x11ce384) (L 0x2d90430) Z) (N (L 0x6b) (L 0x293) (L 0x11f) (L 0x418220) (L 0x1454184) (L 0x2798220) (L 0x32c3860) Z) (N (L 0x10f) (L 0x22a38c0) (L 0x19638a0) (L 0xbb) (L 0x3cd1454) (L 0x32cc384) (L 0x3c79a60) Z)) (N (N (L 0xf) (L 0x313) (L 0x15b) (L 0x2aa38c0) (L 0x49) (L 0x9238c0) (L 0x38c3218) Z) (N (L 0x27) (L 0x281) (L 0x229a794) (L 0x12638a0) (L 0x1154530) (L 0x1a63880) (L 0xdf) Z) (N (L 0x113) (L 0x37) (L 0x1d3) (L 0x443) (L 0x1154518) (L 0x36de794) (L 0x838a0) Z) (N (L 0x279a280) (L 0x22a3860) (L 0x5f) (L 0x229b6d0) (L 0x2d90418) (L 0x221) (L 0xd55960) Z) (N (L 0xc7) (L 0x29a38c0) (L 0x1259454) (L 0x38a2980) (L 0x16b) (L 0x5550c0) (L 0x14d3698) Z) (N (L 0x207) (L 0x21b) (L 0x2d96798) (L 0x23869a0) (L 0x2ab) (L 0x125b6d0) (L 0x2d94530) Z) (N (L 0x220080) (L 0xd38a20) (L 0x1963880) (L 0x1263880) (L 0x145b698) (L 0x2984318) (L 0x32c6984) Z) (N (L 0x243) (L 0x197) (L 0x369a2a0) (L 0x393) (L 0x3e78a20) (L 0x32ce984) (L 0x3cd3698) Z)) (N (N (L 0x8b) (L 0xd3) (L 0x218490) (L 0x1a7) (L 0x59) (L 0xa20184) (L 0x3a79a60) Z) (N (L 0x203) (L 0x153) (L 0x3659260) (L 0x13cf2c0) (L 0x135c790) (L 0x229a790) (L 0xfb) Z) (N (L 0x718220) (L 0x2794554) (L 0x280020) (L 0x1a638a0) (L 0x125b690) (L 0x38c32cc) (L 0x180020) Z) (N (L 0x33) (L 0xcf) (L 0x323) (L 0x3cb2d94) (L 0x2db3c70) (L 0x2cb) (L 0xf38718) Z) (N (L 0x5b) (L 0x133) (L 0x229b658) (L 0x25) (L 0x1154430) (L 0x5551c4) (L 0x22a2384) Z) (N (L 0x920080) (L 0x2d94554) (L 0x19) (L 0x2aa3860) (L 0x32b) (L 0x1273c90) (L 0x2d94d30) Z) (N (L 0x2d94718) (L 0x253) (L 0x2fbaaa0) (L 0x1974d90) (L 0x1974d94) (L 0x29a3880) (L 0x32ce380) Z) (N (L 0x22a2984) (L 0x209) (L 0x91) (L 0x220184) (L 0xc5) (L 0x32e6984) (L 0x3e18220) Z)))⟩
def E:T8:=(N (N (N (L 0xffccffccffccffcc) (L 0xaeaeaeaeaeaeaeae) (L 0xffaaaaaaffaaaaaa) (L 0xffeeffccaaaa0000) Z Z Z Z) (N (L 0xffffffffcccccccc) (L 0xaa00aa00aa00aa00) (L 0xffff0c0c0c0c0c0c) (L 0xffffcccceeeecccc) Z Z Z Z) (N (L 0xaa88aa88aa88aa88) (L 0x3f3f3f3f3f3f3f3f) (L 0x330033) (L 0x555055505550) Z Z Z Z) (N (L 0xffffaaaaffffaaaa) (L 0xffffffccffffffcc) (L 0x8888888888888888) (L 0x15153f3f15153f3f) Z Z Z Z) (N (L 0xaabbaabbaabbaabb) (L 0xffeeaa88aaaaaa88) (L 0xffeeffeeffccffcc) (L 0xeeeeeeeeaaaaaaaa) Z Z Z Z) (N (L 0xff00ff0000000000) (L 0x1111113311111133) (L 0x11555555555555) (L 0xff00ff00ff33ff33) Z Z Z Z) (N (L 0x5555000055550000) (L 0xaaaaaaaaffeeffee) (L 0xaabb0033aabb0033) (L 0xffffaaaaeeeeaaaa) Z Z Z Z) (N (L 0xffffcccccccccccc) (L 0x55005500550055) (L 0xff33ff33ff00ff00) (L 0xffffffffff88ff88) Z Z Z Z)) (N (N (L 0xaaaa0000aaaa0000) (L 0xffffff00ff00ff00) (L 0xffaaffaaaaaaaaaa) (L 0xffeeffee00000000) Z Z Z Z) (N (L 0xffffffffffccffcc) (L 0xf0f0f0f000000000) (L 0xffff1111ffff1111) (L 0xffffffcc00000000) Z Z Z Z) (N (L 0xffaaffaaffaaffaa) (L 0xaaaaaa00aaaaaa00) (L 0xaa00aa00aa00aa) (L 0x555511115555) Z Z Z Z) (N (L 0x3300330033003300) (L 0x554455445544) (L 0xeaeaeaeaeaeaeaea) (L 0x3333333333ff33ff) Z Z Z Z) (N (L 0xf1f1f1f1f1f1f1f1) (L 0xffeeffcc00000000) (L 0xfffcfffcffccffcc) (L 0xeeeeeeeeee00ee00) Z Z Z Z) (N (L 0xffcc0000ffcc0000) (L 0xaaaaaaaaaaaa0000) (L 0x33113311331133) (L 0xff00ff44ff44ff44) Z Z Z Z) (N (L 0xf1f1f3f3f1f1f3f3) (L 0xccccccccffffffff) (L 0xaeae0c0caeae0c0c) (L 0xffffc0c0c0c0c0c0) Z Z Z Z) (N (L 0xff00ff00000000) (L 0xff00ff00cc00cc) (L 0xff55ff55ff55ff55) (L 0xffffffffffccff00) Z Z Z Z)) (N (N (L 0x3333333333333333) (L 0xffffffffffff0000) (L 0xffaaffaaff00ff00) (L 0xffeeffeeaaaaaaaa) Z Z Z Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xff00ff00ffffffff) (L 0xffffaa88aa88aa88) (L 0xffffffff11111111) Z Z Z Z) (N (L 0xffeeffccffeeffcc) (L 0xeeee0000eeee0000) (L 0x303030333333333) (L 0x557755775577) Z Z Z Z) (N (L 0xffaaff00ffaaff00) (L 0x11557755555577) (L 0xeeeeeeeecccccccc) (L 0xaa88aa88aa00aa00) Z Z Z Z) (N (L 0x33557755775577) (L 0xfff0fff0fff0fff0) (L 0xffff111111111111) (L 0xeeeeeeeeeecceecc) Z Z Z Z) (N (L 0x3333333300000000) (L 0xeeeeeeee00000000) (L 0x303333303033333) (L 0xff00ff55ff55ff55) Z Z Z Z) (N (L 0xffeeffeeffeeffee) (L 0xff000000ff000000) (L 0xcccc0000cccc0000) (L 0xffffe0e0e0e0e0e0) Z Z Z Z) (N (L 0x303030303030303) (L 0x2222222222222222) (L 0xffaaff88ffaaff88) Z Z Z Z Z)) (N (N (L 0xffff000000000000) (L 0x33557755445544) (L 0xffc0ffc000000000) (L 0xfff0ff00fff0ff00) Z Z Z Z) (N (L 0x1111111111111111) (L 0xffff333333333333) (L 0xffffaeaeaeaeaeae) (L 0xffffffffaa88aa88) Z Z Z Z) (N (L 0x33003300330033) (L 0xeeeeeecceeeeeecc) (L 0x1111111133333333) (L 0xf0f0f0f3f3f3f3f) Z Z Z Z) (N (L 0x1111333311113333) (L 0x1133113311331133) (L 0xfcfcccccfcfccccc) (L 0xaaaaaaaa88888888) Z Z Z Z) (N (L 0xf0f00000f0f00000) (L 0xffffcccc00000000) (L 0xffffffaaffaaffaa) (L 0xeeeeeeeeeeee0000) Z Z Z Z) (N (L 0x5555ffff5555ffff) (L 0xf0f0f0c0f0f0f0c0) (L 0xaa80aa80aa80aa80) (L 0xffaaffaacc88cc88) Z Z Z Z) (N (L 0xc0c0c0c0c0c0c0c) (L 0xffaaffaa00000000) (L 0xccccccccccffccff) (L 0xffffeeeecccccccc) Z Z Z Z) (N (L 0xaaaaaa88aaaaaa88) (L 0xaaaa000000000000) (L 0xffccff0000000000) Z Z Z Z Z)) (N (N (L 0xffffaaaaaaaaaaaa) (L 0xbbbb3333bbbb3333) (L 0xffccaa8800000000) (L 0xffff0000cccc0000) Z Z Z Z) (N (L 0xff00ff00ff00ff) (L 0xffffffff00330033) (L 0xffffbbbbbbbbbbbb) (L 0xffffffffffaaff00) Z Z Z Z) (N (L 0xffffffff) (L 0xffccaa88ffccaa88) (L 0x1515151515151515) (L 0x1111111111113333) Z Z Z Z) (N (L 0xffffffffaaaaaaaa) (L 0xaaaa8888aaaa8888) (L 0xfcfcfcfccccccccc) (L 0xae8cae8cae8cae8c) Z Z Z Z) (N (L 0xffccaa88aa88aa88) (L 0xffffff0000000000) (L 0xffffffffcc00cc00) (L 0xeeeeeeeeeeeecccc) Z Z Z Z) (N (L 0xffffaaaa00000000) (L 0xff88ff88ff88ff88) (L 0xaa880000aa880000) (L 0xffaaffaaff88ff88) Z Z Z Z) (N (L 0xc0c0c0c0c0c0c0c0) (L 0xffccff00ffccff00) (L 0xe0e0e0c0e0e0e0c0) (L 0xffffff00aaaaaa00) Z Z Z Z) (N (L 0xaaaaffffaaaaffff) (L 0xaaaaaaaaaa00aa00) (L 0xffccffccaa880000) Z Z Z Z Z)) (N (N (L 0xffffffffff00ff00) (L 0xccffccffccffccff) (L 0xffcceecceecceecc) (L 0xffff0000ff000000) Z Z Z Z) (N (L 0xfffff0f0f0f0f0f0) (L 0xffffeeeeeeeeeeee) (L 0xffffffff33003300) (L 0x111133333333) Z Z Z Z) (N (L 0xeeeecccceeeecccc) (L 0xffccffcccccccccc) (L 0x3333000033330000) (L 0x1111111111331133) Z Z Z Z) (N (L 0x3333333333003300) (L 0xaaaaaaaaaa88aa88) (L 0xffaa0000ffaa0000) (L 0xbbbbbbbbbb00bb00) Z Z Z Z) (N (L 0xbbbbbbbbbbbbbbbb) (L 0xff00ff) (L 0xffffffffeeeeeeee) (L 0xf0f0f0f0c0c0c0c0) Z Z Z Z) (N (L 0xffffccccffffcccc) (L 0xffffffffaaaa0000) (L 0xaa88aa8800000000) (L 0xffeeffeecccccccc) Z Z Z Z) (N (L 0xf3f3f3f3f3f3f3f3) (L 0xffccffccaa88aa88) (L 0xeaeac0c0eaeac0c0) (L 0xffffff00ffaaff00) Z Z Z Z) (N (L 0xe0e0c0c0e0e0c0c0) (L 0xccffccffcccccccc) (L 0xffee0000aaaa0000) Z Z Z Z Z)) (N (N (L 0xffccffcc00000000) (L 0xf0f0c0c0f0f0c0c0) (L 0xffee0000ffee0000) (L 0xffff111100000000) Z Z Z Z) (N (L 0x5555555555555555) (L 0xffccffcc) (L 0xffffffffc0c0c0c0) (L 0x3f3f3f3f3f3f) Z Z Z Z) (N (L 0xffff0000ffff) (L 0xffccffccff00ff00) (L 0x5544ffcc5544ffcc) (L 0x1111111111ff11ff) Z Z Z Z) (N (L 0xffc0ffc0ffc0ffc0) (L 0xcc00cc00cc00cc00) (L 0xffccccccffcccccc) (L 0xcccccccccc00cc00) Z Z Z Z) (N (L 0xffffffffffff) (L 0x444444444444) (L 0xffffffffffc0ffc0) (L 0xf3f3f3f3f3c0f3c0) Z Z Z Z) (N (L 0xe0e0e0e0e0e0e0e0) (L 0x111111111111) (L 0xaaaabbbbbbbbbbbb) (L 0xfff0fff0ffc0ffc0) Z Z Z Z) (N (L 0xfcfcfcfcfcfcfcfc) (L 0xffffffccffccffcc) (L 0xeeaaeeaaeeaaeeaa) (L 0xffffffff44444444) Z Z Z Z) (N (L 0xeecceecceecceecc) (L 0xf0f0f1f1f1f1f1f1) (L 0xffeeaaaaffeeaaaa) Z Z Z Z Z)) (N (N (L 0xeeeeeeeeeeeeeeee) (L 0xffff003300330033) (L 0xfff0fff0ff00ff00) (L 0xffff222222222222) Z Z Z Z) (N (L 0x555555555555) (L 0xffccffccffcc) (L 0xffffffffeeeecccc) (L 0x550055005500) Z Z Z Z) (N (L 0xffff0000aaaa0000) (L 0xffeeaaaaaaaaaaaa) (L 0x5577557755775577) (L 0x1111111155555555) Z Z Z Z) (N (L 0x5544554455445544) (L 0xcccccccc00000000) (L 0xffccffccffffffff) (L 0xeecceecc00000000) Z Z Z Z) (N (L 0xaaaaaaaa00000000) (L 0x33003300000000) (L 0x333311113333) (L 0xff00ff00cc00cc00) Z Z Z Z) (N (L 0xffffff00ffffff00) (L 0x330033ffffffff) (L 0xaaaaeeeeeeeeeeee) (L 0xffff1111bbbb1111) Z Z Z Z) (N (L 0xffcc000000000000) (L 0x33333333) (L 0xf0f0e0e0e0e0e0e0) (L 0xffffffffeecceecc) Z Z Z Z) (N (L 0x333333333333) (L 0xff00aa00aa00aa00) (L 0xffeeff00ffeeff00) Z Z Z Z Z)))
def p10u3d0:=d5 E 13 1 9 (L 0x1fb)
def p10u3d1:=d5 E 12 19 14 (N (q [0x17ec3fb0,0xeee5fb47eebfaabe,0xaffabde9bfa6ee97,0xda1fe87ea7fe9ff2]) (L 0x9fb37ed3fb) Z Z Z Z Z Z)
def p10u3d2:=d5 E 11 126 26 (N (q [0x207fc80,0x63fa0107fe8041f,0xba1207fc80175fa0,0x807fc83c17d90f01,0xfe4101ff20607fc8,0x241ff20f18fc8041,0xff20107ecae81ff2]) (q [0x30afe40,0xc2ff90306fe40c1b,0xb90401fa81807ea0,0x315fa80807ea1201,0xfa80c35aa0306fa4,0xc1ba90001fe4101,0xffa0607fe8241ffa]) (q [0x905f680,0x817da0105f680417,0x9a1205f682017da0,0xb0bf641007fa0601,0xfe82407ea0015fe8,0x807fa0101fa8040,0x7aa000d6e82007ea]) (q [0x606ee82,0x41bfa001d7e8081b,0xfa0106ee8481bba0,0x497e8101bba0906,0xee83475ba0206ee8,0x201bba00236e8352,0x5ba0405f681817da]) (q [0x60bfe82,0x42ffa020bde8042f,0xfa010bee8482ffa0,0x80bfe8007bfa060b,0xde8242f7a010bde8,0x42f3a120bde8202,0xf7a3d0bde8101bfa]) (q [0x90abe80,0x82bfa010afe8042b,0xba120afe80097fa0,0x80afe800e5fa020a,0xbe8042afa010aae8,0x482afa4b0abe8202,0xafa720abe8102f7a]) (q [0x1017ec0,0x29fa0400eec040f,0xbb0a00eec0405bb0,0x108eec0429ba000a,0x6e81025fb003cfe8,0x1011fb01046ac001,0x9fa040abe8182afa]) (q [0x2fec004f,0xfa06023ec00cdfa0,0x9023ec00f1fa0401,0x5ec1805fb09017ec,0x59fa0400fec000,0xffb00057ec1803bb]))
def p10u3d3:=d5 E 10 295 35 (N (N (q [0x33f20c0,0x407bc824080f7903,0x3c63f209078c7e4,0x80107fc8000e0ff,0x9000281ff2060083,0xf64020f18fc8001e,0x20f9020041fb2010,0x383f64140107ec80,0x41e31d90083c41b2]) (q [0x60102fb4120,0x205f6800580bec82,0x417da000382fb4,0xa05f6818020bc,0xd0080817da040082,0xf34020705e682802,0xbcd00808179a010,0x882f34081205f681,0x100bed00820178a]) (q [0x137f4000,0x20a7e8000021fd00,0x1403bb000089f74,0x1386e8000291d,0xd02004053b010380,0xb760001166e80002,0x98dd0200429ba000,0x385374000a0a6e80,0x268dd0013403ba]) Z Z Z Z Z) (N (q [0x10883f64000,0x1106e810240ff902,0x201ff2010403f44,0x80f05f64181e0be,0xc8483c17d9010782,0xfb2020f05e64101e,0x3fc8303c07f9001,0x880ff2020f01fa40,0x41e03d48403c07e1]) (q [0x283774000,0xd3d6e824080d5d02,0x3474ba003f03774,0x80206ce824040dd,0xd0103475ba040403,0x774000c06ee40008,0x46dd0011805ba000,0x282fb40c0405b682,0x4080b6d02008175a]) (q [0x280ae6000,0x213de8000466fd04,0x810047b00011e3f4,0x4165e8000c2cf,0xd0002459fa000089,0xff40000387e80000,0x91fd00004cdba040,0x80af60001167e80,0x814fd0001829ba]) Z Z Z Z Z) (N (q [0x60103fe4120,0x207fc8000c31fd00,0x2463fa040083ff4,0x707fe800140ff,0xd030041fba010103,0xfe4000118fe80000,0x20fd020041fba010,0x383f74140107ee80,0x4040fd90000463ba]) (q [0x11e85e74000,0x506fe818080d5d00,0xf5fa00020e9f4,0x3f7e810040db,0xd030081bba00010e,0xbf4080106ee8000e,0xddd000281bba000,0x8eb74020206ee81,0x240ddd0004875ba]) (q [0x87e8000c,0x277d00010ccfa000,0x2d3f4000913be80,0x8787d00001d3fa]) Z Z Z Z Z) (N (q [0x31583752060,0xd1d6a408060dd481,0x83525a9030685352,0x30a6a4000803f,0xc8001807f9000100,0xff2000101fa40002,0x3d4800141ff2000,0x789ff20c0407be82,0x4080f7d020081f72]) (q [0x10405f54000,0xc0bfe4000c3dfd00,0x247bfa00008f7f4,0x11eee8000e17b,0xd000282f7a060085,0xe7402070bce82802,0x179d008442f3a010,0x405e540c3d0bde82,0x47a17bd008f42f7a]) Z Z Z Z Z Z) (N (q [0x187bd40c0,0x401ba8100403b503,0x807ea040900fd4,0x33cfa410061ad,0x50100c35aa002300,0xf52080306fa41806,0xdd4818ac1be9020,0x1837d2240306ea40,0x614f48200c1ba9]) (q [0x12585574244,0xb0aae80410155504,0x1c82aea000285ef4,0xc040b9e82408173,0xd030082f7a090105,0xef408010bde80404,0x17bd020042f3a010,0x385f7402020bce81,0x2417bd020202f7a]) Z Z Z Z Z Z) (N (q [0x2580ff2020,0x30bfa4040617d480,0xf407f90401837f2,0xc0306ee424060df,0x48000c75f9020183,0x7f2020306ea41006,0xddc8480c1ba9030,0x68eb72040306ee42,0x60dd48001407ea]) (q [0x409055f4000,0x425be8009602fd00,0x497ba000912f74,0x8080abe8041015d,0x5000302bf900041c,0xbd402020abe8002a,0x4f7d008082aba010,0x885574021527aea8,0x2155d258082afa]) Z Z Z Z Z Z) (N (q [0x500fd40c0,0x101ea8040403f502,0x407aa010380f54,0x140101ea8040403d,0x50084407aa010185,0x35200040d6e80004,0x1add0202007ea000,0x40afd404030afe40,0x40615f48080c2ba9]) (q [0x401054f40c0,0x20abe82404157d02,0x42afa0003855f4,0xa0abe81802155,0xd008082bfa000013,0xff408010aae8040e,0x155d050042aba010,0x10577402110aee80,0x24fdd0028003ba]) Z Z Z Z Z Z) (N (q [0x60585fb2120,0xb0bf64041617ec80,0x82c2f99120585fb2,0x100b0bf64000a03f,0xd0000c4ff9000007,0xbf40003337e42408,0x37502008077a090,0x100fd4002c01fe41,0x203f50001c07ea]) (q [0x10105374001,0x10a6e8000221dd00,0x1029ba000a1a374,0x4d0a6e8000414d,0xd0008429ba000909,0xff400043cfe80010,0x27fd0200411ab000,0x4053540004067e80,0x20cd5000142afa]) Z Z Z Z Z Z))
def p10u3d4:=d5 E 9 221 40 (N (N (q [0x8c407e9000080,0x7e940083c07a910,0x383c07a9a0083c07,0xa90008c407a90008,0x8007a940403c07e1,0x1019f9000004,0x19a900203c41f200,0xc441f210383c63,0xb240083c41b20038,0x3c41b20008c441b2]) (q [0x400808171a103808,0x179a0008b0179900,0xa60179940082017,0x8a10382c2f991040,0x2c2f8900000c21f9,0x28080772902008,0x66a00080c4fe900,0x80ccda940080807,0x6a0008b007e90028,0x407aa00080c4fa9]) Z Z Z Z Z Z) (N (q [0x1c41ba000808,0x41b200403c4ff140,0x8201fa240083c17,0xd900383c17d90050,0x3c17d960083c1799,0x8017d940083c,0x179910383c1799a0,0x83c179900088017,0x9900003c3df94008,0x3c07e960083c07a9]) (q [0x3421f9002808,0x1b724008081b3a00,0x28081b329020081a,0x3a0020301bb90000,0x148dba002118053a,0x2c21d9002808,0x1752902008165a00,0x30b017d90048b017,0xd9400808175a0008,0xb017d9002804179a]) Z Z Z Z Z Z) (N (q [0x500407a9000808,0x7a900084407a900,0x21f900483c4e,0xf99020081e720008,0x3c4ff94008081f72,0x1041fa000008,0x41f20028041fb200,0x83c4fb94008081f,0x321038081fb20008,0x1c63ba00200441ba]) (q [0x1038082aba000808,0x9fba000004e3ba40,0x8202aaa0020302a,0xf90008302ba90001,0xc819e90001c42afa,0x1010549eba0009c4,0x2aba0028042f3a10,0x38082f3a4008202f,0x2a0008302fa90008,0x1c7bba1038f42f3a]) Z Z Z Z Z Z) (N (q [0x2680c1ba9201834,0x29a901080c1ba900,0x200c29a9001850d1,0xa902680c29a90010,0xc29a901080c29a9,0x1407f9000000,0x3df9002008077900,0x200407e900300407,0xa900080807e90020,0x407a900081c07a9]) (q [0x2008293a026808,0x29ba00000163ba00,0x208429ba000084d1,0xba01080829b20008,0x204faa00202029aa,0x304ff9002004,0x19aa00003029a900,0x28082a724008082a,0x7a000000e3fa0028,0x42aba4008082a3a]) Z Z Z Z Z Z) (N (q [0x2300807a900280c,0x1be90018781ba960,0x200c1aa940100c1b,0x6960100c1ba94090,0xc1ba900200c29e9,0x300c29a900100c,0x29e900280c1ba940,0x183474a940100c1b,0x2920183475a94018,0x3429a90018e829a9]) (q [0x4a1ba002804,0x5330008084f3a00,0x808e1ba00200459,0x3a00081c59ba0000,0x12fba00012003ba,0x400808293a003808,0x29ba02680405ba00,0x200443ba00001c43,0xba00088405b20000,0x1429ba00012029ba]) Z Z Z Z Z Z) (N (q [0x80c75a910100c,0x1ba900280c1bb900,0x1834f5a990200c1a,0xa903f00c1ba94010,0xc1b3990100c1ba9,0x40400c1ba900000c,0x21e90002d007e900,0x2808076200200cf3,0xe900280c35aa4010,0xc352a00211807a9]) (q [0x821720048084e,0x7a002008f07a0000,0x145972004810587a,0xa1fa000808,0x4f7a002004597a00,0x91fa00200829,0x7a00001043fa0000,0x8405f200000421ba]) Z Z Z Z Z Z) (q [0x10100c2be910100c,0x2ba910880c2ba900,0x80c9fa905000407,0xa900092c07a91038,0xc2fa90008f407e9,0x8f407a9000078,0x1bb900000cf5e900,0x1f807e940100c1b,0x7940080c1ba90038,0xc1ba900500c1ba9]) (q [0x80ce1a900080d,0x23a9400808072a10,0x380807aa0008b007,0xa9000a6007a94008,0xc29a900380c29a9,0x500c29a900080c,0xd1a902680407a910,0x100c29a900880c29,0xa900088407a90000,0x1435ba002008353a]))
def p10u3d5:=d5 E 8 86 49 (N (q [0x4027fc8000020f,0x286e400000008437,0x2000008804fb9002,0x404209900000e0,0x2106c8002080789f,0x420000208017d900,0x2004400bcc80000e,0x2005e64000041000,0xfd2001038c407a90,0x20044003d480000,0xe2001ea400004008,0x3352000038c441b2]) (q [0x84063ad480840403,0x6e8400005018535,0x20002400c29a9002,0x80614948134040,0x30a6a4000005880f,0x520041080c29a900,0x840668d4808404,0x30a684000050100,0xee20040080807690,0x140203d480100,0x20201ca400207010,0xf520000003ca1f9]) (q [0x4e203d480040e3d,0x1ea500202018365,0x20050100c1b31902,0x8060d148000040,0x308584000030d043,0x520050100c352200,0x148c03d480108c,0x201ca400a020183,0x6c20040100c29690,0x2808060d9080009,0x306ea500403068,0x52520041080c1ba9]) (q [0x650f480000203,0x86a400001019435,0x2005008080722000,0x8080670d480040e2,0xc01ea4000004b80f,0x520002400407a940,0x808061494801c04,0x30a6a409a010100,0xf520040088407a90,0x8840403d080000,0x1a086e400005010,0x6a640010100c9fa9]) (q [0x2810dc80000a02,0xa4c800048010527,0x40000012043ba002,0x840414990000020,0xc13ea40000406053,0x52005008082a3200,0x2004181554800004,0xd085c4000052300,0xa640000082c21990,0x2804040b8900040,0xe2c05e64000004b8,0x2f320000100c2171]) (q [0x10104,0x26400000808a13a0,0x14022c9900009,0x1014e800801108,0xa640000388405b2]) Z Z)
def p10u3d6:=d5 E 7 13 48 (q [0x10502131,0x10100c21210480,0x808072980110808,0x721000010682131,0x20186821210052,0x300807210050100c,0x29210480100c2929,0x2408407a98210,0x100c292100500808,0x72100000080a1b9])
def p11u2d0:=d5 E 13 1 9 (L 0x1fa)
def p11u2d1:=d5 E 12 28 17 (N (q [0xb3fd,0x177e80bf433fa63f,0xd2ffe807f403ba49,0xfd097e8d7f46ffa9,0x9fd047e82ff207f9]) (q [0x4f,0xd21fe8a7f40dfa4a,0xfd307e827f451fa1,0xdfd39fe8c3f449fa]) Z Z Z Z Z Z)
def p11u2d2:=d5 E 11 230 25 (N (N (q [0x403,0xfc9901fe41a5bf20,0x407f90203f48101e,0xe4080f532407f924,0x3fc830d7e4186b7,0x2d407e90036fc880,0x1fe419eff2004df9]) (q [0x207,0xfd0003fe85007f40,0x15fa0229dd0600f,0xe83007740495fa12,0x1fd01147e8e807f,0x40455fab201fd013,0x9ee98007f4c003ba]) Z Z Z Z Z Z) (N (q [0x240b,0xfc8805fe400d3f21,0x7f98603fca901f,0xe4300ff32807f912,0x3fca801fe4e80ff,0x20c57f9e603fcb00,0x1fe5200ff2b807f9]) (q [0x16,0xfd16017a8005bd40,0x5bfa0c19fd090cf,0xe8e867f464057a08,0x63fd63017e8217ff,0x4014bfabe02fd005,0xbfe82007f50c03fa]) Z Z Z Z Z Z) (N (q [0x3208,0xfd0019fe80823d40,0x411ba0208d50817f,0x6800bfb42019f900,0xcfc8405fe4302ff,0x22417f9480bec820,0x5fe4082ff20417b9]) (q [0x47,0xed002efe8200bf41,0x57a5202fd06017,0xeb000bf42405fa3a,0x2fd003e7eb700bf,0x46c05fa001bfd1b0,0x16e8006f745805fa]) Z Z Z Z Z Z) (N (q [0x8608,0xfd06047ea5023f42,0xd7fa006bfd00537,0xe84183d42411fa10,0x28fd1d047e98023f,0x49011fa1053fd2e0,0x47e97023d42005fa]) (q [0x9f,0xfd0040fe80197f41,0x861fa1230fd1d187,0xe8014bf40189fa00,0x9cfd0659fe801d7f,0x400ebba0064fd061,0x77e848bbf4745dfa]) Z Z Z Z Z Z) (N (q [0x8f,0xfd241af69a80bf40,0x3ffa001fdd004d7,0xe80147f2106ffa6e,0x2fd011bea800eff,0x21133fa0c99fd003,0x6fe801b7741011fa]) (q [0x57,0xdd0070fe84b17f42,0x5d1fa1409fd00737,0xe80373f42409fa12,0x47d0914fe83027f,0x40107fa009bfd000,0xc7e80062f424e7fa]) Z Z Z Z Z Z) (N (q [0x2429,0xdd06097e8912bf42,0x425fa2428fd1d097,0xe8927bf4c025fa60,0x12dd12127e9704bf,0x44805fa3212fd010,0x96e820d7f4186bfa]) (q [0x5,0xfd00357e820a7f40,0xadfa0082fd06637,0xe8337ff4280dfa00,0x7dfd06027e83011f,0x40111fa009dfd293,0x7e83183f400affa]) Z Z Z Z Z Z) (N (q [0x224,0xdd2e00ee8080b746,0x403ba0211dd3300e,0xe82127f58093fa12,0x49fd0124ee800fff,0x4007fea0812fd430,0x97e891d3f400e9fa]) (q [0x21013f,0x40085fa1c04ed390,0x27e800e7f41409fa]) Z Z Z Z Z Z) (q [0x224,0xfd2e00fe8080bf46,0x403fa0211fd0008f,0xe82007750c03ba02,0x7dd0a00ee8092b7,0x42403ba0228dd1d0,0xee808ab756403ba]))
def p11u2d3:=d5 E 10 598 35 (N (N (q [0x20dbf2003,0x612764006c02fc80,0x46da9040400ff2,0x5c0801fa4041003d,0x48200cf7f901019e,0xf520004137e40052,0x26fc800184df9001,0x300bf20001137a40,0x226d48009893f9]) (q [0x107f2840,0x401fe4380803ec82,0x81007f9000280ff2,0x4c027e400d403f,0xc820a407f9002b00,0xfd2008201fe400fa,0x3fc800183df9000,0x187bf200000f7e41,0x80803fc8301006f9]) (q [0x28dff4083,0x7015e8100237d500,0x81c6faa0a008df54,0x237016a8046e11d,0x50001077f900010e,0xff200011dea40008,0x6dfd00018dbba000,0x21b77400f936ee83,0x80808ed0013809fa]) (q [0x280774000,0x1356e8100207dd00,0x81c71ba006180774,0x14012f6e800025ed,0xd0501003ba0a0200,0x574000a03ee82802,0x75d0028803ba000,0xa7754000a00ee82,0x408015d048040eba]) (q [0x2b80bf4005,0x7016e8258a02bd04,0x810057a0902009f4,0x1204011e8003002b,0xd0206c057a006680,0xbf40c1b016e81036,0x29d6686c05ba090,0xd80b74261b016e80,0x261bdd02058057a]) Z Z Z) (N (q [0x1586bf2008,0xe01fe408061afc80,0x407e9040186b72,0x2b0d6e638061ad,0xc8100c35b9010186,0xb52000101ea4106a,0x3f4830d407e9241,0xa80f926a0201fa40,0x3e03f48007c07a9]) (q [0x10102ff2080,0x105ee4040e0bdc85,0x417b9011202f32,0x20205ee404220bd,0xc8204817f9121202,0xfb2080805fe49010,0xbec8082017a9000,0x20d3f200241a7640,0x434fc8000469a9]) (q [0x207ff4000,0x53fe8000c1fdd00,0x7c05fa000207f74,0x1f426e8014e1fd,0xd0007c05ba000fab,0x37400044d7e80048,0x9aed000012bf9000,0x2147f2000628fe40,0x4851ec80008a3f9]) (q [0x16807f4001,0x903fe8000055fd0c,0x804057a0400847f4,0x708fe8001411f,0xd0300423ba010104,0x7e4000908fe80002,0x11dd3b81003ba0e0,0x200734720400ea80,0x7201d50281003ba]) (q [0x4977f4000,0x5dfe80000bbdd00,0x1405f2420200af4,0x1c0401568e40802b,0xd028100572000280,0xaf40005015c81052,0x2bd0015805fa066,0x300af40c04015e81,0x808027d03010047a]) Z Z Z) (N (q [0x10100f52320,0x101ea4040696d480,0x84407a9330080f52,0x84901fe4049203d,0x4800fc07e9040900,0xff2007401fe44850,0x3fc9804807b9120,0x100ff2021201ea41,0x61afc8300c35b9]) (q [0x833d2000,0x1066e400020cd480,0x8819d9000008bb2,0x505fe418080b7,0xc8481016f9040102,0xef20c0205fe42404,0xbfc8200417f9000,0x382ff2000a05fe41,0x8020bdc8089017d9]) (q [0x6204b74001,0x223f68102402bd00,0x4837ba000905bd4,0x2d097e8100212d,0xd0001c25ba00009d,0x3740212146e80424,0x2dd00001e5fa000,0x28d7f4008f023e81,0x6a02bd000016dfa]) (q [0x40080bf4080,0x1015e8040e02fd00,0x1c05fa000500bf4,0x229016e8180202d,0xd0e80405fa6e0080,0xbf4022a015e80026,0x2fd0000027fa010,0xd80b7400010dee80,0x42c02f5000042dea]) (q [0x4a7fd4000,0x632be80012657d00,0x1ebfa0018062f4,0x9297e8000054f,0xd00000a9ea00002a,0xff200005e7e8000c,0x75dd001d579ba007,0xd1d7740006323e80,0x12647d000b8317a]) Z Z Z) (N (q [0xa0080f72120,0x101ea4b80203d480,0x80807b9010880f72,0x80101ea50c0203d,0x48081c07a90a0080,0xf52024a01ea40450,0x3d48e80407a9010,0x18af52022a01ea56,0x40203d48089007a9]) (q [0x17833b2002,0x20476400080cfc80,0x10c19f90003033f2,0x4a067e400120cf,0xc800a019f9000e83,0x3f200cb067e40060,0xcfc8009019f9001,0x7033f20002067e40,0x320cfc8022819f9]) (q [0x20ffd4003,0xf707a801f03ff500,0xfcb9e9420204b74,0x1c0409768000a12f,0xd00001ddfa04090a,0x7740000767e80030,0x12fd00060257a040,0x927af40012297c80,0xca12dd180493d3a]) (q [0x287f4000,0x141ee800029bf500,0x6003fa000c006f4,0x3b7e8000238f,0xd00004d9da00008f,0x3f400011e7c80002,0x81dd00004a5fa003,0x2807740001296e80,0x247ed00004bbfa]) (q [0x24ff2000,0x3fe800aedbdd00,0x1b1f90004811f4,0x978fe80000eff,0xd00001a9f900003b,0x7f4000902fe8241c,0x46d0481408fa000,0x253f200f60c5e80,0x19218bd00014317a]) Z Z Z) (N (q [0x12500fd2022,0x801fa4740203f480,0x80c57e9011500fd2,0xb20101fa404e603d,0x49800407e9300080,0xf52022401fa40404,0x3f48c80407e9010,0x1a5bd2021101fa41,0x203dc8081c07b9]) (q [0x10404744080,0x817f6800d62fed17,0x205fca01040bf14,0x417f68000c2fe,0xd000bc51da00180b,0xfb4002f017680032,0x2fed0202019f9003,0x5833f20053067e4b,0x8100cf48082019a9]) (q [0x11504774020,0x208ec80002addd00,0x8fc23aa041980774,0xc200ee8006607d,0xd1980451ba004380,0x674005919ee8cc02,0x2dd0200493ba000,0x20fff4003f307a80,0x123ff500000b9f9]) (q [0x5013f4000,0xa023e8100229dd00,0x505ba000301df4,0x62bee800027dd,0xd0301003ba060200,0x574000603ee81802,0x75d0000145fa004,0x40077400014efa80,0xafd000240efa]) (q [0x1c817f4000,0x4087e4000a80fd00,0x2900bfa0027017f4,0x5087e4000010f,0xc80001cbfa00028a,0x7f400042b7e8000c,0x47d00019b5f9000,0x38ff4000602fe81,0x81c046d0301408fa]) Z Z Z) (N (q [0x190100ef2080,0x101fe4000e03fc80,0x2807f9060080f72,0x120101fa4b80203f,0x48080807f9000880,0xff2080101fa50c02,0x3f48081c07e90a0,0x80fd2022901ea41,0x80203f48300407a9]) (q [0x40082354860,0x1046a8040e08d505,0x411aa012502354,0x20835ea8041028d,0x50e80411aa011502,0x354b201046a80448,0x8d500820a7aa010,0x400b543201046a80,0x23fd50082023aa]) (q [0x4f74021,0x6016a8000216d500,0xb403ba190081f74,0x3a1900ee8000255d,0xd0c804053a040084,0x774020708ee82802,0x11dd0480423ba1d0,0x847743a0108ec80,0x2aedd6600423ba]) (q [0x52811f4085,0xf015e8014a02fd00,0x116ffa003b813f4,0x840400ee8380801e,0xd1c81003ea050200,0x7f4000500fe80002,0x6afd0015c0fba000,0x81f7400012f7e80,0x14077d00028bdfa]) (q [0x84,0xeed0003873da000,0x2103f20000207e40,0x8405fd000380bda]) Z Z Z) (N (q [0x290100ff20c0,0x201fe4240403fc8e,0x80807f9003e00ff2,0xdc0201fe408062bf,0xc8d80807f9000d80,0xff2360201ee40036,0x3dc8b00807e9000,0xb00fd20045017e40,0x5a03fc8e86407f9]) (q [0x16823f400a,0x60cfe8000833fd00,0xcc51fa00180cf74,0x33017e8100208f,0x50001c11ea060082,0x3540208147a8c002,0x8d50082005ea190,0x823d40801046e82,0x40208d51700411aa]) (q [0x3200774122,0xe00ea8000247cd00,0x4bbba040080b74,0x801014e8040e02d,0xd0500405ba090080,0xb743a01016e80002,0x7cdd3700405ba011,0x500a742601016e80,0x2601dd0004c05ba]) (q [0x985b54001,0x61f728002c1cf480,0x1e9fa00030b5f4,0x916be8000005f,0xd00064317a000e8b,0x5f4002d015e81832,0x2bd04864057a1d0,0xc80ae4000531fe81,0xc602bd00014bffa]) Z Z Z Z) (N (q [0x4400ff2120,0x401be4010603fc80,0x6007f9000c00ef2,0x80315be4017203f,0xc8027c07e9004080,0xff2006501fe400a4,0x3fc8019007f9002,0x380fb2005d01fe41,0x403fc820080779]) (q [0x3902023d4000,0x5047e80000e4fd00,0x1c5fa002b82354,0x18047e8003008b,0xd0027011ea040414,0xef400c0046e8008e,0x8ed0019011ea040,0x400af400a6017e80,0x3608dd000202dea]) (q [0x5080774000,0x14dea8003001dd00,0x60033a00009db74,0x8601154e8040e2ad,0xd0000471ba01150a,0x3743a01156e8017e,0x1dd0032803ba000,0x9b33400011e6e80,0x23cd90000539aa]) (q [0x4800bf4121,0x6017a8007c02ed00,0x839f9000485bd4,0x1f76800001cf,0xc82058056a060b00,0xbd52016017a84c2c,0x2f50985805aa161,0xf00b942c020e7a40,0x12016f50004c2dea]) Z Z Z Z))
def p11u2d4:=d5 E 9 557 44 (N (N (q [0x40082007a900003,0x2007f9040080cf7a,0x900000144df90000,0x1bdf9000209805,0x7900000584de9000,0x20044de900030044,0xda9000089805e900,0x20044da9000081c,0x4da900050044da90,0x89805a9000089,0x823a900000fc4de9]) (q [0x43db909020,0x406a9090081c06a,0x9003200407a90000,0x91c0789000097407,0xa904008080739010,0x380807b909008080,0x7a9090084407a977,0x200407a90e02004,0x789050200407a90,0x280407a9002601,0x3a900009a807a9]) (q [0x92819a900008,0xa019a9000e80419a,0x9006580419a90000,0x8a819a9002c80419,0xa9000089019a9000,0x80819a9000c8041,0x9a9004500419a900,0x84419a90002088,0x19d9000088819890,0x1045d9000008,0x805d9000006445d9]) (q [0x1038a8053a00008,0xe0053a0409804053,0xa003100405ba0009,0x81c05ba000204c05,0x3a000998805ba000,0x4c79b204008580,0x52a010385805aa00,0x80839a90000004,0x39a9000001403ba0,0xc860033a000000,0x50bba0016804053a]) (q [0x4ca9aa00001,0x516bca0000150d3e,0x9000200881790021,0x140572000701405,0x52001c8140572000,0x2a00057200520140,0x5720027014057200,0x2808217100028a4,0x5720002158057a0,0x30140572060701,0x45a06028100472]) Z Z Z) (N (q [0x307c07a9000f8,0x807e9000207c07a,0x9000fa1007a90053,0x87c07a9000f80807,0xa9000fab007a9000,0x146df900020d80,0x57900020046da900,0x81c6da90005004,0x6da900008d849890,0x8d805a900008d,0x823a9002382007c9]) (q [0x11480807a906008,0x807a91d0080807e,0x96e0080807e90115,0x80769000980807,0xe9000004c07e9010,0xd80807a9000086c0,0x7a9000091405e900,0x1680407e91900808,0x769040084407e90,0x60084407a9010104,0x407e1000280407b9]) (q [0xb419f900003,0x1c19f90045010197,0x9000200419e90003,0x419a900008a019,0xe9001800419a9000,0x80819e9000c8041,0x9e9000200419b900,0x480419a90017004,0x19a9000200419a90,0x2180419a9000081,0xc19a9000500419a9]) (q [0x7702004053a0e020,0x4051a3902004052,0xa050200405320002,0x804053a000280405,0x32040081c053a010,0x38e0053a00608040,0x5ba0a02004053a0a,0x2004043a000501c,0x5ba0902004043a0,0x9d805ba000c00,0x4053a0000af405ba]) (q [0x41a1f900003,0xac21f90000040cff,0x90000001abf90000,0xa421f90000001ad,0xf9000001821f9000,0x30380ada00030102,0xf90000025a5f900,0x2421f90004838,0xada000481020f90,0x615179000006,0x21790000000d3f9]) Z Z Z) (N (q [0x40100c353900010,0xac35b9040080c35a,0x900008ac35a90047,0x407a9010100c35,0xa9000200407a9000,0x81c07a900050040,0x7a9000080807a900,0x84407a900028d4,0x7e900000d43de90,0x41a808076900002d,0x807e9000207c07e9]) (q [0x4400407a90000a,0xc07a9000c00407e,0x9000c00407690000,0xae407a900008e007,0xe900009b007c9000,0x8f007e900008f00,0x7e10000a0407a900,0x94807e90032804,0x7a9000094807a90,0x40080807e9040080,0x80769010380807e9]) (q [0x20bc19d900170,0xbc19c900008bc198,0x9000208811d90017,0x8811c9000088811,0x89000701019d9000,0x1419f9000028c0,0x9f9000000147f900,0x6019f90000060,0x1979000011c19d90,0x20081979000006,0xc19b9000005819e9]) (q [0x280421b900000,0x421b900028040fb,0xa002c0040fba0000,0x2f8033a000501403,0xba0a07010029a0a0,0x281002ba00000052,0x7a9000000529a900,0x64860032a0002860,0x33a000016003ba0,0x95079a2000000,0x557a9000280405b2]) (q [0x3881d90000,0x15ff9000001481,0xf9000010821f9000,0x3821d900000e42,0x1f900000150dea00,0x1571da0000014,0xdff9000020021f90,0x29021f9000013,0x821f90000014cff9]) Z Z Z) (N (q [0x40092407a900020,0xfc07e90409008077,0x9040084807a90000,0x9d007a901090a007,0xa9010900807a9000,0x3df9040100c3,0x579000200407e900,0x300407a90000808,0x7e9000280c35b90,0x20ac34b9000007,0x835b900470ac34b9]) (q [0x400808077900038,0x807f9420200407a,0x90e0200407c90502,0x407e9000280407,0xe9002601003e9000,0x9a807e900009780,0x7e904008a407a900,0xa0807a90000004,0x3de900009f407a90,0x60200407a9060200,0x406a9060081c06a9]) (q [0x10382005aa00000,0x4c11aa001680411a,0xa190081c11aa0000,0x95411aa00020047f,0xaa0000004b9a9040,0x8205f8a0000001e,0x7da00000145fda00,0xb45fda000214c,0x1979000030019b90,0x40082019a900009a,0xc19a9000094c19a9]) (q [0x40086c053a04008,0x58056a000080839e,0x9000000439e90016,0x804057a000301c22,0xba04008082372000,0x70e4038a00020048,0x1a9000000481a900,0x20044bba0007014,0x39a001c81403aa0,0x200421b9000000,0x44bba002701403aa]) Z Z Z Z) (N (q [0x10384407a90a008,0x4407a91d0084407a,0x91d0084407a10000,0xab807a9cc0084407,0xa9010880c57a9011,0x504407a901010440,0x7a10000ab407a904,0x1980407a90061004,0x7a933008a007a90,0x438040729002c8c,0xc07a9330080807a9]) (q [0x40100c5679040d8,0x80779040d808073,0x9130d80807a90009,0x86c07a9040b00807,0x69001f00807c9000,0xf807c900021140,0x57900000588be900,0x1407f9000c860,0x779001680807791,0xd0c8080771000091,0xc07c9000097407e9]) (q [0x10dff900000,0x2021f90000001aff,0x9000282005720400,0x820056a000091c11,0x8a0e02004118a000,0x280411aa000c0041,0x1aa000c004112a00,0x8e011aa00009b0,0x118a0000004a9aa0,0x82079a2040082,0xa72a0400820052a]) (q [0x527e900000,0x529e9000280405f,0x24202004053a0e02,0x4055a390200405,0x6a05020040572000,0x28040572000081c0,0x5ba0005010047a04,0x8a4053a0602004,0x53a0602004043a0,0xc004057a00008e,0x57a000204c057a]) Z Z Z Z) (N (q [0x1d0080807a900009,0xf007a96e0080807a,0x9010100c57a90115,0x80729130080807,0xa9000980407a9000,0x980807a9000004c0,0x7a9000091405a900,0x1680407a9190081c,0x7a91d0c80407a90,0x95407a9190080,0x80729040084407a9]) (q [0x2860077900001,0x5007e9000280807f,0x1420200807790e02,0x80759050200807,0x7100028080779000,0x2808077100260100,0x5790414808077900,0x2b00807e90000008,0x3df9060200807790,0x6020080679090200,0x80679000c0080779]) (q [0x112bf900000,0x912bd90000014a3f,0x90002008a3790000,0xdc21f900028dc05,0x7200028046faa040,0x8dc052a01038dc0,0x5aa000001477f900,0x200877790002004,0x77a9000081c77a90,0x500477a9000080,0x877a9000084477a9]) (q [0x14057200001,0x8c21f9000298c057,0x2000017c21f90002,0x97c0572000200481,0xe9000701403da000,0x200421f900000004,0xbfa000000421f900,0x280bfa0005038,0x8da000501408fa0,0x301403ba060701,0x29a060281002ba]) Z Z Z Z) (N (q [0x40080c56a901038,0xc56a943008a8072,0x901038a807a90000,0x8e007a901150a007,0xa91d008a807a9005,0xf80407a900650040,0x7a900009b0078900,0x8f007a900008f0,0x7a1040080807a90,0x4008080729010380,0x807a90a0080807a9]) (q [0x890698900008,0x869a9000084469a,0x9000001083f90000,0x9083d9000010405,0xf1000000483a9000,0x701407d900002340,0xbf9000001499f900,0x215807e90000010,0x3df9000301407f90,0x103cf9060701,0x6d9060281006f9]) (q [0x419804053a00198,0x1c05ba0000010b9f,0x900020fcb9e90000,0x4821f9000284805,0x720400848053a000,0x19ff900000d42,0x1f9000023c0afa00,0x28d405720000001,0xb3f9000207c057a0,0x143fba000207,0xc053a000fa1005ba]) (q [0x409858052a13310,0x5805aa040b0f8054,0xa040b00839690009,0x80839e9000980839,0xa9001f00839c9001,0x905805c900098587,0x9a2000004c39e900,0x4c39a900000f8,0x39c900000c82dc90,0x19df9000000,0x21f900048b4047a]) Z Z Z Z) (N (q [0x40081c07a901038,0xe007a9006180407a,0x90a0097807a90000,0x97807a900050043d,0xa9000080c3da9000,0x43da90a020040,0x7a90a0200406a90a,0x81c06a90051004,0x7a9005080407a90,0xc00407a9000c00,0x4072900009d807a9]) (q [0x4458900028,0x817710902008167,0x9040080817790002,0x80417b9040080817,0x39010380817b9040,0x82017a901120201,0x789000001469f900,0x113f90002008,0x6979000000165f90,0x200469a9000081,0xc69a9000500469a9]) (q [0x190081c053a1d0c8,0x405320000954053,0xa000280423b20000,0x22c03ba000501c22,0xba000c004233a000,0xc00423b2000c0042,0x33200008e023ba04,0x80823320103808,0x23b2011500823320,0x85823a2000084,0x4b9a90043804513a]) (q [0x4810047a00048,0x1405720907010045,0xa090281004720002,0x86c0572000286c05,0x32090206c043a040,0x986c053a00028580,0x5720902058046a00,0x20f8055a0002008,0x397900000c805d90,0x28580562900205,0x8046a0409858056a]) Z Z Z Z))
def p11u2d5:=d5 E 8 295 52 (N (N (q [0x51a8080761000,0x40f8080769000002,0x87c07a900040f808,0x729001f4200807a,0x90000028d8057100,0x28046da900000,0x5cfa90004008d,0x805290001038d805,0xa900006400407a90,0x289805710004,0x89805690000028,0x44da90004008980,0x52900010389805a9]) (q [0xc8044589000,0x8882389000500,0x8081731000002808,0x6971000000224057,0x900000280469a900,0x22403a900040,0x808692900010380,0x869a900000000565,0xa900000000119f90,0x210405710000,0x200483a90000008,0x1c83a90000050048,0x3a90000008908389]) (q [0x20c80559000,0x5098580562000509,0x858052200050b0f8,0x54200050b008396,0x1000409808396900,0x409808392900133,0x100839a900041f00,0x8394900041905805,0x490000098c805890,0x98f039a10000,0x4c65890000000,0x1a3f90000070042,0x1d9000000010b5f9]) Z Z Z Z Z) (N (q [0x180084407a1001,0x800844072100011c,0x4407a9080101044,0x72102070104407a,0x1022a01044072100,0x87008a0072908330,0x808072908010900,0x8072900040080807,0x6900050100c35310,0x4010ac34390801,0x100c35290000028,0x407a90004008080,0x72900010380807a9]) (q [0x9b01989000,0x4008081929000103,0x80819a900000004c,0x19a900001680419a,0x900190081c19a900,0x95419a900006,0x380419a9008a0200,0x4192900040088819,0x8900000001445d90,0x208805590000,0x200445890000008,0x1c45890000050044,0x5890000008880589]) (q [0x303820d9000,0x483820d9000000,0x615f7900000004c,0xd3a90000002d4d3c,0x9000002808817100,0x2a18056200000,0x2808df7100004000,0x8217100002700821,0x71000002808cf710,0x60701404520009,0x701404520005098,0x6c05320000028f80,0x5520000028083971]) Z Z Z Z Z) (N (q [0x130380807a9000,0x4098080729001331,0x807a90000098f0,0x7a1000400914052,0x900010391405a900,0x190c004072900000,0xa1407a9002d0080,0x8072932010380807,0x293a190080807210,0x12a80807290005,0x84407a10000458,0x407a9000a038440,0x6a90018008440729]) (q [0x5008200522000,0x2004b9a9000000,0xbc21d900040094c,0x19290004008bc198,0x9000400888118900,0x3c0317900000,0x2808197100040080,0x8196900000091c19,0x89000e0200419890,0x280419a90000,0x28c03a900000c0,0x419a900000c0041,0x9290000008e019a9]) (q [0x1555,0xe9000000014ffd90,0x21821e90000,0x2e021d90000003,0xdc20f90000003a82,0x1b90000002c021f1]) Z Z Z Z Z) (N (q [0x5008080729000,0x5008080721004c02,0x40529080103808,0x72902071c008072,0x900c10080807a914,0x400808072914040,0x808062900013b00,0x807a900180080807,0x2900015e80807a90,0x8010100c56290207,0x15008072900011c0,0x807290813008080,0x72900620080807a9]) (q [0x84421b1000,0x5a7b9000045,0x804053200011c008,0x233200000023c20f,0x900000007c21b900,0x287c053200000,0x2808a3710000008d,0xc21a90005008dc05,0x2200000280877710,0x280477a90004,0x80877290001038,0x877a90000008202,0x1a9000000004d3a9]) Z Z Z Z Z Z) (N (q [0x89407a9000,0x4681403a9000002,0x93003a900050081c,0x7a900580081c07a,0x900005f004072900,0xa0280407a9140e0,0x2004068914050200,0x406a900000081c3c,0xa900050c00407290,0x2c00407a90005,0x80807a1ee04008,0x807291c04008080,0x7090a04008080721]) (q [0x5008082131000,0x50081c0532005800,0x81c0532000a02804,0x532140e02004041,0xa140502004043200,0x2c004053200050,0x9804053200000284,0xc053200050085805,0x2200040080839290,0x10380839a90000,0x8c805890000000,0x421b90000028040,0x532000000a14053a]) Z Z Z Z Z Z) (N (q [0x5008080761004,0xc020040569080114,0x80807290c0400808,0x7290c0400808062,0x9001800808076900,0x11c008076900040,0x9808076908010d80,0x8072900040091405,0x69002d0080807690,0x8010104407610005,0x80807311204008,0x806290004008940,0x7a9000e028040789]) (q [0x81d53b9000,0x284bba000005,0x421b9000005010,0x4aba000a07014029,0xa000a0200420b900,0xc005512900000,0xc004213900000000,0x553b90000008f0d3,0xa100040080881290,0x4008940532000e,0x280405120039028,0x405220000008940,0x532004e028040522]) Z Z Z Z Z Z) (N (q [0x50d8080771000,0x50d808073108130d,0x808072900050b008,0x76100041f008074,0x9000002914057100,0x20588b6900000,0x28080771000e0280,0x407c900060280407,0xa90c0e0200406890,0xc050200406a90005,0x80807e18404008,0x807291c04008080,0x7490a04008080761]) (q [0x5008580562000,0x4008083969000007,0x48189000002004,0x47b90000070044b9,0xa00000280481a900,0x7004219900001,0xc80421a900000200,0x4b5b900000000447,0xb9000002804dfa90,0x2700421a90000,0x2804cfa90000000,0x4b5b9000000840c,0xfa900000081c21b9]) Z Z Z Z Z Z) (N (q [0x90405a1000,0x5bba9000000,0x90423a1000000014,0x3df90000070103cd,0x90000028103cf900,0x60701406d9000e0,0x2808075100004681,0x4057100000293005,0x7100042b00807690,0x20083d790006,0x280807710000020,0x83c790c0e020080,0x6590c05020080671]) (q [0x47f9000,0xb5f9000000,0x2821f9000005038,0xada00000501020f,0x900000300421b900,0x607014029a00060,0x200420b900040080,0x88169000e0280405,0x5200000009405720,0x60280405320c0e,0x2004041a0c05020,0x4043200000284c0,0x57200050086c0532]) Z Z Z Z Z Z))
def p11u2d6:=d5 E 7 99 58 (N (q [0x28040e,0x201c840b0010380,0x8072100501402020,0x1c8681c040080806,0x9a0281002020188,0x4000580080807210,0x284c020201c8400,0x50980807210000,0x1402450148400001,0x42808072900022c0,0x20201c8400238010,0x4407210000140202,0x1c84000050f8080,0x7210000140236014,0x8400005008980521]) (q [0x301402,0x201c8581c040080,0x8060960281002020,0x1884000050980807,0x61002804360201c8,0x4000040080c47a80,0x38022501e2400,0x80c47a80000,0x142501ea40000a,0x209406a90050380,0xa0101a2400801128,0x807210070140202,0x1c0400001128080,0x7210002340a01014,0x8400005260040521]) (q [0x1402,0x21a484000004480,0x40529000000008c0,0x15c4000000023003,0xa900001002410148,0x4000010390405a10,0x1c050f36400,0x28083d710000,0x3808020f16400005,0x20083c710030380,0xa020194400a130d8,0x807210000147c02,0x1d0400000028588,0xb610030380a0101a,0x2401c05008080741]) (q [0x2808,0x25010c80140e0280,0x40412000000c2010,0x14c8000000998405,0x320000044a160148,0x8000050080839210,0x1002320142400,0x1038c805890000,0x1402021dc8400005,0x80819210000000,0xa220154400000028,0x445890000100222,0x142400001038880,0x5890000640207116,0x2400000009544589]) (q [0x1c,0x12d664000000280,0x4ff8900000002b00,0x8684000000001cb5,0xb9000000000a11ee,0x4000000501046b90,0x140e12a6800,0xa0700420990000,0x10020211cc40000e,0x89405120000140,0x2022048400000008,0x847310000140202,0x37c840004e008082,0x121000014020233c,0x8400000050940532]) (q [0xa,0x3201544000133085,0x8052200001426020,0xe584000050980839,0x210000147c020e50,0x4000051905805410,0x1026320142400,0x13310c805890000,0x26321e60400000,0x38b5d90000001,0x40e0836400006070,0x420990000000002,0x11dc400c0e028040,0x41200001402020e5,0x8400000070044799]) (q [0x28095,0x5610000000a7f015,0x4400000430082161]) Z)
def p11u2d7:=d5 E 6 32 58 (N (q [0x1402,0x2201404000004600,0x405210000380a020,0xf14581c050080806,0x1000038020311e2,0x500c47a80,0x28080311aa000,0xa0709406890020,0x4040311c8001c01,0x1280807010000040,0x40311c800000a128,0x807210050104a02,0x188681c05008080,0x601000184020201c,0x8400013308080721]) (q [0x4c2c,0x22dc84000133080,0x8392100001426320,0x1404000000000089,0xb90000000004222e,0x4000000503846990,0x38020211c4400,0x5009fc05010000,0x140211cc40000a,0x200846310000281,0xc250104800000008,0x8b7310000002602,0x2dcc4000010b0084,0x7210000044a020e4,0x8400005008c80501]) Z Z Z Z Z Z)
def p11u2d8:=d5 E 5 16 49 (q [0x98,0x8385b90004cc232,0x140400000071113,0x2000000088931000,0x1004441880281c0,0x211844002020e08e,0x400000000c89a800,0x1006445400281c,0x311a23802020188,0xe0000a0100c4720a,0x200806231050384,0xa020180400202019,0x6e400130100cb720])
def p11u2d9:=d5 E 4 6 49 (q [0x26320116,0xe000000700888110,0x3806444400000,0x4032248000802019,0x104140e0100c4600])
def p11u2d10:=d5 E 3 1 40 (L 0xe0100c8800)
namespace Cp10u3d6
def R:=k9 B p10u3d6 (fun _=>none) 0 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u3d6 i n:=d4 jb ok
theorem a0:Q 0 [0x120000,0x81af8101afc894c6,0xbf20d3c145028a10]:=by decide +kernel
theorem a1:R 8 5 (p [0x4a29003,0x5f04146be082802d,0x8e08d38d3a408300])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d6 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (s a0) (s a1))
end Cp10u3d6
namespace Cp10u3d5
def R:=k9 B p10u3d5 p10u3d6 13 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u3d5 i n:=d4 Cp10u3d6.safe ok
theorem a0:Q 0 [0x136ba0,0x412978082a029655,0x36be496e56972c92,0x4bde0104a5c020a8,0x927fa04129780829,0x2cae49fe92dce592,0x5b4492052492e411,0x6040b08205802270,0xce77ebbe9fe8ae1b]:=by decide +kernel
theorem a1:Q 8 [0x905d2,0xdb6f1aada400ea02,0xa83f8c10803ab68,0x20f8c0280281e40,0x9a3d003e536f1a0,0x8aed1f336d74ff86,0x70d811368f3bf6d7,0x4ff4570d80120814,0x924125150a29c804,0x1482e8104a5e020a]:=by decide +kernel
theorem a2:Q 16 [0x69119b1,0x176174d300bc4423,0x11d4545115148816,0xa05828f18201e0c,0x5314100a00c0761,0xe34014851572bc69,0x29102c50403c5140,0xa2e4b61450403d03,0xc8a0820880820e51,0x5074a02a42e7f1c]:=by decide +kernel
theorem a3:Q 24 [0x691,0x1828ba49320bc442,0x3054622914400002,0xc0000245267000bc,0x297101720b05000,0x4ce2a04c0278900,0xf801100017800b00,0x4e00017028112492,0x4a489248591442a8,0x8917405a245448c0,0x5c104ce52e080f8]:=by decide +kernel
theorem a4:Q 32 [0x1200,0x12000dc00002000,0x3700900089209200,0x50211026719133c,0x22f05ce000001100,0x440008000b4816e,0x5e05e04264905000,0x4ce288282d420f8,0x94463978a41e82e3,0x4170413394b8208]:=by decide +kernel
theorem a5:Q 40 [0x344815103b45a2d1,0x644133c000000000,0x21501b81013386,0xc00110000284924a,0x312492b00fc1892,0xca29b54493904120,0x3f41200212008a9d,0x1fa79879829a037]:=by decide +kernel
theorem a6:Q 48 [0x3220,0x99e02b8009e0469f,0x48105209027820af,0x194b82013da7d231,0x2208a9155146228c,0x44209023a0900414,0x900a2a4db408e8,0xe61e6021e72c18a6]:=by decide +kernel
theorem a7:Q 56 [0x1004800bde,0x841529cc092f7a02,0x20702fc40820a267,0x40c40a101e60f388,0x44009878a415448,0x1417939841f05140,0xa282db0417c99c0b,0xc13370451c10d831,0x45a4492492164492,0x514494511334448b,0x282d25ca49449248,0x1f1c0816902ba500]:=by decide +kernel
theorem a8:Q 64 [0x9a,0xaa0105201085282,0x894e521451624899,0xd0a08a2c17414540,0x5162fd2832f3970a,0x7e14c50379cb1103,0x9e3e204126740830,0x12da42420f828a28,0x263e0bc7933acc13,0x370451c10de91449,0x248591249451246c,0x2dce616d4d144811,0x4144cf817f0a811c,0x1cb45b21721858bf]:=by decide +kernel
theorem a9:Q 72 [0x104819d0,0x4905129283cf0213,0x3820f0104865d033,0x859802f01bf186c1,0x7aa7f0dacc09e66,0x1b0da0101970da0d,0x6603f3399e20f4a3,0x7c36b30179986c36,0x8869129129cc17,0x549020c9cc005000,0x2900004a8012020,0xbde2820838c9cb9c,0x65f18fe6de89821b]:=by decide +kernel
theorem a10:R 80 6 (p [0x241e08208,0x18c9c99c19f3c7e0,0x5fc28e086e13c376,0x9f30f5b84f0d917c,0x150145062608a3f8,0xc3608a38228e086c,0x122f45f84f0dacc1,0x5e661b22f08be1b0,0xdacc13d15c36006c,0x6bc3766ed3e8ae1b])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d5 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10)))))
end Cp10u3d5
namespace Cp10u3d4
def R:=k9 B p10u3d4 p10u3d5 86 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u3d4 i n:=d4 Cp10u3d5.safe ok
theorem a0:Q 0 [0x12412,0x86411292495492b,0x815250994803d041,0x120000007aa6aa6a,0xb235715615615446,0xebc6134d11b0cdc6,0x166c8cdc4d6192de,0x7e46c36180082082,0x81137e59eabb5aa3,0x96fb2d2fd1000440,0x45098965fd3fb757,0xeddcfb6a3ed747b6,0x3fedf401d080f38f,0x99b03c1396f86eb6,0x20820a054df9c7,0xd6e6704e5bf33998,0x20664003e006a72c,0x304603eb671e8b03,0xa304e8a4ba333466,0x600e0000228220ea,0x5a7dcbedaafb6676,0xeabdae8f6b4fda1b]:=by decide +kernel
theorem a1:Q 8 [0x1,0x1b51880c0dab0b43,0x36c00b409cb03ad9,0xb558dd688f4592b6,0x402fc8a8f2391caa,0x20bcaa391d0a3ad7,0x47b6d05da4a39145,0x185135105a26a8e1,0x68a8d144d451d512,0x5145134d44d45195,0x1641072516c0e2df,0x40a079db0a0ead65,0x450525e6d4505d78,0x507560a01f4084a2,0x602a906007cc0a5,0x16c096fa02748a44,0xd45101748a381595,0x409b36a813510528,0x9188a75186c041c0,0xed23595c8a8d03ce,0x4647b029448a4565,0x96c945a64ce8ac04,0x1027470381da83ce,0x70381ca3079c0e0,0x708edda826da2301,0xedb5caec23079e76,0x11ed76a03f91017c,0x8e472a8eb95475ba,0x1475ae8f6dbadbca,0x39145185135151a8,0xd135147545545151,0xa269a8e28a8d151e,0x30b4754904a1a822,0x40212492a11292b8,0x1813210097214480]:=by decide +kernel
theorem a2:Q 16 [0x47c8a8f2391caa25,0xbcaa391d0a3ada8f,0xb6d2ddb2a3914546,0x8c289a896d135470,0xb451451351d51351,0x45134d4513512da3,0xa820e052881ce1e8,0x140f20ed8505d6b2,0xa2835cf36a282ebc,0x283ab0501fa48148,0x78096d0314981052,0x8b02e1e96691489a,0x8a206eb22b2a8136,0x6d5026e05244d88e,0x2918a4041da46b2b,0x9151a079c0ec0a51,0x2291596496566d56,0x8a403fc881be4723,0x95475caa3add0a3a,0xd91fb6dd6de51c8c,0x289a8a28a26a8c96,0x8eaa33ef44d45468,0xa269a8a26a3aa3aa,0x28e4a2165aad42c4,0x5191a510a8bb114a,0x2162489b11c56c2c,0x9454e8b25162bb16,0xfa1b6cba736080bc,0x2510210208459d81,0x58d59588e281e414,0x6460e00a51229159,0x640a4a20664ce8ac]:=by decide +kernel
theorem a3:Q 24 [0x819900af801a9c,0x627001189a47983,0xa2c0e881ba202e8d,0x6d10d82f82b84422,0x22ca2022ca2034f,0xb4fdb1af6cced91f,0xb5d1ed69fb436004,0x9048252a59249204,0xf412552868514342,0x25250d1b00001400,0x52000582280004a,0x268b3d027a99a487,0x56b0437b243a176d,0x974e6c2a0474944a,0xa2e4a2145150a85,0x145d5828a07942cb,0x12da16504545214,0xd8096d2429b162a2,0x9051703ab595c8a8,0xd0b2820ec9448a45,0x64a24a28a4041151,0xd5e07658d59588e2,0x81e7038505289148,0xacb24b2b36a818a4]:=by decide +kernel
theorem a4:Q 32 [0x2978041053,0x7d020bdcb3c1fd2f,0xc11c0bd57ea97a20,0x221108b288089203,0x2fc7fdb54f6a5fdb,0x51f6ba3db1ff6fa0,0xa28a4177800400b,0x150a2a6f8a283130,0x525c138fe9ccc1ae,0x70525c10d8002516,0x43235b596572c819,0xd03b83928b691e4b,0x27cdaada47b611e,0x4cec0dfa2b810b0a,0x28069c2820be0804,0x10356f56e6733ce1,0xf8b7f1c7e0de00ae,0x80fadccd81dc3c,0xb7eb61b42261b0d8,0x6d6604f5b0d805f0,0x820a6fa042899c7,0x833ccc0fc07eb61b]:=by decide +kernel
theorem a5:Q 40 [0x2e572955ce91,0xa562b8c2d2a92bca,0x51449248a892ca2b,0xac5133132084b821,0x1e8e0703b5079c0e,0x51838107911e0703,0x8476ed6d34470bb4,0x4603db6b95d847b0,0x8f6b846ab0c1051d,0x81c0abb5079c0da0,0xe0708c1da83ce070,0x289b8a22301ec76d,0x72bb08f63847b1c2,0x3558724920a08a0b,0x82cb09924160ba8c,0xd57059613ac82a17,0x8378b059613a0b05,0x96122ecac7450582,0xc00000800a3e0004,0x8400000030000cb4,0xc85028208040ca3f,0x947d14cfd32f8b7f,0x377e2e701568540f,0xe821e25123915114,0x4217ada052f55aad,0x2fd2fd21cb7cb3fd]:=by decide +kernel
theorem a6:Q 48 [0x2405060a0a5524,0x904c8a9590d15520,0x382be21d30427e0,0x298a0805006028d4,0x8d4924ac52544a49,0x256a92a25248d361,0x7149713da251aa29,0x2a2623532ac953a8,0x80746d2151198208,0x41c15eb2a282029,0xf04be1414c1c2683,0xc2e1724125524ac,0x12414e11292a92a,0x92a925674e04ca01,0x24944a72805cae51,0x2698d2a955ccc52b,0x39c616b94aa44f29,0x28a2492454496539,0x9628a98990a708da,0x8c42d646055b85a1,0x9b6005ab4dcb03ad,0x9b5569bad11e8b5b,0x2d4eae794954a29a,0xa492a81097512552,0xa9552f262f351427,0xe6a817c963a40a9c,0x82e28a98a9492bca,0x514d524955ca411e,0xa249146c3714aae6,0x6a8d98ae6289d89d]:=by decide +kernel
theorem a7:Q 56 [0x84c2602,0xe02f133514670162,0xea33bdc964905829,0x6e0ba8ce48cbf058,0x2c160b0582c160ba,0x8a21e08b6a3197c5,0xb4042d241140085a,0x2d56da1ee0da2e20,0x1a6d17140cb68b88,0x20f91c893b5476a,0x8e443ff23ad26d26,0xd0f7b51c8e09a34a,0x20b44668a28a28a2,0x3344168a8c677b46,0x5471451c4d45151a,0x20160b0001481467,0x2c00df00200160,0x160b2c71480ef148,0x2416635cc0e70002,0x50009418e28cc514,0x5045045175198a2d,0xa282282283c8a0b1,0x9d8c114117104507,0x9141633bd822e20a,0x217e0f2880c67638,0xb80b80b80bcecd4,0x519c05c920b0519c,0x17519c81af0582c1,0x60b15160b151700d,0xf00002900b02d0d7,0x2c06020030052,0x16000d00006ad0b,0x71480182cf6b9b5d,0x78867863e47220bd,0xaa3b5472217f91d6,0x82ed05da16f6a391,0xb4268d2882d119a2,0x8a2a345144668a8c,0x167b44668a8d1c4d]:=by decide +kernel
theorem a8:Q 64 [0x405c05c05c058a,0xecd45058cef70162,0xca3380b9ac90582c,0x1659ac88c160b058,0x2c24582c545c24f6,0xa22c4a5e04b50b59,0x5a28a65b88b406,0x102c185aadb6f7c,0x5b61a8596d868241,0x2000090044092706,0x90482402c02e16d,0x4a0024911f002000,0x800974c3bc42dc8,0x1382c160b0905c85,0xb9051459282c5849,0x6f072030582c1451,0x64a2c0467052d820,0x1248058813401,0x2012488f80493830,0x12001200400480a5,0x2a443c37c4813910,0x910910480a08a5b1,0x54950b2a92db00a2,0x82282339012dc144,0x3c0405145d583d30,0x60ba806982ea8196,0xa22e004208841c0,0x146628a282282282,0x2ea33145b4504506,0x9141608a08a08a0b,0x69141608a08a0b0,0x6914060a21fe08cc,0x1a69046608cc677b]:=by decide +kernel
theorem a9:Q 72 [0x9b80,0x2c1208a0000,0x901a000001609040,0x1609019eed0180,0xd02a50427caed249,0x2094a92952952914,0x942240484bd00028,0x1043a605198a28a0,0x8a08ba820b165046,0x628a2da2822820b1,0x4904504504662820,0xb141608a08b8820b,0x161045046633bd82,0x8ccb60d29129242,0x8ce494b6a548d514,0x494a94914a90aa29,0x221754923528a420,0x249097a52a000414,0x904054049c20480,0x24094a5b42891a9,0x249250592c089452,0xa298844848044a5,0x2a4954a481320409,0x2524926a2a165404,0x12740405c9ac9351,0x7a62a8aa165527dc,0x100a0b080812907]:=by decide +kernel
theorem a10:Q 80 [0x29140048000,0xc80480030000ca8,0x2c00900206d249,0x244a80c951292495,0x3455d452544aa925,0x53c192a252ca4a8,0x999124ec5328d48d,0x4922513144ca4922,0x5136a89244a24d8a,0x62a944a26286a8ca,0x261b8c4e80000021,0x40010a0014a14714,0x42079553bd5157,0x12f11f55e6cbcc2b,0xfd49288049044a4a,0x1492a948a4a11204,0x1002000000b0001,0x10028e93bd0a7a57,0x74f3159e0a684fc0,0x80028e002c0093b,0xd3cd3cc16f879829,0xa13704920024010b,0x681200026e100482,0x49318241201604fd,0x4aa50008008482d2]:=by decide +kernel
theorem a11:Q 88 [0x4c64,0xd66b20b0592496c1,0x60bace6446622ea5,0xb1758aea2c162a2e,0xb15162a2eb0d1711,0x75d45bd222cb5116,0x9225b8102d04da28,0x265b8e990b36d6eb,0x45b61b85d6d86dbb,0x58000240,0x18148048b000059,0xc0000010a84fc01d,0x30d8146628a28228,0x22822ea096c5058a,0x2da28228228328a4,0x82282282283c8a48,0x22822e20ca280c11,0x982096c1a4024000,0x2c1628ce005802b,0xe004000580002d40,0x40050505898c92,0x4b0162c14b7058ac,0x90984db0582c80b8,0xb160b0582930062,0x96cb628ce1b29ec5,0x82c345c713d8a001,0x5f000645a000059c,0x58000000010284,0xdc00051e86c00480,0x9001605a8015,0xf000000001285928]:=by decide +kernel
theorem a12:Q 96 [0x822ee8e072a,0xf381c0e0703846a,0x3ca3079c0e0708c1,0xe708edb44603dae5,0x76d847b5caec2398,0xc924d458282e4a2e,0x32492d8282e122c9,0x8c160a0b848b0598,0xc575179868b4c345,0x82e25b141731926b,0x20b0582cb39924b6,0xb05961320b3114b,0x722ba8b0582eb091,0x60aac34594505a35,0x24aa4895cc525492,0x48944daa24912955,0x623662a94aa2628a,0x328d92cb1228836b,0xb7c02de08c3d1645,0x26a2c17140416f88,0x4264d649a8bd3154,0x560baa8a80249128,0x945244924a16e42d,0xa2512894928a244a,0x25128985b80b92a2,0x6548591486c448b8,0x8b0984c05c05e266,0xa2ea3317519cd648,0x2c160bac91182c16,0xb0582c160b05d45]:=by decide +kernel
theorem a13:Q 104 [0x6da0008ad4a32f8,0x166b6d526cdb0db0,0xc28766d40466c0,0xe11e166d72187b45,0x9b6db0ba2b85d70b,0xaed85a0013622876,0x6d40c2cc0c172451,0x1459b6176171c2e8,0xae175c2ebb493180,0xb90582d322a0b924,0x18782c1759cc88c1,0x71198b05868bac54,0x5868baa22fe2e22e,0xa8d48de572954a28,0x92bc97fae524ad51,0x235585ae5134465f,0xeb986e30b49146c3,0x718a2762751a92a9,0x546f2945124955ca,0x56a891a6c2d1a922,0x8d8aca955ccc52b1,0x5c616958a2662660,0x9058a09318016029,0x3c02416290582c82,0xeaa72a2505de408d,0xa8a40606db6d5840,0xca04da19b72c0cd8,0xacaeb75a23d168ad]:=by decide +kernel
theorem a14:Q 112 [0x202e02e02e02,0xf3b3517519dec5d4,0x6735920b0582eb35,0x91182c160b058a8b,0x58a8ba6326b3590,0x582c924b60b05d67,0x3897fc88cc45c467,0x15d4582c345d62b8,0xc2c5868baa223c4b,0xfd72b94a9a955ce9,0x1a5662b9492a954a,0x298a4921af512594,0x5758a2662646fc6d,0xd1165a35e2d01896,0xe06d11816801da28,0xa65b8db680c596ed,0x6eb6d19f16d86e17,0x5b61a00006a2900b,0x11c000181480580,0x8800302900b00068,0x1801a851758018,0x182cf68bad4634f,0x918e7c8e455caa39,0x5475b8268eb55b79,0xb467ed47228a2237,0x5a2eb44d4546a347,0x545547145145468e,0x28a8d561a38a2a30,0x4800088018f14,0x54db432e9068e61e,0x62d739600140031e,0x120020c4db468e8,0xe61e60b7c1678bcb]:=by decide +kernel
theorem a15:Q 120 [0x1249a82e4160b4c1,0x71e649077e0b05d6,0x7322331171198b88,0xcc582c345d62a2c3,0x45c62a2e22eb3193,0x1d6482c164571924,0xb60b05d67322305c,0x4670dc4582c345d6,0x2a2c345d5151e4b6,0x1450479d03c8a082,0x880820e6de3471b,0xf0dfcaff8b7f1c7e,0xde5106da938db8e,0xfabf96f8eb86c138,0xf0475d1c0e076a0f,0x381ca3070381e447,0x846a3c0e0708edb7,0x18473c1e6d1180f6,0xdae57611ed75d847,0x847a97fed41051d8,0x1c0abb5079c0da0e,0x708c1da83ce0703,0x9137145470a22301,0xe376d72bb08f638e,0xc708f08f125ed649,0x26a2c1714041bf88,0x405c9ac93517a62a,0x8ac1755071c0120a,0xb512834f2482c14,0x670519c5602e02e4,0x1b782c16405c058b,0x4cc4519c05c57516,0xb0d160b0d1518e7]:=by decide +kernel
theorem a16:Q 128 [0x5828160a3c608f3,0x8300c78a08050060,0x39b7881ddbc59f1c,0xf1c7e40a14540883,0x4d3e3474457f1cf1,0x6fe38fc5ce028017,0x20058892901a3c51,0x2924147fd2264164,0x175905c545541714,0x91521b26324bac90,0x582c8a82e492d82c,0x1759cc88c1752d8b,0xac365160b151758a,0x8b0d175868b88bae,0xbb0f1a00b6cd1c49,0xc5bce65be71fe9c7,0x846d46216b2302ad,0xb6dc2d0cdb2dc502,0x72c0eb65b8acaeb4,0x47a2d25b6c362428,0xab95e34948816282,0x3ce28a051416d823,0xee0a0fa61de0abf8,0x292e086e40582e40,0x5c82c16982ebcc90,0x1731a3c160baf326,0x82ebc8a3df39160b,0x15175d59f7c5458a,0xe11c545d752ff175]:=by decide +kernel
theorem a17:Q 136 [0xc0a585,0x14121f40f2282082,0x82b2b3ebe759acf,0x2bfe70fc71f83794,0x4959e43d66b357f7,0xf2170d8271e090b,0xa381c0ed41e70394,0x60e0703c88f08d47,0x81c23b6dc6120f07,0x9c0ec23da88cfbf2,0xb847b6baedb5da82,0xa3b0381576a0f38,0x1b41c0e1183b5079,0xc0e44dc5151c381d,0x8d1192f6a233efc6,0xe11ed8e3b1bb5daa,0x490292494a08b02a,0x52525902f0b3e1f3,0xc3e78730521d06e0,0x92450498c00b0243,0xe012290582c82eaa,0x73058a2ce4859f01,0x7249a0b0509c5604,0xe02e04e02f28c111,0x8b4c6604e609c160,0xa13868a13d595fc1,0x4270d17611e118b8,0x8a13408141892c89,0x38b22c90bf0fb8a,0x865c18b2d225a6d5,0x2645c84c6c155b1f]:=by decide +kernel
theorem a18:Q 144 [0x514514,0x1041a4504504b62c,0xa28a08a0eae4690e,0x2822825b165d5828,0x5e44e08a08a096c5,0x941c0eda8a682083,0xcd2096c12dc920a2,0x8b05920a28b05f19,0xf8b0b62c1412d8a,0x8a2ead13f5690eb,0x34e739bcf5659faf,0xb90a85041056567d,0x66e8acf1cf4cbe6e,0xfc5ce28bab172208,0xb012da1650451451,0x98a2c48514146025,0xb514aa4901175628,0xa8820cdaa1650410,0x416ef04589020e06,0x295404b6a493617c,0x68544f70739acce6,0x90e59fe9678a8da8,0xc42dbab1702adb6d,0xb41d5db2dc50b282,0xedad96e2b2bb5b2,0xdc569244851572bc,0x69452c428243e28a,0x28302e09138271fd,0x35982afe0d73821b]:=by decide +kernel
theorem a19:Q 152 [0x14502c8921412371,0x6442a490bd0b012d,0xa1651645a4428a84,0x16582cb63f245244,0xf1891405482cab,0x8a46e2acddbc4bc5,0xf7223c6802b9fefa,0xb316f4bff7d00000,0x160000b00010001,0x6a117a165e4f7f9e,0x5d29ce2ce23f4fbe,0xfa1100002c47be93,0x3c2cc0af84cf099e,0x8973800002800004,0x80190000c0001600,0xd40012000901000,0x902400000a117c3d,0xf9cb88389cf0a628,0x9fce5c1408a11788,0x4a9053df17962a73,0x8a53044dc5e58bcb]:=by decide +kernel
theorem a20:Q 160 [0x1224,0x4ffcf7d59db75b89,0x86c3784191440011,0x893079ffdb4df6ab,0x3dadbb55bed56f44,0x368025de00028241,0x801041041d13d3de,0xece83c71f9078e3c,0x10d80306573f73f7,0x90f527ad9fb86d40,0x8040908120101249,0x20644e1ffc3f7859,0xf0b3f167a0dc2cf8,0xb924d058284e2b0,0x270171d80bca3044,0x62d302726560bac1,0x4270dd058a84cbfc,0x509c372aae11e118,0xb88a134226830d86,0xd662ee1badc0cae8,0x3419c7a0c3671e1b]:=by decide +kernel
theorem a21:Q 168 [0x4504995c371,0x35676dc07c4c360a,0x4b44cffc36b3187a,0xd86c3790008401c8,0x219189c239ffa21b,0x456688bfa21b4596,0x9681008521024020,0x24129139138d4f20,0x5e11fe89a0dc48c5,0x2515002064400b1a,0x5a0ca1211fc4a2,0x92a4924ca52423f8,0xb81380b8ec673b3,0x11698cc92604582e,0x321932b05d60b8c3,0x74162b8c2c5c61b9,0x5545c748c5c45c43,0x2000032e80952c80,0x1480800000c088,0x320088d0cb223219,0xccb2284404400224,0xc1ec8f6d37da89f6,0xea3da9af6a6ba2cb]:=by decide +kernel
theorem a22:Q 176 [0x42,0x288246292c5212bc,0x51452582e2924a0b,0x8a4b690d92549205,0x2492e4116040b082,0x58108fe167c2578,0x49f0e60dad06c93d,0x975975975919eaeb,0x2030180c07080dd7,0x5d74f69333735d74,0xf67b85479b1980f3,0x72482822c9058372,0x47166a2cd0582c17,0x6ba0a28cd35e55cf,0x7c6689edb4ef19da,0x7ebe8b06e85889a3,0xae7ae7a27b6d56db,0xf72020c820822cb8,0x4764747d44e68f03,0xa3ea2cb052a20dc0,0x504a00e2470410,0x41d13d132ef3dfd0,0x2f9b7a26086d1041,0x7123aca8236474d,0xb4c89ffb539efa2a,0xce8b6d1ada313c1b]:=by decide +kernel
theorem a23:Q 184 [0x880013b8049378,0x404bf11efa0d85,0x980df13301b0d86c,0x4806cf7cfdd661a,0xf330d86c00000120,0x2200942040925,0x236694f7e5307965,0x3e50cf343613998c,0x97c10478d37c99c,0x23df4186d6618f33,0x9986f248ac6e9965,0xa5d964589ed30746,0x53d10bf46668ccd1,0xd92fa4422915518,0x8a4554514886ec9e,0xd307b567685bdb33,0xb437686c00905924,0x904945429c804191,0x387ff0370f9e12be,0x4f41b0200001480,0x90120024d4e8fdd,0x6c1f3824f13341b]:=by decide +kernel
theorem a24:Q 192 [0xc,0x88f1a29700947b53,0x86d6637f330d8091,0x4380d9fb86d6636f,0x330d86c104001b0d,0x9fb86d6635f5b0d8,0x51e082082ef4df0,0x1a9d061b0dacc69e,0x673305101143e820,0xc861894581c379ce,0x8b03a329e8c73a33,0x3466651e50e11411,0x604594522116436,0xd0f6983da1bb5676,0x8cfdad3f686c0001,0x20000133c6013b80,0x826fa3df44fe9061,0x6603bc4cfa61b089,0x4928000122478d13,0x7a4822678d4f0371,0x7167039e673341b]:=by decide +kernel
theorem a25:Q 200 [0x4020002a74124,0x129c805d3e44e20e,0x6e2ce0f783bd6d0,0x6d1de0a28a092382,0x55fe32770487c11e,0x704a7c0032d8a9f0,0xdb6d9644ffc361b4,0x6f9d134746b689ff,0xe0d82921133f70da,0xcc77d81c361bc0e1,0x8514504a7f004028,0x1052d13c7fe1b0de,0x38fc71f8e3f06f24,0x144cfdc361b2171d,0x7ad86c0000022000,0x1000901001d52a0,0x5ad2c4e53079483e,0x51cf01d6cd0d8148,0xb04bb,0xc02970026a741b48,0x341b4b3438f339ff]:=by decide +kernel
theorem a26:Q 208 [0x1008,0x1d3d049054a090,0x8a5f1b71073d8738,0x3fe10eab5e802ba7,0x9a3fbeb839a3aacd,0x1fdda177c6d9a3fb,0xe9679c7967fa0120,0x42ef018,0x3c00973d7a906bd4,0x7353ee97f2df85f1,0xa60f58f5cff7d398,0x93a5ffbe80b1e082,0x82ef4df5cf41fbe,0x9ce41d9697eb1e88,0x41146045941125fb,0xdb3ed397b7db4e76,0xdefdb1ff6fa10071,0x57a0083e300a00a0,0x7900689e9ef42f27,0xfc44f87df24b821b]:=by decide +kernel
theorem a27:R 216 5 (p [0x924141160,0xb2417c655e2cd459,0xa0b0582ed7414160,0xb19a6b91bf2c6690,0xe40e2ae332cfd7d0,0x200219277f099e2,0xcdc1a3851f0eff8b,0x9c10502364668322,0xeff69efa2ace8cd3,0xa2a3e8973e2e7492,0x4a0b1249416732a5,0xbbca7e02d02a206,0x95ada7ea59fefba9,0x679c7bcf5f761450,0x8492c5cf9dfd14c,0xfcddf8e3f377e2e7])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d4 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27))))))
end Cp10u3d4
namespace Cp10u3d3
def R:=k9 B p10u3d3 p10u3d4 221 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u3d3 i n:=d4 Cp10u3d4.safe ok
theorem a0:Q 0 [0x148a412e9,0x8c3219148a590ca3,0x45219009a4000200,0x2200c00a504a8,0x36b66a69e13e39a9,0x6f352fe69c5d2dfe,0xc46d45093021696d,0xa0278859442703b5,0xb9654677216a0ab4,0x878ece0e3b47b8ee,0xd63b45f8ece2e3bf,0x476ab017e454791c,0x8e47328cb994700d,0x1c8eb404f6db2da4,0xa28a28a8d145d01a,0x32a2ea8d868a289a,0x8a2aa24a28ba8aa8,0xbaab487aace0f3bb,0x5ced2ff3b467ced9,0x73b47b8a69019000,0xa500032000452190,0xc86402e937f86402,0xe9b1a54575800170,0x5282e42b5b54f8e,0xad6e6733558bea9c,0x5e661b0033480052,0x8001914800007c00,0x8803c06452190ea5,0x43a03a823442c47a,0xd9f1e199c2a3f858,0xbf09c5e661b148a4,0x3229ca3148640669,0x4000004401800,0xca09506d6cd4d3c2,0x7c736666a29cd38b,0xccc3608201f47038,0x1c0e541a70381c08,0x34ab81b400e0e541,0x77611ed95cce11ec,0xae66b69a7159f1e6,0x73315b83c5671715,0x86c575b00be4401f,0x91c8e47328ab99b7,0xd1c8eb400f6daa,0xdb4a28a2e80d1454,0x689a8a2aa2ca2a34,0x5d45551c2d176b69,0xa7ad9f1e77339db8,0xde768cf9dcce7733]:=by decide +kernel
theorem a1:Q 8 [0x3f361361361,0x3bb9aa334269b358,0x709a4334866e8c57,0x5309a6c866386186,0x1359ac06e1384270,0x385c70c2a384264b,0x85766b3a3a8d2693,0x86171a4d46934980,0x4800328000900404,0x8240048090003280,0x8212a4be5513ca9,0x2f955df2a5fcd833,0xb2ca601203202000,0x640008a400016090,0x85000a500104154a,0xbaab27552ae6a41d,0x56e7aa7175739c7e,0x493222c42ca21324,0x40245041015562a6,0x9c53838b6b152ff6,0x9c5c5f4555c911d3,0x442ca21208310081,0x410432af243f1c1e,0xde5e45fe38bef72a,0xc000320064000000,0x1203203203200640,0xcac000bc0002012,0x6fba383a55a47bab,0x5a4bfa38bb2fd000,0x2490006500482400,0x80120924c60904,0x8058754a09000754,0xa00411a25743ca70,0x795adf2f2e54bfc2,0x71765fa090486413,0x946090c80c800040,0x440003280082,0x6aacd487c270735,0x5de6a5fcd38bb2fd]:=by decide +kernel
theorem a2:Q 16 [0x1be8da0d74419,0xf6ced1063da8db0a,0x26da1344db511dea,0xd1d5da2b46a76a23,0xb45f8ec863b398ec,0x876a36cee46a17b6,0x19d9aed9dcec17f6,0xc3ab81da23b4476a,0x8d476c22b35db0ce,0xcd7684e772bb6115,0x9aed51daa3b61b61,0x9d9aed09cee576c3,0x6a8edb4276c3684e,0xd0982de460af053a,0x8e46a325c8e16a3c,0xdc8e16a3918aea6a,0x3a98ad68f53d98ad,0x6753d9a8e462b453,0xcecd73b04fd4cd6a,0x311a8c96a3359ddd,0x17ea3cd9ddd54ea3,0x35a8ceeea351e6d4,0x64b51e6d479bd910,0xe407a510a88cc14,0x40c89c5d65951622,0x8a20e91845d0754d,0x22683919f11c41d5,0x31511983a46011f8,0xde9442865838251,0x68832b011e6d5064,0x59ae4ce803f162bb,0x2391454791407a46,0x1489b2d09acaa368,0x25f691a28e192885,0xc05aad42c08a2087,0x4a215119a2884a24,0x620ea44d88e283a2,0xc3514ea30d161bb0,0xeed4722ee8da391c,0x72a88cf08d1c8e45,0xdcca33bcaa233daa,0x391698ec0fe2b02b,0xa23b471d08ee86d3,0x29ea9a22b45a68a2,0x8e289a88ad145a2e,0xa22b47176f689aef,0xf2aaa233445688c,0xf14da233c49608f4,0x6d507a280fb67688,0x21ed46d85136d09a,0x26da88ed9459b456,0x8d4ed44767171d90,0xc7607f1d90ed46d5,0x1da03b676ef0ed86,0x766bb6773b03bdb0,0xb2bbb5470daa3b44,0x76c22b35db0cecd7,0x684e772bb61159ae,0xd51ceceef6a8ed86,0xd86d09db0db6a8ed,0x9db3b85c76cec26,0x6bb42606f91819c0,0xbea391a8c972385a,0x8f372385a8e462ba,0x9a8e462b38bd4f66,0x2b02bd4f662b91a8,0xc462b453cecd73b0,0x27d4cd73b3bbb8d4,0x64b5192d479b5192,0xd46a33bba8e56a33,0xbb92cf3ea33bbcac,0x6ea3cd811cd84d8,0x4d84f66c2d46684d,0x1ee6c2690cd219ec,0xd318aea61321ece1,0x8615dc26b09c2137,0x1c2e384966b42bc2,0xbb51c21385466bcd,0x84cd64b09a8d2693]:=by decide +kernel
theorem a3:Q 24 [0x1051d81c0e,0x641a702cda0e0703,0x99069c230702880c,0x177611e67338dd99,0xce88d278479d05d7,0x5deec4715a29e773,0x315a29c568a715a2,0x9c561b083e441ff9,0x1c8e47328ab99b70,0xd1c8eb41ef6daad,0xb4a28a20345d4515,0x1a2ea28aa8b28a2e,0xa8d268aaa385a2ea,0x2ebacb89a31d06f3,0xb99cec13f3b027ce,0xeb73b0d800000024,0x2402400c8019,0x2200008009568e0,0xe9569569969d6e8e,0x2f3d000000009001,0xc80480c8019c,0x800039c0a404023,0x97a383a077ae5a45,0xfab5a023ef41cecb,0xacbacbacc8d901b2,0x36406c88dd6ebae,0xa4dd51a4dd7526eb,0xe46ec8d270bb5c4,0xd18e73f35cccd68b,0xf35daceee1b1757a,0xb145703820b7bc1e,0x459412d8b28228a2,0x82283ab91a2fc594,0x1d58b2eace9e08ba,0xb14662d0c1918353,0x7991c2c52deaddf,0xe096e4682714b7ab,0x3c3832314b7ab413,0x820df05b83c8aeb7,0x4b6296c11415722,0xff6a2ea0e04b60f2,0x96c12d8bab17568,0xa8f033c1e6467371,0x6519a6c12d88cdee,0x2cbab3a782231756,0x2b81c51466330703,0xc8b2825b16504514,0x50450517e2ca09cc,0x59411414418e0f22,0x9a096c5341141351,0x351c453414412d83,0xc825b04b60eac1d5,0xa2ebc0cfcac8c960,0xf32385ed5479b079,0xd59d3f08c19182de,0xf051da4723ca83ce,0xd41e70381c0e45f8,0x3ce5983ce072323c,0x6a26a38826e072b8,0xddae376dae576bb5]:=by decide +kernel
theorem a4:Q 32 [0x28f11b51025bacc0,0xda340282c5aedb68,0x4de607619916bb6e,0xc0016bb680ab558e,0xd563b47b8ed1ee3b,0x45f8ece2e3b558ef,0xd88da8a12606d1a5,0xa2eb6a165109c0ed,0xad59519dc85a8005,0x36d8efd1dfa3bf47,0x6731d81fc76ab1df,0xa13fc8a8f2391c8e,0x65197328e01a391d,0x684dedb65b494514,0x5151a20345d46545,0xd51b0d1451751455,0x4494517515517517,0x5d659cbd09e7079d,0xa3de760bf9d81de7,0x6ab9dfa08381010c,0xe08f804034ed850,0x7578505d63322821,0x2f5951417582020e,0x1010001073a0791,0xa278f8f824f3399e,0x5be037e041010c0,0x845c043c22117514,0x41fe3039119900ba,0xb2a0175101001175,0x2268b6268c739fdb,0x33b547f682bed033,0x820e076918cce454,0x601a76040411088c,0x30c0200665654233,0x34534f69cfd199a2,0xa7440be0847c108,0xba381c0e641a7039,0x460e07039460d381,0xccdae88d87683dc1,0xd84799cced99cc88,0xf7784781a69add6c,0x575b99ccc56b4715,0x9c5c575b1586c104,0x21e8e070381ca834,0xe070381ca3069c0e,0x11db9505dd847b65,0x733b08f2b99069a4,0x37131586c361b15a,0xcc5605715d6c561b]:=by decide +kernel
theorem a5:Q 40 [0x126b2,0x4c8814162122c931,0x9001422042400212,0xaab15562aac557,0x78a8bfb4e2e2aac5,0xf419ac88e8050580,0x69d01042ae0c0300,0x40069000069032af,0x2af2aede5e45fe38,0xbe55ef6493222c42,0xca2132440508a082,0xbe8a5317d17d1,0x4e76bcc5558bec91,0x1d05050b2884820c,0x4300504100314f14,0xf7b6fb967a37957b,0xdd828e26db61d35a,0x9f801008e5e707,0xa7a3dd1ee0df047,0xc980424820926b20,0xa881416212859442,0x51023a8594008011,0xd40d029cbc53838a,0xd6f17962835ed507,0xc9a6175199c8a8c4,0x2760104422300800,0x800822cb4521f69c,0x1d1577a20cf4501e,0x8311d76041d8674,0x6652268069d01010,0x442230c010100332,0xb2a114b7a29a7b4e,0x7e8a5bd1063a2087]:=by decide +kernel
theorem a6:Q 48 [0x1835f,0x8776a3917746d1c8,0xe39544678468e472,0x2ee672a2b4467b54,0x722d31d865c56177,0x44768e23b84564b1,0xdd0da653d5344568,0xb4d1451c5135115a,0x28b45d44568e2ede,0xd1345773446688ad,0x119e29b44566a4c3,0x4e6c2f3363709acd,0xcfc2684cd099a43,0x319a6386e66ece13,0x432e43099b092e15,0xdcef8709ac264b81,0xc24b84e6e1395c26,0xb0992e5685784961,0x384270a4c270b8c3,0x1f0b0c385fc970bc,0xdc2f370bb9ecc970,0xb0bbecfb70b259cd,0xc2de6b95a15d12f9,0xb25e6c9679f9592c,0xf3e8944a4925059c,0xa5c926344a251289,0x44c64566732a4945,0x395ca53a612f8815,0x102b5397eb6bd4e0,0xf6be5eaeff467bc1,0xf5f45169a451581e,0x28a0e0af83c8b282,0x5b1650466a8a28b4,0x8a08a08cc46ab165,0x4662ca334d82335,0x451410a7849c1e45,0x55825b17505d62ea,0x88a0f22ca096c594,0x119c8d26e2e209a8,0x83bd1c45c51518b8,0x823319f6c119f37b,0x466330b382332da,0x6e6010905c441099,0x24b0080080080ac,0xb1544e2b03c55778,0xae0745c5f3008607,0x55c0201a4580542,0x8202002002195cf9,0x64f82be8a41f37bf,0x203e4c641410ab8b,0x994592485b14116,0x13a98c519ce64142,0x8e11f166a2cd0505,0xc160bb5d21248cd5,0x63355ac3f963345f,0x9c5ce2e333838cfd]:=by decide +kernel
theorem a7:Q 56 [0x166ff0582c160b05,0xd37b31eacb60b058,0x2c17482e937f82f0,0x7c82c160b669a4df,0xe0bc19bfd27ead34,0xd363a4dfe0bb1f25,0xb11eed9d59e1f539,0xb96c44e5b2d96f52,0xdeac665b4d9bfcb6,0x5b10b96f565bd596,0xf5674f2de0f52d88,0xcb7ab2deace9e5bc,0x1badd6eb2dc0f567,0x4f2dd2c46207d756,0x78711eec910f9249,0x2492498c9c182c06,0x217849249c1d2c16,0x4ca492492632706d,0x369cad305b4e5218,0x2cdfed3d1d8d27f2,0x9d3c87a381a63c3e,0xe1cf69cb2cb2cb2f,0x30baf12d9d3e5c1c,0xb2cb2f32d0e52d9d,0x3e5c1cb290c865b2,0x196ce9f2e0f92184,0xe076311a17c865bc,0x590f7620f19bac66,0x231988c66231038c,0xf36233c38cc3feeb,0x1987de86231988f4,0x633f588ce9f43c18,0x8dd62375d8c47bb7,0x5d8c4673775d8c46,0xeb9588d0beeb9588,0xf173b0f788f77bb0,0xf3deec77bdddef77,0x7b0ef875ec77b0e7,0xfaf477bd9faf7763,0xddd8ce8e737b1b8e,0xc674742f871d2aaa,0x46a4895cab1b8a4b,0x8a6d529235225138,0x35ea4a8946a351ab,0x956168934f6b9576,0x7310437f25c536a9,0x55869225069d50c7,0xc5250594d529544c,0x51544c6546e6a994,0xaa551a95469a4b4a,0x9b1b81346c34261b,0x74caac346a46aa92,0x252b149532924894,0x4daa4a8949128d34,0x33f149714da751a8,0x98a1a898ea361a9d]:=by decide +kernel
theorem a8:Q 64 [0x1,0x439ed767b5d9eec6,0x7b37ba6e967ba59e,0xc4ff4bc5d2d76bb7,0x1aecdeebb71aee56,0x74744bcace6ea595,0x4aa5944ce9250b72,0x4a5b79a25128952a,0x425f514951289970,0x6a59716a552ca9b5,0xca13bc2dcc64a5b4,0xda2653da2502d128,0x49f0b701690aa4a8,0x9922a891448e8172,0xe0e5c1cb8396f7ca,0xee54d8cc4dfadecb,0x69b37bca26796597,0x994b7a96d372a6e5,0x944af296e52dcbcc,0xa3394b72e38e328c,0xc47fcc2dc85b85b9,0x24171e452dc9602e,0x2e49058296e4a29,0x6e4b2994c05c7582,0x2316914b7ab37bc9,0x4b78b9011452dc94,0xb70314b725145098,0xa5b8431719282eb0,0x466296cb78b9cf36,0x3425f488684ae924,0xb952cb63cd00d128,0x9494a438a1a9944a,0x69a2510d72498d4a,0x4381c458eda692e5,0x4a3b50d4d383b86a,0x69c2d8ee861381c3,0x4b69b4d395763b11,0xba69893cd87066a6,0xe136135d7884d8ae,0x690f066e0e134864,0x34590d166e8e1c1c,0x36345a17c276309d,0xcf170c2eb8427084,0xc2613b9c24b75cae,0x1123e21395e223f0,0x9e2ebc5d78baf178,0xb4fc27ebc7d613c4,0x46e8b75e2eb4da2c,0xc613b184ec6eb42f,0x84e56ebb1a17d12e,0x13b184ce6f637584,0xdd6135dbaf36135d,0xbac266b75c0e76d3,0xf270783249249059,0xbfc165b113ca4e0c,0x92443e482c994927,0x64e0f06bcf24c64,0x88bc166ff05dee53,0xa7ca9b249a417282,0xc160b965107879e9]:=by decide +kernel
theorem a9:Q 72 [0x98c98c9,0x582c54596132496,0xc160b2c264160a33,0x9c8b28cef709160b,0x8c165848b0d16580,0x375b7fe869af7589,0xbdd6735079c5c261,0xb7098abc02400262,0x800480e840120024,0x480014a80812952,0x4f2a6be553bca267,0x94e6e2f8339a5301,0xd000009251a08005,0x2052c8a9c025931a,0x40000650a3c1000,0x2c60b2da9a92735e,0x625f10f9af374e2e,0xebcc35fe80c80000,0x1601368203a0000,0x940288949bf49,0xbf495f42574f3071,0x70f3b7d000010048,0x480480006006,0x404804804924e935,0xe9e6853e849e9e60,0xe2ebd14f9b09acd8,0x4d84d75e2134d9a7,0xb84874b84d2190d1,0x64309a6c86638618,0x5774b84272b09c3a,0x3a5c30bae109a6e1,0x5d84c270aed76eb9,0x590f360160b00014,0x88a500b0051e0040,0x2c02c166ff14814,0xb8a402d72a501041,0x4b9493f29afe5e7,0xcbcd41e7170594e5,0x1438147800014805,0x8110001603010005,0x2016820824b90030,0x59ed728072aede69,0x2721a57c86f3699c,0x5da6f36994c8627f]:=by decide +kernel
theorem a10:Q 80 [0x3,0x1f1ddaad160368ee,0xd01283b045470083,0x4c763b17b81d8a29,0x83b09823ba98ec34,0xc768583b151450ec,0x55cc1d84d11d8ac7,0x69a608ed11d82296,0xc7721445c477211d,0x8efd441a18c5f109,0x8c3f118384f175e2,0xebc5d62ffc4968bc,0x1e38309e22f745ba,0xf175f6f1d984ec61,0x3b1cee961395baf3,0x66f775e6ce6eeb09,0xbac264b75e6c264b,0x7584cd6eb9584cd6,0xeb95baf379b00b05,0x800900b058b7c000,0xba4dfe0915d7002c,0x2412059e002c128,0x580582ef60905e,0xc02c17eb1481778,0x5d26ff0482cf6b9,0x9880580580016094,0x12057eb99cca287,0x1482541417e86c02,0xc178305e0c176305,0xdee95d82ef74decd,0xfe33173ea9b058b7,0xc160b05d20ba6f60,0xbbd8cf50582c58e0,0xba417c82e905d20b,0xe416e82c6788cef7,0x48aeb1451452d8a3,0x304507562e22e348,0xa28a5b14b63b141d,0x58a5b04507914162,0xbac52d82282eb14b,0x608a0f2282c1098a,0xeb0446284cb70307,0x9d59d3c509bac5ae,0xbac50982284c1e4,0x56982eb7586c1d58,0x2ebd59e1c1a5d763,0x2cf000240b1c014,0x80586400c7768009,0x4805b4c32294034,0xc34c014805869869,0xa0090d314926300b,0x69fad10c77532189,0xfc321a687619a4df,0xe1a60b5dae477430,0x9e2c76d3f4361a62,0xbf7406e80f06edec,0x6e80cffeebaf101,0xbad3c1b4f06d369b,0x4ddf590da603b1b8,0xd12e03b180c06030,0x1c20301eeec64342,0xf84e0603dd80f764,0x309badc72b0d80c1,0x209000005210a292,0x4c6090482412094a,0x8bc8000a59153840,0x10a5c500108155,0x24ea8add54d789dc,0x45eabcd978386ffd]:=by decide +kernel
theorem a11:Q 88 [0x285,0x28554aa35244a362,0x92a751a9549244a2,0x476a4a8946a55426,0x92d130d2e04d2b21,0x994d12a98d244a8,0x611abc50c9427034,0x350a26290a2600d,0x432140388380b92c,0x9c45c09c82c160a,0x8b86c95169b9282f,0x73105fae6a0bedc,0x5c058ed2bf1162d,0x301731928ecd88b1,0x712d8a8b2da6e432,0x98e633516871162e,0x343edcc45098cfb7,0x21c6e62c161a284e,0x422c218a8b1d8d1c,0x5098a13d507adec6,0x9e13c7519ea33d46,0x7dbd6178caf5ede3,0x63d6f62b4afebdb1,0x9a17f5bde3a8ad17,0x43edecc67dbd7663,0x3c4678dcc679bc49,0x743c6e633ed8ac67,0xe33ed8cf37b0eed4,0x722ee6afa26e551c,0x88cf08d1c8e45dcc,0xa22b9da33bcaa233,0xdaa391698ec68e2b,0x19fa213caa23b1dd,0xda653d5344568b4,0xd1c5135145115a28,0xb471778689ae9ed1,0x75115a233c6e688c,0xcdbda23344572493,0x15263052da8284d0,0x11218fc51080b931,0x9262a4b2622a53e0,0xa5b50d82e2a1a020,0xb9062e2414b6813,0x14512905d522628a,0x4f649602e02e02e0,0x2e620bb1cd711838,0xa03988b8bac66f15,0x59ec5c5d7319249,0x66a2c14b71517198,0xc92592db052dc945,0x931928b05c64a2c1,0x4d988a3386ca7b17,0x1868b05c71f452dc,0x964b31960735c460,0xf02725161988b896,0xc5c5d632f8aca7b9,0x8c98cd64160b8cc4,0x5c62b01701725b05,0x82eb3980b80b1467,0x3114670162c160ba,0xc54582e30d171175,0x813901731924b311,0x60a5b86c924964a3,0xb8296e4a2e315924,0xb0261317f8b02629,0x6dd66f790c371813,0x928b0509c945c61a,0x2c30262e25b4dc84,0x2632714272117190,0x8a132de2c5c4264b]:=by decide +kernel
theorem a12:Q 96 [0x1e7e2,0x131e3e23bf09e2eb,0xc5d78bac76f88ebd,0x17ebc7d613c474e8,0xb75e2ebeda2f6613,0xb184ec73b1cf84e5,0x6eb95a17d12eeb09,0xbac266b75e6c264b,0x7584cd6eb95cec72,0xe092400090229412,0x3870802412498,0xc120900b038f52a9,0x400100153ca52b6e,0x541ca5394e60b79b,0x2ed72f2c0e1c0000,0x16090450000480,0xd000000b04a00005,0x82406bbb4462340a,0x94109f27b29b6c86,0x7cf219cda6f3699c,0x5da653a1f2d24128,0x6a08918249254225,0x2570302642012e42,0x494493c41c8dc15f,0xc39c8de023af51a9,0x2493ab915249242c,0x8806925144ea350a,0xa2361ab9868a684c,0xffe8b42784cffe13,0x67f84ddde3347bc2,0x7ff4516d80004007,0x826fc222801c4710,0x408f075288822a39,0x115a1bfa23771623,0x8828a78763b450b1,0x115145222ae6238a,0x288ad14e828a2882,0x296d186a22e288b8,0xa2894d104671b701,0x72545b6e620b4dfc,0x982fd73105a7fe0,0x2e02c5a1c098b4c0,0x5c964b319ac837f8,0x2c14270873192da6,0xc098b896c509bad3,0x7f219697319a8aeb,0x81317175e6e62284,0xdd72b9084c6ae2c1,0x61a284e422c84509,0xc845098a13d5b7ad,0xec26dbc53ff8d8f5,0xbd8cd0bfae6c6685,0xfd6f78eb8ea377d4,0x67a8cf37aecf1d46,0xde1375e6ce6eeb1b,0x384c6be33c467892,0xc679bc496ebc4963,0x3cde24b19e6c679b]:=by decide +kernel
theorem a13:Q 104 [0x44a,0x252a89cca562b8a5,0x5255251449248a89,0x28a6aa28a2c6378a,0x6fc2695fc460f89c,0xd01e71737d5cae51,0x2698d2a955ccc52b,0x39c616b94aa44f29,0x28a2492454496539,0x9628a9899c484f8a,0x7fc2683c447f89cc,0x10e71737d20f846d,0x46216b2302adc2d0,0xcdb002d5a6e581d6,0xcdaab4dd688f45ad,0x96a746fedb1da57c,0x762371d8bdc769b7,0x1d9c5c764171dfab,0x9e525528a6a924aa,0x47dea24aa552aa5,0xe4e9f351481f3540,0xbe4dfe902a720b8a,0x2a62a756dea83d48,0xe3cf0f3ea9b7037,0x9c5d50da495e528a,0x6a924aae521f3a89,0x2451b0dc52ab99aa,0x3662b98a27627426,0xdb1a7a0c263c7098,0xffc269b70339c5e1,0xdae572955ce91a5,0x62b8c2d2a92bca51,0x449248a892ca2bac,0x513313388fdf14ff,0x84d0788eff14db81,0x7ce2e686c11f7823,0xe7470381da83ce07,0x28c1c083c88f0381,0xc23b76b69a2385da,0x2301edb5caec23d8,0x47b5c2355863776d,0x8ad2be3a70e78ad3,0x6e2b38b8ac7be2b0,0xd820a3b0381576a0,0xf381b41c0e1183b5,0x79c0e0513714446,0x3d8edae57611ec7,0x8f63846ab0c6ded,0xb15a0e7639f15a6d,0xc568a7158f5c561b]:=by decide +kernel
theorem a14:Q 112 [0x11a91a924958a,0x4a894924ad52544a,0x491a6c2e292e27b4,0x4a35452544c46a65,0x592a74269ff45a0c,0x26337099cc26f304,0xbadde1f604e40982,0xe4925988b052dc36,0x1a0b92492c947705,0x2dc945c62b249604,0xc26427160a5b759b,0xde432109c09c9458,0x284e4a2e30d16181,0x317175e6e4213157,0x8a13908b8c845098,0x4fd1710992d22525,0x528a732a4954090d,0xd449252c162e528a,0x2d45145ab77f541,0xeb1bc45bfa9cd01e,0x71754e3e880710dd,0x2151198208041c43,0xf595141041fc3efc,0x281c38384d06185c,0x2e45b689dfc63e2c,0xf44e689c5d13e382,0x19011c003002d03c,0x82810486f1020a06,0x207911405539e793,0x7f92bf68b1f1cf1c,0x5f46f7b8f8f8776a,0x3917746d1c8e3954,0x4678468e4722ee65,0x1ca8ad115ced119e,0xd51c8b4c76417158,0xf7d11d8ec2643c5e,0x5477436994f54d11,0x5a2d345147144d44,0x568a2d175115a388,0xaf3689ae9ed1c714,0x46688ad115e37344,0x678a6d2092a92560,0x9220f844a4aa4aa,0x4aa4959d38132804,0x925129ca0236e20e,0x10be091e0c5e1cc1,0x1e7175e800124800,0x2950241200002009,0x492630482402c12,0xa55c8001b3140449,0x3b2b6e54d7caf394,0x61f2bcd41e71787d]:=by decide +kernel
theorem a15:Q 120 [0x216cb682780b,0x2d9bfe630262eae1,0x6c5d5c2d8a5bd5a0,0x9e4a5b3a7c2d96d4,0x4f0170b65b90582c,0x14b7252da6e02e02,0xe02e02c14c3c2d8b,0x4c05c813160b052d,0xc94582c14b725160,0xa5b04e6296c52dcd,0x4b682780b2d9bfe1,0x6e04c519cd45d5cd,0x45d7568279c96ce9,0xf35d564f01724d4b,0x62c160bace7585c0,0x5c05c05c05e4c3cd,0x45a602e4d4582c17,0x59c8b0582eb15160,0xbae598ba8bac383c,0x5c2dc09c45c09c8,0x2c160a8b86c2da2d,0x4f0b60b37fcc417,0xeb9a82fb70170163,0xb59fc458b4c058ee,0x471162eae6a2a2f5,0x68279096ce9f31c4,0x5a1c458a33988a13,0x19f6e438dcc588b1,0x4670509c84582a2c,0x76731426284f53e3,0xeb7b22b84f1d467a,0x8cf519f6f585e32b,0xd7b78d8f5ed8ada8,0xfaf6c67bbd6f62b4,0x58cf519f6f5d98cd,0x1644f19a85f119e6,0xf1b98cf119f6c56b,0x319e6c679b870780,0xb85b85b943920305,0x82a2e1b0b68b413c,0x2d82cdff2988b05a,0x85e02e02c1a9c458,0xb4c05cc622c5d5c2,0xd8a8bd5a09e425b3,0xa7c88b0517ab160a,0x8ba1a85e422c160a,0x13908b0545834314,0x26284e1c1e02e485,0xb9ac91c460b0545c,0x3602e02e16d166f7,0x85b059bfe00e22c1,0x6a1746778562d31d,0x85b88b91168b2278,0xb058284e422a2f56,0x787988a8bd5a09e4,0x25b4da28b198b054,0x5d0d42f211514456,0x88ac5098a8b480a0,0xc1414aa492099152,0xb21a2aa400710fe2,0x1d30481f00e3c504,0x280301cdbc447c8,0x34a78bbf1cf233e4,0x582e405c9259a82,0xe362c14b749bde2a,0x2e3cc901724b2544,0xeff052dc945c7992,0x4b085f8901c58296,0xf929c54509c56632,0x5160b8c945c4679b,0x868a6c8d8b88cf37,0xd94f628ce1a88ae,0x1a2e38dcc5c4b69b]:=by decide +kernel
theorem a16:Q 128 [0x173ca,0x4aa5cc512490247f,0x5172954aa554bcc0,0xe6a2921e6a817c9b,0xfc1514445f85b516,0xa99fd4f8faacd66b,0x3d536e0b762faa1b,0x492bca5cc5124955,0xca447751228d892a,0x8d9aa366ab988d98,0xa882699f22b9f1c2,0x6b309acc269b7057,0xb17e10dae573a469,0x59aae52a92bca514,0x49248a8b28a2566a,0xa2c5678bf1c267c7,0xc5678a6dc14e8a73,0x436091fc123ba381,0xc0ed41e7039460e0,0x41e44781c23b76b6,0x9a2385e07611ed72,0xa2339be11edb6b95,0x59a67c56d4759acc,0x569b715ad1c5646f,0x1586c1051d81c0ab,0xb5079c0da0e0708c,0x1da83ce051371c0e,0xc688c97b5c688c97,0x847b6376b9559b13,0xc56e179db61c569b,0x715a29c564671586,0xd2492494a90a9295,0x29524aa42c813294,0x494888787078738b,0x38b38f315d6ebd49,0x249252a592494a92,0xa92570302652488b,0xea4a948887870787,0x3891f873873c8bf5,0xe917d535535591ab,0x8ab0ab0aa2375e30,0x9a4b34464b371371,0x25a09d53e6e32340,0xfb13c89ee1795a07,0xe56733bba2fcd61b]:=by decide +kernel
theorem a17:Q 136 [0x28bab172208b,0x12da16504514519,0x8a2c485462165885,0x962056609cc14c38,0x2b3b5e60a2fc1253,0x8be822eac5151041,0x8096d03c82082092,0xbc11624083103cc4,0xf31639e683e4c3d,0xa91fc73c8bfc49fd,0xeeace0faba1929e4,0x649f91eae46827d5,0x9d3e47ab19eae47a,0xb91eace9ea1791a8,0x5ceef23d5d4c91e4,0x6f91d0ea66f7b9b0,0xdf5674fa9eae462b,0x15e6ee6a9f19a6ea,0x62b91a09d04f2391,0xc8d04f23413a4925,0x524aa49224ba4a54,0x95495495492b3a70,0x26455125144a4443,0xc383c39c39c59c39,0x837d2febd4929654,0x958a252a95248551,0x2954b29d3d728d85,0xb52c2da952362362,0x88d8a22da21cb698,0x72d9ccb691f09bcc,0x1ae97f97d52a976a,0xd2b0b6b94aa4aa4a,0x28924915124ac514,0x514589cf168384d3,0xf8acf139833d2fe,0x6fab95ca94d3a7a5,0x572aa5662959aae5,0x2a94bca4a2892491,0x5165144ac2da8b15,0x9e273099f1f139e2,0x73063a5fcdf492e2,0xa36a310b6eac5c0a,0xb6d07576c04b6ad3,0x41076d6cdaab4dda,0xd8ad3744734438ed,0x67e3b398ed663b4d,0xb8ed17e3b2478efd]:=by decide +kernel
theorem a18:Q 144 [0x8002,0x4000064024001800,0x602401212010481,0x74835e848f826b81,0x5f8e5af49aee80dd,0x1b8dd01ba0337fb,0xa7b75e2037406d3a,0x5b4da6d337fb4f06,0x436980c06030180e,0xc6035db8ce8f080c,0x6bb5d80c07635dc,0x26b099ac06bb5d90,0xc26eb95b4cdee092,0x4004800168024000,0x4263804824931824,0x12016016a544cf00,0x41042540bca8397,0x972a47e529f2287e,0x5f2e131e4920228b,0x596132482c8484c,0x580c160b2c24582c,0xb09099ec51459450,0x584d76bbf40bd0cf,0x9f4348fd0ca75313,0xfd0f9743e5c964b2,0x4828a296e0b216e5,0x3a7c964b25155155,0x14b7259058296f56,0x4b782c17a6487160,0xb050450451756887,0xd592ff5670759a47,0xce6f3d5bbff5f529,0x5256289248519a8a,0x552a4a48894958a2,0x8a288b68872da89c,0xb6732dacf139b81d,0x2ff294d295256289,0x2481257a8b9494aa,0xb102d2e628a28a2,0xd533faac9f57dfe2,0xb3d4e6def6e7aa71,0xf1451982092bc114,0x1165e41145141041,0x14b7ab25b822cbab,0x3a782296c124b91f,0xc1141175608a0e07,0x6ac1c082083cc8d1,0xf2359facd23e737,0x9c8d17f233838cfd]:=by decide +kernel
theorem a19:Q 152 [0x1209000000,0x2c0b002c9c182412,0x9048018a5b92800,0x5d24e708000200,0x284cf42f2817e797,0xca0e948f8bbc45f4,0xf2fdf6632490582c,0x5452dc26492d82c1,0x6584c82c160b2c24,0x582c945961a2c345,0x9600dd6a5fa1a0dd,0x6b3758b9f97cb09f,0xa13f402400262812,0x4df0800482400,0x9000200240b4a540,0xbca839520e0b5982,0xc5be9074839a71f8,0x5b92022382c16120,0xb90b720a28b25058,0xb092de0e4160b058,0x2c164a2c3459c8b3,0x5683d5fbab48fbac,0x44fcbe596fd2dfa8,0xd4929512b95144ca,0x48944a56a8912894,0xa28a02d00e629d94,0xf714953b13a1352f,0xa2d06135984ca613,0x16bf2f970fa0004d,0xf000249044628148,0x2e9273804d383,0x4280000584000294,0x2931d02812daa817,0x57d6523e2cf10fb3,0xcb67df7d02900000,0x2c026d14026f800,0x915444a5df,0xa5dfa3e7848f8163,0x8e58f6df4104462c,0x14405016202c04b6,0x2ab4140506728594,0x19ce52fe3e7e48f8,0xec42fb97bd07d07d]:=by decide +kernel
theorem a20:Q 160 [0xa2bac0b12145968b,0x10b2c16216442ca2,0xda28a2c94540b056,0xe09f3c1f41398ed,0xe60ac3c1f4529a49,0x25528680113bd008,0x9495492a925674d4,0x5426400924824152,0x84503c41cf67b167,0x62e8f7b5af52492,0x56285b44a2512924,0x2a89128944a3602d,0x2e4a899528a288d,0x89d88165bf4b6832,0xdfa5b48f84c61fcb,0xe5cbea25128944ea,0x52b15c52a924a28a,0xa492454494514513,0x3163ee2a3709a0f1,0x59e2307577abbcdf,0x51a92a9549289249,0x2b5455529228d8aa,0x6554958a2a9988d8,0xaa75561c553a1355,0xfa2d06130d84d661,0x317fc91d14f086c9,0xde2a315a88b690ad,0xc08168a6d8016ad3,0x72d16d6c569badc2,0x3d6e8ada9df560e3,0xb3e78efd1dacc762,0xf71da3dc77e8efd4,0x824a1a11210a0225,0x29524aa42c813200,0x4904a205e20e7b3d,0x8b3824f1596bd46a,0x40b52a490a924921,0x54403492361aa54a,0x28a289d868a684df,0x5e8b65784d0de136,0x5f84d8aeeb65c2cb]:=by decide +kernel
theorem a21:Q 168 [0x141d147239137128,0xe47239151e25151d,0xa8e45151a20b4494,0x5145144168928a2a,0x345144d3506ea8f4,0x63a31e767c79da0e,0x761b9d9f1c561b4a,0x491452a8a58a5492,0x925489020a4f7880,0x1d312205482b63c5,0x27f8a83156694f13,0xb8b6b48949256292,0x96d4a921466a24a5,0x4a48a54a28a28898,0x8b6f672da0cb7e96,0xd678899d5deaef94,0xa68d492a92514955,0x292495aa4a894923,0x623532aa51455131,0x4553b154e84d46e8,0xb4184fd09acc2632,0xf65dae129a4a5490,0xaeb51124a254a94a,0x949113298d248d88,0xd44ca94514513b11,0x6d065bf4b7e96ce6,0x1379b2ed72b6c3a0,0x640048a402c2000,0x90481680002c32,0xc80ebac341d0c824,0x412a1d42151b90d,0x70fb0ace129c232,0x765dac514519a290,0xa0bae01458293dd0,0xb28b0004ef028160,0xb05d051451412983,0xe82b318f897c1587,0x83e8a29000440b00,0x2d0b28a08a28ce21,0x4542c510b2c82a05,0x83e82b0704f9e0ac,0xed12b82aef07d17d]:=by decide +kernel
theorem a22:Q 176 [0x2493d824120904,0x920900b04cc41209,0x2400001012001000,0x4808004a11195072,0xab3c1683059f1c16,0x8339f9f1e1f41248,0x120400004c0090,0x4824120160998824,0x240400250850795,0x51e0b4182d060b3e,0x382d0673f3e386c3,0x6090487413310482,0x4900002024002000,0x901000942232a0e5,0x75782d060b3e382d,0x673f3e3c21b0000,0x2402c128800120,0xb44000300b001609,0x4002406bb00b0480,0xd768228a8d4a8e28,0x37547b4ce7ed370b,0xb4d06d3453b4ce7e,0x2b0d924924924ba4,0x84c92492576480d7,0x6484c9257649edd2,0x4d24264a8d468375,0x47face7feb70bfac,0xe0ee339f86c3628a,0x8a281e40a4822822,0x8a2a02a20000240a,0x13c1607831f70530,0xf6a6bc1f413838be,0x8a8a22a07902920e,0x45c2a1b00000922,0x7af4558f6a0d14c3,0xa2d5f47d44e0fbd1,0x51b5141116023302,0x9368233b41151c8a,0x21105844946d4514,0x4002d48f5eccf1da,0x13c7684f1dacfc76,0x95f1dfa3b3838efd]:=by decide +kernel
theorem a23:Q 184 [0x1147d129,0x24965214ca85129d,0x44a8513946088d25,0xad0a90a754295ca,0x429d90a7708f08c3,0x7134586d1644f459,0x45c568c7870780b9,0x2486c460a5b8a8a8,0xb86c05c05c01c05c,0x1c5417734677856,0x296e9f5c95169b92,0x445a2ca2e2c14b70,0x86284e4322305c64,0xa8bc58a8b90a269b,0x210cd15178dce428,0x9a6a22b4456284cb,0x69b15165b4dc9264,0x40a0b10916490082,0x8a11410405f45607,0x8a84f17d14e76bcc,0x5f4555c911d00a0b,0x1091410418003b00,0x50410c53c53c83b7,0xdcb3cd5fdee55c46,0xd44093036db68d10,0xba884da2eb6e0765,0x8d199d6e410b4a6d,0xb1da13c77e8efd1d,0x9cc763471dfa3b55,0x820943d1c0e07320,0xd381c0e0703846a3,0xca3069c0e11834e1,0x1dbb08f2b99db2b9,0x9d8461b898ad18e1,0xb0d8ad662b19f8ac,0x362bad8049200048,0x100241249ec12090,0x482402c130b60900,0x240250000400250,0x82cafdf05a0c1683,0x5a61c169af3839c,0x1e5f412091482616,0xc120900000404800,0x1202000080084465,0x41caac705a0c1698,0x705a57ce0e70787d]:=by decide +kernel
theorem a24:Q 192 [0x5451141c01058,0xc4e04662e140db01,0x89000c4cdb2277f4,0x4eff69f3d14c3a29,0x5f455689f3f7a923,0x5246a81295025025,0x2420484090b9f01,0x215449251449251b,0x71071071070e0f10,0x6707383af4546d44,0xb5116d046768041,0x62d26d04662a3914,0x51b4220b16928a28,0x816816932db6d3bf,0xb33c767cf1d9f3c7,0x6b3f1da57c76ab1d,0x9dfc77ea46a492b1,0x4c5528d44a257249,0x8d12b92577016094,0xbd524a594492b145,0x54451f8a2bb189e2,0x8341a0f13e3e2833,0xe39f1d50da092410,0x48d409000293a482,0x4944a2a152904822,0x87c89c0dc0dc22bc,0x1a7a31eb6527451c,0x8e47220bc4a2a3c8,0xe45476a20bb49519,0xed151e45151a28a2,0xb44945145151a20,0xb4495192d1451c51,0x51a2a351a0dd51e7,0x3f39fceda8f3b4af,0xceeb73b39f8ac369,0x24a0409409081210,0x2401004925254948,0x946dc41c41c41c38,0x3c4d78a7075ea492,0x8000812812812102,0x4601248a3e92a929,0x2a5268db88388387,0x7870788344e0ebd]:=by decide +kernel
theorem a25:Q 200 [0x1,0x209000021201249e,0xc120004c24260120,0x90492090e8240240,0x4802508816a8f05a,0x97c16abf05a67c16,0xdb89a69e10d80012,0x4240249c1800,0x2613c8000241348,0x480420a0b8af8,0x2d4be0b7d782d10e,0xb653d0e2df0b2c9,0x24924925d6426492,0x492bb25d5d921324,0x95d927b75d35d349,0x354713547fad4bfe,0xb627fad21ee38986,0xc360000004810900,0x1202009009004,0x4092706212e804d2,0x2020b8b382dd4e0b,0x44382df6e0b3ff88,0xdf6f09ffe4b09924,0x14117582c84c2613,0x91490491752dc26,0x41573e52f160b341,0x60b05c2c17517519,0x9cbc667af41a0c66,0x70741a6bc66707d7,0xd49236285b489494,0xa9488925248d8a24,0xa292a8a2928a5b41,0x96d59e5b4196d44e,0x134d7a89d44f294d,0x23528a16d2497289,0x5015492924ac5125,0x14554514576271fc,0x558e1341e2b27c50,0x6b27593aa71f1454,0x510450082c0a48a0,0x8cc5145005151005,0x240005260a28a09f,0x3c1607827cf0530f,0x6a57c155827cf17d]:=by decide +kernel
theorem a26:Q 208 [0xe8000,0xb1487491400000,0x322c00001d403a0,0x3a0501d64c605755,0x109cbc867af84fff,0xb3fe12a7c27ff19,0xdac0a40000000a40,0x14804bc9c0000000,0x2c02500000012a06,0x6785838583844386,0xd85586d94fd92491,0xe4f058296e132481,0x3160b09098b2c242,0x67b90582c165848b,0x5848b2c24582cb6,0x951ca67afa1a05e8,0x6887a1a49d96ab09,0x94c2653003000009,0x7510e801d01d04ba,0x7b29f801d0002c12,0x800e805825d3da09,0x146a3880d51eabf4,0xb80d33e036d80eb,0x6038986c36000007,0x4074128800120bb4,0xe805800b04a001,0x2eaec02c12eaed04,0x6a2a547101aa3da6,0xa5f01b13c06db01b,0x11c07136586e4924,0x29fc160b8c264b64,0x2427204c582c1658,0x48b0262c24596122,0xc165b4a6f1341bd0,0xd02f434cfd0db713,0xad84c36130d82493,0xd824000002120124,0x9ec120974f609000,0x2612130090120094,0x2205aa3c16abf05a,0x97c1699f05b6e269,0xa784360000000000,0x5201200009080001,0x3206678583852f84,0x4384938558298a53]:=by decide +kernel
theorem a27:Q 216 [0x252a485,0x81005a0484090802,0xc0100492892813a2,0x36e36e281e205e22,0x1e249c555af41209,0x12008130090482,0x4120120240004a00,0xea0e808212b6e5,0x6dcbecbeca887852,0x4e72f743c8139244,0x24124d0588594426,0xd8842504212294c5,0x76b8be8be8a731db,0xcc5558a530e80c86,0x43b4800200064520,0x1680ebac30e8088,0x7432290cb21d4686,0x4065041d86264341,0xc21b84370ace11ab,0xb2d561d019048769,0x800019000803a,0x498c0003a000ec74,0xd0020842cb21b2be,0x1437c286f8597f0b,0x15c26ab494a92300,0x1065005a0484091,0x804922b384955128,0x13b1b71b7102f110,0xf0abf124e89cbd7a,0x8ace8950a253a994,0xea273a8d4924b030,0xd403491ab1aa1a9d,0x46a57286a761a9d8,0x6e9186d06e130d84,0xd03e132aba8ed70a,0xbf0170170170071d,0x8680dc7016880e04,0xc52dd26ff8aba4b9,0x24915470a5b928a1,0x38439240984caae2,0xc14b721142721911,0x82e32509c0c509c8,0x5134d92134509c84,0xd2a7a269a284d151,0x8a13c496284cb69b]:=by decide +kernel
theorem a28:Q 224 [0x9235129244c4,0x99252492613a92a2,0x5248d8a4a9d35869,0x451544c5154ec951,0x2cb84ca6533d784f,0xd099cc269bf65aac,0xdf5246a4b161d4c5,0x528d44a2572498d1,0x2b924c71d04b1ea9,0x252ca27525628a22,0xb3c4cc58c4f189ab,0x7d02f8a67f16dc4e,0xb6a86d246a25248a,0xfea24ad50c09aa51,0x28944a263aa15492,0x943145143133144d,0x51e8b0da2e268b4c,0xfa2db713623c21b0,0x482412090e826121,0x3000000848000848,0x2402404802508a55,0xff82dd5e0b55f82d,0xf8e0b4ffa69d34e6,0x86f62c382bf80001,0xa07565515b03847a,0x2ca95dedd16da2ca,0xedb68ae8aa28370d,0x86d159a237746b68,0x86f0b4000058d81d,0x595d16054451d22d,0x96362c6eda1bb457,0x455141bdaa3f4566,0x88dbd177ba2cb491,0xa894922624c92924,0x915dd45552922923,0x628aa662362a9d8a,0xa256f09c4c368370,0x986c26b3098d9d97,0x5b34361d01da4521,0x900040334eec5200,0x5a03acb0c528ba,0x23dd8a40443a03a8,0x20ec31321a0e10dc,0x21b856708d7e675b]:=by decide +kernel
theorem a29:Q 232 [0x51,0x4517560e045d4665,0xa704594669b175a4,0x51412cf961c11411,0x46608a1344504504,0xb628228288288cd1,0x17104104b608cc46,0x77f29a05c468876d,0xa49c46ab11b6c67e,0x8148000000a40242,0x24000004c8,0x8a6181e160e0e613,0x7e1560a62fa05200,0x290090800000,0x90000481222983b,0xf85df868384df855,0x829ef5249167e04a,0x5409409409081210,0x241c9c0485502252,0x4a2813a908db8db8,0xa078a0788878db39,0x7b7dd7aa544a4924,0x2a8912a524f68944,0xa25132952a249492,0x8628616d12945145,0xc44c45b7ef96db6,0x5bf4b688745b6ce5,0xee8797d048241209,0x1482612130000008,0x4800024040900048,0x42294a60b56382d,0x46e0b68382d37e90,0xf4879be824120924,0xf609048241248243,0xa0984ca000001090,0x10904804809004,0xa114a9ff05ab3c16,0xa37059cc169ff4d3,0xa69cdf4b3e280021,0x6d162613c8adb524,0x77ff7d398dfd5653]:=by decide +kernel
theorem a30:Q 240 [0x920124a5480a92,0x49292844a5143428,0x684248db8839ecf6,0x1ce3cc555af52492,0x10a822524aa4954,0x858a4a1128001040,0x8a078839ecf62ce,0xa7c555af4009209,0x4a549149248b9e8,0x24aa50d0a1a112a2,0x868da36e20e7b0e7,0xb7f236883bd7a00,0x1000148001608a,0x8ace8a3e8b9e8,0xb8e88be8b6e0839c,0xb8ecbacbacbace2a,0xbac80c060301c203,0x7526e9edd74d7613,0x4f70a8c961b52f86,0xce7ee340fb8cb5ee,0x3999ac3692090432,0x894924aa495c0a9,0x284ca45b74104480,0x10abf0e0f0b7f0,0x9af0e7237ad6bd2d,0xbaa6aa6ab2357156,0x15615446ebc6134d,0x11b0cdc6166c8cdc,0x4d6192d7af2361b0,0xcaae90f28b9c1e56,0x5af959cceef6b358,0x6e6b2a6e130984c2,0x6122920922f30992,0x4160ba8ccb4f0592,0xa7272c78b059a0b,0x582ed05175199cb,0xc6672f6c7a05c668,0x876da49c6672fd7d]:=by decide +kernel
theorem a31:Q 248 [0x63f31ba,0x315a62f1680c2b70,0x3688c0b400ed8016,0xad36d8b6b62b4db6,0xd11eb6d30be8ada9,0xd0daafc7673f1dac,0xc763a71dccc761b0,0x5402c128e00,0x3001609440003,0x30016094000180,0xef60160060325a21,0x301a85109a21351a,0x8fd4be4339fb4db0,0xed31cfb4e66d399c,0xec36627c8987f239,0x1c8b39947336e851,0xc8eb59b69b4c2f6a,0x28a22309a21345d4,0x5151a2aa2ca26a28,0xaa8baa361a28baa3,0x49a8fd57e8c739fc,0xec373b59cec72f3b,0x99cee66092400090,0x2628120005ff0802,0x412498c120925760,0x160c1ea546070090,0x1000b8e8925179e5,0x40bca8394360b598,0x2c3cf339986c3731,0x92482c8ae32496c1,0x60b2c2715dc988b0,0x582cb09c4f62cc61,0xb8c3713d8a8977c5,0x95101e2bb75a97e8,0x68375acdd61df99c,0xcc261b0986d12894,0x4a251295cea55249,0x25628ae29245f751,0x24ac5144aa6559b1,0xde28170da0f159e,0x21d799cccd0d82ff,0x80000002c13697dc,0x12034006000c0,0xb04a0000c02c12,0x35dda1301ab4bae,0xa5b426697bc36817,0x219cfda6b369873d,0xa7336986c361b2f3,0xe472391272a8e551,0x2efe4723ad26d26d,0x2ebda8db0a28a8d1,0x5a24a38a28a2882,0xd135467b45135464,0xb4546a344d3547ea,0xbf4639cfe76b39d8,0x71e77339dcce761b]:=by decide +kernel
theorem a32:Q 256 [0x304015fca4e63,0x733391dc7ce11732,0xb8265f04cae8e070,0x381ca834e518381c,0xe06911e11a8f038,0x476da680cc9e0d3b,0x8f6cae67611e544,0x70bcce5550dc4c56,0x73f0d86c5646f158,0xf7c575b1586c1051,0xd81c0e059ca834da,0xe07038460e541a7,0x39174d454603d84,0x79dd95ccece88d27,0x9511c2f3b8d35971,0x3159cfe773315919,0xc563d715a29c561b,0x4924aa50d00231fa,0x11292a925524ace,0x9a8a846470024820,0xa946278adf88381b,0x8b383cf99ccd2492,0x56298a6512894923,0x1ba89128944a3602,0xd1a995523628a235,0x3a6c44c3e130d86d,0x6130d84d66131e3,0xcce67086d128944a,0x273a958ae2954925,0x14552a9248a89256,0x28a25532acd886f1,0x55f84d078acf11df,0xcce66686d1a92a95,0x492892492b545552,0x6eed2451a9955236,0x28aa64d61c46a74d,0x61c551119bbb09aa,0xfd16830986c26b30,0x98ede668a7843629,0x14865d0c8a43219d,0x230c80190c800328,0x62f00600328,0x20c9a1b34361b419,0xa1b356668ebe675b]:=by decide +kernel
theorem a33:Q 264 [0x12090c92290c,0x82402c13b50c8019,0xc800328000009c7,0xca002081a533,0x4a7ea0cdf4d399ad,0x3f65aacd3f6a310a,0x9c7015a2cb75000b,0x45b002d5a682045a,0x5b15a6c02db69a3c,0x592da9df560e3b3e,0x78efd1d9cc762371,0xda3dc77e8efd34be,0x454791c8e4417994,0x7328e851c8eb4176,0x9369a3ed45145151,0xa3284d1a5109a2ea,0x28a2aa24a26a28aa,0x8928a2eb5bd60e84,0xf5e3cefd9d9ce76d,0x3f9db2e768f70051,0x4520e4e001002c50,0x4cee28a28258f04d,0xe094bfa660f0490,0xe0903c1097a44929,0x129244c51595244a,0x4b19bd45654b2867,0xf54a4ac515d61699,0x88b9f15d61699c23,0x4ce313c5061b0de2,0xb3c480e127adaa1b,0x49254949226286ca,0x9249199d45552922,0x8d86e291b1455331,0x1b154ec353213898,0x6d06130d84d66131,0xffa8fd47f086d1a9,0x1aaa49289326a492,0x56a8aaa5245274d4,0x8d8a2a9988d4e9ac,0x38aa2a309affd168,0x30986c26b3098fde,0x675b343781030a28,0xa099dc0348208281,0x7161f19bcc7e5ff,0xc47fc3efc11fc65f]:=by decide +kernel
theorem a34:Q 272 [0x9025204,0x8492481add24854a,0x1afc22524a250d09,0x94a1a128684446dc,0x41cf67b0e7085e14,0xf55af524a5252489,0x8a4b2a49242a92a2,0x5248d88d9296d129,0x452544c46c551325,0x40b2db6cb6832dfa,0x5b3984de6d6f6b7c,0xbea3523524944993,0x52492b5495129246,0xc49d3528a2a89893,0xa6c9515184ca68b4,0x184fd099cc271b65,0xaacdf51a94aaa492,0x89324a49256a8aaa,0x52454553b2a4ac51,0x54cc46c553aab0e2,0xa9d09a7fd168309f,0xa135984c84e96fad,0x9beed0e4e2167cd6,0xe69f277925c83e14,0x73579abe236a284b,0x7598116db6e968ba,0xdaad3442703b6b55,0xa68cce42d569a122,0x9b6c7677f1dfa3bf,0x47648f1d905c76ab,0x1dfa924954a4a004,0x69f4022525524aa4,0x959d352508d4e000,0x8200208046978a07,0x8839ecf61ce091d1,0xee8f75ea25128944,0xa2494ac752b25c51,0x295492514952a924,0x8a8922628a255124,0xcd8fb8a8dc2683c4,0xe7888fd2de96f37d]:=by decide +kernel
theorem a35:Q 280 [0x2,0x4925058924a0a943,0x9399de2e41514079,0xd4b4fa9b9c9ee4e7,0xd496e43f153ea6cf,0x145a45141c6df045,0x452690466a8a282,0x6b73378228228cc1,0x151141141058a0c8,0xc505105119a22823,0x304660ca08cc4677,0xff7d11acfcefef31,0x1aac4677f19fa28a,0xeb14450214582eb6,0xc42cb05885910b2e,0xb45145928b2504a6,0x9f3c1f41598ed37,0xe0aac1f45f701450,0x8281c6d7c6df449,0xbf895f886f82af8d,0x8fb1b5c08810b0b3,0x6ba2ca8b6c5a4595,0x805c2c97455129a2,0x77f1daefd139a2f3,0x4556894f7b26320a,0x9b1c5828ce13248,0x5b1411673a9b3c51,0x9c26414d5e65f160,0xb4cd0582cb05d998,0x2cb28cdb6333bffb,0xe8cce0e7c7798cce,0xe33f64d64991162,0x165109931910120a,0x8a165082048485f4,0x5298a7cf17d1494f,0x6bcc5558be833591,0x1d0505654424104d,0x8e0c40020e050242,0x81e4258a78a78f9,0xf6fb893fa37957bd]:=by decide +kernel
theorem a36:R 288 7 (p [0x4924828,0x2282e0b2c2649058,0x2ea33373c16584eb,0x20a8673438b05961,0x3a0b0596122ecac7,0x450582c6672f199e,0xbc9ffcb1992fc88e,0x2b719daf5f402400,0x9021328009000a4,0x4265000240848000,0x52a010154aacf955,0x9e0bf4167305a9dd,0x81e92f94a6929524,0x2bad444a25252a52,0x224949236244ca94,0x514513b116d065b5,0x6796dece5b44384d,0x24ecb497ca530e80,0xe80002c120328000,0x58240b40001609,0x74075d61a0016090,0xe8412a0941d853fe,0x4341c3ec2b38436f,0x8abd96717009009,0x84ca0024000db,0xe213280012020001,0x35404246529c7e55,0x6382d20e0b7df82e,0x3615f4abaa71f491,0xa92c6d75112925ca,0x25405524a492b144,0xea5145122498b138,0xfe271f09a05f14cf,0xe2ddf573a55d538f,0x8740245203200080,0x241200005a032090,0xb04a9452000ea0e,0x80821094c867af87,0xd87d84e70bcd976b])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u3d3 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36)))))))
end Cp10u3d3
namespace Cp10u3d2
def R:=k9 B p10u3d2 p10u3d3 295 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u3d2 i n:=d4 Cp10u3d3.safe ok
theorem a0:Q 0 [0x15ea3,0x637829e76a39da7d,0xd46a5f9d9ad464b9,0xdcad464b9dad1d46,0x9c74d7acbe76a39d,0xb09d65eb074d7a59,0xd65e93f4d7827d65,0xe93f4d7a57d46a57,0x9d8ae77f3637825d,0x3ee08f4d7bed8def,0xb637e4d65efb637a,0xe5fe6cb15b69e769,0xf79dfce766b9d9ae,0x772b9d9ae769f79d,0xe4e766b71a79e76f,0xb4fb821e772b4fba,0xd3e76fb71a79e76a,0xafc9ad3e769f735a,0x79e769f7c981fe76,0xaaf95fec93198c92,0x40ee4920ba40df29,0x249249ec90593a92,0x6324f64d2c93d938,0x331b87c177ba7472,0xa6f9d992482c0ae0,0x279796499495554d,0xaad369574daaed7c,0xb4daf3d2ce96765f,0xa498c931927b24f6,0xea4d9023cb0324c6,0x481dc924f67b2490,0x5b32924924920b24,0xce492482dd01fca,0xeba4ca49aec0d570,0x35fbaad2af0369fc,0xd79e9674b3b2fda,0x4c7498dd5db20476,0x52749ed525d263a4,0xdf4bacb34b2c3bd,0xab4b34b34b34817e,0x966965d619aeb2ca,0xacaae92d564b5afa,0xad2af6be592d79e4,0xb4b3b2fdd7545819,0xf1d46605f19ea334,0xdea63c75c7519eba,0x98d378a2e8603700,0x7d0f519a6f55d8ad,0x1633c4669bc4f62b,0xc4669bc786ab5afa,0x57d2af6be5a57d61,0xe9674b3a57fd4afa,0xac0aee80c09ee811,0xc06e37407e037406,0xec2eb4cc6e98c07c,0x37746037406e80dd,0xa6034980d773b017,0x80d76034980f7603,0x49a4e13580dc6030,0x1a4e101c26b01aad,0x6beab4abbed68efb,0xb5bed79efb4b3b2f,0xd013b0c03e01749b,0xd26c325b0f87a34,0x9b0d27a3007e8d27,0xbb003b8d26934f79,0x2d264b553b8eb6bf,0x7ada85e6733fdabd,0xff69679986f97406,0x6374c6037406e80d,0xdd5d6998dd31b4dd,0x1ba037756980cf6,0x33180d26035d80c,0x60301b8c26e3f58,0xc07080e101aad6b,0xea574abbed96fbe5,0xbed79efb4b3a95fd]:=by decide +kernel
theorem a1:Q 8 [0x1a8,0x61f54585ff1d4661,0x7719def5318cf5c7,0x5c7519ea33557ea6,0x3c5174309f843c67,0x7b45aefb69bfa1ea,0x2b458cef789ec678,0x8cef62be1f6d87e2,0xbc753198d56ab4af,0xaadabfcb4afac3d2,0xce9674afaad2bfee,0xbaa2c2df8ea330b3,0x8cf519a6f531e3ae,0x3a8cf519aabf531e,0x28ba184dc20e3345,0x8cd37aaec568b19e,0x2334de27b198ac66,0x9bc787a98cc6536d,0xa57fdf7d4af9cc13,0xef34afaad2bfe857,0xd1b42ae8853ed9da,0x2147b51b51b4068b,0xb6c28ba3bd51d6d1,0x5a353b51b511d84f,0xc76d31d84dc76d3b,0x547684ed9d8cfb76,0x80e76e3b6773b097,0xda03d5776a8ed11d,0xaa351da0315b8ed0,0x1cedc76c33b35da0,0x315b8edb547680ed,0x1db0da03b407680,0xe76e3b619d9aed01,0xb2d2fea9f4abb1bd,0x68ec6f5a3b1bc17e,0xc6f04b849e4611f0,0x8ba8e46a391a8d27,0x2361a8c9723618ae,0xa6a391a8ea62b087,0xd4f462b083d4f46a,0x3118ac1ff3b71cec,0x1ef5371a8d469c75,0x1a4d46935192d469,0x351a4d46e34e3837,0xd464b4e3aa9d46e3,0x65c4d62e98f99ccd,0x3ee0b74fb823c1de,0xe80cc6e9ec066b74,0x6e80dd09bad331b,0xa6369bbb301ba037,0x516d3019ec06bb01,0xa4c06e309b8e0603,0x180c06e309b8c06,0xe30180e101c20355,0xad7d569577daadf6,0xcb7db65df6967c9b,0x2f974066374c6037,0x406e80ddd5d6998d,0xd31b4dd01ba03775,0x6980cf6033180d26,0x35deae38180c060,0x301b8f57180dc603,0x1c2038406cb6da9,0x5d06fbf5f7ebed66,0xfb79a95d560e7740,0x6e80dd019edd6180,0xd38eea8dd01bad37,0x5a67b74c6d377662,0xba980c06035d80dc,0x60301b8dc60df840,0x60349b8d3de035d8,0xc06a301a8dc64b5,0x1b8c06e3b5ad7d53,0xe9577df2df6b0f7d,0xdadf60874fbfa0d7,0x5c3ae5c19e9f7063,0xa71d54eb87677a71,0xd9eeb87677a71d70,0xe95f71bb5bdc6ed6,0xf587b8ddbbed6f39,0xb8ddbbe9c75c3b69,0xc17e0b76b7b2fd72,0xed976d3af9dc6eb3,0x6d3b19d38ffb4fba,0xc3d3eeb4f557ad3d,0xb4e9f74e3b3dd38e,0xaa74e3b3dd38ecf7]:=by decide +kernel
theorem a2:Q 16 [0x97dd0198d,0xd3d80dc6e80dd01b,0xa1335a66374c6036,0x9e8c06eb4da64369,0x80cf6035d90e570a,0x61c060301eeec709,0xae10180c26038617,0x9c13de6bff7d895d,0xf62177dbcfe69677,0xdb2c49f7bb1def77,0x7bddded28e9bb1de,0xc48febd1def67ebd,0xdd8d30f634c3d8cd,0x7634a39ade6b7779,0xaffd97ef362fa59d,0x51e5350388fc46f0,0x3c5a81e0622fc5c0,0xf6703113cad3aef3,0x81a65f16c47507b1,0x1f170310fa83d9fe,0xa0f67fab3e06a37c,0x5af7f16a8fd9b2fd,0xf62174ebaf9f26a8,0xfd9e2d72f8b4eba6,0xdf169dfc9e4f26f3,0xc5a77d72e20fd9aa,0x3c40eb8f5efae3d8,0x7eb8f0ffab9c3ee9,0xb75efae3c3dec477,0xe3b11dbbec4761fa,0xf7d9aea8f743aa3d,0x51ea8f0f3a81c3be,0x1d766b873c96fb0e,0x39ac966bfd92e372,0xb25cafd25a7bd45e,0x93f3592cd6c1f49f,0xa8dc37e93f523ab3,0xc96a3735dccd69df,0x7d86dff61afc9bef,0x26a0754794ee6cd7,0x35fecd69df959ae5,0x7fb35a77e569e77d,0xc6f26b4f35a79e6b,0xac81979050431e28,0x2e122cb099263058,0x2ea330c3c245d613,0xa98e631173185bd5,0x4ee28cc1a98a0b19,0xdee73a869c594669,0xb9cebb39050af849,0xc505c0778b2ce741,0x41709165848ace07,0x3e562a334bf8cd2a,0xe330cfb2f963306b,0x82bd8bf359acc662,0x8a8f053c5058cec7,0x9c4f62caeb81c27,0x531c0cbc98e320b8,0x505c24596132482c,0x142ff09142df0990,0x54428e282e3a2cb1,0xd460a0b848b2c245,0x751751363aeb65ba,0xd7eea9f4abbada7e,0xeb067829d8be0ea0,0xea884f053f28c1c7,0x323349834c8d8795,0x5192c1a75318218f,0x51d81d2319e641a,0x72a0d381c0e0705d,0xc1a7059c1a703919,0x1e751751341776cc,0xe672b99cce772b9d,0x51b2d46b5f54fa55,0xd97cb51831d46a5f]:=by decide +kernel
theorem a3:Q 24 [0xc5b78d8,0xd16a2709b13c27eb,0xc6c61381fad51f8e,0x6e56c0f75ae5f195,0xbad28eb97f7125d8,0xd32e13c427884e07,0x8a6c62f8bad28f8a,0x6dd72bc527e13c42,0x78b458c3e56307a1,0xa2e869d7d994f1b9,0xd0f268b17f84e561,0x3c5bac26eb9584f1,0x6eb9584cd6eb35a2,0xd81eeb95aabd69e1,0x335c0de74355784c,0xd6eb9584cd6eb95c,0xaca6eb95a51ff78a,0xf1b1abbd1613c42,0x703c5f5eebc5d694,0x7c6e6eb523e24b09,0xa89f152384fd78d8,0xc2703f5aa3f14da9,0x1d59e9af5d7e2a47,0x75a51d72ebe7c537,0x6360f84f109a83d5,0xde2f75238bbd58ea,0xef563b3fdb3e53c5,0x27eeb523e293f09a,0x91c26a0f7584dd6a,0x4709a83dd72b099a,0xdd6a2f577c6dd72b,0x4a3ab3c26a2f81b0,0x7d58e95f09a8bdd6,0xa474d78b9dd6a474,0xa3ab3dd72b4a3ab3,0xc5be1345e4c262d7,0x4584d1793098b3e8,0x613a1fa1335d0c58,0xe1335a2d44e13513,0xa2c268b50784d41e,0x2bf577d0d9fe1350,0x7d0d48e1349fa2fd,0x68bf5a2f17eb547a,0x2f279315bd0d72e8,0xbc9d0d3aeb975f3a,0x2df7eb4efa2f268b,0xc5d0d1743c9a2f17,0x4395a2cd7437da2f,0x274395ae5d69e8b7,0xde2d3bf43c9a2df7,0x43c9a2df743c9e4f,0xda1cad3aea07157d,0x8fd763f5aa3ec62a,0x7d1d8f47ed8d32e2,0x9f95faec7eb623a8,0x9d88e297513b7fdf,0x8f63623b67d44feb,0x547fad51fa3f5e8d,0x51feb4efecfd7a34,0xeffcc51fb365fe4d,0x97ea0711ffcd9afe,0xb4efae5f26b97547,0xfa1bd1aa3c93198c,0x9244ee4920b2654d,0xf249249ec9644de4,0xca4927b269649ec9,0xc198dc3e0bbdd228,0x79537cc2c9241625,0xf9449fc82c9d4955,0x54daddd36bff4dbc,0xc46e2074dbcd8be9,0x670e7fa498c93192,0x7b24f60bb1927bc4,0x4feac2c913b9249e,0xcf64920b26554924,0x9244ce4ca492482d,0xd9536682c9c4934d,0x81b03e06c0f79aff,0xe0622f819cd8be96,0x70e3fb2a6e596596,0x5e55d6177b965965,0x3552daa5b4dca639,0x65e426ebddea5b81,0xcb4b36519e25b4dc,0xa7b4da6ff1c4965b,0x4d9a4b4a3c13d28e,0xbff11387fd28ef36,0x2fa59e57ec0de6c8,0x9bd969899dd65d65,0xdbdb2633446eb2eb,0x2c98f866b2eb4dd6,0x9bb7b69aef869bf2,0x1891ea6ebaededd3,0xd8ada668acd4d8af,0xb64b4dfbcd6eea2f,0x5d7887c3dea2f79b,0x9d2cec277986ffd]:=by decide +kernel
theorem a4:Q 32 [0x954aa35,0x2a8d349695346ff0,0x268d8684c77e9955,0x868d48d55244a562,0x92a652491289b549,0x51292251a68dde29,0x2e29b4ea35131435,0x131d46c353a131db,0x84d89e8b4184c5ae,0x1339829d2cfc98f9,0x319abb546fea92f9,0x3dea93e617ac2d37,0xc8ebf9355579d79d,0x617cc2d5e55e473f,0xcebcabce26e37be7,0x55755715736f3cdb,0x3df5e831678a9f3,0x67352fa59c97eca9,0xb9659659795dab0b,0x2dab2cb2cbcaa335,0x4b69b94c72ca6c24,0xb2dc25b81cb4b34d,0xc652da6e53da6d37,0xf8c231f55870b2da,0x6cd49a51fd4a3a0f,0xdf528e7395bcd68e,0xdc781fb874f8776a,0x391770e7d1c8e395,0x44678468e4722ee6,0x72a2b4467b54722d,0x31d8dbc5634f4476,0x8e23b84564b1dd0d,0xa632fd5344568b4d,0x1451c5135115a28b,0x45d44568e2eded13,0x45773446688ad119,0xe29b44566a4c62ed,0xb4d7aebc57e2974d,0x79cd35e9674d78e5,0xc71e6c2387346ff0,0x9acd1bbc2684cd09,0x9a43319a6386e66e,0xce1346de43099b09,0x2e15dcef8709ac26,0x4b81c24b8530e139,0x5c26b0992e56aa78,0x4961384270a4c270,0xb8c61edb17baebf2,0x620fc98adf267304,0xba59df7e8d9e1635,0xf1ab92e179b85e6e,0x1773d992e1634fd9,0xf6e164b4c38d1cd7,0x2b553ab9f364bcd9,0x2d3df2b25a7bc60e,0xdb177a0c67e1d75a,0x7b01c11e967fd86c,0x66e7b5d9ed767bb1,0x9ed28e9b5d9ed774,0xb197d2f174b5daee,0xc6bb81aeec6e335a,0x7bd54e9473594db6,0x5341a81ce6a8f79b,0x2ed6a07e58c9cd84,0xd84d84f66c2d4668,0x4c63e6c2690cd219,0xecd318aea61321ec,0xe18615dc26b09c21,0x371c2e384966b553,0xc2bb51c21384266b,0x2584cd6a335b03d6,0xef1b5d7e4c51f933,0x9e4e369f7043befd]:=by decide +kernel
theorem a5:Q 40 [0x1ca67f94cf9b03,0x548afae6f985ea94,0x7e617c923f935556,0x170bd79d79579579,0x23bf3af2a9b0bc4d,0xd79d4dd55d55cd9c,0xf36f571fbaf5d66b,0x3cd9cc18ebcf25fb,0xab243eae8647f919,0x1de47ab91a9df569,0x9f91eac67ab91eaf,0x5699f633c8f57532,0x23909e474391a9de,0x8703633b3bea7ab9,0x18ae46a7715dcd8c,0xee87a98ae472391a,0x9de470b39ab5dade,0xbd759adbce6f36b7,0xac3dade46f4affa4,0x6736122f9a45784d,0x66913e13426684cd,0x21a67cd4cfc37337,0x6709a4472184cd9d,0xb19e13584d28f0a6,0x1e12592c272b84d6,0x13cdc24b09c26b09,0xe6e109c27356b8fb,0xdb1f9339e4d67933,0x982fd79efbf487f0,0xb21b90bc970bcdc2,0xf370bb9ecc97b321,0x3ecf370b20f9af36,0x987cd9ac80f9b67b,0x92f364b59afbc7ce,0xa1759acd69ec0705,0xbabdff61b20b9b0a,0x67cd4dc32b36135d,0x6684cd21a67cd4cf,0x90cd4ebc26d0c861,0x336125c26b09a51e,0x14cfc309add66b4a,0x384e109c21384270,0x9cd5ae3df5ebe4d6,0x79359e4de6b976cb,0xbed9640f3613614d,0x9b0b8538e6a8cd09,0x9b09a434d9a99f21,0x9a9d715d4c264386,0x709ae184d66b203,0x84e109c21335a51d,0x36f092d466bcd84e,0x109a8ce6ad71ebb6,0x3f26b6fc99cf2673,0x4fbac3df7ea9dd2a,0xea77713b3fc7ff9b,0x1fbae1d4eeb8753b,0xae1ddbea77677a51,0xdf8ea7776fe6d51e,0xa7776fb5bd7aea77,0x76fae1d3dea77713,0xa95c7de3e771b8f7,0xdc6ea775c3bb7d4e,0xeddf4af8f5dc6ea4,0x75c3bb7d28eacf5c,0x3e6d70eedf6b79cd,0x70ecf75c3b3dd2aa,0xa46a4895caa3af8a,0x4b8a6d5292352251,0x3874ea4a8946a351,0xab956168934f6b95,0x767310479f25c536,0xa9558692250e3d51,0xb3c525058cdd5295,0x44c51544c650c9e6,0xa99c5b78a0f11e38,0xb7c55f89cc15e967]:=by decide +kernel
theorem a6:Q 48 [0x138327064,0xaec93d82ec649ef1,0x27baa9b249de4924,0x927b3182c9c55249,0x249267932924920b,0x2652416eca6def13,0x606e0f81b83fd41d,0x8d6763153f2f97ef,0xa5b27396cb65bd71,0xd596cb69b4a796cb,0x7a96c98e5bd596f5,0x699f2de0c265bd59,0x6f565bd5a67cb783,0x7584dd65b81ead33,0xe1326fbaf54c3ead,0x33fae8d8cecaff50,0x6c675b78a7c3efcb,0xe5a75fd4ebfb4935,0xe9a696499ecd2ca5,0x3e9c1931dd74d2cd,0x34e0f46ad2d369b3,0x4b294fa706ab4d96,0x9b294f69d2f46bdf,0x21d0c94ead4d54cf,0xd4d3ae9875effaa6,0x749fa87d60eb6f14,0xb87bd60fcb583fbe,0xfa4bf7406e80f06e,0x9ec06e37406e84cd,0x1bad3c1b4f06036,0x9fada6d321b4c06b,0xb71a65c06bb0180c,0x60384064395c303,0x1d8ec709ae17190,0xe1f595fea0fe6b6f,0xf992dfe628ff9f2d,0xf7e92bcf6bb3daec,0xf7bbbdc0cf74b3dd,0x2cf7eba5929e9763,0x5deed769875d9ad7,0x698771b83d4cfcb4,0x1a81d6dea0729b2f,0xc47fcbe5f3cf3cab,0x8abcbaf1d533fce0,0xf9e55e55e5d7cea9,0x9fe7064321abcea4,0x3d533fce0d521a2c,0x266bd606433588d3,0xfbbf595ea5741a4,0xfd6deb970f3a4ff9,0x793f5b3feca99f4c,0xfcb2925f9e491e5b,0x94b72cb2f32eac90,0xf296e54cfca9b971,0x7cc2f9d996d4ee5b,0x24f96d4ef2e0d33e,0xe1fe48ce43f2d905,0xcb72ea40f2daa5be,0x54eead753ba55d4e,0xe7359adbce6f306b,0xaf3d37eca99f9533,0xe692d522b96d28f2,0xa6cb69479533f292,0x5e595369be552dca,0x5b965979948ff296,0xe5e4d22796cd2dcb,0x89a5b34b7ca51d66,0x947398ffd7ae9475,0x99cce60cf5e7c0fd]:=by decide +kernel
theorem a7:Q 56 [0x25c,0x1cb83970729ecd5d,0xaa5272deee54d96d,0x3694794adf2cb2f2,0xa96e52da6e54dcb2,0xf32951e52dca6ca5,0xb94b72e26e329ef1,0xe528fea51d90fea0,0xd28eb316b88bda7e,0xd3f81faa552a3658,0x1a54d293a854b026,0x8d8684cace9994f6,0x8d48d4aa48d96286,0xa651289492b54555,0x28944a251b3146a5,0x14553314553b0d4e,0x84ca61329a2d0613,0x5984c59ecbb5ca55,0xf965c1ca9b965e4d,0x2dcb2cb2cbcca53f,0x94b69b94c72cbcc2,0x51f2dc250794f69b,0x8652dca5b4dca7b0,0x9c25b4dc25572da6,0xf9b1a75d90fea0d3,0xafea75ce62c779b2,0xed78b298a54f145a,0x18a54714506d0450,0x4b62ca094fc5098b,0x48b48a28228b2d0c,0x1198ba8b48ad305a,0x63b28b82c8b4304b,0x6ca53c59687031d8,0xa08a096c5941198a,0x8b0476096c770d0e,0x63b158a8b04660d,0xc11996d360d0f9b,0x1fad576a7a87da9e,0xb315f887da9ed5f6,0xa7fa5373612979a5,0x2784d84d099a1328,0xf9a9321e0cdc1c26,0xc26945c8613b99ba,0x385770aee77a384d,0x61325c0e18496138,0x4264b85261384d61,0x325c2e325a7bc266,0xb85c7eb21fd41e4f,0xdc9acf262b75a3da,0xdf7e943cd87066a6,0xe136135d6684ca0e,0x690f066e0e136136,0x86430990f670e0e1,0x5dc2bb84d61335ec,0xe18427084e109c21,0x385c61335bacd7ea,0x99fd41e4fdc9acf2,0x62175cbb2df6cbd4,0xd84d84d84d199a13,0x4d9a63219b09b09a,0x332184d364331c30,0xc309ac676384d70b,0x8cd70c21384269b8,0x4f61384264b85c6c,0xb6da57d0793f726b,0x3c9bcd2becb7dfa4,0xe0f064924924ef05,0x925b273ca4e0c924,0x9a49ae4ca4938327,0x78370f926326960,0xb4a782c9ff2a67e5,0x4d92482c99490592,0xfe59495fcf299f53,0x3a67d0699ff529eb,0x6f157881f97cbf7d]:=by decide +kernel
theorem a8:Q 64 [0x4e0,0xc9c192bb24b8e0b4,0xa793832da51c9c19,0x383c192492482c92,0xd93832492492df82,0xc994924905932920,0xb26524b65974cfa0,0xd33ed1f4a7a0d29e,0xbd741affd2ae957f,0x7d27064971c95d93,0x8305d8c93de29472,0x70649249249ecc60,0xb27124f64924927b,0x5932924920b2652,0x4164ca4e258f81a7,0xfe06d1741a0ec6bd,0x7b1a0d2ae957f7d2,0x4b9e4971c9a5925b,0xf24924905928b249,0x5d938369e8c9a5a2,0xd28e4e0c95d927b2,0x576bb05fac9a5cb8,0xb24d6492bb059329,0x20b26972928b2c3a,0x7fe39ea2741a89d0,0x6a276c7a89d75e95,0x74abfbe96dcb5ebb,0x3daecf7633dcacf6,0xbb3d969e972bb9ae,0xd76997b1aee06bbb,0x1d2cb3f0335cacaf,0xea8766fa0d06a8f5,0xbaa3d0698f50b86,0xc364e0c9c193eb24,0x9249269251649383,0x27064aec9a5a2d28,0xe4e0c924926974d2,0xd29fcecc92490593,0x2920b2652517434f,0xfb45d44e83513a0d,0x44ebd7513affdbfe,0x957f5964924924ae,0xc93d92e324064a2c,0x924927064d2c9269,0x74b2cf82c9949257,0x74b4cb9383249019,0x30928b4a3934b01d,0x2ec709ac99dced3f,0xed17513a0d44ed8f,0x513a55d44ebaff9a,0x55fdf686597758cc,0x4658f11a61c67831,0x18cc463375d0ea65,0x872bf88d29e33c18,0x8e862319cee86234,0xa7baf06237588dd6,0x23b1bae96239d88d,0xd6234c3a61d3fef1,0xf54fd0fdb4ebd741,0xd1fdb4feb69d2ae9,0x5ff54b2a954b295b,0xd248d8a4a5b2afa2,0x5128952a4852a7a9,0x2a25132e0d4b2e2d,0x4aa59536b946c2dc,0x2bbc94b69b44ca7b,0x44a25128a6f29450,0xf4a292a2628aa266,0xa8165b2996d065bf,0x4b6b316f88dd976b]:=by decide +kernel
theorem a9:Q 72 [0x14b2,0xa6d132e0d4aa546a,0x8616d4b252da6d13,0x298d4b2995d12a59,0x524a292a2653da25,0x128944a25122991d,0x4a9250c52544a514,0x95131495132514bd,0xe5bf4b6d1f2dfa5b,0x1ffa2de6a9f55a56,0x54da265c1a95428d,0x52cc52b152da6d53,0x298d2aa993d12924,0x959628aaa5561a25,0x128944a25138c7e9,0x54925628aaa528a2,0xa998a2a998ae2f3e,0x253c5a2e8bf711fb,0xe2faf54faae86647,0x758cc4663f118cc4,0x694f19e0c46aaf19,0xbae8753317985c47,0x4311a53e8783557a,0xe3c46339dd0c46eb,0x11a53dd78311bac4,0x73b11a53e766b557,0xa6dc46eb11a51c46,0xaaf11aabd55e9cf7,0x8fa87d43eda75eba,0xebd75eda755b69d4,0x3e95ff518dd12a55,0xa21a8524a28434e,0xa94869b529383469,0x34b4a937344a2512,0x891d98bd10d1aa51,0xd8cd10e10cb69b40,0x394c68d4aa34d88b,0x44390e3734033786,0x91b148500e221c85,0xe10c765df29b6d,0x5dfeabbfd5778fbd,0x5de2f754faad5313,0xaa7b30fc26aa6ab8,0xab8dcd5619a6b56e,0x66aed53d9abb56e6,0x2b30bab733551590,0xf1b9aba334db9e26,0xe24b3527890cbff8,0x92cde1e37315975c,0x37130d86d48e3e75,0x238bbd62f5b460f4,0x4a954a9169248550,0x869d5290d36a5270,0x68168864f6d12894,0x4a245a1a21a954a8,0xd4438432da6d00e5,0x31a4910c52196e10,0xd17db4034a290a01,0xc521403843151653,0x6dabbfd577faaef1,0xefabbde6ac755a30,0x3a252494a9543348,0xa8434ea251280689,0x5290e06a52706806,0x8864f6d19de15a4a,0x54434886432ffc52,0x14034690ee6a5491,0x50868070865b4da0,0x1ca7b44878c21a2f,0xb680688ad11594db,0x6aeff55de3d75779,0x7dd5df1b4d7aa7f5,0xd5165efc7519979c,0x677bd4c633d71d71,0xd467a8cfb6aaf19a,0xabf531e28ba1977c,0xbae3381ea6319a2c,0x568b19a6f13d8cf1,0x1992f13d8cc56536,0xda57d53fefa95f39,0x8b9de695ff52beab]:=by decide +kernel
theorem a10:Q 80 [0x534d34b34,0xd383dd88e9ddd34b,0x26b7353b34b294fa,0x707bb5c7aa68701d,0x2cd2ca53e9c1ab4b,0x2036529e035deed7,0x1f0bad511aa98711,0xa51f86f1f6aba99f,0x86ad76daddf86abe,0x1b6ca7e938327064,0xaec93d9249249adc,0x945924aec9c1b4f7,0x64d2d166af27064a,0xec93d92bb5d82fd6,0x4d2e5c59267f2495,0xd82c994905934b94,0x94590db71cf513b2,0x1d44ec87513ab5d4,0x4edb4bfad7ca7eae,0xcf6bb3daecf66a73,0xdcacf6bb3d9a7e96,0x697347aed76997b1,0xaee06bbb1d2ccdf0,0x335cacd71366fb43,0xd4cea8f5f7aa3db7,0x135fb86c364e0c9c,0x1924dec924926925,0x164938327064aec9,0xa5f29d7270649249,0x34ba69694fe4933b,0x92482c17282c164c,0xa4f3436db45d44eb,0x5f513a99d44ead75,0x13c13dbfeb5f65b2,0xc9c1938324924924,0x9343925bc5924e0c,0x9c192bb27065bdd9,0x38324924933f96c9,0x33b96d3699f24905,0xcb2ca0b26524b7c9,0x4d3fecff643b3fd9,0x5ecff56bb6d6eecb,0xb5e2ca64924924e0,0xc9c1924dec06ea2c,0x924927064d2c9269,0x74b33782c9949257,0x74b4cb9383249018,0xe101c32b270603a,0x5d8e124ccf0cedb6,0xd17513b2bd44ead7,0x513ad7d44eb77f9a,0xd7ca7e9249249263,0x2706492eb24b7032,0x4924931938324935,0x82c994924c69874d,0xf938324909ca5b94,0x27bb27061324cce1,0x381d8c27ca75d39e,0xfdf533a75d5ae9d7,0xf726db4bfa59e07e,0xcb2995e597954c9e,0x5b94b694794c72e0,0xe5a5cb839533f837,0xff2bb56965b4a7e,0xa65f94c783965e4c,0x6e6272d983cb729b,0x296e52da6e5c4c0e,0x5b94b69b19a51db6,0x94741a0d069474ab,0xa0d7fe9574aba6fd]:=by decide +kernel
theorem a11:Q 88 [0x27064,0xe0c9c19275725764,0xe0f1dd92bbc49703,0x2492492493b79389,0x2c92492492582c99,0x49249c4dc4dc49c4,0x96492f136565368b,0xb45ca6e0f95bd5e5,0x6c0f5afad7c97e8a,0x33199dfc5a45a453,0xbb8b48b48203c76f,0x591466096d9dd8b,0x28cd3628a28a08a2,0xca3304662ea33ed8,0xa28274738f822825,0xb16519a6c1a18a6e,0xf44504504b62ca08,0xcc5c414412da268c,0xd3688ac5c4119823,0x304665b4d82332da,0x6c469cff7d119cc6,0x2ef311aac4653476,0x744a948675f46927,0x5750934b469274f4,0x4a25128988b50a95,0x4a8d4aa491d1d485,0x34d1aa5b466a1908,0x4ce7e8072d2d1a95,0x469b026a19084cd6,0x80709b9d236290a0,0x1c50c8500e428065,0x34ffa2fd45fa8b39,0xa2c61ecb55aa7375,0x4f709cbcd3939abb,0x54f66aed525e32b5,0x4966aa6aa6aa71f5,0x7125aba335538bc2,0x13387c270734d25e,0x26e24b35278c26cf,0xc4966a4f1259a930,0xdaa1c361b95ace56,0x30765d6d1bfd12a5,0x5a6d4a4e0d420bf,0x5a251281689448b4,0xa854aa548d492154,0x8534d4aa546a8642,0x5b81a01ca6349284,0x584b72140384dbe9,0x45214038a4280721,0x1426534ffa2fd45f,0xa8b39a2de7435592,0x6f72495daec95d92,0x7b24905bb29249ec,0x93192492482c9377,0x9249ec93180d264d,0x2e58192632490580,0xcdcf280cdbe03265,0x26101e2ca6534ffe,0x2fdc5fb8b398bfde,0x6cbb5a36ba251289,0x4034ea9407034a92,0xbb5080dc6894406a,0x149252a952351d21,0x4d3494aa14a184d9,0xf148500d1b092d4a,0x922a4280721c4968,0x729ed187190a01c,0x26bf90a2a329a7fd,0x17ea2ce68b363a2d,0x81f3bb5927b24924,0x924177bb182ec6cb,0xe564924924177b2,0x4c60b67164924176,0x32696e80d27280c1,0x77bbdb89c93dbae9,0xa49a4b24f6680cd7,0xf036dc0d39fefb03,0x39c0fd35bcd96967]:=by decide +kernel
theorem a12:Q 96 [0x3f,0x39ed767b5d9eec67,0xb3ef9f5d767b5dd2,0xcf9f4bc5d2d76bb4,0xcbd8d77035dd8dc6,0x79f35a65d32f2b3e,0x386d4ce1b41aa3d6,0x6a8f0ebcce661b0d,0x8000000240100240,0x2400c80190220000,0x1237fa307a3dfa3d,0xba287a20ba12fc07,0x79edcd86566c26c2,0x6bacd09a6cd3d90c,0xdf5c26c26d0c8613,0x4d90cc70c30c26b7,0x5d8f470c2e3f5c30,0x84e109a6e15d84e1,0x992e171baec763f,0x56bfea0f27ee4d67,0x9312bae5d56fb658,0x481800032,0x120320067020007,0xa702901236ba303a,0x3d7a25fa207a3cba,0x193e0739e9d97597,0x5975991b2036406c,0x80d911badd75d49b,0xa2349baea4dd61c8,0xdd36799bcbfe59f3,0x59e7cd6407359e3d,0x38e0df3cb9b09b09,0xb0a71cd519a134d9,0xac384d219a433746,0x2ba984d364331c30,0xc309acd678f09c21,0x381c2e386151c213,0x25c2bb35a65d4693,0x49c30b8d26a349a4,0xcd8eb5f2fba55f26,0x4b7c99cf271b4fbd,0xadf7ecb2cb039799,0x46677f94b694794c,0x72e0e5c1cb839533,0xf8370ff26354f65b,0xddea78794c783965,0xe4ece7372d9bfcb7,0x29bdcd94b7296e5c,0x4daf8ca7b2df2947,0x6da51db653533a51,0xd5aedb5bba5fd569,0xbf49c1938327064e,0xc95d927572deec9,0xc196e0699f249249,0x2493bb925b819249,0x249274f2d925b819,0x30324905cb2ca0b2,0x6524b7ca75ca6d1f,0x68fa75d90e9d739b,0x13d81ebf75fbc0fd]:=by decide +kernel
theorem a13:Q 104 [0x113f11b5142,0x5bacc08b74b45d6d,0x42ca2d7703b6b565,0x45aee42d42d74e8e,0x6b71d98bc768771d,0x945c764471d8dbc7,0x613f1da25d11e6c2,0x6b3510f09b09a133,0x4278b350ff0d2cda,0x5c26c26a1dc86134,0xd90cc70aee15dc2b,0xb5dc26b09cae135c,0x3bb5dc30aec27084,0xc970aec2709ae15d,0xaec27039da1bfd64,0x3fa83c9fb9339e4c,0x41eb475a3befd14d,0x20320014a0006400,0xa11c064321900ba,0x529e1900ba6c6951,0x50ce00200a5040f4,0xea9cdd5313aa85f4,0x139f9d521faa3670,0x93809c00cd20014a,0x645200083f002,0x21d0c8a4321d4a87,0x4075041d84e5e61f,0x2dbc281f850af090,0xde11af847c03e291,0x486453a46190c80c,0xd200080000088030,0x1941064d4279a72,0x784b5e6a05cd2179,0xa35708b805c14238,0x283f470381c0e541,0xa728c1c0e041a447,0x81c23b72b6ba2361,0xec23db2b99d84795,0xcc88f7671f3538ac,0xc2e7ff3e78ac84e2,0xb1a78ac21e2b41b8,0x20a3b0381c0b3950,0x69b41c0e0708c1ca,0x834e05174dd8478d,0xd95ccece88d2795c,0xe88d2671734f8acb,0x4f3b3fb8ac83e2b1,0xa38ac1fe2b417a09,0xcd8503e6a05e1361,0x3426684d01e6a01c,0x874b369709b09a7f,0xf2184ee643d1c2bb,0x85773b3fbc26b861,0x3584e10992e14984,0xe135c2e335a7bc26,0x6b9d9fbc36d0f0da,0xf26b3c98cfe6733]:=by decide +kernel
theorem a14:Q 112 [0x9319,0x5051ce2c16120b9,0x242d8a08b39d51fe,0x2c27531c82a27d08,0xe2c166ba0b05960b,0x85da8ccefe3347b9,0x53c9ae332438e9c4,0xde330c38cd1af26b,0x24c88b10b2884c98,0xc88088a109410848,0xa8ef14eee2991c52,0xa38a47fb44ce285f,0xc54678335911d050,0x50b2806904147383,0x1000828034a08034,0xe46fe3b7e31fda4c,0xfc477c39fc177c8c,0x7d51afaa2d19f8ea,0x334638cf519a6f53,0x1e3ae3a8cf519ea6,0x3ed8cfb6aafc5174,0x344ba0dc668ba1c0,0xf46bdfd4c62b458c,0xf119a6f13d8cc562,0xb25f0d37f89ec669,0xb4d94db695f50ffb,0xea57c8de39779a57,0xd5695ff400032006,0x4000044f80480c80,0xc80c80190032ba60,0x400008008ece8c6e,0x917e911e8a6e88ce,0x871e15f02b800124,0x8003280241200004,0x90492630482402,0xc3aa5048003a83a0,0x2083b29d7e52e7ca,0x8b794a5f2917e11c,0x3855c09e09048641,0x3b50c86406400020,0x220001940041,0x3515e69d5e12e39,0xa527348ae68dfc29,0xe047148a412e98c3,0x219148a590ca3432,0x19009a4000200000,0x2200c00a50419351,0x4e69d3e12df9a887,0x3489e68ddc28e03f]:=by decide +kernel
theorem a15:R 120 6 (p [0x112894924a0b394,0xb924c68944a25128,0x98c8aca494539d51,0xfe929d3433c40a8a,0x3a9e1f549bea65f,0x2bb93ff524f8f3c5,0xfa869e597078396,0x5497cb2f2aa45cb7,0x296d3699f9659707,0x2f328cd1ef296d36,0x99f965e517e85f2d,0x9efcb70394c66ca5,0xb94b69b53bb3be53,0xde27afc49729ec67,0xdbe6f69476da51d0,0x7efa947398f1de61,0x9f55a6fd00900065,0x1200988048009,0x120006500104254,0x93ca6579525f295b,0xe524b9a2770cb81d,0xe5493cb2c0f072cb,0x2f2696e594f78396,0x5965e65477ca5b4d,0xca63965e6145396e,0x19577038652dca5b,0x4dcabb09c21325c2,0x91f2da6f9b1a75ca,0x7ea0d3afea75d663,0xb7607b2d5703f402,0x406404000c800147,0x3800005824214002,0x94004105521ea993,0xd548b9a4ef5491ea,0x8ebc31e06f5521ea,0xc269aa9a7b5dab8a,0xaab0cf66aa6aa6aa,0x8df5714daa633553,0x612584e109c0e148,0x39a6e26e24b35778,0xc269ecf78a6cd49c,0xaca6534ff94dc1f2,0xb39cade6cb5592fd])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d2 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15)))))
end Cp10u3d2
namespace Cp10u3d1
def R:=k9 B p10u3d1 p10u3d2 126 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u3d1 i n:=d4 Cp10u3d2.safe ok
theorem a0:Q 0 [0xdfe,0x47ed2ec8e92e46f2,0x6ec8ed3ec8ed2edf,0xe9de45e44f4fe43f,0x12eb0e92edff26ed,0x2f27ed2ea8e42e97,0xe97ed3e41e96ef9e,0x8341db3b47a0dadd,0x3d03fdf481e078b,0x4bf818ffe2e06fb1,0xf748f81a478f7c0d,0x13f16dfe98edff8b,0x81c2ba638f3a63bd,0xbac3c0d3bf16d2f8,0xb497d9a4bbec77d2,0x3da7df63aefbc5a4,0x7e2d23d1bf1692f9,0x37de4ff78b497c98,0xe7ecd51fd73ff507,0x33eb30ef0af65dac,0x71d91da5d91d25c6,0xfe4dd91c6dd1bda5,0xd91d3bdbfc6bdbfe,0x25dbfd25d25e4dda,0x5e4fd25d51c69d2f,0xd2fc67c65dddfd51,0xff5076cec4e1ce14,0xfcbe5fbe8c7bd3a5,0xf8c3fec5fdebde9d,0xebde9d61e25ea1e2,0x5c5de25debde9ddd,0xc5bc59da7c57da7e,0x4fd81c55da7ff6f5,0xeabe7358f14f68f5,0x9b139cde608ed0f1,0x3fe8a392df627e6b,0x259aff64b1379592,0xe5625e4b4a74e73f,0x73592cd6dae7ee9d,0xe24e7ee9feb0e4b4,0xef35dccd692efb11,0xffd88be4df7934bf,0x54710fb9bc79aff6,0x6b497959ae57fb35,0xa4bcad27df620f93,0x60735a4f87fb6c3d,0xd061de1cf28e7303,0xf41f0df4774970d7,0x44f47759f4770cf5,0x5f6d74ef44f4770c,0x74ef5874ef44f497,0x5470bf4bf0b77775,0x9f44f607497fdfed,0xe6c5ef36b70af0a7,0x89f79b8ba0f84ffa,0x12f9bc9847caf369,0x5e10eaceb3f9b477,0x56746fcda3ba7fa8,0x7caf3682ea1e82e0,0xfea1e9de82e0eea1,0xe9df2bc9b2783783,0x3a0baa3e4c17d93d,0x2fd43c15d2bf26ac,0xeb3f2b44f56746f9,0x5a27ab3a4fa57827,0xa57fee57fb65a1ba,0xaba07b2f978ae08e,0x7ee2e06e8ee92e0,0x5e89e8ee93e04e8d,0xe8eedae9de89e8ef,0x1ce9de03e9de89e9,0x2ea8e02e01e97e00,0xe93e92e8de89ffbf,0xdaad85d5681f6be5,0xc4fb43a0fa0fb2fd]:=by decide +kernel
theorem a1:Q 8 [0x1a9dfea8b3b,0x7c75199d78cf519a,0x6f531e3ae3a8cf5d,0x4c7dbc5174337f35,0x719a2c669b45aefb,0x68ee2b458cf119a6,0xf13d8cc56334d8af,0x87db6f72f72bf417,0x26f1e71af4171771,0x270c741707f4173a,0x739f740672ee9c78,0xdc6e9c380dd01bb,0xbad331ba6301f0d,0xdd180dd01ba6fed3,0x1a4c06bb9df6c06,0xe301a4c07bb01a4d,0x2709ac06e30180d2,0x7080e101b8cbbcad,0xc99c8bdf66eefb1d,0xf7d8b7bec47c1bc0,0x5cdbd866ce6be936,0x1a4d864b61f0f469,0x361a4f466afa349e,0xecd3dc69349a5392,0xd264b7198f973957,0x92f9139a399ffec5,0x9ff622e0ce01e66e,0xe80cc6e9ec066b74,0x6e80dd09bad331b,0xa6369bbb301ba037,0x516d3019ec06bb01,0xa4c06e30180c0603,0x7184dc7030180e10,0x1c2032df2a725721,0xf7d997bec75df62b,0xefb0bfc982f993ba,0x37406e80cf6eb0c,0x68feea8dd01bad3,0x75a67b74c6d37766,0x2ba980c06035d80d,0xc60301b8dc663f08,0xc069371a5380d76,0x301a8c06a37192c,0xb3ca5c93c85df634,0xefb1577d98bbec41,0xd2bc13d3661e9b64,0x7c5b7fc0cc1e06d2,0xe9b64743f4972597,0xf9ffb4fa6d1be069,0xb81a6d0fd365ee9b,0x3ff46f4da77c0f17,0xb32ef2e748f2df48,0xf4bfc596b9af167f,0xf033ff46f81a27ca,0xcb3e57fb819639ff,0xa37a1facf94d2dfd,0xf5a7ce61fef365aa,0xda5d91da5d91dbdd,0x91cafd91da7d91da,0x5dbfd3bcadcabe9f,0xca9e25ca7d25dbfe,0x4dda5e4fda5d51ca,0x5d2fca3da7ddddb6,0xf9ee7ea3f6ceb1ed,0xb62f43761729fa9b,0x2874db23a6393fc0,0xd3687e4ee7fe9b3f,0xf5874da3bc0dbfd3,0x6b0f036974db23a1,0xfa4ba6d61d05c9bd,0x36b0f034c7857267,0x25f7b72573ff5874,0xda77a73a639ffc0c,0xffd1be0689e9fe49,0xe7feb0f036d73ff5,0x8741724729b6fdf7,0x7fc53c3dde6aaeab]:=by decide +kernel
theorem a2:R 16 3 (p [0x1263319249ef9,0x2482e93cf9492492,0x4f6482c9d4efc924,0xf64d2c93d938331c,0x6b82ef74e8e54df2,0x7de4920b39f36f94,0xcdd92652553274d9,0x87a6ca1d367ce40e,0x38e9b18f1470df09,0x703724c6498c93d9,0x27b7526c9c7cb032,0x4f649ef9249ecf64,0x920b665249249241,0x649db924920b74e1,0xe575d26524d76067,0xaf0330727f23f818,0xffc0c61c4fc35c23,0xc0be931d2637576c,0x9c7b293a4f6a92e9,0x61d279f4bacb34b2,0xc3bdab4b34b34b34,0x9d7d2cd2cbac335d,0x65955955d259e392,0xcbfc9dc8dc7dc6fc,0x962fe4b137087027])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d1 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d1
namespace Cp10u3d0
def R:=k9 B p10u3d0 p10u3d1 19 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p10u3d0 i n:=d4 Cp10u3d1.safe ok
theorem a0:R 0 1 (p [0x12e23e27e11e1ee2,0x3e28e10e22e23e6f,0xe32e1ee23eb1e32e,0xfe32e1ee27e3de0,0xee0de2ce0ce28e27,0xe22e1effb05f0570,0x4f04703f03702f54,0x702701f01700f007])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d0 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp10u3d0
theorem close10u3:¬c2 full b4 (b7.s0 10 3):=Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d10
def R:=k9 B p11u2d10 (fun _=>none) 0 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p11u2d10 i n:=d4 jb ok
theorem a0:R 0 1 0=true:=by decide +kernel
theorem safe:∀ i t,p11u2d10 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp11u2d10
namespace Cp11u2d9
def R:=k9 B p11u2d9 p11u2d10 1 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p11u2d9 i n:=d4 Cp11u2d10.safe ok
theorem a0:R 0 6 0x7007007007=true:=by decide +kernel
theorem safe:∀ i t,p11u2d9 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp11u2d9
namespace Cp11u2d8
def R:=k9 B p11u2d8 p11u2d9 6 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p11u2d8 i n:=d4 Cp11u2d9.safe ok
theorem a0:Q 0 [0xf01f01f00,0x700701700f007007]:=by decide +kernel
theorem a1:Q 8 [0x2f02f02701f01702,0x700f0270075c7017]:=by decide +kernel
theorem safe:∀ i t,p11u2d8 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (s a0) (s a1))
end Cp11u2d8
namespace Cp11u2d7
def R:=k9 B p11u2d7 p11u2d8 16 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p11u2d7 i n:=d4 Cp11u2d8.safe ok
theorem a0:Q 0 [0xf9,0xef81791380b81781,0x3d1f9139139ef813,0x80b80fc01700f007]:=by decide +kernel
theorem a1:Q 8 [0x1458983,0xe492003702f04702,0x703f01f037017037]:=by decide +kernel
theorem a2:Q 16 [0x1,0x9c09c17c15c07c36,0xb30570174f700f00,0x704f60f04f60f154]:=by decide +kernel
theorem a3:Q 24 [0xf,0xe0ee0fe0ee294d03,0x382382f83781f837,0x82b81b82b8178a2c]:=by decide +kernel
theorem safe:∀ i t,p11u2d7 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp11u2d7
namespace Cp11u2d6
def R:=k9 B p11u2d6 p11u2d7 32 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p11u2d6 i n:=d4 Cp11u2d7.safe ok
theorem a0:Q 0 [0x12c782a14,0x514a9c5885028a0a,0x2a72a7828a0514a9,0xc5028b0b1c182963,0xc1451412c782a145]:=by decide +kernel
theorem a1:Q 8 [0x1450271405d0a03e,0x2e54f01140a2807,0xa1451401e0a28145]:=by decide +kernel
theorem a2:Q 16 [0x2705701f0470,0x4f8811c05c07ca9c,0x50372c703f01742c,0x406ea41009d02803,0xcb1cb1cb1cbfc0be,0x416163c90b1e0b24]:=by decide +kernel
theorem a3:Q 24 [0x2814,0x19d0a019c0a28028,0xa09e07e65e0bfe30,0x47406e017c15cbfc,0xbfc0bdf1fc7e32ff]:=by decide +kernel
theorem a4:Q 32 [0x37a,0x141bc559f06f0678,0x514514508504214,0xa944019d67c19c4]:=by decide +kernel
theorem a5:Q 40 [0x21538b,0x507714514516032,0xa0ee28a28a2a428,0xa0eea252163c120a,0xef20300320a0ee2,0x8a28a2831206f828]:=by decide +kernel
theorem a6:Q 48 [0x153c028a28a283,0x5145141fc5150a2,0x83fa40480170b1c0,0xa20a0ff010010641,0x41fc0a0b14515021,0x102082ec0502c]:=by decide +kernel
theorem a7:Q 56 [0xaf0,0xdb3f85bacc07d5dc,0x2bc4dd87d81c3602,0xe87f130a70dacc03,0xc37130d84f983803,0x86e261b09754f08f,0xd847c028a051421,0xc5141040a08320a1,0xe0505c145150210]:=by decide +kernel
theorem a8:Q 64 [0x16e54e,0x19e281f857c4d661,0xb0cf037577060a28,0xa285fa2a745f2a70,0x9745f05fe05e0830,0x51451450c71452d9,0x538a28a08a54e28a,0x28a54f05145145a4,0x36afe17eb3027577]:=by decide +kernel
theorem a9:Q 72 [0x9de809002e163,0x81441431e0200512,0x9de039c2fc15c37,0xc2dc35c13c2bc36b,0x3a470d7047a87607]:=by decide +kernel
theorem a10:Q 80 [0xa0,0x2c002c14d22837f,0x6fe68f0a9d0b002,0xff499e73347f419d,0xfc0a286b867a05f]:=by decide +kernel
theorem a11:Q 88 [0x2428,0xa10e928986c3fcc1,0xc3dc36051450f782,0x8a05143bc5145145,0x80a2a428a1de90a,0x82050419050ef02,0x82ca70515004a628]:=by decide +kernel
theorem a12:R 96 3 (p [0x2,0xa70921450c74852a,0x704a9c10410412ff])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d6 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12)))))
end Cp11u2d6
namespace Cp11u2d5
def R:=k9 B p11u2d5 p11u2d6 99 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p11u2d5 i n:=d4 Cp11u2d6.safe ok
theorem a0:Q 0 [0xd8503614514100f,0xd32be2820820a0,0x4140f3a57c0a8049,0x249248116040b052,0x29b515414d5c10,0x788a62820a901c6,0xae20200228a2906a,0xe00060058228200e,0x2a145d80c28a2820,0xe01a4180820ac10]:=by decide +kernel
theorem a1:Q 8 [0x28141ccf0,0x40a3c6080b820105,0x500761e3412145,0x5caf1a4a21410170,0x2e4b61450405d03c,0x8208808394412492,0xa92453408201e903,0x1251010514520d5c,0x3002c5148145040,0x3d51e0a28a19019a,0x4000528000064220,0x32c8030029c194a8]:=by decide +kernel
theorem a2:Q 16 [0xf1a00,0xec3c680200000002,0x2a2e03e840000,0xc8802a391c1,0x45e04851572bc692,0x9102c50407c5140a,0x2e4b61450407d03c,0x8a0820880820e510]:=by decide +kernel
theorem a3:Q 24 [0x492490,0x2a24858100124920,0x54492408b1529455,0x98a2662641404e28,0xb3c628ca03809c54,0xaa28205e2c04404,0x10410409d2c04e92,0x39245548c4510798,0x8a2a020ad9022207,0x904180aa41f1a041]:=by decide +kernel
theorem a4:Q 32 [0x614,0x10701b8a28203e08,0xa08208041040dc51,0x4501ff18a2a5f8a2,0x8145c06e97e8a28e,0x48828a28a285152a,0x94828a051524bc69,0x20459102c5040bd0,0xa0515038105280c0,0x6020a050228228aa,0x22288180a6602a9]:=by decide +kernel
theorem a5:Q 40 [0x344320761450411d,0x3c8a0820880820a,0xc0a0924902a25ca4,0x8151255455d8a266,0x2676030a28a081f8,0x69060208281c104,0x924a20424004a240,0x6e92494b058102c0]:=by decide +kernel
theorem a6:Q 48 [0x378d0310041,0x5850407c504140f2,0x88810602a9ca218,0x106020ec88c2edb2,0x192056027d802082,0xae81e419b6581c0,0x9e8104180a041890]:=by decide +kernel
theorem a7:Q 56 [0x822f8c,0x507c608201041041,0x401c114507f06f0,0x45045045f184bf8c,0x11411423c114104f,0x4751729bcc10410,0x403c1040fc504014,0x1145141905087028,0x2c515607f4903ba0,0x41401041bd659191,0x820ce0be81db69b6]:=by decide +kernel
theorem a8:Q 64 [0x2a0b700be15e92e,0x5240a89205449451,0x4514490acfe92910,0x2c50407e0a281454,0x8542f2850415fc69,0x29102c5140a28a28,0xa28abc7011411411,0x45145028b810778d,0x33a408b018284fa,0x165828a2814505f4,0x853c07c60c1427c,0x1141828438a28145]:=by decide +kernel
theorem a9:Q 72 [0xbf492f1f8c,0x25d029204586ae81,0x66ae6aefae18f009,0x20b2005835700414,0x23e01208017002c1,0xab8020b2482843c4,0x9200fe2a07749015,0x249205449729022c,0x40b4b2aa720b8a2a,0x62a45428a905f806,0xf4a4a8033a0af0a0]:=by decide +kernel
theorem a10:Q 80 [0xc806fa0080,0x4686ae203b0f1807,0x60bc60822822f8c1,0x141141f182982082,0x820820e40e04515,0xa08384041042dd0,0x53aa3a1433cd5c06,0xba502be0a948a295,0x67a89130509f904]:=by decide +kernel
theorem a11:Q 88 [0x453f8c3fc,0x78de714fe3f19ab8,0x2007382811410df0,0x545ca60826ae0822,0x9ab8f1a4010ff432,0x5191821ee1de81d,0x81501d878c051023,0x23c6b2c039d0201]:=by decide +kernel
theorem a12:Q 96 [0xd0e21,0xe824808388901454,0x800ff41292a01ee8,0x43c2405400778878,0x1140b8023c6965,0xc3dc083a02a6f877,0x8114e0f8c41cd5c5]:=by decide +kernel
theorem a13:Q 104 [0x1cf0,0x501bf0102c140b05,0x24e0823c0531410,0xa00c076024e8100,0x8160a058280e7041,0x1c180a6282088f80,0x545010445f029614,0x50447d03c8208901,0x54a166d4542c151a,0xb8207f114c504140,0xa9202088be130140,0x1411170500691248,0x5828160a3c6080f,0x83014c5040280301]:=by decide +kernel
theorem a14:Q 112 [0x10bc8a28,0xa8a62828586ae28a,0x6ae28478a2a17914,0x5150a28a8a628285,0x9053571421c5141c,0x3c681070b051d020,0x18a7147143fe09fe,0x13751146468a3118,0x8a3b059713f12f41,0xee2a6f89b897877c]:=by decide +kernel
theorem a15:Q 120 [0x145,0x7c5157c08ba82283,0xc8a0c8c504662822,0x8cc114119a20f288,0xcc1198208cc1a451,0x70208ba822822a22,0x8233141141198a08,0xa0e6410690466082,0xead2492960b3949,0x2e502a7292070233,0x62a524901471424,0x27e10a784a581049,0x213714f15a1c53d0,0x97887c12f1058da8,0x96e0a0515092010,0x71427c580a700b05]:=by decide +kernel
theorem a16:Q 128 [0xc858a0ab804800,0x58008148148001,0x140148a41642e452,0xb904107560248120,0x40009416f145167,0x92022282df010457,0xe0a2c145062141d5,0x822822be0820c14b,0x60c1459d03c8a2a1,0x40a01141408b855f,0x6581c2ea08a81e45,0xc30145045041d582,0x81e4104114540e05,0x20102eac5c08229,0x6c1141e450646282,0x2823314114119e07,0x9c0eac1d583ab069]:=by decide +kernel
theorem a17:Q 136 [0x405c05c831f8,0x582c4461e02c519c,0x58b0582e233460a,0x88a28a2e04114116,0x9079141688a08a08,0xcc5079171d88b995,0x4119820eac1a4114,0x117c608a28228228,0x208a08209cc10410,0x4117f04106452282,0xde0822ff229cc82a,0x92492282df01045d,0xe41458941455caf1,0xa1572a41459c5141,0x17f1451451400000,0x940014800905a82,0xce00058145dc0028,0x528c2a40e145045f,0xd03c8a08bb820830,0x12d8208208af8289]:=by decide +kernel
theorem a18:Q 144 [0x4820521600,0x8205809241028205,0xa492e41154e4205a,0x40001204a0100141,0xaf1451a780812283,0x5e21208233f22801,0x60b0290100052051,0x9f829148a4120bc1,0xae60d38028140029,0x5808002900b0065,0xc63c32306452016b,0x90ce00160161900b,0x756291481482c04,0x360010081467c,0x5197c08a08a0f228,0x2c1918a0c8c51711,0x9a228233441e5164,0x6665e08cc1079069]:=by decide +kernel
theorem a19:Q 152 [0x249240,0xa897292045892069,0x53940a8a954cbc1a,0x69c96145046dd02a,0x8a082083010467c1,0x41069c81432e124,0x920544b949022c49,0x540aaa72815152a9,0x97834d292892492e,0x4116040b0504102c,0x480c7e480a85051,0x442050280348b054,0x5118701204249249,0x7208b020584102c0]:=by decide +kernel
theorem a20:Q 160 [0x6f1a0410,0x924902a25ca48116,0x2481a54e502a2a55,0x32f069a52490448a,0x9216408908048515,0x2a2b3fa0548282c5,0x46dc51451451a71,0x4500000014002900,0x120bc18b0160002c,0x5a40a124924815,0x1249022c08169040,0xb012492054492408,0xb102d205553940a8,0xa954cbc1a6949641,0x24950458102c2a40]:=by decide +kernel
theorem a21:Q 168 [0xc,0x14514506260a33f8,0xc360a278236e086d,0x25102924b982c081,0x690001401d20e802,0xa08200829249254,0x1812482a41081492,0x40a4925c822c0816,0x9040b00000002900,0x8000a40a40058228,0x200050,0x1620a20be3046dc,0x18282811af050041]:=by decide +kernel
theorem a22:Q 176 [0x200eada00822,0x83e300a07908009b,0xf05828a0c4c1adf8,0xe09c11bf04e6086e,0x2881046fe4501520,0x3244851572bc6929,0x102c5046fc0a28a2,0x8b92c28a08dfa079,0x1402083010410553,0x944014303919d0a0,0x820b3f804104020f,0x2010524920544994,0x9022c49034a5672e,0xa05454aa65f01a69]:=by decide +kernel
theorem a23:Q 184 [0x40028104020a0,0xe93f4178c028028,0x1e4209bf05028a0c,0x4c193ff186c15982,0x5e0bc782137e261,0xb0dacc09de3e6610,0x3a41d020a400401c,0xab40107c60141001,0x37c51451416d82ab,0xf1ad382b30405c15,0xa7166d45060a0830,0x2c500820820c501]:=by decide +kernel
theorem a24:Q 192 [0x3,0xcf0514506260d6c3,0x61b0547c10470436,0x3bf05150a28a0c4c,0x1ad86c360bb3823a,0xe086f20761450475,0xd03c8a0804110104,0x73c1041c81438e05,0x1cf1471f02282283,0xc8a0b06462832314,0x5c4668e228233441,0xe51646665e08cc10,0x790690803ab68020,0xf8c0280281e4009b,0xf0514506260d6fc6,0x1b0566080f821b16,0x261b0dacc0de661b]:=by decide +kernel
theorem a25:Q 200 [0x41045f1f8f0,0x3850485c1f19ab82,0x82082090782083a,0xb89d6c361b5983f8,0x6e275b0d86d660ee,0x1b1481c36f2f5b0d,0xacc1bc363ee0d3e0,0xdeb1c360cf03ecae,0x3fe3ee69f03f12e1,0xb83705f6574df808,0xa2831306b7e30d82,0xb30415c10d8f7816,0x275b0d86d6609e1b]:=by decide +kernel
theorem a26:Q 208 [0x100756d0041f1,0x80500503c8012492,0x544b949022c4903,0x4a5672ea05454ab7,0xb069a725b6145048,0xbd03c8a082083010,0x411ff4df148dc589,0x86c3647eb30a778f,0x1f7814237520b131,0x5662d6c361b1427c,0x50dc164160b13148,0xbc5adf8c362acc50,0xd90384df1ef4df1d,0xf0dc4fc61bf1913f,0x8d67e30970dbc7a6,0xfc828b05898a43e2,0x90bf8c362a278a1b]:=by decide +kernel
theorem a27:Q 216 [0xad933841103,0x80dbcba0c97d6617,0xe9fe0f8c56c21ff2,0x4f01b41c4b92bacc,0x2decfc1278fb9a7c,0x1b923e2f86c2bf29,0xe07c12384924902a,0x24ca4811502c9481,0x554e545153c997c0,0x7560a0283ab62820,0xb3f80500503c8041]:=by decide +kernel
theorem a28:Q 224 [0x70704fea8e,0xa25f43c7e322741,0x78d45fc6833fa517,0xe420fae18e90a2ae,0x4567f40a8282c504,0x87c5145145277145,0xd4540567f145141e,0x450485d414554702,0x81454851455caf1a,0x4a0a0b14120f1451,0x4514364ce878fc7e,0x370743c7e3419fd2,0x8bf21eddedd44083,0xb6de20410545d440,0xa40824df5b267082]:=by decide +kernel
theorem a29:Q 232 [0x24db55f,0xbe9cca3fdd8147a0,0x829249451295242,0xa889485510aa4aa2,0x592ba23f5472875,0x4742a0d724f046e2,0x26b34186ca1c33f2,0x7d21455ca67f4948,0x81628245e28a28a2,0xea091c5080b05405,0x6b680a293f8150b,0x28002008a0540f20,0x506b680a2aa38400]:=by decide +kernel
theorem a30:Q 240 [0xde340b,0x6394ba6d9cd57efa,0x20fea40a4df0a36e,0x14fcf61cfc6f3977,0xe97af2f5bf4e61ff,0xe94b86e739d63fa1,0xeeabecae8a5db9d5,0x7e25fd39877b2ba1,0x5b6abf7d39873fa1,0xadb55fbeacc37fd]:=by decide +kernel
theorem a31:Q 248 [0x4420a53e878,0xd2142090083ebf8d,0x5975977b7967416,0x5fc6878e94105975,0x979e30b2e03639a7,0xc7b957e5bc8fb43c,0xe3acb82af10215b0,0x822976e739953f07,0xfa21f94eabe0a9c2]:=by decide +kernel
theorem a32:Q 256 [0x18140e14504b7,0xd03c820890020d32,0x2248a16b884c041,0x2cf9018852cf14b1,0xf022822823314160,0xc8c5064628b88cd1,0x29e208cd10466083,0xc834a49240a89729,0x2045892aa2aec513,0x2a95fc0590582d9a,0x6905eac174b0e9a4,0x1633c592998c6657,0xeceae90841659d08,0xa08200157953aae,0x15b8410597056e08]:=by decide +kernel
theorem a33:Q 264 [0x4808922,0x85fe213010473e48,0xa215b6abf7d6172e,0xff4bde0a28a0c4c1,0xad86c360a8f825ce,0x86c51451416d82a,0xbf7d04b7c161707d,0x2c140b0505de097,0x383014c50412df00,0xa04b5c10445f605d,0xe810083903b0a282,0x5ce81e4504104404,0x12cf041056051638]:=by decide +kernel
theorem a34:Q 272 [0x249e382a905de3,0x3071629278e48083,0x165c1d20f01de304,0x85c1041041041105,0x707fc601141f182,0x41e0c35706f1c140,0x820eadb1c2452e94,0x29c39c55f9e897b5,0x3c6576c7124829a7,0x8ab31561f31d4dc5,0x8d8a69e856daafdf,0x547c49fd14514514,0x505b60aafdf41398,0x223e0fa05828160a,0xa3c11d7060298a0,0x805025fe08050041]:=by decide +kernel
theorem a35:Q 280 [0xabc29141557,0xd42a7500055e10a2,0xa141587428a80530,0x2c402e0756824100,0x924902a25ca48116,0x24aa0554ace5d054,0x54aa65f01a594924,0x8151249022c492b1,0x2b1d40a449301644,0x14417c6091783050,0x502840603014df14,0x504d7c1307f198b8,0x285e09cc142f105c,0x5141f18243e0c35,0x7050261e0a0083ab]:=by decide +kernel
theorem a36:R 288 7 (p [0x2400090178c03170,0x951c048128040050,0xc3c5149dc508038c,0x1d0a0b3f83e300a0,0x790080125c1401d2,0xe8020a082008208,0x40e5874082900100,0x756d0041f1841001,0x9b501024de0a490])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d5 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36)))))))
end Cp11u2d5
namespace Cp11u2d4
def R:=k9 B p11u2d4 p11u2d5 295 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p11u2d4 i n:=d4 Cp11u2d5.safe ok
theorem a0:Q 0 [0x148a432eb0c3,0x219148a5d618a72a,0x190c80cd20001000,0x11000659c00a50,0xfcc8a16cc08b70,0xb68baa16bb81d688,0xf4d6aca8b5dc80a6,0x9019003210003203,0x20100780c8643201,0x74a53c320174a53d,0x2a2805c012372410,0x5280019a4000308,0x1914800001c001,0xd7510e864521d14a,0x543a03a80a452191,0x4865d61e91864320,0x3348002000002200,0xcb3800ca00803c1,0x3a381c0e072a0d,0x39460e07020d223c,0xda2309e11db95b5,0xd11b0f611ed95cc8,0x20a3b0381c0b3950,0x69b41c0e0708c1ca,0x834e0511184d174d,0xd8478dd95cc820a3,0xb03990702c16702c,0xa20e07034e0583ce,0x118381c8ba2361a2,0xb86f60bb9175ddb,0x8f13b1db5d76b9d]:=by decide +kernel
theorem a1:Q 8 [0x92494342495590,0x4924aa4aa4ae0543,0x426524825ca41440,0xae52091aa4a12492,0x89495c0a8685481,0x900900bd02984100,0x903241629a29249a,0xe04551582eaa00be,0x4512890014da8a08,0x2190880106419b51,0x452a6d503804fd30,0x402f114c50415240,0x402c005800000b04,0xa000000058245000,0xcbac300ba4f6094,0xb04a0a50ca45,0x4a1d466151198200,0x208a083804e33201,0xfc00f1614c1db442,0x8a2ec0828ec0e641,0xda834e070381c0d3,0xb5069c0f381c8ba2,0x361a20b85760d38d,0x4708f66713b6d75d,0xae7400000c800000,0x1f00320320320064,0xcae98100029080]:=by decide +kernel
theorem a2:Q 16 [0x2498c98093191,0x402b884c8539b00f,0xe4d05d62165920a8,0x5960a690190c8001,0x6800190296586010,0x1f80c864320174a5,0x3c320174a53d2a28,0x13c3dfc160020114,0xae40019a400c00ca,0x6452007400dc0,0x75d7bf8088743a29,0xc8769bda543a887,0x51a052290cba0470,0xc8a748c3219019a4,0x29400003211019,0x640c30652a2961d2,0xeb2cd2cd294f5696,0x5274b3488e974a77,0xb66911bb236586ac,0x2e46080fc101ba38,0x1c08cf0395069ca3,0x728c1c23041a447,0x6bdfdd781c23b72b,0x6ba2361e11e11e57,0x322361e11eca88e1,0x799041476070233c,0xb395069b41c0e11,0x838460e541a5151b,0xaf028ba6e11e11e1,0x1e6446c3c688c97b,0x2b994924932b9ca1,0xa92492a89c0c4034,0x9128d8a3a9d4a9b0,0xb44e513b0d561b8d]:=by decide +kernel
theorem a3:Q 24 [0x172b9449a,0x634aa5573314ace7,0x185ae52a913ca4a2,0x8924915125949545,0x153101dc236a310b,0x5918156e16866d80,0x16ad350c0eb66d55,0xa6dba2d2d4eae794,0x954a29aa492a8103,0x3a892a954aa9794c,0xfcd45037cd572902,0xa02d4515312495e5,0x28a2492ab9480bea,0x249146c952557335,0x46cc573144ec4b95,0xca5573a46958ae30,0xb5ca5525794a2892,0x491512594d545133,0x102067040be8e070,0x3b5079c0e5183810,0x7911e07038476ed6,0xd34470bb4060edb5,0xcaec23db6b846ab0,0xc1051d81c0ed41e7,0x368381c23076a0f,0x381c0a26e2880c1d,0xb6b95d847b6c708d,0x5618092481200495,0x40941900249402ba,0x453408204f40c494]:=by decide +kernel
theorem a4:Q 32 [0xb95ca5573,0xa46958ae30b4aa4a,0xf2945124922a24b2,0x8aeb144cc4c8208f,0x410e8e0703b5079,0xc0e51838107911e0,0x7038476ed6d34470,0xbb44603db6b95d84,0x7b08f6b846ab0c10,0x51d81c0abb5079c0,0xda0e0708c1da83ce,0x70289b8a22301ec,0x76d72bb08f63847b,0x1c23558690a05063,0x6082954902954112,0x2a5620400701fc74,0xc10378041401411a,0x91a9255256289246,0xa4ad512491a6c2e2,0x98a98a88988d4e9b,0x12208073c9d24410,0x8380feb2a00ef80,0xcf869b5d061a0c92,0x4972895ce5124954,0x8944e06249128d56,0x171405a4aab0b44e,0xd5444e651b254493,0x324125524ac01240,0x7708949549549549,0x2b3a712012094510]:=by decide +kernel
theorem a5:Q 40 [0x23600,0xa7088000057800,0xb00008000604f823,0xd04050014e000800,0x800180002c0d6,0xa094a0128592836c,0x924d60b8a8a2a040,0x4fc51080b935926a,0x2f4e0baa8ac17551,0x50048a28a298c9ac,0x5c82c16720b924b,0x60bace4590171180,0xb1758a82c582eb15,0xc6162c545d61a2c3,0x45d45d7185ae5728,0x93616954aae66295,0x9ce30b5ca5522794,0x9453905a49245440,0xb4b29ccb1454c4c8,0x27de688b2d46d445,0xa0312dc0e040b400,0xed14532dc4596edb,0x5badc2eb6c370bad,0xb0d5cf292a945354,0x92550208f512552a,0x9552f299f9a8a097,0x9aa05f294f481539,0x5c5153152925794,0xa29aa492ab94810e,0xa249146c3714aae6,0x6a8d98ae6289d89d]:=by decide +kernel
theorem a6:Q 48 [0x451b516fb,0xc009f00b74824aa4,0x958024816e11292a,0x92a92a925674e04c,0xa0124944a72805ca,0xe512698d2a955ccc,0x52b39c616b94aa44,0xf2928a2492454496,0x5399628a989905b8,0x46d46216b2302adc,0x2d0cdb002d5a6e58,0x1d6cdaab4dd688f4,0x5ad96a7400000002,0xc00002c001800300,0x91600002bc001000,0x1e9825d000b00005,0x3800925000160900,0xb00024167b52500b,0x200b400c4120b8,0xae282828b8cc6492,0x6a2c141725171924,0x96c141709164c60b,0x596122c166315d6,0x1b8c2c5361a2c44a,0x4912894924921655,0x1225252631246c57,0x54482c5910a5b05a]:=by decide +kernel
theorem a7:Q 56 [0x49229c8b,0x3452493514182eaa,0x722a9cc8224a254a,0x4825ca9284064124,0x92a1129730152509,0x9097290942080492,0x511552e82edc504,0x17e2a4125024aa40,0xbf492a92a92a9255,0x1e9c099429482492,0x9ca01249288d8924,0xaae52ca246a35245,0x45416955ccd51b35,0x4ac5133132265068,0x8a8194510886565a,0x646472244dc8c453,0xa0bf191455a302ad,0xb4336da11569b960,0x75a23d16b65a9d46,0xa46a49256292a252,0x492b54951292469b,0xb8a4b89ed128d51,0x4951311a99564a9d]:=by decide +kernel
theorem a8:Q 64 [0x839c,0x106fa381c0ab81c0,0xda0d7070381e4478,0x1c0eb4d09da2301e,0xc76db08f61188d30,0xfb1c23d84724920a,0x8bace4592498116,0x4991175a741758a8,0xb15d151758aaac34,0x924a25ca4818e972,0x92a925524aa3d381,0x3297294e54500492,0x55288d9aa5cae524,0x81512351a955ccd5,0x1b355ca48a9c82e2,0x8a98a9991501c0cf,0x80a291d2388a3234,0x723b148a31226a28,0xc453bcf26aaaf20c,0xf575e555496af223,0x875e55e5464b5714,0xc3d8f557557778ab,0xbb4aa49248151254,0xd85a4aa05511a8ae,0x28de5240a892aa2a,0x38a26626418e0a2,0xe674503688c1b415,0x6db8460db688edc8,0xab4db6d8adb65a9d]:=by decide +kernel
theorem a9:Q 72 [0x6,0x421ea244dc0ef04,0x1bf1245147039226,0xcdaa44d441912311,0x88a7410703965722,0x23d81087a8914625,0xb69169a64c820841,0xc147607020e05022,0x822a04111440c053,0x30154a541fe0f749,0x2a8d5314924902aa,0x8924811624a2bac5,0x13313324920a0aa2,0xc924d05d6722c932,0x388bad3a0bac5758,0x58b15d151758aaac,0x3041476072055c08,0x2883903b5060aa02,0x2440c0602a9da0b0,0x118598182a211c28,0xb36d8462eda1a2e8,0xae175d1505107782,0xa2041d6da0d78ad8,0x72b72c0e56c336aa,0xd85106456cb65a99]:=by decide +kernel
theorem a10:Q 80 [0x1cf,0x26aaaf323e75e552,0x5aaaf223875e5585,0xf2230b39b8c2ef7a,0xabaaac3c55618215,0xf042ae8e070381ca,0x834e518381c08348,0x8f03688c278476e5,0x6d7446c3d847b657,0x33b08d2e5235282c,0x5fe6a972b941474a,0xa554bca67e6a2825,0xe6a817ca53d24810,0x9fa892054e417145,0x4c54a4944920a3a5,0xca5124826e944a0b,0x10028a0974b91450,0xa7a54ba428285162,0xfe858c9f49442821,0x2f145028a9246a0a,0x3ae528c9f892e52a,0xb94ad8424ea24ad5,0xc8614aae6d11a86,0x62b996c403b500c1,0x9f8213747038109,0x7e07036849c1c0e0,0x7038476eb447688c,0x7b6db08f611ec23,0x41ca2079d81c0e7,0x881dfb0a0baf0a08,0x47e6d450422f8505,0xd6a022440c0602a9]:=by decide +kernel
theorem a11:Q 88 [0x10436e086fd1c0e0,0x410702b0a084bc10,0x503c822204180aa6,0x492414116492682c,0x93222eb0dd6162eb,0x4e82eb15d6162c57,0x4545d62aab0c1043,0x6e086bd1c0e07020,0x82a8381dae141041,0x40f2088810602a9d,0x834f85808466c0e1,0x66d6d16a22cdb611,0xed85d15c2eba2a19,0xf4510cbe472391dc,0xa391d6835ed46de5,0x476a8c068e474223,0x472a234c3a391451,0xd5145151a28a8d1d,0x5151863c30e885fd,0x14503688c1d6a8c1,0x56db8460db8476db,0x688f036e09db6ed6,0xdb44715b6cb53a92,0x352a8d4aa48a8972,0xaa61d7295e52a95a,0xa246ab0b5ca2688d,0x30e8d86e30b4aae5,0x134268d86e30b8a2,0x7627410bb8216f47,0x381c23079c0e518,0x38106111e0708c1c,0x23b6d1180f6dae57,0x611ec23dae11aac3]:=by decide +kernel
theorem a12:Q 96 [0x4b9495,0x4a29aa5cae51a954,0xaae66ab99aae5248,0x151240a56720b8a2,0xa62a79e4d555e75e,0x75e5525f2af223e7,0x5e55e4466e30bbde,0xaaeaab0f15586082,0x8ec0e541576a0f38,0x1b5460e0708c1e70,0x8c1e70381c2344d1,0x1e11a2688e16888c,0x7b1caed72bb08f6,0x3846aeef63846ab0,0xf9e4d555e75575e6,0x125f2af223e75e4d,0xe4466859f14c3d8f,0x157557778abbb041,0xd103cec0e050381d,0x6e14175e14110fcd,0xaa079c282eb06207,0x904440830154879c,0x39e1c7c0e0703cab,0x834e0e0cb885f022,0xfc0881c3fe1f7c0,0xf21b785e043df81c,0xe7063e0c785dc13,0xe5379edb5db00ff6,0x7ec15f0f3bddc1,0x8b067f077c32e0a0,0x9b837dccf105fcd2,0x9bcf03819b541d73,0x6d06201b801e055d,0x3a8822307028e11a,0x336a91551b4461cf,0xc1c77bb831229146,0x2455451891462299]:=by decide +kernel
theorem a13:Q 104 [0x92633069e,0xb059c82e6b242d8,0xa08b39058b39d617,0x2682e348b15160b1,0x5166a2c545924d64,0x9a0b059269a8ba8c,0xc59ceb20b059c82c,0x586eb0b160b15166,0xa2c84589729540a8,0xd4d524b949451240,0xa9c82d28a28a2a62,0xa52492e62492e506,0x7e25125523528a24,0xa28804b94b94a29a,0xa492ab065d44903b,0xd45416955cf29b9a,0x822279aaa794a7c5,0x1331332452488c52,0x116282414182eaa4,0x22c8a2a944994954,0x924aa5ca51249449,0x68904811620125ca,0xe524811625cc2987,0x5ca50a40c2235128,0x51a955ccc57295b0,0xa9080e03100c1403]:=by decide +kernel
theorem a14:Q 112 [0x124814a7292494,0x5120e7a492e6093e,0x54a8025ca594571,0x85a48d5838ea25ca,0x4848f047f1529651,0x5d62899899492054,0xe7511ba4b94902a2,0x481087a9cea94514,0x515315292e52a8d4,0x94512e5729256a89,0x2ab946468d86e30b,0x4aa4543718a27627,0x525ca551a928a25c,0xae52e52b544955ca,0x32346c37185a4888,0xd43718a27627572b,0x95cae52481512552,0xa955c821b71429f3,0x55ca552a955c8223,0x1412f3540be529e9,0x20ff53905c51531,0x53cf26aaaf323e75,0xe55555e436e22fd7,0x94a7abc841c1ee6e,0x30bbdeaaeaab0f15,0x586924aa3572922a,0x2492ab94837ea978,0x92451b0dc52ab944,0x468d98ae6289d89d]:=by decide +kernel
theorem a15:Q 120 [0x124a24b941e7,0x492a92a972925609,0x9e04ca5128a20125,0x12e5077d28945124,0x8d825f8132024b95,0xca49026a8972a895,0xd7292408b12351a9,0x55ccc5729226a86e,0x3144ec4e820e056e,0x72323d81512312cb,0x69169a64c820a3b0,0x381e76a0f381c0e0,0x708c1da83ce07039,0x1e708d135191bbb5,0xdb5caed23d8e91ec,0x748d561ae5728d5c,0xe91a552a92bca514,0x49248a892ca2bac5,0x13313331931d6482,0xc1758a8bac56492d,0x82eb391759cc88c1,0x71198b88cef71516,0xb8c545d62a2e30d,0x17186f30be4d11ba,0xaaf3af3af2af2af2,0x23e75e4de4466e30,0xb5755755587aaac3]:=by decide +kernel
theorem a16:Q 128 [0x822306d,0x4703819b540f20e0,0x4114b831020e408a,0xc40f2888810602a,0x90414760720559b5,0x40f20e0415102083,0x10aa612206030154,0xa49549289240a539,0x4842e91a92e62c9e,0x54a500494b2a424,0x78a16d295242a889,0x485107a8972b985b,0x828785b44cb83154,0x9417102d214511f8,0xa08ab9428f494881,0x608a0881c1593830,0x51438a08cc18289b,0xc5140a28bc8bc8a2,0x899c49e08a08cc50,0x451445fcc2c5e7a6,0x27f593aa0aa2f20e,0x2289df94a7822822,0x8221f0ff87dc5045,0x450423fd3e994de,0x608208204f04100b,0x805800b058148080,0x174800b1402c01,0x48143de052291482,0x417835cc13780284,0x191828ec0e079da,0x83ce0728c1c0e079,0xc23079c0e0708d1d,0xaa26a323776dae57,0x691ed23d8e91aac3]:=by decide +kernel
theorem a17:Q 136 [0x8d48d5524,0x954ac5154ca49255,0x736a8aaa52454371,0x3da651a958a2a999,0xaa3532ac353a9729,0x2a94539d524aa045,0x2ea205ae5252c162,0x5f294f48151505c,0x5153152925cf2945,0x39d525ca4815102d,0x2057339d528a72b9,0x8a2a62652e525528,0xa6a816b95ca552a9,0x55ccd52b3540be52,0x48151240a9c82e28,0xa98a9e79355579d7,0x9d795497cabc88f9,0xd79579119b8c2ef7,0xaabaaac3c5561820,0xa3b0381da83ce072,0x8c1c0e079c23079c,0xe0708d1daa2688e,0x16888c07b6d72bb0,0x8f63847b5c235586,0x8e070a5d2c886c14,0x41c083853eb2b81d,0x8a60a7b4db6db6d8,0x1c8a29eb62b41890]:=by decide +kernel
theorem a18:Q 144 [0x92252a8d4a,0xa48a8912aaa52ab9,0x4ad51234931a34d8,0x5a551289aca362b2,0xa5572888d1b15c61,0x6958a26627456f11,0xb51425bacc08b74c,0x2da2eb6a16516bb8,0x1d688f6b56545aee,0x42d41235246a8904,0x4a4aa46a4aa4959d,0x381320242af40249,0x2894e5002af08da8,0xf8c5a03168385a19,0xb45b96075badd688,0xf6b6dd90a9c6476e,0x9ce9e0a204020845,0x9d81cb2b362b2a0a,0x22307005e6a208c4,0xb02a440cd326454e,0x11b5142d018b4156,0xe015a6e581cad375,0xbad11e9ad44d96da,0x90228208a0a552a5,0xd240a5454a830d15,0x5208a0e14f82283d,0x3053041041041041]:=by decide +kernel
theorem a19:Q 152 [0xbbd18adc,0xab6db62b4dcb03b,0x4daab4db745b4b53,0xa88223045aca381c,0x8cdaa45506d11822,0xe7c2df00c48a4518,0x9154151028c45322,0xd708da88f180a204,0xb5c236a2a001440,0x8088b3ed45616801,0xda15aaa291b55aad,0x351d6da8ab5546d5,0x1a311b65a2c708da,0x8a285ac8c0ab6dc2,0x316866dcb03ad9b5,0x569bad11e8b5b2d4,0xea4894aa352a922a,0x244aa6344a552a95,0xaa246ab0b44a26b2,0x6346c5654aae6628,0xd8ae30b4ac513313,0xa2bf08da8a285ac8,0xc0ab6d0cdb688f0b,0x4336da016ad372c0,0xeb75a23d16b65a9d]:=by decide +kernel
theorem a20:Q 160 [0x24894aa352a9,0x451225531a251ab9,0x4ad51235128b28d8,0xaca8d5ccc51b15c5,0x30e958a266275249,0x2ab94b031254a557,0x2968544a146a48c2,0xa42034aae662959a,0x201e403191d10cc8,0x44156ac110ca3002,0xd226e581c919b148,0x9b9111e916453b11,0x4ea5ca4aa514d52e,0x5728d4aa5573355c,0xcd5729240a892052,0xb3905c5153152082,0x8ec0e076a0f381b5,0x460e0703ce1183ce,0x703846888f6289a,0x2385a22301ec76d7,0x2bb08f611abb1c23,0x5587b203022dd6da,0x31f8ad0144080bb7,0x4594e2ef173a22df,0x4ad02cf655ff862e,0x30f183aa5c5fe85a,0xe68bdf015386576e,0x58f960702ff0aff,0x27ca7a600f8adf0,0x2059e02b6d8a2298]:=by decide +kernel
theorem a21:Q 168 [0x92e52a89494512e5,0x729256a8912698d1,0xa955ccc51b39c616,0xb94aa454e658a2a6,0x275244a4aa5528a2,0x4a94aae52b5448d2,0x4c68d4916545654a,0xae6628d8ae30b4ac,0x513313a924124112,0x11292a92a90b5d44,0x11292a92a92a95bd,0x381328204a492894,0xe50092252a8d4aa4,0x8a8912954aa55216,0xbf4e2652a8944d64,0xf68d8aca955ccc51,0xb15c616958a26627,0x51a912aa4aa5528a,0x2492ab94ad512349,0x31a5524545654aae,0x6628d8ae30b4ac51,0x3313a824aa4b9802,0x4859e804924aa46a,0x48d8ab78132944a2,0xa80491a9546a5528,0xa25caa6344a55729,0x5aa24aa251651b15,0x952ab998a362b8c2,0xd2b144cc4e8c8e4a,0x219908836ab56088,0x65224a219489b960,0x66c5226cd8a44dc8,0x88f451688a76229d]:=by decide +kernel
theorem a22:Q 176 [0xc8e510181b6,0x2c02449443291372,0xc0e48ab362913723,0x23d22d1188a7524a,0x24b942ef492a92a9,0x72925674e054a492,0x8a2012492ab94b1a,0xa2492ab94b031235,0x1a9226a8680d2ab9,0x98a56289d89d46a4,0xaa551ab94a28924a,0xae52b5448d48a362,0xa954aae66a8d8ae3,0xb4ac513313b2492,0xa0f22eb39164926,0x45d6722c93222e3,0xd175771b05d62a2,0xc576545c61aab0d2,0x894944a72920925,0x14485ce924b98337,0x8152900972894aa5,0x14e7185a491ab0b7,0xd44b9490cbe0c9e2,0xa52ca732c5153132,0x92257294539d446e,0x925ca48151240bcd,0x4e654a28a28a98a9]:=by decide +kernel
theorem a23:Q 184 [0x451,0x46dca97585c53d85,0xd85b10a0821d14c2,0x4124aa4144822525,0x129ca0862e112925,0xcc593c0a94900904,0x994e92197c482400,0x4861e11297297297,0x3067f02a424a2525,0x4194e3274124060e,0x164e0ac9c67e8ac9,0xc0a908df4c66e8f4,0xd1a82a5de6b274af,0x4d1ab274aa5164e9,0x90011463ea9717f8,0x23a629e98281141e,0x983d329820f4c000,0x29000a4000002f,0x7001600a40a4014a,0x5938010446472886,0x646055ab044328c0,0xb489b96072336a9,0x1372323d1646229d]:=by decide +kernel
theorem a24:Q 192 [0x46039915,0x1198200301141070,0xd5c6660adf057c58,0x530769a2145170bb,0xd3c5c08d3c1b51c,0xe241a76a0d381c0,0xe072a0d3b5069c0f,0x223c0e26d7446c3b,0x4170aec1a75b9911,0xb0f1399c4edb5d76,0xba47b5c23480a0c1,0x414aa492099152b2,0x1a2aa40070d1e21d,0x30412f014c504028,0x301482412482642,0x254342242c804829,0xe814c2080482201c,0xa5f0761511982080,0x41c347c282055f82,0x7f850cb070d06185,0xc2e0411a38160a08,0x205828110f18212f,0x60298a080500602,0x92352a8d4aa5144b,0x954c6894aae52b54,0x49544a2ca362b2a5,0x5733146c57185a56,0x289989d191d10cc8,0xc0ab560886518194,0x89b96066c519b548,0x9b9111e8b446229d]:=by decide +kernel
theorem a25:Q 200 [0x65b,0x407646d4434e8da0,0x14fad45115145148,0xa4768d828828a091,0x4451bfa02c714102,0xbf172201d1b58544,0x6608201070ddd654,0x5040dbf05dc50530,0x709a0c30b85c36f0,0x8da8a285ac8c0ab6,0xdc2316866dcb03ad,0xd688f45ad96a7524,0x4a551a9549151225,0x531aa52a954ad512,0x35585a2513593da3,0x62b2a5572888d1b1,0x5c616958a2662751,0xe5561511982080,0x41c36759514102c7,0xc177c282983b0d7c,0x4d06150b85d869e0,0x8d7c1b51c0e0708c,0x1e70381c083088f0,0x3ad11eb76b69a238,0x5da03076dae57609,0xedb5c235587cf26a,0xaaf323e75e55555e,0x4470ebcaa6c2f137,0x1bdf3a9baaa7bc55]:=by decide +kernel
theorem a26:Q 208 [0x101d41c0820030,0xa60e808a28228385,0x411411db806917b,0x821ef05020a22aa5,0xd0bbc503af42823a,0xf00a31616b215a08,0xb6d11e0018016ad3,0x72b62b4dd688e2d6,0xcb53a3a74472f6a3,0x10b15a2cb6d11c56,0x9a2da0396c42cb62,0xb4d451145164b6a7,0x72edc74e08c2e1cf,0xa1738a8e4594e91b,0x472f871e30e1d0b8,0x2288b7d1151683a2,0x8888c08844544545,0x1591198381056072,0x3852f91096f0769b,0x6db6db600e428201,0x70d1c5040b5f06d,0xe2ca8a0a60e11683,0x400b595170b25c99]:=by decide +kernel
theorem a27:Q 216 [0x120283,0x5492099152b21a2,0xaa40a0e1a3c1474c,0x1117c05314100a00,0xc05249244ae7286a,0x652491289c0c9500,0xd244a34d85c46c94,0x69b4ea54d85a272,0x86a271ac98d1b259,0x61b8466a61c1040a,0xc141050160b81c0,0x8cc80699b540f206,0x3e0887c180a62820,0x140180a3850aff14,0x154ba18b8a38f028,0x31b485dab1410083,0xa2823c740f228a,0x61e0883c11414c5,0x80450450470e05,0x636a6d4502c172a,0x5f0a08f1c6645065,0xbf819b51411db818,0x382207060298a080,0x5006038038114100,0x8a0854be0ffe54be,0x1432c1c36d306768,0xd8c2ed760138b810,0x552e39fc0e6418de,0x76a094d52ea97c0,0xe6418ded411dfe07,0x3cd52e2ff14f87df,0xdfc6eedf72982bc,0xa60fb80ff9e7b6f7,0x15f3386cfb5c357]:=by decide +kernel
theorem a28:Q 224 [0x42f228028a2ae50a,0x8a628285828a437b,0xc0028a451411dfac,0x9c513b8085e45145,0x150e45148a290000,0x28a4242a298a0a16,0xb391451411dbac9,0xc51378a904b94945,0x4043af0112972925,0x524ace9c09909728,0x492539012492492,0x56252508943a7412,0x492a92560f9d4942,0x252e542424104824,0xc6c11f38a920901,0xcf8cde24a1492239,0x751129243df49583,0xd788949234d85c53,0x144a35451446a655,0x8924994ea0f7c241,0x71e820879e804,0x865ea4a024194e3d,0x74824070e3cf193c]:=by decide +kernel
theorem a29:Q 232 [0x730be4d555e533f,0xaf3af2a92f911f3a,0xf2af22337553bc8d,0x561c2f591901c122,0x38243f470233c0ed,0x41e7039460e11820,0xf223c088f038476e,0xd6d34470bc23db51,0x1a9df2b84623d846,0x231ffed708d521b8,0x20a3b0233c0abb50,0x79c0da0e11838460,0xed41e7038144dc76,0x223cdedae5708c47,0xb08c463efdae1188,0xc7ef248080a49181,0x41620a4279249a8a,0x81416a10bd0b2c0,0x4120f80850284149,0x1c924d7022c16592,0xb05848a13920a88,0x8e46407160b05828,0xce4228ce122ab859,0x74213c924c7022c1,0x6592409c160b0909,0xc82da23118ffc582,0xc09e82bae0aeb848,0xb859704c83fab20b,0x903e47ab53bc8f57,0x2385eac46eb91901,0xf56237588c7feeb9,0x18cc463f75188c7d,0xea391ae1e46c391a,0xe1e46c34851e7882,0xc6c58096e2428a05,0x150ab949054c5cc8,0xac40b0050478f101,0x9f8a28780a700b05]:=by decide +kernel
theorem a30:Q 240 [0x523492352a9,0x65128525818ea01a,0x851aa15a15214a14,0xa9b0b98e91a01c32,0x1d616a691a524514,0xa9289549492a842f,0x905233c40824578a,0x7320aa4809048000,0x480802412090482,0x41248058a54a885e,0x240108be00029a,0x489e8004ae42028b,0x92160b88b05233a1,0x65160a45fd888e28,0xb05d451418096e0a,0x28a28a42714540b0,0xb00000b0002c122,0x80002c0001609160,0x32c90dc02c120b,0x31a001614bc8252b,0x14a190598c502ea2,0xe2b9e525529628b9,0x4972ac2d02447517,0x2954aa554bca67e6,0xa2915e6a817c913d,0x20542da54f30120f,0xa495e5256288d492,0xab946a21fa892451,0xa9546f29b9aa366a,0x8d98a4e9b1120bae,0x572955ce91a552a9,0x2bca5cc51249548a,0x892ca6a932acc40f]:=by decide +kernel
theorem a31:Q 248 [0x127d29e497247,0xb0d29f0b4a7eeec7,0xbb4a7921c8fe93bd,0x91dd26b8761c924d,0x616c504582eb3992,0x6b0b62822eb399ac,0x598aa972378b3514,0xa739cb3873175735,0x176a2919f7a2ea2e,0xa8e05607020ac0e0,0x76c0edb4daedb6db,0x265144554bac28a2,0x8381db4c12045041,0x1414aa54ba052a2a,0xe50ab9062a2aa411,0x41c46f0450450411,0x4104139820820824,0x57041051c0e4b028,0xe0410711bd657038,0x1db03b639ed36bb6,0xd888fb6d9328ac0c,0x58139c4887e82492,0x41291a5905ab4923,0x525525ce05434265,0x249049720a539081]:=by decide +kernel
theorem a32:Q 256 [0x2937c5545149ae8,0x8228348a08b6933c,0x5541918aa8388bab,0x4504505d6230457,0x5822834db6bac504,0x104175bac8fe0d34,0xa263a5512fd24902,0xa205a852aa14a822,0x31756a149022bae4,0x38a40d2a72815153,0xd8c1a6904147607,0x320ab8460ab81b41,0xc0e11834e1182ebc,0xe05137144460307,0x8f33a478dd84623,0x23be1188f08c4693,0x49248219044a4925,0x524ae05494265225,0xba0000012dd53553,0x5591ab8c2d54a7c2,0xac2a88dd78a61e1b,0x19a688c966e30b35,0x27233646c3618249,0x9000a500012008,0x4a74090482412498,0xc02c52a544af000a,0x6924fa004084253c,0x924c08b059613240,0x9c164842720b688c,0x46487160b2c2426b,0xbd0509c165848b85,0x9732133da2512924,0x9022c48944a85120,0xb2894928a42134a5,0xaeb7591fe2054501]:=by decide +kernel
theorem a33:Q 264 [0x4924af39449248,0xd4ae062491a8dcca,0x8aaca264d61cc51b,0x314c9ac3ccb20828,0xec082ae381c0e070,0x34e11830e0703994,0x708d1351d41d23db,0x1c6c8d70fb2b2385,0xe559d2391b0d2a51,0x7287a551a9546a56,0x6295492481571895,0x4920458920555394,0xa8a95529e0d34a7,0x5a552a6ae1d2a8d4,0xa83234aa49240a56,0x2aca49022c40b481,0x5545502a2a554a78,0x34d297292283a552,0xca250f2a159460c5,0xa56b2a2a9428dc2,0x305d73150e51330e,0xef32ca552a924902,0xa24a9a4ff4a82a88,0xe0de958ae30b4aa8,0x79481162481a52b3,0x901a05454ab63069,0xa548d2492352b944,0xa149597031285285,0x1b995155948e2661,0x61cc748e62998587,0x9964127b824ef470,0x381c23055c0e5183,0x8105d623c0e0708e,0xdc23b4d11939ed11,0x83847b638dd84623,0x243e1188f08c47bb]:=by decide +kernel
theorem a34:Q 272 [0x48028816,0x80d028d152a8a980,0x22db6da00201141b,0x41b5d60836bac049,0x249541259054a492,0x55291a4ae0545426,0x520920a911040285,0x2a8d4aa352a0d323,0x4ace714aa552e524,0xa9ca55248116205,0xa40d2a2a815152aa,0x53c1a694aa552492,0x5440b46a552a694,0xdd2a0aa234ace714,0xaae52408b394aa40,0xd2a72815152ad8c1,0xa694aaa92a902a24,0x948d024f716225fa,0x283a551a8a5eaa51,0xc1118a52798a05ba,0xca3e9034a9ca0545,0x492dc93e0d34a352,0xa8d4a83234acc52a,0x95552481512e5240,0x8b1240d2a7281515,0x2aa53c1a69492bca,0x48a89245074aa44e,0xf26bc4922ea361b8,0xa46a35111a36628d,0x4544e9a49745d754,0x29546a57332361a5,0x62b8c2d2a95495e5,0x2ca2492451892cca,0x8aaca2655247e659]:=by decide +kernel
theorem a35:Q 280 [0x241252509249,0x2542656054942a46,0x41129137d0411200,0x24164112924925,0x524ae05494264209,0x131d041120000241,0x2086492541525091,0x2fd0411200002412,0x49509229fa492a91,0xa92a92551e9c0990,0x104a253941520285,0x2a9534969546a574,0x8d2b39c616954aa4,0xaf292ca249245189,0x2cca9caca2a554a7,0xe6591b2830211402,0x2195060723362913,0x623ae46244d48aa8,0x228ba954aa49240a,0x891a9546a54111a5,0x6738c2d2ab949022,0xc49034a9ca05454a,0xb63069a4a7e3228a,0xb4606db70455a6e1,0x81d6cd8ab4dd688f,0x5b16b4476db6da03]:=by decide +kernel
theorem a36:Q 288 [0x480002404,0x20002900114005,0x8245200000643208,0x482412190c8a493,0x18058641945a4000,0x4500065928fa00,0x201092410492415,0x39292844a492495c,0xa92854a45174104,0x4800009249265652,0x554a4924ae064a8a,0x9e92469a50f8a4a9,0xd4b28aa24d3de659,0x49d6732ca4924995,0x945552924953818a,0xa25248d34a6f1495,0x3a900f28aa24d3de,0x65949d6732ca2324,0x2820820e2a3ac68a,0x94ff13df0a0e9a6,0x2538a341b6cca492,0x4995949552924953,0x8192a25248d349cf,0x94953a96515449ab,0xbccb293ace659492,0x4932b292a652492a,0x7032544a491a6939,0xe292a751ab28aa24,0xd3de359499a708cd]:=by decide +kernel
theorem a37:Q 296 [0x24924,0x12c827dba4925524,0xae0545426522afa0,0x1122040255249240,0xa892552a81575539,0x4aa49022ce52a945,0x10293203069a4abe,0xa9aa9aac8d5c5585,0x585511baf184d344,0x64b371259b2334d4,0x992dc4f2361b0c00,0x240c0001900,0x90190033810002ab,0x8148419000000100,0xc8640a5d3d88caa,0x524888001940,0x32cc055765d65d65,0xd61b294f91b20364,0x6c80f76ca53c46e,0xb75d7526ea4c4693,0x75d49a4e46ea4824,0x124112014112924b,0x90455250a948a5e8,0x90060a0a341,0x4b2199524a283480,0x7151e2079e982527,0x8282812578210041]:=by decide +kernel
theorem a38:Q 304 [0x140058000140000,0xa0005a0872dbe4e7,0xca0d5f798dbad560,0xa28a400000282f2,0xf1414bf8256f0507,0xd3e5827306360dac,0x29001141,0x9b6bd4835ea39a8,0xd836b490482491a9,0x339494248ace8241,0x12b044a006492492,0x65652554a552492b,0x8192a01a491a6939,0xf292a652ca2a8935,0x7799652759ccb292,0x49049159d6414abd,0x2492a908d25702a1,0xa13ad2482455f482,0x2ab82b94924b2363,0xa994924234ae0624,0x91a8dcca8aa46a37,0x28993587a468d4ca,0xb9965159d249211a,0x572894292c088e16,0xd00d250a361273e8,0x54552851b944cc3b,0xbc23d234038708e1]:=by decide +kernel
theorem a39:Q 312 [0x600889a9fc36,0x1b53793be661b000,0x40a400002286,0x406402c80c8a4106,0xc4e14c79a1b363ee,0x6939e46e6f000000,0x52000582280400,0x144d06d29fd06d29,0xbd137c1b580a26b1,0x70d86c36a6f26bda,0xf008502a20a28840,0x100840b22a2886e2,0x76ac5ed813dab17b,0x54df6933edb58000,0x4000520005a1400,0xa2694fe83683694d,0xe8aee0dacaeea9aa,0x9aae2ae2ac2ac2a8,0x8dd78c269a233497,0x8c2d362337135878,0x88d860000100000b,0x5208a0289a53fa,0xda0da2afa39836b]:=by decide +kernel
theorem a40:Q 320 [0x40,0x1608a000a26,0x94fe83683694de8a,0x2e0dac0000001000,0x2c11400c80590,0x1914820d8986d50e,0x686cd5379a50f91d,0xac00300006400c82,0x280a2694fe836836,0x94de8a0fad600000,0x81480000450032,0x164064520836270,0xa63cd0d9aa6f349f,0xf23b580000002052,0x11400c864164,0x321914820164326c,0x4e14c79a1b354de6,0x961c476b00000004,0xa4000022801900b,0x2190c8a4106c4e14,0xc79b027354de6c1b,0xc47330000000c820,0x2a26950e8369,0x4de8ace837ad780c,0x28a28257f00b2082,0x82082b44f2a1c36,0x1bca6fc4f7d33c1b]:=by decide +kernel
theorem a41:Q 328 [0x49048,0x2c82252492a96042,0x652e504112001011,0x72111c64c8b33d03,0xa2add56f8b1e86c5,0x6f986ca884e17015,0xdd924924a292a252,0x4921649512924a9b,0x14951290aa4a89ca,0x2a8992a05a162162,0x4bba5dc12bf82082,0xf2f40e6de667aa5f,0xdc73c547d1bdee4b,0xb8897f667a93d49e,0x7329fb57d49e0000,0x8148000045003,0x2016406452083627,0xa63cd0d9a7334a6,0xf23b58000000a000,0x91600a2694de94f,0xe8368368a5e2c9dc,0x1450c8ac9f00806,0x58228257f14514,0x506260963c158bf4,0xc360a9bc1293836b]:=by decide +kernel
theorem a42:Q 336 [0xc1011353fb,0x91c3659739d6c369,0x48a2952492524a95,0x3052d7c40825a78a,0x2a032417242c160,0xa5af42ca2cd8b3e2,0x8b05d20a2e145145,0x1502d73ca4aa5144,0x92550259f5172954,0xaa554bca67e6a296,0x9e6a817ca53d1281,0x539512a798a9492b,0xca51449255729165,0xd448948a361a92ab,0x99aa366ab9893a6c,0x4eae5728954c6b9d,0x234ac57585ae52a9,0x2bca51449248a891,0x2b28aa8932ac4c82,0x59f04b2e8e0703b5,0x79c0e5183810791,0x1e07320e11dbb5b4,0xd11c2f08c1db6b95,0xc2311ec23dae11aa,0xc30414760702aed4,0x1e70368381c23076,0xa0f381cc8289b8e1,0x183b1db5cae1188f,0x6119a93dae11aac3]:=by decide +kernel
theorem a43:Q 344 [0x249241,0x291e4112924954b0,0x2a4a132901104100,0x148d2492a9651249,0x60622524a4714490,0xf63a22647816a4a,0xb32ca428336a2829,0x5490295494868aa9,0x41c5c7881801628,0x410418a02883921,0x5119820838b8eb2a,0x283b0a29046d36bb,0x6150b85d2042482a,0xad0926c5bf405885,0x5442664100124920,0x412dba8902a36e2a,0xe7b0b5f0e79e73d0,0x5145212ee0400b0,0x504b6e2c1450626,0x96fc192ff4dc8e0,0x969c13982b1fc061,0x451412db80690450,0x410502b44f2a1c36,0xe47c59fc73d5bc1b]:=by decide +kernel
theorem a44:Q 352 [0x45071,0x77c218599155a1b0,0xaab7c5d7426c8665,0x172ca815d000a28,0xa401417978a0a5fc,0x12ef8283e9f2c159,0x831b06d62c141797,0x83050625dc12e782,0x8104180e6de55aa5,0xf9796780ff8b8f94,0x2e9249729652554a,0x495496064a894925,0x629282f06a9489da,0xa8aa255ca4b2a264,0xb99da25dc46da73f,0xdf56607755fa00a2,0x8a425dc0000a0973,0xc51414bf825d7050,0x7d3e582b3040de0d,0xaf020614504b9e01,0xa4104105039b7939,0xebc75e3e59e033e5,0x5e5e3e0806dcdfd7,0x8ebc759817d56bc7]:=by decide +kernel
theorem a45:Q 360 [0x297700c4d50e1b0,0xdacc18f5b0d80ef7,0x53f86c3740f733d6,0xc3692092aa4a1019,0x4924a844a4ac054,0x942a424577480410,0x804124125549420,0x3209249508949580,0xa9284c848aee9094,0x2080481924424d64,0x82c4bd0920aab782,0xca212ab782c11d41,0x9124924a25dd2ee,0x9465c897cf67b0e6,0xa9779c65a5dc46da,0x73d57eabf5982fd5,0x6abf4924b94a292a,0xa524a9292ca4a894,0x9256292aa52566aa,0x2baa26292a261a99]:=by decide +kernel
theorem a46:Q 368 [0x2,0xa4114001941,0x64d8986db5e686c,0xd599a0f791ccc105,0xe7170a92ee044d06,0x1b0dacc1deaf799e,0x4204bce28a01645,0x4bde8140820e89e,0x54386c3796781cf9,0xb5fa660979c01135,0x3f86c36b306f86e6,0x78bce0221164228a,0x8d28a20d21b89da,0x1bb531f6aced06bd,0xadafb66600000100,0xa400044000190840,0xc9b138531e686cd6,0xc39aaf7d6660828e,0xc0e055d882ae06d0,0x7038460ec4175e07,0x289b8a22301e11e,0xc23c6ec23d8e11e1,0x188d8610208d8028,0x34828034e89e41a,0x21bcb3c0cfd33c1b]:=by decide +kernel
theorem a47:Q 376 [0x3038,0xb1353f86d91eb309,0xbccc3628a60f4bb8,0xa2abfc514504a60b,0x6dc153ff8c360acc,0x1097821bc60757fa,0x28a28828a28a2cb8,0x9da1bb54ff6aced0,0x93db33b436051432,0x4148a28a0c4c12f,0xf8283e986c159821,0x1f06660009770008,0x1608a2825ef028a,0xc4c12fb8283e986,0xc159821170563e01,0x4005004034e0de4,0xc7a2d0fcb3c10fca,0xf7d3304020504504,0x5081410401650059,0xd13ca87443796782,0xfa67a6600000001,0x148a0289a53fa,0xda0da59a07f8333]:=by decide +kernel
theorem a48:Q 384 [0x6,0x4038514504c6e01,0xa4104180820a0744,0xf2a1c361bcd87c62,0xfd5bc1bc0111353f,0x86c36d87313d6c36,0x98bc1313a381c0e,0x1183ce0728c1c082,0xeb11e07038476e11,0xda688d30f688c060,0xedb5caec2311987f,0x611e1188d87cf26a,0xaaf223575e5525aa,0xaf22375ebcabc88d,0x5ee6e30bb1f3aaba,0xaac34c3b89f111b0,0xc01451484bb80040,0xb1413078a28a0c4,0xc130b8283e986c15,0x9820970563e00000,0x100289a53fa83b,0xa0da59a0a782b1f0,0x6070000580194,0x280a269068368369,0x66828f3358fe0450,0x413038a28a0983c1,0x410410744f2a1c3,0x61bcb3c13fd33c1b]:=by decide +kernel
theorem a49:Q 392 [0xc008986c36a7f59,0x867eb61b04105e7c,0xe0413278069cb64,0x6261b0da21b45668,0x865d1ada21b181c6,0x470082a26a870d86,0xd6618fad86c020a0,0x44d4fe1b0dacc30,0xf5b0de4044d4fe1b,0xdacfc2ff5b0de04,0x38514504c7e01a4,0x10414083a27950e1,0xb0de59fe0bbeade0,0xd8c0811353f86c36,0xb3f0b7d6c3600000,0x81480000406400,0xca08326c4e16bf9a,0x1b3567e6859c4733]:=by decide +kernel
theorem a50:Q 400 [0x104089a9fc361b59,0x875eb61b04cce036,0x5354386d661cfad8,0x6f004cbe0995c6d9,0x6c8a5bd2df35f443,0x68b95d10e3a2e3f4,0x58ee000da5bd4fe1,0xba0bbddeb61bc011,0x451402082810736f,0x4d9d10de59e14be8,0xe3e50be4bb805011,0x34c786da5eb30dfd,0x6c3608230a28260f,0x4100d20a00a00d3,0xa27950e1b0de59e0,0xdbeade0de08089a9,0xfc361b5986beb61b]:=by decide +kernel
theorem a51:Q 408 [0x30392ee2261b5438,0x6d66217ad86ccbe2,0x810506414d3e0505,0x8a28a28313056608,0x6c361b0441e0d6c1,0xd8a08008a28a083,0x20a6970282c51503,0x1304d5e086c361b0,0x5660d6c10d995c50,0x6a780a5dc1829a7c,0x1829a5c114514506,0x260d6c10d86c360a,0xcc1103821b041152,0xee28297704104104,0x104afe0e89e543aa,0x5c3796783ffa6783,0x628a677333822822,0x822a5dcd1e977045,0x453438228264731,0xf82096dc104104c6,0xe1b8999feb61b0d9,0x1bd6629f0fb86c37,0x8cee044c361b0dac,0xc3cf5b0d83378898,0x6c361b59877eb61b]:=by decide +kernel
theorem a52:Q 416 [0x1cf26aaaf3af3,0xaf2af2af223e75e5,0x5e4466e30be75575,0x5587aaac3e793555,0x79d55d7957957911,0xf3af26f22337185f,0x21357555878aac30,0x140a4005805,0x8a0160160016002d,0x210e627c9b3f90da,0xa1be5b0f33ad802b,0x27c002005c141307,0x8a28a0c4c1363830,0x77e986c1598222f0,0x563e00a05a40a099,0x3d2ee00103228a28,0x313050609afd56e1,0xb05660889c158f80,0x20520000114,0xc8641643219148,0x20d89c298f34366a,0x9bcd35b88e67cf26,0xaaaf3af3af2a9ef9,0x57911f3af2a98f91,0x19bac2f9d55d5561,0xc2f5558628a28a28,0x4bbc045045045145,0x14506260d6c153f8,0x6c360acc110f821b]:=by decide +kernel
theorem a53:Q 424 [0x10410,0x4504136382ab7e9e,0x70a09c9c1c67f04,0x506660f4fa608208,0x208271f041046608,0x2707377e07039907,0x2a0d381c0e0756d5,0xf5b072a0d2a87c0,0xe2ffaadd56e71755,0xbbbb16ff6cae6762,0xc7e54e1f0bcee659,0x677162670741,0x86c36b3133ac7c19,0xbc000589a0cdfe1b,0xdacc4beb1f00000,0x401480002c1140,0xcc802941065589aa,0x1b3436aacd512bcc,0xeb62814037b83338,0x6db6e6ef4186d662,0x4f58f800cbe01b7c,0x24b7a72ba41a4b7a,0xda123bf9dc7e0dc,0xe0cae6df4b79b5d0,0x6eb70db95c47f15f]:=by decide +kernel
theorem a54:Q 432 [0x2e794954a,0x29aa492a81357a89,0x2a954aa9793b7cd4,0x53aba05f294f4815,0x3951454c54f3c9aa,0xabcebcebcabcabc8,0x8f9d79579119b8c2,0xf9d55d5561e2ab0c,0xdce0d4eb67029d7d,0x6ce226830d86cece,0xb3147ac7c086df90,0x8a400b075f01026,0xa69f905898ab314,0xe9e2a0c361b1450e,0x2ac7c0804058b248,0x1616ce00829a5e0,0xb1314eae29d1c541,0xac9c362acc594782,0x9b5c10860756d00,0x69dd3c28274fc282,0x74719904505d609c,0xfc0280281e4006f7,0x4bba5dcd1e000,0x9770c822a5dd93e1,0xb89aa5d06a970daa,0x5ce6ea9759aa5c4f,0xeab758f8122d9e48,0x1716ce05105343c,0x162629cbc53938ab,0x1759386c55378b6b]:=by decide +kernel
theorem a55:Q 440 [0x308787,0x1014db4e7fbeacc5,0x7eabf76877f1236d,0x39fefa733bbaafd3,0xbb846d45142d6460,0x6db70b4336da016a,0xd372181d6cdaab4d,0xd688f45ad11db6da,0xea4894aa352a922a,0x244aa894aa552b6d,0x892a8944d651b159,0x512955ccc51b15c6,0x16958a264d61c45d,0xda25de36d99fefa7,0x3157b2fd04292008,0x210917d1531e2b55,0xc539e798aaf71577,0xfb409776da73fdf4,0xe62a78efb2c00000,0x100090480200002c,0x204810412c4e559c,0xa76f9507c86c275b]:=by decide +kernel
theorem a56:Q 448 [0x30404,0x4d4fe1b0dacc10f5,0xb0de0c1756f8d964,0x52dee77867a2f3f4,0x5e2e8b29d15bfa29,0x6f4bb81130d86c36,0xb3177aac370f4e3d,0x29aa1fd398b9eb7e,0xcc0e009e7c13cb8d,0x815b22d07683c33d,0x1f5139a22df456fe,0x8b1de25de40806da,0x73fdf4e62d755fb8,0x189770dbf7df4e62,0xcf55fa343c780636,0xd39fefa73163aafd]:=by decide +kernel
theorem a57:Q 456 [0x92252552,0xa945124955ca56a8,0x92a9151544a55733,0x546c57185a562899,0x89d491292a954a28,0x92252ab94ad51248,0xb2a2a894aae66a8d,0x8ae30b4ac513313a,0x920454db55b1ffdf,0x4e631ff7489770db,0xf539fe9cc62eabf5,0x82e79f87b711b673,0xf7df461eabf41152,0xee1b67bff7df4e6a,0xbf55be797492ee0a,0x5dcf6e9776daafdf,0x7d398c1fd4ecf4bb,0x9e9d25dcf5e9774b,0xba5dd2ee0a878f04,0x504104f0e09dfca6,0xdb54baad52feaa5f,0xd54b9cd52e2fff7d]:=by decide +kernel
theorem a58:Q 464 [0x40287af0852000,0x453125dc0897f883,0x87ff9cb87354bbce,0x5ae1fbd56e7d7084,0x98155aa5d5682adf,0x455b8baaadd52eab,0x73fb884e076cab74,0xab7342adddc82add,0x2adcd0020800ecff,0x4a67ef41fa738dda,0xc060b9f9c24b7a78,0xba4b7a4b7a79fa65,0x3bf9d6fe02b7cfce,0x96f3efa5bd2def3f,0x78bb29e50e021404,0xf4feb6dcfae83f4,0xe633758f800000f3,0xe01f3c2683a39a41,0xa683af50cbe84eb7,0xf081e5cf9ed073e3,0xa0dd6fe9cc64f15f]:=by decide +kernel
theorem a59:Q 472 [0x4924a0b1249415,0x28977307c5c82a28,0xf3ab6f555fbeea7,0x31a3bcf5f6408490,0x555a1341641502e2,0x13202820800925ca,0x54490a946dc55cf,0x67b1660bce7a2c08,0xb05055680bb202c,0x41016216502ba045,0x1020c8a442b6c555,0x8bcb14e79e6294c5,0x4aba41249581247b,0xf089492a92a92567,0x4c26520944a72803,0xf39f3c20003dba4b,0xf9cd01e83f7d19fb,0xe7cfbe7c75589d3d,0xd3407f4c68807082]:=by decide +kernel
theorem a60:Q 480 [0x205200001143203,0x2194010c9b138531,0xe686cd59f9a82711,0xccd244a551a95491,0x51225531a252a954,0xadb6246aa98744a2,0x6b27b46c5654aae6,0x628d8ae30b4ac513,0x26b0e22ef3c9aaab,0xc88d5d795496aabc,0x88dd7af2aa61f911,0xa09cdc61763d55d5,0x561a61d03f888d87,0xcf26aaaf223575e5,0x5555e446ebd7954d,0x4c3e26e363e75355,0x3d9ef11192492492,0x4b34e2492492482e,0x909c249ec905bac3,0xdda07e57593deef1,0x2426ea4924895149,0x5529249652544a49,0x1aac2e292a7528a2,0xa8989124c9533249,0x20a08a0b82cb0992,0x4160ba8cd5705961,0x3ac82aadcc2e2c16,0x584e82c165848bb2,0xb1d14160bc08228a,0x820e4b7e703a2b5,0x7cb3ca5fcd37c96f]:=by decide +kernel
theorem a61:Q 488 [0xc,0x8070a28a0a1bc03,0x4820820a0744f2a1,0xc361bcb3fc84fd5b,0xc1b18111353f86c3,0x6b3f423d6c378104,0x228a0a19c034820,0x82b36f273fdf720f,0xf30df2af7a880746,0xd6151198208041c8,0x5f5951410857c84f,0xc282983b20fc4d32,0xdc6176c34f42b84,0x6d45142d64606db6,0xdc2316866dcb03ad,0x9b5569bad11e8b5a,0x23b6db5d0509e0a1,0x1d1c0e0708c1e703,0x9460e0417588f038,0x460e11db688c07b6,0xd72bb08c4682fd84,0x784623618283f06d,0x470381c23079c0e0,0x7020bac4781d688f,0x5bb5b4d11a61ed01,0x83b6d72b82603db0,0x8c46c38837924981,0x160a1384c9027059,0x2109c09c16d1188d,0x5e2c1658484d778,0x262314270596122e]:=by decide +kernel
theorem a62:Q 496 [0x42,0xc150b05478f04c7f,0xefe098dc1041447,0xa0503336f2afdf71,0xcf221f0d9f7b8106,0x228a01041592df9,0xc0e8ad5f3c5f46f2,0xe9f25bf0208028a0,0xa23c034820820a40,0xe6de4e7fbee39e1a,0xfe55ef5100e8dac2,0xa2330410083910eb,0x2a2820eef8c5f850,0x530709a643f8d868,0x5db443fc924c08b,0x596132409c16484,0x2702705b4462330f,0x8b059612135de09c,0x14270596122e165c,0xc84cf69249416249,0x282a510ee86f8b90,0x50cea2d5b7aaafdf,0x7561ba17de7afb81,0x14500820ac96fce0,0x7456afa74fa37974,0xf92dfb443b80636d,0x39fefac3742baafd]:=by decide +kernel
theorem a63:Q 504 [0xc0514020a0725,0xbf381d15abe59e8d,0xe5d3e4b7a153b3c1,0x5051451410451450,0x4a6094c155b25fd0,0x5660c6c1f582e058,0x2a27c0a0b1451414,0xb782b3052dee775a,0xb831b0574e0a5bd5,0xbe20a89f04114514,0x14b782ba7052deb3,0x75ab82b306360a5b,0xd2492492878f4a1e,0x1d450a71573d9ec3,0x98dfde70a6924941,0x6249282a5112e63f,0x54501e756deaabf,0x7dd567e37779ebee,0x45140281c96fce0,0x7456af967fa37974,0xf92dfb444b80636d,0x39fefab3f1b7aafd]:=by decide +kernel
theorem a64:Q 512 [0x492,0x512ee925dd28db9e,0xc55cf61cd52ef39e,0xa1454977141797a0,0x45897714d0e28a0b,0x6c1463828b754bfa,0x9cc18d83ecd66b2,0x482822c1759cc45f,0xc55cc66a28cc145b,0xc82aa5ccfe2cd452,0x9cf74160bac545da,0xe457c545d7585a49,0x24bba4a25de251b7,0x1573d9ec39aa5de7,0x3d0625dc02db4e7b,0x15fd598ebd57ea49,0x2ecf8924a23d3a5,0x3d8538ab9ec398e7,0xde73d60b88a229c4,0x24f3f20a5314e62c,0x39c5f471ecc7156f,0xe2b1dd5be124914f,0xf2e9429c5bfc75b,0xcf61cc70ecc78c77]:=by decide +kernel
theorem a65:Q 520 [0x40a,0x400002286402c864,0x32290402c864d89c,0x298f34366c7dcd47,0x388dcde000000080,0x114064065064,0x164020d4bfc2dbf3,0x549e6a37cd61b88d,0xcde92492652b9435,0x329248954e064a80,0x692251a6a39e2364,0xa034da751a6a37d1,0x394351269ef1acee,0xd1b0dc233530e88c,0x90a88cc144100839,0x1aeb2a0e3dfe357e,0x1419a6d00b85c924,0x9289778925dd2853,0x9ec55cf61cd52ef3,0x89574924914f2227,0xe225248552549490,0xf6e69f8a582ca5b6,0xd96ce65b55fbe8f1,0xde65bf50a2a1525d,0xc1505152ee29a5c5,0x1416d828d70556a9,0x7f4159832df0542e,0x924944bba4a02977,0x467c4a25fe22fe72,0xe14e1cd52ef38957]:=by decide +kernel
theorem a66:Q 528 [0x21f7c212,0xab7f42132447f81,0x543e3a1094100203,0x11d00ac82b4a2120,0x830200d20e401050,0x41002487efd00ac8,0x2b2a2120820e1900,0x41cab40105041000,0x23f3c12400b10544,0xfc152de2acc547b8,0xa834b7ad5c58d8af,0xe787df086072e9d0,0x6914147be185041,0x4104004924912b29,0x2aa5249124ac0aa4,0x9492355367c52554,0xa5145512a9ee2351,0x24c3723be4924141,0x17582cb099241411,0x7519aae4e7590555,0xb9b1c582cb09d058,0x2cb09176563a2eba,0xa4924994ae52554a,0x49225538192a2524,0x4a34d2c3c46c9406,0xa946a2728aa24d3d,0xe65946a24992e659]:=by decide +kernel
theorem a67:Q 536 [0xaa2160,0xae5f14155c828b05,0xd556f0594542c6fb,0xa1556e90a2aae491,0x920aab4249a0b15,0x6f20b2a084814428,0x3922f9155c5859b5,0x55be387b7dd0aab7,0xc90f8b4c194b6483,0xa492489594955292,0x49538192a25248d3,0x61714953a9451544,0x9a7bc0b489264b99,0x90212415568455bc,0x42ca241556e2c42c,0xa212820024924895,0x1495529249138192,0xa25248d361714955,0x29651544e05a4493,0x25ccc9263f781417,0x10b2884c92015090,0x555a10fae8425040,0x8fce8248128288,0xa73e7c29c39c47fc,0x96bcf479ecc78f9f]:=by decide +kernel
theorem a68:Q 544 [0x101042124e,0x9e80564159511904,0x1cab401e98274741,0x50059000828a29,0x1410200582050519,0xeb67145052fe0a49,0xc14fff4d26e0f2c1,0x39836b0051452000,0x1417978a0a5fc1,0x48f8283e9f2c1398,0x31b06d690060a0a3,0x414b219942834839,0x18f103cf4c1397ce,0x98281497a0082339,0x2042482a2fd28ab7,0x88595482e55ba49c,0x58a1302a5c012488,0x49ac905e9c16582a,0xad09d38212821240,0x41050066b274c1c9,0x1f80e541c8b74283,0xd304e4e8020100b2,0x8290060a0c8fc14,0xaa54ba4826411416,0x41c8af881e7a609c,0x7e74c18f3828107d]:=by decide +kernel
theorem a69:R 552 5 (p [0x12492,0x44a8a4a816b9492e,0x502a728949128152,0x544a4af276f8a4a8,0x1712a89262aa9000,0x32002c52810000,0x14a09c0001d6586a,0x514e4404a82704a8,0x25675200c1414aa4,0x92099521a2aa4039,0x1af174c13abc1414,0xa10104672408492,0xbd30282e2165109,0x90555a13a71084a0,0x8012480b911fe28a,0x8f714170596130b7,0x24060a5b82cb0990,0x58296f56ab82cb09,0x2d8a80f3a78b0596,0x122820f31914160b])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d4 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (A (s a15) (s a16)))))) (A (A (A (A (s a17) (s a18)) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25))))) (A (A (A (s a26) (s a27)) (A (s a28) (s a29))) (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34))))))) (A (A (A (A (A (s a35) (s a36)) (A (s a37) (s a38))) (A (A (s a39) (s a40)) (A (s a41) (s a42)))) (A (A (A (s a43) (s a44)) (A (s a45) (s a46))) (A (A (s a47) (s a48)) (A (s a49) (A (s a50) (s a51)))))) (A (A (A (A (s a52) (s a53)) (A (s a54) (s a55))) (A (A (s a56) (s a57)) (A (s a58) (A (s a59) (s a60))))) (A (A (A (s a61) (s a62)) (A (s a63) (s a64))) (A (A (s a65) (s a66)) (A (s a67) (A (s a68) (s a69))))))))
end Cp11u2d4
namespace Cp11u2d3
def R:=k9 B p11u2d3 p11u2d4 557 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p11u2d3 i n:=d4 Cp11u2d4.safe ok
theorem a0:Q 0 [0x37e213c4,0x278a8f175e2ebcde,0x30b45e28bc457537,0x5a2dd7db45ecc261,0x315cac26eb959add,0x72b099ad46137584,0xcd6ebcd84c96a335,0xa4c32c80e80190c8,0x5bb7b14a0007401,0x4805bb7b04e02b80,0xe8743a2965861d14,0xb328f00b76f62965,0x868d040ce0000476,0x405e016494c53800,0x1904a095552bb500,0x3ac80006002c3a80,0x1d0c80010c02c12,0x3b00000301f0c02c,0x763003b400c3a19,0xe80180dc601603b,0x1801b3bb46801800,0x60941430a86d018,0x64321d0c875d4987,0x402c0605f0cb2c34,0x5461d0e80eb20074,0x58650000000601,0x609b40003ae80fc0,0x2ddbd87510007412,0x8234d46a2ee02be1,0xdda8e471c88cf08d,0x1c89b99472391daa,0x233dae64568e4476,0x3715805c7743459,0x4f54d1158ed13476,0x315a4d145115a28,0xb45144d45d446633,0x446688ad1351158a,0xc09e0477406f3740,0x7c37407e037406ec,0x2eb4ddd1b4f86ee8,0xc06eb4dd01bb4c06,0x301b8dc73bed80c,0x69301eec069371c,0x87c06939d92c06e3,0x180d27080c05ec3,0x13807d26c349b0c,0x96c3e1e8d26c3e1b,0xc02fa349eedc7a6,0x78e3803dc69349c8,0x7c9693dad451c8e3,0x91e71a8e75137336,0xe4723b5479daa22b,0xc89b9947236cec56,0x4bb7945c6df54ed0,0x1c28a288ad195185,0x144d45d446633446,0x68c289a88ac56007]:=by decide +kernel
theorem a1:Q 8 [0x9240241249ec1201,0x20328000924f6090,0x4929300405f80482,0x41249ec1249ec120,0x924f60161952a063,0x8249298240019641,0x6e802599a8241209,0x4a84094992492492,0x4927b75994924924,0x93182c945924d2c9,0x2490580f869304fc,0xa0376969345934b0,0x5934b97164335a70,0x17f2498c09c81347,0xb05961324c5172b,0x9ac45c1642517116,0x8b29cd6414762b15,0x825c582cb0945d2d,0x1458ac5458cfb711,0x62ca334dc2516bb4,0x5171162d0e0b2d0f,0x170915116545d45a,0xec16ec3057829d26,0xc349b0ecae4b61f0,0xf47c361a4c13ec30,0x4be8dc77af98ba4f,0x7608f71c7dd2721f,0x25cb5d269249246a,0x908491a924504924,0x6a46a46a4a348d47,0x2908523492407f40,0xa6125524829aacca,0xcb546a3524924cae,0x7286a65428d46c20,0x8746a561b9a24d31,0xe3457c346c342692,0x495978689c0c3534,0xcdd9a48946c50d69,0x94d3a95376689ca1,0xa9d86ab0dd533766,0x7f361361361259b,0xb519a130d9b3b72,0x19a4334877337662,0xba984c3643a4bc30,0xc26b84d62b35c213,0x35b8e1259ae5af09,0x2d47084cd70b8c26,0x6b9584cd6a38fb9a,0xe5af2452630509a8,0xa248c514924c5436,0x4c51d0509a92382e,0x2a01dd4806f88a6a,0x28a288266291bc19]:=by decide +kernel
theorem a2:Q 16 [0x5,0xbf109bcf18d84f17,0x5e2eb0b3e24b75ca,0xf10afa2fd78fac27,0x8855d16ebede3b37,0x5f6f1d984ec613b1,0xcede61395bac26eb,0x9584c96ebcd84c96,0xeb9584cd6eb9584c,0xd614f85851c27e4b,0x85e6e179b85dcf66,0x4b8584df67db8592,0xe36e12f35cae5af3,0x17cd92f364b90fca,0xc9721f4aaa91a972,0x895cab1b8a62924a,0x9a4b48944e08ba89,0x1a8d46ae5585a24d,0x3dae55947cc41093,0xcc52a9225041d507,0x7c5016a6aa6a8980,0xb51b449312552a8d,0x4aa24d3da54d8dc0,0x9a361a1308fa551a,0x91aaa4aa252b1449,0x235225136a89244a,0x34d07fc531531531,0x44c05a35124c4a92,0xd584d355859aae2a,0xe2a9aa9aa98f662b,0x57154d54d84968b8,0x4276354d34f64b8f,0x7e39b51e39b36978,0xa8f4fe6d2e968b37,0x45f0eed4708d177,0x5d5d1c8e39547239,0x115e45dcce54568e,0x4722e8ec1ee2b06b,0xa23b4711dc22b258,0xeda79115a28e22bc,0xda26a22b45168ba8,0x8ad1c5dbda268ac2,0x1e8a2da68a28e288,0xacd49841cd85766c,0x6e1359a0ff84d099,0xa1334866334c70dc,0xcdd9c2683dc86133,0x6125c2bb9df0e135,0x84e07098e125c31b,0x709cae13584e5709,0x2c27084e14984e10,0x77c2c1ce0df25c2f,0x370bcdc2ee7b325c,0x2c1afb3edc2c971b,0x70679ae573178dbe,0x6c979b25c87e564b]:=by decide +kernel
theorem a3:Q 24 [0x204e409cc64,0x92cc458296e1b2e2,0xe02e02e49077052d,0xc9452dc9602e02e0,0x2e04c2616715d702,0x6296dd71779084e0,0x7027058296e4a138,0x18a5b868b0270dc6,0x421314b72114b721,0x14b65b818a130987,0x1d2a9546c24b46a3,0x52a8d34f69536370,0x268d8684c38e9955,0x868d48d55248d4a9,0xb1b8a1a0bc5a6524,0x91289b5495129225,0x1a6857e292e29b4e,0xa35131435131d46c,0x353a1bf1dda3bb45,0x83bb477680941d82,0x2a38041a63b1d855,0xc0ec514c1d84c761,0xa63b42c1d8a8a287,0x62ae60ec263b1d86,0x9c11da23b0452d8e,0xe4288b88ee421b73,0x61799b1b84d6686b,0xe13426684cd2198c,0xd31c373376709a1a,0x72184cd84970aee7,0x7c384d61325c0e12,0x5c31b709cae13584,0xc972b96bc24b09c2,0x1385261385c60160,0xb0002c02c171b000,0x2e90cb8245988058,0xb00b017f001609,0x4002c02c177b00b0,0x5d8c02c17eb1480c,0xf805d3eb0482cf6b,0x99880580580a504a,0x2911b8a85bc29e8,0xa60950161970582c,0x160bc182ef7482dd,0x78861c160b0582c2,0xee0ba7d60b3df20b,0x5d8c17482f98182,0xd77638e3f20ba407,0x96f059eef6132585,0x9f98182d76eb09ba,0xe2eeeb0c7c05c05c,0x5c05cc417639ae3,0x1b14073117175863,0xe2a0b3dcc649319a,0xe31b160b8f21878a,0x8b8d324964b6c14b,0x725164c64a2c1719,0x28b0519cc61b8857,0xc5c61a2c017f0006,0x988d802900b01770,0x31dda0069869805,0xb4c34c34d00d30d3,0x520168861a6806,0x98698a5a7bb00b69,0xfac762b0ab84dd10,0xc34d0ed10f9c5869,0x82d76b91dd0c2703]:=by decide +kernel
theorem a4:Q 32 [0x9249048d52,0x1092a92003de824a,0xa46a48d491a134d2,0x36d9e7a9084ea412,0xa946d4298548483c,0xea28530820120924,0x6a4895cc50c95529,0x54aa492255394955,0x2a150a352a8934f6,0xb956373150c9714d,0xaa55dda489509a1d,0xf8a4a0b81aa52a89,0x8a2a898ca8642998,0x8da11505474c05a8,0x588c11a76db1b16d,0xa1db1516da1d7451,0xb5109a16d75db688,0xad86d82d8006ad84,0x5b4590da8068d492,0x492652b9435328d8,0x496924d3549ba3c6,0x8ad43426cb4ca855,0x49269aa7286a6524,0xd3469b1b86b4ca69,0xd46a69c50d4ec651,0xb0d4e87bf5a3b16d,0xa85b76c021d8b11c,0x11698ec771b14774,0x31dea981d8ec39e3,0xb46d43b8451dd0c7,0x63b110ee01dc0034,0x3b8451d8b211da01,0x879cd86dae6c21df,0x349709a1d7342669,0xcdd190ee66c2e13,0x439e43099b09adc7,0x21f84d70c33b35f0,0xe1099acd7092e18d,0xb84cd72b96bc24b0,0x9c21385c61385c72,0x493192630509a8a1,0xa044837f144202e4,0xc6498a92c988b3cf,0x8296d4360b8a8680,0x802e40b788813145,0x128a06de28a02e02,0xe02e02e620bb1cd7,0x18d8a03988b8bac3,0x1f15059ee632498c,0xd4582e3151719249,0x64b6c14b725164c6,0x4a2c171928b0519c,0xc61b886bc5c61a2c]:=by decide +kernel
theorem a5:Q 40 [0x18f,0x8c5c4630f1838ac4,0x62b17f8ac5ee2ef8,0x58b9c462b16fd4c5,0x753a9ecc51e2ba98,0xaea62b11f881c562,0x3716b8b3c58e2bf0,0xab94de62b158af36,0x2b258ac56097158a,0xc02e2bed8ac56e4b,0x90ff22afe617cf22,0xa7855e7514febc90,0xc52fcc2d525f30bd,0x7b7cc2c87cabcd4f,0x6628fd7921f35321,0xa2f67eb45d4f5574,0x7535747aea13c71d,0x467a8cf519f6f585,0xe32bd71d457aebb3,0xbde3a8ac26ebede8,0xc67dbd76633c4678,0xdcc679bc496ebc6e,0x633ede37314388c4,0xfe2771588c5626f1,0x338ac4be25785893,0xc46247a98aea62b1,0x1fd4c56237a9ecc5,0x75315d4e766b95ce,0xd96f315cac562bcd,0x8ac962b15823c572,0xb15803c572b15803,0xc9721f1179b0889c,0xd25c36973613443e,0x684cd21ecee62173,0x616433441f09a207,0x2184cd84d64b96bc,0x31b7099ae572d786,0x19d9ae561335cac2,0x7084e17184e171c9,0x498c5158296d401,0x18a292498880b931,0x1741715158296d43,0x4481ff5202da8228,0x848016a07de69254,0x990ffe213c4278ba,0xf175f6f185baf145,0xe28bc4575375f6d1,0x7b375a2c26131584,0xe56ebcdc6dc56137,0x5e6c264b7584c96e,0xb1592dd72b099ac9,0x721f0fb9b09b09b0,0x9ecd8584cd09c9fc,0xd49c2690cd219ecd,0x318aea613c590e97,0xc30aee1359ae5ae,0x1384d61381cae3cf,0xb8e125c2bb15c21,0x335c2bb15f0e1358,0x4e0703099ac56007]:=by decide +kernel
theorem a6:Q 48 [0x8766ac2cd25,0xab0b1f38f7d525e2,0x3d71e78f1c77e3b7,0x54dbd38ebcd57157,0x156154d5460f0e2a,0x9a689dcdc4a71bc4,0xdc4d053e26807d55,0x6135585a6f157154,0xd54d54d25ab0b15a,0xb8aa6aa692e11d38,0xae10992ec789b89a,0x93c736692f1cd9a9,0x325c87c266a4f5d4,0x278e3ac8e179b19e,0xa357d71d457a8cc5,0xefaecc67a84f5158,0x87c6625f098e7dd7,0x9bdda8f119e6f125,0xe6e5ae33c496a3c4,0x9633cde24b25c87f,0x9858e5c71fcc2cd1,0xc3aa4b5497cc2f5c,0xdf30be7935557991,0xc2f37af234f555e4,0x5fe29fd795791378,0x99cdc6177bd55d55,0x61e2ab0f51bfea13,0x1bbe38ea33d7585d,0xef1d71d45cfa8cf5,0x19f6f585e3a893c2,0x6eb0b3eedd72bc42,0x7e33c467892c679b,0xc4979b96bbaf1258,0xcf37892d5546de36,0x784d1afab0b3551a,0xb8d3f15487b3b99a,0x6b54562df21e32b5,0x4d5448e4345dcfd6,0x692d58dbe2237218,0xd1f1edab0bc4dc4d,0xe1a2cde1f233fe61,0x7cf26aaaf3aabaf2,0xaecc96337e61753d,0x98cbc64fcc2f5d9f,0x6ca643d9dcd5e6a7,0xcebc9bcd4cd107e3,0xb3f5e2aeaae8f157,0x46a92d584d355349,0x6ac2f157154d35aa,0xac2d362b57154d25,0xaa692d5d98ae109d,0xcec789b73c4d4992,0xc13f8e6d471f7c73,0x66a4c9721f459a93]:=by decide +kernel
theorem a7:Q 56 [0x2552a8d4,0xaa2a346c342647f4,0x6a46aa92352b1435,0x329248d4adaa1a99,0x49150dc4a68d46c5,0xd4ecc51b0d4ef3b,0x3e61669ad509faa4,0xbe617ae6f985eb0b,0xcdf2477e4d237aaa,0xf3af3ac2f985abca,0xbc90ff9d798bfabc,0x90dcdc4a77bd55d5,0x561e2ab0f9233f30,0xbe79355579d79d79,0xb1ab73e766aecc96,0x45fe6175322bf3b3,0xd767db56e7cabcd4,0xf9d767cc6dd5e6a6,0x6e3b3f5eaaeaae8f,0x15747889f888f6a3,0x9115e21fa391c72a,0x886f08d19de47222,0xbd53ca8ad115ea9a,0x391158ed1c47708a,0xc963b29b4ca688ad,0x115a28a38a26a22b,0x445688ad115a388a,0xf3689a2bb9a22b44,0x5688af1b9a22b352,0x7b5a8a39115e21ba,0x38d471caa21bc231,0xde47222bd5344579,0x1c72a88af54d1d6c,0x213b676d365a22b4,0x456884d147144d44,0x5688ad115a308acd,0x68e22bcda308acd6,0x88ac266b445688ac,0x266b44566a4f985c,0x2c7fe3bf1dbabceb,0xcea37fe55e5525f2,0x31f18bf3af2a8d7c,0x85f735497c909e17,0x6b7d45ee41f20beb,0xdbe481f0bb57abc8,0xa1c45e16f29bcf55,0x755416e06f5405e6,0x9af985aa4be61723,0x203f30bd737cc2f9,0x85c2cd555e75e75e,0x551b7f2af223e75e,0x55e4466e30bbdeaa,0xeaab0f155863ff34,0xdbd38ebe13426684,0xc6ee68d9cd1fb8d7,0xcdd9c268c3c54e13,0x361844ff0da5c265,0x379c24b8636e1312,0xfc23ef09cacd8584,0xe109c20af09c2027]:=by decide +kernel
theorem a8:Q 64 [0xe4a4fcc2f9e4d555,0xe75575e4da59ae8d,0xfcecd525f30ba994,0x7f985ebb3ed94f98,0x590d7773e55e6a7c,0xebc9bcd4cd8de3b3,0xf5e2aeaae8f15746,0xa148946a851a9285,0x1b1448934f68946a,0x551b28ed44a13496,0x8950927b5092bbb5,0xd50c36546a554269,0x2d42aece22d430d0,0x9dcd1b110e2761e1,0xc09db3b8134ec3c3,0x8806517287da5077,0x9db1b1d93fed27b8,0xeed1d93bc7613273,0x9a3bb476c937f863,0xb64762b1dd4c763b,0x1d90c94e3b1d8ec5,0x63b698ec91eef0c7,0x71b1d84ddbd8ee12,0x6b933c762b218ec5,0x63ba98ec563b0e78,0xec262bed8ee12639,0x2fc762b0ab94c762,0xb1d8ec76131dc23b,0x1d8ac763b01b8ec2,0x63b25bc2e344af46,0xa49e6a144350a53a,0x7126990de68934c6,0x88709ad726c2d428,0xd81346aa512886b9,0x487643253c488689,0x1db2887159510d72,0x3ba9a21c5517b34a,0xc1dc4c8ed34e492c,0xc604e6320b058284,0xe1b25c5373598cd6,0x41dc8682e6325b4d,0x8131712d8a132da6,0xe1ba98e633515d70,0x262e2ebedcc45098,0xcfb721c6e62c161a,0x284e422c218a1384,0x324fa36bcd1947db,0x3b4492f6a36a26da,0x1344db511db4d166,0xd9da353b511d923c,0x77684c7643b51b45,0x7680ed8676bbb456,0x43b4576d4ed15db0,0xcecd7684c572bb61,0x9d9aed15ced9768a,0xed09db684ed86db4,0x57684ed9dda13b67,0x70b8d2aaa46a4955,0xcaa4778a2b886d52,0x923525573889ea2a,0xa946a351ab956169,0x53496b9576731049,0xf15c6e6a9558696,0x50a60b29a552b145,0x53335407f81b4ca4,0x8d55250a355237c5,0x21c4369d491a9549,0x428d223a90a752b5,0x43210994d1a95509,0xa4b50c26b98a8642,0x1335a75561a85431,0x48500e04d4321403]:=by decide +kernel
theorem a9:Q 72 [0x1244a35428d46,0xcb1448944a352a92,0x851a3b5123512a12,0x4f6a186376baa186,0xca8d4aa84d25a861,0x2bfc09a861a1325a,0x36289d81350c09a0,0x1c2e388072405cc6,0x4e63222684c5901,0x7198139ac83b8284,0xe10c590270176bb6,0xc6c509d37b9084e3,0x62e3cc09cd4575da,0x1d7142633edc8426,0x57717175e6e636c1,0x42721099ac586db2,0x114272185c68d2b7,0x959d1a8d85e69534,0x968d84d6953496a1,0x46c09a35246a551a,0x9549134271225128,0xd4aa44efe9c49544,0xa26b27b46c5654aa,0xe6628d8ae30b4ac5,0x13313b02724b8bce,0x630273190590d05c,0x962b319ac83b82c1,0x4270d98c96d3604c,0x509bac50996e070d,0xc637319a8aeb8131,0x426eb0b3cc4509ba,0xe572109957c582c8,0x4509c84266b16422,0x84e4292a8950a2ab,0xa3510d429451221a,0xa6346a21ab7346a1,0xd937d4c5255123b6,0x9a21c36546c37344,0x384d6a150c09a21c,0x9a351a9588b4438,0x6a2ee68d8a276269,0xa351a92352a8d4aa,0x51448d84a9e8d44d,0x2a394fd1b0d09dcd,0x10d531a357290ed4,0x48d44a2ca362b2a3,0x5733146c571d9a56,0x289989d55584d36e,0x6ac2cd54266e2a9a,0x698cd545643c5535,0x59dc21325facd25a,0xb1b7c7b64329be3d,0xb349789b89a93099,0xbc346a35244a551a,0x954a289130d2d126,0x98d428d44a5e8d8a,0x84ee68d44ab4b44a,0x3794876a246a2516,0x51b15951ab988b46,0xc571d9a56289989d]:=by decide +kernel
theorem a10:Q 80 [0x6d6a28,0xe45dd28f471a8e39,0x544678476e4722ee,0x65115e471caa233d,0xaa39169db3b1584b,0xd1b6109a213b6115,0x92eda1b4d97aa688,0xad169a213451c513,0x5115a28b45d46115,0xb8d1c5d49a308acd,0x688cc266b445688c,0xc270344566a4d1a6,0xa2546cda6ba2dba2,0xcb9a58f4a2813489,0x44a5572a14517287,0xa891255731a9479b,0x734ac37345ef36e6,0xa145e736e70265df,0x2ebc09a2e79bc34a,0xa2493eca8dc5654a,0xae607fd079e2a16f,0x29a5628998808e89,0x84d68934c68d84d6,0xb93616a146a25c74,0x6c09a351a6a252a8,0xd4aa51448954c689,0x4aae52b5449544a2,0xca362b2a55733146,0xc57185a56289989d,0x491aad35d428d54b,0xe9453148946a2ab,0xa35428d48a0ea250,0xa26d79a86421350c,0x26b50c26b50a8604,0xd430268d50a8604d,0x43210994d4314403,0x88068868d50a3512,0xdfa361a132d3a352,0x355a6ba352a94512,0x852a8d4aa56a891a,0x8d4651e8d86e28d4,0x6cc51b0dc4a68d8a,0x276274b6e6c2692e,0x13426684cd219b0d,0xccdd9c2693fc8613,0x361867709ac264b8,0x1c24b8636e13edc2,0x5af09cae12584e10,0x9c29309c3c344346,0xa26135a54d8da851,0xb0268d8684cb4e8d,0x46a44ab4f74aa379,0x4a289128946a552b,0x5448d44a2ea362b2,0xa351b3146c57185a,0x36289989d8766ac2,0xcd799ae5aea84fcd,0x25ab0bc4b3ea92f1,0x858f3c78eac2cb2e,0x58f54d79961d5355,0xc55c5585535527bc,0x38aa69a49737185a,0x6f1371358789a03f]:=by decide +kernel
theorem a11:Q 88 [0xc61fc,0x3bb51c8bba51e8e3,0xba39119e118ef23,0x91773288cf6a8e45,0xa63b2538ac51e88e,0xd11d8ac774369b2f,0x54d115a2d3451451,0x44568a2d175115a2,0xea22b446688ad119,0xa22b49246a48d491,0xaa421249245ff412,0x55235235235246a5,0xa46c9e7a9084ea5,0x9292a492b1285309,0x949089049234d491,0x28d3637149427ea7,0x52a9549244a34bee,0xa4a9d50a86125a35,0x2a8934f6a184d731,0x50c9427034eaac34,0x942a18428f143210,0x994d00d42a18a428,0x7026a190a01a552,0xa8d4aa2a346c3426,0x1c746a46a491a958,0xa1a9949246a56d50,0xd4ca48d469a13f8a,0x1b894d3a8d46c50d,0x4ecc51b0d4ea552a,0x8d84968d46a551a6,0x92d2a684fe04d1b0,0xd0991fd32ab0d1a9,0x1aaa491a958a1a99,0x49246a56d50d4ca4,0x8a86e29b46a36286,0xa76628d86a7510d1,0xa8d84d69536368d8,0x4d6953427ea146c0,0x9a361a1346a46ab1,0xb4aa352a9450d46a,0xe572955ca56a8994,0xaae51947a361b8a5,0x5733146c37129a56,0x289d89d46a35246a,0x551a954a28995cc3,0xb3449a634ac3735c,0x9bb346c260f46a26,0x746c3426b956968,0x94aae521da86a352,0xa8945946c5654aae,0x6628d8ae3b34ac51,0x33134cbfe5f7b477,0x68eed88776e1d8af,0x238763b43b1d8ed1,0xc3b44563b88e2877,0x8ec7743470ed115,0xa23b88e287708ec7,0x6531da22b1d8ee21,0xd8ec763b83b09a1d,0xc23b1d8ee423b403]:=by decide +kernel
theorem a12:Q 96 [0x92851aa146a4894,0x6daa4a9d4aa551a8,0xd49129a63b5254ea,0x352a893696a18499,0xf68ad432509c0d00,0xd5dda352a893696a,0x18497f684d432509,0xe2d00cd49a851314,0x8513006a190a01e3,0x37e1dda8e45dd1b4,0x7222bcaa233c2347,0x239177338862b446,0x7b54722d31d999c5,0x62c744763ba1b4ca,0x7aa688ad169a28a3,0x8a26a22b45168ba8,0x8ad1c5dbda268aee,0x688cd115a233c536,0x88acd49aaac269aa,0x9a7b5616a35714da,0xac334d35534f6ae8,0xc5643c536ab0cd54,0xda5c265f258afc57,0x84f176329abbb34,0x966d2f1371259b4b,0xc5270c6c279b3527,0x8caf8776a3917746,0xd1c88af2a88cf08d,0x1c8e45dccea98ad1,0x19ed51c8b4c764d7,0x158b1d11da388ee1,0x15dcc77436994f54,0xd1158acc9e8b4d14,0x51c5135115a28b45,0xd445688ccd446688,0xad119e29b44562b3,0x1baaac269aa9a7b5,0x6162b3714daa5334,0xd35534f6a98c5753,0xc536ae8cd54d5dc2,0x4cfb98afc27084e0,0x7eb29aba33497733,0x239abbc4dc6e66ae,0xc57c384d78a6d361,0x3ed8ac09f8c7f877,0x6a391c746d119e11,0xa39137328e47238e,0xd5119ed7322b4722,0x8b1d92dc562b71dd,0xd1653d53447689a,0x3b018ad2688ad145,0xa22b45168a289a8b,0xa88cc6688cd115a2,0x68cd3688ac566374,0x46688ad255285244,0xae558dc071af25c5,0x36a94aa55428d46a,0xe5585a24d3dae558,0xdcc41317c9714daa,0x5561a49225138c3e,0xa4a894912895ea8a,0xbe29282ca6a94aa2,0x628aa2632a37354c,0x82098bd254104c4e,0x8769021322831b9b,0x515520838d740506,0x4152482642264352,0xa4007185e21d3045,0x3f014c5040280301]:=by decide +kernel
theorem a13:Q 104 [0xd6f6e1,0x6c42d11d1c021d8b,0xec764ff1dc43b8,0x451dd0c768e08ba3,0xb1d9abd1d11c50ee,0x11477431dea98ec4,0x43b8077002d0ee11,0x4762c94768076e15,0xe475a88ad1b6368d,0xb11c55a6da3b353a,0x384669f44d2f6e08,0xc42a202b4582db49,0xef15a68b694edb44,0x56c16c00b569a2da,0x2c96d4eec2bc3bb5,0x1c8e88e2b2b9119e,0xc68fc2bb160754f0,0x2b6075b887f1656d,0x530768b6da6d565,0x76d15c99d8d0f877,0x6a3822e83a362a23,0x30708f0072390a08,0xe30b8b013bf0bf,0xe2ca8a0a60e11683,0x400b58d170b25c99,0x9249202e6a2e14b7,0x1592480b8ca3052d,0xc56480b813c45ee2,0xda2e321c496296e9,0x29c56630168c1718,0x6e24b171928aea22,0xb171a6f70dc6e688,0xce1a296f14dc34d4,0x9ec687c3bb51c117,0x41d1b470a88cc1c2,0x3d8dc01472388a08,0xe160273e177c59,0x51414c1c22d06801,0x6b2a2e164b9328a2,0x67f400785983a944,0x41151c88ed11738b,0x11c47602ef8763b4,0x5116228a28a22b48,0x8ab988e3b46c1451,0x44114b68c3511714,0x61a6771dda3bb45b,0x6a16dd91c021d8b1,0x1c11698ec764d744,0x7628ee863bd53470,0x45a63b1d931d11d8,0xed1c451dd0c7688a,0xc76221dc03b80168,0x7708a3b164a3b403]:=by decide +kernel
theorem a14:Q 112 [0x124aa5524,0x932a1c0c21a01a55,0x2a910d24ca69e21a,0x8434d350a851a954,0xc9a9344384d70861,0x335a69abbb4900d1,0xc86537b486a10da,0x72b4d34434039a10,0xd34e33aa7b54d349,0x548d4912b9563714,0x9714daa52a9550a3,0x51a95449a7b5cab7,0x398a564b8a6d52ab,0xd2491289ca4a894,0x9128d54a4f11b250,0x594d529544c51544,0xc651b0d4ced6a28e,0x45dd28f47238e551,0x19e118ef23917732,0x8e55115e55119ed5,0x1c8b4ed2978aca3e,0x8db08ad109db08ac,0x976d0da653d53445,0x68b4d109a28e289a,0x88ad145a38bbc344,0x568e2eded184566f,0x7446688acde1a233,0x9c0d1159a934954,0x8d4912b956371497,0x14daa52a9546a351,0xa95449a7b5cabb39,0x8a364b8a6d52ab0d,0x2491289ca4a89491,0x28d548cf14941653,0x54a5513145513194,0x6c3532aab09a6aa6,0x92d585e2ae24b558,0x66aa6aa692d5318a,0xd5c6e6a98cd54d5d,0xc260f25917c27084,0xe076329abbb34966,0xd2f1371259b4bc52,0x70821c279b3527b5,0xa8a391774a3d1c8e,0x39544678468e4722,0xee651caa22bcaa23,0x3daa39169da60715,0x915d109da8e36c22,0xb25db4369b2f54d1,0x15a2d345147144d4,0x4568a2d17518457c,0x3471752689a2bb9a,0x23309f6d115a233c,0x53688acd49ec8807,0x46e2ca8a88cc1472,0x3822e8ccac2a2339,0xb54476883aa61174,0x1d53441c6ef88e2b,0x2a2a2330754c145f,0xc7e2ca8a0a60e11,0x683400b595170b25,0xc9935b9a7cd2e8e4,0x5dd1b347c6d1c8e5,0x4d446667ff714d13,0x73a38dbe8bba51e8,0xe36b9b3cd8e8e54d,0xe4b44678d7e8e45,0xe65ff287913c62e8,0x87bd133b99bc37e5,0x30bf94f7a8845d17,0x9a28a38a28fa882f,0xd17518da2ea26574,0x4668815d119a263f]:=by decide +kernel
theorem a15:Q 120 [0x925,0x51aa1492251b1495,0x3a954aa49225123b,0x52544a352a893696,0xa18637026a19284f,0x16806aeed1a912a1,0x84aff14942703403,0x50a26290a2600d43,0x2140349548d4a28a,0xe29b491a92ab9c68,0xf51554a49729594f,0x6b980c5552ab0d24,0xaa35523bc50d05c6,0x7d52954ac5154ccd,0x51b0d4ca49546a85,0x248946c5254ea552,0xa92a922534c76a4a,0x9d46a55126d2d430,0xc6e04d432509e2d0,0xd5dda48950c2577,0x98a9284e06806a14,0x4c52144c01a86428,0x6954aa552a92489,0x5ce52554a351a8d4,0xaa24d3daa55a73e3,0x438262792e29b54a,0xa6346a351a95449a,0x7b5cabb3c2b04c5f,0x25c536a955869225,0x15bd51cbc5250594,0xd529544c51544c65,0x46e6a9955584d355,0x34f6ac2d46ae29b5,0x58669a6aa69ed594,0x79a1cdff8a6d5619,0xaa9abb84ace4b1c7,0x84e109c0ec653577,0x6692cd5de26e24b3,0x5778a4e18d84f366,0xa4e48139258aa267,0xf8296e2a2c541724,0x9ac9417639a8b852,0xdc54167b162b892e,0x498c09e237f160a1,0x3a432f1516433198,0x8b05c61a2cc45360,0x4e2bac6c509c3458,0xa149546a85248946,0xc5254ea552a92489,0x4d31da92a751a955,0x9abb469b1b81350,0xc84261c740357769,0x285430957e29084e,0x6806a150c521403,0x8d350c8500f9e793,0x1f30b84d579099ba,0xf363e4c7c98d5376,0x6af35321eb0be555,0xdc37335cb5d525f2,0xbbd78709af585a6d,0x5e427084c97eb96b,0xf3aabaaba309aba3]:=by decide +kernel
theorem a16:Q 128 [0x7,0x2f361799b0b84d25,0xc2684cd09fa690cc,0x6698e136134d5e43,0x99ba3857709acd7,0x2d784970aec27c38,0x4d61325c0e184270,0x9ac264b95cb5e109,0xc21385261385c692,0x552a9249946e8548,0x53a954aa49265538,0x190a7542a146a553,0x26f0d4309ae42133,0x5a01abbb4900d430,0x96bed85485a72b40,0x350a01c5214038ca,0x86428072492405cc,0x45ca8b8c5452dc36,0x4923b19470b8c545,0x19cd6480b8130996,0x7c5b5514272114b6,0x38bbc8604e02d18,0x60b8c34509c95175,0x1518b8d37b9084e3,0x688cd1518a5b09c0,0xe426a4d10d1aa146,0xa852a6c6e04d1a8d,0x48d5524958a4a894,0x924ad52544a491a6,0xc2e292e29b44a354,0x52544c46a65592a7,0x604e409c9204e622,0xc14270d17186c924,0x9cc4770509c345c,0x62b2409c0984c79e,0x2c1426eb0c7c8450,0x9baec72181381316,0xa13908b8c34575c,0x9c3718d8a13908a,0x13909c9ce2e6c26b,0x3613613636133426,0x9b34f709b09b09a6,0xa72184d36698e186,0x184b4e47f1e384e1,0x9c0c31f1c786970,0x847e109c2134dc2b,0xb09c396f37d8d84e,0x70b8d24925528dc,0x4a1c9c2a52492089,0x495894942650069f,0x412492a11292b0e3,0xea4a132122cba928,0x410090495491a953,0x69af1434267174ca,0x4a148944a2697525,0x44a552470f44a561,0xc1e4a9949128d34b,0x1f14971a9ba751a8,0x98a1a8998a361a9d]:=by decide +kernel
theorem a17:Q 136 [0x1d9f,0x109e213c736a391b,0xaef789edd703c426,0x8b459d7f1a1a2e87,0x7b4598e867574584,0xc26eb9dc7de3ee74,0xf75d8c26e37584d4,0x61375a6e5be135db,0xae5be135dd0c96a3,0x71d0e06a3491a924,0x1255494249044a52,0x8f894942a5200dce,0x8246a49508949597,0x1f5250990917bd29,0x284100904973ca47,0xf44a9798dc525d6,0x39e816b9492e5120,0xa9ca25244a24136f,0xa92a252a9544aa63,0x52f3aff9a8a74792,0xeb1cf40be62fe894,0x5e7e484f14941653,0x40b94a8dc2daa520,0x4138381418d8336a,0x2829549241322a8d,0xc9a8aa9c0038daf1,0x6b8fe1413a38cc8a,0xca3c1c239b51413,0x9b82ef8241f80a62,0x82014018082a82a8,0x20cf3ce3f81cc831,0xbc23076a094c137f,0xaa4b0559e7c371f3,0x71a0ab9937860c6c,0xdb9ed4266b04e7ea,0xb0f0381cc834e377,0x9b3cd8e0ed41e703,0x9e73cf2eb921c82f,0xa79f3cf29867ca60,0xfb824f9e7b6f7031,0xf33a37b5c06704d2,0x63148a6901900522,0x9401209149253148,0x6412290583a8a400,0xc814804d7e032190,0xc805d317f14b2c31,0x4a54539b800173e9,0x207a0020846f28f5,0xa8a3917748d1caa3,0x8e55119e91a391c8,0xbb99472a88af2a88,0xcf6a8e44076971d4,0x640746d471b61b5d,0x60365e11a2a34406,0x8a28e289a8a8d109,0xa2ea2a347176f68c,0x2a38da233454688c,0xc270345466a4d248,0x246a928492a8035b,0xa092352352552468,0x44a46c9e7a9284e8,0x48b6e94942411291,0xcbe25250a9410090]:=by decide +kernel
theorem a18:Q 144 [0x2852954aa14a,0x146a42a894a6a6d4,0xa91a90aa02d3aa19,0x536a196068d50c2d,0xa9542a1874ae9422,0xc25b8942a1813813,0x4e9b148544034924,0x924824a3494a9228,0x291a494291a94a91,0xa92351ca4213a924,0x91f1d04954a54b25,0x250995105928d24a,0x146a952a86691512,0x4a552a44347401a6,0x9a8542a550a44321,0x9efe2894a434da96,0x181a21a21c3a4f81,0x345469a6438432de,0x2d1a890f18435115,0x19f1cd84d8653e6c,0xede13546684e3ee6,0xe9dc86690cf7e6dc,0xc8668aea6133590f,0x5af09ae135c26b84,0x566b84266b85c709,0xae1259ae5aea38fb,0xc31f7099af372d78,0x5c6138fba8e3eea5,0x95295295256292a2,0x65e0fa4a59496921,0x4f4ea4a8994c6a55,0x2a954b2a6d729585,0xb87b79296d368994,0xf5e924aaa7978a4a,0x8994c6a552cd5226,0x58a4a29d9e525cb2,0xcb2ca9b3552dca5b,0x9659799687296e53,0x1cb2f30dcc9677f2,0xdc25b9717ccb8b2d,0xc81d172d2f17890c,0xb7433af8a7a71451,0x4515d68e04504b62,0xca08cc5298a28b43,0x141145968608cc5d,0x687db14504762b15,0x9ddc11412d8b2d0f,0x160d0c545d0fb68d,0xc5a183531412dd4,0xe40e2ca2a2e860a2,0x96d136870304660,0xd0e8675704665b4d,0x8343e4f3e797859e,0x3cf0e4b85d47f370,0xbcdc2ee7b3259dfe,0x16777d9e6f664b8d,0xb9dbcd79ba9392c9,0x721f96be6e3ee74f]:=by decide +kernel
theorem a19:Q 152 [0xfce2da,0x3bb4776c43bb451d,0x8cc5470ec768763b,0x1d8ed1158ec5a18e,0xc1198ee025b43b84,0x760d0c77aa63b445,0x63bd53451447711c,0x50ee11da22b1da22,0xb1da23b158ec7707,0x61343b847710ee11,0xda22b1d8ec763b90,0x8ed00d2aaa46a557,0x292b1455529254d2,0x5ae52c7d751554aa,0xc346a352a692d72a,0xc2d1ab957673104f,0xbf15c496a9558695,0x5ce51554a552aa9c,0xe6a9588f8f15d4f2,0xe998aa65246aaa14,0x6a4ac5214ea48d4a,0xa851a91f3d4853aa,0x150daa190a01a84d,0x25a8558dba354331,0x50c87125a01abbb5,0xa86139c09a86286,0x42133c7a01c8500d,0x2a95469a4b4aab0b,0x45468d86e24b4caa,0xc346a46aa8d4aa51,0x4353292352a95aa1,0xa9946a35150d4ea3,0x51a69ce628d88d86,0xe27874ec353aa92d,0x584d3496ac2cd571,0x57154d35aa6aa2b5,0x71b1aac33496aecc,0x570e37354d259a4b,0x25d6df1cda8e3eea,0xb0e17890cf7f892f,0x3677f37135278faf,0x8f9f6a22bc234723,0x91c72a88af08d19d,0xe4457aa68eca8ad1,0x15ea9a22bd534456,0x3b4711dc22b25a22,0xbd53445688ac5673,0x445688ad1c4579b4,0x4d1592d144568e28,0x9a2bb9a22b159ddd,0x115a22b445688af1,0x25a22b3527b5a8a2,0x2bc2347238d471ca,0xa22bc231de4457aa,0x68e445791c72a88a,0xf54d115ea9db084d,0x115ea9a22b44562b,0x39a21315cad115a3,0x88af3689a2b25a28,0xc22b35a38a308acd,0x688ac5676f445688,0xad115c2e34457892,0xd1159a9349249248,0x252a494285413a94,0xa94a923528523521,0x629084ea52a52a4a,0x4a112925104a2410]:=by decide +kernel
theorem a20:Q 160 [0x28,0xaeb14662eac1c7ef,0x4504597904662ea,0x28a28cc5d5838117,0x5199fdc116519a6c,0x1198ba8a33156609,0xf9cfae08a08a3304,0xa62ea8acc5398323,0x1466096e472a7146,0x60a20a23304f4e8f,0xa08cc11982330467,0xcdec5146628a28cc,0x515d68da08b012da,0x165141a1c1751457,0x58a28a2c42c14542,0x8b0516d885945968,0xa08b012da1658859,0x45b45145928a8178,0x5198a2db9115822b,0xac1d012dacae0686,0xe11ec7efc0e162c,0xe056c0e074595c0,0xedb4daacac595db6,0xd15c9949246a48d4,0x9209249428fce827,0x5295235235235285,0x235246c9e7a9084e,0xa4aa528a94942a52,0x552e528945426524,0xac49454209252caa,0x552a46c52544a954,0xa92954a90aa4a895,0x2a9654da9654da96,0x58e7ae5430b6a592,0x96d368994c6a552a,0x50c50c9512a150c0,0x9a96286428072540,0x352a951a692d2b2a,0x6d119a361a5b81a6,0x5561a352352352a9,0x450d4ca48d4aa56a,0x86a651a8d48d8a1a,0x9d46a36628d8a1a9,0xd86a752a9552c29b,0x46a34d25a55585a5,0x4d46c09a361b892d,0x32ab0d1a94aaa46a,0x5528a1a99491a954,0xad50d4ca351a8a86,0xa751a9536173146c,0x46c37585a761a9d5,0xa52a35428d50a35,0x28a2529a9b52a352,0xa90ed405a75432a6,0xd432c0ed19a86425,0xbc5a5542692d42ae,0xcd1a6c45a86628d5,0xa361b9c09db3b4e,0x9b110e438dcd4403]:=by decide +kernel
theorem a21:Q 168 [0x239cd86f2e6c26b3,0x51bf09a8d7342669,0xcdd1c26b3519e43,0x3518e8bf0990e186,0x766be1c21325c3a3,0x84d709ac272b84d6,0x1325cae5af09ae77,0x84e1499ae43f3b7,0x1b8d16e6c26c26c3,0x1f73515ea334264b,0x3586433486690e3e,0xe6a29c575309dcc8,0x7a3861159ae1099a,0xe171c26b84d6a384,0x264b85266b90fa8d,0x272b84d70b8cd6a3,0x49a4d13e897447a2,0x1d0ff3b743ba1be5,0x686742fa15d09f73,0x423a0fe56837359a,0xd05f89f35cae5ae6,0xb8fbc7de566b90fa,0x7cfff1f790fc87d,0x4e6c26c26c31f73,0x546684f166b0e134,0x86690cde538aea61,0x3c590e970c30c26b,0x35a07c27084e070b,0x8e185470a8d279b8,0x61719ad469349a05,0xcf6bb3daecf69361,0xc0cf6bba5d2cf7eb,0xa5a03d00ebb5dd8d,0xc721f90f9ffe06e3,0x49aee56bb25b8e4b,0x259249ac2d8a08ba,0xc1759ccd654dc964,0xb259aca9b85b9639,0xe29a09a2ea5b4dce,0x6531c93585b160ba,0x8ccfef05d673358b,0x31679e7df160a539,0xce59c398bab9a8b8,0x53dbef45d45d5295,0x4aa548d8a4a89494,0xb2c0d4a90aeb5254,0x4ca7b52a52a95292,0x4a8952a95236292a,0x251aa585b52c5254,0xec9502d2952352ab,0x98a2aa9492a692d7,0x2963f7a8aaa5561a,0x4955ca954062aa94,0xaae525628aaa52a9,0x59aa5628aa662a99]:=by decide +kernel
theorem a22:Q 176 [0x46a4bd24e8d50a,0x35428d4cc26b46c3,0x4269b549ac349249,0x32b1a1386aa4d61a,0x49254e064a894923,0x4d437c5254ea5945,0x51269ef32ca4eb39,0x96554d1a8d84d68d,0x50a351b0c7dd1b94,0x68d492491a8dc8d8,0x6ba9b492495c0c35,0x3ad248d350cf1435,0x3a965154c9ac3cce,0xa93a6e65946a3524,0x924caca4a9950a35,0x42a937478568d928,0x4f168934c68d5524,0xa9c0c951292469a8,0xcf88d92b4f169d4b,0x286a24da5e65949d,0x6732ca51a49250a3,0x53a915254ca48de5,0x2651d2544a4a150a,0x44321a13e292a01a,0x21a4528e1a8921d2,0xd10d34e1a73c09a2,0xa39284d368921d2d,0x175d49a6ea2eba8d,0x46a4924994ae5155,0x4a851a8d8523e8dc,0x68afb68d8a84d368,0x934c69248872e062,0xa8934c69269a34d4,0x53c5254ea3534f28,0xaa24da5e65946a75,0x9ccb3922f8776a39,0x177239115e35119e,0x11a391c8e6754c56,0x88cf6a8e44768c71,0x5a11d11da2131dc2,0x2b4878ee87aa68a2,0x88ad144268c288ad,0x1458ad01e88cdd45,0x151a308ad20e8e2e,0xa22b15a22b15f0c1,0x47f8268208eedc0e,0x641cc839505d63b8,0x413728c13732a3e1,0x826ed4269b049919,0x8f0381c0d3aa62bd,0xa824d4cc781c3b45,0xfd4d07f8763b4582,0xd3db6c43c43a9a01,0xf32cecab3996523d,0xd1a91de924932b29,0x2a75a851a8868d44,0x3549ba3c2b0646a1,0x492549ba3c0d4e10,0xc269b4922190d06f,0x149534d2ca10d124,0x3a5e65949a6ce659]:=by decide +kernel
theorem a23:Q 184 [0x25fcd84,0xd84d863ee6a8cd09,0x9acd61c2690cd219,0xa97715d4c277321d,0xf9e186184d66b4b7,0x84e1099ae171c30a,0x8e185c66b8e3a8d2,0x79b861719ad46934,0x9a59dd01ba037406,0x937586038fbbaa37,0x406eb4dd69d2dd3d,0xb4dd4af8aea60301,0x80d76037180c06e3,0x71a55e10180dc6e3,0x90f80c06a301a8dc,0x64b469a91a92651b,0x9495529251a4a9c9,0x17064a8947798d42,0x8d50a4a79b4974a3,0x528f36e78560a51e,0x4a134da49fd4d26e,0x9248e745ba27e292,0xaf52ca2a89413a05,0xf32ca4ab39965428,0xd50a353309ad1b94,0x68d9284cd68934c6,0x8d3524932b292aa5,0x2492a7032544a491,0xa6a25e292a752ca2,0xa8934f799652759c,0xcb28868d50a351b0,0x9ad1a8a8d1b2509e,0x2d326b0d1a91aaa4,0x8d48a92a65249256,0xdb64a8949234d46f,0xc5254ea48a86a24d,0x3da2eba93aea2eba,0x9248d553a915254c,0xa492851a9328e92a,0x25250a85286143fc,0x52540349150d44c2,0xbb50a8604d432509,0xa6d3b0a4d175d480,0x6ea2eba8868d50a3,0x5428dcca8d268d8a,0x84d36a934c68d492,0x48d9728aaa4d61a4,0x924ae062aa949234,0xd457c50d4ea59455,0x326b0f33aa4e9b99,0x676b514722eec684,0xd12de91a391c8e65,0x1cca22bc43446795,0x47236a35d4687746,0xd44276c3696f54d1,0x45151a2884d18547,0x1f745468caa381a2,0xeba8a2a375268c28,0xe2ea26ba8a8d4693]:=by decide +kernel
theorem a24:Q 192 [0x3229000000,0x406432190c82231,0x486690000400c80c,0xa0c80820694cdf48,0x68337d34e66c6ea6,0xab06e0e0da8e0703,0x81c23069c0e07020,0x80c47add688f5b95,0xb5d11b0f6db2b99d,0xb2b9911eef65edb1,0x5c93fdf4567315c6,0xc56ab15fa135e290,0x450e8a4321,0x90c8640000040623,0x1820040a04a7,0x1af21cb3c868321f,0x2c867321c6ea76b4,0x924920924d3a48a0,0xafce9248d485691a,0x92351ca42154d249,0x32e82497f4824b3a,0x816b96a924927572,0x8a864a038e7a7524,0x90ad1a9328e92a25,0x250a8528614c7c52,0x540350a852454851,0x30a4d3b0c7dd428a,0x8d429d35868baea4,0x375175d49a74924,0x8568d4ea4549508d,0x72924887cf0d1c2b,0x92eb034d34942a12,0x1a67d22190d30f14,0x9534d10d42922a1a,0x8921d2d10d10e148,0x3a22b45469a64331,0xa24375269ba88ac8,0x68d492492652b943,0x53291a8d48d8520e,0xa9c6e2a1a9937669,0x248872f0d538186a,0x699bb34934d1b143,0x53a8d352ee9a7943,0x53a6a57f54cdd9a6,0x5cd84d84d8531e69,0x2d46684cd66f09c8,0x6690cd21a61cdb98,0xaea6133590f5bf0c,0x309ae1358acd7084,0xcd70b8e1359ad2df,0x9ad47084cd70b8c,0xd695751c7dcd72d7]:=by decide +kernel
theorem a25:Q 200 [0x1cb2eb,0x2eb2eb3ab2036406,0xc80d9d7975d75d75,0x26eeaee6e261b8df,0x9af0ae6b94f9af13,0xf9b9980000006401,0x8001901900320067,0x20009c70936d20d,0x7abd497f47351bd6,0xb00001d029c1d003,0x219000c03a1d0007,0x500c874321dd230e,0x808610b6c568387d,0x87d84e70c6d476b0,0xc80000000400c8a5,0xddd80c8059540029,0x58001140010041a,0xdb3659e43af79be9,0xa977368cf53b4fa7,0x1d975975975991b2,0x36406c80d911bad,0xd49baeba2349bb23,0x7437130dc6fcd61b,0x35a5bcd6738fbdac,0x53480c8005208003,0x20006e0e032190c8,0x5d29bf0c8a41118,0xa9b7000a50010415,0x6daa8357df7d54e6,0xac6d96ab148a4321,0x90cb2c30ce918643,0x2033480060000022,0x1940041037d34,0xa70a0cdf4d399b1b,0x65aac1051d81c083,0x49b81c0e07038460,0x80f239191e471a8b,0xbb6d95cec8d27b65,0x73aa36d8ad07efaa,0x339a8e36a365a8fd]:=by decide +kernel
theorem a26:Q 208 [0x520051786400,0x30003a400c0018ca,0x30400031680c0018,0x7400c3b8460bac00,0xc33806e26430d90c,0x36430d90e53e4342,0xf8aed6190c800000,0x2032ea89c321975,0x43e1905911a85c32,0x7480002280190c,0x82c8643229041b13,0x3436438df9a1b365,0x3e6a15ea76b12300,0x1d0c81800180c8,0x2c0c080180030e80,0x18c03000619c2460,0x61975868dd2351c,0x4c871bf2186c867b,0xf2186c8684f51dac,0x283c0000004619c0,0xc000064e044600,0x180030e80d3ef80,0x6000c320061dc308,0xf48c371321c6fc86,0x1b21ca7c86987218,0x6c576b0540e0a7fd,0x1c0e07038460b394,0x60e07020bac4781c,0x23b708edc23b5d11,0xa7df08f08f08f637,0x3a1b898ae37e1b0d,0x8ae53e2b4238ae66,0x2b0d8a9ef1591454,0xf3a208a08a0f22da,0x9df15906462b20c8,0xc5641141141118a0,0xbac4608a0baed079,0xb417582eb0410dc4,0xea7347a9cd1c361b,0xa9ca7ea683fa9dad,0x3aecbacbacbac9ac,0x80d901b2036446eb,0x75d11ba9375d6188,0xdd11ba930dc4c371,0xbf3586cd729f35a7,0x3e676b0414760703,0xb5059c23059b41c0,0xe0708c1e708c175e,0x708d135174dc23c,0x23c23cee91e75971,0x315c6fe7785715ca,0x7c5682f15ccc5733]:=by decide +kernel
theorem a27:Q 216 [0x196,0x406400010009180a,0xf00a81c50a2f0c8,0x74293d98bb811805,0xb317f04462a91c00,0x9d700f20271c5208,0xdc4c372af0d86c3,0x61b3e3ca7d32e89f,0x99dac3a190e8643a,0x190646190cb20000,0x2052000011400c8,0x5901914820d0d9a,0x1b8436686cd94f9a,0x89791dac00cd2000,0x880028bc320009ff,0x4f3801d0ea2e8743,0xa1d0e8751118743a,0x1d4443130dcabe10,0xdc21b8653f0a23e6,0x76b0030c87432197,0x58619ccc8d86190c,0x80cd20018000008a,0x200646640643381a,0x1b36cff0c6fcd0d9,0xb29f3510f33b5800,0x6690300000e8640,0xc0801d0e87467407,0x433807432eb0d1a1,0xd86262b8dfc21b86,0x53f086e143fa8ed6,0x649c1d00000,0x8c3381003a03a1d,0xce80e8643a1dc348,0xc3b0c4c572af8437,0xca7e14c7c21b51d,0xac1051d81c082c9b,0x81c0e0703ce11820,0x3c0e351daa38468b,0xba4795d23d8dcec8,0xe76ea3898ae37e1b,0xda8e53ea343ba8e,0x66a30d86547ea370,0xc874321d0c874320,0x7402c9a00000,0x22801900b2032290,0x41a5334a61b8df9a,0x1b3653e6a1be476b]:=by decide +kernel
theorem a28:Q 224 [0x30c865d498643,0xa1914ba19d230c86,0x4066900018000008,0xa200646640645381,0xb27f3727f0c6fcd9,0x3f9a73351bf3efb5,0xcd829814885a582a,0x229a302b239158d0,0x8ba8a45045db635e,0x3ba7fdb27fb64ff6,0x9ced46bdacbb64fe,0x190c8000000203a1,0x90e86452e8641118,0x6452000011400c80,0x5901914820d8d79b,0x27f21d91cd93f9a7,0x33519f53b5a97e64,0x5116cc0db6dbb5d1,0x116bb81dadd6ac68,0xb5db75a814e35e3b,0xa7f8ee4fe3b93f8e,0xce63b4638eeb1e3b,0x93f8081452b40601,0xe8a1944221022db,0x6db683ca808a0836,0x836da094e35e3b96,0x78ee45e3b93f8ee4,0xfe3b398ed17e3bb5,0x8000003200640180,0x32032032048c06,0x702000290004a269,0x6836836966916e8,0xffb58e006190e86,0x43a1914bac30c82c,0xc8c3219029000a49,0x8000001608a006,0x402c80c8a410694c,0xd29c28334366accd,0x457c8ed6190c8000,0x2c101d0c865d5,0x2b86452eeec320b2,0x230c8a4002924022,0x801900b203229041,0xb133668e439a39a1,0xb36b6e6a29ea7abf]:=by decide +kernel
theorem a29:Q 232 [0x1d00000001,0x9009019019181009,0x300027bc04d7809,0x36d7a906bd47348f,0xf51bd6b15720122a,0x18405003405740a,0x2800002822825304,0xa60cb3c141dbcb04,0xe60c6c1b58000000,0x2401447009019003,0x2006400ca3d30290,0x126da41af57abd47,0x351b65aad64429b5,0x40a211d2348e58d0,0x822ea16b6c7683b7,0xdb7db4e76c6ed65d,0xbe86400000002012,0xe98c00032088c026,0x90000080c801040d,0x6d9be90eb5e6fa6c,0xdbcd8dd4d5744788,0xda8896eb0116db84,0x72dc85aea085aeda,0x9db63b8ff8efd1df,0xa3b398ee363b558e,0xfd000003200014be,0x6407406400c801,0x947a601210000400,0x51af5737527f527f,0x527f47348e765dac,0x19640020019000,0x2201d7526007443,0x40003a83a1d10431,0xaf93fdcde193fc32,0x7f86eff0de5d976b]:=by decide +kernel
theorem a30:Q 240 [0x480e804e0000a0f,0x190060936d47fd7,0xa8e6934ebd51b46d,0x60000024521d1806,0x400090c80ce04004,0x874075d4fbe01975,0x8609030ceab0b6c8,0x75af87d866df0a67,0xe18da8f8fe000006,0x4521d18000064120,0x338100121d01d754,0xae8065d618240770,0xceeb0b6c8722f87d,0x84e70a47e1043a8e,0xd6032032001000c8,0xc801d1150000091,0x10002019101b1af3,0x64ffadcdcd93f9b7,0x7f36f2fada7d1808,0xb80060208394ce33,0xb288ea5fca07db5c,0x1e652645b68c7ffd,0xf5139a291746368d,0x63d1f419ac888384,0x70104102820a00d2,0x8200b38a78a7a49f,0x6fb8e7a37957bd00,0x12290e8c00001,0x209019c080090e80,0xeba9f7c032eb0c12,0x619d5616d90eb5f,0xfb0cdbe1487c31b,0x51d63c0000048643,0xa3000000b0480ce0,0x4000b0e80eba9f74,0x32eeec121d18675,0x585b643af7c3ec34,0x678520f0c6c5769f]:=by decide +kernel
theorem a31:Q 248 [0x90,0x8004820002902900,0x8a026da8da41af57,0xa8e6a51e0da7c042,0xc0410e82060b2a28,0x666642caa40e533a,0xe9f4c1523820a6dd,0x3346bf29df20e79,0xfcbc73c947d1bd6b,0x480000482408000,0x120901988004824,0x7500482404002c3,0xb350ec12b6e5d0fc,0xbeca7397d85e78da,0xc000004824040000,0x1209022001209019,0x75004824080321d5,0x2877096eef2a0e5c,0x77ca73954df0bcd4,0x76be59759759759d,0x5901b2036406cebc,0xbaebaeeaeba93775,0x764ff1af93fc6fcd,0x727f35ddfcd77978,0xfbdac00000000012,0x120067000000901,0x900338100051f814,0x80936d52bd7abd47,0x3492f51bd6b00000,0x12290e8c00001219,0x19c080090e80eba,0xa374032eb0c12061,0x9d5616dfb22f87d8,0x4e70a49e18da8ed6,0x1d00010000320,0xa44403a000ea01d,0x1974c623aa80cba,0x2085b643917c3ec3,0x1b8749f0d39d176b]:=by decide +kernel
theorem a32:Q 256 [0x55578a28a28a8e,0x4504b62ca08cc51,0x18a28a28228b2d0c,0x1198ba8a2823b158,0xad51e08a096c5968,0x78b06862a2d1a18a,0xc504504b62ca2a2e,0x860a2096d1368703,0x44574304660d0c11,0x996d360d0f9f5aa9,0xe16a9f54b92e179b,0x85e6e1773d992e16,0xa8fd9e6e164b8f7c,0x6dd50e6bcdcb5e36,0xf9b2592e43f2d7cd,0x92e43e0000900320,0x4009009019019,0x32024001000020,0x136d20d7abd5ea39,0xa79c558a4520974c,0x6190c8a432198686,0x4320134800040000,0x80001980041064d,0xf4d65c28337d34e6,0x6bcf1558a6901900,0xa500032009a80c8,0x64320174c5fc3229,0x4aae40029800410a,0x556daa83565df2ef,0x977aab355e7aaac5,0x2290c8a432199a86,0x4320334800200000,0x40000cc00208326c,0xbbcd65c283365de6,0xaccd79e2ab000000,0x290002400400090,0x29005208a000a4f0,0x936d1cd20d7abd49,0x4f51b078ce000000,0x9000148008000a4,0x4500169b694fe9,0x6bd5ea39a8d836b]:=by decide +kernel
theorem a33:Q 264 [0x4920,0x4801025024001251,0x5ae9020ab3e240c6,0xdc56fcd47ce5c55b,0xc39e79c9a7c93012,0x4515ae21326cac78,0x2c42cb265056d8b1,0xff17d1555e29cd17,0x98b19717d14d2032,0x8001901900ab1,0xc064321900ba62fe,0x1900ba62fe951559,0xe29001601085282b,0x135655ea86c37677,0x5554ea9ce675b003,0x3480020006452000,0xabf01d0016110e86,0x4521914a543a83a8,0x43130dcabe1b3bc2,0x1b8553f09ce675b1,0x48a432cb0c52016c,0xc5fc53a46190c80c,0xd2000800000880c8,0xb1820ca0686cdb,0x3fc31bf34366aa5c,0xd39cceb60ab1c155,0xfa381c0e072a0d39,0x460e07020d223c23,0x76ac1c23b72b6ba,0x2361ec23cae6446c,0x3db2b990dc4c571b,0xf0dd9dc56a8f159c,0xc575b1586c1051d8,0x1c0e059ca834da0e,0x7038460e541a708,0xc1dab05174dc6e11,0xe57322361e376573,0x2cb898ae37f3bb3b,0x8ad50e2b398ae662,0xb99a9654a5492562,0x92a25252a485557a,0x92a26531a954aa55,0x2ca9b5ca5616e2ad,0xe4a5b4da265a5a49,0x2aaaa9e292a254aa,0xa89132c499964a99]:=by decide +kernel
theorem a34:Q 272 [0x105,0x1d81c0e072a0d368,0x381c0e118395069c,0xe44468ba6ec23db,0x2b99db2b9d11a4d9,0x71af15c8be77cb15,0xacc560cf15dac578,0x1f00000012300918,0x3201203206040,0x52020028d7a41a,0xf572d1cd2bfd46f3,0x2c48c00032001800,0x120604000091a02,0x4609021c6e0c8d28,0x51c6bc57647c87e4,0x3d4790f51abdd47a,0x7f51b2d5fe6c26c2,0x6cede13546684d36,0x6b0e13546af73546,0x68aea6134dd4cc70,0xc30c31f709c21381,0xc2e386151a4e5708,0x4c9709ee3eea3bdc,0x21381c2e351a4d26,0x95552352e5256292,0xe29b54a495349692,0xcae752544a351a8d,0x5cab0b46a56620ab,0xbe4b8a6d52ab0d24,0x958a4a0bc1aa5225,0x59aa8aeb149659aa,0x652a9546a551a692,0xd1b0268d9284e069,0x955868d48d552552,0x8a4a99491a92b549,0x5129246c525c5369,0xd4893662a1b8c525,0x961a9d5496ac269a,0xac2cd57157154d54,0xd5456ae36354c66a,0xa6c24b45c213b1aa,0x69b4b25e39b51e39,0xb54c7890f1c5e2d4,0x66a4f2b9f0eed470,0x8d1c8e471caa233c,0x2347222bc8eca8ad,0x119ed51c88ec5688,0xed1c47708ac963ba,0x1b4f47aa68a2d315,0xa22b451c4579b44d,0x44562b45147144d1,0x5dcd1a190d119a22,0xb44678a6d1159a93]:=by decide +kernel
theorem a35:Q 280 [0xc80190000163e01,0x2032032032006405,0xd300080001009b69,0x6bd5eaf52cd041d,0x96ab0482432090cb,0x2630ced432190190,0x8000008800065,0x1040df4d29c283,0x37d35666c6d96ab1,0x48a412e98c321914,0x8a59618651a190c8,0x4d2000100000110,0xce00528206fa6,0xd1fe1419be9ab334,0x1ff3ef55ac7e236a,0x284b7598116e9adb,0x45d6d42ca2d7703a,0xdd6aca8b5dc8216b,0xa536d8ee3fe3bf47,0x7e8ed663b07b8ed5,0x63bf453480c80052,0x800190002b0f0190,0xc86402e98bf86452,0x951562e00148200a,0x504156daa83567ef,0x3f79fbaab3541df8,0x1f558019a4001000,0x3229000583800075,0x10e86452190ea543,0xa03a8210b6e7ee83,0x867ef0cfde159c20,0xe7c0fdac52290c8a,0x432cb0c33a46190c,0x80cd200080000088,0x670019410367e,0xe6d1fe1419b3f735,0x666837f03eab0561,0xe0ac1d1c0e070395,0x69ca30703810691,0x1e075a23c23b72b6,0xba2361ec23db2b99,0xdb2b9911eee7eedb,0x15c93e7ef3f715ac,0xc560d715aac573f7]:=by decide +kernel
theorem a36:Q 288 [0x20e8019148,0x601d0e80880c8a,0x432294a874065041,0xd36266a0e10d9a1b,0x35666877e66ab8b0,0x5324428aa288a88a,0x68cb247208ba8a08,0xbb6b6c7683b65df6,0xcbbed59da1d7b597,0x6cbbd69f32288b66,0x45b6cd6db45445a,0xee076b7216a16bac,0xb6d8ee3fe3b9778e,0xe5de3b598ec39e3b,0x558ee5de09148000,0xb0100482412190,0xc80593830c8a52a1,0x900520b000200029,0x400a5721055b6aad,0x1d5419bcb5566aca,0x3ea6ab0058282b37,0x410c80010c80200,0x58a19062072cbc19,0xd30562e810603a35,0xf967f9073cfe5e59,0xe093e577eb580480,0xc800528001900037,0x70006402c02c215,0x66e0014a002082b8,0xf75506ae3df1efcb,0x5566ac6f91eab441,0xc283ae0e0022820e,0x5978cce1563f961f,0xa6cb2b85c2e45b68,0xc7ffde5a2b34422e,0x8ab9d155a3247000,0x29048a40c000c80,0x48240c080090eb2c,0x30194032cb0c1201,0x3950190cb263da87,0x7035b66c93e1e59a,0x733564e6843c56ab]:=by decide +kernel
theorem a37:Q 296 [0x1d000004003209a4,0x400974c60001d,0x8eca012007404108,0x5b643ddfc3ec3ec3,0xa5785e6135580290,0x487400040290480c,0x8004009048643a03,0xa03b1d3404108596,0x43917c3ec3ec2738,0x732e1355c9222049,0x228b5711d905a23a,0xd3e0b1415962c7fc,0x5f45f453987bde62,0xaac5658009048740,0x40091480c80040,0x19048643a000ec77,0x50104216590eb5f0,0xfb0fb0cdbe17984d,0x560024121d000100,0x2412032001102412,0x190e8003b1d943a1,0x8216590ebdf0fb0,0xfb0d19e17984d560,0x48000001201201,0x2000c81100481000,0x49b6bd4835eaf5,0x1cd3ce32c0000000,0x6405a78019019019,0x3200651e981480,0x8000009b6906a5de,0xa5dea5de96683cec,0xb5580032000cc003,0x20000401d0e8003b,0xd0000e80820ec37,0x27977dcbe1977c32,0xef86e7f0db5d96ab]:=by decide +kernel
theorem a38:Q 304 [0x32,0x2000900320064088,0x4ae4eae5ea5dea5,0xdea5deae7eadaf15,0x6002412000020090,0x48000100243a0904,0x86452950e8003300,0x820ab6d541ab487,0x8796aacd57984d56,0x900900320,0x100048048019000,0x88000049b6a95ebd,0x5eaf51cd3ce2ac00,0x48243a0002004824,0x64002204824321d,0x763b2808210b2,0xfd917c3ec3ec2738,0x5e61355800000014,0x80e8148010000100,0x4996bd5ea41af51c,0xd3ce2ac000000080,0x2406400200480c8,0x8e87404107612,0x990d070fb0cbbe1d,0xdbc3bc70994c0640,0x6600190e80006,0x66a0520002000064,0x41036e4e6cbbf5b,0x979b2ef36e7e6db5,0xf5558a4000000400,0x9000129000000100,0x820ab2d5f55f487,0x5af566deabcd16ab]:=by decide +kernel
theorem a39:Q 312 [0x9240240019400,0x48026a812090482,0x49318058654ab900,0x4eba04810412c6b,0xe5b9bcb27f964ff2,0x9cd6cf48fd6d6000,0x64940000000b04,0x8b0001d00b0482d2,0x683a000582450287,0x54a1de635fcdcdf9,0x93ff2738691fcc9f,0xc676b0482412190e,0x8241d43219000019,0x2500000011400194,0x1900100834a6694e,0x19179b27f34e66ca,0x3d976b5b39b09b09,0xb0d23cd94784cd09,0xc9fcd29c2690cd21,0xd2cda58aea613c59,0xe970c30aee1359a,0xd39e1384d61381ca,0xe3cf0b8e135c2bb1,0x5c21335c2bb15f0e,0x13584cd62b003800,0x240801220048,0x52044136d7a906,0xbd5ea39a79c55800,0x1204009009,0x52044000936d1c,0xd20d7abd5ea79c55,0x8092483a12e50252,0x2400025ca4a2d5d2,0x9d3e9a9235f16bf1,0x73d9ec39cf3de71,0x9600245200029080,0x2412000002c10090,0xe86412950e800528,0x820ab6d541ab48,0x787d5566ac6d96ab]:=by decide +kernel
theorem a40:Q 320 [0x14d2eb2,0xcd2cd2b876596526,0xcd2cd22301b34a8d,0x26cb2ceed5655752,0x61b89dcd066b0ddc,0xd677310bcceb6190,0x80cbac301,0x900b22301da40000,0x2032006504193626,0x686c875af34366cd,0xbcd107d4eb6b7f05,0x15bba201b4460da0,0x8b6dc2306dc88b5d,0xb50b50b5d0dc4c77,0x2b71d86c761b1dac,0xc762071dd6c761b4,0x924152b209249549,0x73015150a9490482,0x4ebc89c957c0dc0d,0xc94fc0ffeb5c0d80,0x14801900018000,0x32012052002c0650,0x200a4009d7000102,0x9b6906bd5ea39a5,0xb7a0fbeb58000005,0x2800000016091600,0x3a0160905a4d074,0xb048a050ea943,0xbcc6bf9b9bf327fe,0x4e70d23f993f8ced,0x60904824321d048a,0x5d31864134321900,0x29242000000228,0x32832002010694,0xcd29c28337d34e66,0xca3d976b5b79b09b,0x9b0d23cd94784cd,0x9a6cd61c2690cd2,0x1d2cda58aea6134d,0x90cc70c30aee1359,0xad39e1384d61381c,0xae1ddc26b85762b8,0x4264b85762be1c26,0xb8576bb09c0c5693]:=by decide +kernel
theorem a41:Q 328 [0x2,0x8aedc108020e06db,0x573e85a0316e0723,0x85a035951680ed48,0xb40685a030dc4c7,0x73471d86c773471d,0xacc762471de2dc77,0x330575e0ae9d1c0e,0x702ce06d5cf8381,0xc0e06911e075aec3,0xb08f1bb6d9d11ae5,0xf611ec2311eec371,0x315c6fc361b15acc,0x5623f1586c573349,0x249280c555292496,0x52c8a4ae5154ccc,0x238aa655dde313c6,0x37e130de2b3c446e,0x2bade21b04147607,0x381671a0b368381,0xc0e11838d05d7814,0x5d37611e11ec23ce,0xe74469365c4c571b,0xf9d86c5729f15ae3,0xc5732715ccc00000,0x52005bf81480c80,0x19003200651e9814,0x808051348341b41b,0x41b4b3422f99d6c0,0x19000a507452290,0x101d0e864521,0x914a543a02200a50,0x41d5626aa0d50dc2,0x1b5566a889e675b0,0x6400294406400c,0x8002ddc0740003a8,0x9a0075041d86e4e1,0xbb97c21b84370dcf,0xe1b4bcceb6b22103,0x970e814423a4691c,0x8e3422822ea2822e,0xdb131da0ed0dda1b,0xb5676887ed99da1b]:=by decide +kernel
theorem a42:Q 336 [0x41c08401a703975,0xe82edf614175e141,0x75e1415f3aca8a0a,0xf7c2052001e50053,0xafa279078361b0de,0x59e143e993e99e05,0x7ae084117576e0ae,0x9d008e0723822eac,0xa845d45201175045,0xdb6261b41da1bb69,0x7f6aced13fdb327b,0x66608381c333b02b,0xd708228a036480cc,0xa19944368d9fed8d,0xfa21b4566889dd19,0x93a3330414760700,0x5959500d20820c08,0xa0a01029000b280,0x2ce65e65e41a21bc,0xb3c437d327d33041,0x5e7828ec0e041c08,0x450450082820802,0xca00b3997997a37e,0x886f2cf09bf4cf4c,0xc32bc75df80190e8,0x190000000590000,0x2280032820c9a5,0x336bce1b419a1b35,0x666899e673349249,0x280b29249651554a,0x5913525728aa6556,0x1cc238aa655dde31,0x3c506130de2b3c44,0xbe2b993e21b04147,0x60703802c8288380,0x395050a1029000b2,0x802ce65e65e8dfa2,0x1bcb3c257d327d33]:=by decide +kernel
theorem a43:Q 344 [0x29a5d659a59,0xa6474b293659a59a,0x446036587488d88e,0xeb2cb0d5655753ee,0x4b89dceb5e1b0d92,0xe6de4b15fcceb60b,0xfc161ba381c0e07,0x8c1a728c1c0e041,0x7588f03847688f08,0xedc23b5d11eef08f,0x8f6cae6761186e2,0x62b8df86c362badb,0x8ad85e2bad8ac374,0xd2eb2cd2cd223659,0x49b2cd2cd22375b3,0x4b3bb7776235cbba,0xceed961aac88dd49,0x86e27738df86c377,0x3adbdcd84f33ad81,0x480e8005285c638a,0x452181e190c805d3,0x17f0c805d317f4a8,0xac1f000001603800,0x100528209ef5626a,0x86d54186c36aacd5,0x157cce69e0000001,0x81e052000005ff80,0x4284f3a89a9a3a,0x41a0da0da59a153c,0xce69e28ac1f02914,0x560b8b0f80281451,0x718e0554cf000028,0x2bf714514129835e,0x70668e0a0fa61b05,0x6608a7c19a78003a,0x181e2900054cf029,0xc8a4002d01afbc0,0x1680186452190eda,0x230030006ad56a77,0xc371321a0c861b21,0xcd1c86b3218a5e67,0x34f0580e0affd1c0,0xe0702bf7c0dabef0,0x70381c0e11dbad11,0xec23db6d847b08d9,0x71315cabc361b15a,0xcc5628f15ccc561b]:=by decide +kernel
theorem a44:Q 352 [0x4111836a38,0x1c0aca806904164f,0x820c430a01050069,0x50050069c53c53d,0x1bfb437967887fab,0x7836082c8f0592e8,0xe070208381185057,0xee08201a41401401,0x6714f14f46fc361b,0xcb3c2ffd5bc1b492,0x49280a4925925918,0xaa75561a4ae5154c,0xaac39847154cabbb,0xc6278a0c261bc567,0x88bdc575bc436082,0xc8f0590e8e070381,0x41641c0e570a082,0x8069050050069c1,0xbc1bd2af0d86f2cf,0xbbf56f06d8fe8a2,0xc77c8e472391d4a3,0xad5cfda8db4a8d1c,0x8a28e0188d1cc88f,0x768a2a3451455451,0x45468a2ca8d261b8,0x986c373b8dfced67,0x3b16fceeb73b0db1,0xbd8ce8b17d144036,0x88c1d6a8c116db84,0x60db8476e06dd0db,0x6e56d42d42d74371,0x31dcadc761b1d86c,0x76b31d8b5c775b1d,0x86c00e8643a19000,0x440a59dd8a433486,0x4002d01d65862945,0xd11eec3a1914a2ec,0x21d01d4107618990,0xd07086e10dc2b384,0x59f33ad82c570589,0xe8e070381c23069c,0xa3070381040623c2,0x30708edd847b6573,0x3b08f2b9911eec37,0x1315c6fc361b15cd,0xbc562c715d6c561b]:=by decide +kernel
theorem a45:Q 360 [0x1480c80002e,0x94052290c8643229,0xc805d3634a86400,0x4000802941065,0x589aa1b5506686d5,0x59aa46799d6c02c1,0x76300160b0190002,0xd00580582c005800,0xb002029001601628,0x58058005000a10e,0x4a7c94f99a3f3347,0x5437cace675ba697,0x5966966956965274,0xb34b3488e966911b,0xacb2c355955d52b9,0x2e27738df86c364b,0x3992c8bf33ad820a,0x3b0381c0e541a728,0xc1c0e07034e11834,0xe0708d1caa2e88d8,0x7b08f6cae6767447,0x95cc88f76cb898ae,0x37e1b0d8ad662b22,0xb8aeb62b99820e05,0x69c0e070201d6e,0x14175e14175e1416,0x83aca80690500690,0x50050069d13d2afc,0x1b0d86f2cf0c7f56,0xf06d99ecb7657e07,0x2c9fc0e0696731d,0xd9ff8167be059df8,0x1673b37d9af81a59,0x1ec3c0e5d7adff31,0xbd8afb2b1f6caed9,0x40fb30fc37130dca,0xdc361b3ebacc89e3,0x1799d6c361b667b2,0x9c105063fe663b1d,0xc10bff5d3addd062,0xfbb81d6e0565432f,0xdd55fa09ff4186ee,0x86e261b95786c361,0xb0d9f3d66447187c,0xceb61b0da2088c1c,0xa38468aca845965,0xbe657b29c141108a,0x2822ca2822822cda,0x1b0dd9fed8dfda1b,0xb56768c1edadda1b]:=by decide +kernel
theorem a46:Q 368 [0x49049248a080,0x68249405454201a4,0x133904cc89c0dc0d,0xc0dc59c1aba38b78,0x1b0190000c814800,0x2000c00001140,0x45345341b41b41b4,0xb3434fd5b0052290,0x1145203dd8a4,0x18000203118003,0xe86452190e81680,0xc000340a05d61b89,0x90d06439a390c364,0x35990c68f539a781,0x480c8005280a4521,0xd0c864521914a545,0x2000002000432052,0x820cab135436aa0c,0xd0daab35467f33ad,0xd34bacb34b34ab4b,0x293a59a59a4474b3,0x488dd65961aacaae,0xa89c9713b9a0c361,0xb25acc9633799d6c,0x1051d81c0e641672,0xa0d36a8c1c0e0708,0xc1a708c1a7038468,0xba23c2345d11b0f6,0x11e373395cce573a,0x2350be573a2350fb,0x2e262b8df86c362b,0x598ac65e2b998ae6,0x74d2eb2cd2cd2ab2,0x349d2cd2cd223a5,0xda446eb11d967766,0xb2abad170dc4ee68,0x30d86ee6b3b98c9e,0x67327a6975966966,0x956966f74b34b348,0x8e965874b317fa44,0x6eb2c36586ab2c35,0x5925c4ee71bf0d86,0xc96d0f25d6de675b]:=by decide +kernel
theorem a47:Q 376 [0xa4321d,0x80a452052001,0x680c8a5191874044,0x460075041d862643,0x41c21b84370ace11,0xcfcceb74d2eb2cd2,0xcd2ab2cd2cd2cd22,0x3a5da59ddba23759,0x65870b2aba9325c4,0xee6830d86c96b325,0xb4de676b148a4522,0x90000010190c8645,0x2191482c8f1582e1,0x90c864521900ba6c,0x6088c560f800af1c,0x14a0828fd589ab2,0xaf54361b0daab354,0x72f33add34bacb34,0xb34c8e9659669669,0x697b23da4ecd2bcf,0x5dfbacb2c355955d,0x51b92e261b95b86c,0x364b5992c71f33ad,0x800321d148002200,0xc8a400192f61f01,0x10e86452190ea223,0xe80ea083b0c4c36,0x8384370d57e159c2,0x38799d6c0a43200a,0x4151800520001000,0x100008014a0852a8,0x6d50daa1b3436aac,0xd51b7cceb6000052,0x52031fc00c80,0xe80020000800a268,0x3683683683696686,0xcf33ad8148148005,0x28001900663b8017,0x6e03229a6f6190cb,0x3bb4a82d1f019410,0x5179b1335061b0d9,0xa1b356668d7e675b]:=by decide +kernel
theorem a48:Q 384 [0x14818001d006,0x657814801a9e0529,0xa8e060032820c9b1,0x9f350719fc979a1b,0x36d0e68edeacf66f,0xc190000294680,0x194e000194006,0x5041934366c67c36,0x8334366accdbd3cc,0xeb60000800520000,0x10002bd700008014,0xa0852ac67d5c8faa,0x1b86a7eada1d51d7,0xd59ecde00a4321d0,0x80a45200005a0,0x322946461d0c8440,0xea083b0c4c86838,0x437086e159c23a79,0x9d6e9a5d659a59a5,0x5a59a59a59a4474b,0x2c3759a446eb2cb0,0xd56586ab24b89dcd,0x61b0d92da7e4b59,0xcceb6291486453a4,0x6190c80cd2000800,0x8803001941064,0xd0d9b67f8506686c,0xd599a13f99d6c0a4,0x6404000c800160b,0x27c0a4000b04805a,0x14004014a0832ab6,0xd541aa1b3436aacd,0x523bccf3ee0014d2,0x2000a400002c100,0x229005248400a50,0x42955b6aa0d50dc3,0x55f5566a91be675b]:=by decide +kernel
theorem a49:Q 392 [0x169169145,0x6b7b55c114114119,0x8a2b49e9618b4f4d,0xb1f357641645a416,0x456c3b317f045045,0x4505a0ecdf66b8a,0x8a0af9fa6082acf,0x4104152386e26d7,0xf6bb86d061b0d9f7,0xd6648720bcce69e0,0xc8c1476070381a72,0xa0d39460e070381a,0x708c1a7038468e55,0x177691ed95cced23,0xcae7646c351c4c57,0x1bf0d86d46b35190,0x1d47335186c00000,0x290ccf0032032052,0x6400ca6b780004,0x51348341b41b41,0xb4b343ff99d6c000,0xa4331c000200074,0xea6b380a269068,0x3683683696687ef3,0x3ad802914800000b,0xa052cb57c5200000,0x228743a19148643a,0x22e801d41076189,0x86d070d57e10dc2b,0x3847df33ad820e04,0x6a7604208a030c90,0x1994332886d1b3fd,0xb1bf44368acd11f3,0xa332746660828ec0,0xe07034e541a70381,0xc0e118395069c0e4,0x69c2345dda4795d9,0x5ccecec8d8795cec,0x8d86a3898ae37e1b,0xda8d66a31efa8e6,0x4ea3998000200000,0x100cb7000148029,0x4d570106d14d20d0,0x6d06d2cd0efe675b]:=by decide +kernel
theorem a50:Q 400 [0x1b9f1,0x1b5112d09cb4116e,0x828b5dc0ed85aeeb,0x7216bb6da8ba536d,0x8ee3fe3bf477e8ec,0xe63b2478efd1db2e,0x49b414024a15500d,0x20830200a0084803,0x4a4002802ce65e65,0xe41a3cbcb3d28fd5,0xf7ccb04147607038,0x1672a0d368381c0e,0x118395069c0a2e9b,0xb08f1bb2b99d9d11,0xa4f2b9d11a4d9713,0x15c6fe761b15acc5,0x612f15cc9c573300,0x32000000010033fc,0x740148029535700,0x289a0da41a0da0da,0x59a217cceb600058,0x2c06a7800b4002c0,0x1228000159ee05,0x2291482416dc75cc,0x6d38a10527f313e5,0x67ca0f90d86c37c9,0x9f54f5b00160160,0xb02901000520005a,0xb0052056778148,0xa4520905b71d731b,0x3e00a10e627cb6ff,0x941f21b0d86f959c,0xceb60b0582c16cd3,0x482f90582c174eee,0x9a41717fe698bfd2,0xba416eb05d20b75,0xb3cd21b89ecdb6fb,0x341dcc37b359cceb,0x600a2b51c5145148,0x6d7800400b045059,0xce0cd5c182b69c18,0x2b67c5046628a283,0x1305b2e0a0c10d86,0xc360acc120f8334f]:=by decide +kernel
theorem a51:Q 408 [0x7400e800,0x480c80e80c8019,0x32ba6000ddf020,0x4004db5ea41af,0x57a8e6895ecbb580,0x900900000010,0x14800240251af52,0xcf4835eaf51cd3ce,0x5ac0048240740012,0x48240a400200c26,0x12006eb0c12090c,0x8766a00600003800,0x6024ad0194e35e43,0x4190e59e43e590ce,0x64379a2ed6ddf88d,0xa8c69e5a139683a5,0xa2eb68b6e076d6eb,0x75b6b2e35e3ba578,0xefd1dfa3b398ec94,0xe3b658ed97b06e7c,0xc8edba6ba6020046,0xbd07efbe9cc93f5f,0x765c8dd7c108ec91,0x926b20a88a21285,0x9447511108ea4044,0x2122c6bc5418b7ef,0x17d14e76bcc5afb8,0xacb9341462760864,0x50c32199480c8665,0x165a2cbb6c8e8fa8,0x9cd1947a35f74596,0x8311d76041db0cc,0xac68cce80b75c211,0x1406052033286651,0xf51c9fdb1bf47d44,0xe68925d1993a33ef]:=by decide +kernel
theorem a52:Q 416 [0xe1788da885240,0x802994e95fefa732,0x73aafd88b83ed446,0x968a13b4516b28da,0x2d16ba8e451b6d44,0x5aca2ad16b2536d8,0xefd1dc93c77e8ece,0x63b26f8ed563bf5c,0xf11b51444b75981,0x16db8472d175b703,0xb5bad59516bb90b5,0xb5d29b6c771ff1d,0xfa3bf476731d935c,0x76ab1dfa0024321d,0xc80022012c98c12,0x190c8005a03acb0c,0x128bba98c3a19148,0x6590ea343a032820,0xec2db21a0e1f61f6,0x139c24cf65aadbff,0x11b51444b7598116,0xdb35b6d11e968b0d,0xb68b28b5dc0ed6eb,0x7216a16ba536d8ee,0x3fe3bf477e8ed663,0xb2638ed563bf4004,0x8643a19000440259,0xc86452001680e92,0x630ebac30c825176,0x10e8645219643a88,0x8c3a032820ec2db2,0x1a0e1f61f6159c24,0xbf65aadbef11b514,0x44b75981b6dd2dda,0xdb68badb68b28b5d,0xc0ed6eb56545aedb,0x90b4a6db1dc7fc77,0xe8efd1d9cc76def1,0xdaac77e80090c874,0x320008804b2090c8,0x64002db432090eb2,0x630ea2eea1d0c8a4,0x32c8751a1d0e8650,0x443b0b6c8722f87d,0x87d84e70b79d96ab]:=by decide +kernel
theorem a53:Q 424 [0x36126065b,0xadb6d737a1104036,0xe95fefbe9cca2eab,0xf6511d171bb8bdc4,0xe8b87d102383f5a6,0x3e733b97dcaee4fb,0xfb91c385ddd1b9e,0x2eb44715c0f81db2,0xd3f37ff252fb7dca,0x6dbf63ffefbefa7e,0x73997fca1ecb55fb,0xee06383e216da820,0x1b74aff7df4e6507,0x55fb24c849ac1249,0xac82da2c42ca212e,0x3f8842508842456d,0x8b4af17d17d14e65,0xf7798aab17d466b3,0x4445d5142ca11668,0x8f9c6e8a01145045,0x9410459b7db5394e,0xd927dbeda73b6376,0xaaedf5c5e8a16e04,0x5b6da85aee075bb2,0xca8b5dc8642d7437,0x131dcd1c761b1d86,0xc76b31d93fc76ab1,0xd86d104460cb7547,0x20e4722b2a1165c,0x4f9c3f0141108a28,0x22c82822822cdbef,0xb93fb637f6fb69ce,0xd27bdb5bb7d70bc4,0x6d46469e40802994,0xe49fefa73277aafd]:=by decide +kernel
theorem a54:Q 432 [0x26470084,0xdac441b45a34445d,0x4224a22ea117703b,0x2c6845d58d08bb90,0x41045d41176d8d78,0xee9ff6fb6fb69ced,0x2a3db977b5960024,0x321d0c800200964c,0x6090e8a4002d01d0,0x4a3a8743a290cb28,0xd0e80ca083b0b6c8,0x68387d87d84e7094,0xfd978270000c8a40,0x302000c3229000c,0x300061d0110180c,0x8a4321d0006b2c23,0x65c4c86832186c87,0x2cf21acc8653715c,0xd3e6472136b11045,0xa34445d5142ca117,0x703b608ac6845dc9,0x48a08bb6c6bc774,0xffb7db65df69ced2,0x97db58fb4a605203,0x20014a0291487432,0x1914864529514800,0x80010c814a083,0x2ac4d50daa833436,0xaacd5293ccd56082,0x8ec0e070395069b5,0x460e070381a708c1,0xa703846888f1a8ba,0x2361ec23c6ecae67,0x2b84795ce88d43e1,0xb898ae37e1b0d8ad,0x662b28f8ae662b0d,0x801d0c8743200080,0xa59318243229000b,0x4064128ea1d0c8a4,0x32ca343a032820ec,0x2db21c8be1f61f61,0x39c260f65aae6472,0x136b3022d1a222ea,0x8a15508bb81d9635,0x159508bb9008a08b,0xb6b6c771ffb7db7d,0xb4e76981ed55dacb]:=by decide +kernel
theorem a55:Q 440 [0x90c8740002009048,0x148005a032094750,0xe8003a950020842d,0xb21a0e1f61f6139c,0x31b65aac00480c86,0x400100290c8a4002,0xd01d24c61d011d40,0x645219643a8d0e80,0xca083b0b6c868387,0xd87d84e7095dd96a,0xb001203219000400,0x243229000b4001d6,0x4c611d4064521964,0x3a950e80ca083b0b,0x6c868387d87d84e7,0xb9dd976b0000000,0x900901901900070,0xb800901901901900,0xcdbd3004240002,0x26daa57af57abd,0x473456f65aac0048,0x643a190004402432,0x190c80032e17e986,0x4128bba9ec3a1914,0x865946874065041d,0x85b7ec8be1f61f61,0x39c256765aac0048,0x2406400200482400,0x88121d75860904,0x8643b35048003a83,0xa02083b0c6bfd41c,0x348787d84e70bcd9,0x6ab0006401480000,0xe0f02001901d003a,0x754b9c00100136,0xd20d7abd5ea39a2a,0xbb2d560074321d0c,0x800202964c6090c8,0xa4002d01904a3a87,0x432290cb28d0e80c,0xa083b0b6c868387d,0x87d84e70953d96ab]:=by decide +kernel
theorem a56:Q 448 [0x148243200a432800,0x1d00670f814801d1,0xe0529d0e06005282,0xc9b5373507537aa,0x79be9a7334b1facf,0x9d780000ca0c8000,0x14a9400001000032,0x800820ccbecb5379,0x5072fb29ccd79cfb,0xeb600245200a4528,0x290000080016eb,0x8000400a5042956a,0x6eae47d5f61a5baa,0x7354b0facf9d7800,0x90c8740002009048,0x1680c8251d43a,0x19003a8008210b6c,0x868387d87d84e70c,0x6d96ab0052190480,0x40522900002d00,0x974c61d0c8a452c8,0x751a1d0c844014a0,0x83b0b6c868387d87,0xd84e7095fe7deab0,0x2c064320008001,0x9148005a03acc5fc,0x6422032c8743229,0x4a874065075085b6,0x4341c3ec3ec2e7f8,0x4e6cb55824121904,0xed43219019000080,0x880006500104,0xdf4d29c28337d34,0xe66c6d96ab000a59,0x101480000300290,0x1210000a5064041,0x3633e6a0e18cf9b,0x38735666c6eaceab]:=by decide +kernel
theorem a57:Q 456 [0x10000000040,0x511c000520275785,0xea29a41af57a8e6a,0x36cb55804818001d,0x671b8000753809,0xd3e000ca002081b1,0x9f3633f19f8cf9b7,0x6f36e8e6d35eacf3,0xaf000000a438bc00,0xc80c81480190052b,0xa6000100144d20d0,0x6d06d06d2cd16de6,0x6ab0000c8a40033a,0xc8a4003021d0e,0x808ba032290c8740,0x75041d86262b9a3c,0x21b8785f0ace12d7,0x8ad5600003280240,0x1002412000800,0x52a500208332ddd,0xe5c8fcb4b797d94e,0x66d3dd973af04824,0x12090c8654a19048,0x492000800001000,0x32800820ccbecb4,0x7f95072fb29ccd79,0xcfbeb692492501a6,0x2aa94924b031554a,0x59186a752573aa2a,0x99da47154e9ac309,0xc4c571bf0986c272,0x9f09967d47327098,0x6c00090000100000,0x807138000a401,0x4a74b80bd4534835,0xeaf51cd165e7df5b]:=by decide +kernel
theorem a58:Q 464 [0x1d3,0xee8708001c9ea6ae,0xcd5dd9f3574546b,0xdd8e83f7df4e65df,0xb5809d5fd374ba3d,0x30e8561f75fcd5c3,0x3d30ecd5c32009ab,0x8652045737d87dc8,0xe0ae9ce7a608a082,0xf4c1e994e35f3cf,0x75bfa839e7fb3cff,0x679e739e7975e79f,0x6b466470426d6604,0x5a34445d5142ca11,0x7703b64565422ee4,0x1141176d6d8ee9ff,0x6fb6fb69ced2e3da,0xcbb7d00124800528,0x90480040000ea,0xe824120161d5287,0x404107656dca8397,0xd97d94e70bce7df5,0xb003348005280019,0x1480038fc0088743,0x2290c8752a1d01d4,0x107618986d07086e,0x10dc2b38428f33ad,0xcc8e084981b50d05,0x89288ba845dc0ed,0x822cac6845dc9008,0xb2822edb1af1dd3f,0xedf6df6d39da5bfb,0x704f6b2c00300c80,0x3002900040002,0x94a801040d8cf9bc,0x978633e6ddbcdba3,0x9b4d7ab3cebe4d06,0x2760822860824020,0x8b2d165db64747d4,0x4e68ca3d1afba2cb]:=by decide +kernel
theorem a59:Q 472 [0x240240029,0x4000480262012002,0x41212000a5001042,0x56dca8394a72f2e5,0x39aaf365cf5c5c2c,0x17100516415dbe05,0x5ec28b10a2c1602,0xdb063fe0f2c139a2,0xf304a60c65c18c3c,0x9ac924c08b10b288,0x4c98c88080a10941,0x848a5314a62c93c,0x5c778a73cf315562,0xfa00000009100003,0x2012032044000000,0x26da41af572d1cd,0x32d3ce32c00c8000,0x800a6380c8005,0x2029ab80136d7a90,0x6bd5ea39a947b2d5,0x6006400000012000,0x200399c02400290,0x52a6ae004db5ea4,0x1af57a8e68bdf3ef,0x558000753801d1e0,0x72f804814,0x81481480294ecf80,0x4026da39a41af57,0xabd45e7be7aac000,0x2900160000001c,0xae002c0148148029,0x535700209b69dae9,0x6bd5eaf51cd96ab]:=by decide +kernel
theorem a60:Q 480 [0x2412012000,0xe800004812540000,0x4d5000631d001042,0x5c33cb867970cf2e,0xe1e5de7e35f74fad,0xae4c641417838b39,0xd459ac9216c50459,0xceaeff166b20addf,0x6038b059ae82c160,0xb85da8cdb633a7ff,0xbe8cce661f798cd9,0x633f64d64991160b,0x24c64511905658ac,0xb1695e2fa29ced79,0x8acb15960cd64474,0x1411410417838305,0x410732f32f52bed,0xe5e59e947e65e65a,0xe7977fa49282ae79,0x4925058924a24a46,0x9d7ef1720a8a03ce,0xa53d4a7ad2bfdf75,0x39985de7afa02490,0x2425ca0480000928,0xeef054490b235f1d,0xef245f3d9ec5982f,0x396b9202049ac8a3,0xbbc427482eb10b2c,0x9018a0adb163fe2f,0xa2fa2acf3cc5558b,0xe811480160000080,0x168331415dbe0831,0x442b6c57738a8317,0x9629cf3cc5298b6b]:=by decide +kernel
theorem a61:Q 488 [0x14d2eb2cd2cd22,0x365949b2cd2cd223,0x75b3bba446f3f759,0xddb2c355911ba9f7,0xdc4ee71bf0d86ee,0x736fb9bcbe675ba6,0x975966966911b2cb,0x2cd2cd22375b2eee,0xd977766ba2375574,0xa6dbb9d7bfdf6e6f,0x27b9d19d96ab5558,0x4d35534f6ac6c566,0xe29b54a669a6aa69,0xed5d18aea78a6d5d,0x19aa9abb85e6f737,0x9784e109c0fd6535,0x7466dcee6f273577,0x89b8dccd5ddcde3e,0x2be1c31b09f6c560,0x4f048a4000014840,0x12090486432094a8,0x64000004000334c5,0xfd00104156daaf17,0x55066faaacd58db2,0xed6012000ea04824,0x249001202400004,0xc40003a8008212e1,0x9e5aa7ca8397d94e,0x70d3dd976b00901d,0x107452000016090,0x850000017838000a,0x500104158cfab19f,0x55070ce1d559ab1b,0xab3dad12894924a0,0xb394b924c68944a2,0x512898c8aca49453,0x9d5dfe929d360fc4,0xa8a03ac6bf5787e,0xa83f797a9ccc5ef3,0xd6d6090480000044,0x904824121904800,0x1354000c1740041,0x9635f2d2be5917c,0xbcb94e662779eb6b]:=by decide +kernel
theorem a62:Q 496 [0x24d649911641751,0x993192051142128,0xa02fa294c59278be,0x8b467b5e62aac5f4,0x19ac888384705041,0x5f1e0c040a08280,0x34828629e29e927d,0xbeea33e8de55ef5f,0xf11b51444b75981,0xb6db708e5a2eb6e0,0x76d6aca8b5db7216,0x94db63b8ff8efd1d,0xfa3ba338edebe3b5,0x58efd05efe0bddd1,0xc0e07038460d3946,0xe07020bac478460,0xe11db847847b6573,0x3b08c371315c6fc3,0x61b15cdbc56f5715,0xd6c561b05ede0da8,0xe070381c23069c0e,0x7020bac47ad11eb,0x447adcadae88f77b,0x6d95cc94db62b927,0xfbe8ade9e2ba338a,0xd562bf73d9f0eed4,0x722ee8da39115e55,0x119e11a391c8bb99,0xd5315a233daa3916,0x98edebe2b7aba23b,0x4711dc22bb98ee86,0xd329ea9a22b15bd3,0xd169a28a38a26a22,0xb45162b7a3a2ea22,0xb446688ad1158acc,0x6e2924c609048645,0x2ceec120ea191480,0x14920800000114,0x29405210042a53,0x54a6ad7bcdf55a33,0xab1b65aac0048643,0xa190004402593182,0x43219000b6d0eb3b,0xb04a2eea7b0e8645,0x219651a1d0e86504,0x43b0b6c875ef87d8,0x7d868cf0bcdd96ab]:=by decide +kernel
theorem a63:Q 504 [0x3,0x359110708e0a0820,0xb208205041401a50,0x401a714f14f493ed,0xf71cf46f2af7a0cd,0x64474076a08a0822,0xea01a4105f6e0c04,0xa0828034828629e,0x29e927dbee39e8de,0x55ef417d7836a381,0xc0e0708c1a70381c,0x820311eb447ad11,0xeb72b6ba2361ec23,0xdb2b99db2b9911ee,0xca6db15c93fdf456,0x7315993c56ab15fb,0x9f4f8776a3917746,0xd1c88af2a88cf08d,0x1c8e45dccea98ad1,0x19ed51c8b4c76def,0x15b0bd11da388ee1,0x15dcc77436994f54,0xd115a2d345147144,0xd44568a2c56f9f45,0xd445688addbda268,0xaee68e2ea2334456,0x88ac569304920904,0x864320914b263148,0x3a86452000052480,0x40000008a0014a02,0x908021529aa5356b,0xde6faa9cd58db2d5,0x74d2eb2cd2cd323a,0x59659a59a4460365,0xd61b2eb0cd759658,0x6abaaba4b6ddce45,0xfefa4b3992cc8ecb,0x55aaac269aa9a7b5,0x6362b3714daac334,0xd35534f6ae8c5753,0xc536a98cd54d5dc2,0xde7b9b09c27084e0,0x7eb8f3abbb36e66a,0xef1371259abbb9c7,0x1c577b863669ecf6,0x134d8ad2726320a0,0xbe3c582c2759242d,0x8a08b39d5f2e2c27,0x531c82be1defe2c1,0x66b9edf0582cb05c,0x336d8ce3ffefa33a,0x33bd9de633558cfd]:=by decide +kernel
theorem a64:Q 512 [0x935926445,0x9202e40222842504,0x2122fa294c59278b,0xe8a73b5e62aac5f6,0x4d649ac93222c82e,0xa213263240222821,0x917d14a62c93c5f,0x4539daf315562fb2,0x6320a0bf3c582c27,0x59242d8a08b39d5f,0xae2c27531c82bf1d,0x8ae2cd0582cb05c2,0xed466db19c7ffdf4,0x6736f337bcc66ab1,0x9fb26b24c88b24c6,0x480445042122fa29,0x4c59278be8b36fb5,0xe62aac5f419ac88e,0x828208ba80690417,0xe78301001050401a,0x714f14f493edf74d,0xbf46f2af7afc788d,0xa8a225bacc08b6dc,0x23968badb81db5b9,0xb50b5d29b6c771f,0xf1dfa3bf47736f1d,0x999c76ab1dfa0024,0x321d0c80022012c9,0x8c32190c8005a03a,0xcb0c128bba9ec3a1,0x914865944461d019,0x4107616d90eb5f0f,0xb0fb0cdbe132fb2d,0x568c07322839f6e3,0x301141073efc666,0x381f315c56fbe61f,0xed9f5f3442e17615,0x16da31fff7d44e68,0xbe9d132ba319747d]:=by decide +kernel
theorem a65:Q 520 [0x924,0x8849ac904935a2c4,0x2ca21320b68b10b2,0x884a110848b77716,0x3fe2fa2fa29cc76f,0x315562fb35924828,0x22c16584cc6482c9,0x4eb26b4462c16584,0xea63d8582cb09176,0xa2cb99d4c6336d8c,0xe37fefa33398ade6,0x33ad8cfd88e82822,0x80690417ff8300a0,0x80690414012714f1,0x4f47fedf72cf46f2,0xaf7b288fa0a08a0a,0x3b020ec0e008a282,0xff700d208281c53c,0x53d1ffb53fb967a3,0x7957bd041990069c,0xe070201160a8028,0x34a08034e8cfe8c,0xfe8cfa3387cb3d1b,0xd3d7d19f4738df03,0x81c0b3b605fdf81c,0xbf9f034e0722c9f,0xc8e45f9fb6d95db6,0xcfb78cfc67e33f63,0x78cfce1cfdeb3347,0xc6eacf3d78cfc67e,0x6b2490504582eb09,0x9241419ceaeff905,0x70bb23c582cb09d4,0xc7a0b0596122e165,0xccea6319b6c671ff,0xf7d199ccd0ef319a,0xac67ec901724c511,0x249228fdf1099057,0x38b2415bfe2c82a,0x8294c5cab8be8be8,0xa7333bbcc5558a53]:=by decide +kernel
theorem a66:Q 528 [0x26b,0x24905045d6722c92,0x4141905b0fb37c5d,0x62d5c59ae82eb151,0x60bae5338bb519c6,0xbc674fff79633399,0xb3de633658cd97cf,0x302780babceaff7d,0x79823c0fd5e7581b,0xaaeef76fb91d9afa,0xbf7dfaeb2f56beaa,0xeafbf7cb94db702f,0x55fbe9fdce66c779,0xfbec8881248a409c,0x425c5f2482c07c58,0x2884a82b6c5f45f4,0x5f45399adde62aac,0x5f603f0147212dd6,0x22d96da23d05050,0xb28b5dd6da85aee4,0x2d42d74a6db1dc93,0xc774871dfa3b598e,0xcd5e3b558efd9322,0x2c144264c6402084,0xa2212a0be8a53164,0x9e2fa29ced798aab,0x17d93511c582c924,0x170b051229017109,0x713c505f45298b1f,0xf17d14e669f798aa,0xb17d92642132482c,0x1244864212821091,0x4a6294c5b478be8a,0x73469ee2cebc529c,0x88e71b8b0580b924,0x8078b85900716132,0xa8b87c582cc5182,0xc16582a22a38baca,0x653c7fbafd759ccd,0x2f4f775cebdd74a7]:=by decide +kernel
theorem a67:Q 536 [0x6,0x6b26d05050aa8069,0x418800402900694,0x2401a732f32f493,0xd1e5e59e947e55e6,0x5800904874320010,0x2412190c8004009,0x48643b1dd4c61d0,0xc8a4321d8e9a1d01,0x41d85964341c3ec,0x3ec27385e61355d3,0x4bacb34b34eb4b2c,0xb34b34ea0366965d,0x61eb1b7759655655,0x75864b6ddceb5f2e,0xf97792e6de4b79e6,0xd5692e572925059c,0xa5cae4949282a557,0x2955ccd57294737b,0x41e2e41514079d5b,0x7aaaf5a57fbeea73,0x377bcf5f6498c980,0x905a638b05924520,0xbe212e6791414a62,0xfa294c5f45399b9d,0xe62aac58c3c92403,0xc515fde2c16120b9,0x182c14b72414516,0x4a5b82b8b092de0c,0x572fb3dc582c2d8a,0x8a096f56dbd59cf,0x57efbe9b7de7ab55,0xeafd8082fffc0820,0x4a63e82822838504,0x5141827806972b82,0xcef05020e6de833e,0xf7df72cf4a3f2af4,0x91d24a00e9415fcf,0x112925054aa82fa5,0x54bcc15e6a2c13e6,0xab94a393d9cf1720,0xa8a03ceadbd557af,0xbefba9ccdaef3d7d]:=by decide +kernel
theorem a68:Q 544 [0x4b2cb2cb29aae2,0xa96d3729ee596594,0xd3dcb4394b69b94c,0x72cbcc37325b43cb,0x7096e072aecdc592,0xe5c652da6e55de2f,0x1863669ecf65b4d9,0xa930002490006500,0x4824000080120924,0xc609048058754a1d,0x75074041095b7,0x2a0e5f65f6539c2f,0x365aac1209049263,0x482412016195a82,0x4120124800040000,0x80001940041097d,0x94a72a0e5f65399a,0xf39f7aac00492001,0x4a00024120010000,0x3a83a09048058754,0xa1d0104256dca839,0x7d97d95670bce7de,0xab0482412090c865,0x6a09048049200080,0x1000032800821,0x2fb294e541cbecab,0x335e73ef55804800,0x3280240240002000,0x40000ca0020833,0x2ddde5aa7ca8397d,0x94e66d3dd973af00,0x9019010148000048,0x4000000400052800,0x820ac67d58cfaa83,0x3670eaacd58dd59e,0x7ae0904800000400,0x9048a49318266a09,0x488800294004,0x106556daba1f5645,0xe6faa9cd5a73eaab]:=by decide +kernel
theorem a69:Q 552 [0x16002,0xc1717f0190002d06,0x402c00582c000200,0xb005005202002,0x87253e4a7cc8bf9,0xe5b9bef27365aac0,0x2400194012012000,0x1000002000065001,0x42529cb4b795072,0xfb29ccda7bb2e75e,0x120320202900000,0x9080000008000a50,0x6404105633eac67d,0x5419b3875566ac6e,0xaceab04824000002,0x49263048241209,0x48058666a090480,0x88001941901042,0x58d7ca5395072f2e,0x5399af3d55609048,0x40090480582,0x66a0904800088001,0x941901042529cbec,0xa5397d94e66bcf55,0x5c93680564142ca0,0x1a41062001008050,0x694824016714f14,0xf20d1e5e59e947ea,0xc7e2980000091487,0x4338000024120161,0x9c080090ebac300b,0xebaa1f41d0cbac3,0x487413867753187,0x73a687616d90d070,0xfb09ce1843c26f71,0x5dac924924925d67,0x52492492416cebc9,0x2482dd83fcae9edd,0x83b93a93ac6ddd81,0xc6bf175ef81c9fe0,0x7467837d23fb769f]:=by decide +kernel
theorem a70:Q 560 [0x24121d0,0x8024120520010,0x2412190ecd43a00,0xec94008210b2c86,0x8387d87d84e70bcc,0x26ab08902d292757,0x82859c8a05a40a28,0xa08a08a29000000a,0xbfdc504a6094c18,0x578283f7960acc18,0xd836b000240753a0,0x160000500002bfb,0xc0001614853800b4,0x10e633fcacf941f3,0x19f8cfce1f98de05,0xe7ae0274f8a28a40,0x8a0bf9e0b0a,0x70450450633e0c27,0xc1418319f8cfce1c,0x159831b0756eaab0,0x9a6aa69ed5c4dc53,0x6ab0e154d54d54c6,0x2b5714daa6385536,0x173b92da6e138427,0x3574669a8b37125,0x9abbc6f709a7b3d8,0x4d366a4c12090012,0x200482402c333,0x5048249000880019,0x41901042529cbeca,0x5397d94e66bcd96a,0xb048a40000148040,0x2432296586090750,0xc8000a4904500066,0x9697a0020832ab6d,0x584bab22f37d54e6,0xaca3d96ab44a2524,0x9282ce5225128944,0xc6456524a0b39d5d,0xfe94e9b49e205450,0x1d635fac23f5917f,0xbcbd4e66ff79eb6b]:=by decide +kernel
theorem a71:Q 568 [0x55584d35,0x534f6ae2ae29b558,0x66aa6aa6aa2b5714,0xdaa6335536173f92,0xda7e138427035776,0x692cdc4dc4966aef,0x184d3d9ef14d9a93,0x2490006500482,0x4000080120924c60,0x9048058754a09000,0x7507404107656dca,0x8397d97d94e70bcd,0x96ab49249291992a,0x2524921649512924,0x6c74d48505a92a24,0x5dac953b2a4cb71a,0xf2dc6fcb72ef2d9c,0xc26f319cc9cb73ef,0xd4d84d84d84d19de,0xcd09a6cd31c26e26,0x8ccd19ea134dea63,0x8618618fb84e109c,0xe15dc308ce109a6,0xe13d8cef7084c970,0xb8c677bbd80480c8,0x800190002fff000,0xb0484280052800,0x820ac67d541ab19f,0x3670eaacd58dd59e,0x7ae11205a50a9105,0xb39140b48145428,0xa29000000a08a094,0xc129830b705076f2,0xc159831b06d60024,0x321d000080241200,0x5a032090c8751d,0x43a19003a8008210,0xb6c8722f87d87d85,0x670c6d976b55584d,0x355859aae2ae29b5,0x5866aa692d535515,0xab8a6d5319aa9b09,0x2c27084e06aeecd3,0x4978e6cdc4979bc6,0x1c60669ef14d9a93]:=by decide +kernel
theorem a72:Q 576 [0x92409010250,0x2502400125204fd3,0x494e9c5235f21bf1,0x73973d8739e7bce,0x5ac0005200000101,0xf009029003200640,0xcae980290100000,0x9b6906bd54875ea5,0x9a397b2d56012000,0xca00024013100900,0x12024000ca002084,0xa5395072d53e5f65,0x399b4f765cebd2a9,0x546a551a95361702,0x68d8684c38e8d48d,0x5524958a4a894924,0xad52544a491a6c2e,0x292e29b44a354525,0x44c46c37186a0580,0x914805840000,0x1209009c080090e8,0xebac3403209030d,0xa8774a216d90d070,0xfb09ce186bc31b51,0xdac2242252481757,0xa9ca0890924a2048,0x4090000a405dd2f3,0xd85390cf8839ec39,0x9c7de72d6000480e,0xa740120002000090,0xf00900250c701d1,0xe821294e539ca839,0x4a72fa70fa7bdf3e,0x75e0274fa4090812,0x12900749431d4,0x743c29c85fc41cb7,0x3cf61cce0f4f796b]:=by decide +kernel
theorem a73:Q 584 [0x85,0x5142240aca4a6a,0xe0a167228a290000,0x28a40a28304f9ab8,0xad9f1416d8315706,0x27e0a0ee3fcb0566,0xca3c1b5cd759217,0xf20a0c27c505c165,0x84c93182c17519aa,0xe0b2c27531cc6453,0xe630b7ac51c51983,0x13f141633bdcd673,0xaece415d8ed97160,0xb2c274160b2c245d,0x958a8a0b05809248,0x12922508125208fd,0x349407a71378a46b,0xe447e48be72e14e1,0xce79ef396b480492,0xe52526ae81212240,0x1481fcd5e46be7b,0x222f1073d873b8fb,0xce5ad0a00a28ab94,0xa6ae28312f428645,0x1028348a0c0de6,0xae2b61c18d783127,0x621e0a0ee3fcb04,0xe60c6c1b5cd66b24,0x920a08bac1759ccd,0x75847cd6447e445e,0x633514660c43e490,0x582ea33817c1759c,0xeacb9059e7b5fc58,0x294e7ba0b05d62a2,0xed1078a8baeb1b7d,0x7586fc33f1d4670a,0xf19def519a6f531e,0x3ae3a8cf519aae9f,0xeabd4669bd4c74ff,0xc5deeee775bb5dc6,0x6b5f87fc0e1eebb5,0x9fab7c6788cd3789,0xec66a7787792f171,0x8cef77b000001229,0xb1800002412033,0x8100121d01d75868,0x65d618240436a1d,0xd2885b643917c3ec,0x273861cf0c6d476b]:=by decide +kernel
theorem a74:R 592 6 (p [0x904800024,0x80241209048058,0xa54a090480480200,0x4802002942942529,0xcbeca7395072faab,0xcd16ab0012016000,0x161000b04805800,0x2c0a01209048a57,0x2290002c0a00a416,0xdc7410a796df2b3e,0x62cfca0d5f79d7fd,0xd569555235244a5,0x6292e29b54a48d48,0x95a0cea4a8946a35,0x1ab9562ce8934f69,0x5988315754aac349,0x276baadbf8a4aa94,0xa28aa2628da2499a,0xa65556134d54d3da,0xb8ab8a6d5619aa9a,0xa9a7b5456ae29b54,0xc66aa6c26bb9b6dc,0x27084e06ae8cd371,0x371259abbc61359a,0x7b3d84cd66c57d20,0x1208908949293575,0x3948121024000252,0xbf3575235f3d914,0xf8839ec39dc7de72,0xd692251294a9431e,0x4853c9522512a549,0xaa4a94a4e0d1289,0x44ca652945252dc1,0x5d4767b69e28296e,0x35e5b3996e28e5b4,0x1fbcb3a3bccb77cf])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d3 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (A (s a30) (s a31)))) (A (A (s a32) (s a33)) (A (s a34) (A (s a35) (s a36))))))) (A (A (A (A (A (s a37) (s a38)) (A (s a39) (s a40))) (A (A (s a41) (s a42)) (A (s a43) (A (s a44) (s a45))))) (A (A (A (s a46) (s a47)) (A (s a48) (A (s a49) (s a50)))) (A (A (s a51) (s a52)) (A (s a53) (A (s a54) (s a55)))))) (A (A (A (A (s a56) (s a57)) (A (s a58) (s a59))) (A (A (s a60) (s a61)) (A (s a62) (A (s a63) (s a64))))) (A (A (A (s a65) (s a66)) (A (s a67) (A (s a68) (s a69)))) (A (A (s a70) (s a71)) (A (s a72) (A (s a73) (s a74))))))))
end Cp11u2d3
namespace Cp11u2d2
def R:=k9 B p11u2d2 p11u2d3 598 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p11u2d2 i n:=d4 Cp11u2d3.safe ok
theorem a0:Q 0 [0x4fe12184de,0x13590efbf090e121,0xbee18d84be145fb0,0xb8e63f2b7849731f,0x8424e438486fb875,0xbe11f98fa2d970d6,0x7c866b21dcc86fb3,0x5fec86fb7dc6d16f,0xbc994c87f3b9d93c,0x864321fcc86fb7d8,0x45ebcefbc9a2df79,0x36590fe6437d90fe,0x68b21a2df643f9a2,0xfe6437da2df643f9,0x843c268bc984c20e,0x8b09a2f26138dd0c,0x274307f84cd743c9,0x84c1ee8b9cf84e73,0xe8b09a2e70e139c3,0x83be8cf43b3b84e7,0xf439df84e56e8bf,0x5a2fd68bc5fae80e,0x8bc9e4c17f43a87a,0x2f268b7dfae6ae8b,0xc9a2f174345d0f26,0x8bc5d0e568b35d0e,0xa1e8bc9a2df79307,0x3d0f268b7dd0f268,0xb7d837ec7ebb1fae,0x80f638de8ec7a306,0xbd8e61f50f067fae,0xc7eba03ce7ec5e0c,0x79cfdddca763acbd,0xc5e73feba03fae80,0xfa3f5ece6ffeb9ab,0xecfd7a3b27fce379,0x3fd82fc16efb29fa,0xe6af50fc982bc96f,0xb0539ac9741f35cc,0x3c971b9592e564b9,0xd3cadcd609f259ae,0x61f2b79d7825e56f,0x3bf259aee66b987b,0xec11ffb043e4df79,0x3a03dce574c735ca,0xe98e6b9abcae8bf3,0x6f8d9ae6af357c99,0xac0febba5aee9730,0xf5dcc3e96bb987b8,0xd278b5dd2e76f3b7,0xacbaee66f3b703ba,0xee73f3b7037cede9,0x73579ab94e975b7a,0x5d2fd7f39afcd7c0,0xcf8bf9b8e6af35fc,0x9d31e9735771cd5e,0x9735735fee966bf9,0x817e121c24384866,0xb8496439b7c31b9d,0xc28bf6199f90e198,0xfc331f9d3c32b798,0xfcdbe102bcc9e94e,0x8bf663f6e72190c8,0x6fb21bec86fb21be,0xdf604f4590d16fbf,0x994c87f3219adf7f,0xb219ac86fb21bee7,0x64345bec87f345be,0xf274c79dbee6df35,0xf45bee7736f7dd31,0xc08e134584d16134,0x5cdbc273d79d84e8,0x7e84e67f439584c9,0x68b09d19c274679d,0x384e56f327a53d0e,0x5af4679e7d0e77f4,0x6795ba2d168bc9a2,0xf279301fd0d1743c,0x9beca68b7dd0f268,0xb7da2f268bc9ced1,0x743c9a2df74395a2,0xcd73b719ae6be8bc,0x9a2df7938dcee6de,0xe39af80dd2602f01,0x3b8d26e39afa4dc7,0xea4e6ce6b49d67e8,0xfee349b8e8ff62fa,0xcfde9d273af00fd1,0xfdc7c371fcc02f35,0xf007fce80f35729f,0xec9e007f9b8dc6e,0x39afb8e6ae6b719a,0xff7fb35fee6df4c7]:=by decide +kernel
theorem a1:Q 8 [0x71e387158dfc6,0xef32715cc9de636f,0x8dcc9c6cf3271af8,0xd5c9634ff4565399,0x3d29e64f4a7993d6,0x7e94f47fa53cadc5,0xff32796bd29e79f3,0x27a53cc9de62c711,0x7879c2ff32708fcc,0x9e77e34719f8cdc6,0x5e0ef29831ca74a7,0xf664e097993bce64,0xf327993cae64e6b9,0x93fb327037cc9eb3,0xf3278dcc9e5759fa,0x2fcc9e74e32718fc,0xc9e5af32700fcc9e,0x5af3bfa23cc9c62e,0x6b9afaa30f5496aa,0xb31f219aa9b2b756,0x3788c1f1f55d1cc7,0xdf6a92cd35aa4b36,0x8fe6bfdaa6395bce,0xbf195bceffd54c64,0xb9d7cc7d5355368f,0xea98e94f2b717fe3,0x2b754c731f54d9db,0xcc7c44f2b70bbd29,0xe63f4679c3ce7ca6,0xadddcd95b9b3b7a3,0x3d29f195b9b3b7c6,0x8ff4a78dd29e79e6,0xd1ff1c5161309e21,0x381e31b75e2eb95f,0xe37375ceff12584f,0x109e21381fae80f8,0xcf3e64f8e32b7b1d,0x65c27884e70e8b10,0xfcefc2df4345d0ec,0xef77729e32b775ce,0xff195b84e77e139c,0x3bac26eb9df84e70,0xeeb9584cd6eb9d3a,0x2e378cade79f3afa,0x1cb5c273a775cefc,0x273a717bc243177c,0x22e721bee116f90e,0x121bee116ba2e145,0xfb0b8e63f2b78656,0xe439d3c32b721c24,0x37dc22cf163cc7d1,0x7ec359f219ac8773,0xaf38afc86fb45bef,0x2737f219ac877321,0xbecd7fb45e4c86fb,0x45bef265321fccd7,0x35f21bec86fb4590,0xd16fb21fcd179321,0xbed16fb21fcc56e2,0xaf153bcc53f1b7d8,0xa5c51e28713f9ac4,0xee26f1339ac4bf3a,0xf12bcebdf624f123,0x88fc46f3a7117889,0xc43f3a77dfedf735,0x710bbcdf71bc9fee,0x6fefbfdbeec6f930,0xa7bec22f93fd82fc,0xa6fbfde4df7937dc,0xd7f26fb00b883c96,0x2070ff9ac966bfd9,0x2c3ef2b25cac364b,0x9b3ce9e56e6b259a,0xff72b70f7879e56f,0x3bf0d92f2fe6bb98,0x77df79329d01ca66,0xbfd9aff72b35caff,0x66b9afcae98efb02,0x7e4c366b9af875c3,0x9e1c70df86de83e1,0xaf0d3867e83e1970,0xc7861f28e17f0bb8,0x5bf28ffbb1b859c2,0xbe0bf29bce98ffba,0x63fec0ce03ffd803,0xc2ae134584d16134,0x5bcc273d7a184e87,0x3bf0992e87e84ca6,0x8ba33d19c274679c,0xf84e73f327a53d0e,0x77f46795bd0ecef4,0x679c3a2d168bf5a2,0xf27930a7d79df793,0xa1cd3ea1f55f45be,0xd179345fae64e8ba,0x1cad166ba1e4d178,0xb993d67d1793a1ca,0xf4745f45bef26147,0xa1e4e64e007a1cd3,0xf2737f45becd735f]:=by decide +kernel
theorem a2:Q 16 [0x5656ea92e17d,0x9a2e734d6a92f195,0xaa4bc4972bf551fb,0xab09a6aa692cd730,0xfc55c496ab0c9797,0xf3553553496acf5c,0x6deae3eaac335534,0x9708b5c961f709c2,0x1329d8ca6aeecd25,0x9a4bc4dc4966a4f1,0xcdc31b09fa6a4f1c,0x5161309e213b1e39,0xb5192e56eb95fe24,0xb45e213c42763c68,0xff327c5d635fc656,0xeeb95fe24b45e213,0xf5a2c4ef2b0d7d0c,0x25eeb9dfa2c7df43,0x9a7e8d978dcc272b,0x9fae761375cac26,0x6b95fedd72b09e2d,0xd6e39dc6dd72bddd,0x17c266b95c6e7742,0x7099add72bf95ccb,0xc266b35cd7d5258f,0x9c7bea92e17d9a6b,0x34d6a92cd259aff6,0xac2c971bc4972bf5,0x56192e6ceaab09a6,0xaa692d585a8c972b,0xc496ab0e134d54d3,0xdab62f1b38c1f14d,0xaac33553577089bc,0x961a709c21381d8c,0xa6aeecd259abbc4d,0xc4966aef149c31b0,0x9e6cd49e23d7c516,0x1309e21381fae80f,0x8e6dd78e24bb1cc3,0xc27884f109c0f1b1,0x78d3f175caff125b,0xae77f892c27884e5,0x68b133cac33f4345,0xd0c1ffa306be373a,0x1e4d163cf09cac27,0x2b7584dd72b099ad,0xd72b099ae57fb75d,0x9d171bc4979b8dd,0xfd099add72b099a,0xcd34870c33a73497,0x9b0aecd8da2e109,0xc0cde1cc7e56f3a7,0x84d85766cede64f3,0x1f09c0cd9dbc26c3,0x4b21bee74e24f45c,0xc7d178b9cfcdfcda,0x3fc26b36e70aecd7,0x30f3656f2b71e384,0xe77f31f1df84e073,0xbfa239b47fb9d93e,0x19d3c34b09c2139d,0x3c34b09d67c86fb4,0x5bee1acfaa3b7549,0x6aab09a6aa69ed58,0xde26e29b574669ad,0x5259b3b735fed531,0xcade75f4a71d7aa4,0xbc670f3bf29aa632,0x5cebe63f2b79d39a,0xa9b3b754c74a7571,0x9c3aa638553676f0,0x891e56e23fa33c21,0x2709ce1e73e5356e,0xee6cadcd9db84cdc,0x656e6cedf1a3fc31,0xb09cf3cda3f9a6b3,0x4870c26c26b34970,0xaecd2584cd09c0cd,0x49c269a4b97fc2bb,0x34f732734270334f,0x709b09acd95bc33b,0x72188dcd6187a339,0xd17387f594cde1c,0x26b35827e19db84e,0x19d384cd70cedcd6,0x7785766b987c33b,0x735d8bc272b9dcdb,0xc270395ccbe19db9,0xae6be13acfcc7e37,0x4679dfc2e35474ea,0x92d556134d54d95b,0xab3d7c55c7d57466,0xce9d595b9b2b7358,0xe7d525d29c72eaca,0xdf195bcefe88e6aa,0x6aa6cadcd7597a53,0xab8cadd531dce75e,0x6aa6cede1167cadc,0x3de1384273879cf9,0x4d5bbb9b2b73676f,0x89b8cadcd9dbe347,0xf840ae139e79b47f]:=by decide +kernel
theorem a3:Q 24 [0x1,0x31e121a6e18190f2,0x7090ce70cac870d0,0xe145e4e165cc7d37,0xa6e63f0cf3c864b,0xf8674e438687f31f,0x45bee1d0390df703,0x99790df78b9bf90c,0xd6437da2df734f9b,0xf90fe69badb90df6,0x437d90c86fba1bee,0x69e8b7d90fe6437d,0x90df68bc990f268b,0x21a2df643f9a2f26,0x43f992de121c2433,0x9c333f21c0e12590,0xe6df0cee145cdbe1,0x2990e198f92be19d,0x3cc7e070a6e63f0c,0xf3e64f4a745bee63,0xfa0721bec86fb21e,0x2c86fb2190df6fb2,0x53a2c868b7d90fe6,0x4335beff643c5bee,0x6fe437d90df73b9b,0x790e6de8b7dcd3e6,0xfe43f99ae6bf3b7d,0xcad16fb21fcd1736,0xf9dcdbc93f03c5c0,0xf17039979ac9734f,0x81cd3e65f0329e2e,0x70f38724bc0ee2f3,0x87247ce1e69f32f9,0xc3cebf178bd9beff,0x7fb243cd3df734f9,0xbfe2e6af37fd0b9a,0xe6ff8b9bfcae98f8,0xbc5cd5e6ff2b7dcd,0x3e65f50f23faa4b2,0x5911c81e40735534,0xf6ac6c7ef1bc55c5,0x363d7f55299aa9a6,0xb54d3daa631c78e1,0xd5c536a98cd9d391,0xde74e69ad523792f,0x28e69ecd7597567a,0xf2b79ebe235f2339,0x17f14dcefe88ea91,0x5c9797f35535e62f,0x715b883c3ae15709,0xf843ca60df29abe9,0xa0af35e789b8fa68,0x1ff179817e36047f,0x4d01bc2fb549669a,0xd5259a7b35fed531,0x92e66ea3227aa4bc,0x5372bf553192e66e,0xa92c9709a6aa69ed,0x585e2ae29b55866a,0xa6aa69ed5318ad5c,0x536a98cd54d5dc22,0xaf25873c27084e07,0x6329abbb34966aef,0x1371259abbc5270c,0x6c279b3526447861,0x359ac87090de70c6,0xd170a2fd84a64384,0x873a78656e438487,0x3b78676e37f98fa2,0xe70f0cedc864321d,0x2c86fb7d8a5d1643,0xbefa2f17939bf90f,0xe6433590ee643a59,0xae61e437dbec87e8,0xb9df90c86e8bc5e4,0xe6fe43f9dcec9e43,0x7d90e968b21a2df6,0x43a5a2fe6437da2d,0xf64301790e56e692,0xe1359a4b85e66bfd,0x9b1b173c6c2642f3,0x4d613213907c82e6,0xfa4b9b3903c80e6c,0x26b35c26c2f33636,0x133427e9a5384d84,0xd85e66d8bc6ee430,0x9fa6e4be18615dc2,0x28f16f8a1c27084e,0x610729c3ec20a78,0x576138427ec2bb09,0xbce18d84fd8404e6,0x9a4384d25cbfe15d,0x9a4b099a13819a93,0x84d84d84d6692e15,0xd9a7b9939a13819a,0x7b84d84d6431ffc3,0x4b2189fcd61b7459,0xd178bf594cde1c2,0x6b86961384266b86,0x970aecd730f84d66,0xb8d84e5709ac2703,0x95ccbe1719ae6be1,0x37190e368b95c2e3]:=by decide +kernel
theorem a4:Q 32 [0xbde5e7,0x7d977cbaf33f9b7e,0x37cb9e5c72dfe4fd,0x2db94df65af2d3ce,0x9e6de59fb17965cb,0x1f93a23961e75efb,0x7dbedf657f2bb95b,0xf26fbc9cdfdf7ebe,0xdf736f9b7e4ff6fb,0x9ab959cabf36f9af,0xcd7df6fbfdcd7e6d,0xf35f9afca9b4dcb2,0x953e54dcb317e552,0xa396e52da6e531cb,0x2ca9b81ccbe598bf,0x328cca7f296d3729,0x8d3733796072ce1e,0x54dc0e65f2cc5d37,0x667e65feacadcb72,0xbfd4aae5b4dcafe6,0x5f298d3733795372,0xacf929393dcb64c7,0x2d94e5319ab394e6,0x5b9f7ca9bc496e5b,0x24f9be96d37cdee5,0x4dca9b960703997c,0xa9b81ccbe1359a51,0x72dcd3e58196e073,0x4f9bfca7b4dccde5,0x2a7cb2c0e072c0e5,0x4df2696e52dc0e53,0xdcb2cb039537cca5,0x3794b70394f72c0e,0x581f30943cb7096e,0x72aee159cb032dc,0xafe58184e12dc0e1,0xf4b703e6c6aa6d54,0xdc38b34a2e692cd6,0xb3561703997e32b5,0x497892e69f37f558,0x64bf552a3ab09a69,0x2d5859a4b97fe2ae,0x24b55866aa692d58,0x59aa94bd5c496ab0,0xcd25ab2ff3612584,0xe1c496aeecd259a4,0xbc736692f1871259,0xa93c4966a4d3732f,0x4de2e0703997a6ec,0xcf2ff25cafd372bf,0x4dc0d372ff4dcb5d,0x372bfbfba6e66f03,0x997e2d6771728393,0x7ecee4bf9a7a6e5f,0xf41f9c39ce57f66f,0x95d31d37337b33ca,0xc95f67724b9ae57f,0x2ffa2f8cca7e33a1,0xf94ddd72d719d77c,0x4652f118cc472bf1,0x9a6c472d719f6dd6,0x3375cb5c677af118,0xcc669b96b88e5ae3,0x39e7bae5af43f59d,0xb1c9fe4d711d0fc4,0x72bfa1fe2e5af32f,0xb6394c673cf993ac,0xe87e7311db9dd72d,0x711cafedcf66f75c,0xe5af32f11cc9c47,0x2bf993ce9e5af447,0xb63923e64fe88e5a,0xe2396b88e5af2bf9,0x9788e5af2ffa2f94,0x9e121947e128b90d,0xf70943c867384d64,0x385170a2df7094e6,0x3e9b8536439d3c32,0xb721941e19d390e1,0x27fcc7d16fb8740e,0x437d9aff6437de2e,0x6ff5e796b90df68b,0x7dcd3e6fe43f9dce,0xc9e437d9aff6437d,0xdcec6e43359ad179,0x321bed16fb95fec8,0x7f335cd7c86fb219,0xadf7fb45e4c86fb4,0x590df68b7dcaff64,0x3f9a2df643f993dc,0x964ef2739ad664ba,0xf9ac972b25caff6,0x4bddfce9e56e6b26,0xf92f28e6b95b935e,0x56f2bfd92f83e6bf,0xddcec6e4cf7dcaff,0x773b279aff66bfdf,0xece72ba639aff72b,0x7d929e57fba63921,0xcd735f95fecd735f]:=by decide +kernel
theorem a5:Q 40 [0x13bf82e8208,0xeedc0e6413bbed41,0xda823b0182ee5182,0xee55464b04974c7b,0x551a4c1770381ca8,0xaee609381e754c57,0x81c431db4f0ece3f,0x5334be1de69d4cc5,0xf887b6db5d4a72f7,0xa53d05e94e83f797,0x4a739d29cb1f4a78,0xdd29ed676f740663,0x75260371ba037406,0xe9d9dd6998f875b7,0x74c60374ebe03740,0x6e9d5da60371a4e6,0xce035d80c060301b,0x8e13580c06038407,0x80ca6dbf506fbf5,0xf7ebece6fb8db2d5,0x674f74067477406e,0x374e7e037406e9cd,0xdd69bbb301b8dd39,0x7b4dd69ba72738f8,0xc060371b8e61e03,0x9db8cd60301b8c06,0xe301a4dc60371c26,0xb01b8c06e301a4e7,0x60329cbde78f3777,0xdcf1df73c77d9cdf,0x657f65dace2ee80d,0xd01ba0349bac301c,0xcfdd387a8dd69bad,0x375a7c37746d399f,0xba70715d4c060301,0xb8c06e315b8c0603,0x49b8e6ce034980dc,0x60371a8c06a3719a,0xc37130da0df61b7d,0xacdf65777d813e6d,0xfc0f37f9bdcdde6e,0x736fd3fcdae93367,0x9b1cd7e6b7357f0c,0xd4fc334f9a5dc6e3,0x719a3dc668733fb8,0xdc665f71cd9e67f3,0x3f0dc4c373070d86,0xc94f3e730395be67,0x6b33bba03740666f,0x758603740733f754,0x6e80dd69f0dde1b4,0xdd69ba66715d4c06,0xe301b8c06030180d,0xc6e332fc2030180d,0x460351b8c96536df,0xa837dfafb2ffbece,0x6fb8dcdbed665761,0xb8cc9e9361a4d866,0x4761f0cc7e93d1a4,0xf46637317a4dc693,0x71cd9cd6e349a4c9,0x733f25b8ca6dbf50,0x7efbfb39fee36cb5,0x5989e121c2438486,0x61f84d6439b7c33b,0x8516fb84a6438663,0xf0cc7cc2f0ce9e63,0xf0983e64f4a745be,0xe63f92f2190c86fb,0x21bec86437dbecc0,0xe8b21a2df643f990,0xdf6fb2ff90df6432,0x1cec868b7d90fe6f,0xb2fbcedf72b21fcd,0xf74c79dcdbdf74c7]:=by decide +kernel
theorem a6:Q 48 [0x6d6a28e465d2,0x34467b3b0a391c8e,0x395476a8ed5115e6,0x9a39196d3b3a369c,0xdd466cf46d461b40,0x68a8d46647465451,0x45468a30a20351cc,0xfd1198cd1518cc96,0x880e76db993a0fdf,0x676739d971e771b9,0xdb2e77e874fae7cf,0xe80187400c3a1d0,0x1dcc52eb0c3a0371,0x87400000e80d2629,0xe8cec2000090480,0xce04004874075d36,0x3a019758609030ce,0xab094e129fa8387d,0x84e7096fe18da8ed,0x61d0e80000090c87,0x4600061d0480e960,0x974c600619776785,0x61d0eb2002412033,0x8100121d74ebe03a,0xe9cbd0743ae98fc1,0x20619d36129c3ecc,0x7d070fb09ce12d7c,0x31ba53dac28c0000,0x187412191884400,0x1da4120901a68e00,0xc00c12006034da,0x66af403ad3498243,0x4c2214609699ec12,0x35d86986980cf8e,0xa145468b4cd9db6e,0x63f37798ffb31f25,0x7cc7fd98f969e63f,0x1b9ddac1efc00002,0x400c0ac3a0661100,0x16000d305d2c0698,0x2fb68e1580090d30,0x3003699edc069b4,0xcd4e8075a7c30486,0x980180880d30d301,0x9e1d115a2a345a66,0x94db731f9cbcc7fd,0x98f9ce63e61798ff,0xb31f8dcc9ed61d0e,0x8000019148743380,0x18743a033d78743,0x203e1825d31e7457,0x730e80006417c304,0x869938100121d0e8,0x75d383a019774609,0xe8770ceeb0b6e1a,0xbcc7e6ef0fb09ce,0x12cfc2057a53dad9,0x3d3b3cb2eb2eb2eb,0x3ab2eb3b37766cbb,0xa33c3d6dd9d76773,0x65d65a6cb4f77db6,0x75e5d75d74d75d33,0x3bbaba536dcf3e82,0xf3cfb9bfbecf3eb5,0xe60fb17cf3efcf8f,0x3f8776a391c71e5d,0x119e47222bcea391,0xc8e3b5476baa62b4,0x7228b1d9d5d11d9c,0x9c5669f44768c23b,0x18acf1e88ac5663,0x745168a288ad1461,0x44068e38a2a34406,0x2b3c394db73279cb,0xfbecc9ce73272cbc,0xc9e37327b6bcc9fd]:=by decide +kernel
theorem a7:Q 56 [0x61d0030e824,0x67ef04ba630e80d,0xc61dca30e875d000,0x48a43a300000482,0x40670200243a03ae,0x9bdd00cbac304818,0x675584a7094c87ec,0x3ec27384bcf0c6d4,0x76b0d30e80187412,0x33f3865d4987406,0xe30ea2a30e874075,0x90012190e8440000,0x24120336da00243a,0x3ae9cfd00eba64f,0x4808845d361f612,0x990d070fb09ce12e,0xfc31b65dac0003ac,0x8243200611000000,0x61d048240751c000,0x180182400c00180c,0xdbe8074069304808,0x80480cf61d01a4c0,0xc00d42006880cd2,0x1b6e64e8321fa433,0x990fd21975c871b9,0xddac00000e82f060,0x601688018000241,0x20561d01d4700090,0x300300300060336,0xba00060333782400,0xc00c04400180e67e,0x68a8c00d1019a4,0x36dcc9d0643f4867,0x321987c87e90e373,0xbb592492492482d9,0x49caea4c92492493,0xd926305b38b24924,0x9ec95d82c0693940,0x649ec93dba4e2482,0xef6ea4e54d80ee66,0x80e06db81a0fdf60,0x67381fa6b79b2ed7,0x4b0cc7337a4c6eae,0xd949b2c349cd9e93,0xdd34bacb34b2c3a6,0x474bacb34b349e5c,0xeeecd2cbac335d65,0x955955d2594c9653,0xf5066bf4967325c6,0xd96abd5d01ba0374,0x6eb0c66e80ddc5d,0x19ba33776633d406,0x30180c060371ccf,0xcfbf080c0733f018,0xc0633018cc96039,0xe3cbde78f87f9e3c,0xf1e6df8c79b7e37e,0x6df3c79b7dac34c3,0xa0061d0030e86406,0x9314bac3cea8d761,0xd0e80000c82d2629,0xe93800006452033,0x81003a1d01d74e1e,0x8065d618640c33aa,0xc25384a64341c3ec,0x2b384b9f0c6d476b]:=by decide +kernel
theorem a8:Q 64 [0x443,0xbc92630272238582,0xcb09926335905909,0x45c45c45c828ec56,0x2b42b8b0596128ba,0x58a3388b16519a6e,0x128b5da28b158b05,0x96122a22ca8ba8b5,0xd94db743f9cbd0ff,0xda1fa0fe87e73993,0xbce87f2dfa1ffa86,0xf61a19d0be9361a4,0xd864b61f0f469361,0xa4d86857d1a4e6cf,0xbb49de7f7684f719,0x2d2736725a4c3713,0xdcc1c377bffda0d,0xff67399d6d08f03c,0x5c0f17033592e69f,0x39a7ccbe0653c5c,0xe1e70f03b8bce1d0,0x7f3879a7ccbe70f3,0xafc5e2f66fbfdfed,0x6f34f7dcd3e6ff8,0xb9ab9ae6fffbc5ca,0xf178b9abcdfe56fb,0x35cd7e6ff34f9979,0xae6be95552352495,0x8a4a8954c6923524,0x28cd495128d46a35,0x72ac2d1a9598cd64,0xb8a6d12a98d24951,0x549520bd540fa514,0x9513955716de283c,0x7df7978acf1798cd,0x578b2d2a9546a551,0xa8d14668d92e29b4,0x49a7b46a46aa9251,0x4951292490aa4a89,0x4923455254e9a827,0x4a292a25174d09b2,0xc26cb45a0c27e84c,0xe61379bad561365a,0xbdd01aedd3d80cd,0x6ea09c06e80dd85d,0x6998dd31b4f86ee8,0xc06e80dd45b4c067,0xb01aec069301b8c2,0x7db01b8c069301ee,0xc069301b8c266b01,0xb8c06038407080dc,0x6cb65fa837dfafbf,0x5f6737dbcf26ab40,0xfb0cd681749b0d26,0xc325b0f87a349b0d,0x27a3ede8d27bb49b,0x8e6cfdb71a4d264b,0x4992dc736765b6e8,0x6e83a1bd0dff6b3f,0xdbce98eab0eba03a,0x2452350ee00051,0x8049efcf609039c7,0x9f0400c3a006101e,0xed77c122b3d8403b,0xbc30a307ff778785,0x609fdc00483b7807,0x4f38b9bfd00c99dc,0xcae09030caaa536d,0xfa83f7df7d25b9cc,0xc4e5ef02fc6d976b]:=by decide +kernel
theorem a9:Q 72 [0x2931d2637,0x576ca3dd949d2636,0x5274b0d525d2c3a5,0x22f4bacb293a59bd,0xd2ad2c3669669669,0xc27d2cd2cbac335d,0x65955955d2594c96,0x53f507efa4b5992e,0x36cb55b2936406eb,0xacb0dd65d64d65d6,0x5d65d64c7a315b2e,0xb2e80d26e80d2643,0x1baed2d26eba7b4,0x9ccdcd25a8cd699a,0xa34579adb73a79bb,0xfbe9afd35827cd68,0x8f65aaf243f0eed4,0x708d1c88cf613d1c,0x89b9947222bc8e44,0x67b5cc8ad1c88ec5,0x688cc768e715a31d,0x11da268ec062b49a,0x28b15a22b4513456,0x4b45d45144d45d15,0xf0d119a22b44d19a,0x6d1745690729b6e6,0x4f397f79732759cc,0x9c12f327443cc9d5,0x7327f51fee80d76e,0xa3dc06e3751de037,0x406ec2eb4cc6e98c,0x7c37746037406ea,0x39da6034980d7603,0x4980dc73bed80dc6,0x34980f76034980d,0xc709ac06e30180d2,0x7080e10194db7ecd,0xddf7ebefd7dacdf6,0x8f65dad1bec346b,0xa33d26c349b0c96c,0x3e1e8d26c349e8d1,0x8fa349eed26e39b3,0xa2fdc69349cd9c96,0x9325b8ea7edba9fa,0xea7f53ffdacff60,0x87cb3aad16ee80dd,0x1bb4ff019edd618,0xdd51ba0375468af,0x74567b74c6a37457,0x530180c06bb01b8c,0x60399fc20301a4e,0x67f367019ec06035,0x1e6cd60301a4c06e,0x351a6c065397bfb7,0x8ff79736f39cdbd1,0x4f36f8dcdbfbce89,0xf25bed12e6b25d07,0xcd64b9592e5732f2,0x5cd9e74f2b735a23,0xc966b95ba21e56f3,0xbfa2392e66e6bb99,0xadf7fbc9bef2737f,0xa03f21ee764f359a,0xe6affb95d31cd72b,0xfdd31e56fb95cdfe,0x6ff36fa639ae6be0,0x9240241209000650,0x1249ec12090044,0x3b8048241249ec12,0x49ec120924f60161,0x952a43f82412000c,0xb286f412a0904b28,0x212b6e541cbecbec,0xa84794e66bcd96ab]:=by decide +kernel
theorem a10:Q 80 [0x194c7b3,0xcb2eb2eb2eb3ab2e,0xd2d2cf33765d65d6,0x767aecfb6cb4d769,0x8765d65d67569bae,0xbae9d7dd74d74d74,0xa6db9e7fb3cfb7bf,0xbecf3e96e12779cf,0x3d56006012090030,0x187408012e9ec,0x1203a1d058100241,0x200649ec00c95d87,0x400c000300301a5f,0xc001c01ca0061084,0xc00d42a14086db,0x98fcddc87e90fd21,0x92fc87e90de68b55,0x8743a00a4121d000,0x100a407a304ba630,0x30cbbb30e80d2ee,0x1d8130e8a4120320,0x7498012090c8740,0x1d8e9a02083b0b6,0xe1a0bcc7e6ef0fb0,0xfb09ce1d6fd19d57,0x12df26b027117241,0x6d160a138ecd66b2,0x6b20b234d173188b,0x16863b3abc828ed2,0x5e2a2c66284e00d1,0x69671dc160b0c018,0xa3b1611d80d1695f,0x65b2e87f347a1ffb,0x43ff687e7308fbce,0x87eaba1fb2c255c3,0xa00a412086000220,0xd369ecc12e98c34d,0xa6bb0e80187400c3,0xa1a6d3a582406980,0x469a2c12090c869,0x80034e34c8602487,0x6cb97bcc7e82f31f,0x41cc7fd98ffb31f3,0x9cc7de746765a53d,0xd01a51dd01a4fdd4,0x980dd01ba93775a6,0xeecda7c375860374,0x6ea4bda60371b8e,0x6ce037180c073b71,0x9ac06034980f7603,0x71a4c06e30180dc7,0x80e101b8d96dba1,0xba0df74377dd0ddf,0x6b37d845d96ab0cb,0x203a052032016296,0x522e800197526000,0xb04e48780e8743a,0x2965861d0c805bb7,0xb14b2927468291f0,0x6402c23fd946fa,0x9652a1052845b9,0xadb35066fbef2cd5,0x99a0af3513ecb558,0x64321d0c875d4987,0x402ddbd865d47ba8,0x43a1d01d64064000,0xb0ca000740001609,0xb40003a0161d751d,0xe8025d468414a1d8,0x7d86b8e4341c3ec2,0xb38414f0a25d96ab]:=by decide +kernel
theorem a11:Q 88 [0x4dfba0374f60374,0x6e84dd21bb0bbb3,0x1ba037516430180,0xc06037180c060301,0xb8c27030180c0708,0xe101b2f0df437c3,0xbe4e86f93a1be4f1,0xf7dfc0fe4d561a6,0x1d0480d760974f60,0x61d0030ec7427bb,0xe87402595d8243b,0x480040090480c800,0x4009048743a000ec,0x74d01042165c2cb2,0x1a0e1f61f6139c2f,0x309aac00482400c0,0x7690200482407400,0x30e810024120064,0x9ec00c95d87400c0,0x30030007007280,0x8001801a8400d021,0xb6e63e8321fa43f4,0x867321fa4379a2d5,0x61a61d1480d36e19,0x75261d01b8c3a006,0x1d44261d0e814864,0x3a000e9288148a40,0x64002d019148643a,0xea2e9a020842c,0xb85964341c3ec3ec,0x2b38636cb55c9259,0x8c09c905463b0cd6,0x2b26b20b058284e3,0x4e632514db4ecf20,0xb6a4dc5c466284c6,0x703803b60b058600,0xc26e316d161b4074,0x365d0fd0743f687e,0xd0ce612f79d0d974,0x36587535e9a70e87,0x407b304ba7b0e80d,0xc61d0030e8018740,0xe80d76090e80008,0xec2090480c800440,0x9048643a000ec74d,0x1042165c2cbf507,0xfb0fb09ce17984d,0x56133e012090430e,0x82180008034d9318,0xd36530e1d01d103,0x4c32090c86986986,0x980d2ce006006006,0x71161a6000d38d,0x394041065b2e63fe,0xcc7fd98fb2e63fec,0xc7ce731f79d19d56,0x1d0e800904874320,0x1002406bb04ba63,0x30e8018763a134,0xcb87412cd2c121a7,0x48004009048643a1,0xd0e8743b1d218082,0x1094e1f663e8387d,0x87d84e70bce8ceab]:=by decide +kernel
theorem a12:Q 96 [0x1,0x4aa552a3542a5c33,0x46c54b69b549ac34,0x6a49246cb1455529,0x2496062aa9492351,0x74d4b28aa6728aa7,0x4d50784ca61329a2,0xd0613e584ce6139e,0xbb2ed61329a89cd8,0x4d84d84d099a13b9,0x9ac3219a43348668,0xaea613b990f470c2,0x2b84d70c24b15c21,0x325c29315c26b099,0x2e1719acd1e1b898,0x6e60f930de4e7cf9,0x30a7cced7930da87,0xdd01ba0374067b75,0x860350bbaa0f85d0,0x1bad375a67b74c6d,0x3f5bb4b15d4c0603,0x1aec06e371cd9c0,0x76301b8dc668f840,0x6e301a4c06bb01b8,0xc06bb1580c57db01,0xb8c566b01b8ca6db,0xf506fbf5f6737da8,0x1df614765dad3fe7,0xb5d9ed767b4fba7b,0xe067b5dd2e967bf5,0xd2fb7b35daeec6e3,0x347c0dc730f71aef,0xb6bbedb8ca72f79e,0x3cdde6ff3c79bf9c,0xd3cf5d765dac3ae8,0x2412137e1d000760,0x4a67cc609039003,0x44b780490cc609,0x74f62109df778600,0x613aeedcc00c3b02,0x6939e09048641dbc,0x129f3994041029,0xb6fd41fbefbefbe9,0x31ce613f79b2d560,0x90198c12e98c3a03,0x7187400c3a0061d8,0x130e875d048243a0,0x20048240640020,0x4824321d000763b,0x2808210b2e16590f,0xd87d87d84e70bcc2,0x6ab003ac98c00c32,0x1000c12290430e,0x80e8004019048640,0xc00c066b0030030,0x300300381300300,0x1c01ca020810d9,0x74674190fd21b2c8,0x7e90ce64379a2d96,0x492492bb24905d32,0xbabb24c6498c9249,0x24174eb492bb2576,0x49ec93182ef74a71,0xe54d80f664920b01,0xa4fe501b24aa4aa0,0x34db6d36834dfb8b,0xf5367309bbcd96ab]:=by decide +kernel
theorem a13:Q 104 [0x65,0x26c80dd7597526cb,0xdd64d65d71b2cb0,0xef6eb22b65d49b2e,0xa4d9d18ac06ea4dd,0x499aef0dd49ba934,0x9ae1cd25a8e67e6b,0x4cd5e6b89ce9e60e,0x1b0d9ac9be6b0d9a,0xc30f33add2b7fa58,0x74d2eb2cd2cd2b77,0x56967874e8d9d1a4,0xd6df4b0ea6b67a74,0x6cf0e96696747eba,0x9d2cd3537596746a,0xb2aba7070db6e56f,0x48f95bd23c361b95,0xbace56e1ef99d6d6,0xbeb5711ad3d68e2b,0x118ad67e2b59b8ad,0x65eb27618ad63f53,0x15d4c5753a9e8d58,0xe2ba98ad4eea2f15,0xa9bd62eb0f583abf,0xc562b42b8ac562b2,0x58ad262b159a7c56,0x4b15f0d5eeaef0dc,0x4c373070d86c9aeb,0x30f385fe675b0d86,0xe9573d2c3a6956f8,0xd9a59a5556bb4d5,0x9f4b0d949d2c3652,0x74e8da74b34b34d4,0xf46ac769d35369b2,0xce8c875356a66970,0xdc4e56f48f95ba0c,0x361b95bace56e177,0x99d25d57e2355baa,0xbc562315aa9c56a9,0xf54b8ad51ea8761a,0x9fea62ba98aea62b,0x53bd4c56a6fa9e8c,0x57539db8cd62b15a,0x13c566b158ac962b,0x498ac56e334399fc,0x564b15b8d4ce68f6,0x5c4e91f3070d86c9,0x9eb30ef859e6746f,0x99ccd4bee80d4aee,0xa4c06a4f7406e80d,0xd523bad3d1f0d47e,0xeb0da6ea8dc06e80,0xdd517b4c06e349cd,0x9c07bb0180e76e33,0x580c06e38407080d,0xc61b8986d06fb0db,0xec36fb59bec2bf33,0xada9654a54923629,0x2a26531a4a5490a3,0x392544a954aa552c,0xa9b5ca3616e6b252,0xda6d13298d24944f,0x3995215495122a92,0xa50fca9ff2dcbdcb,0x6832d94cb7cb2d9c,0xc2aef319dacb6534,0x92491b2c53940b49,0x24972a50459ca05a,0x4942b952f26b1407,0xa4b95282a728160,0xa8672807ca85e16d,0x43392da6d02e571e,0xb2f7d507ad0df539,0xa2de7afa23b5ea53]:=by decide +kernel
theorem a14:Q 112 [0x637baeb0dd8,0x5e037406eb01e175,0x79eeb19d78eee8c0,0x6e80dd5a7ab7c060,0x355b80d49e034980,0xf76034980dc70aa3,0xc06c5f0180d0cf08,0xe1019bbc37130da,0xc361b0d86c9deb3,0x103871e675b01e8d,0x961ba936586c5762,0x7b293623b0fd9758,0x6ec2f75975935901,0xb2eb2eb2b4701bae,0xaabdd75d42f9ae9a,0xe9b9c361b0ddf1c3,0x6830d86c9ceb30ff,0x86fe675b65901bac,0xb0ef6eb26b2eb2eb,0x2ea4d961bac8ad97,0x597526036138ac06,0xeba9335d7526ea4d,0x26c1f3496ea4cd01,0x9b7cd7139d3a0c36,0x1b35accd61b3586d,0xe675ba7474b0dd71,0xb2c1765274b0d525,0xd2c3a581f4bac076,0x59a5961d8d5a59a5,0x9a59a56eeb3fa59a,0x554eeb2cb0d56557,0x4e1e4b2992ca61b4,0x186c364b5992c3ef,0x33adaaac269aa9aa,0xc8d864b5dfaa6aa6,0xaa2b571597aba385,0x515a91f1547c2bff,0x34d25a8cdc4966a4,0xc97367c5466cfc49,0x66a4c96bf795c4c3,0x6830d86e56b39586,0xbe6746f9586e961a,0xfbd7cf4b0dd5efb2,0x9365274b0d949d2c,0x3a6975966966991b,0xc96bb7659a59a56,0x6ead766954faa5dd,0x65961aacaae9b1c9,0x65325dcbc36830d8,0x6c96b325869e675b,0x6595ebaf3c06eaf1,0xd961bacbacaefd76,0xed3d1f0dd71b2eb3,0xc315ac7da6eb2a7f,0x69ba936776ea4dde,0x19aa6f69aebdd778,0x66ba6b4cd7e1b89c,0xe9c361b0dce9c373,0xa759ce9c32f33add,0x2ba7a5874d2eb2cd,0x2cd2ab2ce8d26b9f,0xa58753d1ae5d71f4,0xb0da7a3e1b34b34d,0x4e9769a9baa37659,0xd19acaae9adc3713,0x95b86e56e830d86e,0x56eb395b863e675b]:=by decide +kernel
theorem a15:Q 120 [0x30090e8018740,0x30e808025d3d82,0x43a190e82c01d800,0x375260900324f600,0x64aeedc400c3a190,0x37526006ce8c3ae,0xa218018018750698,0x187407c350db3b4,0x1a6436dcc7e6ee43,0xf487e90ca0e43f48,0x623765aac3a1d003,0xa190e86400194052,0x3d1825d3186407c,0x314bba30e80db1e1,0xd45b0e1d14b34b04,0x86452007491d80c8,0x251d43a191486594,0x6874065041d85b70,0xd05e63f37787d87d,0x84e708b3d96ab6bf,0xb5ded6b7b59ed6af,0x8edaaf6b53c7768e,0xed1db51c770b4fdd,0x1dead37ed8ef51d8,0xac77531d8ec763b1,0xdb4d9ce3b158ed16,0x3b65f8cfb63b3ab8,0xee119a6c7603697b,0x49c762b1dd4c762b,0x158ec563b4978ee1,0x15dcc760368fb45c,0x763b158ec763b847,0x6031d8ece4e3b847,0x603687b41ca6dbf6,0x68fefbefa4ff398b,0x1c45ecb55fbe867f,0x87400cf70030d300,0x30005d30d369b3bc,0x12e98c34c06e314b,0xac30030e80187434,0xc121a6290001db4d,0x9ce1a6091dea1a61,0xa6290cb23ba98698,0xca1da1d9c7ca72f,0x798fd05e63e8398f,0xfb31ff663e7398f8,0x89d976b66fa36b35,0xd1667db3b4598f6a,0x36a36a2edb0a2e8e,0xd168eb6ced1a9da8,0xda88ed97e3bb611d,0xb4ed15da13b4073b,0x5dda2bb6a768ac57,0x68aed01cedc76c22,0xb35da039db8edb45,0x76c36db0da03b6d0,0x1cedc76c3680e76e,0x365cbde82f647af3,0xfb5e7f6bce73af38,0x85ebcf96faf3b2f5,0xd4278e3a8cd96e33,0xd4f6334dea6345eb,0x8ea33d467dbd4669,0xbd4c7884e873b657,0x8cc26e3358ce0613,0x71f6e6ce2b458ce0,0x788cd3789ec662b7,0x19ac664b15b8fb73,0xf65cbde5af78fa8,0x7f2e5ae7315fbce5,0xaf73f96bb2e961b0,0xd8dec4761fb34b34,0xb03d5a59a5949d2c,0xd2b5f5abd2caf1d9,0x4fc365274b27d877,0xf765274b25f46c8f,0x5565ec8763fb34aa,0xfd4becb286f55954,0xe2e6ff0dc4c36830,0xd86c361b27bacc41,0xe1d799d6dd71d2c3,0x65274b0d949d2c39,0x1b1de961d2c361ba,0xcb34b34ab4b2bd7a,0x59a59a4474b3488d,0xd65961aacaae9bdc,0x961b2586ee61b0d8,0x6c96b325873e675b]:=by decide +kernel
theorem a16:Q 128 [0x698743a,0x371865d70787406,0xe30cbac170030ea8,0x43a1d01d65c0e190,0xe86400e9280a4521,0x91480033680c8a51,0x65b87432290eb28d,0xe80ea083b094e12,0x990d070fb0fb0ace,0x116bb2d5692951aa,0x146a4922ec2a54aa,0x852a9243b5214d35,0xa96d19da7679096,0xd368070b7fd42954,0x69b0276a4de438dc,0xd00e16fba46daa42,0x8070b8e5a73790a0,0x1c2def45b6fd41a2,0xfd45fa8b39a2c4ee,0xcbcb7a2fd0eb79db,0xbe1d0e80dbae1975,0x261d01b8c32ea4c0,0xc3a0061d003a190,0xe864001176104824,0x3a190006a3f4c320,0x945dd4f61d0c8a43,0x2ca343a032820ec2,0x5384a7ea0e1f61f6,0x139c226f65aac064,0x120061b9e1d0d300,0x30004034d9318743,0x4d9e187400c8eda6,0xe032091da2c34c3a,0x3e186980dc60060,0x6006006a10d30e8,0x643aea2186980ea0,0x834ca6db98ffb31f,0xf663fecc7fd98f9c,0xe63e25f65aac3a1d,0x3a190e86400100,0xe80db8e1d45d6dfb,0x6dc3a1a6c98c3a29,0x1d80e8251d43a,0x1d14865946874065,0x41d85b70fb31f41,0xc3ec3ec273844aec,0xb55b2c80dd7786cb,0xdd65d66175d74c6,0xeb2eb22b69baccec,0x6ea4d9ddba93778,0x66dcda6daf75d499,0xae9a037186e273a7,0xdbec373a70dce9e,0xdff3a7127cceb61d,0xe80090c87432000,0x8024074b04ba6300,0x30e86407c30ea2da,0x70e8259a58243b48,0xec074128ea1d0,0xe8a432ca21874065,0x41d84a70fb31f41,0xc3ec3ec2738448ec,0xb55d2d9fa5874d2e,0xb2cd2cd2ab2ed2dc,0x75b7a746ca4e961b,0x3a349d3a3a9b65e9,0x61b4d77c3a59a59a,0x6a74bb4d4dd3afb2,0xce8cd65574e5e536,0xdcadfd95ba0fdf65,0x6eb395b88fea6eab]:=by decide +kernel
theorem a17:Q 136 [0xeb2e,0x8f0030eb2e2f0006,0x5004874373c3a006,0x1d0006b7800304da,0xcd700300301b8c00,0xc06e300300300300,0x3508018018018018,0xd42006000d04006,0x436dfa8321fa43f4,0x87e90ce643153b2d,0x56492492e3772f92,0x482dd703cae92632,0x4c64924920b75ace,0xcf725764ba9dc736,0x724f6498c177b01b,0x8e54d80d76492030,0x1ba7e501a51c0603,0x8498406747f5b7ea,0xfdf7df4a3e73177,0xbcd96ab0d30e8018,0x75174b8743a03acb,0xa3c3a190004000c3,0x21d0c8005a03a1d4,0x599e1d0e8743aea3,0x43a03a820ec3ec25,0x321a0e1f61f6139c,0x229f65aac066364c,0x6ea4d93dba1f36ca,0x4dcfee7765d49b2e,0xb2eb26b2eb2eb2eb,0x2d5f01baebaeb05c,0xd75d74d74d77df4a,0x653f507efa517398,0xb9e36cb55b9bdd01,0xba9301ba0376175a,0x6e80f86ee8c06e80,0xdd6abb4c06039d80,0xdc6034980f760349,0x80dc70dcc06e6701,0x80d27080e101b8c3,0x7130da0df61b7d86,0xdf6b37d8a5e66ab0,0xd30e82406e30cbae,0xf0030e87406e30e,0xa843a1d00965cbe1,0x90ed20008024121d,0xc8005a03a094710,0xe8743a19751a1d01,0x9410761f612990d0,0x70fb0fb09ce1147b,0x2d5603d1b2c375ca,0xee39b3b2c177526c,0xb0dd61a4d960b9ae,0x4f6526e4771fb2eb,0x8ddc5ecbacbac9ac,0x80d97597596a780d,0xd7598eebaeb0cd74,0xd74e7fefbed71fd4,0x1fbe943ce62df143,0xd4deb600243a0061,0xd0e82c04012090e8,0x6400030e803b01d0,0x4801927b00301b89,0xedc400c3a1900375,0x260060370f875d50,0x80180ea000600603,0x70ba8400d00190db,0x731f4190fd21fa43,0x3990fd2189fd96ab]:=by decide +kernel
theorem a18:Q 144 [0x12482412012001,0x4a00924c60900120,0x8f0f00924c60924,0xf609048241249ec0,0x2c52a54f170c8266,0xa090492052800821,0x2b6e541cbecbecbe,0xcab355e6cb55c787,0xc9ac09c920a08b05,0x96133545f6e6b248,0x2c84a2f0ae22c545,0x8cfb71162ca334dc,0x2516bb9aea28eea6,0x2c16584a2d77a0b0,0x596122e165cca2d7,0x6536dd0fe68f43ff,0x687fed0fd674a779,0xd0fd5743ff402c16,0x2c001900b0482d,0xdfe8000160000b04,0x8aef700160160160,0x160bbd8a4320174d,0xec120ba5ae63c1c0,0xcb2800016094105,0x28773f2dbe507c94,0xf9e5f27335e7c94d,0x96ab24c6498c95d9,0x27b24f649ed949d2,0xc3953649ec977f92,0x49ec924966f74ca4,0x92492482c9777924,0x920b75872bac9329,0x2abb0329c0ca7ea0,0xe07a37819cc96f36,0x5aac577b8a28a28a,0x8e04662bbbc1141e,0x45058a28a2822823,0x31751417431451d8,0xac5608a0f2282e87,0xeb44504662a2c114,0x1e450582883ca2ed,0xec608cc54583c8c,0xd36282d174b29b6e,0xd8f397b63f2ed8e7,0x3993bced8e53b63c,0xb7ed8e53773ba037,0x406e80cf6e9ec06e,0x84dd69bad375a67b,0x74c6d37516430180,0xc06bb01b8c060371,0xb8c26e30180cf603,0x5d80c06130180d26,0x371a2dc60365b2f,0xd41bef96fb39bed9,0x6fb79e4d961d7412,0x1cfeeb9dc39bc391,0xdd71f8003a802412,0x1914801801afed77,0x96e798c3b7dde1,0x86407c30ed777860,0x61d9eef0c00c3b1,0xdde1a85d7eeb70c8,0x259bfa83b7864521,0x965289c253c06504,0xe9e536dfa83f7df,0x7df7d2939cc5ee2b,0x765aac120371825d,0x3187406e314bac30,0x30e801875175787,0x43ae824321d0c800,0x200964c6090c8a40,0x2d01904a3a87432,0x290cb28d0e80ca08,0x3b094e12990fd87d,0x87d84e708abd96ab]:=by decide +kernel
theorem a19:Q 152 [0x32c80dd75974f6c,0xb0ddbdb2fdf15bae,0xbaeb2e9ed931bb7b,0x67462ba9bacbabb0,0x1b49f86aff76c603,0x683f0d5df080dd49,0xf0dfaeeaedde1bab,0xb35d15f6c06e315a,0x6c0678729b6e74f3,0x97f7d9d39ce74efc,0xf9d38c7d972dfd5f,0x8faa2df7f8ea337d,0xb8cf519f6f531e3a,0xe3a8cf5d767dbc51,0x7437d7be9c668b19,0xa6d16bbedd6dc56f,0x9f458cf119a6f13d,0x8cc56536dcb5e72f,0xefb2d7ad7be5de72,0xd755cb5fd3198d76,0x7b3d98ef6f8fed9e,0xcf74b3d98ef7a3ed,0xeccf6bbb1be1deff,0x34aff0deeebb4d9,0xefb678729b6e88f7,0x37f7da23d6bdedef,0x365aac924c6492f5,0xf24905d2f5797979,0xf926324c64aec93d,0x927b270663bcb82e,0xf74bd9e54df2f4f2,0x492490593abcdc92,0x4905b3fd5cf2a55d,0x92652553bfa6db69,0xbf53683f7d4d9cc6,0x1ef365dac124d2c1,0x2498c12090482432,0x7350482497af82,0x4120124800240924,0xf609048243a09000,0x212f2f00001c002,0x4ad97d94a72d05e5,0x41cbeca7321bcd97,0x6b14d26314926314,0x824120061904a545,0x3bb8a697ab8a4520,0x524a143a290c8,0xa43229000001a5e4,0xe0014820040a0552,0x9aa535682eaa0c87,0xcb5566ac6d976b5c,0xf2f4f4492635cf2f,0x4744a21a2512b98c,0x8a7775cf2f3f44a4,0x925059cca8944a25,0x131944a494539d5e,0x3e94e9ab5e205450,0x1d4a7a94f5a0bea8,0x3f797a9cc60ef3d6,0xd7abcdf545bcbf1d,0x466f2719eaf1f19e,0xa8bd71d467ae28ba,0x1b39d58e33458cd1,0x7db15a2c6788cf11,0x98ac662bedb2e5ef,0x2d7afbfbcb96b9cc,0x5fef396bb2e5aecb]:=by decide +kernel
theorem a20:Q 160 [0x9aeb04f9,0xac45c09cc66a28cc,0x13cbcd64920a08ba,0x8cc5d6132482c9ce,0xaf1f9056a3acdc58,0x2cb09d4c7a0b0596,0x122e165ceea7b199,0x4c665319ce5fdf46,0x6731b3bcc66ab19f,0xb2cb2cb2cbcaa5bd,0x659659795466acb2,0xf30acbcb6132da6e,0x55da6e66e6ca3394,0xb69b94f69b99be22,0xb2da6cde1a6eb6f2,0xbf6dcafd0734ff65,0x7e731afbce5aeab9,0x5ffb35d609f3588b,0x903f98cd451982ff,0xf1467359aeb7b924,0x9a8a08a3382ea334,0xdc920b273ac82b4f,0xd64e2c16584ea63d,0x582cb09170b2e67,0x5318cca633298ceb,0xefefa33398d5de63,0x3558cfd904791172,0x7f117206f20b68b,0x509c266b3598cd6,0x416469a2e631162d,0xc76d2f146711731,0x88b16863b68f8a33,0x88b1516334d8ee0b,0x5961228ec594760,0x345aeca653a1fea7,0xe87fed0ffda1f9cc,0x68ef3a1faae87e53,0x249257649ec95d92,0x7b24905ba1324931,0x926324f64d2c9241,0x6ea2da649ec95d82,0xfd60369384fb6037,0x1927b25760bf580d,0xa2e138180d2ce032,0x6126101e2ca73874,0x1e2fdc5fb8b398cf,0xde6cb55eb02fd517,0x27c7519c07c67a8,0xcfb7a98f1d71d467,0xaebb3ede28ba1c05,0xd60e33458ad1633c,0x4669bc4f633158cd,0x362be1f6eb6e536d,0xcb5e72fefb2d7a5b,0x8cdde72d755cb5fd,0x3198d767b3d98ef6,0xc3cd98cf74b3d98e,0xf7a3edeccf6bbf5c,0x3d5ffdb4b3a4e96,0x4b3d92cf1f32f6dd,0x11edefefb32fa5b8,0xcbde6cb55e803e1d,0xda8e471cfff44679,0xfee8e44579947239,0x1c76a88cf6baa62b,0x47228b1db4bc56b0,0x746863b6878ad5ee,0x88ed134760315f0d,0x1158adfde8a2d115,0xa28b45144d45d446,0x688ad119a22b4456,0x334d94db73279cbf,0xbecc9ce73277f3cc,0x9c64f32796fcc9fd]:=by decide +kernel
theorem a21:Q 168 [0xc6635d9ec,0xf66349b0f36633d9,0x8cf6634998fb6633,0xdaeec6d8f5b7c0d2,0xee93a5a6cf64b3d7,0xccbdb74479bbfbec,0xcbce639fb17b2d57,0xaea13c71d4670ff1,0x9ea334dea63c75c7,0x519ea33d4c633ede,0xa63c427436c3ad9c,0x6703098cd361387b,0xf6e1de2b458cf119,0xa6f13d8cc5773b98,0xcc962be1f6eb6ecb,0x6dcb5e72fef2e5ae,0x731cbbce5aeab96b,0xb2e6bac908f90506,0xbe2c16584ea6398,0xcd6633514673584e,0xb3188b98c2deb34f,0x14660d4c519ce758,0x738b28cd3709d4c7,0x20ad7f5af8b05961,0x3a98f4160b2c245c,0x2cb99d4c6336d8ce,0xbee33f7df466731c,0x7bcc66ab19fb0af8,0x4bc21f1d46706782,0xb8cf519ea63bde30,0xdfc7586b8ce19e33,0xd618f0bf85b8cf53,0x1c13e66f8bc3ddee,0xd775ab8cd2de3382,0x3c0bd21e87719e23,0x34de2333cf8ce00e,0xfc729b6fd9a3fbe9,0x4fce638779b2d57e,0xfb215f204f1905b4,0x582cb09926335905,0x90945c828edaae2c,0x458b2c2516bb98cd,0x45198ee14e28ce6a,0x2ca334dc2516bb1d,0xc160b2c2451d8b28,0xec068b5d94db743f,0xafbd0ffda1ffb43f,0x398dfde743f55d0f,0xfd909fd7b73598c0,0x9da2b45abe28ce04,0xc594669b84c0fcf7,0x212f08f843c813c6,0x4151160b2c264905,0x909797c82dad4f16,0xb2c2606e7bb60b0,0x596122da2cb6bafb,0xf3dfbe94ca7ece5f,0xdf4a6e731bbbcd96,0xabf7d146628a28a2,0xe118cc1141e45058,0xa28a282282331751,0x59198a2a23b15823,0x3160fe3383b82283,0xc8a0b19ded144119,0x8b882283c8a0b051,0x1983ca2e8cef608c,0xc5c41e4669b14178,0x9ec46db11ce5fdf4,0x4673993bcc47e88e,0x5be23f41837ebdb0,0x75b5168b57f0ac10,0x9e1982797ca8cd36,0xd2fff618306782f,0xc15c1b51c0e118cf,0x395069c0e07020d,0x2f27c0eb567fadca,0xdaec07d87b6d95cc,0xed95ccbfddfbe532,0x994ca7ece5fdf4a5,0xeb31b7c6d96abf7d]:=by decide +kernel
theorem a22:Q 176 [0x9,0x2492493d927b2497,0x5935924924f6498c,0x925da5928b2495d9,0x2bb2490580f86935,0xc3ca0326967b99b9,0x2bb34964aedda5a4,0xc934934067c735b6,0xe70f3979c3fb3878,0x9fce1ce66bb17b2e,0x5be0160160160161,0xd0e805d37b0482cf,0x6866016016002c16,0x160940000124,0x8a0001d00b0482e2,0x5e8000160941052c,0x379f7929f283e7de,0x4e70bcf9f596ab24,0x92626e49ec9a5931,0x2f24905bb292498c,0x931927b26964920b,0x7516d324f64aec17,0xeb01b8e58180dc64,0x9ec9a582ef60371c,0xb8b01b8c064c24c2,0x32994e70e839c3f,0xb387f670e737dbcd,0x96ab3198e24f11f3,0xd98ef6c34d98cf74,0xb3d98ef7a3ede8cf,0x74bf5b8e6cfdb71a,0x4e964b3d92dc6536,0xdd11d07efb44759f,0xede75375592498c9,0x2622e4920ba621f2,0xd2498c931927b24f,0x649ec93182ef74e8,0xe54db27b24924905,0x93a924920b756ff2,0xbac93292aba7a74d,0xb6d37ea6d07efa9b,0x398e9de6cb558249,0xd182493182412090,0x486432b504824988,0xb824120124800200,0x90482493d8266209,0x493000032800,0x820ccbeca539682f,0x2cdde5f65399b62f,0x65aac534e8c52498,0xc53498c12090c864,0x1295148a698878a4,0x520000524a019148,0xa59618a4187f8a40,0x5248200019a56e,0xe800820caa5354a6,0xad05d59bb9beaab3,0x567aecb558a69318,0x249318a698838241,0x2090482432291482,0x4000002532824122,0x924c6099a8240005,0x24c40014a0020832,0xa94d529ab417566e,0xe6faa9cd5b17eaab]:=by decide +kernel
theorem a23:Q 184 [0x534d263a5,0x8603759a59a62ff0,0xbb498e931b2ee8d9,0xa5961d35369b2bb0,0x1f0dc736765274ae,0xd5ed80dc6cd2ce8c,0x7c38406cb3a3559,0x5406e329b6e56f37,0x795bd05df7ecadce,0x72b71e3b2d57c80f,0x93180cc7080da7cb,0x4c07af2d331b4cc6,0xd369ecda6d369b4f,0x5d9b4da6bb69b8da,0x67b6998da69369b8,0xda6d369b4db5e13d,0x9b4da6d321aa43a9,0xb2e5ef3cf41cf3d9,0x793e5cf3ce63bf79,0xcf3d96492632498b,0xb92482e98b7ca492,0x6324c64aec9a5927,0xb24c60bbdd3c3953,0x6498c924924164ea,0x492482dd6cfcaea6,0x3d92652557536db4,0xdfa9b41fbea6ce63,0xb779b2d560926960,0x924c60924c609048,0x24321952824124c5,0xdc12090092400100,0x482402c133104824,0x9000800019419010,0x42529ca5397d9507,0x2fb29ccd79b2d562,0x926962924c609048,0x24321904a543229a,0x62de291480001492,0x8064521914831571,0x48a6900004000528,0x3202082a5354a6af,0xaaa0cdf5559ab1b6,0x5aac124c59c12498,0xc124c57c12090482,0x412190c824120000,0x1099412090c8266,0xa090492001100032,0x83202084a5394a72,0xfb2a0e5f65399af3,0xd557aea13c71d467,0x15719ea334dea634,0x5eb8ea33d467a98c,0x67dbd4c7884e86da,0x76cb8cc26997ed8c,0xe06135df6e66e2b4,0x58ce0788cd3789ec,0x6773158cd362b8a7,0xf6e28e5397bcb5ef,0x1fef2e5ae731d7bc,0xe5af6d796b94c924,0x931927b24924905d,0x3292498c931927b2,0x4924164a2c924f64,0xaec17eb25772c0c9,0x5d9263241603d1ca,0x34bfb24ca4aa03c,0x594e70f377c5fb8b,0xf716b395bbcd976b]:=by decide +kernel
theorem a24:Q 192 [0xa6931bacb,0x9dd9a55a59a5949d,0x2cd305f82bd2cb2c,0xd31af66f74ab1a76,0x6965d6079aeb2caa,0xcaaecb9e5cf2e741,0xcb9e5cf2e7a67951,0xd663f78ddabea3e0,0x90482432ea4c00c1,0x2a10e8740669003a,0x4a00064520016800,0x7507432290c8752,0xa1d01042129c2532,0x1a0e1f61f6159c31,0xb65dac1349ec32cb,0x83c52290c8a432cb,0xc328d0c82412192,0x4f6190e8251a190c,0x80cd200649400000,0x44000328008206fa,0x694cd29c28337d34,0xe66c6d96ab24924c,0x649ec95d924920b7,0x6574931926324931,0x92482dd45b4c93d9,0x2bb05fac06dff960,0x6037192482c06df7,0x9536030193093080,0xf16cb9c3a0f17ee2,0xfdc59cc7def365aa,0xd96406ebacba7b65,0x86eded935d01b2eb,0x2e9ed931bac98c56,0xc80d97576036ffba,0x36f7a4d7ef080dd,0x49babb75d21ba692,0xc06e335360335b6e,0x74e83f7d35accd71,0x9f35c6d976b24c64,0x98c9319263249249,0x5d3a9249ec98af9,0x27b24c60bbdd3107,0xd609fcbd1c93d934,0xb24f6498c177ba74,0x7af6f97a792482db,0xcebef9535ec93292,0xa9f5d36db4dd7dd3,0x7efbea6ce63e779b,0x2d566331aecf67b3,0x1ded879b319ee32e,0x7b31dee31f04f8c3,0x9ed77636efaf9e06,0x9a749aed367b259f,0x3e65edbf66efefb3,0x2f398f7de6cb5582,0x412090e86493d8a5,0x96187412b10e8640,0x1914801925014d2,0x18000328064521,0x914d317f4a801808,0x20694cd299b37787,0xd37d34e66c6d96ab]:=by decide +kernel
theorem a25:Q 200 [0x18cc6ea772b,0x9ecc77b61a6d867b,0x319ecc77bd1c1df4,0x693dda4dc73678f7,0xb8d2693259ec96e3,0x3effadbf507efbfb,0x39fede7537adaae8,0xdd01ba033dba630,0x1bb8a6dd01ba6ba6,0x9edd31e2ee2a80c0,0x6035d80d760301cc,0xfe10180cf6033d80,0xc07880c069301b8f,0x14d80ca72f79dfa0,0xfdf677e739dfc79e,0x6def39dfdac53498,0xc120061904a54522,0x9148a698ef8a4000,0x524a000640148306,0xf0190c864521914a,0x5458eb8005280082,0xa94d529aa8357d2,0x1faaacd58db2d560,0x904865d498018254,0x21d0e80190e8a400,0xe9280019148005a0,0x1d41d0c8a4321d,0x4a874041084a7094,0xc86838797094e159,0xc31b65dac52290c8,0xa748c32006190cba,0x930e8651a190c80c,0x800324a000002200,0x1940041037d34a6,0x694e1419be9ab336,0x36cb55b2c80dd759,0x61ba7b6586eb26b2,0xeb2ea4d974f6c98d,0xd6456cbacba7b01c,0x73dd01a4e101baea,0x4cd25baea4dd499a,0x9b7526680cd6db9d,0x3a0fde59ad666b8e,0x39ae36cb55aaac26,0x9aa9aae3a98f14da,0xa63c5535535519ab,0x8a6d531c2a9b092c,0x6613c5370c6fcd34,0x666e29b34f78a8d7,0x7892cd49cadb72d7,0x41fbcb95ace56f3a,0x13dcfe56cb048241,0x21cfe1904a545229,0xa43a190c8a452ca5,0x4520064000c19c06,0x4321900ba658e191,0x4a5458db80052800,0x820a94d529aa8357,0xdf7d5566ac6d96ab]:=by decide +kernel
theorem a26:Q 208 [0x4b2cb2cb2f2696f,0x53196d37298e5965,0x9467a8cf52da6e53,0x1cb2f30b93cb613d,0xd96e072aee194676,0x394b69b94f633519,0x6d370c87e69f2f79,0x6bde3e69fcb9a79c,0xc85ef3a13dcfe69e,0xcb0482412090c873,0xfa94120924124824,0x1201619528240048,0x2425c0241209049,0x26300b0ca95485c0,0x1c8e8008212fb29,0x4e541cbecbeca732,0x7bcd96ab2493192,0x4bacb9de52492495,0xd920b2611f087249,0x3d9249320f05b32c,0x81c92416eb8fe575,0xd26524d74a65329a,0xca7697f7d2a79cc,0x80f63f65d3dc9249,0x31927b2576492482,0xdd94924c6498c924,0x924164a2c924f64a,0xec17eb01b89e5819,0x2bb24f6482c06e1f,0x94060326526101e2,0xf17f3879bbe2fdc5,0xfb8b398ffde6cbb5,0xb2c80dd74f6cb0dd,0x65d61b26b2eb2e9e,0xd931bacbac8ad975,0x7603713bacba0370,0xba4d83f080dd49ba,0xbb3496ea4dd49ba6,0xba680cd6db9d3a0f,0xdf4d71ff35accd71,0xb65cb7c000b05801,0xd2500002c02c0000,0x2c12280000180582,0x416e340060160162,0x90e80f860174dec1,0x20b8fbae400c000b,0x4a0800d4a007cb6,0xf941f3ef3ef27321,0xbcf9f5976b00b00b,0xb00b0e875721d0,0xb00160b00324a00,0x582450000e8,0x582416e5740000b,0x4a083aa50ef3ef3,0x5c7e507cfbc9ce17,0x9f3eb2e5be4924c7,0xdc93d92e325cae49,0x20b7657493192632,0x4f6498c92416ec1f,0xda649ec95d80d260,0x371cb0301aec9499,0x3bb01a4c06e394d6,0x37180c07093080d,0xc653c5ffa837dfaf,0xbf5f6737dbcd96ab]:=by decide +kernel
theorem a27:Q 216 [0x39,0x31f263e7991fc85d,0x5e758dbeb2ffe798,0xc398e66fc98e4deb,0xb9339ed53df263d5,0x2725fe1abcabcebc,0xeb0e785fc2df955e,0x2ef0775bb1ff54e7,0xa47d0ffaaba9fdca,0x72f792bc93fd41fb,0xcb2ab9cc8bef365d,0xaf5cdea13c71d467,0x2319ea6319a6f531,0xe3ae3a8cf519ea63,0x19f6f531e21375ba,0xbd8ee33098cd3613,0x5da8c2633c4669bc,0x4f633518cd36a392,0x3d09db72d7bc7fbe,0xd09ce644f79d09d9,0x7427f41248249000,0x75000120924c6090,0x48578048249a582,0x493d824931824124,0x9ec02c3aa5523f00,0x737a09bf0482402,0xc48dd4a390104256,0xdca8397d97d97d94,0xe644779b2d572377,0x4071f77586037526,0x37407c376175a66,0x374c6037406e80dd,0xd1c29da6035d80dc,0x6e39b380d26035dc,0x3db01b8c060301a4,0xc06e38406e30180d,0x27080e101b8ca6db,0xf506fbae7befd7da,0xcdf643f65aaf9740,0x66374c6037406e80,0xddd616ef26374c6a,0xba037406eebc80d7,0x6037180cf6033180,0xd26037180c060301,0xb99c270b0180c070,0x80e101b2e5ef3cf4,0x1cf3eb9f93e5cf3c,0xe643779cf3d56092,0x4c6090486400d4a0,0x904824124c8bc120,0x9240010009048024,0x27c0241209048058,0x654a0900001a0020,0x84beca5397d97d97,0xd94e64379b2d5619,0xc87432197586a10,0xe87407590006402c,0x1280000001609b40,0x3aeb0c02c12eb9,0x5d00e800b04a083a,0xa50ec3ec35c721a0,0xe1f6139c2f38644e,0xcb96f824121d04ec,0x432006190e86432e,0xb0d1a190c80cd200,0x800000880006500,0x1040df4df4d29c28,0x337d34e66c6d96ab]:=by decide +kernel
theorem a28:R 224 6 (p [0x9049322f,0x492090480032802,0x4120904805876fa9,0x4120900900486f80,0x492bb04824995780,0x58654aa51e000ed7,0x413be02084a5397d,0x9507294e5f653991,0xdde6cb55926324f6,0x4924d2c924905b32,0x92498c931927b24f,0x60bf5b3c3960649e,0xc95d924920b25164,0x92482dde1caef0dd,0x26524d74a6539c3f,0xb38741ce1fd9c39c,0xe74ef365aac9249c,0x1e0c92641e0b05c6,0xbe5249c192493492,0x5b2492416496e1ae,0x492632655e0b9638,0x2e54f2cc5e594382,0xdd9ec9f953afca03,0xe62edb98b9ce62e8,0x398bfbefa46f79e4,0x5d560914d31df14d,0x203200a452802412,0x90edf0c8252a100,0xe00640a4030cf019,0xc86402e99538a59,0x61a54593f8003b1e,0x964ba002081ffd56,0xdab29f5506afbefa,0xaacd59ebb2d57498,0xe961d34bacb34b3b,0xba55a6931d263657,0x6cf0d949d27b57b6,0xcf0d9a59a5961d35,0x3a59a597787a3647,0x9aeb2caacaaef0ca,0x6db95bca5e56e839,0xd3fb2b759cade7ae,0xcb55a2512b9e5290,0x3a5058d3ce52e493,0x1a25128944a26322,0xa01d24aa8a73ac31,0xd2554a3d2aa5e650,0xf35164ff39d65fe9,0x475fb21e2054501d,0x65efac9df541ebef,0xbcbd4e646779eb6b])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d2 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (A (s a21) (s a22)) (A (s a23) (s a24))) (A (A (s a25) (s a26)) (A (s a27) (s a28))))))
end Cp11u2d2
namespace Cp11u2d1
def R:=k9 B p11u2d1 p11u2d2 230 10
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p11u2d1 i n:=d4 Cp11u2d2.safe ok
theorem a0:Q 0 [0xd3e078b81e2,0xe0634719f9f3e067,0xcf463c0cf6f8b403,0xa01e06b974039d5d,0x9e7cf463a01d05f,0x8bc5ecdf6337c9aa,0xdcffefbc59d5f167,0xcf3d7e2cf1e7577d,0x9f3cf5efb1979ffc,0x64e533bb94cfeecd,0xfe5b37ce604779b2,0xed6cdf298c7c62e3,0xf183b8cf1efb17f,0x8bdc5de6bf98b9c5,0xbe2d7167a0bd43e7,0xb77d8b1c57e2b750,0xffcc55e2a714ffcc,0xf1ff33ebfccfbff3,0xbbfcfe7f3f98a5f,0x26ab73fffcfe6fb7,0xdbefe6cb65fa83f7,0xdf7d07f9cc07ef36,0x5aac51e93f98a1dc,0x6933f3b8d26e346f,0xa4c4fe6b49a87d1f,0xee313ba4dc68ff71,0xa37d1fe82f137a3f,0xdc7c371fccfbee34,0x6ffcc4ce7df12fbe,0xfe6e33eb9f7cd7fb,0x719afe66b3d79fbc,0x4ae536dfa83f796a,0x2759a89c04ea2712,0x7b2d562475dd2d77,0x4b3c7aecf1f4b5db,0x8d278b5dd2d06e83,0x750baecf6e8375da,0x7d06e23f41bd2cf,0xaf4b3ebd2e97ebf9,0x9f7cfbe237c5fccd,0x7fba59f5dc67d73e,0xf9ae966bf994db7e,0xa05d67feacfc45eb,0x3f39a89de6cb3af8,0x89c979310f9ac966,0xb25cac972b3d792c,0xf6e82739b9ac966b,0x39b9d5ce6f2b3d79,0xcdd05e6bb99adf7f,0xb3abbee567af7d88,0x5ff620f359ae566b,0x959ebcd678f3f7fe,0xff6cb6da25d07ef2,0xd90eb3643bcdf2ea,0xb643b2c40e1fff98,0x7dc3de7bf0f3877d,0xc61d73f7873c38e1,0xbf0dbfcc35e1a750,0xf867d42ea1f4179f,0xbc32e18f0c385ffe,0x7f3f99f5fe6177f9,0xfcc2de1670afbefe,0x7f33ef855c29ff33,0xebfcfe67ef3f79fb,0xff7fb29b6fd41fbe,0x83dce614709f805e,0x36cbb584dcf5eb3f,0x979ffce67af887a,0x89c24e9df3d7a77d,0x7be7af29b4bd6be7,0xff08f9ebe23ee075,0xaf845d6be9df5ef9,0xebdd0e7ff5efacfd,0x66e0f087841d9be0,0xff66f94d18f12751,0x3acd67e734efc4dc,0xffebdf64383dd9be,0xef513fa9df5efaa,0xde25e0e706f835c1,0x9e0c7fda89de60bf,0x8d82dc15e0a7f7f6,0x5304f825c11ef8f5,0x13bcc10eaaf03f81,0xdc0dfebe3db5ea27,0x757a89de606702f8,0x15c09e04701f80dc,0xa602f29babfd5138,0x9d44ef3643a89d9,0xfea89c03ec87798,0x5e3600ff544e007]:=by decide +kernel
theorem a1:Q 8 [0x17bbd,0xa07cb6f63bdeed27,0xbb613decf6e77fbd,0xd8d03f63bda3fd05,0xec273aba3fec681f,0x5fbfccfbfbb46fa0,0x7cb5ec272d3ae5fe,0x6e340feed1bf633c,0x79aec66b3f79dfcf,0x5e83ffd94db6e074,0x1fbeb81d66a2779b,0x81fd65aacc659f31,0x9edcc66341b965cf,0x66347f963d09e587,0x41b9f5cc682f3da0,0xbcf1e57f319edd09,0xe57731a0bd06e633,0xd98d1fe82f613a13,0xcc67b41ba07c7ee3,0x774038abd1fe8374,0xd9ece6e1970c794d,0xb6b5f44bad7cfefe,0xfab5f39821d55ecb,0x5595bcacfdb2af95,0x5d07fdb2a7951cea,0xe53f3ab94dca5e7b,0x741fa13d07e84f3a,0xba13d09e82f263a0,0xfc96e49f1f78dbce,0xae2a73aba31ca4e5,0x1f28b943c4de23f3,0xaba0fceae7af41f9,0xe3ceae1873ab9ebc,0xa0e4ff27b93bca6d,0xbf502fefa1173981,0xfde6cb55fbe98c9c,0xe633db98cc683726,0xf9ecc68ff26ba13c,0x99e8373eb98cf6e7,0xb3c798cf6e8ff3ef,0x98d05e837319ecc6,0x8ff31a13d05e4c74,0x1ba0dd03e3e71b3a,0x13c53e8ff41ba01c,0xe6e7370bf94ceeeb,0x5f44bad7d07ef2d6,0xbe7303bbcd976b25,0xfaee96a375d9e3e9,0x6bba5aef87bbc5ae,0xd06e82f5d9ede968,0x37a5aed03e83725b,0xa0df867dfa59f5f2,0x6947a59f5e96a375,0x1bfafe6acfc5fcf8,0x74bc5d2ee7f329b6,0xfd3fbacffd59ffab,0x3f59babde6cbb592,0xbec7ebb1faec6e34,0x9e8d1bf63253ecec,0x7eb40fa07ec6bf74,0xfe8d1be81f41792,0x7d03febf5fccfbe7,0xdfd9fcdc7ebd1a37,0xfd67d735facd7f3d,0x99ebfe649729b6ca,0x683707f2dc1e7351,0x3bcdc1e5365dac91,0xe48723f91dc8de46,0x7f9917c8ae44f223,0xb8fe643f21b90bc8,0x4e82f20fa0bfe641,0x7207901c7fea1ff9,0x8fdc7de3e7f99f7f,0xe67d71ef8f5fe617,0x7f99f7fe6acff99f,0x7cfbefb19bfcc52f,0xf3f99f7df7f37dfc,0xc2de536dfa83f7df,0x7d0879cc0ce05f65,0xaac79e3c71df8edc,0x75e7e73ef8e9c73e,0x3971c78e1c6fedff,0x3ef8ddc6de3673ef,0xab3c6be3573ef9f7,0xc46ffb3effec2ce1,0x5f0dc4c36830d86c,0x20eb302b813e675b]:=by decide +kernel
theorem a2:Q 16 [0xf6,0x7ba5aecf67b74c3d,0x8d27033daecf6bb3,0xdaecf1e7b3dbd8cf,0x683f3daee96bb3c7,0xd2cd4feb2238ebf1,0x62ef71d2e06bbb1a,0x37dc669f819ebd76,0x78f3587bcffedb69,0x7a0fdf4ffe733fff,0xa0c779b2d577bbd9,0xa5cd1f63bda4cfce,0x8df3bfa4ec77bb1d,0xef768ffddb09ef68,0x2f2a7a3fdc7c371f,0xccfbfbb46ffccd0e,0x7df33f8d1fe6e371,0xeed1bf633c79aec6,0x6b3f7873cefe7af3,0xf799dfd6dfa83f7d,0x5139cd44ef3513fa,0xcb3af99bd05ec33d,0xb999cfae65f233a4,0xccaec33c792cc9ec,0x30eb991cc7ec331b,0x98bd26c3499f9d1b,0xe4b61981cbbe9361,0xa4cb1e54726ba4f7,0x69321f8e9c67e2e7,0x49a4c969325871ca,0x6532994fd41fbe84,0x9d660bf8db2d569b,0x4de2e07034d9dfc9,0x79b3db9ebf169b81,0xa6cefe84f3aba13c,0xe7e5374da0bf178b,0xd990dc73e7cf16f9,0xcfd18f8b3139af16,0x8a7819cfcf5f033c,0x79ebdd2f2b0df9cf,0xcf5e6b30fa77db7e,0xa0fdf53be7305bbc,0xd96bbf4effa633db,0x985cc1e633dbaecf,0xae7b3c79ecf1e633,0xdba4cfbec30eb98c,0xc6bb3d9ecc69361e,0x6cf6e7af5d975cf6,0x63bd961ca7e4cf3d,0xaeec642f1cbc0c5a,0xe935da6cf64b0db9,0xebca67af29fa83f7,0xd3d79cc15ef365aa,0xcf67ba5aed76a173,0xd9edd767bb1981f1,0x6bb41ba0bd42ebb3,0xdd8d06e83f41baee,0x97ebf9905f16fb5d,0x9e3cf6a37b1a37d1,0xfe5ff81a31ce6e5f,0x750fd2e06bb413fc,0xca6db6979fdd67fe,0xb4bfd6979cc13ef3,0x65aacc65ef319edc,0xc66341b979cf663b,0xd977d365d73d9e3c,0xc67b740f9f7cc682,0xf427973cc67b741b,0xa0bd42e7b31a07cc,0x684f31a0dd06e81f,0x207901d00e2c715f,0xa3fd06e8073d9cdc,0x35e5329ad7fd5afa,0xfdf56be7304bbcd,0x96ab3d9e3cf74b5d,0xaecf6bb3c79ecf6f,0x6349c0cf6bb3d9ec,0xf6e987b19ed07e7b,0x5dd2d7678fa5971d,0x3e3ff1bfa01c56e,0xe313ba0de06bb50b,0xd8d1be8372dfc0cf,0x5e6bfd9ac34e7ff6,0xdb4bcfefefa7ff08,0xf9fffd047bcd96ab]:=by decide +kernel
theorem a3:R 24 4 (p [0x3,0x19edcf6e6ef35b9a,0xbcf663bd991cc7e9,0xb319ecc67b3c798e,0xf6632b7959cc67b5,0xb9cbce4e7b3c798,0xce3e7b787fded84e,0x717387a6ca6e7073,0x7f9ec97e4af2478f,0x3c69e31f147891d3,0x67b113881ca6dbf5,0x7efbefa13739839,0xde6cb55aecfae633,0xdb9ecf1e633dbdec,0xfbe633dbe6cdee63,0x3db98cf6e7b75d9e,0xcf663bdb0d36633d,0x98cf663bd98fb663,0x3daeec64871e3c0c,0x62e935da6cf64b0f,0xf9ebca67af29a31f,0xdf7d3d79cc1bef36,0x5aacddebb5d9e3cf,0x1f4b5d9a5cc6f8b5,0xdd2d06f4b50ba0dd,0x5f4b5da07d06e55,0xf41bd2e97ebf9917,0xf16fb17fd2cf1f4b,0x51bfad1bff3373e2,0xd18efb36ffce978b,0xa5e4fe6536dfa835,0x9ffab3ff567e7306,0xbbcd976b36ba0bcf,0x67b75d9e3cf678f3,0x679f7cd8e467819a,0xfcf678f35b9abcf6,0xbb3c79e3d767b347,0x98be067b5d979d76,0x7b2db965caae4df5,0xdaeec6457227c0c5,0xee2875dc0d7621f0,0xfbfbe94ca7ea0fdf,0x425e73067bcd96ab])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d1 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp11u2d1
namespace Cp11u2d0
def R:=k9 B p11u2d0 p11u2d1 28 9
abbrev Q i w:=R i 8 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g9 p11u2d0 i n:=d4 Cp11u2d1.safe ok
theorem a0:R 0 1 (p [0x1be1ae1,0x9e18e17f08e16e15,0xe14e13e12e11e10f,0x58e0fe0ee0de0cf2,0x5e0be0ae09e08e07,0xe06e05e04eb1f25e,0x3e02e536dfa83f7,0xd00f39803bcd96ab])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d0 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp11u2d0
theorem close11u2:¬c2 full b4 (b7.s0 11 2):=Cp11u2d0.safe 0 _ (by decide +kernel)
end w2
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14:Circuit:=⟨[⟨.or,[1,3]⟩,⟨.and,[4,5]⟩,⟨.or,[2,7]⟩,⟨.or,[5,6]⟩,⟨.or,[0,7]⟩,⟨.not,[1]⟩,⟨.and,[6,10]⟩,⟨.and,[0,4]⟩,⟨.not,[12]⟩,⟨.or,[8,11]⟩,⟨.and,[9,15]⟩,⟨.and,[14,16]⟩,⟨.and,[8,13]⟩,⟨.or,[17,18]⟩],19⟩
theorem upper14:HasCircuitSize 6 (fun x:Fin 6->Bool=>(12302516365513740608 : ℕ).testBit (tableIndex x)) 14 :=
 ⟨witness14,by simp [witness14,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_127870__k14
open PEqualNP.Outside.V_meta_127870__k14 in
theorem PEqualNP.Outside.V_meta_127870__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302516365513740608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302516365513740608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
  refine ⟨upper14, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := jm.b7.kd ok
  by_contra! short
  by_cases h10 : b ≤ 10
  · apply w2.close10u3
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 3; omega,run⟩
  ·
    apply w2.close11u2
    exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩

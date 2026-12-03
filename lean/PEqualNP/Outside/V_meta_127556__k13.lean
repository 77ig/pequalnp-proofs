import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127556__k13
namespace jr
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
theorem gk (d a b:Nat) (conj:Bool):g5 d (b5 d conj a b):=by
 cases conj <;> simp [g5,b5,Nat.and_assoc,Nat.and_self]
theorem gx (d a:Nat):g5 d (b6 d a):=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [g5,b6,Nat.testBit_and,Nat.testBit_xor]
 cases d.testBit i <;> cases a.testBit i <;> decide
theorem cd {d a:Nat} (nc:c6 d (b6 d a)):c6 d a:=by
 constructor
 · intro e
   apply nc.2;simp [e,b6]
 · intro e
   apply nc.1;simp [e,b6]
theorem gp (d a:Nat):(d|||a)&&&d=d:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or]
 cases d.testBit i <;> simp
theorem ct {d a b:Nat} (cmp:Bool) (ha:g5 d a) (hb:g5 d b):c6 d (b5 d cmp a b)->a=0\/a=d\/b=0\/b=d\/a=b->b5 d cmp a b=a\/b5 d cmp a b=b:=by
 unfold g5 at ha hb;intro nc h
 rcases h with h | h | h | h | h
 · subst a
   cases cmp
   · exact Or.inr (by simpa [b5] using hb)
   · exact (nc.1 (by simp [b5])).elim
 · subst a
   cases cmp
   · exact (nc.2 (by simp [b5,gp])).elim
   · exact Or.inr (by rw [b5,if_pos rfl,Nat.and_comm d b,hb,hb])
 · subst b
   cases cmp
   · exact Or.inl (by simpa [b5] using ha)
   · exact (nc.1 (by simp [b5])).elim
 · subst b
   cases cmp
   · exact (nc.2 (by simp [b5,Nat.or_comm a d,gp])).elim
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
 | unary a=>exact gx _ _
 | binary conj a b=>exact gk _ _ _ _
theorem gn {S:Finset Nat} {a z:Nat} (hz:z∈S) (ha:a≠z):b3 ((S.erase z).erase a) (decide (a∈S)) a=S.erase z:=by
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
    rename_i a;have nna:=cd useful;have ma:=r.old nna
    have az:a≠b6 d a:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp ma)
    let R:=(S.erase (b6 d a)).erase a;refine ⟨s+1,insert a R,le_rfl,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hi
      · exact ma
      · exact prev x (Finset.mem_of_mem_erase hi)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hi
      · exact nna
      · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    · refine Run.unary a (decide (a∈S)) (by simp [R]) (by simp [R,Ne.symm az]) useful ?_
      rw [show b3 R (decide (a∈S)) a=S.erase (b6 d a) from gn active az,
       Finset.insert_erase active]
      exact run
   | binary cmp ra rb =>
    rename_i a b;have va:=ra.valid all;have vb:=rb.valid all
    have clean:¬ (a=0\/a=d\/b=0\/b=d\/a=b):=by
     intro hs
     rcases ct cmp va vb useful hs with eq | eq
     · have na:c6 d a:=eq▸useful
       exact old (eq.symm▸ra.old na)
     · have nb:c6 d b:=eq▸useful
       exact old (eq.symm▸rb.old nb)
    push Not at clean
    have ma:=ra.old ⟨clean.1,clean.2.1⟩;have mb:=rb.old ⟨clean.2.2.1,clean.2.2.2.1⟩;let r:=b5 d cmp a b
    have an:a≠r:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp ma)
    have bn:b≠r:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp mb)
    let R:=((S.erase r).erase a).erase b;refine ⟨s+1,insert a (insert b R),le_rfl,?_,?_,?_⟩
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
      rw [restoreB,gn active an,Finset.insert_erase active];exact run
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
  apply ih;intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · have h:=agree a (Finset.mem_insert_self _ _)
    simp only [b6,Nat.testBit_xor,Nat.testBit_and,pd,h]
  · apply agree
    cases keep
    · exact Finset.mem_insert_of_mem hz
    · exact hz
 | binary a b conj ka kb ab an bn fresh good c9 ih =>
  apply ih;intro z hz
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
theorem h6 (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (i:Nat):Read d bank (w.getD i 0):=by
 by_cases hi:i < w.length
 · rw [List.getD_eq_getElem _ _ hi]
   exact .mem (inBank _ (List.getElem_mem _))
 · rw [List.getD_eq_default _ _ (by omega)]
   exact .zero
theorem cr (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (g:Gate):Step d bank (d6 d w g):=by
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
def l7 (d:Nat) (gs:List Gate) (w:List Nat):List Nat :=
 gs.foldl (fun l g=>l++[d6 d l g]) w
theorem x0 (d:Nat) (raw:List Nat) (gs:List Gate):∀ {p:Nat} {w bank:List Nat},f5 d raw p bank->(∀ x∈w,x∈bank)->∃ finished,f5 d raw (p+gs.length) finished/\(∀ x∈l7 d gs w,x∈finished):=by
 induction gs with
 | nil=>intro p w bank prev supply; exact ⟨bank,by simpa using prev,supply⟩
 | cons g gs ih =>
  intro p w bank prev supply;let out:=d6 d w g;have step:f5 d raw (p+1) (out :: bank) := .step prev (cr d supply g)
  have kept:∀ x∈w++[out],x∈out :: bank:=by
   intro x hx
   rcases List.mem_append.mp hx with hm | h
   · exact List.mem_cons_of_mem _ (supply _ hm)
   · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
  obtain ⟨fin,ready,values⟩:=ih step kept;refine ⟨fin,?_,values⟩
  rw [show p+(g :: gs).length=p+1 + gs.length from by simp; omega]
  exact ready
theorem p7 (w:Option Nat) (k:Nat):(w.getD 0).testBit k=(w.map (·.testBit k)).getD false:=by
 cases w <;> simp
theorem dw (d:Nat) (g:Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (hop:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) (len:g.inputs.length<=2):(d6 d w g).testBit i=g.op.eval (g.inputs.map fun j=>(w.map (·.testBit i)).getD j false):=by
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 rcases hop with op | op | op
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d6,op,h,GateOp.eval,hi]
   · simp [d6,op,h,GateOp.eval,p7]
   · simp [d6,b5,op,h,GateOp.eval,Nat.testBit_and,hi,p7]
   · simp [h] at len
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d6,op,h,GateOp.eval]
   · simp [d6,op,h,GateOp.eval,p7]
   · simp [d6,b5,op,h,GateOp.eval,Nat.testBit_and,Nat.testBit_or,hi,p7]
   · simp [h] at len
 · cases h:g.inputs with
   | nil=>simp [d6,op,h,GateOp.eval,b6,List.getD_eq_default,hi]
   | cons a rest=>simp [d6,op,h,GateOp.eval,b6,Nat.testBit_xor,Nat.testBit_and,hi,p7]
theorem cb (d:Nat) (gs:List Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (fan:∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2):(l7 d gs w).map (·.testBit i)=(⟨gs,0⟩:Circuit).wires (w.map (·.testBit i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih =>
  have good:=fan g List.mem_cons_self
  change (l7 d gs (w++[d6 d w g])).map (·.testBit i) =
   (⟨gs,0⟩:Circuit).wires _
  rw [ih _ (fun t ht=>fan t (List.mem_cons_of_mem _ ht))]
  simp [dw _ _ _ _ hi good.1 good.2]
end b0
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem z2 {C:Circuit} (fan:FanInTwo C) {d out k:Nat} {raw:List Nat} {q7:Fin k->List Bool} (domain:∀ i,d.testBit i=true↔i < k) (rawValid:∀ v∈raw,g5 d v) (rawBits:∀ i,raw.map (·.testBit i.val)=q7 i) (b4:∀ i,C.eval (q7 i)=out.testBit i.val) (masked:g5 d out) (nontrivial:c6 d out):∃ p S,p<=C.size/\(∀ x∈S,x∈raw)/\Run d out p S:=by
 obtain ⟨bank,arrived,supplies⟩:=x0 d raw C.gates f5.raw (fun _ h=>h)
 let root:=(l7 d C.gates raw).getD C.output 0
 have target_eq:root=out:=by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases hi:i < k
  · have step:=cb d C.gates raw i ((domain i).mpr hi) fan
    have output:=congrArg (fun ws:List Bool=>ws.getD C.output false) step
    rw [rawBits ⟨i,hi⟩] at output
    have bits:((l7 d C.gates raw).map (·.testBit i)).getD C.output false=root.testBit i:=by
     simp [root,p7]
    rw [bits] at output;exact output.trans (b4 ⟨i,hi⟩)
  · have off:d.testBit i=false:=by
     cases e:d.testBit i
     · rfl
     · exact (hi ((domain i).mp e)).elim
    have root_masked:g5 d root:=by
     by_cases rvalid:C.output < (l7 d C.gates raw).length
     · apply arrived.valid rawValid
       apply supplies;dsimp [root];rw [List.getD_eq_getElem _ _ rvalid];exact List.getElem_mem _
     · have zero:root=0:=List.getD_eq_default _ _ (by omega)
       simp [g5,zero]
    have both (a:Nat) (m:g5 d a):a.testBit i=false:=by
     have h:=congrArg (fun a=>a.testBit i) m
     simpa [Nat.testBit_and,off] using h.symm
    exact (both _ root_masked).trans (both _ masked).symm
 have root_member:root∈bank:=by
  by_cases rvalid:C.output < (l7 d C.gates raw).length
  · apply supplies
    dsimp [root];rw [List.getD_eq_getElem _ _ rvalid];exact List.getElem_mem _
  · have zero:root=0:=List.getD_eq_default _ _ (by omega)
    exact (nontrivial.1 (target_eq.symm.trans zero)).elim
 have active:∀ x∈({out}:Finset Nat),x∈bank:=by
  intro x hx;rw [Finset.mem_singleton.mp hx,← target_eq];exact root_member
 have nc:∀ x∈({out}:Finset Nat),c6 d x:=by
  intro x hx;exact (Finset.mem_singleton.mp hx).symm▸nontrivial
 obtain ⟨p,S,cost,atRoot,run⟩:=arrived.reduce rawValid active nc Run.done
 exact ⟨p,S,by simpa [Circuit.size] using cost,atRoot,run⟩
end b0
namespace g8.f6
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f7 (d out:Nat) (src:Finset Nat) (wire row:Nat):Prop :=
 d.testBit row=true/\∃ q,d.testBit q=true/\out.testBit row≠out.testBit q /\
  ∀ t∈src,t≠wire->t.testBit row=t.testBit q
def j8 (d out:Nat) (src:Finset Nat) (i j:Nat):Prop :=
 i≠j/\∃ x y,f7 d out src i x/\f7 d out src j x /\
  f7 d out src i y/\f7 d out src j y /\
  (i.testBit x≠i.testBit y\/j.testBit x≠j.testBit y)
def m1 (rel:Nat->Nat->Prop) (src:Finset Nat) (k:Nat):Prop :=
 ∃ c:Nat->Nat,(∀ t∈src,c t < k)/\∀ i∈src,∀ j∈src,rel i j->c i≠c j
theorem j1 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {S k} (h:m1 R S k) (a:Nat):m1 R (insert a S) (k+1):=by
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
theorem m2 {R Q:Nat->Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (h:m1 Q B k):m1 R A k:=by
 obtain ⟨c,lt,diff⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
theorem jz {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ;apply sep;apply run.agree r q (dr.trans dq.symm);intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
def bop (c a b:Bool):=if c then a&&b else a||b
theorem d4 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
theorem f1 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v6 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem s1 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j6 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t6 (a:Nat) (tail:Finset Nat):=insert a tail
def x5 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def h3 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q5 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem j0 {d a b c ka kb tail v}:v∈q5 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q5,Finset.mem_insert,j6,or_assoc]
theorem k0 {d a keep tail v}:v∈x5 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x5,Finset.mem_insert,j6]
theorem r7 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j8 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j8 d out S i j):j8 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l5 (d a i:Nat):=if i=a then b6 d a else i
theorem n5 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t6 a tail) i row):f7 d out (x5 d a keep tail) (l5 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases k0.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l5,hit])).elim
   · have base:=same a (by simp [t6]) (Ne.symm hit)
     simp [f1 dr,f1 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l5,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x6 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t6 a tail) (pal:m1 (j8 d out (x5 d a keep tail)) (x5 d a keep tail) k):m1 (j8 d out (t6 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j6.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t6 a tail:=by
  rcases j6.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m2 (l5 d a) _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l5,hit,x5]
   · have it:i∈tail:=(j6.mp hi).resolve_right (fun h=>hit h.2)
     exact k0.mpr (by simp [l5,hit,it])
 · intro i hi j hj edge
   apply r7 (K:=K) (l5 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l5,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l5,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l5,ua,va] using ne
   · intro u hu p sp
     exact n5 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l5,f1 sp.1,f1 sq.1] using diff
     · simpa [l5,hit] using diff
def h7 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def s0 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem l0 {a b ka kb tail i}:i∈s0 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [s0,j6,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q5 d a b c ka kb tail)) (h:f7 d out (h3 a b tail) i row):f7 d out (q5 d a b c ka kb tail) (h7 d a b c i) row/\(h7 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q5 d a b c ka kb tail,z≠h7 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases j0.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [h7,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [h3]) ai
      have eb:=same b (by simp [h3]) bi
      simp [d4 c dr,d4 c dq,ea,eb]
  · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
    intro eq;subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [h7,inside])
  · subst z
    apply same b (by simp [h3])
    intro bi;have drop:=goneB bi.symm;simp [keep] at drop
  · subst z
    apply same a (by simp [h3])
    intro ai;have drop:=goneA ai.symm;simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jz c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [h3]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h7,d4 c dr,d4 c dq,←eb] using change
   have fact:=v6 c _ _ _ g
   exact ⟨by simpa [h7,d4 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [h3]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h7,d4 c dr,d4 c dq,←ea] using change
     have fact:=s1 c _ _ _ g
     exact ⟨by simpa [h7,d4 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h7,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem w0 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉h3 a b tail) (c9:Run d out s (q5 d a b c ka kb tail)) (pal:m1 (j8 d out (q5 d a b c ka kb tail)) (q5 d a b c ka kb tail) k):m1 (j8 d out (h3 a b tail)) (s0 a b ka kb tail) k:=by
 let K:=s0 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈h3 a b tail:=by
  rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [h3,eb]
  · simp [h3,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases l0.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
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
 apply m2 (h7 d a b c) _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [h7,inside,q5]
   · have ti:i∈tail:=by
      rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact j0.mpr (by simp [h7,inside,ti])
 · intro i hi j hj edge
   apply r7 (K:=K) (h7 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm;have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [h7,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [h7,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [h7,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1;have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1;simpa [ep,eq] using neq
inductive l4 (d out:Nat):Nat->Finset Nat->Prop
 | done:l4 d out 0 {out}
 | unary {b tail} (a:Nat) (keep:Bool) (an:a∉tail)
  (fresh:b6 d a∉insert a tail) (useful:c6 d (b6 d a))
  (c9:l4 d out b (insert (b6 d a) (b3 tail keep a))) :
  l4 d out b (insert a tail)
 | binary {n tail} (a b:Nat) (c ka kb:Bool) (ab:a≠b) (an:a∉tail) (bn:b∉tail)
  (fresh:b5 d c a b∉insert a (insert b tail)) (useful:c6 d (b5 d c a b))
  (c9:l4 d out n (insert (b5 d c a b) (b3 (b3 tail kb b) ka a))) :
  l4 d out (n+1) (insert a (insert b tail))
theorem l4.oldRun {d out n S} (h:l4 d out n S):∃ s,Run d out s S:=by
 induction h with
 | done=>exact ⟨0,.done⟩
 | unary a keep an fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.unary a keep an fresh u run⟩
 | binary a b c ka kb ab an bn fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem n6 (d out:Nat) (S:Finset Nat):∀ i,¬j8 d out S i i :=
 fun _ h=>h.1 rfl
theorem l4.color {d out b S} (h:l4 d out b S):∃ k,m1 (j8 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_⟩,by simp⟩
  intro i hi j hj e;have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm;exact (e.1 eq).elim
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih;have hcore:=x6 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t6,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) hcore a
      simpa [t6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih;obtain ⟨s,run⟩:=c9.oldRun;have hcore:=w0 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [h3,s0,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) hcore b
      simpa [h3,s0,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) hcore a
      simpa [h3,s0,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) (j1 (n6 _ _ _) hcore b) a
      simpa [h3,s0,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end g8.f6
namespace c3
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open g8.f6
inductive j2 (d out:Nat):Nat->Nat->Finset Nat->Prop
 | done:j2 d out 0 0 {out}
 | unary {s u:Nat} {tail:Finset Nat} (a:Nat) (keep:Bool)
  (notTail:a∉tail) (fresh:b6 d a∉insert a tail)
  (useful:c6 d (b6 d a))
  (c9:j2 d out s u (insert (b6 d a) (b3 tail keep a))) :
  j2 d out s (u+1) (insert a tail)
 | binary {s u:Nat} {tail:Finset Nat} (a b:Nat) (conj ka kb:Bool)
  (distinct:a≠b) (aNew:a∉tail) (bNew:b∉tail)
  (fresh:b5 d conj a b∉insert a (insert b tail))
  (useful:c6 d (b5 d conj a b))
  (c9:j2 d out s u (insert (b5 d conj a b) (b3 (b3 tail kb b) ka a))) :
  j2 d out (s+1) u (insert a (insert b tail))
theorem j2.binRun {d out b u:Nat} {S:Finset Nat} (r:j2 d out b u S):l4 d out b S:=by
 induction r with
 | done=>exact .done
 | unary a k na fresh useful _ ih=>exact .unary a k na fresh useful ih
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  exact .binary a b op ka kb ne na nb fresh useful ih
theorem jl {d out s:Nat} {S:Finset Nat} (r:Run d out s S):∃ b u,b+u=s/\j2 d out b u S:=by
 induction r with
 | done=>exact ⟨0,0,rfl,.done⟩
 | unary a k na fresh useful _ ih =>
  obtain ⟨b,u,p0,run⟩:=ih
  exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  obtain ⟨bb,u,p0,run⟩:=ih
  exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem gr {d out s:Nat} {raw:List Nat} {S:Finset Nat} (r:Run d out s S) (sub:∀ w∈S,w∈raw) (essential:∀ x∈raw,∃ i j,d.testBit i=d.testBit j/\out.testBit i≠out.testBit j/\∀ w∈raw,w≠x->w.testBit i=w.testBit j):S=raw.toFinset:=by
 ext x;simp only [List.mem_toFinset]
 refine ⟨sub x,fun xraw => ?_⟩
 by_contra missing
 obtain ⟨i,j,dom,diff,other⟩:=essential x xraw
 exact diff (r.agree i j dom (fun w hw=>other w (sub w hw) (fun eq=>missing (eq▸hw))))
def b2:List Nat->Bool
 | []=>true
 | [_]=>true
 | a :: b :: rest=>Nat.blt a b&&b2 (b :: rest)
theorem y4 {a b:Nat} (h:Nat.blt a b=true):a < b:=Nat.le_of_ble_eq_true h
theorem kh {a b:Nat} (h:Nat.ble a b=true):a<=b:=Nat.le_of_ble_eq_true h
theorem v3 {l:List Nat} (h:(!l.isEmpty)=true):l≠[]:=by
 cases l <;> simp at h ⊢
theorem d7 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):∀ x∈l,a < x:=by
 induction l generalizing a with
 | nil=>intro x hx; cases hx
 | cons b rest ih =>
  simp only [b2,Bool.and_eq_true] at h;have hab:a < b:=y4 h.1;intro x hx
  cases List.mem_cons.mp hx with
  | inl eq=>subst eq; exact hab
  | inr mem=>exact Nat.lt_trans hab (ih h.2 x mem)
theorem d3 {l:List Nat} (h:b2 l=true):l.Nodup:=by
 induction l with
 | nil=>exact List.nodup_nil
 | cons a rest ih =>
  cases rest with
  | nil=>exact List.nodup_cons.mpr ⟨by simp,List.nodup_nil⟩
  | cons b tail =>
   have hlt:=d7 h;simp only [b2,Bool.and_eq_true] at h
   exact List.nodup_cons.mpr ⟨fun mem=>Nat.lt_irrefl a (hlt a mem),ih h.2⟩
theorem f3 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):b2 l=true:=by
 cases l with
 | nil=>rfl
 | cons b rest=>simp only [b2,Bool.and_eq_true] at h; exact h.2
theorem f0 {a:Nat} {l:List Nat} (hlt:∀ x∈l,a < x) (hl:b2 l=true):b2 (a :: l)=true:=by
 cases l with
 | nil=>rfl
 | cons b rest =>
  have hab:a < b:=hlt b (List.mem_cons_self ..);have hblt:Nat.blt a b=true:=Nat.ble_eq_true_of_le hab;simp [b2,hblt,hl]
def c8:List Nat->Nat->List Nat
 | [],_=>[]
 | w :: ws,m=>match Nat.beq m 0 with | true=>[] | false=>match Nat.beq (Nat.land m 1) 1 with | true=>w :: c8 ws (Nat.shiftRight m 1) | false=>c8 ws (Nat.shiftRight m 1)
theorem g9 {ws:List Nat} {m:Nat}:∀ x∈c8 ws m,x∈ws:=by
 induction ws generalizing m with
 | nil=>intro x hx; cases hx
 | cons w ws ih =>
  intro x hx;simp only [c8] at hx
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
      · intro x hx; exact d7 h x (g9 x hx)
      · exact ih (f3 h)
    · exact ih (f3 h)
def full:Nat:=18446744073709551615
def b4:Nat:=6872034942181441620
def h5:List Nat:=[12297829382473034410,14757395258967641292,17361641481138401520,
 18374966859414961920,18446462603027742720,18446744069414584320]
def q7 (r:Fin 64):List Bool:=List.ofFn (fun i:Fin 6=>r.val.testBit i.val)
theorem dom:∀ i,full.testBit i=true↔i < 64:=by
 intro i
 have mask:full=2^64 - 1:=by decide
 rw [mask,Nat.testBit_two_pow_sub_one];simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem jv {C:Circuit} (fan:FanInTwo C) (rep:∀ i:Fin 64,C.eval (q7 i)=b4.testBit i.val):∃ b u,b+u<=C.size/\j2 full b4 b u h5.toFinset:=by
 have rawValid:∀ x∈h5,g5 full x:=by unfold g5; decide
 have rawBits:∀ i:Fin 64,h5.map (·.testBit i.val)=q7 i:=by decide
 obtain ⟨p,S,le,sub,run⟩:=z2 fan dom rawValid rawBits rep (by unfold g5; decide) (by unfold c6; decide)
 have ess:∀ x∈h5,∃ i j:Fin 64,b4.testBit i.val≠b4.testBit j.val /\
  ∀ w∈h5,w≠x->w.testBit i.val=w.testBit j.val:=by decide
 have equal:S=h5.toFinset:=gr run sub (fun x hx=>by
  obtain ⟨i,j,ne,other⟩:=ess x hx
  exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
 obtain ⟨b,u,c,r⟩:=jl run
 exact ⟨b,u,by omega,equal▸r⟩
end c3
namespace c3
open b0
def f4 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>if w<=h then w :: h :: t else h :: f4 w t
theorem cp {w x:Nat} (l:List Nat):x∈f4 w l↔x=w\/x∈l:=by
 induction l with
 | nil=>simp [f4]
 | cons h t ih =>
  by_cases le:w<=h
  · simp [f4,le]
  · simp [f4,le,ih,or_comm,or_left_comm]
def c9 (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 f4 w (l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)))
theorem w9 {l w a b ka kb x}:x∈c9 l w a b ka kb↔x=w\/(x∈l/\(x≠a\/ka=true)/\(x≠b\/kb=true)):=by
 simp [c9,cp,Bool.and_eq_true,Bool.or_eq_true,and_assoc]
theorem jd {S:Finset Nat} {l:List Nat} {a w:Nat} {keep:Bool} (eq:l.toFinset=insert a S) (missing:a∉S):(c9 l w a a keep keep).toFinset=insert w (b0.b3 S keep a):=by
 ext x;rw [List.mem_toFinset,w9,← List.mem_toFinset,eq]
 cases keep <;> by_cases same:x=a <;> simp_all [b0.b3]
theorem jc {S:Finset Nat} {l:List Nat} {a b w:Nat} {ka kb:Bool} (eq:l.toFinset=insert a (insert b S)) (ne:a≠b) (na:a∉S) (nb:b∉S):(c9 l w a b ka kb).toFinset=insert w (b0.b3 (b0.b3 S kb b) ka a):=by
 ext x;rw [List.mem_toFinset,w9,← List.mem_toFinset,eq]
 cases ka <;> cases kb <;> by_cases sa:x=a <;> by_cases sb:x=b <;>
  simp_all [b0.b3,or_comm,or_left_comm]
theorem hy (l:List Nat) (w a b:Nat) (ka kb:Bool):c9 l w b a kb ka=c9 l w a b ka kb:=by
 simp only [c9,Bool.and_comm]
theorem fn (d a b:Nat) (op:Bool):b5 d op b a=b5 d op a b:=by
 cases op <;> simp [b5,Nat.and_comm,Nat.or_comm]
def d8 (d:Nat) (l:List Nat) (z:Nat):=z != 0&&z != d && !l.contains z
theorem fy {d z} {l:List Nat} (nc:c6 d z) (new:z∉l.toFinset):d8 d l z=true:=by
 have h:z∉l:=by simpa using new
 simp [d8,h,nc.1,nc.2]
def g0:=[false,true]
def m3 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>match Nat.ble w h with | true=>w :: h :: t | false=>h :: m3 w t
theorem cf (w:Nat) (l:List Nat):m3 w l=f4 w l:=by
 induction l with
 | nil=>rfl
 | cons h t ih =>
  simp only [m3,f4]
  cases hb:Nat.ble w h with
  | true =>
   have hle:w<=h:=Nat.le_of_ble_eq_true hb;simp [hle]
  | false =>
   have hnle:¬(w<=h):=fun hle=>by have:=Nat.ble_eq_true_of_le hle; simp [hb] at this
   simp [hnle,ih]
def m5 (a b:Nat) (ka kb:Bool):List Nat->List Nat
 | []=>[]
 | v :: vs =>
  match (ka || !Nat.beq v a)&&(kb || !Nat.beq v b) with
  | true=>v :: m5 a b ka kb vs
  | false=>m5 a b ka kb vs
theorem cl (a b:Nat) (ka kb:Bool) (l:List Nat):m5 a b ka kb l=l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)):=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have h1:(ka || !Nat.beq v a)=((v != a)||ka):=by
   have:(v != a) = !Nat.beq v a:=rfl
   rw [this,Bool.or_comm]
  have h2:(kb || !Nat.beq v b)=((v != b)||kb):=by
   have:(v != b) = !Nat.beq v b:=rfl
   rw [this,Bool.or_comm]
  simp only [m5,List.filter_cons,h1,h2]
  cases ((v != a)||ka)&&((v != b)||kb) <;> simp [ih]
def gl (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 m3 w (m5 a b ka kb l)
theorem df (l:List Nat) (w a b:Nat) (ka kb:Bool):gl l w a b ka kb=c9 l w a b ka kb:=by
 simp [gl,c9,cf,cl]
def p1 (z:Nat):List Nat->Bool
 | []=>false
 | v :: vs=>match Nat.beq z v with | true=>true | false=>p1 z vs
theorem ck (z:Nat) (l:List Nat):p1 z l=l.contains z:=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have hbeq:(z==v)=Nat.beq z v:=rfl;simp only [p1,List.contains_cons,hbeq]
  cases Nat.beq z v <;> simp [ih]
def l3 (d:Nat) (l:List Nat) (z:Nat):Bool :=
 match Nat.beq z 0 with
 | true=>false
 | false=>match Nat.beq z d with
  | true=>false
  | false => !p1 z l
theorem m6 (d:Nat) (l:List Nat) (z:Nat):l3 d l z=d8 d l z:=by
 have h0:(z != 0) = !Nat.beq z 0:=rfl;have hd:(z != d) = !Nat.beq z d:=rfl;simp only [l3,d8,h0,hd,ck]
 cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
theorem bw {z x:Nat} {l:List Nat} (h:x∈f4 z l):x=z\/x∈l:=by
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
theorem r8 {z:Nat} {l:List Nat} (hl:b2 l=true) (hni:z∉l):b2 (f4 z l)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [f4]
  split
  · rename_i hle
    have hne:z≠a:=fun e=>hni (e▸List.mem_cons_self ..)
    have hlt:z < a:=Nat.lt_of_le_of_ne hle hne;apply f0 _ hl;intro x hx
    cases List.mem_cons.mp hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact Nat.lt_trans hlt (d7 hl x m)
  · rename_i hnle
    have hlt:a < z:=Nat.lt_of_not_le hnle
    have ht_ni:z∉t:=fun m=>hni (List.mem_cons_of_mem _ m)
    apply f0 _ (ih (f3 hl) ht_ni);intro x hx
    cases bw hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact d7 hl x m
theorem y1 (p:Nat->Bool) {l:List Nat} (hl:b2 l=true):b2 (l.filter p)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.filter_cons]
  split
  · apply f0 _ (ih (f3 hl))
    intro x hx;exact d7 hl x (List.mem_filter.mp hx).1
  · exact ih (f3 hl)
theorem bc {ws:List Nat} {z a b:Nat} {ka kb:Bool} (hl:b2 ws=true) (hz:z∉ws):b2 (c9 ws z a b ka kb)=true :=
 r8 (y1 _ hl) (fun hm=>hz (List.mem_filter.mp hm).1)
theorem m8 {d z:Nat} {l:List Nat} (h:d8 d l z=true):z∉l:=by
 simp only [d8,Bool.and_eq_true,Bool.not_eq_true'] at h;intro hm;have hc:l.contains z=true:=List.contains_iff_mem.mpr hm;rw [hc] at h
 cases h.2
theorem bg (b:Bool):b∈g0:=by cases b <;> decide
def p4 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a =>
  let z:=b6 d a
  if d8 d l z then g0.map (fun k=>c9 l z a a k k) else []
def l2 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a=>l.flatMap fun b =>
  if b < a then g0.flatMap (fun op =>
   let z:=b5 d op a b
   if d8 d l z then g0.flatMap (fun ka=>g0.map (fun kb=>c9 l z a b ka kb))
   else []) else []
theorem kc {d l a} (ha:a∈l) (k:Bool) (pass:d8 d l (b6 d a)=true):c9 l (b6 d a) a a k k∈p4 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,?_⟩;simp only [pass,if_true];exact List.mem_map.mpr ⟨k,bg k,rfl⟩
theorem fx {d l a b} (ha:a∈l) (hb:b∈l) (lt:b<a) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l2 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩;simp only [lt,if_true];apply List.mem_flatMap.mpr;refine ⟨op,bg op,?_⟩;simp only [pass,if_true];exact List.mem_flatMap.mpr ⟨ka,bg ka,List.mem_map.mpr ⟨kb,bg kb,rfl⟩⟩
theorem kj {d l a b} (ha:a∈l) (hb:b∈l) (ne:a≠b) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l2 d l:=by
 rcases Nat.lt_or_gt_of_ne ne with lt|lt
 · have h:=fx (d:=d) hb ha lt op kb ka (by simpa only [fn d a b] using pass)
   rwa [fn d a b,hy] at h
 · exact fx ha hb lt op ka kb pass
theorem jf {d out b u:Nat} {S:Finset Nat} {l:List Nat} (r:j2 d out b u S) (repr:l.toFinset=S):(b=0/\u=0/\l.toFinset={out})\/(∃ u',u=u'+1/\∃ t∈p4 d l,j2 d out b u' t.toFinset)\/(∃ b',b=b'+1/\∃ t∈l2 d l,j2 d out b' u t.toFinset):=by
 cases r with
 | done=>exact Or.inl ⟨rfl,rfl,repr⟩
 | unary a k na fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fy nc (repr▸fresh);exact Or.inr (Or.inl ⟨_,rfl,_,kc ha k pass,(jd repr na).symm▸run⟩)
 | binary a b op ka kb ne na nb fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have hb:b∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fy nc (repr▸fresh);exact Or.inr (Or.inr ⟨_,rfl,_,kj ha hb ne op ka kb pass,(jc repr ne na nb).symm▸run⟩)
end c3
namespace c3
structure State where
 words:List Nat
 bin:Nat
 inv:Nat
deriving BEq,DecidableEq
def b9 (d out:Nat) (s:State):Prop :=
 ∃ b u,b<=s.bin/\u<=s.inv/\j2 d out b u s.words.toFinset
def y2 (out:Nat) (s:State):Bool :=
 s.words.contains out&&s.words.all (· == out)
def n7 (d:Nat) (s:State):List State :=
 (if s.inv=0 then [] else (p4 d s.words).map fun t=>⟨t,s.bin,s.inv-1⟩) ++
 (if s.bin=0 then [] else (l2 d s.words).map fun t=>⟨t,s.bin-1,s.inv⟩)
theorem fb {d out:Nat} {s:State} (fits:b9 d out s):y2 out s=true\/∃ t∈n7 d s,b9 d out t:=by
 obtain ⟨b,u,bfit,ufit,run⟩:=fits
 rcases jf run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
 · left
   have has:out∈s.words:=by rw [← List.mem_toFinset,term.2.2]; simp
   have all (x:Nat) (hx:x∈s.words):(x==out)=true:=by
    rw [← List.mem_toFinset,term.2.2] at hx;exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
   exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
 · right
   have nz:s.inv≠0:=by omega
   let z:State:=⟨t,s.bin,s.inv-1⟩;refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
   · simp only [nz,ite_false]
     exact List.mem_map.mpr ⟨t,mem,rfl⟩
   · change u'<=s.inv-1
     omega
 · right
   have nz:s.bin≠0:=by omega
   let z:State:=⟨t,s.bin-1,s.inv⟩;refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
   · simp only [nz,ite_false]
     exact List.mem_map.mpr ⟨t,mem,rfl⟩
   · change b'<=s.bin-1
     omega
end c3
namespace b7
open b0
def fz (s:Finset Nat) (r q:Nat):Prop :=
 ∀ w∈s,w.testBit r=true->w.testBit q=true
def w4 (d out:Nat) (s:Finset Nat) (nots:Nat):Prop :=
 ∃ h:Nat->Nat,(∀ r,h r < 2^nots) /\
  ∀ r q,d.testBit r=true->d.testBit q=true->fz s r q →
   h r<=h q/\(h r=h q->out.testBit r=true->out.testBit q=true)
theorem gw (d out:Nat):w4 d out {out} 0:=by
 refine ⟨fun _=>0,by simp,?_⟩
 intro r q dr dq sub
 exact ⟨le_rfl,fun _=>sub out (Finset.mem_singleton_self _)⟩
theorem gj {s:Finset Nat} {b:Bool} {a w:Nat}:w∈b3 s b a↔w∈s\/(b=true/\w=a):=by
 cases b <;> simp [b0.b3,or_comm]
theorem fl {d out a b k:Nat} {ss:Finset Nat} {op ka kb:Bool} (prev:w4 d out (insert (b5 d op a b) (b3 (b3 ss kb b) ka a)) k):w4 d out (insert a (insert b ss)) k:=by
 obtain ⟨h,rng,prior⟩:=prev;refine ⟨h,rng,?_⟩;intro r q dr dq sub;apply prior r q dr dq;intro w hw
 rcases Finset.mem_insert.mp hw with rfl | mem
 · have A:=sub a (Finset.mem_insert_self _ _)
   have B:=sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
   cases op <;> simp [b5,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
 · rcases gj.mp mem with mem | ⟨_,rfl⟩
   · rcases gj.mp mem with base | ⟨_,rfl⟩
     · exact sub w (by simp [base])
     · exact sub _ (by simp)
   · exact sub _ (by simp)
theorem gg {d out a k:Nat} {ss:Finset Nat} {keep:Bool} (prev:w4 d out (insert (b6 d a) (b3 ss keep a)) k):w4 d out (insert a ss) (k+1):=by
 obtain ⟨h,rng,prior⟩:=prev
 let f (r:Nat):=(if a.testBit r then 2^k else 0)+h r
 refine ⟨f,?_,?_⟩
 · intro r
   have hr:=rng r;simp only [f,pow_succ]; split <;> omega
 · intro r q dr dq sub
   have mono:=sub a (Finset.mem_insert_self _ _)
   by_cases same:a.testBit r=a.testBit q
   · have c9:fz (insert (b6 d a) (b3 ss keep a)) r q:=by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | mem
      · simp [b6,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
      · rcases gj.mp mem with h | ⟨_,rfl⟩
        · exact sub w (by simp [h])
        · exact mono
     obtain ⟨le,stable⟩:=prior r q dr dq c9;simp only [f,same]
     exact ⟨by omega,fun eq=>stable (by omega)⟩
   · have ar:a.testBit r=false:=by cases e:a.testBit r <;> simp_all
     have aq:a.testBit q=true:=by cases e:a.testBit q <;> simp_all
     have hr:=rng r;simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
     exact ⟨by omega,fun eq=>False.elim (by omega)⟩
def d5 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>(if out.testBit r && !out.testBit q then 1 else 0)+d5 out q rest
def k9 (d:Nat) (s:Finset Nat) (r:Nat):List Nat->Prop
 | []=>d.testBit r=true
 | q :: rest=>d.testBit r=true/\fz s r q/\k9 d s q rest
theorem w7 {d r:Nat} {s:Finset Nat} {xs:List Nat} (hc:k9 d s r xs):d.testBit r=true:=by cases xs <;> simp_all [k9]
theorem z7 {d out k r:Nat} {s:Finset Nat} {xs:List Nat} (rank:w4 d out s k) (chain:k9 d s r xs):d5 out r xs < 2^k:=by
 obtain ⟨h,rng,stable⟩:=rank
 suffices h r+d5 out r xs < 2^k by omega
 induction xs generalizing r with
 | nil=>simpa [d5] using rng r
 | cons q rest ih =>
  obtain ⟨dr,sub,tail⟩:=chain;have sum:=ih tail;obtain ⟨le,eq⟩:=stable r q dr (w7 tail) sub
  by_cases drop:out.testBit r=true/\out.testBit q=false
  · have ne:h r≠h q:=by intro e; have:=eq e drop.1; simp_all
    simp only [d5,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true];omega
  · have zero:(out.testBit r && !out.testBit q)=false:=by cases a:out.testBit r <;> cases b:out.testBit q <;> simp_all
    simp only [d5,zero,Bool.false_eq_true,if_false,zero_add];omega
end b7
namespace b7
def z3 (w r:Nat):Bool:=Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem x4 (w r:Nat):z3 w r=w.testBit r:=by
 simp [z3,Nat.testBit]; rfl
def j3 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>Nat.add (match z3 out r && !z3 out q with | true=>1 | false=>0) (j3 out q rest)
theorem s8 (out r:Nat) (xs:List Nat):j3 out r xs=d5 out r xs:=by
 induction xs generalizing r with
 | nil=>rfl
 | cons q rest ih =>
  simp only [j3,d5,x4,ih]
  cases out.testBit r && !out.testBit q <;> rfl
def bf:List Nat->Nat->Nat->Bool
 | [],_,_=>true
 | w :: ws,r,q=>(!z3 w r||z3 w q)&&bf ws r q
def x3 (d:Nat) (ws:List Nat) (r:Nat):List Nat->Bool
 | []=>z3 d r
 | q :: xs=>z3 d r&&bf ws r q&&x3 d ws q xs
def v2:List Nat->Nat->Nat->Bool
 | [],_,_=>true
 | w :: ws,r,q=>(!w.testBit r||w.testBit q)&&v2 ws r q
theorem gc {ws:List Nat} {r q:Nat} (ok:v2 ws r q=true):∀ w∈ws,w.testBit r=true->w.testBit q=true:=by
 induction ws with
 | nil=>intro w hw; cases hw
 | cons u us ih =>
  simp only [v2,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok;intro w hw hr
  cases List.mem_cons.mp hw with
  | inl eq =>
   subst eq
   cases ok.1 with
   | inl h=>rw [h] at hr; cases hr
   | inr h=>exact h
  | inr mem=>exact ih ok.2 w mem hr
def v7 (d:Nat) (ws:List Nat) (r:Nat):List Nat->Bool
 | []=>d.testBit r
 | q :: xs=>d.testBit r&&v2 ws r q&&v7 d ws q xs
theorem dm {ws:List Nat} {r q:Nat} (ok:v2 ws r q=true):fz ws.toFinset r q:=by
 intro w hw hr;exact gc ok w (List.mem_toFinset.mp hw) hr
theorem gd (ws:List Nat) (r q:Nat):bf ws r q=v2 ws r q:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp only [bf,v2,x4,ih]
theorem gm (d:Nat) (ws:List Nat) (r:Nat) (xs:List Nat):x3 d ws r xs=v7 d ws r xs:=by
 induction xs generalizing r with
 | nil=>simp only [x3,v7,x4]
 | cons q xs ih=>simp only [x3,v7,x4,gd,ih]
theorem fg {d:Nat} {ws:List Nat} {r:Nat} {xs:List Nat} (ok:v7 d ws r xs=true):k9 d ws.toFinset r xs:=by
 induction xs generalizing r with
 | nil=>exact ok
 | cons q xs ih =>
  simp only [v7,Bool.and_eq_true_iff] at ok;exact ⟨ok.1.1,dm ok.1.2,ih ok.2⟩
end b7
namespace b7
open c3
theorem t8 {d out b u:Nat} {s:Finset Nat} (run:j2 d out b u s):w4 d out s u:=by
 induction run with
 | done=>exact gw _ _
 | unary _ _ _ _ _ _ ih=>exact gg ih
 | binary _ _ _ _ _ _ _ _ _ _ _ ih=>exact fl ih
theorem n1 {d out b u r:Nat} {ws xs:List Nat} (run:j2 d out b u ws.toFinset) (h:v7 d ws r xs=true):d5 out r xs < 2^u :=
 z7 (t8 run) (fg h)
end b7
namespace b7
def p3 (scope w:Nat):Bool :=
 let yes:=scope&&&w
 yes != 0&&yes != scope
theorem cm {w:Nat} (nz:w≠0):∃ r,w.testBit r=true:=by
 by_contra! no;apply nz
 exact Nat.eq_of_testBit_eq (fun i=>by simpa using no i)
theorem r4 {scope w:Nat} (ok:p3 scope w=true):∃ r q,scope.testBit r=true/\scope.testBit q=true/\w.testBit r≠w.testBit q:=by
 obtain ⟨yes,ne⟩:=Bool.and_eq_true_iff.mp ok;obtain ⟨r,hr⟩:=cm (bne_iff_ne.mp yes);rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
 have neg:∃ q,scope.testBit q=true/\w.testBit q=false:=by
  by_contra! no;apply (bne_iff_ne.mp ne);apply Nat.eq_of_testBit_eq;intro i
  cases e:scope.testBit i <;> simp_all [Nat.testBit_and]
 obtain ⟨q,hq,hv⟩:=neg
 exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def k3 (a b:Nat×Nat):Bool :=
 let shared:=a.2&&&b.2
 p3 shared a.1||p3 shared b.1
end b7
namespace b7
def m4 (mono:Bool) (pos neg:Nat):=if mono then pos^^^(pos&&&neg) else pos^^^neg
end b7
namespace b7.c4
open c3
def tile (s:Nat) (f:Nat→Nat):Nat→Nat
 | 0=>0
 | n+1=>2^s*tile s (fun x=>f (x+1)) n+f 0
theorem n9 (s:Nat) (f:Nat→Nat) (bounded:∀ k,f k < 2^s) (n a p:Nat) (hp:p<s):(tile s f n).testBit (s*a+p)=(decide (a<n)&&(f a).testBit p):=by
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
theorem dj (s:Nat) (f:Nat→Nat) (n w:Nat):tile s f n*w=tile s (fun x=>f x*w) n:=by
 induction n generalizing f with
 | zero=>simp [tile]
 | succ n ih =>
  simp only [tile,Nat.add_mul,Nat.mul_assoc];rw [ih]
def jw (s:Nat):=tile s (fun _=>1) 64
def clip (w:Nat):=w&&&full
def w5:Nat :=
 let a:=1|||(1<<<66)
 let b:=a|||(a<<<132)
 let c:=b|||(b<<<264)
 let d:=c|||(c<<<528)
 let e:=d|||(d<<<1056)
 e|||(e<<<2112)
def q9:Nat :=
 let a:=1|||(1<<<65)
 let b:=a|||(a<<<130)
 let c:=b|||(b<<<260)
 let d:=c|||(c<<<520)
 let e:=d|||(d<<<1040)
 e|||(e<<<2080)
theorem bl:w5=jw 66:=by decide +kernel
theorem z9:q9=jw 65:=by decide +kernel
def rows (w:Nat):=w5*clip w
def cj (w:Nat):=(q9*clip w)&&&w5
def cols (w:Nat):=cj w*full
theorem s4 (w:Nat):clip w < 2^64:=Nat.and_lt_two_pow w (by decide)
theorem fc (w r:Nat) (hr:r<64):(clip w).testBit r=w.testBit r:=by
 have f:full.testBit r=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 simp [clip,Nat.testBit_and,f]
theorem fq (w:Nat):cj w=tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64:=by
 apply Nat.eq_of_testBit_eq;intro j;let q:=j/66;let p:=j % 66
 have hp:p<66:=Nat.mod_lt _ (by decide)
 have pos:66*q+p=j:=by dsimp [q,p];omega
 simp only [cj,z9,bl,jw,dj,Nat.one_mul,Nat.testBit_and]
 rw [←pos,n9 66 (fun _=>1) (by intro; decide) 64 q p hp,
  n9 66 (fun t=>if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
 by_cases hq:q<64
 · by_cases z:p=0
   · rw [z]
     have align:66*q+0=65*q+q:=by omega
     rw [align,n9 65 (fun _=>clip w) (by intro; exact lt_trans (s4 w) (by decide)) 64 q q (by omega)]
     cases h:(clip w).testBit q <;> simp [hq,h]
   · have one:(1:Nat).testBit p=false:=Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
     cases h:(clip w).testBit q <;> simp [hq,h,one]
 · simp [hq]
theorem dl (w:Nat):rows w=tile 66 (fun _=>clip w) 64:=by simp [rows,bl,jw,dj]
theorem gq (w:Nat):cols w=tile 66 (fun q=> if (clip w).testBit q then full else 0) 64:=by
 rw [cols,fq,dj];congr 1
 funext q
 split <;> simp
end b7.c4
namespace b7.c4
open c3
def c2:Nat:=rows b4&&&cols (full^^^b4)
theorem z6:c2=(rows b4&&&cols (full^^^b4)):=rfl
def bad (mono:Bool):List Nat->Nat
 | []=>0
 | w::ws=>m4 mono (rows w) (cols w)|||bad mono ws
def kf (mono:Bool) (ws:List Nat):Bool:=(c2&&&bad mono ws) != c2
theorem rbit (w q p:Nat) (hq:q<64) (hp:p<66):(rows w).testBit (66*q+p)=(clip w).testBit p:=by
 rw [dl,n9 66 (fun _=>clip w) (by intro;exact lt_trans (s4 _) (by decide)) 64 q p hp]
 simp [hq]
theorem kp (w q p:Nat) (hq:q<64) (hp:p<64):(cols w).testBit (66*q+p)=w.testBit q:=by
 rw [gq,n9 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),fc _ _ hq]
 have f:full.testBit p=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
 cases h:w.testBit q <;> simp [hq,h,f]
theorem witness {mono:Bool} {ws:List Nat} (ok:kf mono ws=true):∃ p q,full.testBit p=true/\full.testBit q=true/\b4.testBit p=true/\b4.testBit q=false/\∀ w∈ws,(if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q))=false:=by
 have ne:=bne_iff_ne.mp ok
 obtain ⟨j,hj⟩:∃ j,(c2&&&bad mono ws).testBit j≠c2.testBit j:=by
  by_contra! no;exact ne (Nat.eq_of_testBit_eq no)
 rw [Nat.testBit_and] at hj
 have h:c2.testBit j=true/\(bad mono ws).testBit j=false:=by
  cases h1:c2.testBit j <;> cases h2:(bad mono ws).testBit j <;> simp_all
 let q:=j/66;let p:=j % 66
 have hp0:p<66:=Nat.mod_lt _ (by decide)
 have eq:66*q+p=j:=by dsimp [q,p];omega
 have hit:=h.1;rw [←eq,z6,Nat.testBit_and,Bool.and_eq_true_iff] at hit;have raw:=hit.1
 rw [dl,n9 66 _ (by intro; exact lt_trans (s4 _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
 have hq:=raw.1
 have hp:p<64:=by
  by_contra! ge
  have no:=Nat.testBit_lt_two_pow (x:=clip b4) (i:=p) (lt_of_lt_of_le (s4 b4) (Nat.pow_le_pow_right (by decide) ge))
  exact Bool.noConfusion (no.symm.trans raw.2)
 have dom (r:Nat) (hr:r<64):full.testBit r=true:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 have neg:=hit.2;rw [kp _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
 refine ⟨p,q,dom _ hp,dom _ hq,by simpa [fc _ _ hp] using raw.2,by simpa using neg,?_⟩
 intro w hw;have clear {vs:List Nat} (h:(bad mono vs).testBit j=false) (inc:w∈vs) :
  (m4 mono (rows w) (cols w)).testBit j=false:=by
  induction vs with
  | nil=>simp at inc
  | cons x xs ih =>
   simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
   rcases List.mem_cons.mp inc with same|rest
   · exact same▸h.1
   · exact ih h.2 rest
 have dn:=clear h.2 hw;rw [←eq] at dn
 cases mono <;> simp only [m4,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,kp _ _ _ hq hp,fc _ _ hp] at dn ⊢ <;>
  cases a:w.testBit p <;> cases b:w.testBit q <;> simp_all
theorem hg {s:State} (ok:kf (s.inv==0) s.words=true):¬ b9 full b4 s:=by
 obtain ⟨p,q,dp,dq,op,oq,agree⟩:=witness ok
 rintro ⟨b,u,_,fit,run⟩
 by_cases h:s.inv=0
 · have eu:u=0:=by omega
   subst u;obtain ⟨rank,bound,stable⟩:=t8 run
   have le:fz s.words.toFinset p q:=by
    intro w hw wp;have f:=agree w (List.mem_toFinset.mp hw);simpa [h,wp] using f
   have eq:rank p=rank q:=by have bp:=bound p; have bq:=bound q; simp at bp bq; omega
   have cq:=(stable p q dp dq le).2 eq op
   simp_all
 · obtain ⟨_,path⟩:=run.binRun.oldRun
   have eo:=path.agree p q (dp.trans dq.symm) (by
    intro w hw;have f:=agree w (List.mem_toFinset.mp hw)
    cases a:w.testBit p <;> cases b:w.testBit q <;> simp_all)
   simp_all
end b7.c4
namespace b7.c4
open c3 g8.f6
def q1 (stride:Nat):Nat->Nat->Nat
 | 0,x=>x
 | n+1,x =>
  let a:=q1 stride n x
  a|||(a>>>(stride*2^n))
theorem y3 {stride n x j:Nat} (hit:(q1 stride n x).testBit j=true):∃ q < 2^n,x.testBit (stride*q+j)=true:=by
 induction n generalizing j with
 | zero=>exact ⟨0,by decide,by simpa [q1] using hit⟩
 | succ n ih =>
  simp only [q1,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
  rcases hit with h|h
  · obtain ⟨q,hq,yes⟩:=ih h
    exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
  · obtain ⟨q,hq,yes⟩:=ih h
    refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
    simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def c5:Nat:=rows full&&&(rows b4^^^cols b4)
theorem bv:c5=(rows full&&&(rows b4^^^cols b4)):=rfl
def c7:List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,rows w^^^cols w) :: c7 ws
theorem y9 (ws:List Nat):c7 ws=ws.map (fun w=>(w,rows w^^^cols w)):=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp [c7,ih]
def d9 (i:Nat):List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>if p.1==i then d9 i ps else p.2|||d9 i ps
def f2 (ds:List (Nat×Nat)) (i:Nat) :=
 q1 66 6 (c5^^^(c5&&&d9 i ds))&&&full
theorem jh {w i p val:Nat} {ds:List (Nat×Nat)} (mem:(w,val)∈ds) (ne:w≠i) (h:val.testBit p=true):(d9 i ds).testBit p=true:=by
 induction ds with
 | nil=>cases mem
 | cons cur tail ih =>
  cases List.mem_cons.mp mem with
  | inl eq =>
   subst eq;have hne:(w==i)=false:=beq_false_of_ne ne;simp [d9,hne,Nat.testBit_or,h]
  | inr later =>
   simp only [d9]
   split
   · exact ih later
   · simp only [Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem q6 {w r:Nat} {ws:List Nat} (hit:(f2 (c7 ws) w).testBit r=true):f7 full b4 ws.toFinset w r:=by
 simp only [f2,Nat.testBit_and,Bool.and_eq_true_iff] at hit;obtain ⟨q,hq,yes⟩:=y3 hit.1
 have dom (i:Nat):full.testBit i=true↔i<64:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
  simp
 have hr:=(dom r).mp hit.2;change q<64 at hq
 have atBit (v:Nat):(rows v).testBit (66*q+r)=v.testBit r/\(cols v).testBit (66*q+r)=v.testBit q:=by
  have bound (n:Nat):clip n < 2^64:=Nat.and_lt_two_pow _ (by decide)
  constructor
  · rw [dl,n9 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
    simp [hq,clip,Nat.testBit_and,hit.2]
  · rw [gq,n9 66 _ (by intro;split <;> decide) 64 q r (by omega)]
    cases e:v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
 have good:c5.testBit (66*q+r)=true/\(d9 w (c7 ws)).testBit (66*q+r)=false:=by
  rw [Nat.testBit_xor,Nat.testBit_and] at yes
  cases a:c5.testBit (66*q+r) <;> cases b:(d9 w (c7 ws)).testBit (66*q+r) <;> simp_all
 have yesPair:=good.1;simp only [bv,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit b4).1,(atBit b4).2,hit.2,Bool.true_and] at yesPair;refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
 · intro eq; simp [eq] at yesPair
 · intro v hv ne
   have inside:(v,rows v^^^cols v)∈c7 ws:=by
    rw [y9]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
   by_contra diff
   have d:(rows v^^^cols v).testBit (66*q+r)=true:=by
    rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
    cases a:v.testBit r <;> cases b:v.testBit q <;> simp_all
   have falseBit:=jh inside ne d;rw [good.2] at falseBit
   contradiction
theorem p8 {i j:Nat} {ws:List Nat} (ne:i≠j) (pass:k3 (i,f2 (c7 ws) i) (j,f2 (c7 ws) j)=true):j8 full b4 ws.toFinset i j:=by
 let shared:=f2 (c7 ws) i&&&f2 (c7 ws) j
 have both (r:Nat) (h:shared.testBit r=true):f7 full b4 ws.toFinset i r/\f7 full b4 ws.toFinset j r:=by
  obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
  exact ⟨q6 x,q6 y⟩
 change p3 shared i||p3 shared j=true at pass
 rcases Bool.or_eq_true_iff.mp pass with l | h
 · obtain ⟨r,q,hr,hq,diff⟩:=r4 l
   exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
 · obtain ⟨r,q,hr,hq,diff⟩:=r4 h
   exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def h4 (ds:List (Nat×Nat)):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,f2 ds w) :: h4 ds ws
def r0 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>k3 a b&&r0 a bs
def q4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>r0 a rest&&q4 rest
theorem v1 {a:Nat×Nat} {bs:List (Nat×Nat)} (h:r0 a bs=true):∀ b∈bs,k3 a b=true:=by
 induction bs with
 | nil=>intro b hb; cases hb
 | cons b bs ih =>
  simp only [r0,Bool.and_eq_true] at h;intro x hx
  cases List.mem_cons.mp hx with
  | inl eq=>subst eq; exact h.1
  | inr mem=>exact ih h.2 x mem
theorem w8 {ds:List (Nat×Nat)} {vs:List Nat} {w:Nat} (hw:w∈vs):(w,f2 ds w)∈h4 ds vs:=by
 induction vs with
 | nil=>cases hw
 | cons v vs ih =>
  cases List.mem_cons.mp hw with
  | inl eq=>subst eq; exact List.mem_cons_self ..
  | inr mem=>exact List.mem_cons_of_mem _ (ih mem)
theorem db {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:q4 (h4 ds vs)=true):∀ i∈vs,∀ j∈vs,i < j->k3 (i,f2 ds i) (j,f2 ds j)=true:=by
 induction vs with
 | nil=>intro i hi; cases hi
 | cons v vs ih =>
  simp only [h4,q4,Bool.and_eq_true] at hp;have hlt:=d7 hord;intro i hi j hj hij
  cases List.mem_cons.mp hi with
  | inl ei =>
   subst ei
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; omega
   | inr mj=>exact v1 hp.1 _ (w8 mj)
  | inr mi =>
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; have:=hlt i mi; omega
   | inr mj=>exact ih (f3 hord) hp.2 i mi j mj hij
def l8 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 b2 ws&&Nat.blt (budget+2) (ws.length+vs.length) &&
  q4 (h4 (c7 ws) vs)
theorem t0 {s:State} {mask:Nat} (pass:l8 s.words mask s.bin=true):¬b9 full b4 s:=by
 simp only [l8,Bool.and_eq_true] at pass;obtain ⟨⟨ndb,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have nd:=d3 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d3 nvb;have high:s.bin+2 < s.words.length+vs.length:=y4 highb;have included:∀ i∈vs,i∈s.words:=g9;have covered:=db nvb hp
 rintro ⟨b,u,hb,hu,run⟩
 obtain ⟨m,⟨c,small,proper⟩,fit⟩:=run.binRun.color
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i < j):c i≠c j:=by
  have edge:=p8 (Nat.ne_of_lt lt) (covered i hi j hj lt);exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (i:vs.toFinset):Fin m:=⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
 have injection:Function.Injective color:=by
  intro i j equal;apply Subtype.ext;have eq:=congrArg Fin.val equal;change c i.val=c j.val at eq
  rcases lt_trichotomy i.val j.val with lt|e|gt
  · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
  · exact e
  · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
 have p0:=Fintype.card_le_of_injective _ injection;simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at p0;rw [List.toFinset_card_of_nodup nd] at fit;omega
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def p6 (b u:Nat):State:=⟨h5,b,u⟩
end b7
namespace g8.f6
def y6 (d out:Nat) (S:Finset Nat) (w:Nat):Prop :=
 ∃ r q,f7 d out S w r/\f7 d out S w q/\out.testBit r=out.testBit q/\w.testBit r≠w.testBit q
namespace z5
open b0
def r1 (R:Nat->Nat->Prop) (P:Nat->Prop) (S:Finset Nat) (k:Nat) :=
 ∃ c:Nat->Nat,(∀ t∈S,c t<k)/\(∀ i∈S,∀ j∈S,R i j->c i≠c j)/\(∀ i∈S,P i->0<c i)/\0<k
theorem j1 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {P S k} (h:r1 R P S k) (a:Nat):r1 R P (insert a S) (k+1):=by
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
theorem m2 {R Q:Nat->Nat->Prop} {P V:Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (forward:∀ i∈A,P i->V (mu i)) (h:r1 Q V B k):r1 R P A k:=by
 obtain ⟨c,lt,diff,positive,nonzero⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
  fun i hi hp=>positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
theorem jz {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ;apply sep;apply run.agree r q (dr.trans dq.symm);intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
def bop (c a b:Bool):=if c then a&&b else a||b
theorem d4 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
theorem f1 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v6 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem s1 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j6 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t6 (a:Nat) (tail:Finset Nat):=insert a tail
def x5 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def h3 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q5 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem j0 {d a b c ka kb tail v}:v∈q5 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q5,Finset.mem_insert,j6,or_assoc]
theorem k0 {d a keep tail v}:v∈x5 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x5,Finset.mem_insert,j6]
theorem r7 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j8 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j8 d out S i j):j8 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l5 (d a i:Nat):=if i=a then b6 d a else i
theorem n5 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t6 a tail) i row):f7 d out (x5 d a keep tail) (l5 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases k0.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l5,hit])).elim
   · have base:=same a (by simp [t6]) (Ne.symm hit)
     simp [f1 dr,f1 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l5,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x6 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t6 a tail) (pal:r1 (j8 d out (x5 d a keep tail)) (y6 d out (x5 d a keep tail)) (x5 d a keep tail) k):r1 (j8 d out (t6 a tail)) (y6 d out (t6 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j6.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t6 a tail:=by
  rcases j6.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m2 (l5 d a) _ _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l5,hit,x5]
   · have it:i∈tail:=(j6.mp hi).resolve_right (fun h=>hit h.2)
     exact k0.mpr (by simp [l5,hit,it])
 · intro i hi j hj edge
   apply r7 (K:=K) (l5 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l5,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l5,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l5,ua,va] using ne
   · intro u hu p sp
     exact n5 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l5,f1 sp.1,f1 sq.1] using diff
     · simpa [l5,hit] using diff
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;refine ⟨r,q,n5 an (gone i hi) sp,n5 an (gone i hi) sq,yo,?_⟩
   by_cases hit:i=a
   · subst i
     simpa [l5,f1 sp.1,f1 sq.1] using diff
   · simpa [l5,hit] using diff
def h7 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def s0 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem l0 {a b ka kb tail i}:i∈s0 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [s0,j6,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q5 d a b c ka kb tail)) (h:f7 d out (h3 a b tail) i row):f7 d out (q5 d a b c ka kb tail) (h7 d a b c i) row/\(h7 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q5 d a b c ka kb tail,z≠h7 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases j0.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [h7,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [h3]) ai
      have eb:=same b (by simp [h3]) bi
      simp [d4 c dr,d4 c dq,ea,eb]
  · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
    intro eq;subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [h7,inside])
  · subst z
    apply same b (by simp [h3])
    intro bi;have drop:=goneB bi.symm;simp [keep] at drop
  · subst z
    apply same a (by simp [h3])
    intro ai;have drop:=goneA ai.symm;simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jz c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [h3]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h7,d4 c dr,d4 c dq,←eb] using change
   have fact:=v6 c _ _ _ g
   exact ⟨by simpa [h7,d4 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [h3]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h7,d4 c dr,d4 c dq,←ea] using change
     have fact:=s1 c _ _ _ g
     exact ⟨by simpa [h7,d4 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h7,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem w0 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉h3 a b tail) (c9:Run d out s (q5 d a b c ka kb tail)) (pal:r1 (j8 d out (q5 d a b c ka kb tail)) (y6 d out (q5 d a b c ka kb tail)) (q5 d a b c ka kb tail) k):r1 (j8 d out (h3 a b tail)) (y6 d out (h3 a b tail)) (s0 a b ka kb tail) k:=by
 let K:=s0 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈h3 a b tail:=by
  rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [h3,eb]
  · simp [h3,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases l0.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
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
 apply m2 (h7 d a b c) _ _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [h7,inside,q5]
   · have ti:i∈tail:=by
      rcases l0.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact j0.mpr (by simp [h7,inside,ti])
 · intro i hi j hj edge
   apply r7 (K:=K) (h7 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm;have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [h7,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [h7,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [h7,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1;have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1;simpa [ep,eq] using neq
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;have vp:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sp;have vq:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sq
   exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
theorem n6 (d out:Nat) (S:Finset Nat):∀ i,¬j8 d out S i i :=
 fun _ h=>h.1 rfl
theorem dn {d out b S} (h:l4 d out b S):∃ k,r1 (j8 d out S) (y6 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
  · intro i hi j hj e
    have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm;exact (e.1 eq).elim
  · intro i hi mark
    have eq:=Finset.mem_singleton.mp hi;obtain ⟨r,q,_,_,same,different⟩:=mark;exact False.elim (different (eq▸same))
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih;have hcore:=x6 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t6,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) hcore a
      simpa [t6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih;obtain ⟨s,run⟩:=c9.oldRun;have hcore:=w0 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [h3,s0,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) hcore b
      simpa [h3,s0,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) hcore a
      simpa [h3,s0,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=j1 (n6 _ _ _) (j1 (n6 _ _ _) hcore b) a
      simpa [h3,s0,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end z5
theorem l4.markedColor {d out b S} (run:l4 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j8 d out S i j->c i≠c j)/\(∀ i∈S,y6 d out S i->0<c i)/\m+S.card<=b+2:=by
 obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩:=z5.dn run;exact ⟨m,c,fit,apart,pos,cost⟩
end g8.f6
namespace b7.c4
open c3 g8.f6
def j4 (m:Nat) (pos:Bool) :=
 if pos then m&&&b4 else m^^^(m&&&b4)
theorem y7 {m i:Nat} {pos:Bool} (high:(j4 m pos).testBit i=true):m.testBit i=true/\b4.testBit i=pos:=by
 cases pos <;> cases a:m.testBit i <;> cases b:b4.testBit i <;>
  simp_all [j4,Nat.testBit_and,Nat.testBit_xor]
def q2 (w m:Nat) :=
 p3 (j4 m true) w||p3 (j4 m false) w
theorem bd {ws:List Nat} {w:Nat} (hit:q2 w (f2 (c7 ws) w)=true):∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q/\b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
 have take (p:Bool) (pass:p3 (j4 (f2 (c7 ws) w) p) w=true) :
  ∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q /\
   b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
  obtain ⟨r,q,hr,hq,diff⟩:=r4 pass;have a:=y7 hr;have b:=y7 hq;exact ⟨r,q,q6 a.1,q6 b.1,a.2.trans b.2.symm,diff⟩
 exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def g4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q2 a.1 a.2&&r0 a rest&&g4 rest
theorem t5 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g4 (h4 ds vs)=true):(∀ i∈vs,q2 i (f2 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k3 (i,f2 ds i) (j,f2 ds j)=true):=by
 induction vs with
 | nil=>exact ⟨(fun _ hi=>nomatch hi),(fun _ hi=>nomatch hi)⟩
 | cons v vs ih =>
  simp only [h4,g4,Bool.and_eq_true] at hp;have hlt:=d7 hord;have hsub:=ih (f3 hord) hp.2;refine ⟨?_,?_⟩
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
     | inr mj=>exact v1 hp.1.2 _ (w8 mj)
    | inr mi =>
     cases List.mem_cons.mp hj with
     | inl ej=>subst ej; have:=hlt i mi; omega
     | inr mj=>exact hsub.2 i mi j mj hij
def g2 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 (!vs.isEmpty)&&b2 ws&&Nat.blt (budget+1) (ws.length+vs.length) &&
  g4 (h4 (c7 ws) vs)
theorem t3 {s:State} {mask b m:Nat} {c:Nat->Nat} (bfit:b<=s.bin) (small:∀ i∈s.words.toFinset,c i < m) (proper:∀ i∈s.words.toFinset,∀ j∈s.words.toFinset,j8 full b4 s.words.toFinset i j->c i≠c j) (marked:∀ i∈s.words.toFinset,(∃ r q,f7 full b4 s.words.toFinset i r/\f7 full b4 s.words.toFinset i q/\b4.testBit r=b4.testBit q/\i.testBit r≠i.testBit q)->0<c i) (fit:m+s.words.toFinset.card<=b+2) (pass:g2 s.words mask s.bin=true):False:=by
 simp only [g2,Bool.and_eq_true] at pass;obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have notEmpty:=v3 neB;have nd:=d3 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d3 nvb;have high:s.bin+1 < s.words.length+vs.length:=y4 highb;have included:∀ i∈vs,i∈s.words:=g9;obtain ⟨hboth,hcov⟩:=t5 nvb hp
 have used (i:Nat) (hi:i∈vs):0<c i :=
  marked _ (List.mem_toFinset.mpr (included _ hi)) (bd (hboth i hi))
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i<j):c i≠c j:=by
  have edge:=p8 (Nat.ne_of_lt lt) (hcov i hi j hj lt);exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (v:vs.toFinset):Fin (m-1):=⟨c v.val - 1,by
  have h:=List.mem_toFinset.mp v.property;have p:=used _ h;have q:=small _ (List.mem_toFinset.mpr (included _ h))
  omega⟩
 have injection:Function.Injective color:=by
  intro v w equal;apply Subtype.ext;have eq:=congrArg Fin.val equal;change c v.val - 1=c w.val - 1 at eq;have hv:=List.mem_toFinset.mp v.property;have hw:=List.mem_toFinset.mp w.property;have pv:=used _ hv;have pw:=used _ hw
  rcases lt_trichotomy v.val w.val with l|e|r
  · exact False.elim (distinct hv hw l (by omega))
  · exact e
  · exact False.elim (distinct hw hv r (by omega))
 have p0:=Fintype.card_le_of_injective _ injection;simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at p0;rw [List.toFinset_card_of_nodup nd] at fit;obtain ⟨w,hw⟩:=List.exists_mem_of_ne_nil vs notEmpty;have positive:=small w (List.mem_toFinset.mpr (included _ hw));omega
theorem n2 {s:State} {mask:Nat} (pass:g2 s.words mask s.bin=true):¬b9 full b4 s:=by
 rintro ⟨b,u,fit,_,run⟩
 obtain ⟨m,c,small,apart,pos,total⟩:=run.binRun.markedColor;exact t3 fit small apart pos total pass
def jx (w:Nat):Nat:=Nat.mul w5 (Nat.land w full)
def jy (w:Nat):Nat:=Nat.mul (Nat.land (Nat.mul q9 (Nat.land w full)) w5) full
theorem kk (w:Nat):jx w=rows w:=rfl
theorem kn (w:Nat):jy w=cols w:=rfl
def s3 (scope w:Nat):Bool :=
 let yes:=Nat.land scope w
 match Nat.beq yes 0 with
 | true=>false
 | false=>match Nat.beq yes scope with | true=>false | false=>true
theorem bh (scope w:Nat):s3 scope w=p3 scope w:=by
 have h0:(Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0:=rfl;have hs:(Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope:=rfl;simp only [s3,p3]
 change (match Nat.beq (Nat.land scope w) 0 with | true=>false | false=>match Nat.beq (Nat.land scope w) scope with | true=>false | false=>true)=((Nat.land scope w != 0)&&(Nat.land scope w != scope))
 rw [h0,hs]
 cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def r5 (a b:Nat×Nat):Bool :=
 let shared:=Nat.land a.2 b.2
 s3 shared a.1||s3 shared b.1
theorem bk (a b:Nat×Nat):r5 a b=k3 a b:=by
 simp only [r5,k3,bh]; rfl
def p5 (m:Nat) (pos:Bool):Nat :=
 match pos with | true=>Nat.land m b4 | false=>Nat.xor m (Nat.land m b4)
theorem x7 (m:Nat) (pos:Bool):p5 m pos=j4 m pos:=by
 cases pos <;> rfl
def v8 (w m:Nat):Bool :=
 s3 (p5 m true) w||s3 (p5 m false) w
theorem cy (w m:Nat):v8 w m=q2 w m:=by
 simp only [v8,q2,bh,x7]
def s2 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>r5 a b&&s2 a bs
theorem z4 (a:Nat×Nat) (bs:List (Nat×Nat)):s2 a bs=r0 a bs:=by
 induction bs with
 | nil=>rfl
 | cons b bs ih=>simp only [s2,r0,bk,ih]
def s6:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>s2 a rest&&s6 rest
theorem fh (xs:List (Nat×Nat)):s6 xs=q4 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [s6,q4,z4,ih]
def k2:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>v8 a.1 a.2&&s2 a rest&&k2 rest
theorem w3 (xs:List (Nat×Nat)):k2 xs=g4 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [k2,g4,cy,z4,ih]
def v5 (x:Nat):Nat :=
 let a:=Nat.lor x (Nat.shiftRight x 66);let b:=Nat.lor a (Nat.shiftRight a 132);let c:=Nat.lor b (Nat.shiftRight b 264);let d:=Nat.lor c (Nat.shiftRight c 528);let e:=Nat.lor d (Nat.shiftRight d 1056)
 Nat.lor e (Nat.shiftRight e 2112)
theorem cx (x:Nat):v5 x=q1 66 6 x:=rfl
theorem cc (a b:Nat):a|||b=b|||a :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_comm]
theorem p9 (a b c:Nat):(a|||b)|||c=a|||(b|||c) :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_assoc]
theorem t9 (a b c:Nat):a|||(b|||c)=b|||(a|||c):=by
 rw [← p9,cc a b,p9]
def m9:List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>p.2|||m9 ps
theorem m7 {i:Nat} {ds:List (Nat×Nat)} (h:∀ p∈ds,p.1≠i):d9 i ds=m9 ds:=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have hne:(p.1==i)=false:=beq_false_of_ne (h p (List.mem_cons_self ..));simp only [d9,m9,hne,Bool.false_eq_true,ite_false]
  rw [ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))]
def g7 (ds:List (Nat×Nat)):Prop:=∀ p∈ds,p.2=rows p.1^^^cols p.1
theorem ch (ws:List Nat):g7 (c7 ws):=by
 induction ws with
 | nil=>intro p hp; cases hp
 | cons w ws ih =>
  intro p hp
  cases List.mem_cons.mp hp with
  | inl e=>subst e; rfl
  | inr m=>exact ih p m
def bj (w:Nat):List (Nat×Nat)->List (Nat×Nat)
 | []=>[]
 | p :: ps=>match Nat.blt p.1 w with | true=>bj w ps | false=>p :: ps
theorem dk (w:Nat) {ps:List (Nat×Nat)} (h:g7 ps):g7 (bj w ps):=by
 induction ps with
 | nil=>exact h
 | cons p ps ih =>
  simp only [bj]
  split
  · exact ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
  · exact h
def b8:List (Nat×Nat)->List Nat->Nat->Nat×List (Nat×Nat)
 | _,[],_=>(0,[])
 | pds,w :: ws,m =>
  match bj w pds with
  | (pw,pd) :: ps =>
   match Nat.beq pw w with
   | true =>
    let r:=b8 ps ws (Nat.shiftRight m 1)
    match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,pd) :: r.2) | false=>(Nat.lor r.1 pd,r.2)
   | false =>
    let d:=Nat.xor (rows w) (cols w);let r:=b8 ((pw,pd) :: ps) ws (Nat.shiftRight m 1)
    match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2)
  | [] =>
   let d:=Nat.xor (rows w) (cols w);let r:=b8 [] ws (Nat.shiftRight m 1)
   match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2)
theorem s9 {pds:List (Nat×Nat)} (hp:g7 pds) (w:Nat) (ws:List Nat) (m:Nat):∃ pds',g7 pds'/\b8 pds (w :: ws) m=let r:=b8 pds' ws (Nat.shiftRight m 1)
 let d:=rows w^^^cols w
 match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2):=by
 have hsv:=dk w hp
 cases hsk:bj w pds with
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
theorem bz (ws:List Nat):c8 ws 0=[]:=by
 cases ws <;> rfl
theorem n0 {ws:List Nat} (hnd:ws.Nodup):∀ {pds:List (Nat×Nat)} (_hp:g7 pds) (m:Nat),let r:=b8 pds ws m
 r.2.map Prod.fst=c8 ws m /\
 r.1|||m9 r.2=m9 (c7 ws) /\
 ∀ i∈c8 ws m,r.1|||d9 i r.2=d9 i (c7 ws):=by
 induction ws with
 | nil =>
  intro pds _ m
  exact ⟨rfl,by simp [b8,m9,c7],fun _ hi=>nomatch hi⟩
 | cons w ws ih =>
  intro pds hp m;obtain ⟨hw_ni,hnd_ws⟩:=List.nodup_cons.mp hnd;obtain ⟨pds',hp',hstep⟩:=s9 hp w ws m;obtain ⟨ih_map,ih_or,ih_ex⟩:=ih hnd_ws hp' (Nat.shiftRight m 1);let r':=b8 pds' ws (Nat.shiftRight m 1);let d:=rows w^^^cols w;rw [hstep]
  change
   let r:=match Nat.beq (Nat.land m 1) 1 with | true=>(r'.1,(w,d) :: r'.2) | false=>(Nat.lor r'.1 d,r'.2)
   r.2.map Prod.fst=c8 (w :: ws) m /\
   r.1|||m9 r.2=m9 (c7 (w :: ws)) /\
   ∀ i∈c8 (w :: ws) m,r.1|||d9 i r.2=d9 i (c7 (w :: ws))
  cases hbit:Nat.beq (Nat.land m 1) 1 with
  | true =>
   have hm0:Nat.beq m 0=false:=by
    cases hm:Nat.beq m 0 with
    | false=>rfl
    | true=>have h0:m=0:=Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
   simp only [c8,hm0,hbit,List.map_cons,m9,c7]
   refine ⟨congrArg (w :: ·) ih_map,?_,?_⟩
   · rw [t9,ih_or]
   · intro i hi
     cases List.mem_cons.mp hi with
     | inl ei =>
      subst i;simp only [d9,beq_self_eq_true,ite_true]
      have hni_r:∀ p∈r'.2,p.1≠w:=fun p hp' hpw =>
       hw_ni (g9 w (ih_map▸List.mem_map.mpr ⟨p,hp',hpw⟩))
      have hni_d:∀ p∈c7 ws,p.1≠w:=fun p hp' hpw=>by
       rw [y9] at hp';obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp';exact hw_ni (hpw▸hu)
      rw [m7 hni_r,m7 hni_d,ih_or]
     | inr mi =>
      have hne:w≠i:=fun h=>hw_ni (h▸g9 i mi)
      have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d9,hbf,Bool.false_eq_true,ite_false];rw [t9,ih_ex i mi]
  | false =>
   simp only [c7,m9]
   have hmw:c8 (w :: ws) m=c8 ws (Nat.shiftRight m 1):=by
    simp only [c8]
    cases hm0:Nat.beq m 0 with
    | true =>
     have h0:m=0:=Nat.eq_of_beq_eq_true hm0;subst h0;exact (bz ws).symm
    | false=>simp only [hbit]
   rw [hmw];refine ⟨ih_map,?_,?_⟩
   · change (r'.1|||d)|||m9 r'.2=d|||m9 (c7 ws)
     rw [cc r'.1 d,p9,ih_or]
   · intro i mi
     have hne:w≠i:=fun h=>hw_ni (h▸g9 i mi)
     have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d9,hbf,Bool.false_eq_true,ite_false]
     change (r'.1|||d)|||d9 i r'.2=d|||d9 i (c7 ws)
     rw [cc r'.1 d,p9,ih_ex i mi]
def k8 (pt out:Nat):List (Nat×Nat)->Nat×List (Nat×Nat)
 | []=>(0,[])
 | (w,d) :: rest =>
  let (suf,acc):=k8 pt (Nat.lor out d) rest;let ex:=Nat.lor out suf
  (Nat.lor d suf,(w,Nat.land (v5 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
theorem t7 {ins ds:List (Nat×Nat)} (hnd:(ins.map Prod.fst).Nodup):∀ {out:Nat} (_h:∀ p∈ins,out|||d9 p.1 ins=d9 p.1 ds),(k8 c5 out ins).1=m9 ins/\(k8 c5 out ins).2=h4 ds (ins.map Prod.fst):=by
 induction ins with
 | nil=>intro out _; exact ⟨rfl,rfl⟩
 | cons p rest ih =>
  rcases p with ⟨w,d⟩
  intro out h;obtain ⟨hw_ni,hnd_r⟩:=List.nodup_cons.mp hnd
  have hrest:∀ q∈rest,(out|||d)|||d9 q.1 rest=d9 q.1 ds:=by
   intro q hq
   have hne:w≠q.1:=fun heq=>hw_ni (heq▸List.mem_map.mpr ⟨q,hq,rfl⟩)
   have hbf:(w==q.1)=false:=beq_false_of_ne hne;have h1:=h q (List.mem_cons_of_mem _ hq);simp only [d9,hbf,Bool.false_eq_true,ite_false] at h1;rw [p9,h1]
  obtain ⟨ih1,ih2⟩:=ih hnd_r hrest
  have hni_r:∀ q∈rest,q.1≠w:=fun q hq heq=>hw_ni (List.mem_map.mpr ⟨q,hq,heq⟩)
  have hex_w:out|||m9 rest=d9 w ds:=by
   have h0:=h (w,d) (List.mem_cons_self ..);simp only [d9,beq_self_eq_true,ite_true] at h0;rw [← m7 hni_r,h0]
  simp only [k8,m9,h4,List.map_cons]
  change (d|||(k8 c5 (out|||d) rest).1=d|||m9 rest) /\
   ((w,v5 (c5^^^(c5&&&(out|||(k8 c5 (out|||d) rest).1)))&&&full) :: (k8 c5 (out|||d) rest).2=(w,f2 ds w) :: h4 ds (rest.map Prod.fst))
  rw [ih1,ih2,hex_w,cx];exact ⟨rfl,rfl⟩
def l9 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length)&&s6 (k8 pt out ins).2
def m0 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 match ins with
 | []=>false
 | _ :: _=>Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length)&&k2 (k8 pt out ins).2
theorem x9 {pds:List (Nat×Nat)} (hp:g7 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l9 c5 pds ws mask budget=l8 ws mask budget:=by
 have nd:=d3 hnd;obtain ⟨hmap,_,hex⟩:=n0 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d3 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t7 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l9,l8,hnd,Bool.true_and,fh,hlen,hsens,hmap];rfl
theorem y5 {pds:List (Nat×Nat)} (hp:g7 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):m0 c5 pds ws mask budget=g2 ws mask budget:=by
 have nd:=d3 hnd;obtain ⟨hmap,_,hex⟩:=n0 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d3 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t7 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [m0,g2,hnd,Bool.and_true,w3]
 cases hins:(b8 pds ws mask).2 with
 | nil =>
  have hmw:c8 ws mask=[]:=by rw [← hmap,hins]; rfl
  simp [hmw]
 | cons a rest =>
  have hmw:c8 ws mask=a.1 :: rest.map Prod.fst:=by rw [← hmap,hins]; rfl
  have hlen':(a :: rest).length=(a.1 :: rest.map Prod.fst).length:=by simp
  rw [hins] at hsens;simp only [hmw,List.isEmpty_cons,Bool.not_false,Bool.true_and];rw [hsens,hlen'];rfl
theorem t1 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g7 pds) (hnd:b2 s.words=true) (pass:l9 c5 pds s.words mask s.bin=true):¬b9 full b4 s :=
 t0 (x9 hp hnd mask s.bin▸pass)
theorem t4 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g7 pds) (hnd:b2 s.words=true) (pass:m0 c5 pds s.words mask s.bin=true):¬b9 full b4 s :=
 n2 (y5 hp hnd mask s.bin▸pass)
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem gf {b u:Nat} (run:j2 full b4 b u h5.toFinset):8<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g2 (p6 7 u).words 37 (p6 7 u).bin=true:=by
    change c4.g2 h5 37 7=true;decide +kernel
   exact c4.n2 cert ⟨b,u,by change b<=7; omega,by rfl,run⟩
 · have bound:=n1 (r:=2) (xs:=[3,35,39]) run (by decide +kernel)
   have two:d5 b4 2 [3,35,39]=2:=by decide +kernel
   rw [two] at bound;by_contra! small
   have cases:u=0\/u=1:=by omega
   rcases cases with zero|one <;> simp_all
theorem kg {s:Nat} (ok:HasCircuitSize 6 (fun x:Fin 6->Bool=>b4.testBit (tableIndex x)) s):∃ b u,b+u<=s/\8<=b/\2<=u/\j2 full b4 b u h5.toFinset:=by
 obtain ⟨C,fan,size,eval⟩:=ok
 have sampleTarget:∀ r:Fin 64,b4.testBit (tableIndex (fun i:Fin 6=>r.val.testBit i.val))=b4.testBit r.val:=by decide
 have rep (i:Fin 64):C.eval (q7 i)=b4.testBit i.val :=
  (eval _).trans (sampleTarget i)
 obtain ⟨b,u,total,run⟩:=jv fan rep;obtain ⟨binMin,notMin⟩:=gf run;exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end b7
namespace b7.dg
open c3
open b0
def mask (mode:Bool) (w:Nat):=m4 mode (c4.rows w) (c4.cols w)
def bank (mode:Bool) (ws:List Nat):=ws.map (fun w=>(w,mask mode w))
def rest (ds:List (Nat×Nat)) (a b:Nat):=ds.filter (fun p=>p.1 != a&&p.1 != b)
def l1 (ds:List (Nat×Nat)):=ds.foldr (fun p r=>p.2|||r) 0
def w6 (pred:Bool) (x:Nat):=if pred then x else 0
def p0 (n:Nat) (a b:Nat) (ka kb:Bool):=n+1+(ka&&(a != b||kb)).toNat+(kb&&a != b).toNat
theorem dt {s:State} (pos:b9 full b4 s):s.words.toFinset.card<=s.bin+1:=by
 obtain ⟨b,u,fit,_,run⟩:=pos;obtain ⟨m,⟨c,bounds,_⟩,total⟩:=run.binRun.color
 by_cases em:s.words.toFinset = ∅
 · simp [em]
 · obtain ⟨w,hw⟩:=Finset.nonempty_iff_ne_empty.mpr em
   have h:=bounds w hw;omega
theorem gv (mode:Bool) (ws:List Nat) (a b:Nat):(rest (bank mode ws) a b).map Prod.fst=ws.filter (fun w=>w != a&&w != b):=by
 induction ws with
 | nil=>simp [rest,bank]
 | cons w ws ih =>
  by_cases hit:w != a&&w != b
  · simpa [bank,rest,hit] using congrArg (List.cons w) ih
  · simpa [bank,rest,hit] using ih
theorem jb {ws:List Nat} {z a b:Nat} (nd:ws.Nodup) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (ka kb:Bool) (mode:Bool):(c9 ws z a b ka kb).toFinset.card=p0 (rest (bank mode ws) a b).length a b ka kb:=by
 let tail:=ws.filter (fun v=>v != a&&v != b)
 let S:=tail.toFinset
 have lengthEq:(rest (bank mode ws) a b).length=tail.length:=by
  simpa [tail] using congrArg List.length (gv mode ws a b)
 rw [lengthEq];have seteq:(c9 ws z a b ka kb).toFinset =
  insert z (b0.b3 (b0.b3 S (kb&&a != b) b) (ka&&(a != b||kb)) a):=by
  ext i
  by_cases ea:i=a <;> by_cases eb:i=b <;> cases ka <;> cases kb <;>
   by_cases eq:a=b <;> simp_all [List.mem_toFinset,w9,b0.b3,S,tail]
 rw [seteq]
 have na:a∉S:=by simp [S,tail]
 have nb:b∉S:=by simp [S,tail]
 have nz:z∉S:=by simp [S,tail,fresh]
 have nza:z≠a:=by rintro rfl;exact fresh ha
 have nzb:z≠b:=by rintro rfl;exact fresh hb
 have card:S.card=tail.length:=List.toFinset_card_of_nodup (nd.filter _)
 by_cases eq:a=b
 · subst b
   cases ka <;> cases kb <;> simp_all [b0.b3,p0,Finset.card_insert_of_notMem]
 · have neB:(a != b)=true:=bne_iff_ne.mpr eq
   simp only [p0,neB]
   cases ka <;> cases kb <;> simp_all [b0.b3,Finset.card_insert_of_notMem] <;> omega
theorem gy {x:Nat×Nat} {ds:List (Nat×Nat)} {j:Nat} (mem:x∈ds) (high:x.2.testBit j=true):(l1 ds).testBit j=true:=by
 induction ds with
 | nil=>simp at mem
 | cons q ds ih =>
  rcases List.mem_cons.mp mem with same|tail
  · subst q; simp [l1,Nat.testBit_or,high]
  · simp only [l1,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inr (ih tail)
def k5 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 base|||zmask|||w6 ka amask|||w6 kb bmask
theorem hf {ws:List Nat} {z a b j:Nat} {ka kb mode:Bool} {v:Nat} (mem:v∈c9 ws z a b ka kb) (high:(mask mode v).testBit j=true):(k5 (l1 (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true:=by
 simp only [k5,Nat.testBit_or,Bool.or_eq_true]
 rcases (w9.mp mem) with hz | ⟨hw,sa,sb⟩
 · exact Or.inl (Or.inl (Or.inr (hz▸high)))
 · by_cases ea:v=a
   · have k:=sa.resolve_left (not_not.mpr ea)
     exact Or.inl (Or.inr (by simpa [w6,k,←ea] using high))
   by_cases eb:v=b
   · have k:=sb.resolve_left (not_not.mpr eb)
     exact Or.inr (by simpa [w6,k,←eb] using high)
   have hm:(v,mask mode v)∈rest (bank mode ws) a b:=by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
   exact Or.inl (Or.inl (Or.inl (gy hm high)))
theorem jt {ws:List Nat} {z a b maskAll:Nat} {ka kb mode:Bool} (cover:∀ (v j:Nat),v∈c9 ws z a b ka kb->(mask mode v).testBit j=true->maskAll.testBit j=true) (cut:(c4.c2&&&maskAll) != c4.c2):c4.kf mode (c9 ws z a b ka kb)=true:=by
 apply bne_iff_ne.mpr;intro bad;apply bne_iff_ne.mp cut;apply Nat.eq_of_testBit_eq;intro j;rw [Nat.testBit_and]
 by_cases yes:c4.c2.testBit j=true
 · have eq:=congrArg (fun n:Nat=>n.testBit j) bad
   simp only [Nat.testBit_and,yes,Bool.true_and] at eq;have locate {xs:List Nat} (ok:(c4.bad mode xs).testBit j=true) :
    ∃ v∈xs,(mask mode v).testBit j=true:=by
    induction xs with
    | nil=>simp [c4.bad] at ok
    | cons v vs ih =>
     rw [c4.bad,Nat.testBit_or,Bool.or_eq_true] at ok
     rcases ok with first|t
     · exact ⟨v,by simp,first⟩
     · obtain ⟨u,hu,ok⟩:=ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
   obtain ⟨v,hv,on⟩:=locate eq;simp [yes,cover v j hv on]
 · cases bx:c4.c2.testBit j <;> simp_all
def s5:List (Bool×Bool):=g0.flatMap (fun a=>g0.map (fun b=>(a,b)))
def r6:List (Bool×Bool):=g0.map (fun k=>(k,k))
def r3 (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):List State :=
 let tail:=rest ds a.1 b.1;let base:=l1 tail;let zm:=mask (inv==0) z;let nd:=b2 ws
 pairs.filterMap fun k =>
  if nd&&Nat.blt (bin+1) (p0 tail.length a.1 b.1 k.1 k.2) then none
  else if (c4.c2&&&k5 base zm a.2 b.2 k.1 k.2) != c4.c2 then none
  else some ⟨c9 ws z a.1 b.1 k.1 k.2,bin,inv⟩
theorem km {ws:List Nat} {bin inv a b z:Nat} {ka kb:Bool} {ps:List (Bool×Bool)} (mem:(ka,kb)∈ps) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (pos:b9 full b4 ⟨c9 ws z a b ka kb,bin,inv⟩):(⟨c9 ws z a b ka kb,bin,inv⟩:State)∈r3 ws bin inv (bank (inv==0) ws) (a,mask (inv==0) a) (b,mask (inv==0) b) z ps:=by
 apply List.mem_filterMap.mpr;refine ⟨(ka,kb),mem,?_⟩;simp only [r3]
 split
 next denied =>
  obtain ⟨nd,large⟩:=Bool.and_eq_true_iff.mp denied;have card:=dt pos;change (c9 ws z a b ka kb).toFinset.card<=bin+1 at card;rw [jb (d3 nd) ha hb fresh ka kb (inv==0)] at card;have greater:=y4 large;omega
 next good =>
  split
  next cut =>
   apply False.elim
   exact c4.hg (s:=⟨c9 ws z a b ka kb,bin,inv⟩) (jt (fun _ _ m h=>hf m h) cut) pos
  next=>rfl
def n7 (s:State):List State :=
 (if s.inv=0 then [] else
  let u:=s.inv-1;let ds:=bank (u==0) s.words
  ds.flatMap fun a =>
   let z:=b6 full a.1
   if d8 full s.words z then r3 s.words s.bin u ds a a z r6 else []) ++
 (if s.bin=0 then [] else
  let ds:=bank (s.inv==0) s.words
  ds.flatMap fun a=>ds.flatMap fun b =>
   if b.1<a.1 then g0.flatMap (fun op =>
    let z:=b5 full op a.1 b.1
    if d8 full s.words z then r3 s.words (s.bin-1) s.inv ds a b z s5 else []) else [])
theorem v0 {ws:List Nat} {z:Nat} (h:d8 full ws z=true):z∉ws:=by
 have:=(Bool.and_eq_true_iff.mp h).2
 simpa [List.contains_iff_mem] using this
theorem cn {ws:List Nat} (mode:Bool) {a:Nat} (ha:a∈ws):(a,mask mode a)∈bank mode ws :=
 List.mem_map.mpr ⟨a,ha,rfl⟩
theorem kd {s t:State} (member:t∈c3.n7 full s) (pos:b9 full b4 t):t∈n7 s:=by
 rcases List.mem_append.mp member with un|bi
 · apply List.mem_append_left
   by_cases zero:s.inv=0
   · simpa [zero] using un
   simp only [zero,ite_false] at un ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp un;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;apply List.mem_flatMap.mpr;refine ⟨(a,mask ((s.inv-1)==0) a),cn _ ha,?_⟩
   by_cases al:d8 full s.words (b6 full a)=true
   · simp only [al,ite_true] at h ⊢
     obtain ⟨k,hk,rfl⟩:=List.mem_map.mp h;exact km (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (v0 al) pos
   · simp [al] at h
 · apply List.mem_append_right
   by_cases zero:s.bin=0
   · simpa [zero] using bi
   simp only [zero,ite_false] at bi ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp bi;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp h;apply List.mem_flatMap.mpr;refine ⟨(a,mask (s.inv==0) a),cn _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),cn _ hb,?_⟩⟩
   by_cases ord:b<a
   · simp only [ord,ite_true] at h ⊢
     obtain ⟨op,hop,h⟩:=List.mem_flatMap.mp h;apply List.mem_flatMap.mpr;refine ⟨op,hop,?_⟩
     by_cases al:d8 full s.words (b5 full op a b)=true
     · simp only [al,ite_true] at h ⊢
       obtain ⟨ka,hka,h⟩:=List.mem_flatMap.mp h;obtain ⟨kb,hkb,rfl⟩:=List.mem_map.mp h;exact km (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (v0 al) pos
     · simp [al] at h
   · simp [ord] at h
theorem jn {s:State} (pos:b9 full b4 s):y2 b4 s=true\/∃ t∈n7 s,b9 full b4 t:=by
 rcases fb pos with done|⟨t,h,p⟩
 · exact Or.inl done
 · exact Or.inr ⟨t,kd h p,p⟩
def r9 (d:Nat) (conj:Bool) (a b:Nat):Nat :=
 match conj with | true=>Nat.land (Nat.land a b) d | false=>Nat.land (Nat.lor a b) d
theorem fp (d:Nat) (conj:Bool) (a b:Nat):r9 d conj a b=b5 d conj a b:=by
 cases conj <;> rfl
def q0 (d a:Nat):Nat:=Nat.xor d (Nat.land d a)
theorem dx (d a:Nat):q0 d a=b6 d a:=rfl
def x1 (mono:Bool) (pos neg:Nat):Nat :=
 match mono with | true=>Nat.xor pos (Nat.land pos neg) | false=>Nat.xor pos neg
theorem z8 (mono:Bool) (pos neg:Nat):x1 mono pos neg=m4 mono pos neg:=by
 cases mono <;> rfl
def jg (mode:Bool) (w:Nat):Nat:=x1 mode (c4.jx w) (c4.jy w)
theorem fm (mode:Bool) (w:Nat):jg mode w=mask mode w:=z8 mode _ _
def fw (mode:Bool):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,jg mode w) :: fw mode ws
theorem fv (mode:Bool) (ws:List Nat):fw mode ws=bank mode ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp [fw,bank,fm,ih]
def k4 (a b:Nat):List (Nat×Nat)->Nat×Nat
 | []=>(0,0)
 | p :: ps =>
  match Nat.beq p.1 a with
  | true=>k4 a b ps
  | false=>match Nat.beq p.1 b with
   | true=>k4 a b ps
   | false =>
    let (cnt,msk):=k4 a b ps
    (Nat.add cnt 1,Nat.lor p.2 msk)
theorem br (a b:Nat) (ds:List (Nat×Nat)):k4 a b ds=((rest ds a b).length,l1 (rest ds a b)):=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have ha:(p.1 != a) = !Nat.beq p.1 a:=rfl;have hb:(p.1 != b) = !Nat.beq p.1 b:=rfl;simp only [rest] at ih;simp only [k4,rest,List.filter_cons,ha,hb]
  cases Nat.beq p.1 a with
  | true=>simpa using ih
  | false =>
   cases Nat.beq p.1 b with
   | true=>simpa using ih
   | false =>
    simp only [Bool.not_false,Bool.and_self,ite_true,List.length_cons,l1,List.foldr_cons];rw [ih];rfl
def bt (pred:Bool) (x:Nat):=match pred with | true=>x | false=>0
theorem fk (pred:Bool) (x:Nat):bt pred x=w6 pred x:=by cases pred <;> rfl
def jm (n:Nat) (a b:Nat) (ka kb:Bool) :=
 Nat.add (Nat.add (Nat.add n 1) (ka&&(!Nat.beq a b||kb)).toNat) (kb && !Nat.beq a b).toNat
theorem hh (n a b:Nat) (ka kb:Bool):jm n a b ka kb=p0 n a b ka kb:=rfl
def v4 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 Nat.lor (Nat.lor (Nat.lor base zmask) (bt ka amask)) (bt kb bmask)
theorem cv (base zmask amask bmask:Nat) (ka kb:Bool):v4 base zmask amask bmask ka kb=k5 base zmask amask bmask ka kb:=by
 simp only [v4,k5,fk]; rfl
def v9:List (Bool×Bool):=[(false,false),(false,true),(true,false),(true,true)]
def x8:List (Bool×Bool):=[(false,false),(true,true)]
theorem cz:v9=s5:=rfl
theorem dv:x8=r6:=rfl
def k6 (st:Nat) (ws:List Nat) (bin inv tlen base zm:Nat) (a b:Nat×Nat) (z:Nat) (nd:Bool):List (Bool×Bool)->List State
 | []=>[]
 | k :: ks =>
  match nd&&Nat.blt (Nat.add bin 1) (jm tlen a.1 b.1 k.1 k.2) with
  | true=>k6 st ws bin inv tlen base zm a b z nd ks
  | false =>
   match Nat.beq (Nat.land st (v4 base zm a.2 b.2 k.1 k.2)) st with
   | false=>k6 st ws bin inv tlen base zm a b z nd ks
   | true=>⟨gl ws z a.1 b.1 k.1 k.2,bin,inv⟩ :: k6 st ws bin inv tlen base zm a b z nd ks
theorem dy (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):k6 c4.c2 ws bin inv (rest ds a.1 b.1).length (l1 (rest ds a.1 b.1)) (mask (inv==0) z) a b z (b2 ws) pairs=r3 ws bin inv ds a b z pairs:=by
 induction pairs with
 | nil=>rfl
 | cons k ks ih =>
  simp only [k6,r3,List.filterMap_cons,hh,cv,df] at ih ⊢
  cases h1:(b2 ws&&Nat.blt (bin+1) (p0 (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
  | true=>simpa [h1] using ih
  | false =>
   have hne:((c4.c2&&&k5 (l1 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2) != c4.c2) =
    !Nat.beq (Nat.land c4.c2 (k5 (l1 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.c2:=rfl
   cases h2:Nat.beq (Nat.land c4.c2 (k5 (l1 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.c2 with
   | false =>
    simp only [h2,hne,Bool.not_false,ite_true];exact ih
   | true =>
    simp only [h2,hne,Bool.not_true];exact congrArg _ ih
def y0 (st:Nat) (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (nd:Bool) (pairs:List (Bool×Bool)):List State :=
 let (tlen,base):=k4 a.1 b.1 ds;let zm:=jg (Nat.beq inv 0) z
 k6 st ws bin inv tlen base zm a b z nd pairs
theorem dd (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):y0 c4.c2 ws bin inv ds a b z (b2 ws) pairs=r3 ws bin inv ds a b z pairs:=by
 simp only [y0,br,fm];exact dy ws bin inv ds a b z pairs
theorem j9 {st:Nat} {ws:List Nat} {bin inv tlen base zm:Nat} {a b:Nat×Nat} {z:Nat} {nd:Bool} {pairs:List (Bool×Bool)} (hord:b2 ws=true) (hz:z∉ws):∀ t∈k6 st ws bin inv tlen base zm a b z nd pairs,b2 t.words=true:=by
 induction pairs with
 | nil=>intro t ht; cases ht
 | cons k ks ih =>
  intro t ht;simp only [k6] at ht
  split at ht
  · exact ih t ht
  · split at ht
    · exact ih t ht
    · cases List.mem_cons.mp ht with
      | inl e=>subst e; simpa [df] using bc hord hz
      | inr m=>exact ih t m
def n3 (st:Nat) (ws:List Nat) (bin u:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest =>
  let z:=q0 full a.1
  let cur:=match l3 full ws z with | true=>y0 st ws bin u ds a a z nd x8 | false=>[]
  cur++n3 st ws bin u nd ds rest
theorem dh (ws:List Nat) (bin u:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):n3 c4.c2 ws bin u (b2 ws) ds xs=xs.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then r3 ws bin u ds a a z r6 else []):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih =>
  show (match l3 full ws (q0 full a.1) with
   | true=>y0 c4.c2 ws bin u ds a a (q0 full a.1) (b2 ws) x8
   | false=>[])++n3 c4.c2 ws bin u (b2 ws) ds rest =
   (if d8 full ws (b6 full a.1) then r3 ws bin u ds a a (b6 full a.1) r6 else []) ++
   rest.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then r3 ws bin u ds a a z r6 else [])
  rw [dx,m6,dv,dd,ih]
  cases d8 full ws (b6 full a.1) <;> rfl
theorem s7 {st:Nat} {ws:List Nat} {bin u:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈n3 st ws bin u nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [n3,List.mem_append] at ht
  cases ht with
  | inl h1 =>
   cases hal:l3 full ws (q0 full a.1) with
   | false=>simp [hal] at h1
   | true =>
    simp only [hal] at h1;rw [m6] at hal;exact j9 hord (m8 hal) t h1
  | inr h2=>exact ih t h2
def n8 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)) (a:Nat×Nat):List (Nat×Nat)->List State
 | []=>[]
 | b :: rest =>
  match Nat.blt b.1 a.1 with
  | false=>n8 st ws b1 inv nd ds a rest
  | true =>
   let z0:=r9 full false a.1 b.1
   let c0:=match l3 full ws z0 with | true=>y0 st ws b1 inv ds a b z0 nd v9 | false=>[]
   let z1:=r9 full true a.1 b.1
   let c1:=match l3 full ws z1 with | true=>y0 st ws b1 inv ds a b z1 nd v9 | false=>[]
   c0++c1++n8 st ws b1 inv nd ds a rest
theorem ft (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (a:Nat×Nat) (xs:List (Nat×Nat)):n8 c4.c2 ws b1 inv (b2 ws) ds a xs=xs.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d8 full ws z then r3 ws b1 inv ds a b z s5 else []) else []):=by
 induction xs with
 | nil=>rfl
 | cons b rest ih =>
  simp only [n8,List.flatMap_cons,ih]
  cases hlt:Nat.blt b.1 a.1 with
  | false =>
   have hnlt:¬(b.1 < a.1):=fun h=>Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
   simp [hnlt]
  | true =>
   have hlt':b.1 < a.1:=y4 hlt;dsimp only
   simp only [hlt',ite_true,g0,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    fp,m6,cz,dd]
   cases d8 full ws (b5 full false a.1 b.1) <;> cases d8 full ws (b5 full true a.1 b.1) <;> simp [List.append_assoc]
theorem w2 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} {a:Nat×Nat} (hord:b2 ws=true):∀ t∈n8 st ws b1 inv nd ds a xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons b rest ih =>
  intro t ht;simp only [n8] at ht
  cases hlt:Nat.blt b.1 a.1 with
  | false=>simp only [hlt] at ht; exact ih t ht
  | true =>
   simp only [hlt,List.mem_append] at ht
   rcases ht with (h0 | h1) | h2
   · cases hal:l3 full ws (r9 full false a.1 b.1) with
     | false=>simp [hal] at h0
     | true =>
      simp only [hal] at h0;rw [m6] at hal;exact j9 hord (m8 hal) t h0
   · cases hal:l3 full ws (r9 full true a.1 b.1) with
     | false=>simp [hal] at h1
     | true =>
      simp only [hal] at h1;rw [m6] at hal;exact j9 hord (m8 hal) t h1
   · exact ih t h2
def q3 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest=>n8 st ws b1 inv nd ds a ds++q3 st ws b1 inv nd ds rest
theorem fs (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):q3 c4.c2 ws b1 inv (b2 ws) ds xs=xs.flatMap (fun a=>ds.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d8 full ws z then r3 ws b1 inv ds a b z s5 else []) else [])):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [q3,List.flatMap_cons,ft,ih]
theorem w1 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈q3 st ws b1 inv nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [q3,List.mem_append] at ht
  cases ht with
  | inl h1=>exact w2 hord t h1
  | inr h2=>exact ih t h2
def k7 (s:State):List State :=
 let st:=c4.c2;let nd:=b2 s.words
 (match s.inv with
  | 0=>[]
  | u+1 =>
   let ds:=fw (Nat.beq u 0) s.words
   n3 st s.words s.bin u nd ds ds) ++
 (match s.bin with
  | 0=>[]
  | b1+1 =>
   let ds:=fw (Nat.beq s.inv 0) s.words
   q3 st s.words b1 s.inv nd ds ds)
theorem ff (s:State):k7 s=n7 s:=by
 simp only [k7,n7];congr 1
 · cases hs:s.inv with
   | zero=>rfl
   | succ u =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,fv];exact dh s.words s.bin u (bank (u==0) s.words) (bank (u==0) s.words)
 · cases hs:s.bin with
   | zero=>rfl
   | succ b1 =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,fv];exact fs s.words b1 s.inv (bank (s.inv==0) s.words) (bank (s.inv==0) s.words)
theorem hn {s:State} (pos:b9 full b4 s):y2 b4 s=true\/∃ t∈k7 s,b9 full b4 t:=by
 rw [ff];exact jn pos
theorem t2 {s:State} (hord:b2 s.words=true):∀ t∈k7 s,b2 t.words=true:=by
 intro t ht;simp only [k7,List.mem_append] at ht
 cases ht with
 | inl h1 =>
  cases hs:s.inv with
  | zero=>simp [hs] at h1
  | succ u=>simp only [hs] at h1; exact s7 hord t h1
 | inr h2 =>
  cases hs:s.bin with
  | zero=>simp [hs] at h2
  | succ b1=>simp only [hs] at h2; exact w1 hord t h2
end b7.dg
namespace g1
open c3 b7 g8.f6
def kl (acc:Nat):List Nat->Nat
 | []=>acc
 | w :: ws=>kl (Nat.lor (Nat.shiftLeft acc 64) w) ws
def p (ws:List Nat):Nat:=kl 0 ws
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
structure gb where
 lengths:List Nat
 symbols:T8
def y8:Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>Nat.land v 63 :: y8 k (Nat.shiftRight v 6)
def l6 (pt:Nat) (pds:List (Nat×Nat)) (s:State) (code:Nat):Bool :=
 let tag:=Nat.land code 3
 match Nat.beq tag 1 with
 | true=>c4.l9 pt pds s.words (Nat.shiftRight code 2) s.bin
 | false =>
  match Nat.beq tag 3 with
  | true=>c4.m0 pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
   let p2:=Nat.shiftLeft 1 s.inv;let rs:=y8 (Nat.add p2 p2) (Nat.shiftRight code 2)
   x3 full s.words (rs.headD 0) rs.tail&&Nat.ble p2 (j3 b4 (rs.headD 0) rs.tail)
theorem j5 {pds:List (Nat×Nat)} {s:State} {code:Nat} (hv:c4.g7 pds) (hnd:b2 s.words=true) (pass:l6 c4.c5 pds s code=true):¬b9 full b4 s:=by
 unfold l6 at pass;dsimp only at pass
 split at pass
 · exact c4.t1 hv hnd pass
 · split at pass
   · exact c4.t4 hv hnd pass
   · rintro ⟨b,u,_,ufit,run⟩
     obtain ⟨chain,high⟩:=Bool.and_eq_true_iff.mp pass
     have hp2:Nat.shiftLeft 1 s.inv=2^s.inv:=by
      change 1<<<s.inv=2^s.inv;simp [Nat.shiftLeft_eq]
     rw [gm,hp2] at chain;rw [s8,hp2] at high;have lo:=kh high;have hi:=n1 run chain
     have le:2^u<=2^s.inv:=Nat.pow_le_pow_right (by decide) ufit
     exact Nat.not_lt.mpr (Nat.le_trans le lo) hi
def n4:List Nat->List Nat->Bool
 | [],[]=>true
 | a :: as,b :: bs=>Nat.beq a b&&n4 as bs
 | _,_=>false
theorem dz {xs ys:List Nat} (h:n4 xs ys=true):xs=ys:=by
 induction xs generalizing ys with
 | nil=>cases ys with | nil=>rfl | cons _ _=>simp [n4] at h
 | cons a as ih =>
  cases ys with
  | nil=>simp [n4] at h
  | cons b bs =>
   simp only [n4,Bool.and_eq_true] at h;rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def q8x (o:Option State) (t:State):Bool :=
 match o with
 | none=>false
 | some s=>Nat.beq s.bin t.bin&&Nat.beq s.inv t.inv&&n4 s.words t.words
theorem cw {o:Option State} {t:State} (h:q8x o t=true):o=some t:=by
 cases o with
 | none=>simp [q8x] at h
 | some s =>
  simp only [q8x,Bool.and_eq_true] at h;have hb:=Nat.eq_of_beq_eq_true h.1.1;have hu:=Nat.eq_of_beq_eq_true h.1.2;have hw:=dz h.2
  cases s; cases t; simp_all
def k1 (pt:Nat) (pds:List (Nat×Nat)) (syms:T8) (next:Nat->Option State) (split ebits emask:Nat):List State->Nat->Option Nat
 | [],s=>some s
 | t :: ts,s =>
  match Nat.beq (Nat.land s 1) 0 with
  | true =>
   match l6 pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
   | true=>k1 pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
   | false=>none
  | false =>
   match Nat.beq (Nat.land s 2) 0 with
   | true =>
    match l6 pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
    | true=>k1 pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
    | false=>none
   | false =>
    match Nat.beq (Nat.land s 4) 0 with
    | true =>
     match l6 pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
     | true=>k1 pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
     | false=>none
    | false =>
     let r:=Nat.shiftRight s 3;let code:=Nat.land r emask;let tail:=Nat.shiftRight r ebits
     match Nat.blt code split with
     | true =>
      match q8x (next code) t with
      | true=>k1 pt pds syms next split ebits emask ts tail
      | false=>none
     | false =>
      match l6 pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
      | true=>k1 pt pds syms next split ebits emask ts tail
      | false=>none
theorem cg {pds syms next split ebits emask ts s rest} (hv:c4.g7 pds) (hord:∀ t∈ts,b2 t.words=true) (later:∀ i t,next i=some t->¬b9 full b4 t) (ok:k1 c4.c5 pds syms next split ebits emask ts s=some rest):∀ t∈ts,¬b9 full b4 t:=by
 induction ts generalizing s with
 | nil=>simp
 | cons t ts ih =>
  have ht_ord:b2 t.words=true:=hord t (List.mem_cons_self ..)
  have hts_ord:∀ z∈ts,b2 z.words=true:=fun z hz=>hord z (List.mem_cons_of_mem _ hz)
  simp only [k1] at ok
  split at ok
  · split at ok
    · rename_i hcut
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h=>subst h; exact j5 hv ht_ord hcut
      | inr tail=>exact ih hts_ord ok _ tail
    · cases ok
  · split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h=>subst h; exact j5 hv ht_ord hcut
        | inr tail=>exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h=>subst h; exact j5 hv ht_ord hcut
          | inr tail=>exact ih hts_ord ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hfound
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h=>subst h; exact later _ _ (cw hfound)
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h=>subst h; exact j5 hv ht_ord hcut
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
theorem fj {pds syms next split ebits emask s code rest} (hv:c4.g7 pds) (hnd_s:b2 s.words=true) (past:∀ i t,next i=some t->¬b9 full b4 t) (hnd:y2 b4 s=false) (ok:k1 c4.c5 pds syms next split ebits emask (dg.k7 s) code=some rest):¬b9 full b4 s:=by
 intro run
 rcases dg.hn run with terminal | ⟨t,mem,r⟩
 · rw [terminal] at hnd; cases hnd
 · exact cg hv (dg.t2 hnd_s) past ok t mem r
end g1
namespace g1
open c3
def jk (dictionary:T8):Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>match Nat.beq v 0 with | true=>[] | false=>T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: jk dictionary k (Nat.shiftRight v 9)
def dc:List Nat->List Nat->List Nat
 | [],acc=>acc
 | w :: ws,acc=>m3 w (dc ws acc)
def fr (dict:T8) (total code:Nat):State :=
 let u:=Nat.land code 7;let xs:=c8 h5 (Nat.land (Nat.shiftRight code 3) 63)++jk dict 5 (Nat.shiftRight code 9)
 ⟨dc xs [],Nat.sub total u,u⟩
def g6 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬b9 full b4 t
theorem A {bank start a b} (x:g6 bank start a) (y:g6 bank (start+a) b):g6 bank start (a+b):=by
 intro i lo hi
 by_cases cut:i < start+a
 · exact x i lo cut
 · exact y i (by omega) (by omega)
theorem gh (_i:Nat) (_t:State) (h:(none:Option State)=some _t):¬b9 full b4 _t:=by contradiction
end g1
namespace g1
open c3 b7
def jj (pages:T8) (width i:Nat) :=
 let word:=T8.get pages (Nat.shiftRight i 4)
 Nat.land (Nat.shiftRight word (Nat.mul width (Nat.land i 15))) (Nat.sub (Nat.shiftLeft 1 width) 1)
def d2 (dict:T8) (total n width:Nat) (pages:T8) (i:Nat):Option State :=
 match Nat.blt i n with | true=>some (fr dict total (jj pages width i)) | false=>none
def x2 (pt:Nat) (syms:T8) (bank next:Nat->Option State) (split ebits emask:Nat):Nat->Nat->Nat->Bool
 | _,0,_=>true
 | start,len+1,code =>
  match bank start with
  | none=>false
  | some s =>
   match y2 b4 s with
   | true=>false
   | false =>
    match b2 s.words with
    | false=>false
    | true =>
     match k1 pt (c4.c7 s.words) syms next split ebits emask (dg.k7 s) code with
     | none=>false
     | some rest=>x2 pt syms bank next split ebits emask (start+1) len rest
def j7 (book:gb) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x2 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fd {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬b9 full b4 t) (pass:x2 c4.c5 syms bank next split ebits emask start len code=true):g6 bank start len:=by
 induction len generalizing start code with
 | zero=>intro i lo hi; omega
 | succ n ih =>
  simp only [x2] at pass
  cases e:bank start with
  | none=>simp [e] at pass
  | some t =>
   rw [e] at pass;dsimp only at pass
   cases hnd:y2 b4 t with
   | true=>simp [hnd] at pass
   | false =>
    rw [hnd] at pass;dsimp only at pass
    cases hord:b2 t.words with
    | false=>simp [hord] at pass
    | true =>
     rw [hord] at pass;dsimp only at pass
     cases he:k1 c4.c5 (c4.c7 t.words) syms next split ebits emask (dg.k7 t) code with
     | none=>simp [he] at pass
     | some rest =>
      rw [he] at pass;dsimp only at pass;intro i lo hi z get
      by_cases eq:i=start
      · subst i
        rw [e] at get;exact Option.some.inj get▸fj (c4.ch t.words) hord later hnd he
      · exact ih pass _ (by omega) (by omega) _ get
theorem d1 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬b9 full b4 t) (pass:j7 book bank next split ebits start len code=true):g6 bank start len :=
 fd later pass
theorem d0 {dict total n width pages} (safe:g6 (d2 dict total n width pages) 0 n):∀ i t,d2 dict total n width pages i=some t->¬b9 full b4 t:=by
 intro i t get
 cases h:Nat.blt i n with
 | true =>
  have hlt:=y4 h
  exact safe i (by omega) (by omega) _ get
 | false=>simp [d2,h] at get
end g1
end jr
open jr jr.c3 jr.g1
namespace r2
abbrev f8 (a b c d e g h i:Nat):T8:=N (L a) (L b) (L c) (L d) (L e) (L g) (L h) (L i)
abbrev q (w:List Nat):T8:=L (p w)
abbrev q8 (a b c d e g h i:List Nat):T8:=N (q a) (q b) (q c) (q d) (q e) (q g) (q h) (q i)
def B:gb:=⟨[],(N (N (f8 0x103 0x30d1410 0 0 0 0 0 0) (f8 0x17 0x510008 0 0 0 0 0 0) (f8 0xc7 0x5114d0 0 0 0 0 0 0) (f8 0xf 0x1cb2584 0 0 0 0 0 0) (f8 0x1410008 0x8a2084 0 0 0 0 0 0) (f8 0x57 0xba8a08 0 0 0 0 0 0) (f8 0x18b 0xd3 0 0 0 0 0 0) (L 0xa7)) (N (f8 0x83 0x25860a0 0 0 0 0 0 0) (f8 0x203 0x14b 0 0 0 0 0 0) (f8 0x53 0x263 0 0 0 0 0 0) (f8 0x2f 0x275c308 0 0 0 0 0 0) (f8 0x12b 0x1492084 0 0 0 0 0 0) (f8 0x207 0x278c388 0 0 0 0 0 0) (f8 0x14100a0 0x275c708 0 0 0 0 0 0) (L 0x11b)) (N (f8 0xc3 0x133 0 0 0 0 0 0) (f8 0x107 0xd9 0 0 0 0 0 0) (f8 0x13 0x15 0 0 0 0 0 0) (f8 0x187 0x375c308 0 0 0 0 0 0) (f8 0x97 0x14920a0 0 0 0 0 0 0) (f8 0x113 0x2faca08 0 0 0 0 0 0) (f8 0xa698e0 0x2fa8a08 0 0 0 0 0 0) (L 0x67)) (N (f8 0x43 0x4f 0 0 0 0 0 0) (f8 0x2b 0x5b 0 0 0 0 0 0) (f8 0x1c3 0xcb 0 0 0 0 0 0) (f8 0xa08010 0x375c510 0 0 0 0 0 0) (f8 0x93 0x29 0 0 0 0 0 0) (f8 0x278c34c 0x2fb8c10 0 0 0 0 0 0) (f8 0x223 0x2fac308 0 0 0 0 0 0) (L 0x8f)) (N (f8 0x183 0x308010 0 0 0 0 0 0) (f8 0x35d1410 0x127 0 0 0 0 0 0) (f8 0x27 0xa0834c 0 0 0 0 0 0) (f8 0x10b 0x1f 0 0 0 0 0 0) (f8 0x20b 0x2a3 0 0 0 0 0 0) (f8 0x8b 0x37cc308 0 0 0 0 0 0) (f8 0xcb2584 0x375c708 0 0 0 0 0 0) (L 0x4b)) (N (f8 0x23 0x6b 0 0 0 0 0 0) (f8 0x7 0x2c3 0 0 0 0 0 0) (f8 0x33 0x89 0 0 0 0 0 0) (f8 0xa3 0x193 0 0 0 0 0 0) (f8 0x123 0x186088 0 0 0 0 0 0) (f8 0xab 0x37 0 0 0 0 0 0) (L 0x10f) (L 0x213)) (N (f8 0x63 0x403 0 0 0 0 0 0) (f8 0x87 0xb3 0 0 0 0 0 0) (f8 0x143 0x147 0 0 0 0 0 0) (f8 0x117 0x1a3 0 0 0 0 0 0) (f8 0xe3 0x186090 0 0 0 0 0 0) (f8 0x283 0x73 0 0 0 0 0 0) (L 0x153) (L 0x243)) (N (f8 0x278c308 0x1b 0 0 0 0 0 0) (f8 0x303 0x155c718 0 0 0 0 0 0) (f8 0xb 0xa08184 0 0 0 0 0 0) (f8 0x47 0x34d1c4 0 0 0 0 0 0) (f8 0x2db0c10 0x308088 0 0 0 0 0 0) (f8 0x163 0x9b 0 0 0 0 0 0) (L 0x3759410) (L 0x383)))⟩
def E:T8:=(N (N (f8 0xffffffff 0xf000f000f000f000 0xf0f0a0a0f0f0a0a0 0xffffffff88888888 0x5050505ffffffff 0xff005500ff005500 0 0) (f8 0xffaaffaa00000000 0x55005500ff00ff 0xffccff00ffccff00 0xfcfcfcfc 0x5555555555005500 0xfff0fff0ff50ff50 0 0) (f8 0xff00ff00ff00ff 0xffffffffcccc0000 0x55005500ff00ff00 0x550000ffff0000 0xaaaa0000ffffffff 0xffffffff44444444 0 0) (f8 0xf0f0f0f0f0f0f0f 0xffccffccff00ff00 0xf0f0f0f0fcfcfcfc 0x555555555555ffff 0xafaaafaa00000000 0 0 0) (f8 0xffff000000000000 0xaaaaaaaa0000aaaa 0xffffffff0f0f0f0f 0xdddddddddddddddd 0xccddccdd00550055 0 0 0) (f8 0xf0f0f0f00000f0f0 0xaaffaaffaaffaaff 0x5550555055505550 0x303ffff 0xeeeeeeeeffffffff 0 0 0) (f8 0xf0a0f0a0f0a0f0a0 0xff00ff00ffaaffaa 0xf0f0000000000000 0xc0c0c0c0 0xf0f0f0f0fff0f0f0 0 0 0) (f8 0xfffffffff0f0f0f0 0xa0a0a0a0ffffa0a0 0xfcfcfcfcfcfc0000 0xffffcccc 0xf500f500f500f500 0 0 0)) (N (f8 0xffaaffaaffaaffaa 0xf0f0f0f000500050 0xf0f0f0f0fafafafa 0xffffffffa0a0a0a0 0xf000f00ff00ff00 0xff00ff00ffaaff00 0 0) (f8 0xfffafffafffafffa 0xeeeeeeeeeeeeeeee 0xff00ff 0xffccffcc 0x5f5a5f5afffafffa 0xffff000055550000 0 0) (f8 0xffffffff0000ffff 0x55555555 0x55555555ffff5555 0x55005500000000 0xaaaaaaaaeeeeaaaa 0xffffffff50505050 0 0) (f8 0xf0f00000f0f00000 0xfff0fff0ff00ff00 0xf0f0f0f0fff0fff0 0x5f5f5f5f00050055 0xbbbbbbbb33333333 0 0 0) (f8 0xffaaffaaff00ff00 0xaaaaaaaaaaaa0000 0xffffffff33333333 0xf0f0ffff0000ffff 0xdd00dd00dd00dd00 0 0 0) (f8 0xeeeeeeeecccccccc 0xf5f5f5f5f5f5f5f5 0x5555000055550000 0xf0fffff 0xf0f00000ffffffff 0 0 0) (f8 0xff00ff0000000000 0xffff0055ffff0055 0xf0f0c0c0f0f0c0c0 0xeeeeeeee 0xf0f0f0f0ffff0000 0 0 0) (f8 0xf0f0f0f050505050 0xa0f0a0f000500050 0xff00ff000000ff00 0xfffff0f0 0xf5f05500f5f05500 0 0 0)) (N (f8 0x5555555555555555 0xf0f0f0f0 0xf0f0f0f0fffafffa 0xffffffffaa00aa00 0xf0f0f0affffffaa 0xff00ff00ffccff00 0 0) (f8 0xa0a0a0a0a0a0a0a0 0xfcfcfcfccccccccc 0x3333ffff 0xffeeffee 0x88888888ffffffff 0xffff005500550055 0 0) (f8 0xffaaffaa 0x50005ffffffff 0xa0a0a0a0a0a0ffff 0x55005555555555 0xaaaaaaaafafaaaaa 0xffffffff55550000 0 0) (f8 0xfafafafafafafafa 0xffffccccffffcccc 0xf5f5f5f500000000 0xa0a0a0a0a0a0f0f0 0xcccc0000ffffffff 0 0 0) (f8 0x3333333333333333 0xf0f0f0f000000050 0x550055 0xf5f5f5f5f5f50000 0xddccddcc55005500 0 0 0) (f8 0xffccffccffccffcc 0xffaaffaaffffffff 0x8888888800000000 0x5555ffff 0xf0f0f0f00000ffff 0 0 0) (f8 0xffccffcccccccccc 0xffffff00 0xf0f0f000f0f0f000 0xf0a0f0a0 0xf0f0f0f0fffffffa 0 0 0) (f8 0xfffafffa00000000 0xaa00aa00aa00aa00 0xff00ff0055005500 0xf0fffffffff 0xf5f0f5f055005500 0 0 0)) (N (f8 0xffff0000 0x5500000055 0xff000000ff000000 0xffffffffaaaa0000 0xf0f5f5f0f0f5f5f 0xff00ff00fff0ff00 0 0) (f8 0xfff0fff0fff0fff0 0xfffafffafffffffa 0x55550000ffff 0x40004cccccccc 0xa0f0a0f000f000f0 0xffff555500000000 0 0) (f8 0x550055ffffffff 0xff00ff00 0xa0a0a0a0ffaaffaa 0x555055505550555 0xaaaaaaaaffaaaaaa 0xffffffffdddd0000 0 0) (f8 0xfcfcfcfcfcfcfcfc 0xfffff0f0fffff0f0 0xf5f5f5f555555555 0xa0a0a0a0fffaffaa 0xcccc4444cccc4444 0 0 0) (f8 0xff00ff00ffffff00 0xfaaafaaafaaafaaa 0x555500005555 0xff000000ffff0000 0xdddd0000dddd0000 0 0 0) (f8 0xcccc0000cccc0000 0xffeeffee00000000 0xaaaa000000000000 0x55ff55ff 0xf0f0f0f000f000f0 0 0 0) (f8 0xffffffaaffff0000 0x550000ffff 0xf0f5f0f5f0f5f0f5 0xfafafafa 0xf0f0f0f500000055 0 0 0) (f8 0xffffaaaaffff0000 0xaaffaaff00000000 0xfffafffaffaafffa 0x5555ffffffff 0xf5f0f5f0fffafffa 0 0 0)) (N (f8 0xffffffffffff0000 0xffffffff00550055 0xff88ff88ff88ff88 0xfffffffff0f00000 0x11111111ffffffff 0xff55ff5500000000 0 0) (f8 0xffff 0xffffaaaaffffaaaa 0xf000fffffffff 0x50000ffff0000 0xa0f0a0f0f0f0f0f0 0xffff555555555555 0 0) (f8 0xf0f0f0fffffffff 0xa0a0a0a0f0f0a0a0 0xa0f0a0f0a0f0a0f0 0xf0f0f0fffff0f0f 0xaaaaffff0000ffff 0 0 0) (f8 0xcccccccc00000000 0xffffff00ffff0000 0xfcfc0000fcfc0000 0xa0f5a0f5a0f5a0f5 0xcccccccc44444444 0 0 0) (f8 0xffffffff00000055 0xff00ff00ffffffff 0xffffffffffff 0xff50ff50ff50ff50 0xdddddddd00000000 0 0 0) (f8 0xf0f0f0f0f0f00000 0xffffccccffff0000 0xafaaafaaffaaffaa 0x5f5f5f5f 0xf0f0f0f050500000 0 0 0) (f8 0xa0a0a0a0ffffffff 0xf0f0000ffff 0xf5f0f5f0fff0fff0 0xfcfc0000 0xf0f5f0f500000000 0 0 0) (f8 0xffffffff55555555 0xaaffaaff00550055 0xffffaaaa00000000 0x550055005500ff 0xf5f5f0f055550000 0 0 0)) (N (f8 0xaaaaaaaa00000000 0xfcfcfcfcccccfcfc 0xffa0ffa0ffa0ffa0 0xfffffffffcfc0000 0x5555555500005555 0xff55ff55ff00ff00 0 0) (f8 0x55555555ffffffff 0xfffff0f0ffff0000 0xc0c0c0ccccccccc 0xf000f00ff00ff 0xa0f5a0f500000000 0xffff5555ffff5555 0 0) (f8 0xffff0000ffff 0xf5f0f5f0f5f0f5f0 0xaaaa0000ffff0000 0x4444444444444444 0xaafaaafa00500050 0 0 0) (f8 0xffffffaa 0xcccc0000 0xffaaffaaffaaff00 0xaaaaaaaaaaaaffff 0xccccccccffffcccc 0 0 0) (f8 0xaaaaaaaaffffffff 0xffaaffaaaaaaaaaa 0xf0fffff0f0fffff 0xff55ff55ff55ff55 0xdddddddd55555555 0 0 0) (f8 0xf0f0f0f0fffff0f0 0xffffffff55005500 0xc0c0c0c000000000 0x77777777 0xf0f0f0f0f0f0ffff 0 0 0) (f8 0xffeeffeeffeeffee 0xf0f0000ffff0000 0xfafafafa00000000 0xff000000 0xf0f5f0f500550055 0 0 0) (f8 0xaaaaaaaa 0xc0c0c0c0c0c0c0c0 0xffffcccc00000000 0x5f005f005f005f 0xf5f5f5f5f0f0f0f0 0 0 0)) (N (f8 0x55005500550055 0xfff0fff000000000 0xffaaff00ffaaff00 0xaaaa0000 0x5555555544444444 0xfff0ff00ffffff00 0 0) (f8 0xffffff00ffffff00 0x5f5f5f5fffffffff 0xf0f0f0f0f0fffff 0x110011ffffffff 0xa0f5a0f500550055 0xffffffff00500050 0 0) (f8 0xffeeffeecccccccc 0xaaaa0000aaaa0000 0xf0f00000ffff0000 0x55005500ffaaffaa 0xaaffaaff00ff00ff 0 0 0) (f8 0xffffffffaaaaaaaa 0x5f5f5f5f00000055 0xffff0000ffffffff 0xcccc0000ffff0000 0xccccffff0000ffff 0 0 0) (f8 0xffaaffaaffffffaa 0xffccffcc00000000 0x33330000ffff0000 0xfff0fff0fffffff0 0xddddddddcccccccc 0 0 0) (f8 0xffffffffff00ff00 0x44444444cccccccc 0xcccc000000000000 0x88888888 0xf0f0f0f0fafaf0f0 0 0 0) (f8 0x5555555500000000 0x5050505050505050 0xfcfcfcfc00000000 0xfff0fff0 0xf3f3f3f333333333 0 0 0) (f8 0x5f5f5f5f5f5f5f5f 0xcc00cc00cc00cc00 0xfffff0f000000000 0x30303030303ffff 0xfafafafafffffafa 0 0 0)) (N (f8 0xf0f0f0f000000000 0xffffffffffaaffaa 0xffaaffaa55005500 0xf0f00000 0x5555555550505050 0xfff0fff055505550 0 0) (f8 0xffffffaaffffffaa 0xfff0ff00fff0ff00 0xf5f0f5f0f5f0f5f 0x440044cccccccc 0xaa00aa00ffffffff 0xffffffff00ff00ff 0 0) (f8 0xaaaaaaaaffffaaaa 0xf0f0f0f0ffffffff 0xf0f0f0f030303030 0x5555555555550000 0xaaffaaffffffffff 0 0 0) (f8 0x5500550055005500 0xa0a0a0a0ffffffaa 0xffff5555ffff0000 0xccddccddccddccdd 0xccddccdd00000000 0 0 0) (f8 0xa0a0a0a000000000 0x50005000500050 0x33333333ffffffff 0xfffafffa00000050 0xdddddddddddd0000 0 0 0) (f8 0xcccccccc 0x55550000ffff0000 0xeeeeeeee00000000 0xa0a0a0a0 0xf0f0f0f0fcfcf0f0 0 0 0) (f8 0xffffffffcccccccc 0x8888888888888888 0xfcfcfcfcccccccdc 0xffffaaaa 0xf4f4f4f4f4f4f4f4 0 0 0) (f8 0xaaaaaaaaffaaffaa 0xccccccccffffffff 0xffffff0000000000 0x3030303ffffffff 0xfafafafaffffffff 0 0 0)))
def p8u4d0:=d2 E 12 1 9 (L 0x1fc)
def p8u4d1:=d2 E 11 7 15 (q [0xfec17dad7,0xb4776cf6e3f587f3])
def p8u4d2:=d2 E 10 25 24 (N (q [0x6403da6402da642d,0x5a64239a8c03ea8c,0x2ea8c2d6a8c23aa,0x8c33ca0c03f20c02,0xf20c2d720c23b20c,0x33d20c47e20001fa]) (q [0x97b,0x4087b0003fa0025,0x7b58037a58027a44,0x3ba4402ba442d3a]) Z Z Z Z Z Z)
def p8u4d3:=d2 E 9 22 33 (N (q [0x4402,0x41d001208ce800c,0x812b4c804085a002,0x419ad0023025aa30,0x810d40048476a00,0x604b90601021c80,0x1807e2004807720,0xc2201d8800000fe4,0x5f2000007f1]) (q [0x810f40000257a0,0x4bd0012009e8,0xb006f20044093a]) Z Z Z Z Z Z)
def p8u4d4:=d2 E 8 4 29 (q [0x24013c803025,0xc708812620040879])
def p9u3d0:=d2 E 12 1 9 (L 0x1fb)
def p9u3d1:=d2 E 11 21 15 (N (q [0x7ff6d7ec2fd8,0x5bb07f40be96fd2d,0x7a47f48ee99fd33d,0xa8ff51fa83fd07f2]) (q [0x43f,0xb16f647eddfd8dfb]) Z Z Z Z Z Z)
def p9u3d2:=d2 E 10 122 26 (q8 [0x308ee48,0x407f20501dc82007,0xf21d01fc80c6ff23,0xd01fc86807f20310,0x6c80c03f1030b7c4,0xc23f10308ec40c3,0x3f10311fc40007f9] [0x1f11faa8,0x847ea1a11fa80847,0xea0211ea814077a0,0x601fc87c07f2001b,0xfe8007bfa0201fc8,0x807b200106e80c0,0x3f90300be40c23f9] [0x210cf681,0x4335a1d0cf681833,0xda1f0cf6a8433da0,0x20cf6808339a1d11,0xfa80145fa2300fe4,0x8c02f92111fa8144,0x76a0811fa81847ea] [0x1100fe44,0x402f92108ee81423,0x3a0808ee87423ba0,0x608ee87c23ba1a08,0xee800d3ba050cde8,0x2033da0050fe8683,0x3da1900fe46402f9] [0x80b7e80,0x25fa1a0b5e85803,0xf91600be4202d7a1,0xd0b5e8182d7a1f0b,0x5e8482d7a00095e8,0x82d7a020b4e8580,0x3790608fe80823ba] [0x200ee80,0x87fa00187e8007d,0xfa00137e86802fa0,0x1023e804087a0200,0xbe80802ba0121be8,0x460fa011f3e8980,0x2fa0000fe4842d7a] [0x5014ec0,0x813bb02036cc080f,0xba0003ee88402fa0,0x500de814027a0800,0xbe87402fa0600be8,0x7c02fa00027e8040,0x97a00025e80803fa] [0x52fe8001b7a000a,0xfe80151fa00077e8,0xa5fa00537e8001,0x3fb02037cc000ffa])
def p9u3d3:=d2 E 9 201 33 (N (N (q [0x1406,0x1198900308ec5d01,0x8476218dc23b1f40,0x611d8b40308ec430,0x881f62000c0fb114,0x619b880a101fc40,0x5100fe2001407790,0xc03f8801f01fc4,0x100fe2000807b1]) (q [0xc,0x17c801f00be4000,0x812f2000803f9000,0x401dc8000095e800,0xa85bf2000053fa00,0x29ed000030fca1,0xb004f2405802f90,0x24017cac01021e4,0x52805f20001c57a]) Z Z Z Z Z Z) (N (q [0x6,0x3ef88003537c4034,0x80f62280c0371000,0x604f88601025c400,0x1812e2188003b100,0x643f88003187c40,0x194be2003807f12,0x616f8801201fc4,0x181fe3080c23b1]) (q [0x14c,0x17cc801020eae00,0x810b4c0040872480,0x2043c8401021e800,0x3805f21004083a08,0x2135d040700ae42,0x1300564008402f90,0xa01bc8005009e4,0x4005f2007402f9]) Z Z Z Z Z Z) (N (q [0x40,0x15c8001293e4007,0x5f2300c23f1080,0x611d8800003fe450,0x184672300c23b17c,0x611d8801103ee40,0x1f72000d4bf10,0x615f88003547c4,0x1300fe200e807d2]) (q [0x12,0x17d040600bc8001,0x12f4001c03f9140,0x4011d040900ae820,0x3005640008093a00,0x413dd040700ee40,0x380772000486f90,0x2307c80011f3e4,0x109b64009802f9]) Z Z Z Z Z Z) (N (q [0x812,0x3d900021bec8201,0x81f62000c41b1140,0x6013c8c0300bc5f0,0x1805e200dc02f900,0x7a017c8003025e42,0x1807e2100c03b10,0x4001dc8000297e4,0x3bf218040879]) (q [0x4,0x14dd0002076c8004,0x81f7410180fb2008,0xa02dd000503ce800,0x301f6401140fba00,0x407dc8000025e80,0x810f4000408f90,0x48049d002e02568,0xc012e400040879]) Z Z Z Z Z Z) (N (q [0x8c02,0x43c80a800be4000,0x4dfd4000235ea013,0x23e5000911fa820,0x308fc42808472a08,0x1223d5040611e880,0x1836f2000c6ff10,0x3aed003d01fc4,0x480fe428080732]) (q [0xed7a00,0x8ef5000053de80,0x1c2f40000dfea0,0x14fd0002077c8,0x301fe400081b3a]) Z Z Z Z Z Z) (q [0x1c,0x11dc801906de450c,0x804f2028402f9000,0x15fcb201023e590,0x810f2005402f900,0x3243ec80090cf682,0x3067a42808331a0,0x81219cd04060ce48,0x263b4028802f9]) (q [0x24,0x29d001200de520b,0x4f200480279082,0xc01bc841600ce400,0x836f200001b7900,0x1c11fc800908ee82,0x304764304402f90,0x82201dca201021e4,0x20880572005423b9]) (q [0x2a,0x16bc80008fde8000,0x456f400382d79005,0x216bd00290b56803,0x85ae40049753a00,0x2429bd001214d680,0x9186e400242d7a0,0x80c16b90012015e8,0x20485a7410182d32]))
def p9u3d4:=d2 E 8 130 42 (N (N (q [0x480302,0x4c401700c0951000,0x92025c400188009,0x31000003385c4000,0xcdfe100002901f,0xc40000a407d10074,0x308e4400280c0f3,0x100003703ec40228,0xc0fb100009801f4,0x400002407f1000a0,0x201cc400102407b1]) (L 0xe03fc40010380fb1) Z Z Z Z Z Z) (q [0x207,0x7c40000081db1004,0x1020e40001c002,0x7900006f00ba4004,0x80c23b100000603f,0xc40030440fb10000,0x503ce40000180fb,0x100004503ee40000,0xced710000034778,0x400000d4f7100000,0x3025c400000125f1]) (q [0x8e00,0xba400026002d9000,0xa7009e40000e807,0xd10000030a7c4001,0xc1b310004030a6,0xc400480c0fb1008a,0x201ec40000e802d,0x900120300bc40010,0xc097108120300ac,0x40010dc02b100040,0x3024c400100c27b1]) (q [0x246100,0x9c40090080279002,0x402008e400105827,0x39000012009e4000,0x81b390000110a6,0xe400103823b10012,0x1100ae420304402b,0x1082201020e40003,0x5402f9903201020e,0x580c804087101aa0,0x1021e40001d80279]) (q [0x6100,0xbc40000040879008,0xc290b5280002482d,0x71000012235a8009,0x118534a000012495,0xc40000502d790004,0xe0b5c4000048127,0xa0004140b4e40010,0x382d31002402048e,0x80092e8023900242,0x9009e40090a40259]) (q [0x242e00,0x9640090600271000,0xe01021e400005002,0xf9000404098e8022,0x80802b9080e01020,0xe400105002b90000,0x900be400101802f,0x1000a02008e40010,0x2402b900040600ac,0x400011853ca00002,0x900be40000a402d9]) (q [0x40102,0xe400100426b9001,0x20700ae420301c02,0xb1000407024e4000,0x1c27b90000020a6,0xe400001c09390000,0x1403ee40000980fb,0x100042600ac405d0,0x40839005201021e,0x4014804085900c20,0x1021c40090900239]) (q [0x221,0x66800001c1b39000,0xe03ec40001080f,0x9a00000903ee4001,0x180fb1000106025,0xc40120040839005c,0x10216400c004087,0x1000009021e80010,0x40879000c0700bc,0x400001c097900000,0xa7e4001024083a]))
def p9u3d5:=d2 E 7 20 43 (N (q [0xa010f20,0x44200a64011404,0x41c800105008390,0x461480592000012,0xa1e4004804141c8,0x91180269244614,0x80492002402098e4,0x88403c8800480,0xc087104090181062,0x4203e6401185,0x203e0802100c0f91]) (q [0x20204c72,0x1207020e401180,0x20434c6148040849]) Z Z Z Z Z Z)
def p10u2d0:=d2 E 12 1 9 (L 0x1fa)
def p10u2d1:=d2 E 11 36 17 (N (q [0xcfd,0x3ffe8aff4f7fa02f,0xd016e9fbf439fa0b,0xfd0dfe9e3f495fa0,0x1fc80be40ff207f1]) (q [0x2ffd,0x47e8e7f43bfa38f,0xd037e87ff509fa0f,0xfd0d7e973f459fa5,0xbfd2bfe937f483fa]) (q [0x2,0x1fd02fe816f465fa]) Z Z Z Z Z)
def p10u2d2:=d2 E 10 302 27 (N (N (q [0x2d80fe203557,0xc69c03f890407f10,0x600fe27f01fc4560,0x3f880c41f1018836,0x2e601fc4fc03f887,0x7f1019dfe26a01,0xfc406d6f8b8407f1]) (q [0x19005f22f00f,0xe45e017c82003f90,0x4005f23900fe4720,0x17c87403f90e805f,0x23800fe470017c81,0x803f903005f21f00,0xfe43e017ca1003f9]) (q [0x1901bf42f037,0xe87806bd000797a1,0x101bf400117e8440,0x6dd00045ba1501bd,0x400157a80c0efc80,0x1df90287ef41f03,0x7c83e067d07ca5f9]) Z Z Z Z Z) (N (q [0x1080fe20501f,0xc40a03b88c807f11,0x780fe20801fc4720,0x3f887407f11c00fe,0x2031bfc47a03f8a1,0x7f10780fe21a01,0xfc4b803f88b007f1]) (q [0x786ff400057,0xe800abfd00183fa0,0x2177405255e800b,0xfd0e095ea000dbf,0x42100fe442017c81,0x403f902806f20500,0xbe40a013c8c803f9]) (q [0x13af45a046,0xe8005add12c11ea0,0x12fd4080afe4001,0x5fc814737a1c823b,0x4050ede8da1dbd00,0xdb7a2c87774002c,0xee80a38bd0140d7a]) Z Z Z Z Z) (N (q [0x2b80fe24d01f,0xc48203fc83007f91,0x580ff27b01fc4040,0x3fc80807f10100f7,0x20201ec40620fc80,0xc41b90580fe21b01,0xfc4f003f892807f1]) (q [0xe023b4004ed,0xe8382cf501417fa0,0x282ef400147e800c,0x2fd03017da0102fe,0x40205ec80086dd00,0x7ff90286ff4050d,0xde800b6fd06c11da]) (q [0x2dfd0001bf90,0x28b6f405315e80a0,0xdbc8001b7900176f,0x40019fa80066fd00,0x115f902823f40504,0x5e89c08fd138117a]) Z Z Z Z Z) (N (q [0x280ff20501d,0xe46403fc8bc07f90,0x400ff23901fe43a0,0x3fc8e007f90300ff,0x20601fc43e03fc87,0xc07f1018dff23d01,0xfe41e03fc86807f9]) (q [0x1c80b74020ee,0xe87002dd0080dba0,0x101b641f016e8200,0x2dd00835ba010c77,0x40a016e86c02dd00,0x80fb90001f720057,0x7e80a1cbd0016ffa]) Z Z Z Z Z Z) (N (q [0x100572012a3,0xe4ca017c9f802f90,0xe005f20b00be4360,0x17c80486f92c005f,0x27800be494017c80,0x460f940005f2011f,0x3e44c017c88407f9]) (q [0x101bf402037,0xc81e02dd00835fa0,0xc7f40220ee8180,0x2dd0ac05ba0101ff,0x20003fe44202dd01,0x405ba0280a740204,0xee89002dd00811ba]) Z Z Z Z Z Z) (N (q [0x7805f21a00b,0xe4b8017c8b002f92,0xd805f25700be49a0,0x17c80408f900810f,0x29f00be482017c83,0x2f93f805f22b00,0xbe4f6017c80802f9]) (q [0x2832f40023f,0xe81808ed0300dfa0,0x7833740033fe8560,0x6fd00187fa1080bf,0x405015e80409fd00,0x13fa010cb742f01,0x6e80408fd0083bfa]) Z Z Z Z Z Z) (N (q [0x100772012a7,0xe4ca01fc9f803f90,0xe007f20b00fe4360,0x1fc80487f92c007f,0x27800fe49401fc80,0x461f940007f2011f,0x7e44c01fca1002f9]) (q [0xd0b2f40044e,0xe800befd16c11fa0,0x2cbf4052bde800a,0xcfd00189fa0021f7,0x4005efe89a08fd13,0x40df200207f40052,0x7e48206fd000c9fa]) Z Z Z Z Z Z) (N (q [0x7807f21a00f,0xe4b801fc8b003f92,0xd807f25700fe49a0,0x1fc80409f900812f,0x29f00fe48201fc83,0x3f93f807f22b00,0xfe4f601fc80803f9]) (q [0x14bf200607,0xe81e08fd03c0dfa0,0x2cff4050d5e8101,0xafd00163fa00317f,0x4500d6e80050dd00,0x17ffa2e023b40816,0x7e800affd000a3fa]) Z Z Z Z Z Z))
def p10u2d3:=d2 E 9 865 36 (N (N (q [0x400cefd10054807,0xf10039407f1029a8,0x7f1029a80771002,0x6c07f1079a807f10,0x4e407b1061a807d,0x11c00dade1005440,0x7f1004e007d102b8,0x407710049407f100,0x49007710048807b1]) (q [0xc41b10300c41,0xf1001b807f900158,0x7d90000807f1028,0xc41390300c41b10,0xf80c41b13700c41b,0x92b00c41990100c4,0x1b10000807b10282,0xc07f10282c077100,0xa007f10030807f1]) (q [0x25c02f90025c02,0x792c00408f92c004,0x8790116002b90d9,0x6002d93c00408790,0x21402b90042c02f,0x9250040879000d80,0x2f900005e4f90081,0x607900004bcf915,0x80460e90100460f9]) (q [0x2ac02f90030402,0xf90021403b902928,0x279002c002f91c1,0x2802e9000d803f90,0x280460790e80460e,0x90026403d902a000,0x2790007402f90037,0xc0379028047c7903,0x47cf10007c02f9]) (q [0x406802f9002c402,0xf90031402f900140,0x3b9002fc02f92e0,0x2002d9040b002f90,0x2bc02f90014402f,0x90022403b9002f80,0x2f92d82002f90295,0xc0279002b002f900,0x31002f90021c03b9]) (q [0x280fb9000d80f,0xb9011a40fb100084,0xfb9000140fb9000,0x140f39000200fb90,0xe40fb9000740fb,0x9000e00fb9000180,0xfb9000180fb10007,0xc0fb90001da5b900,0x1140fb9000680fb9]) (q [0x16c2bf90015c1b,0x7900001d7f900001,0xf9f9001342bf9001,0x341df10000209f90,0x2149f90001949f,0x1001041df9001900,0xdf200001a9f90003,0x1b79000011bf900,0x302bd90011c0cfa]) Z) (N (q [0xe80c41b1018dc41,0xb11e80c41b13700c,0x41b10d00c41b12b0,0xc419102b9807710,0x51407f1002b807f,0x1028700771002dc0,0x7f10e02007d10027,0x407710e0b007e102,0x80ceff10280cef71]) (q [0x1080807b10280807,0xb102808073101024,0x7b12400807b1010,0x2007b11c80807b10,0x107407b11c00807b,0x10100c6fb11e8080,0x7b10800807b10106,0x807b1010c407b105,0x807b11b00807b1]) (q [0x580408f90580408,0x790602c02d90102c,0x2f10102c02b1002,0x1802b9000d402f90,0x786c02f90d80408f,0x90d8040879000280,0x2f900005e8f90081,0x86790000590f901,0x486f90100486b9]) (q [0x30802f90602c03,0xd90102c03f10102c,0x3b10021803b9028,0x6c02f90286c02790,0x2d802f90d82002d,0x90786c03f9000280,0x3f90280486790400,0x486d902960027900,0x2002f90025c0379]) (q [0x1e0180279000f002,0x791101802f900088,0x2f91101802b9000,0x8802b91501802e90,0xa802e90009802f,0x90287c02790f8180,0x2f1000047cf90030,0x2f90782002f907,0x81802f9028680279]) (q [0x4015ba001b005,0xba1b0080db210808,0xfb9028080f39010,0x240fb9000240fb90,0x1200fb9010200fb,0x9010740fb9010180,0xfb9010180fb12280,0x80fb9000400fb901,0x680fb9000c40fb9]) (q [0x7c1df100014a5,0x7900018a5f1000f4,0xa4f900098a5f1000,0x3c2bf90003c1df90,0x681b79000682bf,0x900001d5f9001401,0x1ba00001f7f90017,0x2bd9000b02bf900,0x14410fa0000117f9]) Z) (N (q [0x53007f10050407,0xb10047007e102830,0x7710011c07f1060,0x2007d11e83007f10,0x783007b10000d53f,0x10019c07f11780c4,0x1b1001b807f10015,0x807d11080c41b102,0x80c41310400c41b1]) (q [0x2407f1010c807,0xb11780807b101020,0x7f10107407f11e8,0x807f10780807b10,0x106807f1000c407f,0x10110407b1060080,0x7b11580807b10280,0x807390102407b901,0x1807b10f80807b1]) (q [0x100426b93580802,0xb900810a87901004,0xa8b90026802d9001,0x2f90010002f10,0x390027932804087,0x90119402b93f0040,0x8790027402790e0b,0x2e90e00408f90e,0x408790000592f9]) (q [0x26803d90010003,0xf90010003f132818,0x2f9003900379011,0x9403b9002b802f90,0x28700279002dc02f,0x90e02002d9002740,0x3790e0b003e90000,0x193f90282c02f902,0x82c0279000a002f9]) (q [0x28740279001b403,0x790016403b936874,0x279001b402792c8,0x7402b90016402b90,0x28e002790000460f,0x9028180279190180,0x2f91781802f9000f,0x3790008803f900,0x8803b9000a803e9]) (q [0x10a80da2010181d,0xb1000081db100008,0xa5b90004013ba080,0x811ba080080db20,0x889b902808633,0xa010c40db2000092,0x1b902828053a000e,0xc05ba000ec04ba05,0x8119a050080db2]) (q [0x93b90001455,0x6a000f01d7900088,0x1df9000881db9000,0xa81de9000141d790,0xc81df9000bc1df,0x9000386ef900038e,0x1790003923f90003,0x923b900038dfe900,0x387df10007c1b79]) Z) (N (q [0x31407f12806807,0xb10014007b1002fc,0x7f12e02007d1040,0xb007f1002bc07f10,0x14407f10d0b0077,0x10022407b1002f80,0x7f12d82007f1002c,0x807f10280d557104,0xd55f10054c07f1]) (q [0x20407f12081807,0xf10019007f102830,0x7790011c07f9060,0x2007d90601807f10,0x783007b90019c07f,0x91581807f10030c0,0x7f10002407f90101,0x807f11080807f102,0x80807710102407f1]) (q [0x100408f90100408,0x79000c402f901004,0x26f90000426f9011,0x402b90600802b91,0x580802b90800802b,0x90106802b9010040,0x8b90100408394f80,0x802b9010c402b905,0x802b91b00802b9]) (q [0x1c80802b90107402,0xb91c00802b901018,0x3b10101802b9010,0x1802b10f80802b90,0x800803b901004093,0x9010c403b9050080,0x3b91b00803b90100,0x427b93580803b903,0x4a8f901004a9b9]) (q [0x19802f90282002,0xf902820027900138,0x3790016803b9001,0x2c03e92702002f92,0x7020027900138027,0x92d02002b9001680,0x2b92582002e90012,0xc02e9028e402791c,0x82002d90000486f9]) (q [0x1a008133a000d005,0x3a0b80813aa0005c,0x5aa000080db2010,0x2429b90000829b90,0x12013ba0000947b,0x90102410ba000082,0xbb9000081db90280,0x80d32010240db224,0x80db21e0080d32]) (q [0xe42bd9000741b,0x79000e01b7900018,0x1b79000cc0dea001,0x980df20001915f90,0x19197900001197,0x90001893f9000001,0x3fa0000093f91101,0x893b90001893b900,0x14453a0008893b9]) Z) (N (q [0x4f807f10049c07,0xf10052807f11eaec,0x7b1002ec07b11e8,0xe807d1000e807f10,0xe807d10047407f,0x1028f40771003000,0x7f10782007f1002c,0xc07f102868077104,0x6807f1002c407f1]) (q [0xc6ff10287c07,0x710300c6ef100280,0x7790007c07f1000,0xe807d90001807f10,0xf8f406f10782007f,0x90781807f10295c0,0x771002b007f10031,0x7f10021c07b100,0x2f407f12682007f1]) (q [0xc00408790c00408,0x714f804087920804,0x8790019002f9078,0x3002b90600408f90,0x6004087900005eef,0x93f8040879158040,0x8790000594f93d80,0x408790044002f907,0x80802b90106802f9]) (q [0x101802f10780803,0xb9010040979000c4,0x3f90110403b9060,0x803b91580803b91,0x80802b902808033,0x90280802b9028080,0x2390102403b90102,0x402b92400803b924,0x802b90102002b9]) (q [0x1281b79000020b,0xf900000d9fa000b4,0x3f9028b40379000,0x40979000b402f90,0x408f9028b4027,0x9029880279000040,0x879001740379000c,0xc03e90019803f900,0x1740279000cc02e9]) (q [0x180ff9000180f,0xf1001140ff90003c,0xfb9000680ff9001,0x40fb9000300fb90,0xac0fb9000080fb,0x9000081bb9028085,0xb3a02808c5320280,0x81b39000081b3910,0x80812ba02808133a]) (q [0xeb79000219d,0xb9000019db900014,0x976a001382bf9001,0x382b79001682bb90,0x12c2be9000142bf,0x9000142b7900054e,0xdf900054ed790005,0x605b90005487d900,0x551de9000e41b79]) Z) (N (q [0x27007f10000e11,0xf1028e407711c820,0x7d1028740771368,0x740771001b407712,0xc87407b10016407b,0x10049807f10000e0,0xff1028e007710280,0xc6f715000c6f7100,0x28007710051807f1]) (q [0x1740779000cc07,0xe90019807f102818,0x7711901807f1178,0x1807f11e01807710,0xf007711101807f,0x10008807f1110180,0x7b10008807b11501,0x807e1000a807e100,0xf407f10f81806f1]) (q [0x1200408b90009002,0xb91700408f917004,0x8d9000b802d90c0,0x408f10006002f10,0x811ec7912004087,0x9120040839008119,0x791700408791700,0x4085900810bc798f,0x40879008118e79]) (q [0x1581802f90030c02,0xf91080802f902808,0x379028080279000,0x2403f90102402f90,0x2402f9010c803b,0x9010c802b9178080,0x3b91780802b90102,0x2f90107402f901,0x1803f10101802f9]) (q [0x307fd9000087f,0xf1000087fb10006c,0x1bf90286c5b5a028,0x6c1b790006c1b790,0x203f90006c2bd,0x90786c11da000141,0x57a0000077fa0000,0x76fa0002811da00,0x3c15ba00001ddf9]) (q [0x780811ba0000121,0xf902830053a0011c,0x5ba06008119a060,0x80db20019c05ba1,0x58080db2000240ff,0x9010180ff1000840,0xff9000140f79000c,0x80fb9000bc0fb900,0x200ff9000740ff9]) (q [0x151f79000153d,0x3a00015b379000b4,0x1b79001881b79000,0x481b79000481a790,0x4b81b79003781b7,0x900001a7f9000201,0xbf9028201b790002,0x1b7900020ebf927,0x20eb7900020eb79]) Z) (N (q [0xb407f10000db1,0xf1028b407710280d,0xb171001740771000,0xcc07e10000e13f10,0x282007f102820077,0x12702007f1270200,0x7710013807712d02,0x7b10016807b125,0x82007e10012c07e1]) (q [0x5e0f9410047c,0xd90020802d900005,0xdef9132580279002,0x5802792689802f11,0x30040879001ac02f,0x90109802f1010980,0x2b90109802b10050,0x2f9004a402f902,0x8b40779029880771]) (q [0x22402b90046c02,0xf9002c802f900005,0xf2f90021c02b9004,0x4402f90020402f90,0x5f0f942004087,0x90780408790d0040,0x8792e00408791600,0x408792d80408792b,0x8040879268040879]) (q [0xf80408790001403,0x7902804087900014,0x279120040939170,0x409590c00409710,0x8402f92081802f,0x90019003f9028300,0x2790011c02f90602,0x2d90601802f907,0x83003b90019c02f9]) (q [0x9ff900001db,0xf902830175a02808,0x17720002c0ff1028,0x817b20280817320,0x102417b20000851b,0x20800817b2050081,0x7920102c0fb10002,0xc0fb100001fdb900,0x147ff9000147f79]) (q [0x29f90017405,0x3a000cc05aa000bc,0x13ba0000915b9000,0x2410fa000082bf90,0x81df9028080d7,0x2010c80db21e0080,0xd72010880db2010a,0x80de2010181df100,0x81df10003c13ba]) (L 0x11ff9) Z) (N (q [0x602c07d10021807,0xb10286c07f10286c,0x771002d807f10d8,0x2007d10786c07f10,0x2807f1002ac07f,0x10030407f1002140,0x7b1029280771002c,0x7f11c12807e100,0xd807f10053407f1]) (q [0x100460b90e00460,0xe900005e2f94c804,0x60d90026402d9250,0x460e90037c02794,0x408790120002b,0x9008107c79000058,0xef9060047cf90100,0x47cf9010047cb938,0x8047cb9001c402b9]) (q [0x1c403b90020803,0xd902898027900018,0x2f90f89802f1002,0x580379001ac03f90,0x109803f10109803b,0x1002cc02f900004e,0x6f92806802b90014,0x2b9004a802f900,0x5f4f90d0b00279]) (q [0x2f402f92682002,0xf92681802f100204,0x3f9108040879040,0x408f90009003b90,0xb803d90006003f,0x1190040879178040,0x8790400408791c80,0x408790e80408791c,0x40879030040879]) (q [0x1c80fb90001cd1,0xb9002d00fb900380,0xfb9001a40fb9001,0xa40fb100001737a0,0x701b790000201f,0x9000702bd9000018,0xd7a0e02059ca0014,0x439ea0002c1bf902,0x82c1b790002c1b79]) (q [0x301df90783011,0x9a078300dba000ac,0x1df900001d9f9000,0x81b79000080df20,0x829f90008412f,0xa00014137a000d01,0x37a0008813ba0005,0xc13ea000002fea00,0x813ba0002429f9]) Z Z))
def p10u2d4:=d2 E 8 626 45 (N (N (q [0x1b,0x8ac03c880000b901,0xdc400006300ee21c,0x40b007c10014438,0x3f08145a033bd44,0x1d00fa200728,0x2007d100001c603f,0x88000ae301dc4000,0xf4d80fe205061a80,0x751000313603e883,0xc186a01e44000094,0xee200005500771]) (q [0x1202,0xc02041c860160102,0x1c4007900810f20c,0x580408590102c02,0x438840040b00ac4,0x40b008116202058,0x408310500816014,0x8808160109ac4008,0x6008107200000d40,0x8f9000006a043c80,0x43500ac4001b00,0x9cdf20f0d8040879]) (q [0x500,0x810014c828040600,0xac40010050077200,0x3600802b91b0080c,0x1588140401098e4,0x90084d7202030,0x426b10000808139,0xc800040900ae4d60,0x203005620011004a,0x8b90002402545c80,0x800600bc4046503,0x56200002e40279]) (q [0x4,0x8160d3c800009306,0xde4000c05836b200,0x102c1b710001416,0x7b8800040b06ec4,0xa02058366200010,0x2c1b31000081614d,0x8800000227ec4001,0x482f6400080085,0x1b2000081644d881,0x4140205c48000a01,0xa32400080281792]) (q [0x812749c80000023a,0x4e400340b80a5400,0x285c052a0000004,0xed880068020a4e4,0x17010535200108,0x828b90001404149,0xc800041468ce4000,0xa04f720001051a,0x1a90000a3014d880,0x480a6e4000004,0xa8f72000102028b9]) Z Z Z) (N (q [0x1,0x47403a88001e9c01,0xfc400500400f6200,0x2882006f1000027a,0x3f8800012d01fc4,0xc4e00fa200005,0x2007f1000307403e,0x883c180801e44000,0x501aa6e2000400d5,0x3d1000027603d880,0x12301ec4003a01,0x8832200004e807b1]) (q [0xd,0x802135c809060109,0xa640002418053202,0x2000426b13580802,0x41c80802042a0e4,0x9a00810b200012,0x6802990010002043,0xc8008001021c4046,0x500810721c160040,0x8691207002041c87,0x2042f1a4381800,0x810e20000005ea79]) (q [0x2400,0x80c01588f0040600,0x8c4042a030054200,0x109802b10004012,0x15c840040800ae4,0x2002030056200000,0x83db90102402041,0xc9200401020e4040,0x6008106200028080,0x2390280862011c80,0x8620600ac40a0a01,0x472001d80802b9]) (q [0x29e07dc8000ab403,0xce400009a81f7200,0x5a0180fb10000240,0x7dc801c00603ec4,0x3e01f7200348,0x180fb1000012a07c,0xc800007c03ec4000,0x4a81f220000001f,0xf790000000e9bc80,0x382c0af2400510e,0x2194000007117e9]) (q [0x8407ec800000603,0xfc4000f0401f7200,0x28300f39000008e,0x7dc800180803e64,0xc0301f6200001,0x9c0fb9000ac0c07d,0x88000a0247ce4000,0x5013666200010b41,0xb3900008c40d9880,0x2402068e400026f,0x366200010241b39]) Z Z Z) (N (q [0x1b,0x80403d8800045601,0xe4400050100e6200,0x102407b10283016,0x3a8814362d01d44,0x1e1b0400fa200028,0x280771000007603f,0x8800003b01bc4000,0xa0400fa200078280,0x7b100000d803f880,0xa4b01d8400bb1d,0xf2200a48e807d1]) (q [0x41e5c840040102,0xe44e02008107200,0x138040839010b802,0x40c8083001020c4,0x431008107200080,0x2802b90500802045,0xc8280401020e46c0,0x2008107200010059,0x6b90000808135c80,0x80204098e4000202,0x4c72000500426b9]) (q [0x600,0x810014c830040600,0xac4006701005722b,0x101802b1028085a,0x11c8140462008c4,0x2008107205010,0x2402390005c0401d,0x48d00409008e4003,0x4010047217010240,0x2a90005c04015480,0x900900ae40a0203,0x462020481802b1]) (q [0xa,0x80c07d0800fa0603,0xec400003e81f6200,0x301da5b10011484,0x7cc800004203ee4,0x2101f3200000,0x180fb1000148a079,0xc8008a0603ec4007,0x20401f7200390180,0xfb1001c834079c80,0xa07344e4000803,0x9a332000301cd1b1]) (q [0x1e14dc8001e0904,0x2e8000f010577200,0x60081b390000004,0x8ddc80018020ae64,0x47010196400060,0x81db1000ac040ed,0x8800005d03ce4000,0x1981f5200028180,0xf71000c80c07d880,0x780603dc4002203,0x1f6200150180fe1]) Z Z Z) (N (q [0x800,0x81003d8814043101,0xcc40a0a0100e6200,0x1d80807b1000ec04,0x358828040801e44,0x100500f6200360,0x807b1000011003f,0x8800ac0601f44000,0x480fe2004400c4,0x1b1000011003d895,0x80c0310644006e2b,0xf32000480c41b1]) (q [0x780,0x802041c8004e0102,0x1e40424008107202,0x1700408590106002,0x4388006201021e4,0x20204cf200000,0x1026790000802135,0xc8088201020e4180,0x200811720c010040,0x8390003002135c8a,0xc0401020e4000200,0xb297200010043cb9]) (q [0x17,0x404011c800660200,0xaa4002f048057205,0x10180271010c80c,0x1588f00406009c4,0x422030056202150,0x1802e10003c12015,0xc83c040800ae4000,0x900810f202190040,0x8391780802041c80,0x80c01021c40a0c01,0x472002380802b9]) (q [0x76075c800140803,0xe64000a0301f6200,0x1b00fb9000d80c,0x7d8800126903ec4,0x23e01f6200012,0x540f91000029607d,0xc8000a2d03ce4000,0x53101e6200004d80,0xfb9000024207dc80,0x7d03ee4000503,0x1e62001e0180f31]) (q [0x5e14dc800000945,0x6e4000004051f200,0x242af9000080c,0xdb8800660203688,0x203232e200010,0x1893b1000f0040eb,0x88000422076c4000,0x21503bc200028081,0xd7100008640ed880,0x40e385c4000207,0x247620001038dfe1]) Z Z Z) (N (q [0x11,0xc0403d8830040801,0xe4400670100f6205,0x10b407311080812,0x358814040901cc4,0x68020480e62001a0,0x807310b8081203d,0x8002e0201e84004,0x80480f6202048200,0x6b10028004039880,0x48801ec400021d,0xf22000802407b1]) (q [0x15,0x402043c89c300102,0x1c44e18008106224,0xc00408310c15402,0x438cfc3001021c4,0x5c1800810e22e0c0,0x4085100060025e3,0x8800c801021e4000,0xc009cd720f060040,0x8390609002041c83,0x3001021e4181800,0x810e20001004e6b9]) (q [0xb,0x402043c890100102,0xe4000517004b208,0xc00408710001430,0x138800c80600bc4,0x1e0c04005320f060,0x1802b90000802043,0xc8000a09009e4000,0xb807d2001a0240,0x2790008812015c80,0x2e0900ba400000b,0x805d2001980803a9]) (q [0x2,0x410075c814040603,0xcc400090301f6200,0x240180fb11e0080c,0x798808540603e84,0x23e81f6200000,0x240fb9000088407c,0xc800040603ec4001,0x401f7200080180,0xfb10001462079c80,0x620603ec4000505,0x1e7200000ec0fb9]) (q [0x3,0xc180edc800000207,0x7c4000004836f200,0x24e9790000012,0x49dc80000340bda8,0x285ed400000,0xd02979000004414d,0xc80000170a7a4000,0x10851f200000142,0x9790000028d1bc80,0x20a6e400000a,0x153720000051a1e9]) Z Z Z) (N (q [0x783,0x1003cc83c180601,0xec400210480de200,0x28240771000d012,0x3b8800440901ec4,0x170480fc200000,0x5c07e10017404039,0x8800660201e84002,0xf0480f6200048200,0x6f1000087403e880,0x1e0901ec41e0204,0xf6205060080731]) (q [0xb,0x802042c800300102,0x1c4013100810b200,0x8a00408717389002,0x41c89c4801020e4,0x144008107200898,0x40871120b802041,0xc8905c0102064002,0x4009787200a18040,0x839004c002042c80,0x22401021c4014200,0x8107200978040859]) (q [0xc,0xc0c0174800cc0600,0xbc40005110047200,0x28a802690014010,0x15c800480800ae4,0x80c005e200198,0x408690019802043,0xc800b401020e4004,0xb00810d200990040,0x8790016402041c80,0x4401021e4002200,0x8107200150040869]) (q [0x4535c80014020a,0xe64003b010196400,0x50081db10004014,0x8cd000200a036c8,0x51137200000,0x99fb9000d8040ed,0x8800420903ae4000,0x50481e72001a0240,0xf390000068079c80,0x2e0903ea400000b,0x81f5200001140fb9]) (q [0xa499c800015024,0xee4000015036d200,0xcc1de900000cc,0xef880000b507764,0xb5072473200001,0xc41db100000a015d,0xc80000510abe4000,0x422df200001901,0xdf1000000cd4f880,0x646be4000023,0x839f200078302b99]) Z Z Z) (N (q [0x26,0x402042c8006c0118,0x3a40071008107200,0x4100408590000002,0x43c800d601021e4,0x42600810e202132,0x5802310109802041,0x8800044000ac4042,0x60084d620002a780,0x731000cc0c03f080,0xa2201cc4000515,0xec2002381806f1]) (q [0x3,0xc1401dc800006c00,0xbe40059008c15200,0x3881802b10001504,0x12c800000900be4,0x203005e205010,0x980231010244c015,0x8800040600ac4000,0x2200076200280040,0x8390022402041c80,0x10e01020e4008100,0x810f200120040839]) (q [0x8123fd880020021f,0xec4000a010ff2200,0x286d1f590006c5a,0xdac800241b069e4,0xf0d857b200000,0x281b79000000053f,0xc800003b29be4000,0x14df200000282,0xbd90003c1408cd00,0x67fe400054f,0x472000292c0269]) (q [0x2014dc800200904,0x2e80010010577200,0x80081db10000012,0x44dc8000408226e4,0x2031136200000,0x9405b9000004a025,0xc800043106ce4000,0x21883b6200028092,0x139000080c90d880,0x140206ce4000001,0x14f72001d808a6b9]) (q [0x520dbc800002906,0xd64000030836e200,0x90a41a790004852,0xd2c8002461069c4,0x6d836f200090,0x201a7900002560db,0xc80000e23ade4000,0x25836d200002b42,0xbb1000000cd3f880,0xa7e400008b,0x9277200000881b39]) Z Z Z) (N (q [0x1206,0xc02043c890360102,0xe4361800810e200,0x782802b90002802,0x47c8001401021e4,0x20990d7200010,0x5e6b90051d2e011,0xc890b001020e4b01,0x800810e200428040,0x839000d802043c8a,0xc0401182a46c0200,0x8c152000e004bce9]) (q [0x18c013c870102c00,0xb2400510e005d205,0x602c02590280816,0x138814040b00ac4,0xa02058046202048,0x2c02b10000850015,0x8840040b00ec4140,0x20580722050d8b40,0x2590786c10016c80,0xa0a009e400001d,0x805f2000502002d9]) (q [0x280,0x8160798800120b03,0xec400021401f6200,0x802c0fb10002816,0x7c88000a0b03ec4,0x50581e6200000,0xa00fb1001141607d,0x8800e40b03ec4000,0xb039a32200003740,0xfb100014183fac80,0xa021fdc4000501,0xff6200028087f31]) (q [0x812155c800040606,0xcc400170101b4400,0x101829b1000080c,0xa3d88000406464c4,0x3c0103a6200010,0xa81da100014040e9,0x88000409076c4004,0x80103b6200010386,0xeb1000081c709880,0x40e6bec4000007,0x35f620001038dfa1]) (q [0x2,0xbf67200002781b39]) Z Z Z))
def p10u2d5:=d2 E 7 189 52 (N (N (q [0xf050040839000,0xa120040839000a0c,0x40871000220004,0x83100001a05c076,0x100000285c076100,0xf0482006b100340,0xb808072100050b80,0x8072100100482006,0xb100100502007910,0x441580791000f,0x50200791000f062,0x70079100510e0200,0x6c1000f0626c0791]) (q [0x9414b9000,0x1a05c0f29000002,0x85c0f2900000b818,0xfa10000011e80f9,0x100001d8180eb100,0x49f00eb100000,0x4a540f910000001e,0x80f990000031e80f,0x910000151f40fa10,0x1e80fb10000,0x1e80f910000210,0xa00f910000029080,0xf190000210180f91]) Z Z Z Z Z Z) (N (q [0x23c8040831001,0x502c0291140205,0x8040891140205804,0x81100020581026b,0x1000205810263100,0xa05804269100001,0x20d4083900000c0d,0x408710010010d402,0xb10000010d408b10,0x10d40831000a,0x10d402910000012,0x5002b1004c120040,0x839000005004e6b9]) (q [0x482088b9000,0xa69b9000012,0x80810b9000000094,0x12b9000012808c6b,0x9000012808c69900,0x128080cb100000,0x114d9a3900000114,0xd98a9000001018a6,0xb100001d8081cb10,0x80282b990000,0x80281db10000050,0x2089990000050188,0x9b100000009415b9]) Z Z Z Z Z Z) (N (q [0x2170102619000,0x20c0102631000001,0x780839000005010,0x26b9000005010263,0x900001b010263900,0x241810261900022,0x10263100024190,0x29100240e004bc,0x29001c0c004bc610,0x2058043cb10000,0x102c3cb12002058,0x408314e02058040,0x8310027058040831]) (q [0x78242ab9000,0x10191ab1000023,0x8081cb1000019818,0xfa10000238180eb,0x100000136c1b3100,0xb808e92900000,0xb8081b290000011f,0x28b100000010029,0xb100000143429910,0xb8081da10000,0x14f01d910000080,0x2028b90000080242,0xab900000000a07b9]) Z Z Z Z Z Z) (N (q [0x18270c0040831000,0x10102639000c13,0x804083918020c004,0x831000006010263,0x90000014cc3c9900,0x4c13804083900001,0x3878083900022a80,0x408310000050043c,0xb90000000283cb90,0x10050040839000a,0x13804083914020c0,0x408310000010119,0x6390000138102639]) (q [0x118,0x1b690000230a41b4,0x90000091181a6900,0x12230a41a4900005,0x6c642ab10000052b,0x42b9100000043093,0x990000004b093990,0x5ce9690000,0x5c1b690000198,0x81da10000012d41,0xd9100000782028b9]) Z Z Z Z Z Z) (q [0xb80426a9000,0x48102639000203,0x10263100100482c,0x2b10010010a002b,0x100000102c3db10a,0xa0102c0211000a0,0x10a0029100100502,0xc0391000f0502002,0x9900000490002b10,0xe71380408399827,0xc004083100270c0,0x78083100272a8040,0x831004c0c0040871]) (q [0x78282b99000,0x285c026900001a,0x5c0269003301018,0x2a100000b804086,0x9003301004082900,0x50b808022900340,0xb808022900170101,0x802a10000000243c,0xb90000010203cb90,0x10183cb10017,0x100408290010050,0x2002990010050180,0x2b10000000283db9]) (q [0x502c8991000,0x80a00fb1000505,0x2c0f110000050a0,0xf9100000043c0fb,0x100002102c0f9100,0x390a00fb100050,0x581cd11100001401,0xcd191000002b740f,0x310000004380fb10,0x80247fb10005,0x50087f110000080,0x287f9100000014d9,0xa7900000014d98e9]) (q [0x4580fb1000,0x1080f99000028,0x8702ac900000e021,0x16c9000000049267,0x900120102c1a3100,0x124c1b3100000,0x802c29b100000800,0x89fb100000482c89,0xb10000010a089b10,0x1280817b10000,0x1280816b1000a010,0x2c1b110000050089,0xf910000080285192]))
def p10u2d6:=d2 E 6 52 52 (N (q [0x200a058040811142,0x705804081114023c,0x804081100023c810,0x2631000205878083,0x1000a05810269100,0xa05810261100000,0x118002b10010010d,0x408310027010d408,0x310000138d408310,0x10050d40291000a,0x10d40891000a010,0xd408110000012500,0x8310000052500291]) (q [0x10050a00291000,0x502c3d91004c0c,0x78083198272a804,0x81100272a878083,0x1000026078083914,0x22a804081100022,0xa8102631000a0c01,0x263100000507808,0x3900024190008110,0x11803cb19827,0x580408110027058,0x780831000a058043,0xc9100000502c3c91]) (q [0x95d0b9000,0x12828c699000012,0x8280cb1000009009,0x263100000113c89b,0x250118c169100,0x1280850b100000,0xa159100000802,0x89f910000050a089,0x9100001282817910,0x1282816910000,0x50203c990000050,0x183cb100000b8102,0x6290000010a03cb1]) (q [0x12af0c6990025012,0xe0c68900250118c5,0x910000128281099]) Z Z Z Z)
def p10u2d7:=d2 E 5 24 43 (N (q [0x98550f010220,0x4dc020c4515408,0x1308800117c3cb09,0x80b0f01022001460,0xf24451e40813088,0xa05878081100022f,0x80561304e3502044,0x9cc00418800518,0x291200a1a81022,0x284e35020440008c,0x41880052500811]) (q [0x255e,0xa1229404b814205,0x2808c64f48001280,0x89eb0000a2791320,0x4ae805a4400941,0x4284880050a03c91]) Z Z Z Z Z Z)
def p10u2d8:=d2 E 4 11 42 (q [0x12,0xaf09e909404b827a,0x128289e900004,0xda020c0005370081,0x100145f0f2400261,0x800811004e5f020c,0x517c029000045,0xf020c00051800811])
def p10u2d9:=d2 E 3 3 34 (q [0x536808109,0x85f02040517c0810])
namespace Cp8u4d4
def R:=j7 B p8u4d4 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p8u4d4 i n:=d1 gh ok
theorem a0:R 0 4 (p [0x272252c2644,0xc000020000000000,0x28ab2cb644952a1,0x72390a4a49244a49,0x244a396596c4a291,0x1651724514924908,0xd25aa4884461a2c3,0x4000000800000004])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d4 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp8u4d4
namespace Cp8u4d3
def R:=j7 B p8u4d3 p8u4d4 4 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p8u4d3 i n:=d1 Cp8u4d4.safe ok
theorem a0:Q 0 [0x5c,0x8e40502a20000000,0x220004b00001a383,0x44c68bac060744d2,0x5dae5756143a2e75,0x410410000000003,0xa69badad9c19a6b2,0xbb34d4515965b00d,0x148a94b62e5cd0d2,0x492492a1a543a476,0x3c1ba9ba47689a3,0xb1d8144b4e585028,0x2c00000000000580,0x2c9c1b3db6476c,0x81e91d82c760062e,0x1400c50031420820,0x8000060000003b1d,0x84c76b3c1a29b098,0xec2668a2acb2db52,0x5228527642929249,0x129244a50c649b4a,0x6e18e1a49a051a24,0xb0d0000002000010,0x218d9ed8263040,0xf0d9a300b1702d00,0x58b8508208200005,0x80000012693a334d,0x9a6c95d9268a2ac,0xb2d91254a85c8e42,0x9292491292491320,0x6883d11dc31c3495,0xd844648a58680000,0x10000000080375b,0x23b04c6081e05e40,0xc13892456194e805,0x411411402a4b2489,0x817448000d400402,0x2080082082044,0x5c8ac2e450410410,0x7400000485c98,0x1babb098ec95d926,0x8d76a8a8c10d2208,0x6910cad432914964,0x925aa20f4e800003,0x5008000d40218600,0x2290080413892456,0x194e805411411402,0xa4b0c8986a240000,0x8010080008200208,0x208cbb24261300f1,0x9663319c75660208,0x20832492228a8c19,0x2490905124925124,0x9041041071064924]:=by decide +kernel
theorem a1:R 16 6 (p [0x111868b0d0000,0x200000001006eb,0x6476098c181c3607,0xc222e45614222841,0x41000000b000009,0x3490f9a684c7649a,0x4aec5156596c892a,0x542a149429292491,0x292491300e69a88e,0xe1b02e49a09c894b,0x991300000800000,0x403eb6b0477,0x34720649b91c8821,0xa4402a005400a260,0x7c7230d1246e6400,0x6864000410010,0x41232c4472cb2d89,0x45222ca2e48a2924,0x9248a5aa48a2eb01,0xe0cd34460f34d34d])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d3 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (s a1))
end Cp8u4d3
namespace Cp8u4d2
def R:=j7 B p8u4d2 p8u4d3 22 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p8u4d2 i n:=d1 Cp8u4d3.safe ok
theorem a0:Q 0 [0x13c13,0x45ee1148805400a8,0x15072b0c32a1d26,0xf448004000201000,0x10400410410163b0,0x5e0c1ed823b042e8,0xa28a20a20a20b33c,0x451059c5145d4410,0x4104104104104104,0x763bc1e0c57db198,0xec660f1dc28a28a3,0x4d2ca2ed0cbe0a20,0xb38b28ba13041041,0x410410410411d8e,0xee78319a6c663b19,0x9a3b86911eee994c,0x750632c82c82c82,0xf504104104104104,0x139820e0f072bc1c,0x308cec709b0c209c,0x4937f08a4402a08a,0x8a015219644c2ba,0x2400200010080008,0x200208209346498c,0x1edc31c0ba28c909,0x84c27c4518ce2492,0x4a20820820832492,0x63a33198c67dbc4c,0x7883cc66a28a28c2,0x6130923828c67124,0x9249041041041924,0x9347a334d19a6fd5,0xd9a69a6d203c3d32,0x980ea0c659059259,0x2750410410410410,0x416582098cc669b0,0xc233319a69a6a28a,0x8c192426120a3116,0x5188c05260820832,0x49276fb66b4dc30f,0xb6386184d04e2491,0x58653a0150450450,0xa92c92260fd1200,0x350010080008200,0x20820916fa87c11d,0xc31c0bb2ec909920,0xde32cc6513993ab3,0x104104192493179,0x94dd6331de263c41,0xe2f03b2ed2ec2613,0x91382cc6513993a,0x9301041041924916,0xef329aec663bf577,0xe9a6b03baee2e994,0xc05d0632cb2cb2ce,0xae82082082082082,0x838821f75c4d763,0x3b18ccc63334d607,0x1d37b0649098482,0xcb2ca24c64104139,0x8208324920ec763b,0x1dcaec7ed8fd87d0,0x382c17bb06490984,0x8243249249241608,0x20b2c104192490c6,0x636daecc663f6c7e,0x9be81d145460c924,0x9014492494622082,0x830149c92481707,0x9a69a6c309a6fa07]:=by decide +kernel
theorem a1:R 16 9 (p [0x28ab2,0xcb644952a150a4a1,0x494924894924898a,0xf450e89be15e0fc9,0x5384461a2c340000,0x800000004019fd,0x933824f046f13f12,0xe09c4922b0ca7402,0xa08a08a015258644,0xc4fa240000801008,0x820020820911f,0xadac11dc31c17844,0x5c8ac28445082082,0x160000129f2,0x52ee9dc265f248e4,0x89f2391043488054,0xa80144c4b8e461,0xa24b5cc80000350c,0x8000820020824658,0x8edadd1d83a3056f,0x2e8a20a2088f146,0x3a8828b2cb2882d1,0x410410410410410,0x77608ade62b1d8af,0x463379e20f479a35,0xdaa2a304348821a4,0x410d521948a4b0c9,0x2d5143a7400001a8,0x40006a010351a80,0x4020125dac878321,0x98c861fd42e8a28a,0x2ca28a24b3fa28a2,0xcb28a24b45965144,0x968a289cc96cbac9,0xcde70bc1bacc6eb7,0x594c1f6b35145182,0x380c0753b828b2cb,0x2882882082082082,0x9cc104106d6f385,0xe0cd3576bb34d34d])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d2 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (s a1))
end Cp8u4d2
namespace Cp8u4d1
def R:=j7 B p8u4d1 p8u4d2 25 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p8u4d1 i n:=d1 Cp8u4d2.safe ok
theorem a0:R 0 7 (p [0x13892456,0x194e805411411402,0xa4b0c898c7448000,0x1002010001040041,0x41229f54b827f85,0xf83765d9213098bf,0x8cb3198ce3ab3010,0x410419249314f94d,0x1e333be257c45eb7,0x3b2ed2ec2613095,0x782cc66338ea4c04,0x104106492453a7ca,0x687199bfd27fa273,0x581dd77174ca6530,0x18cb2cb20b3aba08,0x2082082082082083,0x8a5d1f13438ccce3,0x3238cc3e6b0380e9,0xbd832492120b2cb3,0x198c820c05260832,0x4921fcef2b37cacc,0xfe8ffd0bfa070582,0xf760c92484824324,0x980b241608301498,0x20c92485f2bb6c9f,0x7323fa3ff41fe81d,0x145460c924848289,0x2492892482082083,0x88324920dc5e6b13,0x9ac3fe85fd07fa07])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d1 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp8u4d1
namespace Cp8u4d0
def R:=j7 B p8u4d0 p8u4d1 7 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p8u4d0 i n:=d1 Cp8u4d1.safe ok
theorem a0:R 0 1 (p [0x451518324924051,0x24925188820820c0,0x52724920dc5e6b13,0x9ac3fe85fd07fa07])=true:=by decide +kernel
theorem safe:∀ i t,p8u4d0 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp8u4d0
theorem close8u4:¬b9 full b4 (b7.p6 8 4):=Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d5
def R:=j7 B p9u3d5 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p9u3d5 i n:=d1 gh ok
theorem a0:Q 0 [0xcb6d9,0x2485145145945165,0x145cb4bb6cb2db21,0x52c921454b2492cb,0x64b6db2d96d85152,0x4924b6db0b2a170a,0x28a2e165150a68a2,0xadb6c28b859455b6]:=by decide +kernel
theorem a1:R 16 4 (p [0xdec1bdb6c2e172d2,0xedb6492492492492])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d5 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (s a1))
end Cp9u3d5
namespace Cp9u3d4
def R:=j7 B p9u3d4 p9u3d5 20 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p9u3d4 i n:=d1 Cp9u3d5.safe ok
theorem a0:Q 0 [0x28ab2cb644,0x941b42ed7249244a,0x489491228ab2cb64,0x4952a172390a4a49,0x2492448a2acb2d91,0x254a85dae4292924,0x91289492396596c4,0xa29116548a291452,0x4924b54b51455965,0x96454a85dae42a49,0x249249128505acb2,0xcb2e76db0a927524,0x9244a5b0a85c2e45,0xcb4a04bb6cb0a42,0x145451470b85c2e4,0x70a8e245c2e97222,0xba2ec0fdb642bab2,0xcb2db6176d924924,0x92403492c894b000,0x240000a40000091,0x2b24340000200008,0x20ab203a4b,0x9904b0986d90a8a,0xcb2cb2470b85d924,0x93a92252480c8208,0x22790844121064b2,0x4b235000000d0000,0x9240068000c8240,0xde5044a482422132]:=by decide +kernel
theorem a1:Q 16 [0x32c022851524920,0xa2490a0b5965949b,0x9db0b89c924a1752,0x44a44a02e440a030,0x2815100000052000,0x12c0009639186832,0xc000000000004480,0x2002a432ca200080,0x100000000080,0xc82772090830c905,0xb215229241249248,0x2d96c2a492490892,0x4b0272c000290000,0x2900000024942d2b,0x2cb6d854280f0a92,0x2da49201a49d018a,0xb20ba4b201a412cb,0xdb6c28ab2cb2c8a,0x950b91c854925894,0x92490a0b5965965c,0xedb61524ea492489,0x48515659659152a1,0x72390a924924b242,0x8ab2cb644952a172,0x390a4a49244a4924,0x4a151596596c8ed8,0x5c4e4924ea49244a]:=by decide +kernel
theorem a2:Q 32 [0x1521965100040000,0x80000000559619,0x4400004000800000,0xe461a0cb00000,0x1000002042a2b,0x2cb2c91db0bb2492,0x752492406410005d,0x8908208244808549,0x2c09d81648000900,0x16c00000012064,0x1214802ec4849248,0x2448091200484190,0x403e50484426d90a,0xb2c85e92c264324b,0x9b6d80a92c32880,0x800000000000c,0x20a2e13802000044,0x2000000145138a28,0xa28154a85590aa54,0x2ac4a42a14514610,0x5c1f000000088110,0x10a92c345100,0x88120010000002,0x4143e2acb2276d49,0x52a17128a149491a,0x9225249224048240,0x94b0492482880489]:=by decide +kernel
theorem a3:Q 48 [0x149c894b22,0x6000010000000080,0x2e1850300000e8,0x5272252c,0x2644c00003700080,0x26c1bdb0c37,0x583783686250431a,0x10272252c2644c00,0x2000000000002a,0x49644ac692000000,0xb60000000900243,0x1b2342093a12014,0x300b0bb64924924,0x92030456468000a4,0x90000006092000,0x80002ca100,0x812d040641042249,0x4b2a184260b9432,0x4924905104801424,0x14,0x2400000000000000,0x1424000000000c30,0x20000007230d0658,0x2800000000020]:=by decide +kernel
theorem a4:Q 64 [0x42a4b0d144000,0x400000002000044,0x61a2c34000000800,0x4c2edb2799a,0x6a3526d2ef1a28ab,0x2cb2c8a950bb5db2,0x492489492250b851,0x45145171b88e69b8,0xdc9bcbb170a28a2e,0x370fcd371b937976,0x8a22e45617224841,0x410000740000058,0xda5d8218af820905,0x8908604a145c305b,0x2950a344921455ca,0x490a682b8340ec1a,0x177b4bb608627e4a,0x54162421a604a145,0x59644c5816a542e2,0x75d9246a49129244,0xae7949214d0bb04f,0x3b0685da252c89c,0x898000c300900000,0x16412083603,0x6924920911c24052,0x729913913106d0a8,0x5270a90fd2492492]:=by decide +kernel
theorem a5:Q 80 [0x4e44bab099130,0x800000000000,0xa4e44e5329113106,0xd0a85270a9249249,0x2425090490414a25,0x41249248fe164a2c,0x8fe0000000080000,0x37b06f6db27586c7,0x68c6a0786f8df854,0x103ba090880171bd,0x209201496509075a,0xa512a09289248ce,0x164a2c8ce0000000,0x4000100a46105171,0xa008000110000000,0x518600000000000,0x5152584c89800000,0x20000000828c20b,0x8d00000220400000,0x350a92c34510000,0x800020024145c,0x28a2e2fe34d371b9,0x3781eb22424020d8,0x9524924121184821,0x56254cb29906d0a8,0x5270a917d2492492]:=by decide +kernel
theorem a6:Q 96 [0x128c93f86800,0xa40004000000804c,0x93e8500000010000,0x1200a4605b1724b8,0xa406184800000,0x403608540000000,0x12001b25f6c2e,0x378d2cab2d2a972d,0xb13960024904b049,0x5120920a2406412,0x400bb12124824484,0x14972c8479675e24,0xb6a594472cb2a944,0x6924923446950d2a,0x18012400d908c0a9,0x49d08289244ac92,0x1d2340001000008,0x221525944a,0x2000148048004000,0x4464468b67600,0x4000000020e4,0x720000000074008f,0x1c8c345868,0x21c0003b0000400,0x104a30d161a0000,0x40200000241497,0x51394c89c8988368,0x5429385492492492]:=by decide +kernel
theorem a7:Q 112 [0x1,0x6d91df1a82ea146a,0x17ca96423436a600,0x460000000012010,0x42d2b2ca52b6d85,0xc23d854916d24806,0x925b6d93af2ed58d,0x18d01d1a00490c82,0x1c2824224031b24,0x82cb0a2ad0a49249,0x2494228ab2cb6449,0x41b42ed721494924,0x89491291248e461a,0x2c00000100004000,0x102230d161a00000,0x41c8c3458,0x6800000100004000,0xb2a145145171ff1b,0x28ef1b84e29a251b,0x2d70c251805861b6,0x180a800000000000,0xdb6173a32956cb,0x6cb4aa5cb6d96032,0x9002ec484104122,0x4202ca2a165145c9,0x7c6794778dc1f14d]:=by decide +kernel
theorem a8:R 128 2 (p [0x2c0642e4,0x52482892482c02c2,0x8bb72924900d2492])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d4 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8)))))
end Cp9u3d4
namespace Cp9u3d3
def R:=j7 B p9u3d3 p9u3d4 130 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p9u3d3 i n:=d1 Cp9u3d4.safe ok
theorem a0:Q 0 [0xc326130984b,0x2cb2cc6613196593,0xdbb24901bc12b29d,0x742082953a29959a,0x71965957280a4520,0x1ec0a4520e201148,0x440710001481990,0x94242092585399a5,0x9692400a40200000,0x114804120e2290,0x408050101259274,0x39d059690000040,0x2000010080010417,0x80080457744ed20f,0xf454e89d071d10ac,0xacb280adb6176d92,0x4924924035816e50,0xa90ea0b20ab2ca67,0x2cb2555555c81cca,0x6702b5c4838a4926,0x5010000028022005,0x3a92c926504d6b9d,0x2002010080400,0x80402010083480c,0x1bd3298082f01820,0x9d965965964268b0,0x4107104104104104,0x203b023080013488,0x4826846b0c027911,0x48218008603a1914,0x80980980980090c8,0x9809a4454503a22,0x629a298942a2b227,0x459648ed85d92493,0xa9249215115140e8,0x89807f444c531285,0x4565913a2c91db0b,0xb24908d3a9225244,0xa080081291048442,0x49644a4413910000,0x483d9203c1b0d00b,0x4c04c1a210482,0x4120918908208444,0x8152584c8cc52240,0x400c498a402c01,0x40041224c044921,0x1488054114114122,0x4884b24268000000,0x200000003d802,0xe2004400000a5515,0x5100aab3150aa8a8,0x201008044040201,0x804404d1000080,0x160b01e01e49243,0x49d566492482c924,0x1041041371921b24]:=by decide +kernel
theorem a1:Q 16 [0x6,0x2420821225201525,0x9213220003502006,0x1cc0004126200820,0x9302450820b29914,0x2ac492a659489542,0xed76059c7229249d,0x45251128951d7667,0x4ca6530175965965,0x9675641041c41041,0x41041071c451505,0x9044c11e2ba2ba81,0xcea98953129542ed,0x76745452493a9949,0x128944a271389245,0x628ab2cb64494e8a,0xea99d5312a62506d,0xbb5c8115124e692,0x489509c5244a2512,0xa1221f239108a440,0x2a005444c1584464,0x8a5ae74680003514,0x81001040041008eb,0xb4bb098492a31588,0xc471d4433931d0ff,0x29a6994877924903,0x78d76a8a8c10d220,0x86910cad432b5496,0x4865aa219d3a0000,0x6a35008000d40201,0x148046a33a108a04,0x12900a92c9225120,0x35001008000020,0x8208312104228129,0xa92c922722000c,0x31a8008040800824,0xc440208012004008,0xa226015259244a24,0x200201000104,0x41062420821208,0x8902a4b22605f44a,0x448000069c402290,0xb00410012057100,0x4821806c64ea1322,0x420836854ef23249,0x3a12413482892292,0x2a28a288388a8e4,0x4278471662454722,0x49cc524544545151,0xa28e170b85c8a28e,0x24547122a389151d,0x2e445745db6d8025,0x804400000a00a440,0x22a2f2c2e5891510,0x804020100838804,0x208001001008001,0x8ac92104105961,0x72c8529914a64029,0xd00a740000000148]:=by decide +kernel
theorem a2:Q 32 [0x2,0x28a28b28a2892c77,0xa28a2cb28a27325a,0x2cb28a24b459c712,0x5b2e92c600208020,0x4102a30d165ae640,0x80400041041,0x4830010448808e7,0x100202a30d039034,0x890ce68958000020,0x1000120df1001208,0x2609208602805240,0x200200a40000,0x809010004019e0,0x2581ae200000500,0x4415915dcb0b9625,0x4c0201008044044,0x400080080400080,0x4022400960110000,0xcf00148804545e5,0x8502e24544020100,0x8040208040208001,0x10080010080410,0x2111220240552c9,0x94489990800c8641,0xa190041041001049,0x33120bf106642083,0x29d092585399a714,0x9d48014804000520,0x1a710004eba011a8,0x388a4638b70194e8,0x5400a8202015122,0x56484d0200000000,0x4004000031,0xc004400a7525864c,0xa09a373a00040040,0x2010080010080402,0x1008388041a4062,0xfe994ca45bc0457b,0x2cb2c82c84d16082,0xe20820820820826,0xe231248410410900,0xa92c922608f0001a,0x8008040004100104,0x10418261044c0821,0x101b48959244a22,0x9d12030c007b001a,0x7100810402400482,0x7c41041890820a40,0x84805496491304ba,0x240006a0034e2010,0x10400482080120,0x400902900a92c89,0x89344a4480000402,0x100802080082002,0x442a2b2cb2c91db0,0xbb24927524925206,0x4aedd07f0770c70d]:=by decide +kernel
theorem a3:Q 48 [0x3209005f28,0x225241211099023e,0x2aec147053c0ec18,0xc1a96a8169648000,0x20000880100108,0xb926820be0ee1b0d,0x960a3880000140,0x144fc564545e585c,0xb122acc020100804,0x20e200040040200,0x402ebb8ba653017,0x4175965965964174,0x1041041059608208,0x3b00108891041010,0xa8c2601c86e91a54,0x6895800080402010,0x410410010410418,0x8444cc40801015,0x184cccc510d12b00,0x1008000824c4000,0x482412004e24329d,0xa8228241201525,0x92510000a4000000,0x120c00411222,0x260ac0202a30ccc2,0x2e91ccac00001008,0x8200241201262,0x54119c5410126ea0,0x8a09048054961944,0x400000000002,0x4d8208444888944c,0x128c2624f087a344,0x66a246800a4520d1,0x4810410410010410,0x414514060525e83a,0x5650a55180cc8c2,0x8145c49d0000003a,0x20000400020020,0x3fc1389261b,0x823ea900a8228242,0x2ea215259244c21e,0x89000135041c0200,0x80410010410483dc,0x6bb5454608691043,0x48821aa432b54961,0x8646a26a740000d4,0x1a01000108044821,0x8046a012004009,0x226015258644a24,0x801008000820,0x208241890820822,0x60900a92c3228986,0xa2400001ff07b806,0x9340200020800921,0x1048250802a060c0,0xc00d11de20410215,0x5595595595590a85,0x4100804020100000,0x8040201008040201]:=by decide +kernel
theorem a4:Q 64 [0x1402890810031020,0x81008ace57329102,0x8141100220044008,0x402000080402010,0x8c004108096f100,0x202a30d1224339a2,0x5600000804000482,0x82080215d596596,0x52e17642a49244a2,0x52494319a69a6c86,0x430c685456596592,0x3b6150a924912894,0x9250c649a69b2190,0xc31a1416b2cb2cb9,0xc2a170a9244a4924,0x4a50c649a69b2186,0x386819041044f210,0x882012d50318a683,0x1834420c60d196e5,0xa92092490318a68,0x31834420c60d5921,0xae5800002c000000,0x9600009d19263259,0x8e18493192681904,0x87282250489012d5,0x318a68318318841,0x8c1a8505acb2db9d,0x90a4e15249129248,0x986324d3198e430c,0x70dc000840488894,0x4c0a8c2645c2ae91,0x67ba25600522914,0x8a40104104004104,0x1002400805201525,0x92244c8cc4000020,0x1008040004100104,0x42a2b2cb2c91db0a,0x854924894924a137,0x24d34d90c3616715,0x1d1120e3a226167d,0x14d10a8acb2ca448,0xed85d92493a92492,0x32082089e421104,0x8419025e2aec15f0,0x35c0ec18c1ab24b2,0xd500000350000092,0x4004b001255c986e,0x4b06e131d926324d]:=by decide +kernel
theorem a5:Q 80 [0x332,0x10413b4805909258,0x6751b49a99480001,0xa0100010d3080401,0xea1863514838805,0x1011088400453a82,0x6b308a288442b48a,0x8a118aa844222914,0x8058440105200a45,0x200d42cd14422204,0x10053a1164228a21,0x10a822a28462a201,0x80402010080200,0x4000804000804139,0xd0ca744044504504,0x40a92c324500001,0x2400000609,0x84113020840406d2,0x256191289a890186,0x100349a0102010,0x4800921104105140,0xa0b429146030286a,0x8014241108800000,0x2c0040000002200,0x10034e280c5018a2,0xe959c0308e170a67,0xc56456732ab38915,0x9c48ace57022a385,0xc2aac8ace572a65f,0x3b99c0e31e390204,0x108e987103202ab3,0xa8541151219cd32,0x2aa0020020104020,0x100404bf80400080,0x4018261041080a52,0xe5618643b448004,0x2010001040041,0x480649241132842,0x242201203b0d8ec0,0xec422103b068cb4a,0x85490492480ec363,0xb163108840ec1ab2,0xc007860000030000,0x4b1d8ec263,0xb61d8e18691dc268,0x192494a822521122,0x40480ec363b16303,0xb1081d8350a03596,0x5b4b854292854924,0x89492260ec763bb1,0xd8e430770d42a2b2,0xcb2c91c2e150a924,0x9129129250bb9269,0xa6c861b00fe27121,0x9448809775048228,0x2402a4b0ca200061,0x8100020000100900]:=by decide +kernel
theorem a6:Q 96 [0xe4162e,0x5ac28058a10fa08,0x200b400000258009,0x3493debb5d84c764,0x9a4aec5272242c89,0xc898cb15d0ea0445,0x45044aa150a4e34,0x5452491a99491289,0x44a27447150479bc,0xd400a8202f350404,0x7230d16a89580006,0xa010001040041001,0x232c4750b9283d03,0xc84c3fe4c65bcc86,0x438ec3ee7bf57602,0x8208324926de3d9,0x1d847b08c3796c9e,0x790b8fb80d8c965a,0x8b8d01b180432345,0xcc8caedb637645ed,0xe3c2304342300a82,0x2f350028987bc06,0xc6491e7c68018600,0x686400041001048,0x6890eb8991c88452,0x2015002a2261df08,0x8c3448e756000088,0xa4000410010401d7,0x6976130924d6584c,0x471d88b3afabb29a,0x69d6992493048041,0xc2e46a480000071,0xc004004000084000,0x100008100090c82,0x772090880c9037f8,0xd073c420d035c1a3,0x2c2ad92492492101,0xb7c6818e2106838e,0xd4b2c9100054219,0x1b7419c990855464,0x9321051241449949,0x2db16c637e822a84,0x236e02650a764b2,0x3500000042002000,0x10000800800,0x8018a0300340308a,0x35e0268060268960,0x5d2e01a440a05018,0x10880000422000,0x4b0e80180400f239,0x141659414a35e154,0x5565239951144bcc,0xa555655559cca552,0x51329289998a4ca2,0x1a644ac854d21040,0x1642956b2ca2514d,0x74d4c8a80a40a41a,0xb04b00086984020,0x840201ec520e201]:=by decide +kernel
theorem a7:Q 112 [0x45,0x10a408208a2104c2,0x288444b48a680cd4,0xc8a80440a41ae805,0x8004a53601005201,0x23311051565915,0x9648ec8542929249,0x249251e669ae8ee1,0xb0d8bb1455965915,0x94a85d90a4a49249,0x248951e669a7b1dc,0x361b177b041044c1,0x1089128c323f889,0xd1a2335129000034,0x2000244d8800904,0x24c44596c836024,0x9249242201225079,0x9a684d84d8342ed1,0xa28ab2cb2c8a0da1,0x50a4ec926f492452,0x44a4a3ccd35363b8,0x6c5d9268a2acb2cb,0x22a542a149d92492,0x489492263ccd3691,0xdc3626724dc8ac2e,0x445002082000a400,0x58000049a4a1734d,0x218ec93495de172d,0x8502e944bb6d86c9,0x7c646a41e69a9369,0x368d4bb45117122e,0x445451c2e170ba5c,0x8ee417b257db624d,0x25039a6a6c7649a4,0xaed1445c8ac28410,0x40000000b0000016,0x49a49ff34d098ec9,0x34949e2a95202a37,0x288829452805891,0x76f1e48f8d94778d,0xcbb14d145c32950a,0x10a92145cf3cbbc6,0xca3bc6e47e29bc8a,0x5e4008dd0400000,0x29a29f715762,0x9aa8ec53455d8ba5,0xc2e02a1fc8294522,0xa2405899778f2ef2,0x2f94778dcbb14d14,0x55965816a542ec92,0x2da4922524898f35,0xdaee91dc3622724d]:=by decide +kernel
theorem a8:Q 128 [0x18008224,0x444cc40202a30cad,0xe29f133331580000,0x2010001049880208,0x2404e24329d00a82,0x282402a4b0ca2000,0x200000000008264,0x7221148805400a88,0x982b088c3446e746,0x80000d1481001040,0x4100828a280c0aa,0xfd0740aca14aa301,0x95b8c28145c6a000,0x1d0010000000400,0x4000000104e24955,0xe153aa402a08a091,0x4fa88549619130d4,0x4800084020080410,0x104104868445c8a,0xc284450820820000,0x1600001269277cd,0x34263b24d2576904,0x80c39192210484c8,0x9e5614dc3249259b,0x912924824890a6c,0x2a170b91432d281b,0x6d9614a0947a34d3,0x526d26d1a8278a2a,0x28a385c2e1723854,0x7122e174b91dc82f,0x652fb6c4a8724d34,0xd4d8ec934908e854,0x565965b23b6150a4,0xa49244a49244c4fe,0x49a69b2186c10e11,0xc880522015002a22,0x61df44c1c8c34496,0x48,0x15e554350a828454,0xa051c8c110aa000,0xd400004400200e80,0x624914964578,0x944a8f50fa298944,0xc4ff8944c4e8aea9,0x9d5312a6254c8928,0x3685429385492492,0x4920284102006204,0x1488388172a0969,0x1028045441c40008,0x400080402010002,0x10710083bb00804,0x11800821014ee011,0x2a30d1228958000,0x201000104004100,0x1455915965b642a1,0x50a4a45249249251,0xe669a69b0770d8bb]:=by decide +kernel
theorem a9:Q 144 [0x60a400a0840402,0x82230d1220339a25,0x600008a200020800,0x8200208391868b00,0x400010000425,0xdaccf8ec13183038,0x6c60e111868b0d00,0x200dd6,0xc8ec131830386c5f,0xe391868b0d000000,0x2000080025baccb8,0xec131830386c5efa,0x22c9d4118fb17500,0x2a080b0f50407763,0x91868b099d8c1c00,0x100317f8000820,0x20917b8946cb5c3,0x946016186d92ef4,0x6be51da31a81e371,0xf7cce2da0b2ca675,0x2ef0995594ce6532,0xce6712ca21e652aa,0xb2aaa8aaca552513,0x2926594995aa5ce2,0x5192dfc340052000,0x20000004022cf75b,0x23b04c60c0e1b0f7,0xe4b7d0a000000200,0x24014a79a75aa3,0xb4635031085af847,0x8b682cb298069678,0x5595594ce653af32,0x95559555655652a9,0x28994932ce293288,0x6963a1525944a200,0x148048004000004,0x79b2eb04770c708b,0xc350a82cb2811408,0x754114114102312a,0x8542938549249249,0x214541659130d15d,0x15d40e754c4a9894,0xaa150a4e34545249,0x1a9949128944a25d,0x74472130986a7711,0x88e3b006abf57602,0x82083249200d810,0x4448388410440548,0x622ac8388542a0aa,0xa800800804022004,0x1c40201008200000,0xc00422260ac20080,0xa8c2666623458010,0x200000820820900]:=by decide +kernel
theorem a10:Q 160 [0x6105173af,0x40000880000001,0xbc7973e37ea8ef18,0xf12f068a30c00000,0x679e73f8dba,0xa3bc63d03068a2ba,0xf14514502a950a85,0x52a15242a145ce9f,0x397c6ca3bc6e24e2,0x9bb62d8cca14aa10,0x9cf809941d190b9,0x3974000000000400,0x4000000000004004,0x71e28a92c2644c0,0x1000000048f,0x32dc8704770c721b,0x9268a3082e70e000,0x44080000000bde,0x3cdbf2c754778c78,0x8f8350a92c345100,0x8000200248f,0x36ceeb04770c7207,0xd15c38ab2c89db5,0x254a854292922da4,0x894924898dfdafb4,0x7a4770d843c93404,0x82492c124828820a,0x6ef8f386ae21108,0x20ea1db16c66de85,0x2a84026ce026505a,0xfb21726be800006a,0xe002000000008000,0x4004069e0878865b,0x90e086a904354861,0x90dd6a90ca75a4b0,0xcb2a1a2d1d00c00c,0x30006180400030c0,0x2356186180586cdc,0x219f8c004107408,0x20546181586b9900,0x8200020040100,0x230010401022242a,0x302c68b099900100,0x100331020900104,0x1800820081112151,0x868b099998800002,0x662000208244b5,0x40b4b24898000002,0x4000080010011979,0x2682cde0ee1b0d18,0x84071102240202,0xa324732333197ac0,0x40200020800024]:=by decide +kernel
theorem a11:Q 176 [0xc8248,0x176242490489082,0x8163e45e19f81d83,0x1829e0d4282d6596,0x526e76c2e2724920,0x5ba9225225481928,0x9e03bef83b863868,0x124320807ca0908,0x900c6c920dbf2ec3,0x3f163063051c1a16,0x585156e524924924,0x8161b3e5d8b18318,0x80e2acb27fe92c89,0x4864965b650a5ae2,0xaed0af50a8513f49,0x604e580005200005,0x20000004931fb90e,0x43b36386380dc966,0xa1695965b6c2a140,0x7854916d24900d24,0xe80d86eba1aee9b1,0xd263a5f7bd734559,0x3e74964034825961,0xb6d93574ebcbb563,0x463409d42012c3df,0x100003d7001508ac,0x8a8bcb0a05c48b08,0x402010080010010,0x800100804134515,0x6596c892a542a149,0x4292924912924913,0x13b9a6a23b86c11e,0x49a111868b0d0000,0x200000001006eb,0x6476098c181c361d,0xf08ed4029100a801,0x511307230d16133b,0x560000080198800,0x820020905628ab2,0xcb644941b42a1494,0x92489491292263c7,0x34d4d8ee1b03f926,0x8a2acb2d91254a85,0x4292852524924922,0x63bf34d44770d81d,0xc9345156596c8928,0x3685429285252492,0x25244a8edcd35363,0xb86c79e49a8a20a2,0xba76feea20eaf1c,0x145965d44145df82,0x820820820820bb7]:=by decide +kernel
theorem a12:R 192 9 (p [0x145596,0x596454a854292854,0x925894924a18734d,0x44770d829cd350a0,0xb5965965cec85c2a,0x4912924912942fe4,0xa6e1864304fc3451,0x5659659152a150a4,0xa1524924964a16f3,0x4d86186c12f0d145,0x596596454a854292,0x85492492496460e7,0x34d4d8ee1b02fc35,0xa0b5965965cec85,0xc2a4912924912941,0xbe4a6e1864302bc3,0x40c82400bb121041,0x4890805cf923839,0xe0760c60af834658,0x450a2a492414490,0x818a8fc40f071c0e,0xc18c1a16c8548a49,0x4924920e7f2ec0c,0x7163063103c1a2a4,0x9644ac0b24000000,0x16c000000131e613,0x7ef48ee68e15724d])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d3 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12)))))
end Cp9u3d3
namespace Cp9u3d2
def R:=j7 B p9u3d2 p9u3d3 201 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p9u3d2 i n:=d1 Cp9u3d3.safe ok
theorem a0:Q 0 [0x190994f64,0x164164a3824fd936,0x986d069a692db233,0x2d9ae93698506d36,0x596466c8cd935986,0xdb5919b23366164d,0xb6db5c76c4dc63be,0xd1993725ec9a2a28,0x8410410472c2e422,0x4444488891112000,0x1d00000130325764,0x927744384c76498c,0x9351469449449451,0x4594494494596494,0x5dc582c964261324,0x965e4f1cfadd961f,0xc1f8ed966304e68c,0xc848981042548913,0x2331592029100331,0x52008201049888,0x2000eaf13ebb2187,0x70476091f04c609a,0x312104a4080a92c2,0x6461cd2000100331,0x1480041000041240,0xe2ec861bc11dc31c,0x22f0d00900201480,0x5496489132331000,0x80402010001040,0x4126678bbb43382,0x3b86386c21e2a3a2,0x241c7444c20fa29a,0x2151596594891db0,0xbb2492752492507f,0xc8192bb742fc1dc3,0x1c87024508281141,0x642e249532c95505,0x44939a1733924944,0x8a2544a40e2ed061,0x5d063b83de18e1ae,0xbb8ba65301741759,0x6596596417410410,0x41059608208231e0,0x7135db8c76e3318c,0xcd718ef260648e71,0x5eb77456e8ac1d5f,0x207207057333c81b,0xaec909920df1ae33,0xe14c86438eea31c9,0xd4d6e8ce0208208b,0xf04672416f067057,0xc14e4aec965bae89,0xf76130986b244bba,0x6b74d7176e9ae7a4,0x9ae7a49ad06838ee,0xb132753592538836,0x9b4f535bbec90d71,0xb70d73d75d65ba6b,0x5964304860daeda,0x6b07174d6e9ad06e,0xa0ddd5dd4d6e94ed,0x71dae3b5c6e9aed8,0x9da33b6db6db5c6e,0x8cedb6d35da33b44,0x7dbe8876587f0efb,0x30decb0ce17e26cb,0xae6bd59ae266b89,0x9ac6633198cf4b9a,0xc663389b8c278471,0x984c860fed0411dc,0xb1830180b8e037b5,0x6831dc6da0d06d3,0x80fa8329da3bb5c7,0x6db6b8edb4d768cc,0x1f41f41f41f41041,0xf41f41f41f492596,0xe820c8639fb921ae,0x2f75d9218c995c9,0xd6494edb618dd71,0xdae326d3592339e8,0x3e82083e83ecf67b,0x3d9e924827b41064,0x900fc02f0d90dafb,0x92133d24a70d90db,0x6cb67b680ff403da,0x68ccd25370107d07,0xd04d0619ecf6430d]:=by decide +kernel
theorem a1:Q 16 [0x5a0,0x580541141144b509,0x644c180000000020,0x431c3192682,0x6c8618e1a282c505,0xa07444c4bfa29a21,0x416b2cb2262e7642,0xe15248948469244a,0x44c8618c934d3643,0xc70dc091420a005,0xa0b217124acb1295,0x5052193d34293b24,0x928b544a89431c34,0xd361861b0c70d00f,0x612b8801100093c0,0x4a82d5218055598a,0x82a2aa0100804020,0x1008900201008000,0x3198cd36d319a6c3,0xda6334d0582d23a,0x3f92446f213aacc9,0x2602c905820820c4,0x9c9243198cd34c66,0x3861f4c669a10010,0x252209088492c894,0x8827220000907b25,0x387662c02c00130,0x1301301304824120,0x988be1df0994f698,0xee18c62420821112,0x549613233148900,0x10031262900b004,0x10010489301124c3,0xaf17659ca3823b86,0x3829e1a114880541,0x141141224884b242,0x6800000000020000,0x20af873c95d824f,0xe0ee18e1a0120040,0x820152586444c8c,0xc40000061f700804,0x410010412438f,0xd34d04770d889e1,0xa2a3a2241c7444c4,0x3fa29a2262151596,0x5913a2476c2a1524,0x9225249290c37e4a,0x6dd864321885c03d,0x841e2004400000a5,0x5155100aab3150aa,0x8a80201008044040,0x2010080440526200,0x1001af81bed7768,0x8fb4afda3bb4c769,0xa0b05a073ff24921,0xf727559924920b24,0x904104105278c912,0x72434f036daecf78,0x47f477e98fd35d77,0x174ca65301759659,0x6416417410410410,0x5960820820a4d266,0x7cbf9a6c309a68cc,0xf39a6a8a43bf8b61,0x9168040220809d71,0x21cf10138e2437e3,0x1088910410136e,0x20546131af869d6a,0x4333e8956eb40008,0x402010080441041,0x410483fc4843c48,0x65c4863d92d82083,0x1c60ac1c6620987,0x8caac12d83896e07,0x8c0e929c2cbfc99a,0xcb60b2c8cd919b2,0x3364676da0e20e20,0xe20e20820c0c1cce,0x97704b7ec13d680,0x550822ce01468755,0xa01d6ea9a0b2b73a,0x8d0ea81a6ad56d54,0xeb55ac8cf5b695f4,0x6da6eb5919a555b5,0x5b55355855b75aad,0x56a851aa2b54b7d5,0x6da3356da55d434d]:=by decide +kernel
theorem a2:Q 32 [0x2d348410410,0x970a050288991112,0x222444480000c000,0x263b1d8ec263b,0x861461098ee13691,0x1d203a4061311d22,0x30980c26030988e9,0xa51a5539ec868d21,0x30984c263b1d8ec7,0x70c30c23b1dc268c,0x13094810425584cc,0xc918c300200624c0,0x800000820820008e,0xc763b86106106104,0x7609a304c2091302,0x12ac300c4ccc498c,0xabe2971003126,0x2091260002080,0x8ec763b861061047,0x608ec13432a900a8,0x228228900c249131,0x6000000000800000,0x10770763b1d830c8,0x60ee1a8062d281d1,0x4d14d10a23596594,0x8a5c2a150a9244a4,0x9249457f0763b1dc,0x30c860ee1a05215b,0x88011000abc04ab2,0xab2015595550a854,0x201008040201120,0x4020000023b1d8e,0xc776d8e186186d1d,0xc2680e954ea7e491,0x4bc84b2cb2cc6632,0x82083249224c763,0xb1d8eec763861f47,0x709a312104108890,0x2a42605ce98cb002,0x624c0800820000,0x8222490218e1a69a,0xc321863868a88a8,0xa07444c51fa22629,0xa215159644e8b247,0x6c2a152484691291,0x29244c8628724d34,0xd90c3602f5148a3c,0x88445a0110131890,0xe60110404a62450e,0x3002224211122026,0x88151302c68b544a,0x373a200400080402,0x110412422434410,0x4104868921451041,0x7193306038c1582,0x9fe228838a25304b,0x78d25382b7510714,0x466cb2c8cd115da8,0x83883883b5c12983,0x8838820832b053b8,0xa0bd420820873901,0x70a2209888911122,0x2240001600000049,0x8c934934d3618493,0x192690f561ea4ea4,0xea43d42643275241,0x6e90c93da470582c,0x261309ea493a3d19,0x8cc669b0c263319a,0x68c130913020806d,0x2244c0b893196018,0x6200624c08001040,0x20820913780098cd,0x34d3418413182630,0x4d18908244c080a9,0xc0b1302e24d6000,0x49f11b8801893000,0x104000104899e18e,0x1a69a0c30c70c70d]:=by decide +kernel
theorem a3:Q 48 [0x1b5daa2a3daa253,0x1aa27356961147b0,0x8a64e195ad2530ea,0x22bdaed50596503a,0x8d019a1d47b55668,0xf7b5443cc7d1a4b3,0x73ba9ad2a2aa2acf,0x3a8d56149444350a,0x35444350a355ba9a,0xd1ba9a894d151a28,0xa28d28d38a22b25b,0x1745129a25344a68,0x94e97596d87ba6b4,0x4a68a2035580ca68,0x8ac968d34d38a30b,0x25a34e28c2c974bb,0x2ba4a62b24841041,0x658502e4294c8a53,0x2294c8053a000000,0xeeaeb34d34d66,0x134d64439a6b0c98,0x4c2612cb2cb2c930,0x98cb2c9edd924926,0x76bb5daed70c269a,0x53c3f9a689594eba,0x10414a9d14cacd38,0xcb2897940520520f,0x6052290711480402,0x203880001490dd66,0x9acc2cb0734d643b,0x9a68cc84a1210492,0xc29ccd2cb1920052,0x100000014804020,0x907102921bacd359,0x84d3598590de69a3,0x321049da4249619d,0x14e669c520001480,0x40005201a710030c,0x6a011a83890dd669,0xacc269ac947657f9,0xa68653a015002a00,0x544895924ed21000,0x406d,0x7adacd3418413412,0x7e09b816e50a90ea,0x820ab2ca672cb25,0x55555c81cca0732b,0x5c4838a4924c9edd,0x669b0c269a69b485,0x734d75d99d32994c,0xd632cb2cb2c82c82,0x833b04104104106,0xd6eb34d86134d34d,0x898ef0830c08c208,0x4d221209a11ac90,0x9e4452086000130,0xe864520260260260,0x2432026026b35ee,0xd35df0c30c2d307e,0x304c208200a2406c,0x4ccc49ac30c88801,0x8930008052209126,0x208892400201011d,0x8ec770c208ec1841,0x1d826a4454503a22,0x629a29a21515913a,0x2cb2476c2a152492,0x25249286c5ce69a6,0x9b2186c06f808d50,0xa001a082c9540e59,0x4c8a8ab21391a552,0xa135728995133916,0x524921d8ec763b86,0x144768c348ee1353,0x4d34d15deaa21100,0xda3b101398b4022d,0x806d29880ae71c,0x81d88104227426d9,0x4d88076aacc2a150,0x45d510c5855b4020,0x100804020abf0083,0x802004020100804,0x2010083080415be,0x8a288ec1c5145945,0x919a22b5aeb3c144,0x76894d1459558cc0,0x6534616ea288cd11,0x9b23364676edf447,0x6cb2ce288ced4591,0x9a233b6d76576ac7]:=by decide +kernel
theorem a4:Q 64 [0x24,0x10c0363275099121,0x41b42a750c924e8,0x4904d20a248a4108,0x4e69a07622783409,0xf151451441c45472,0x311e1f8b3122a391,0x90dc544544545151,0xa28e170b85c8a28e,0x24547122a389151d,0x2e47720bdb6d8934,0x983e49a69a9b1d92,0x69225f0004048000,0x448544cec498c344,0x8000020110022004,0x208020001799a6d,0xa3b04d04d05770d5,0x242f5228f2391109,0xd22015002a080a8d,0x1320f8d76a015a80,0x5400a82026a261ac,0x7230d16a8946e740,0x6a010684180208,0x2082082082435890,0xd45468a8c179a2a3,0x46731046731060b,0xc51a28828825bc69,0x29c15ba8828b2cb2,0xa344664b441041c4,0x1c41041c41c41041,0xdd8303e595481041,0x322511892b34e225,0x12d3ca0290291a81,0x520e211008823b0,0x1c000021bccd3511,0xda2ffcd3595d9a6e,0xc12902089128c266,0x6623448010020000,0x2082091fb800bc,0xcd3511d826829b05,0x770dd82091302244,0xa30ce7e387133331,0x4800022010001049,0x880201048fbc1799,0xa6b23b04d05760be,0x7868653a014e8889,0x1140964913064400,0x2400000000008b,0xb9a9cd3591dc362e,0xc934525949e8897b,0xef5f453444c79fa0,0xa2acb2c898836854,0x2939dc8a49275229,0x225128944c3636f3,0x4d4d8ee1b17649a8,0xbc745dfbb7449449,0x75e8a28b28928928,0xb2c92892e5dbf92c,0x84c2649269adddb3,0x9a6a6c7669abb5d8,0xae9c3a2b22994619,0xcf8c2b97541559d0,0x5676a29381559d05,0x6703304c5072aa82,0xae176db66bef355a,0xecd35363b34d55ae,0xcd35c7d34d3098e1,0xc984b7f0598c84c9,0x8083882083249235,0x779aed76331d9a6f,0xabb34dd547aa8c86,0xf3d7c60bce28c179,0xcd4e0bce3776ded9,0xcf79b07505afb570,0x5c059ba9ac12190c,0x864bd416690d3608,0x20820a6c13410414,0xd826831369ed1c13,0x70480430a0500a40,0x65e002002000,0x4002002000a64,0xe8d56146a2ce99f8,0x4b0cdc40000cbc0,0x4415915dcb0a05c,0x4a09804020100880,0x8001001008001008,0x80189363ec3cd36d,0x26f0c269b695f34d]:=by decide +kernel
theorem a5:Q 80 [0x4e249abe2a,0xbaa402a08a092a7a,0x88549619132a3a24,0x53f0080201040,0x41041250f8d5e9b,0xd2f04770c70d38ce,0x84228104a402a4b0,0xc894480001002010,0x4104101a4e69,0xa69a0abf04d045fc,0x3462420845025201,0x5258644e44001860,0x4008040800824c40,0x820928fc4dc30830,0xc860b7868c484104,0x228a402a4b0c2644,0x820061cc0004,0x126200824a2f1370,0xc20c32183fe42012,0x400904100a92c8,0x998a246440000201,0x1943c010400410,0x941e1a69a08ee1b,0xd843c6520050401,0x425133b05630d160,0x40e882910400,0x179a2eb44760c,0xff04c60c0e1a11da,0x80522015002a2260,0xe461a2c26760ac00,0x10033100010400,0x4120ac182e4b75ad,0x71d826306070d907,0xd14414419af31dd4,0x41d67b828b2cba88,0x28cef04104104104,0x10419cec5dd6b3c7,0x69fcc661e071bcd9,0xbed9c52457456450,0x1e185c2e9ae15655,0x674159da8ace6556,0x74159c0cc43159ca,0xaacab95db6d992db,0xccb733cb6c3d563b,0x2d98cb7038ce6d20,0x3921309931e32cc6,0x65fb301071041064,0x92495f8bce5bbac6,0x63bc4c78c0e2f9a3,0x1041d020815186,0x561ae6400002080,0x8010040092de64,0xb75dbb7ed31db030,0x4d05738c00410040,0x8890a8c0b1a2c266,0x4004000400cc4082,0x40041017992dd768,0xec1dae0c0e431438,0xc004100408890a8c,0x34584cccc4000010,0x3310001041202f3,0x25baed1d82630607,0x2186fc6002101c44,0x890080a8c91cc8c,0xcc95eb0001008000,0x82000090179d2ebb,0x476098c138e0e678,0x69329c993e2b92ee,0x8add158323e4ee48,0x782b91fe47775d92,0x130986c6f3642432,0x1c764678bfa9ae8c,0xe0208209a0c32486,0x1b21868a2acb2ca6,0x45022b2a6654c4a9,0x89c89315d4a85429,0x3b249249249485f0,0xd34d44770d8bb24d]:=by decide +kernel
theorem a6:Q 96 [0xb24b0d70000001,0x60000004b001381c,0x9abe4bbae1354e4a,0x4725038190497282,0x2504844890855715,0xc78bde2ff853e11f,0x83fe8505acb2db9d,0xb0a8525249244a48,0x9953c970f79ee7c5,0x2f11bcbee012c5ef,0x100005e7001577c5,0x64545e58502e2455,0x9804020100800100,0x100800100804149d,0x3796f535ddb63b4c,0x769efa40775e994c,0xa6e7c06e3b2cb2c8,0x2c84d160820e2082,0x820820838e34bdd,0x7ab5d8cec633318c,0xc23dbf350a82cb28,0x1140875411411410,0x2312a85429385492,0x49249290be40fd5d,0x6d31dc31c819268a,0x2a0b2c8996dc5745,0x75039d5312a6252a,0x8542939d1514924e,0xa65244a2512898d3,0xf5b5b4c770c7073b,0xae88e426130576bc,0x46238ec01d5fd5d8,0x820820c9249bb79,0xa8ed6bbc76a3319d,0xfd6f27cd01b02088,0x90710820880a90c4,0x5590710a85415550,0x100100804400838,0x804020104000084e,0xf3a5baed1ddab1ed,0x31dbabc134600211,0x1305610040546133,0x3311a2c008010000,0x41041048002f33d,0xbaed1d8263053b83,0x3868c0041122226,0x6201015186aef2a7,0x899998ac00001008,0x824c401041202,0xf364eebb476098c1,0x3ae096f868271219,0x4e80541141201525,0x8651000010000000,0x4121779a9d9b5,0x823b863873e1b89c,0x4922b1455965b224,0xa745754cea989531,0x2836854292811512,0x4e692489509c5244,0xa254449273969e1a,0x69a9b1dc360df24d,0xc8e44229100a8015,0x113056111868b5ce,0x8d00006a29020020,0x80082010076b6476,0x98c11af1bbbaed2,0xec26124a8c562311,0xc7656fa8f1db3f29,0xa6994d9792492c7c,0x6fb0e69a9b1d9a69,0xb719e69a28a280c0,0xb5fd0740aca14aa3,0x1abb8c28145d5bd,0xe8008000000,0x20020000000e6bfa,0xb3e63ea8ef18f1af]:=by decide +kernel
theorem a7:R 112 10 (p [0x18,0x9242082084805496,0x19132db800010020,0x1000104004104124,0xf869a6823b86c24,0xe49aebb4bb098493,0x15d961311c7622f0,0x3eaeca69a75a6492,0x469ef389dad7b8ee,0x27a345f93d9668c1,0x30822604108080da,0x44ac32251c8e8901,0x860010034e201020,0x104800931f882080,0xac789effd66c1c11,0xd8263048f8268c48,0x41052042402a4b0c,0x8998dd120000400d,0x3880400041001208,0x244ef1370c20c321,0x845e1a3121041044,0xc120152586451331,0x7a240000c2f2fb80,0x69c4020002080093,0x13882485be3e767e,0xbfc11dc31c14f0d0,0x9002004811300a9,0x2c32251200004008,0x400041001041242,0xef1776dac11dc31c,0x15f0dc091420820a,0x6450ab124a996522,0x550a852702ce3914,0x924ea29288951132,0x7fc34d35363b86c1,0xef0d032092089e42,0x110484410afe2ba7,0x187c3370adc25708,0x3c659142a4920924,0x2bb8ae7c60f0cbc2,0xaf093c6170096011,0x60f001488045,0x45e58502e2454402,0x100804020804020,0x8001001008001008,0x41acf33ea6bbb49,0xbdb63b4c7688fb4d])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d2 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp9u3d2
namespace Cp9u3d1
def R:=j7 B p9u3d1 p9u3d2 122 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p9u3d1 i n:=d1 Cp9u3d2.safe ok
theorem a0:Q 0 [0x22910,0xa822822892212c9,0x2260000000000100,0x8e9e327251f82,0x71e15f83fe0c7c09,0x1420a0450410b892,0x54cb255415124e68,0x54292924a24545aa,0x516bc4de8337e833,0x2f1cfc1df023807b,0xe5c400880001c78,0x55155100aab3150a,0xa854020100804020,0x10080448000400c1,0xd5fbed13dae1ed40,0xf694fb473da2bc16,0xb6fedde49246df3,0x559924920b80b041,0x419224e48bfd5bb,0x6d0fb676bfe947f4,0x6ffa29c96ae4b4f1,0x5b477456e8ac167f,0x27719bc15c65f193,0xbaec90984c63ec5d,0x87c2990c871d8c1d,0x7fea6b7467010410,0x57b8233922ef8338,0xb9e2df4ce85cffda,0xcc78ec9798c4b837,0x158ad6be388af115,0xacf58e2b85c2f115,0xe2afd5bcac5788cc,0x663355f0bc7154f0,0xb53ea5d2fbccfbba,0xcc38ec9398c47c0d,0x479a4a872596eba9,0xfdd84c261ac94eee,0x9add35c4dee9ae7a,0x49ae7a49ad06838e,0xc7db6f5359253883,0x69b4f535bbec90d7,0x1b73d8db4ce97cd3,0x5363b34de582f35b,0x2d2bced27b2d23a3,0xf89a3745f0b85fa6,0xbf513a1f899afd19,0x8cc671319fbefbef,0xbea17799a6a6c766,0x9abb5d9a6baeb2dd,0x3582cb2182430507,0x8369ac1c5d35ba6b,0x41ba8376d77535ba,0x53b5c76b8ed71ba6,0xbb4676a07b6db6db,0x5c6e8cedb6d35da3,0x3b7db4667fcfb9a6,0xc309a688704e7bd9,0x679cefeccebb2ce7,0x9c789b2cdf9af566,0xb199ae266b198cc6,0x63383e6b198ce26e,0x371b8cdbdadd669b,0xc269a1fc0f9a684,0xc866bed04134f366,0xc0602e3867ed41a,0xccbc6da0d060a0c,0x1f50653b5c76b8ed,0xb41b7db4d768cc1f,0x41f41f41f41041f4,0x1f41f41f4c79874d,0xa6e186186b605cbf,0xcecbbb8e765be765,0x9cafc1f2aee385c2,0xe17ec2fd85b8dc7e,0x94f28f2b71fbefbe,0xfbe8ec763b1dc30c,0x308ec7709a492cb7,0x4106427f3f72435c,0x26eebb2435932b84,0xc359253b6d86b75c,0x72df6d3592339e83,0xe82083e83ecf67b3,0xd9e92f24e69a69b0,0xc35b01e47e579177,0x1fec87fec838ffb9,0x8f771cac77b6fd95,0xb6e566b71fa39c6f,0xdcdc7efbefbefa63,0x319a69a6c3098cc6,0x69a49235ed041924,0x19f063c17f05bdaf,0xb92133d24a70d70a,0x76db2d9eda2bfd14,0xf69ac6627c9b9c04,0x1f41f41f41f67b3d,0x9ecf44b88fe5aec4,0x387fad8eeb6630ee,0x730de33c433e217f,0x10ae13c665308e53,0x6d94cd653198cc66,0x333583fb9fbefbef,0xbe8378182f5d8270,0x3e05c7603cc601cd]:=by decide +kernel
theorem a1:R 16 5 (p [0x2a288410,0x410472c281444888,0x8911122224000005,0x800004b57254392f,0x3dd3de132fe491f2,0x43ba28d28928928a,0x28b28928928b2c92,0x8927b6fe4b213099,0x24b2de3b4f68ecb3,0xce6bcbbb2c8b8d70,0xde33212260410952,0x244c8cc56180a440,0xcc4002010082093,0x110400167e9fd2b9,0xcef8269c177e090,0xf04338c484129020,0x2a4b099187318000,0x400cc40800820000,0x82466f12790ceb82,0x5be13f8ede05f189,0x82091300a92c322,0x264662000038f8db,0xc400c49800082002,0x9127197c48e83ce,0x78259e107833e3af])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d1 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (s a1))
end Cp9u3d1
namespace Cp9u3d0
def R:=j7 B p9u3d0 p9u3d1 21 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p9u3d0 i n:=d1 Cp9u3d1.safe ok
theorem a0:R 0 1 (p [0x29ce69f19e2,0x97c51f8a1cfe3329,0x9dca6db29fa53198,0xcc6633f4de67f7df,0x7df7d2f95c9e471f,0x8dc5e270f85c1e07])=true:=by decide +kernel
theorem safe:∀ i t,p9u3d0 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp9u3d0
theorem close9u3:¬b9 full b4 (b7.p6 9 3):=Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d9
def R:=j7 B p10u2d9 (fun _=>none) 0 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u2d9 i n:=d1 gh ok
theorem a0:R 0 3 0=true:=by decide +kernel
theorem safe:∀ i t,p10u2d9 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp10u2d9
namespace Cp10u2d8
def R:=j7 B p10u2d8 p10u2d9 3 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u2d8 i n:=d1 Cp10u2d9.safe ok
theorem a0:R 0 11 (p [0xb,0x85c0e0f0781c0e07])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d8 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp10u2d8
namespace Cp10u2d7
def R:=j7 B p10u2d7 p10u2d8 11 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u2d7 i n:=d1 Cp10u2d8.safe ok
theorem a0:Q 0 [0x271b8fc6,0xe0f1789c0e2f0381,0xc1e171389c3e070b,0x81c0e0707cb2ca07]:=by decide +kernel
theorem a1:R 16 8 (p [0x15c,0x9e572791c8fc8a47])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d7 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (s a1))
end Cp10u2d7
namespace Cp10u2d6
def R:=j7 B p10u2d6 p10u2d7 24 6
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u2d6 i n:=d1 Cp10u2d7.safe ok
theorem a0:Q 0 [0x8e1f2385c9f293c1,0xe4707cb286c361b2,0x7ca1b0391c1e271f,0x83c3f283c2f28dc5,0xfb61387c3f2cb2cb,0x2cb281c2f2ca0796,0x5965941e2cb281f6]:=by decide +kernel
theorem a1:Q 16 [0x10f2a1e367f3f,0x8dcfe2f2f9be5379,0xdcde479451651451,0x41e573397c6e5f17,0x91c4fa523cb2ca57]:=by decide +kernel
theorem a2:Q 32 [0xb9,0x2e8f478b85db29d3,0xfb23d4fb4a9f47a7,0xc5478a97351fb643,0xa1c50d8a28a28a87]:=by decide +kernel
theorem a3:R 48 4 0x17eb75fadd5e8f=true:=by decide +kernel
theorem safe:∀ i t,p10u2d6 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp10u2d6
namespace Cp10u2d5
def R:=j7 B p10u2d5 p10u2d6 52 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u2d5 i n:=d1 Cp10u2d6.safe ok
theorem a0:Q 0 [0x1249,0x4bb6ca5d964b2485,0x490a2a596492485c,0x9249214d14542a4b,0x2445970ba5165145]:=by decide +kernel
theorem a1:Q 16 [0x37a433a4924,0x9245b96523c87d28,0xff2ca138fe857941,0xf9650dcb286c3627,0x8ef2ca0b8de2be96,0x50d86c4f0d86c361,0xb0d8cf286c0f17f0,0xae1b13e54924900f,0xca417a492e520bd2,0x4908f83f09d07eb2,0xcb03f2edb6ca505d,0x4b281f2a0dc2f48b,0x69245b492c1386c1,0xf9417492403a4a59,0x40f4807492492965]:=by decide +kernel
theorem a2:Q 32 [0x6f60de,0xdb17fb658c7db658,0xb7db2c2fedb615e5,0xd86c361b0d89e1b,0xd97e1b2dc37837b,0x6db60dec1bdb6c57,0xe0dec1bd2e2bf6c2,0xe2bd2492e52492e5,0x249217d11f9611d4,0xa2fcb290f2cb2ca5,0x38be3f87f28be3b8,0x6c3727c97492417a]:=by decide +kernel
theorem a3:Q 48 [0x973837b06f,0x6db25ce4b9dc86f9,0xe437cf3cf3cadb4a,0x28b28a8d727cd7c4,0xbedb633d231d2492,0x45b45b91f2caa52d,0xe596596521e59516,0xe3fa45b8ee922fcc,0xf5924920de0dedb6]:=by decide +kernel
theorem a4:Q 64 [0x1721,0xf2a49249244362e4,0x3f6585c1bdb6c6e0,0xdec1bdb6c4edbe72,0xca2a0e7fcbf341f1,0xee946f4a8d9524b1,0xfea54924a594ff3d,0xcd8da171a9245249,0x24b9c8ef39cefc6f,0xedb1ce6fa4920bd2]:=by decide +kernel
theorem a5:Q 80 [0x25345494a68,0xa92e50a92490a2e1,0x45170b8162e14516,0x5468a924a5468a92,0x4b942a490bb4bc8a,0x88a28a2fcc5c29a2,0xa3e2a4507585c8b8,0xa2a0e28a28a28a2e,0x43c594514547cffc,0x8b9ff28a8fa2e7ba]:=by decide +kernel
theorem a6:Q 96 [0xc2a6e9,0x7a49d24924b242a4,0x92492428ba1db6d9,0x65b611ecb6592db6,0x9524924eadb6db08,0xf2493a92db6d8549,0xb92492a3d2db731,0xb492492cb6d85c92]:=by decide +kernel
theorem a7:Q 112 [0x5b6c23d96db6,0x145c1bc2e0d8b28a,0x28a286d6c837b6db,0x24b249674b6c9249,0x67c2a59d24925b0a,0x9fabed7a4a7a6e2a,0xbe2ecd7a9e97e6bd,0x5753d249274b6952,0x492485c854fe5db2,0x8fb63fd37361353f]:=by decide +kernel
theorem a8:Q 128 [0x65fc55dd6f492493,0xa4b0ab2492152492,0x485d0ed96170b2ca,0x2a3b6db6c942b249,0x242adb2496485cb0,0xd1d91390a2ac2e9,0x76db6cb4b847b611,0xedb6596c23db2c2e,0x945db6da511e170b,0x85965465e65db6d9,0x6db6d924924b6db6]:=by decide +kernel
theorem a9:Q 144 [0x3687e1f5c8b930,0xe929fcf3c8bc8a83,0x6a87ca6bd2ee9574,0xa7f3c9bcee4567f9,0x65d8fe79e70bcadf,0xca9fce5a5db61724,0x9215649249722a49,0x2494bc8ac3a6fc8a,0xb7a6e2ee5875bd2f]:=by decide +kernel
theorem a10:Q 160 [0x51,0x56492528a9249217,0x43b6d92852492d85,0x492492d2ca924969,0x654924855b249249,0x6c96592485d92528,0xb29ab6da15921520,0xdcbb43b642ac9114,0x5db6c8fcc5f9e972]:=by decide +kernel
theorem a11:R 176 13 (p [0x6152,0x492db0bb6db26d6c,0x925b6db60dad29a9,0x2492492492c92145,0x976db2165c924b4a,0x925a549242a52cbb,0x43b642a491176d91])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d5 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp10u2d5
namespace Cp10u2d4
def R:=j7 B p10u2d4 p10u2d5 189 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u2d4 i n:=d1 Cp10u2d5.safe ok
theorem a0:Q 0 [0x32,0x28e2d8b85d05c8a3,0xa0b85d0514515114,0x5db6d82491496246,0x110000e80000000,0x19259208400000,0x1d0000061700f9,0x50b94bb4bb602814,0x2170b8078b2eda59,0x4514240549241045,0x215159659648ed85,0xd92493a924920b69,0x5249249240080000,0x410c12480,0x482480001f200044,0x190074920924,0x8038000002200092,0x4915860000040000,0x240c92c9041,0x740000058]:=by decide +kernel
theorem a1:Q 16 [0x1,0x1cb0b90000088000,0x1d0000022001747,0x2db0c8a970c8cbb6,0xc291b252a156ca5d,0x2cbb00fdb6d90b86,0x8b012cb82016d921,0x761a2940c8cbb201,0xc8017491490482d,0x90a2542048908049,0x2416c85d2a490494,0xb2caa50da9659437,0x2817c92000000048,0x880320dac924,0x92492290b4acb22b,0x2ca5d91c2ec916d2,0x51248a252485a565,0x96256d90b85d9249,0x249449215d596596,0xdb0bb21524927524,0x8548a2b2c80a0008,0x8800029003a00000]:=by decide +kernel
theorem a2:Q 32 [0x4b225249,0x6130c90db6c96a91,0x2924260110000040,0x9001000b24b235,0xd000009240,0x68000c8240de504,0x4a482422132c0000,0x86092490c07,0xd03dac80d4000000,0x6d46410412089,0xe42110484190da8c,0xb496480058003a1,0x800000016d80,0xfa4924925c8a0b03,0xe02200000000190c,0x82089e4211048419,0xcb2490000000000,0xa400000854565965,0x923b61764924ea49,0x2482d90ba5492492]:=by decide +kernel
theorem a3:Q 48 [0x206f90c01783401,0x9000000006800121,0x3dac901a8000001,0xa000001b51904121,0x12089e5211048442,0x6490daac0b496480,0x58003a220001200,0x20000432d817a491,0x2924924972282c17,0x8001600000000006,0x432422089e521104,0x84426490596082e5,0x884410192492180,0xc2a0a64028920829,0xb019041044f21088,0x2420c82c32c865ca,0x86c9204e921416b,0x2cb29973b6176492,0x532492400d90530a,0x820a6c90274b0a89,0xc20a061513841722,0x28bb6db6c0043648,0x2777282420d8244a]:=by decide +kernel
theorem a4:Q 64 [0x64920,0xa4a9088242211248,0x2196952492252492,0x43249044a2908824,0x2211248241619209,0x6a9248d092347282,0x494080000e4d0000,0xd0000003f009000,0xc8240de4d4904804,0x7409c96ab5492581,0x38000006a00004ba,0x240002c820686d,0x411d2482132481f,0xa491290980018600,0x22004820e721,0x9139644e581b8400,0x80000d01d0,0xd4b5492484c1000,0x340000900100016,0x580dca0924920821,0x324282d6596536e7,0x6c2ec9248d75244a,0x4b9e79e41b8a6e34,0xd1572280d8618a0d]:=by decide +kernel
theorem a5:Q 80 [0x94d03e6cb08b,0x801284394a241000,0x72000001a80000ae,0x3208721025048,0x5f1901904394112,0x904841805900820b,0xe1b0844064905748,0x2252180018600000,0x10020012d524921,0x3000000d00002400,0x4002543492252130,0x52000000200048,0x20e5059644a013d0,0x20000000802c,0xb01515ca49249249,0x1a973cf3c84f1723,0xc8ab91406c30c04f,0x590c00f81404b240,0x440001a00000]:=by decide +kernel
theorem a6:Q 96 [0x488c345,0x8680000082000000,0x105c28000025186,0x8b5c340000008000,0x1008111868b5c3,0x4000000800000100,0x8111868b0d000000,0x200000001061b2db,0x6488584a30186184,0xb84a3211e1a29800,0x8800000000402519,0x67ca61a00290052,0x4000005172c2e17,0x67405205205200a,0x4000000449448500,0x8000b24b2,0x4000000000094000,0xc3728299050051,0x2436192592000000,0x480000064964,0x8000000000520000,0x28400100000012]:=by decide +kernel
theorem a7:Q 112 [0x1280ee0,0x47800000000001bc,0x800000000165,0x254a21c2943fcb28,0xba59520fe90944a2,0x50d8d74a24a250d8,0x7712cb286fc00000,0x240806000000a,0x44a30d1602000002,0x4000002dc8e40,0x16e472000,0x251868b0d0,0x20000000104,0xb86b86196db6170a,0x5c2800,0xe40439492412]:=by decide +kernel
theorem a8:Q 128 [0x500838,0xc200000000063802,0x8041c61000000000,0x2fc01401fe308000,0x80000010000222,0x89455296c0b85145,0x15116501b0122d84,0xa42434a4,0x9c8fa0a522f2ca3d,0xe596516e08b84105,0x90ef1bea545b4828,0x9242bc245b128e71,0x286c6bca08790702,0x9000a40000029a45,0x3803fe52da9651ef,0x2ca251de39d0148a,0x4000678000004f8d,0xf0d8d7528033c000,0x200008d8004b89,0x461a2c3400000080,0x41c8410432,0xe5215e9249041144,0x2225a6914e2a2391,0x8e02205200088000,0x2fd0b74964c3,0x4857d229d0027c00,0x25c08d8020804000,0x80087590944a107f]:=by decide +kernel
theorem a9:Q 144 [0xd9,0x157140000000000a,0x56453d0a00000000,0x24004fd0aa258651,0x804000004,0xc8a3e1400000013f,0x48c365a5db06,0xd24806d00a008209,0x67092230d161a00,0x400000002215,0x2586510000000800,0x24a96516419d,0x2005965402496a02,0x4924914564560ceb,0x22b6a911654888d2,0x28a4924b5496bb4d,0x96186030db7204a2,0x9000000000029dc8,0x400000004dc,0xa3904dc00000000,0x978dc8000004000,0x9784461a2c3,0x4000000800000004]:=by decide +kernel
theorem a10:Q 160 [0x16,0x9170b8b62e1716f1,0x6594d7e14078501e,0x96523f2e94ebedb6,0xc03082c8b7a34fb6,0x588bedb0946c8b7e,0x67c6c8c3ec087ed,0xb039e3238f80041c,0x4000100100825,0x1917fc3400520000,0x804065c61344,0x5df09a000df80008,0x20024a0360000,0x29000000b2932a,0x94db9af0a534f2ca,0x2cb28f796548d3a4,0xb3ca3bc4a250d86,0x1e94496501b0d95f,0x33f2ca39e596532e,0x25c0c7e1b0c8abe9,0x76db2063d6000000,0x800020029d965964,0x2e2cf85c37f6db62,0x76c030dac906d06d,0xa24024a2090670,0x8361b2beb15758c3,0xa0d86c6b86d06cbf,0xa0d94f4924922ee9,0x14748b7a2ce1b2bf,0x2800019e00000029]:=by decide +kernel
theorem a11:Q 176 [0x36982090c907,0xfdb2cb6584a365ae,0x7bc6032c30db6da,0x6d00771b2d76184a,0x301961b6c251b2d7,0xc251805861b00de,0x361365aec303ce30,0x196186da50308000,0x721b59641,0xb5825960dedb65c9,0xdf5b558fbadaadaa,0xe4361b5ceab9d524,0x924b54b54b5c8fba,0x1400000040000480,0x290800000000004b,0x9490e65c25974944,0xa8494612ca03629d,0xf3dea52dcb2ca79f,0x914efca000000000,0x14ed30950c30d8,0x65ae5b6d82c00004,0x521645bc54a,0xa6df6170171249f,0x4a869b05b6246c03]:=by decide +kernel
theorem a12:Q 192 [0xa01,0xbf18400000000400,0x440081c6cb5c0ff,0x8c02c30db043e324,0x2f80083c00040001,0x107230d1600000,0x80002000501078c,0x20000000005f8010,0x3800000000723900,0x39186,0x8b0d000000001000,0x391816345868012f,0x201000061000,0x722ca2,0xcbc8879773c8b2f2,0x235cf32f223dcc03,0x91790ff8722f3cf3,0xcf3a723901dc6439,0xf78a2f3cf3c894,0x6f3de79c5147210,0x38c3900ff8bc8bcf,0x3c84854a0a21f6c0,0x5c4a950d02c86c03]:=by decide +kernel
theorem a13:Q 208 [0x4461a2c3,0x4000000000000839,0x1868b0d000000200,0x800088c3458680,0x100000000811,0x1868b0d000000200,0x10720478c02,0x27145e79e79023c6,0xcb5c1138c02c36d8,0x7230d161a0000004,0x1000041c8c345,0x8680000010000400,0x107239000000000,0x391868b00000,0x2000083918163,0x458026e000040200,0x104a30d161a000,0x4000000020446,0x1a2c340000041000,0x8111868b0d0,0x20000000104,0xa30d161a00000040,0x204461a2c3,0x4000000800000004]:=by decide +kernel
theorem a14:Q 224 [0x25945,0x46f8d340184145c6,0x8020000440000000,0x5486512c001000,0x8000854961a,0x2880000800000004,0x48054961913000,0x800000000000c2,0xa2e340100002200,0xa30c000000,0xa2a4b2260ad,0x13000000c0240020,0x5184c2e3500,0x8bc0240000440800,0x854961a28800,0x400010012002,0x80d045e82090885c,0x684905120820a0e4,0x61a2c34000000800,0x200008251868b0d,0x2000000010,0x4a30d161a0000004,0x272308000,0x391868b,0x4000100004]:=by decide +kernel
theorem a15:Q 240 [0xa9,0x2c32260000100000,0x10000001b19201b4,0x924924b658641b4b,0x64686f6db6d28345,0x4b0001820000,0x96000000259525b,0x9b252a0b0d91a25,0xda5952584c8da404,0x9e00004000000899,0xc610d94d00002900,0x52040000008da4be,0x92c3454a01238000,0x10002002452ca99d,0x2fa5706a3f11b025,0x49e10c8b612091d6,0x47e6ca6848250841,0x251b41095248048d,0xc540352ca6ca0010,0x30828b8d400,0x8000110000040000,0x248dc4a00800000]:=by decide +kernel
theorem a16:Q 256 [0x2,0x4a5c4a0080000048,0xe00ca251e2500080,0x247000965154b,0xa8fca1cd08fc0184,0x145c680200004408,0x9b0a28c0,0x18647dd0a,0x2000024000,0x31927714009fc000,0x8000012022f1926,0xf428000000800001,0x2053b277c1bcb649,0xbf0c2e0dec1bc962,0x52cb6356146105c6,0x8000011020000001,0xab4428c000000064,0x6814000000400000,0x5232345003a00020,0x8bc502877234,0x20029000000a40,0xab44301000000,0x2ba30c3458,0x100000000800]:=by decide +kernel
theorem a17:Q 272 [0x18508241649,0x249242a4b2880000,0x40001001221525,0x868a200000010000,0x910a92ca2510000,0xa40240020000005c,0xadc0b85d2f22a228,0xa28a99c5d8535015,0x578aa5c5452fa430,0xb953a0b0b9478a2a,0x5f145145145018a2,0xab715578b85172a7,0x150ab6c4850e2a02,0x9a95f0162080a6e4,0x9dc5c2502e53f84c,0x2e18072e976db637,0x41647dc6976da5d,0xb094649bf0d00148,0x8040001209056,0x28a92c2644c00000,0x100000004182000,0x20000c000000,0x800000a806a594,0x1b28004000012780,0x30828b8d40080001,0x1020000840000004]:=by decide +kernel
theorem a18:Q 288 [0x41b12800000,0x2580320d8940,0x80000004b0001,0x8417002000044000,0xd85146000000,0x952090940a,0x8069241211208515,0x2591300000004000,0x104a323ef8680,0xa40004000000804,0x140b8d000002cf02,0x1a04ab3c21,0x922120afd7268a68,0x4825084820a0a05c,0x6800001638100000,0xd1454961322620,0x100000004e4,0x4a1639a29a000000,0xafc000006a28a28a,0x22a088aa7d000044,0x4fe052000111,0x5059248a49248914,0x549644c000000100,0x402090518402e3,0x400000afc000000d]:=by decide +kernel
theorem a19:Q 304 [0x28a92c,0x2651000000080000,0x2228a28a22a088,0xab5d000044000005,0x8148000445482c92,0x452485185c000000,0x146100b8d00,0x2e7000000000a,0x3600000000000518,0x6000000000a30c00,0x5145171a,0x5c2e97915114514,0x5d82028a8dc5476d,0xa0940b96f8c2e180,0x7b2345da5db6db2d,0x70940b96b8185cb0,0xc4bb6db4c10484d,0x90d2edb2cb65ae12,0x8c06c30c36db6745,0x52ca0d9408000200,0x12c018417002,0x44080001d000]:=by decide +kernel
theorem a20:Q 320 [0xe461a8000000000,0x100e461a80000,0x580001480054e,0xa58644c000020000,0x20000039186a000,0x2c0000a40a2,0xaca6532262950a85,0x270a924924922560,0x80000001b01b0d,0xf20361be4368dc37,0xca32a0dca6cb2f32,0x8946cb5c30946016,0x186d85171a008000,0x17b8000000004abd,0xc21922105c9a29a1,0x414082028b8d004,0xbbc000000014,0x6105c68000002200,0x1285dfc9a29a0,0x88000000011442,0x288a8222adf40000,0x88740000002,0x2884324424173ae4,0xd14d0904a1090414]:=by decide +kernel
theorem a21:Q 336 [0xbc8442,0x3800880b9c008800,0x36180800000005,0x4961913000008000,0x15258644,0xc000020000000000,0x9644801b42a7524,0x9249149219644801,0xb42a752492491492,0xcb224001b42a7524,0x92491492145c8e17,0xb85c8e156be245c,0x282c5972391476d8,0x17b68251b0c30cb0,0x976d82230d4ac36a,0x880000001a,0x8142205a70a05058,0x880002,0xc61af204a2900400,0xe8000a42,0x230d161a00000040,0x4000004128c3658,0x6128c3646e1b6128,0xc3446e1a00000040,0x209461a2c3,0x4000000800000004]:=by decide +kernel
theorem a22:Q 352 [0x320908db2741,0x1292484484421c92,0xca24c9e360000627,0xc5c0000498fa,0x25a4894946f02580,0x18b80001049bbc01,0x20080182492412c0,0x492000000,0x32ff1512d294000,0x740000000a03190,0x410400bb12104104,0x890801400c5171a8,0x148000440004000,0x108000a03cb0a05c,0xc3d0000148618000,0xc1c0002c06cb,0xfe54924923734d85,0x7f9a07c0c8648017,0x6242082090405152,0x58644c0000200000,0x25592191a8,0x8000100000000000]:=by decide +kernel
theorem a23:Q 368 [0xb058000001,0xb780003400042004,0x90c822dc29089089,0x16c6c924165a56ee,0xb42926ce9248d492,0x4a1ca24ddc000000,0x126de896924,0xd9f0d08258000021,0x209000048104844,0x1052a0904924924b,0xa72c00029000148,0x68e000042cdd4b4a,0xcb2d2e9655296c36,0xd3d22da67e922da4,0xa16bf2ac9aba4b22,0xda412db0db6db24d,0x3c01001480000000,0x93474933fc30c,0x412092,0x6693374924cbd0c0,0x4124cc0900,0x640000000f6012,0xc800000003d800,0x1200010412187d04,0x2a4824824924b24b,0x2c2e8000004b0031,0xf00434804b0692c0]:=by decide +kernel
theorem a24:Q 384 [0x24b001,0xeb80090000007beb,0x60f7c00f3c000000,0x2440000003000,0x900000006000000,0x600000520000000,0x2c28000000000,0x187c208240,0xb6b0a8d492412096,0x179524b22dec6bd7,0x1cb800005b00000,0x79e06412403c7d2,0x9a12492242448414,0x28525acb2c8999df,0xed85c5bc938f4942,0x5b48944928949267,0x76e6bc784d64f9c3,0xa5f75e6b7784d77e,0x9dbbaf0e9c39f000,0x37f0000000313a,0x15249272e1278843,0x6f06863e90a2b87d,0xb248e69aa14d9d1a,0x9c7edb970e9248fc,0x7b86fe0d10834317]:=by decide +kernel
theorem a25:Q 400 [0x1564f,0xdd25900d0c864b21,0xb6c90c0000014800,0x4b2414850412,0x2d80912924905b0b,0x9429245b49249241,0x2c90548a82410096,0xa905b6403c854924,0x92482cb2414428a8,0x24824900d0812752,0xb6d905054846904,0x905124a869211a25,0x2180105200020800,0x208240221695965,0x807b6150a03c2a48,0xb692492480623118,0xac46496c070474d2,0x8d27ba6492409258,0x94863400002d8d40,0x4a2596c,0x6920000120000000,0x6173ef083685c,0x837b4bb6d85970a2,0xca28a28b9f3e34d3,0x71b9f7e01e32c9f3,0xa1706d2c106f6186]:=by decide +kernel
theorem a26:Q 416 [0x42d2b2cb6d8542,0x80f0a922da4924ec,0x2f0b2d8542a01e15,0x286e924924942f49,0xa03596403c807b6,0xc2e170a9284e2383,0xe92492192150a806,0x92492403480628ab,0x6501f20b6d96db60,0xb2cb6c1249aba492,0x916c0489490b03d,0x659407cb6170a85c,0x2a4a0ba4a1492468,0xd0b4acb2db6150a,0x3c2a48b69248069,0x274062e028103c00,0x5200000000028b9,0x407cb20b65b6db64,0x84a034f870a28ab0,0xb80790b8515669f0,0x8a28a2a580029000,0x82c000034700,0xa425921524cf,0xd249fba4921184b2,0xc2a4cfd2492493ff]:=by decide +kernel
theorem a27:Q 432 [0xc4a4b0,0xcb420000b115c050,0x8020000004802596,0xca149249b3a50a41,0x8af961700f28524,0x926ce92480192432,0x8070a0908900c0d,0x92416d8514550a49,0x24924004844f1905,0x48a824224035b251,0x1c2113f2ca114558,0x54924807924924a1,0x4a86a23a252484c8,0x8a4520000d088820,0x8200208209b0d850,0x82082db6c904b0d2,0xa49048529210a492,0xcb0000a40000a400,0x9242c9614685,0x27ee1048b6124924,0x920b24b618541248,0x2092416592d82170,0xa943f09248249240,0x342252ac2e140029,0x148000a400e80,0xd0b4acb2d2ec2e15,0x245b492403493a03]:=by decide +kernel
theorem a28:Q 448 [0x404,0x2001004800008000,0xa28b0800000000,0x84008642a01a,0x85249467d924a114,0x5596c86db6db60b2,0xc28ba14924924928,0x42cb0a2ad0a49249,0x24a10b2585170a92,0x4900d28be9240049,0xc8201c282422403,0x1b2482c96145d0a4,0x9249248d0b2c28ab,0x429249249250ac80,0xdde1c280c514597,0x2156c2a15bbc228a,0x28a30000000000a4,0x590a92492491,0x6d2492409690c012,0x36f000031,0x2104845743285040,0x3850484480606c92]:=by decide +kernel
theorem a29:Q 464 [0x14501e5850,0x2e98e80003ac0029,0x25f8029010c8,0xda53ca924a1492e,0x52490a6896e22b88,0x41a25784257ec801,0x713a4fca9244a492,0x49c3a9792e6c329c,0xd05fc8ae1d47c8f3,0x6184d93e85c4c979,0x1f21c47f00000001,0xbf8000190c92005d,0x89090482410502db,0x28bcf22a494292,0x49210a5024100900,0x42000000008de05,0x2000000124328504,0x8477480636492251,0x292c806860000030,0x1000b60000006d20,0x2090c828ef0a4128,0xce368524946f4925,0x19d0d08000004200,0x8021000241564fdd,0x25900d2096586db6]:=by decide +kernel
theorem a30:Q 480 [0x5,0x145168b8a28a30bb,0x2c4bc7028028a2cf,0xf368bc343cd06ea8,0x7ea0e0594f0c2372,0x4f3cf205d90bc8a0,0xb585164ff228a6f2,0x28b3ff0bb91673a1,0x74228e41ec51c8ae,0xdc5167fcef125c60,0xebc4f7c28ab91667,0xa58584591e28a2ba,0xfc855851416b95ca,0x5ce3525ca2573cad,0x79e673a9de855c8b,0x33d61643f2e9f95a,0xf339d4df9ae8542c,0xcf4200012c00047f,0xf60073e0049000,0xb600016010,0xa9249246a491a904,0x8000000000000121,0x65b249249249248d,0x1512d29650000096,0x397000140632,0x82425ba005d8909,0x482448414028018,0xa2e3500290000881,0x2dc0108000108004]:=by decide +kernel
theorem a31:Q 496 [0xa,0x1e10b29a00000000,0x1a28ab2c4e3,0x4952a170a922da49,0x225244926a1437b2,0x57e69a8d519d42a9,0x38190480ab627249,0x2491292810c96852,0x4924924a3628ab2c,0xb1aa542ec922da49,0x225244928505acb2,0xc899b9db0b8d2524,0x942ea48948948505,0xacb2ca4dced85c4e,0x4925080d244a4493,0xcf396171a49a0000,0x2c1b000042e800d,0x1600c8240de50a,0x89152852495274a2,0x42f2b2d946c6490b,0xb6db215259443400,0x4d210000020005,0x15659131605a950b,0x89d50a9235248949,0x590256145d89db9,0x492492547d285248,0x5756593b4adb6176,0xbb0a92493a9d4921,0x416b2c898b6e76c4,0xec2a4a175244a489]:=by decide +kernel
theorem a32:Q 512 [0x174a28b80a6,0xe414a2a78a890852,0x65145492c89431a4,0x80000002d8000000,0x252cb249258e2a78,0x3447710808e2a492,0x4aa3859e0d11bc42,0x1fa1416b2cb2937,0x3b61713924942ea4,0x89489406412400a8,0x5c4a490489082240,0x590480e4d14d0922,0x5285208282e49048,0x2000028171a00000,0x840009da5d,0xb64865a552ac4e5b,0x138009243242a492,0x492a6e06412410bb,0x1392492491280c82,0x429f802ed8909537,0x492a5e8248902e51,0xb1b25b2c960964a1,0x844128da4a8ba02,0x5000000000440000]:=by decide +kernel
theorem a33:Q 528 [0x164b217229,0x2492492492416c85,0x48a490492492c801,0x2c29218000000120,0x5200012157f24,0x5052141211201809,0x248259650a492491,0x6d28520855fcb0b9,0x429240349245b492,0x92c8201a2824224,0x24920b6c28a2a45,0x24924924824101b0,0x15050a49241048d5,0x92591a4800000d00,0x92400680124b0,0x25800000005b0,0x2a49644ac6920,0xb600000049,0x22929129644a0000,0x4b0007ae00000009,0x1524b22563490000,0x4b009000aae00001,0x205d28a2e029b905,0x28a8e2a24614d945]:=by decide +kernel
theorem a34:Q 544 [0x514516c38a28c28,0xbb2c4814014534db,0xf0d7f3427d7f585,0x2aff86102a52ca0,0x48000240000000,0x60019215dc017624,0x2412091210502190,0x18372a4924928524,0xa5492429a2bb8abe,0x21068ade10adfb20,0x5d2ca9249129249,0x20b6c00a2a3c8a92,0x49129249244a4920,0x1a18000400002000,0x4896a924ab3a1,0xa100000084010002,0x4805440000000,0x10c854034,0x8a492ace12492482,0xd90a8a4904924920,0xb642a8524b649284,0x2d90aa1492092492]:=by decide +kernel
theorem a35:Q 560 [0x5,0xd94192cb24164b04,0x204a2b0e80940000,0x88000afe8594,0xd000000000000028,0xb8502e52a142150a,0x85145350b2edb25c,0xe69a8d559d42acb8,0xa2e194a85085490a,0x28a32c2ad9249249,0x2832c02285345492,0x482892196039428a,0x94292494486580e5,0xa2a492414492440,0xa68a680000000000,0x48000c8201142a24,0x5492495970a24851,0x70b82c2a950ab129,0x2428c02c2ec4842a,0x4824ac7a44848659,0xe50a2a49244a492]:=by decide +kernel
theorem a36:Q 576 [0x174a,0x69a68846580450a2,0xa492414490aa5150,0x14d028250528b3e8,0x214d170aa515014d,0x28250528b4e8214,0x9170012190403c82,0x4221b24b2492ef16,0x9c1a0d1080be2a49,0x59f0bdc1a0d1080a,0xe064120051712820,0x82448400c82400bb,0x1212482448400590,0x407268a684894140,0x8202e490482000a2,0xe340000000000108,0x36976c90d96ca55,0x89cb6032092005d8,0x90924122420a0012,0x324284804a9b819,0x482176272492492]:=by decide +kernel
theorem a37:Q 592 [0x24b0c9000000,0x122acad,0x7a4b201a41248248,0x24965b1a48000048,0x364073,0x29a29a12842565c2,0x810486c00a28a912,0x90512186400a88b8,0xd092b1e140825084,0x80c80c2e4681504a,0x1092563d0a8acb2c,0xa4c8ed85c4e4924e,0xa49244acb0596448,0xde165346db6d08c,0x325906d0bb64486c,0x37a5d9f7edb6d0e0,0xd8c124036836927c,0xe904924860054912,0x82892432c824924b,0xa1015dc00000000,0x2cb8000002b78000,0x1b0d8e4361b1793,0x506f90daff179e61]:=by decide +kernel
theorem a38:Q 608 [0x1,0x64b2756483602492,0x49242f3a012450a2,0xaceac4ad8d2506d0,0xa85270a95df4924d,0xa489490a2acb12b1,0x38d254a854293854,0x9249225248959248,0x3602492492175d00,0x85272c4a2720da15,0xa4e152b9e924924,0x90a4e44e58941b42,0xa149c2a492491292,0x496c00155c000000,0x124906c04ea490,0x4866d04b25912b20,0xd808595224249129,0x4124964960036b6,0x4890820924924825,0x964b1b9b00000b60,0x20db0d6,0x75d595c7ca13d86f,0x3a1b0df21be4d44d,0xc8a5434adfa37549,0x3bac2a28541b0ab0,0x4924901904801762,0x420820912100b641,0x602e095b70820824,0x30901524b258d24,0x240000000000]:=by decide +kernel
theorem a39:R 624 2 (p [0x12,0x5865800000000000,0x91524b258d24,0x240000000000])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d4 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19)))))) (A (A (A (A (s a20) (s a21)) (A (s a22) (A (s a23) (s a24)))) (A (A (s a25) (s a26)) (A (s a27) (A (s a28) (s a29))))) (A (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))) (A (A (s a35) (s a36)) (A (s a37) (A (s a38) (s a39)))))))
end Cp10u2d4
namespace Cp10u2d3
def R:=j7 B p10u2d3 p10u2d4 626 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u2d3 i n:=d1 Cp10u2d4.safe ok
theorem a0:Q 0 [0x6098,0x4104113006c68b24,0x912040030c12c002,0x381009009009e001,0x547440e889804fd,0x14d14c4a15159133,0x2ca648ed85d92493,0xa924920290088040,0x470004aa2890ab2,0xaa55555080110020,0x1008040001000008,0x403f422082006,0x4000880880000022,0x1001b84400,0x800904d2292c3045,0x16a300b0004e0064,0x246a004c04c2600,0xc130828105000bc4,0xc8cc525920080400,0xf80290208208208,0x41000805405e115,0x51451290caa01145,0x545545555500baaa,0x8aaaa2aa8a2a3064,0x9242414492494492,0x4107104107106030,0x19000138004001f0,0x4aa0a805d54aaa,0xaa00838800100820,0x2080002000002d0,0x410510a0b092184c,0x80080012,0x4cd222a281d14d14,0xd14c4a151454681c,0xb2994c91db0bb249,0x275249248a2a3064,0x924ce120a249249c,0xd124904104107106,0x492408004c007844,0x2002491291586003,0x3266016008004c6a,0x92462420a050,0x2805484c8c39ac90,0x10080290208000,0x2082080228a28c24,0xf0984828c6622e,0xe24c060208324912,0x729a6674c061301d,0x5964164964964104,0x1041041041c41041]:=by decide +kernel
theorem a1:Q 16 [0x6642509,0x8249614e66965a4,0x300290080030c000,0x229008258609702,0x40274108149649d,0xe741658c000010,0x800800100800100,0x8aee89da411fa2a7,0x442b2b2c9d056db0,0xbb2152492752493a,0x2ba987a22de881ce,0xa15d59640e4e83b6,0x17642a49245b740f,0xe92403c0b7285487,0x5059655965339659,0x2aaaa9521a0732b5,0xc0a0712e821d249d,0x7716c38c380ba0ba,0x7f21ba137757417,0x4e60820820820820,0x16110800802c005a,0x442cb0a01628a402,0xc120160002320045,0x8000058502002040,0x22a20e215cb0b900,0x4022004400880100,0x8000006242082,0x80a92c264662900,0x801988a4010000,0x410208b2077088a4,0xa500124522994b3,0x2304432000190026,0x350c92004c019108,0x2811302088991873,0x49648400cc40003a,0x410412622080000,0xcc8411211210950,0xd12344067c90148,0x1001481008201004,0x518881be13098482,0x89cc164145dc4904,0x104104180c92614a,0xa1040670b017d64a,0xb281c8a072072aab,0x2954ab2ab3904d28,0x9209a40041308201,0x3a84030140000000,0x2404400000020057,0x1001d0884826961,0x83b9100004308b0e,0x8a40013098009013]:=by decide +kernel
theorem a2:Q 32 [0x10a8a2b2d1,0x6589488a8a38a072,0x2a6254c4a98948ed,0x85d92493a9249245,0x151828c924241449,0x249449241041041c,0x4192491145468a32,0x426128a24924a24e,0x2482082083883249,0x204422116c520201,0x54522132ab295542,0xa090c805780588c8,0x86000004e00451,0x9181408244228a2,0x8e21144542a22a00,0x8441c44008829071,0x80580007400000,0x256422422d8414a8,0x91282dc4b4cb286d,0x1480538008a400c,0x300520033c094200,0xc7c220084017e005,0x50476400ba549249,0x2945328a65444a0b,0x712856555164e6aa,0xa0b2aaaaaa435550,0x4155555565555555,0x565521aaaaaaaa01,0x75550015e0400a70,0x4014485486aa55,0x5552a4a244000040,0x2010710080002088,0x107100400845109,0x181052041145144e,0x61144542a22a0084,0x41c4400882907100,0x8058000740000019,0x4e805400a8015122,0x5248613000000000,0x1228c0022451452,0x20e3a2a7444e881c,0x4a45148839659039,0x222e15117245b491,0x4ea49249145460c5,0x1d32980a20a27365,0x1651751071041041,0x65820820820822b2,0x48410416585c80a2,0x94c8a532014e8053,0xa00003a000c32613,0x984b2cb2cc663b1,0x921b30878b92412b,0x29d742082953a299,0x59a719659500d814,0x8618018629148388,0x45201118609f000]:=by decide +kernel
theorem a3:Q 48 [0x22914546014,0x8865411220950545,0x2216256170a00088,0x24000001d0000060,0x48a10448450590b8,0x9254cb2550b99c92,0x48948a256a9228a8,0xd1441de8928928a2,0x892c929344965964,0x945d6582c9642613,0x24942a28acb45964,0x88a8a38a9915312a,0x6254c4a476c2ec92,0x49d492496c4a1515,0x96596256254c9144,0x8a4e176489493a92,0x252490432073ca32,0xc89c84a854cca029,0x2a40670144924428,0x9229200624208208,0xa92c90000801988,0xa4002080002082a2,0x2a28a8d10519a0b3,0x122cc08b05445451,0x47039c5c48b85472,0x28e245c2a389174b,0x91118ae8bb017f6c,0xbd8000120044841,0x51998931991a2650,0x800c0000410010,0x4e62010008a2a346,0x4924251449249449,0x241041041c419249,0x10a8a2b2cb459222,0xa289cd4c8a989531,0x2a62523b61764924,0xea492496c30c8544,0xe105c8a42e172394,0xb91c8cbb6d99db02,0x4508281141642ac4,0xa2722a6592aa0a8a,0x1733922525122895,0x1208211050249618,0x1391000100242200,0x90c800904a086c,0xb224041b42a76512,0xa48289209a414481,0xbe10a88a8a2a3441,0x451c0d7166245471,0x22922a22a28a385c,0x2a389172385c48b8,0x5474b9115d176db6]:=by decide +kernel
theorem a4:Q 64 [0x130041040,0x41548a25259200,0x8040040008104104,0x208000090001041,0x40549139159200,0x201001008104020,0x208201454454454,0x51470b85c2e470b8,0x9170a4e051471229,0x389151c48a4e9722,0x2ba2edb6c2a3a226,0x43f453442a2b2cb,0x29123b61764924ea,0x49249145460a3249,0x905124925124904,0x1041071064924151,0xc4a251087e254c4a,0x151596594891db0b,0xb24927524924304c,0x2111222242084a89,0x44a2512b24006017,0xe010080290208208,0x208208022883fd14,0x6130984a28924928,0x92480c20e4a2e823,0xc1724920c4841050,0x4448405491381391,0x4800002011480041,0x20820a8845147,0xc2e44228a2a3151,0xc884c1fe2a389151,0x451c2e151c89395c,0x88ac8bb6db215145,0x68b459625222a28e,0x281c8a9895312a62,0x523b61764924ea49,0x2494b2ca0548a245,0x1119511836804454,0x6546596505b8a8ca,0x8ca1b94362ca8b22,0x83df0a4508281141,0x642ac8a272281cb2,0x55965022a2c9cf0b,0x99c924a2453aa241,0x5044104922522b0,0xc0024224a8c005b0,0x9088246a0208,0x644a4b2244a854c8,0x9503be5482893292,0x4520901890820820,0x2a44ac9002006620,0xa40000824c44100]:=by decide +kernel
theorem a5:Q 80 [0x304c21112,0x1042200f748a2525,0x920092f100800cf0,0x5204804f1041008,0x2400001300400044,0x888902a4b244a251,0x2000010080402001,0x410402099108ac9,0x10b2091c8a272282,0x7915b228e170a924,0x9949249044844844,0x8880a88c32400048,0x4801d0012000,0x28a82c80a2ad9125,0x64aa15122a24a8f3,0x39244a6524912891,0x8908252040549648,0x408c398a40020,0x80002088a2a34518,0x4c26128a24924a24,0x92cb24a2eb2c1724,0x920c4841290202a4,0xb099187348000520,0x10400010445151a,0x3249267094512492,0x5124904104107106,0x4924189082111210,0x880a922512b24000,0x75c40200a4082002,0x104100048000011,0x222240a92c91201c,0x8800004020100802,0x104020820a88a8a,0x28e191170451151c,0xc8a8e24545147322,0xe449c2a395c8b22b,0x22ecced817820020,0x110965b224800080,0x161d07b0000e8098,0x90480480100a40,0x2a4b244800004020,0x100800082002088a,0x2a306426484828b2,0x492892482082082c,0xb06492400f601100,0x20000200aa885454,0x2aa2a00804020100,0x8040040040200000]:=by decide +kernel
theorem a6:Q 96 [0xc,0x2954208a8114164a,0xac49289c8b38a072,0xc9565455164e6955,0x59c9328269448a75,0x44b02450820b22a6,0x450ab299624944e4,0x49c52a85c13c0bc0,0x8ab34924ea892051,0x2124490ca0824914,0xca456180a41211a5,0x4600618029005700,0x90887404c0082112,0x4490925864413910,0x1002c3a0f60001,0xd013001209451518,0x28c26484828b2492,0x892482082082cb06,0x4924a69bdd301933,0xa602236590599da2,0xc90d904104104104,0x107f60820804b008,0x91112205cb0b,0x9220115100100100,0x804020e201000008,0x80004022542a2564,0xb617652a17239123,0x22b2d28191976d80,0x8c6565411590555c,0x8a2b32b255944aa8,0xb2a34aaace499413,0x4894ca21174ea09a,0x4b0c30950a895921,0x2a15138459097239,0x1976db33b0cc8489,0x8104254895920291,0x33100520082010,0x498882008a2a3064,0x26484828b2492892,0x4820820838832492,0xcc8489810425489,0x1323315920290052,0x82010498882008,0xa2a3464924251459,0x25945d241041041c,0x4192490664209130,0x212ac91226666290,0x52200662290040,0x40209488c22e0c9,0x248482cb2ca2484c,0x9041041071064924]:=by decide +kernel
theorem a7:Q 112 [0x57,0xc0020029412a82ac,0xaaa8555400201008,0x10080402000010,0x5145468c92484828,0x9249289248208208,0x3883249200104d08,0x104c208019600044,0x440000000000010,0x3d844055c0400482,0x6914134b0c110147,0xc80480983426,0x3404c018260168,0x2810050e44c8cc52,0x5921003126000290,0x2082091262224000,0x1826104484100a7,0xa448d16480097810,0x148020900804010,0xaf2029e8a45144a,0x432a804515515550,0x93aaaaa2aa2aa2aa,0x51c04fc2613710,0x8025e0009544278,0xa242a127552aaaa8,0x4008041008000200,0x80401890820820,0x2a4b099198a40002,0x66229000820000,0x90229100a8228228,0x2288544259443400,0x100000811,0x45468c92484a2892,0x4928924820820838,0x8324920400252209,0x4004922522b02c60,0x120f6008004c04c,0x1248241231210,0x411304405484c8c3,0x9ac900200624c014,0x8104000104893111,0x20005a0821224d08,0xa214161248988600,0x820020024,0xf6023e20100020,0x4aa2aa215598a855,0x9aa2a00804020800,0x1001000006271285,0x45659644e151c4a2,0x41c712a6254c4a47,0x6c2e992493a92492]:=by decide +kernel
theorem a8:Q 128 [0xebb8ba65301741,0x7596596596417410,0x4104105960820838,0x2482180a01405000,0x10010000006dc0,0x809001bf010800,0x10984401c891505,0x84401c911724920b,0xfa46a49249200960,0x400001b710029102,0xa2f2c28045471a91,0x8000201042ee01,0x4d0080010080402,0x1008040201ec06b,0xc40088000014aa2a,0xa20155662a155150,0x402010088080402,0x1008809a2000100,0x10889101212a96,0x4ca244cc8c006432,0xd0c810410410004,0x92c2de332104194e,0x8492c29ccd38a4e8,0xc00a402000197148,0x69c40013ae881a7,0xcf8653a015002a0,0x8080544895921341,0xa000000000010000,0x429c2200e4ee,0x584401c821764924,0x831e924920bf8100,0x65c400a7420c7,0xa4b0073a8d4e8c8b,0x2010080402010,0x804000821770096,0x30e200000542014,0x17f15915dcb0b895,0x804559804020100,0x80010080402085dc,0x20100804160b0b7,0x859e4924349d5664,0x92482c9241041041,0x371921b240104008,0x8228018500000024,0x440000440000000,0x4004194880124b26,0x72230015f0012110,0x9a8c32116004c04c,0x4209048021098cc8,0x410410952584c8cc,0x5202900400cc4522,0x104020931004891,0x15140e8a68a68a68,0x91151594ca658948,0xed85d92493a92492]:=by decide +kernel
theorem a9:Q 144 [0x505ea04be820,0x81ab73961721104c,0x444888911120000d,0x740068002cd1ec04,0xd404a05834935414,0x17af2b2c283451a8,0x3d8241ec12016090,0xb00006ba0034007,0xbd44cfa93a926ea2,0x57d4268b241649a0,0xb0fb87bc93d92cdc,0x59213099a1324902,0x5fe44ae845e0b022,0x74102c1a49ab9e44,0xe2720b127891c54,0x2f22a00006861c40,0x88047e088dc1a09,0xa89001a0000b47b0,0xa80150404d4b542,0x2f05a49098000000,0x804120020006098,0x113a44c084483fe9,0x122605c49ac9001d,0x7100312600948104,0x868104893121a200,0x16a0054114121aa,0x248b49131244e000,0x1200200062,0x4209482242a4b098,0x173a690000801893,0x1290041040008200,0x5a058054114124f3,0xd44282d02d24a413,0x4120104,0x200090480805221,0x525912891302e087,0xc000020804400410,0x410410410505e889,0x10b867d13041fa29,0xa21416b2cb29373b,0x617649250ba92252,0x5c927b4983df20f7,0xc881c07fc0a05379,0x5426a92282aa2c53,0x5166aa084c554545,0xaa2aaaaa1cf15559,0x8a6ba2aaa9aa8a2e,0x48a105002d044e4,0x8b89254cb255415,0x664f4d0b8965246a,0x516a89512003ee00,0x208000525521322,0xd648020800104004,0x209a04008041344,0xf780f384c3be,0x2010075c00014a82,0xc269344aaa873d54,0xaaaaa10020104d00,0x8200041000201000,0x3d80e38804000801,0x4a82d545aaaacc54,0x2acd515004020106,0x1000208041000200]:=by decide +kernel
theorem a10:Q 160 [0x177f22e,0x70855f00a9d05002,0x823ca22df398e452,0xe2a179150040b5c1,0x498801100b3c1163,0x80512000030e0000,0xf60400000a555,0x444541608afc542a,0xa2a0001011002200,0x4115b8809a200200,0x2d1ec40526a005,0x400a82026a896a85,0x5e0b492426000000,0x20104800800542a,0x2a7410034a051e82,0xa010004bc0800200,0x13b8100040020,0x1a000408050820,0x6140a150b300002,0x8000004001020,0x1c84037e80384,0x4053e00556580151,0x5ca4924924942972,0x483df20f7c8a5c0a,0x3c0a0537955104e6,0xaacc509aa48a0aa8,0xb14d459aa92a8213,0x54554545aa2aaaaa,0x127155598a6ba2aa,0xa9aa8a28140a0017,0xa48a8502e4a8515,0x156685592a145455,0x9a1562520a8a00a4,0x4100082a90991,0x59200104020104e6,0x4000804080100,0x880004b000104004,0x485484c8b5920010,0x404000810022026,0x88000287027f1008,0x4ee0000a5416895,0x556554aaaaa00827,0x3008801008268040,0x2080002080010080,0x1ec09bc40200040,0xa5416aa2d555115,0xab354540104e601,0x804020c2010002,0x800820004001001,0x256a09108a92591,0x2b504e840001b0d0,0x4c04c1a2104824,0x1209145415010058,0x44a14610722a00d0,0x810004005224,0x6242082121,0xa8942a4b09817126,0x8944800036900410,0x41041224c4111248,0x5a0580541141141,0x21a96a81696484d0,0x4800800]:=by decide +kernel
theorem a11:Q 176 [0x1852a841408a,0xb255625139140e5,0x92aca8aa2c9cd2aa,0xb3926504d289144a,0x89208218600a0000,0x800000400100400,0x29007b004100000,0x282a264525920080,0x4149800800104d00,0x1104008041000200,0x100801525554150,0x2400a380681080,0x1438068002be00,0x108000a801860e82,0x88c20a251500200,0x4080020020420,0x13f806800000054,0x208242ff02535000,0x4bc034000013b80,0x68005200108002a1,0x5183a415590bdc2a,0x140010004000000,0x8005200001480145,0xfe2f706c22aa484a,0xaaab26aa6aa02aaa,0xa6aaaaaaaa127355,0x3555556553555615,0x5554d15000208610,0x5088a80100000204,0x10010016001378,0x680000001424b2d,0x8514220140010004,0x8000001482,0x29100a8228228228,0x922a25921a000000,0x800000145415,0x108002861051c8a,0x8010000020400100,0x148900059c034000,0xa10431ab0a05,0xa80454000000001,0x4034080000004,0x4800a8bbd040544,0x7202292204482610,0x410000000001a003,0xda441ed6a0040d0a,0x8b9d220f6b5550aa,0x83551480a38241ec,0x47412c0a1c120f62,0x12cd1a800d002aaa,0x10200b54046f3c85,0x42cc720000000800,0x8000040880000340]:=by decide +kernel
theorem a12:Q 192 [0x480,0x100a402a4b244899,0x1988000040201008,0x820020991c8ac,0x82c8d091c8a09e45,0x13914692b6170a8d,0x15149244a4924860,0x20a010281518689,0x944ac00000004000,0x1209310090000041,0x444815258408a25,0x120002006087c020,0x9a01004104104104,0x10229100a8228228,0x24491096484d0000,0x4000000c48,0x4104222444481525,0x84c8a25120002014,0xfc10783693402c01,0x410410410418908,0x2084448152584c8c,0xc5224000400c498a,0x402c01040041224c,0x4493a1388410410,0x90542244e4800000,0x400000202894,0xd428bfc51479a14f,0x35595516142c1451,0x72290c28888a8e45,0x1206151151445ee2,0x8aa8ab3dccaa8a28,0xab34510800840124,0xb225223000024224,0xa8c4000243200241,0x2004511890820820,0x2a4b244800080198,0x8a40020800824c40,0x50908a4515180541,0x1411411448a44259,0x6189000001200003,0xa0000045151a3249,0x2128a24924a24920,0x820820e24c924885,0x45140e5965324454,0x51c54c8a9895312a,0x62523b61764924ea,0x492496c3612a1513,0x8417223042e17228,0x972b99976db10f6]:=by decide +kernel
theorem a13:Q 208 [0x12000,0x82088902a4b099,0x144a24000400c15f,0x8041340200820820,0x82082007b0008001,0x8f880150aaa85566,0x2a00aac8a6a64000,0x201008040008041,0x15b8041340201008,0x40201ec06bc4020,0x50055442ab31,0x50aa8a8020105262,0x44008808000809,0xa000080051505904,0x4515658953229542,0xa2453d92317cce05,0xa499413491289246,0x1e96451145415190,0xa3081108a0002000,0x18f81000d78001,0x600001480a104322,0x45406414c920a248,0x20a6c31210410889,0x2a4b24480008018,0x9314805802080082,0x449808925145468c,0x92484a28b2492893,0x1041041c4192490,0x5082c80a050a8050,0x4890000200200,0x5200f6035e200,0x440000802aa23555,0x662a155150040201,0x80440080402010,0x8800000c4841042,0x2240a92c2605c49a,0x448000a512008200,0x209126022490582c,0x62e2d7924909d566,0x492482c924104104,0x1c64924831210410,0x88902a4b09817126,0x912000200624c520,0x1600820012249058,0x2c61e0c9248482b3,0x2492416492082082,0xe20c92482a3a224,0x1c7444c027e8a688,0x5456596522476c2e,0xc9249d492490c104,0x10900a92c3448000,0x82900000010044c]:=by decide +kernel
theorem a14:Q 224 [0xc004100408890a,0x8c34584cccc40000,0x1040060020802,0x44485461a2c2666,0x620000000082091d,0x76484c260d9e32cc,0x66338eacc0410410,0x6492418008200811,0x12151868b0999988,0x200662040001,0x28411423084608d1,0xc20420aa28a11a2a,0x8542a01008000000,0x2010402114414411,0x1e20a38bba828a2c,0x82882c4608208208,0x208388208235f050,0xaeacb2260af22664,0x2aca644cca652a17,0xb85492492484a10,0x1a1ab8434f0467e,0x104085556532aaa1,0x5642a08040200000,0x41001149a711051,0x40786170b86ae150,0x45674159cae170ac,0xe218b95555caedb6,0xc28ae8a08a4e185c,0x231869e15570b996,0x4562e675174559d0,0x5670305674159caa,0xa08b95db61800840,0x711044480405464c,0xe653380008040201,0x41041001200c07,0x24260d1e419fc659,0x8cb23376465f1b66,0x20e20820c920143,0xa03c440020832056,0x45642a0502838510,0x200000000030020,0x3888104010154ce6,0x461a2c0100800000,0x800000412492180,0x96001338068000,0xab80680006403d8,0x681080004004204,0x4249644a44644000,0x120f648c9c400b00,0x3202600241200451]:=by decide +kernel
theorem a15:Q 240 [0x30010401,0x22242a30e3d6133,0x2002010008019881,0x4804104988e46a0,0x83a00e1d2aaacc,0x2a15045542a00200,0x201000201008000c,0x4100408890a8c3,0x4584cc8008000000,0x208300404100408,0x894a8c0b1a2c2664,0x4000082400411d,0x760ae4261306ff19,0x663319c756602082,0x8324920c0041004,0x882a30ddc68b0c0,0x200004020020451,0x5104478828e2ea2,0xa20a28a20b44104,0x10410410411af820,0x821108a442081082,0x42291088aa84422,0x804020004100000,0x1180101c44082008,0xaa6732326700402,0x4002080090080,0x50820412d0408056,0xa08dbc0aaaa05028,0x201151046ce00000,0x402010400402011,0x800828010151868b,0x999988000020066,0x2000208021c8aaca,0x150aaa01ca88aaac,0x80a8aaaaab2aaaaa,0xaab2aaaaaab0cb0a,0x151960a8c02d8417,0x32ae5733b6c30010,0x401022242a32c000,0x4002006620002082,0x4180082008111215,0x1868b00000200662,0x2082475d92130,0x9836f8cb3198ce3a,0xb301041041924931]:=by decide +kernel
theorem a16:Q 256 [0x6708c029d7,0x402a005400a82513,0x3b05630d16100331,0x40e88291040,0x19741118efc17,0x4101c8f574164560,0xb28b3aba0b20b208,0xd7c1041041041479,0xa82845504550284,0x16e4722502300000,0x2000008d1451,0x451451451165645c,0xda22f23b74414515,0x5955945144555914,0x86e8a8a22aa2a22a,0xa2aac8aa8ebc4a20,0xe46201020832156,0x55642ac855554400,0x8041c40200201008,0x410000011281000,0xc04106405595550a,0x8541555008388001,0x82000083880000,0xa10408056a08e9,0xc208102aaa804544,0xa05044040000001,0x804020175d9213,0x983a78cb3198ce3,0xab30104104192490,0x6002084071100202,0xa30d123995800002,0x100010410082080,0x4a01439f08204208,0x15595590aaaa8542,0xa080402010088080,0x4004000022922ba2,0x8a03c300c5c2e1cf,0x8559559da8ace574,0x170ace218b95555c,0xaed86efb61800820,0x81112151868b099,0x900000400cc40020,0x820104100a112102,0x10408052205772a0,0x5028201151046fe0,0x201040040001008,0x402011b500a0a05,0x2872302c68b099,0x9988038700010033,0x1020000824158a28,0xa282f0c2e246058b,0x9559e146ef8505e5,0x70a397c48b9d828a,0xae572a0bdb658658,0x50a8170ddd6c20b9,0x90a8170e5c05b082,0xe655195ccedb6d99]:=by decide +kernel
theorem a17:Q 272 [0x28a281460302,0x844050089e308110,0x8800000800001100,0x109c0802228a4671,0x45d2917d9223e045,0xd59217e170a47f14,0x5655659c2e159555,0xc08a0e170aaab952,0x3be0732c907f0388,0xde88451451445945,0x4452338451445559,0x6455514455596646,0x2a28a22baaaaa8a8,0x8aaaaa8a2acc4a01,0x45b00208117c0559,0x6555555432996646,0x14c80410c821804,0x640000001a48af4,0xca4b6096c89e4478,0xcb243f65921bb208,0x3882082082082090,0x5d976484c2610be3,0x2cc66338eacc0410,0x410649241c801042,0x3b3b10109d920f80,0xaacc2a1504120b8a,0x8aac8aa800800804,0x201000820040044,0x8143a288004252,0x780051652038b2c,0xa3e7965965d2e174,0xb2aa4070aea822a8,0x542a1003df025148,0x1000400000400,0x52aa328f5d59559,0x559590dcaa8ffc7e,0xea82ab2abaab2a82,0xab2aaaab2caaab2a,0xaacaaaaaaaaaaaaa,0xaa8fbe5269c44565,0x1f3ca25955947be3,0xd70ac55955907155,0x9559555555559548,0x6aaaaaacb2aaaab2,0xaaaaaaaaa3001041,0xd020815186052386,0xb990000010402010,0x7100010020022004,0xa10443082258752,0x205ca8a43740ae80,0x10880012c021,0x90086460a0050401,0x4391868b099d82b0,0x410010482,0xb586580546cb5d86,0xa2e642a300b60431,0x73205db6db323001,0x408604102a321e7,0xe03c7cc800100104,0x4008008801071]:=by decide +kernel
theorem a18:Q 288 [0x3641659147,0xca2e50f0a601aaa9,0x41d627fe65d69554,0x86eaa1e7aa878ea8,0x24f7277a4932a265,0x26465f1b51324e71,0x9b8b480f11051407,0x86170b89be150456,0x74159555c2e65d79,0x5559572bb6db3205,0x74274226bad5d089,0x605c1b02e6c0ae87,0x4545d26780000010,0x8825800960104bf7,0x496e0104bd905964,0x4d70a601aaa90d62,0x1ac434aaa43552a8,0x86a8243263a49289,0x94a2899218cdd976,0x484c26133e32cc66,0x324c7d5980820820,0xc9249b20b299d48e,0x7512fc255959948e,0x659c523996466eb3,0x2955515415515594,0xaa89948a6525aa8b,0x54cb2e88dd11ba8b,0xba92ddd6599db2c8,0xad16466fab22b659,0x459d4468b3ab3ab2,0xcba2b6446cba080f,0x1d5d6632e834ea35,0xf741041041041041,0x4105239140e4503,0x86ae91596257ad5d,0x5b5488b2a45228a4,0x924925a8a2ba2d20,0x3c44c30b85c4af02,0xb2ce22b2aab85cce,0xa2e045674159c0c1,0x59caaa0ab95db6d9,0x9088401488408410,0x28a208aa84422080,0x100804020100,0x80002cba2b6446cb,0xa080f1d5d6596590,0x59d490ee82c82082,0x820820820894461,0x94e8650548253a96,0x5118944b48969e65,0x290002022001180,0x70e004790aea822,0xa80a929c0a10dc81,0x28a4000080020000,0x400387000a5145,0x1451451445959151,0x17924faa0aac8aea,0x288a882487451451,0x456551514454511,0x5515d44524baa2aa,0x2aa48f1800820e81,0x1924388151860565,0xae64000004100804,0x1c40001100200801]:=by decide +kernel
theorem a19:Q 304 [0x5a,0x6da8c13d8bfeb2cb,0xb80f7c6cb5d8417,0xc16bc6016c20b8,0x632b99db6d80729,0x75e51eba070e7d17,0x3c965c7c35740e2f,0xba2dbca5a740e2cb,0xa64144d7c4af40e2,0xf7a96522fcaa5529,0x79d24924869e9177,0xc4a0089d08205d70,0x156590caacb38aaa,0x8559555019019004,0xc80432350080001,0xb6d9173f0aaaab0b,0x994aac121733910c,0x5ccabb2b99db6cce,0xd99d905965a92cb8,0xe14cea54b3eb6ab1,0x6fd66755ae675c52,0xaaaab5556aa83ace,0xd24995132933aa89,0x9d45630022018410,0x2db80ab2b2c00640,0x206448190431000,0x929224b288e512,0xcaaca5af2d385596,0x71559562acaaccc5,0x5655055655659555,0x5552cfaaaaaab2cc,0x8d55556555555555,0x59149140628aee18,0x62e17165c0acb38,0x8ace655671305671,0x63c5655573305da8,0xb95559572bb61cbe,0xd999691668280f00,0xcb0e57f160acd385,0xc5b170b8aee2cb29,0x51f0a03c280f4b29,0x15e5d2edb6c030ce,0x5200504014251300,0xe4cc658014800414,0x882910400002009e,0x2bb80552015002a2,0x26029f8c8a3f84c0,0x393300113c002006,0x6200020804104933,0x2a794dc1297945ca,0x1e4df04ade567059,0x6488ec90d90592af,0x8208208208208cfc,0x104aae006a005411,0x411442a4b0c89800,0x200000008250,0x4403082054f0ab2,0xcaaaaaa80c864320,0x8190c8388640f1c,0x20000332934e224,0xb2951e512caaca53,0xf29b8562acaac838,0xaacaacb2aaaa941d,0x55555596487eaaaa,0xb2aaaaaaaaac8a48,0xa0314501e18062e1,0x714bc2acaace2938,0xacaaae66627f8b95,0x559572bb61c7ed99]:=by decide +kernel
theorem a20:Q 320 [0x3,0xb840145f704ace0,0x145df04aae104085,0x5533faacaa477547,0xde150a8201008040,0x2000400402010080,0x413d983c1d4133b9,0x9bc97a83a999c124,0x7997ccae4b1d7826,0x4f3238208208263f,0x410722a045400a8,0x1502230d161a000,0x400000002228a,0x21045b70823d8445,0x54221144029100a3,0x1b874020107b0000,0xf60500a74008,0x206370191596710a,0xb385105670a19008,0x8191a80400c80000,0x66574462b96566,0x99659519447c98be,0x595966596594472a,0x32f262796594468c,0xa3e7e65765951465,0xe6511a32f32f32ae,0x62451479e4c4fca3,0xcf22f32a23903df1,0xb9115e5900b5e2ab,0x2f223179e55e59e6,0x5565e4468828a228,0x328f5c5751445051,0x4514514511652d38,0xaea22f261f451148,0xcf28a8a22a288b28,0xa88bc8b28a617307,0x8c00410740822546,0x1815995ae6400000,0x4100804115800080,0x1008100211488210,0x21040844028a22aa,0x1108820000004020,0x100804020000a451,0x4503873e9dc8a076,0xa914882b165d3b96,0xd5222ca9148a2922,0x52252496a3001041,0xd022742ab0c58f58,0x95ae6400001a8075,0x1580032206401032,0x5093208410205ca,0x8045440a05040008,0x400000010080402,0x1180082101c4400,0x80a8c30312399530,0x402000208008,0x20805759c4501ea4,0x59a0a03c4c14078c,0xe2c159a45c2e2d8,0xb85c5ff165947cf8,0x501e1407a594b72e,0x976db62569861921,0x2e105c0319612e10,0x5c03180586170bb6]:=by decide +kernel
theorem a21:Q 336 [0x1ae,0xd402b500a8015113,0x7230d1600000414,0xc158000820020905,0x6e8add8ecc4984c3,0x8393488e3b00733d,0x5d94a34ea2392491,0x1e42a0a088541411,0x540a101c8e409452,0x400014,0x8476a0148805400a,0x8898391868b099d8,0x2b00000000410010,0x482b75d82b90984c,0x37fc6598cc671d59,0x80820820c924835d,0xa8056a015002a226,0xe461a2c26760ac0,0x1053056000208,0x3aec76624cc4986,0xf726911c7600e67a,0xbb29469d44724920,0x142081096a08172a,0x502820115104dde,0x4020000804,0x209b9d1ef94503b,0x540e2fba25e451ef,0x930fa076a81c5ef4,0x4bdaad415c8a3ff5,0xcae754925aa492d4,0xf66df07504dae567,0x25ea0927c8fe3f72,0x58edc135f9adc104,0x1041357820820826,0x6702841021040805,0x6a09b3c0b95028a8,0x8200001001008000,0x20100826c7451451,0x4514514511656454,0x45e4d7e8828a22b2,0xab22b28a28828a22,0xb2ab22ba8a22a208,0xaa8a88aa8aa8aa99,0x3d14414412f3957d,0xd441d4d6e0a2cb2c,0xa208208208208208,0x2647028448408416,0xa09abc02b504d4e0,0x524be540a0114100,0x8a88269f00100020,0x80002098fc020104,0xd2e3900ad4208108,0x20402aa2151550a8,0x5410080402010002,0x20800020508204,0x208100ad41347817,0x2a0502820115104d,0xe00000040200041]:=by decide +kernel
theorem a22:Q 352 [0x75d9213098,0x71f8cb3198ce3ab3,0x104104192490600,0x2101c44084040546,0x4ce6468b00010080,0x102080080410403,0x504448050401425,0x133a30d160200008,0x1d105220800000c1,0x50401448808d7d,0x12391868b099d000,0x400cc400208200,0x208ebb2426130e2f,0x19663319c7566020,0x8208324920c00411,0x220388820202a30d,0x1239958000020100,0x1040041040250a0,0x8890ca081c3d0944,0x624aed22b128969e,0x650290290040e804,0x522004000018200a,0xa00a244046be89,0x1c8c345ae133b056,0x80198800082,0x12082415a456582,0x6b2ceea8108a0444,0x8881cea281cceb8,0xa445552291452492,0x492d51ef2281daa0,0x76a897a2e4c4eb6a,0xb17fd6d56bb55c8a,0x4075cae754925aa4,0x92d472015a827270,0x820420810a8aa854,0x2ac82015a80504c0,0x2010402010456000,0x100000845220148,0x8052219502230d4a,0xc36a000022204400,0xd47216a015a,0x8271f08108211838,0x85494e015511550a,0x8055040040001040,0x201008041008041c,0x4000107108ad4029,0x100a801507230d16,0x1a00000040001000,0x40284102015a827,0x17082040b95008a8,0x8140a08001008000,0x2080402080402,0xe211da8387a4402,0xa00541c8c3458680,0x100004004104]:=by decide +kernel
theorem a23:Q 368 [0x4e249158,0x753a015045048767,0x510a92c322626d12,0x40e804000410,0x10410489304e249,0x3af8753a01504504,0x500a92c322626d12,0x40e804000410,0x104104d80084071,0x891010a8c91c031,0x8070e8eb00010080,0x82000090600208,0x91113310080a8c31,0xd3e1cdc4cccc5600,0x8040004126200,0x8209062427420849,0x88900a92ca251000,0x191da8,0x21ad402a005400a2,0x60ac7230d0688dcc,0x800000d0c8000820,0x104104868828a280,0xc0a757150a551861,0x94428b8d40000004,0x28a280c541d,0x2b284546031d3c5,0x1b0b8d403a03a000,0x4001000009c4,0x92747073f5480541,0x14121cdd0a92ca24,0x4c35120000e5e046,0xc020080410010418,0x27444e865040f684,0xa23a4339da456b0d,0x4ac0000081d10523,0x5100000c8e591ef2,0xc8979d509635fcea,0xe4c5eb6ab181d677,0x55ae77515ae45207,0xae446b5e41d45692,0x4a211ad5288b7a8a,0xc652005040142518,0x68b0000020744148,0x8200000ebb047312,0x6130e4e4d2238ec0,0x1ccf576528d3a88e,0x492418082022b102,0x840405533991868,0xb004020000102004,0x4008000030040410,0x6441191af8815186,0x561ae6400000410,0x8041c4000400802,0x44a108c1c42118,0x408408415642ac82,0x8aa15099642659c4,0x2640200040000200]:=by decide +kernel
theorem a24:Q 384 [0x180082111331008,0xa8c341333315800,0x400800000090138,0x90ca7402a08a08a0,0x900a92c328800008,0x410080138,0x924561d4e8054114,0x11442a4b0c8986a2,0x4000081d00800082,0x208209b0022244,0x410808544c031868,0xb004020000082090,0x4000c0088982b082,0x80a8999988c345,0x8020100000412622,0x824004100989c10,0x424c50910900a92c,0x3288001102000400,0x10400514501814e,0xee83a2a14aa3208e,0x1b0a28b8d4000e80,0x8000200021006c0,0x882101111215181,0x634584ce80080008,0x182b02090010418,0xa040101054605c,0x3b78d16180040000,0x80412093100004e2,0x49158753a0150450,0x4500aa258644c4da,0x24000081d0080008,0x200208209b002038,0x84108085508f3a30,0xd160080400002041,0x12080600211130,0x5610040546133331,0x1a2c008010000041,0x410480647221669,0x100a80144c158054,0x1c8c341a23732000,0x34320002080090,0xd104136002110808,0x8890a8c34584cec1,0x58000020061d7c00,0x208209060020a004,0x4485461a2c33b0e,0xce00000100800024,0x126209c48653a015,0x450480549619440,0x4000000000104]:=by decide +kernel
theorem a25:Q 400 [0x9c4865,0x3a01504504504805,0x49619130d4000040,0x40008040aab2,0x9f9d508a14aa1500,0x5598e4d14d400000,0x2580002000000c34,0x91f7d50002852000,0x20640d40000025,0x8000001020000004,0x13c133eb9f3c1f1,0xd52015002a0809ef,0xd447b7496191b49a,0x8900f5e008402041,0x40041041246c138,0x924561d4e8054114,0x11402a4b0c8986a2,0x4000080d00800082,0x208208aca85384,0x4290104809507727,0x4208240d4a549249,0x2565003101e9c041,0x3590eaa7970a854,0x2a0aaa8801008040,0x82002000001402,0x8907100208320022,0xb20e215028141c48,0xa010088010711002,0x104000004000004,0x1e7c081021041901,0x53c385410a854155,0x5001008001008008,0x20000096594514f3,0xe91a8d3bfaa29aaa,0xaaca7970a9e3d08a,0xa14854f0e150a8ca,0x23bf9b29a8002000,0x80002000002001b0,0xd4041035d1040a8c,0x302b0d73a0000104,0x1100200801182,0x42083a008150461,0x8158674004000820,0x1071000001000055,0x9408c27881020808,0xd15446aba1511854,0x2a0aaa8801008040,0x400402080000036,0x411120e21041101,0x52188ab20e2150a8,0x2aaa002002010088,0x107100804020800,0x19dce8753a0144c,0x15805400a8051a0c,0x3446e44080000d08,0x800090d100104104]:=by decide +kernel
theorem a26:Q 416 [0x9c4922b0c,0xa7402a08a08a0152,0x58644c3512000040,0x804000410010410,0x4db16c6642a100a2,0xe8481741d428172,0x3500008003978001,0x1d0200,0x800874575d15875,0x915a7410d3a0869d,0x8174e8172c2e171,0xa89a91018603a01c,0xbc02017710000686,0x400e8043a0108118,0x5c2e650c36136105,0xcc8b901f85cce4aa,0xbb6676db3b9d00a2,0x5d15805400a80150,0xae8c30d11b91082,0x81b0d0880008200,0x20820828a280c541,0xd02b2a8c06407815,0x6885c9b404003a00,0x8c004,0x2226621004054613,0x33311a2c04000000,0x1041200aca1d09a0,0x1c402300468206a2,0xabaa88c2a150a82a,0xaa2004020100c008,0x10002000280512,0x8ac0082088008ac,0x8388540a05070a01,0x88010711002010,0x4000004000804001,0xb013102041fdd041,0x10aaa430a82150a8,0x2aaa002010200402,0x208001006773a0,0x144ba7ff00a80150,0x2a015d1861a2372,0x200000361a110001,0x400410411242396,0x50903fba191fbc20,0xd8c1206e0da46aa9,0x20924ca46a486742,0x1140a04a402a4b0c,0x8944d44800010020,0x1000104908020820,0x88ca0041200e44a0,0x25082090991281aa,0x548fae8544a49249,0x594008200a241ac8,0x54fce150a9f7c13e,0x788aba08ac554004,0x208000820000801,0x1c8010422241c432,0x2ab30a854104f7e,0x22ac8388aa800800,0x8000820388000041]:=by decide +kernel
theorem a27:Q 432 [0xc4a819504504,0x98a8202854961952,0x8000000402080000,0x418008444c998401,0x15184cccc560040,0x804000082082090,0x989c48655201504,0x98a82442a4b0ca20,0x44420082000082,0x80404e249487848,0x3a47f805411442a4,0xb0d1130d44800084,0x1a00804100820824,0x3460021112222662,0x101519600020100,0x8040104104988020,0x90d1212d19f24261,0x28f788af889743bc,0x42fa11d05f0104f7,0xe0820c88ef921a8e,0x704e2432a900a822,0x82442a4b0ca20001,0x800400000082216,0xa280c5145018a2a,0x37c546b8b8517233,0xc548617231cd4485,0x85c6aa86f1453453,0x4f6e2aa28a28a29b,0x917f916e19548054,0x101457a88988a712,0x8c907f8d1a002900,0xd148100104004121,0xa0449227d500000a,0x14800225c0c81a80,0x4001a040,0xaaaca88f0aa2,0x1d08aa148550fe15,0x1543b8ca24379b2,0x9a80020008004200,0x3d78001000008a28,0xa0302a19d0a45429,0x546411190be36145,0x171a800210010008,0x40000840001db215,0xc6427854201211c2,0x14e483f4850008d8,0x10000011b001c,0xbc51450181506e2a,0x14aa301905e16885,0x171a800008d80000,0x3965aa068caaca,0x2c904f90aaa01449,0x10d00904902e924c,0xeda863207c2a100a,0x429c8d405000008,0x100000100072f]:=by decide +kernel
theorem a28:Q 448 [0x515d141149c,0x30b854ebe4cb8555,0xc2ed45d154bbe82a,0x59f03054e7e82a03,0xf2aa82ae5764e3ed,0x8d650b05140628a2,0x80c51537e2a6dc5c,0x2ec48a2882a43602,0x8b8d551216171aa9,0xdfc514d14dc2aa28,0xa28b8dd935fb6bb2,0x69f64cfcb96c932f,0x85c03128d96a2e34,0x6128c06468b93630,0xd2edb6c6e4908d50,0xa0e8000c81a8,0x4000000000068,0x10001245bc000221,0x4800403206a00000,0x8100004555,0x9531e154c3a11542,0x90aa5fc2a02a9771,0x906cd94d40400010,0x1000400210012c0,0x80000451450181,0x52de8522a0eaa320,0x88c9671b0a28b8d4,0x400000084004001,0xd000021000050a82,0xcb2821408a541141,0x14104312a85d08a9,0x209a492492245150,0x59139130d1528e28,0xd03826a62513121,0xf894aa174229a920,0x9a46a85244a25128,0x924d1406280d53a2,0x98944cc712898806,0x280d4c035312a625,0x130dc4a950b85491,0xf5d249249120301a,0x57e426255c986a53,0xd13e88f80342b80e,0x209f3c104192490,0xe8e28a2a51d048ba,0xa301920e05184171,0xa8084000049f8100,0x8000001a28a8df,0x14114949ba4bf0c2,0xe171a8bf342aae17,0x213c535505567415,0x24eca47f241e1cdc,0x5645359caaa7c757,0x1aaedb13b1273f37,0xa10484205140682,0x45c209047fa171a1,0x2414482082829228,0xc32a08a91096fc5,0x172c281722dd0148,0x148845200a400000,0x5211ae0411120e2,0x1041901543f80556,0x41c42aac2a800804,0x201008801071008,0x27bf008041000001]:=by decide +kernel
theorem a29:Q 464 [0x12d8,0x5c2e650546c20b99,0x1b017259f0b994aa,0xbb6676db02712194,0xe805411411412015,0x2586510000100200,0x106150b861,0x4901d42820538618,0x95428b9d152a85,0x4b0a85145145145c,0x68a2a8dc515d1450,0x18a280d5170a2e4f,0x38a95428b9d029a9,0x542a431a053da140,0xa28a05345018ae8a,0x3140728c2e018b8,0xd51faa2354f2fa0a,0x3da8a03c5b5531f,0xa0a03c0cd4314079,0x554fbeae576db601,0x8a28aa371504f7aa,0x30c06105171a8010,0x28bc0001001a0,0x145145140628,0xa2e355570bb0a68a,0x2b228acaaae54544,0x5c74f170b95c28bb,0x2175545485345245,0x2544e2b1454dfe18,0x5c2e3535e6815915,0x43ece2a82ab3a0aa,0x176541fa0ac8a6b3,0x95c2e1506f903e28,0x395555c6abb6c0ec,0x8a28a0315075518,0xc9df028c20b8d40,0x3a0000281c000020,0x8a2ba28229,0x2ca7ff0c2e17269c,0x2aae176a2e8ab3a0,0xa8b29f7c0c159175,0x672aa82ae576db66,0x40a8441048448020,0x51406827bd041211,0xb8d0920a2410414,0x48a0314b38aa432,0xa08a91262a90090c,0x5172c2817267d014,0x8148845200a40000,0x441b09b7185559,0x942aa9e1d5008aab,0x2155558550aaa97f,0xc20aab2150155550,0xae572a2a21504555,0x55561b0b80682a36,0x105ccac151b082e6,0x405b2a36db6c28a2,0xa79c541d02a77d08,0xa8c05180b8d403a0,0x4013600000,0xac36170b994151,0x960a8d84c20b9959,0x5555576db33b6376]:=by decide +kernel
theorem a30:Q 480 [0x6476a1948,0x805410100a825186,0x8b0d00000a408000,0x82010515059644,0xc34574575039d531,0x2a6252a8542938d1,0x5149246a65244a25,0x1289c8ed429fd220,0x15002a0e461a2373,0xa26760ac0001a046,0x200629bc01041041,0x41048a5f75d11c8,0x4c261a35f1188e3b,0x68a7d5d8082082,0xc9249b5da853bad,0x402a005444c158e4,0x61a2373a0000d09b,0x200208201040264,0x7221148805400a88,0x98a6f088c3446e74,0x680000d148020800,0x820136bb50a675a8,0x5400a8898a5f1c8,0xc3446e74680000d0,0x9b02002082010442,0xa0b2ca045021d504,0x50450408c4aa150a,0x4e15249249248241,0x640184183200000,0x52b8100640003200,0x92018a000507400,0x52b81903500200,0x1d02000000,0x32ba22b288e5118,0x965565e4d4558a88,0xd58a9e5d5055755a,0x426aaa8aa98f5566,0xaaaaaa7e75555446,0x8aaaaaaaa292292e,0x8ac515dc30b85c88,0x15915d671541559d,0x521b33bd0564545,0x9555c2e1530fb514,0x1caaaaaaa83b6d9d,0xc1b1150da93d50d9,0xc361b5437ca2155,0x486aaa7875415556,0x5521aaaaaaa5fd55,0x9aaaaa435566aaa8,0xb2aaaaaaaaa8291c,0x36acaab328542aa8,0x8aaac9a01c02aaa5,0xdd15556555555566,0xaaaaaaab2a9a6aa1,0xb0dca230d86e5118,0xa1b7650d86d49f28,0x6e5523ca286c9083,0x66f26aa006cde4d5,0x43677f355151e4d5,0x436cc26c268a48a4,0xba2b145770c2e172,0x205645759c74559d,0x521b33bd0564535,0x9cae170a96fda8a0,0xe555572bb605e076]:=by decide +kernel
theorem a31:Q 496 [0x27124e20,0x14e8054114114520,0x1525865112000040,0x800000000080363,0x880391210196448,0x6d0a806924924,0x8a49242bab2ca642,0xaca644e254c83685,0x4293854924922524,0x4929211cb2840039,0x1210496081b83605,0x44a3554920824894,0x2249047220148805,0x400a889889988446,0x1a2c340000008000,0x447955044220,0xa115028439186a00,0x6c2b5c0000008001,0x6000052000159f89,0xc4922b15d15d4ad7,0xcea98953129d1565,0x32c8986e4506d0a8,0x5271a2a29248d4ca,0x48944a251209c492,0xa6f0ea7402a08a08,0xa01544b0c8986a24,0x80d008000820,0x20820989c492a5f,0x15d15d4acfcea989,0x531285594ca644c3,0x7228368542938d15,0x149246a65244a251,0x28948acb269d3b9d,0x5b540a28a07228ab,0x1d03957f9d473ba8,0xad222ca9111a4514,0x92496a92d5147228,0x1c8a076a8d7503b5,0x48a2b22b267d1b91,0x5b5488b2a45228a4,0x924925aa28a28828,0xa28aadd144595915,0x117953ba28a22aac,0x8aea2c8a8a28828a,0x28aabc5655651651,0x541553e22aa2a22a,0xa2aa2aaa67c8a440,0x29100a441ae80522,0x11186a51b86d4000,0x1a11011000000340,0xd4221005220aa7c2,0x420810880514455,0x4221104000804000,0x8040208041c40001,0xc8a44229100a8202,0x150223223458680,0x2200004020820100,0x209420932e0a2bc,0x2952e0aa3c1a820,0x42aaaaab2ab2150a,0x820004020aa1c000,0x201001008201071]:=by decide +kernel
theorem a32:Q 512 [0x422aa86c61480d85,0x6f800002014801d0,0x23010208,0x202a26666230d16,0x40083888011,0x20000189c4922b15,0x915d54e8a6254c4a,0x262156254cb2261b,0x94a8542938549246,0xa4924b138924562b,0xa2ba95bf9d5312a6,0x250ab299644c3722,0x8368542938d15149,0x246a65244a251289,0x4e249c4029d00a8,0x228228a402a4b0ca,0x2240000800000100,0xa05028014051,0x3458648a02000400,0x8009000000daa82,0x1100a86c61486c2a,0x1001fdc00080000,0xe810074000000004,0x6002080202a30999,0x988d160040080000,0x820900c4e24915,0x8ac8aea074534531,0x289885754cb12b12,0x8986e41b42e6d0a4,0xe1523f7a48d49128,0x9489409c4922b0ea,0x7402a08a08a21525,0x8644c35120000406,0x8040004100104104,0x4e249158053a228,0x228228a402a4b0ca,0x2240000800000000,0x1000861109912101,0x9644a0036854ea49,0x24922925b0010504,0x42a30d04cec15ac,0x2004000410000,0x41060020890080a8,0xc341333315800040,0x8000824c4000480,0x9c4922b0ca7402a0,0x8a08a0910a92c344,0x4c35000010000000,0x4009c4922b0ea,0x7402a08a08a21525,0x8644c35120000406,0x8040004100104104]:=by decide +kernel
theorem a33:Q 528 [0x180082240202a3,0xc9d788f71333315,0x8000020100010498,0x802082475da64261,0x306bf19663319c75,0x660208208324922c,0x30b85cca0a8c05c7,0x4f582a3017273f08,0xb2aaed99db614915,0xd169140786170b95,0x2e15655674159d05,0x676a2b399559d056,0x74159c827159caaa,0xae576db618008224,0x444cc40202a30c9c,0xf873758000020100,0x104988020824a40,0x7242613151f19663,0x319c504ecc041041,0x649241800822444,0x4cc40202a30c9c78,0x8ef1333315800002,0x10000041048c80e,0x484c262a1e32cc66,0x33890d9041041041,0x924906002101c440,0x890080a8c91cc8cc,0xc473ac0004020002,0x800024c4e245150,0x5913913057457503,0x9d53128989542a14,0x9c2a492492489448,0xc484e8410900a92c,0x3451000010000000,0x800906002080204,0x4485461a2c266662,0x80198800082,0x9013892456194e8,0x8a08a08a2900a92c,0x3288900002000800,0x100004005130828,0x6dd0806f9000b850,0xdba1be4361b527e1,0x436e86d36e1b0d9e,0x7f238362a3c8a8ca,0x405cee105cee46,0x8010b85cea523e17,0x1385c03dccbb601e,0xdb6c1400a084044a,0x26760ac61a2c0000,0x81d1000c4100000]:=by decide +kernel
theorem a34:Q 544 [0x6c0041080854,0x6133b05634580100,0x2000008208209000,0x4e249158753a0150,0x4504500a92c32261,0xa890000203422000,0x2080082082027124,0x8ac3a9d00a822264,0xcc4500a92c32261a,0x8900002034020002,0x800921104106002,0x80202a3099d82b1,0xa2c0080100000410,0x4104803aec90984c,0x1afc1188e3b00733,0xd5d80820820c9248,0x3001088982b08020,0x2a30d16004008000,0x2082082401d7648,0x4c262a7e32cc6633,0x8eacc04104106487,0x6f926271228a8227,0x2c8982bb9d40e754,0xc4a262550a434293,0x8548269235244a25,0x1289430010401022,0x242a302c68b09990,0x100010033102090,0x104d80082244042,0xa30c9e7890f1300e,0x2bbd600000804000,0x4122b9c0820824c1,0x682e173b91a2e4ef,0xe1732850a8172bfc,0xb95ef84171d5c5c,0xaabb6ccedb658000,0x20e8428143a80020,0x29000005200009c,0x4922b0ea7402a08a,0x8a015258644c351,0x2000040680400041,0x10410414514060,0x53aba0e815942954,0x6180140a2e350000,0x2002000000680,0x8000009c492aef0,0xa1f5480541141140,0x2a4b0c8986a24000,0x80d008000820020,0x820809c492ae70ca,0xa402a08a08a01525,0x8644c35120000400,0x8040004100104104]:=by decide +kernel
theorem a35:Q 560 [0x14914,0x914501e185c2e55f,0x8159159671541559,0xd05674159cae1741,0x59c43172aab2ae57,0x6db66550d8c20412,0x36327509912104,0x81a836854ea49249,0x66d2492a1b020410,0x3510a90c455d0456,0x150a82aaa0020020,0x10088010560e0100,0x804100004004e249,0x158653a015045045,0xa92c32261a8900,0x20040200020800,0x820820773ae8ac3a,0x9d00a8015002a015,0x258646a26a240000,0x80d0080008200208,0x2080278279b58384,0x522015002a00541c,0xac90c8d44d448000,0x1002010001040041,0x41006c610208001,0xb18442041041b42a,0x7524924846924036,0x40820880a90c455,0x90710a8541555001,0x10080440083880,0x4020104000065da6,0x4261306bf1966331,0x9c75660208208324,0x9200d810029d0710,0x820880a90c2a1505,0x5540040040201008,0x41c402010082000,0x3aed32974101eaa,0xb78cb2cb20b38eac,0x8208208208208208,0x2080d840400a1183,0x884110150a90c02a,0xa20e215055540040,0x402010080402,0x808a28a2ec05105,0xaabe228b2c828e2e,0xa208208208208208,0x208389105153a165,0x91a88aee754cea99,0xd46829542a142785,0x49246a752492ca05,0x2814101028d1619,0x2280800100020024,0x6002083a041,0x2a30c0ac35cc800,0x41000100200801]:=by decide +kernel
theorem a36:Q 576 [0x180020,0x24224044c0a89916,0x30d16148a4000010,0x4120100189082089,0x81412015258644c3,0x5120000400d26804,0x4100120820806,0x4324822790844121,0x1040eee29a162e0d,0x10834047d2423965,0x193a00391210492c,0xa040dc1b02a751aa,0xa491a82092250892,0x41040d965193a803,0x9121041b42a75009,0x2468492489099490,0xc8e44229100a8015,0x1130561118688dce,0x8d00001a29020020,0x800820104a148222,0x69c432820a7f4251,0x1892bb48ac4a25a7,0x9940a40a46a040e8,0x4522004000008ed,0x4029100a80151130,0x7230d16133b05600,0x8019880008200,0x2090572caa402341,0x354fe2511892ba2,0x3158944a95fe6500,0x4601e9c6a040e804,0xc40080001b0012,0x260808546180712a,0xe2601c587ac00001,0x80008200201044,0x510510547e94f751,0x75383828b2cba88,0x289bfc1041041041,0x4104dee09c4922b,0xca7402a08a08a01,0x5258644c35120000,0x4008440004100104,0x104043e4868cf5c1,0xd221154346f6086,0xa90aff48f3c8e736,0x2a1c8a6a26a64000,0x1080400140e0105,0x9a01001a01108045,0x14501814eae84150,0xa55180caf7030a2e,0x3500200001000400,0x100000000b2e88e,0x4261306bf1966331,0x94ffeaec04104106,0x49244514519ebba8,0xa2882d58e8a28b2c,0xa2882d16594514fb,0xbbb34516416c82d9]:=by decide +kernel
theorem a37:Q 592 [0x5cf80040000c,0x34aa0a90d5542aaa,0x10010402080002,0xecc0209a0000020,0x80b9700410000449,0x51322d2592001040,0x82010083b31002,0x2026880020104025,0xae3d70eb7f924923,0x6484d6ee1324268b,0x992082b6f041061,0xc6449c3527220105,0x9055077274208249,0x2a82a924e8512414,0x482430492016be8f,0x4e0d1085b3834055,0xd50022d07405af80,0x49606800000074,0x3400042000a8148,0x745202011ab570ea,0xab470a8542b4aaa8,0x8291a8a4014d2052,0xc130ca0a041,0x410102a4b0c89a4d,0x448000100349a010,0x10400490882083,0x4c20890821010b4,0xf48958654a0164e0,0x105200824004020,0xcb1f3cf9a69b0ad3,0xcd0a7a07b5901a80,0xb4754f2e21,0x68841a028e06d46,0x410412089e421104,0x844103c78a6859f8,0x34420d013f1b5181,0x692c3000b0007400,0x20000069ab375,0x9782683082682137,0x16d963e924903c3,0x9a68841a164e0d01,0x2f4b91416b1f0110,0x3bf8f9cd34d,0x35585584d3550938,0xc480108040898054,0x9619128900002004,0x200020804104104]:=by decide +kernel
theorem a38:Q 608 [0xc1308,0x208210101b496191,0x289a890186001230,0xdc0349a010201048,0x921104809c4840,0x1422112260152586,0x44a2400008010080,0x82002082098000,0xf600637aa7e71,0x8341a02be173e30,0x3d8000018c,0xe8fbe18be0d10834,0x2e5c062f80440001,0x4a0802ab2aa5550a,0xaaa804020e201008,0x410080410010080,0x4000020841048441,0xa9209049062be3e,0xb8342f5c420d0b8f,0x5925812f00000096,0x60b80012c0627b,0x11c267cf5ffaf3e1,0x84d3426b87032092,0x617a089490890891,0x2103e39a685fb861,0xf8841a16fe8525ac,0xb2d984fb6150a4a4,0xc0f492252261efcd,0x357debc790c3630d,0xf28930bd84e00000,0x180e01edc8aeab0,0x7cd3555f3ab09a6a,0xab774982e8969225,0x24c0fc0960060380,0x10000f5e43f34d,0x61057be09a0adbc,0x5ff85fb8800017d,0xe802a1559557ceaa,0x5550aaa6ab080402,0xaf7c02010010082,0x6804000804020c34,0xaf5d79f4ca652bc7,0x2d82bbf659659059,0x21aedc10710575e0,0x820820830ae9dd77,0x174ca65301759659,0x6416757410410410,0x4104104104d01040,0xa78e84030a0000,0x12022005c7806,0x8000000010010427,0x7e0d092592413c68,0xb9f0005cb84d70e,0xd64d08801300261,0x30684c0048244213]:=by decide +kernel
theorem a39:Q 624 [0x5,0x18258a096d2f186,0x6938c8b155045672,0x2d9918ace04509e6,0x8f8b8545e1517810,0x9e5555dbaaaab0ed,0xb22f32c80d170d0f,0x6838080299fea,0xa5550aaaaaa13559,0x20aebc0041000,0x8040208041c406,0x7b86778800019ce0,0x28556532aa5550aa,0xaac201008041c402,0x20100804100000,0x820400337c400335,0xc051b49320e29958,0x6591601008001000,0x402002010402081,0x333c40cc7100,0x2a14964ca0980732,0x8dcc80010597e010,0x804020100804020,0x1008069a6674ca65,0x2cb78080d9659659,0x6426c820838e2caf,0x410410410424914,0x9625201100000900,0x880734d75,0x94f2186c03baa03a,0x1d1480846023486a,0xbaa88c2a150ad2aa,0xa20a453ab2c3a298,0x2900520004300674,0x20a044c084040a92,0xc322513512000040,0xd26804000410012,0x8208304c2089089,0x840406d3a894c97,0xc324500c30008290,0x412002484080649,0x618210000000000b,0x964f927ff34,0xd86124d240df85cc,0x8f950bb4bb6db23f,0xba34d351a992e8d4,0x67028142170b991,0xfa5d85945145cc87,0xc7efc69a6e374380,0xbe805b20a8410484,0xc89495498ae85448,0x5524824904144a78,0xea8000000450256c,0xd00313c00480000,0x90277ea80,0x200228946b1fc2a,0xc6f0a8558cf4b11c,0x455da5962aa05229,0xa400041000040c77]:=by decide +kernel
theorem a40:Q 640 [0x1c1e1c0e,0x136ff881bee000de,0xf0142ab213c532aa,0x5550aaaac2010080,0x4100020af7c00402,0x10402586f388,0x10377c0508ac8a,0xce591628170b0804,0x201040008000008,0x4020804b0dd7100,0x373c005422b22b,0x396172c48b080402,0x1008041c400082d,0xc7001008001008ac,0x9210429413af2c28,0x170a294c8a532294,0xc80536fc01480000,0x1b486540caa400c,0x1c500c04d12c5649,0x9561700d01416c32,0x2001880062025801,0x7ae0000006d2db72,0x6131b5e4c2596596,0x596c7931a7f19657,0x9ecb45d9ef2490d9,0x9895954d210a504e,0xb9516c532b34e32c,0xa250db4bc0a45229,0xd0f029148388a69,0x5e3804022369e100,0x6d2195002a080e,0x2a005449954d2922,0xde18000000010000,0x24199094245282,0x49614e669918cb00,0x29008a4000002900,0x80412d9f8d83690c,0xaa402a080e2a0054,0x42b29284a01a1a00,0x10400010402,0x4199082403a42496,0x14e018a7334e2b00,0x29148a40200a4522,0x900d38800d663885,0xb2f0d2036c7d25ba,0x406d6769b96cb65b,0x1d2036c3d0da4f4,0xd34af1e9683b39e9,0xa5aff4366bb5de16,0xb786500c02a00540,0xa8912b2480748d0,0x100000024,0x200006b3851b052,0x586591601cc83880,0x100004020000100,0x8041008388a03149,0x69abed576a7e88b7,0xa269bd2d47d13ac5,0x69fa75e5a269be8a,0x360ed8542e1524bb,0xf49429251b5080f0,0x2dca152006822d85,0x956594ce59668fa5,0x5565555540e65039,0x9413c4830a492359]:=by decide +kernel
theorem a41:Q 656 [0x92e,0x4505bb7ddae002c0,0x180e86f2a3aa,0xecf34d56156134d5,0x439e0643249044f2,0x90882422448410ce,0x29a1d8e1bce21068,0xe385b6145e79492,0x49042f8a6834377c,0x420d0ebf000aeb74,0x2108a2e840a5209,0x84104044a1000000,0x1a0968900204b4,0xd508aeaf44aab0b,0x9cee81a2c21c3e1c,0x1e20258017fe01a2,0x100120d0692cd145,0x422a00089428a050,0x8b1610000000080e,0x37094200000343ad,0xc5757873fa0a0737,0xa8228452280dd4ee,0x9fcb0a05c2c22900,0x8a43a5c17478737d,0x2d4700a85d0e005f,0xb8000001add70ca2,0x5805400a82029129,0x249cce84d0000000,0x1001000209150ab,0x9fd000210cae2f40,0x500a8400df702900,0x1000001a000080be,0xf004021000982000,0x5b01422d0a000052,0x2000000008046c,0x982402d80a0500a,0x1400000000000080,0x1a0420573b8737a,0x73384103542280c5,0x713e58502b97f122,0xc21c2e1bde0b61bb,0xe005f7806884072b,0x8241a21727c22841,0xc8e838fc00838dc0,0x1561004100451458,0x52492492508a0325,0xe20962825b8bc619,0xc4e31a2aac8ace04,0x5670213c2e098b85,0xc08a8bcaaabe7555,0x561db6371ac8c00d,0x85d99c3242e85554,0x2045c8b5954a8140,0xab1228056d8901c3,0xe00a4400385c04aa,0xaacaaa85555400,0x4020100804020100,0x8388040208000041]:=by decide +kernel
theorem a42:Q 672 [0x10,0xa0b5965b73b6150a,0x4a492489511de49a,0xe576bfc861b1f8e3,0x121041090d42a4b0,0x98171f9e8986a240,0x434c2008208208,0x247e3892110160b7,0xdfbeddf5f0984c35,0xf4fabd9c92490592,0xf9f25e5eee725d7e,0xf9785f1f243647c3,0xc00904808012044c,0x42a4b0c894480000,0x4020080410010412,0x1bcf3cf2f7717915,0x72280d861f2185e2,0xa37c57af8a68af7f,0x86114d1440e9eef9,0xedf0184e8d77ab,0x9ae2f85ede687ff7,0x24f3cf3b21561797,0x6bf2c27e454678af,0x4f14d15c4f0c229a,0x2bd9c504b15ebe1e,0xae30cf4f1a0af474,0x5bcfc5041170b826,0x2e1458516aaaecfc,0x2a2c5359caaac1f5,0x71aacdb038dc6a2c,0xd1800000000012c0,0x79ba44f870f8843c,0x9c1a03ee1642a492,0x49244a4112e8d0e1,0x710878f8343cbc07,0x93800001e3e0446a,0x55258644a8400410,0x20800804020104,0x1002200413503da,0xc801a80000000c17,0xf175511e210e0f1,0x83407bc0da8c820,0x90777a4113ca4220,0x908912104438a687,0x8787038841a03ce3,0x6ab02d2586001600,0xe87778000004001,0xa6bc1ddfe0b7fc18,0x413410ef80865b3b,0x7d24924c0f087f34,0xd1086fb877b83407,0x5c20eefd90b89ced,0x749249303d043b9a,0x688437bc420d0ee7]:=by decide +kernel
theorem a43:Q 688 [0x64125ca412106,0xf4890824dc583f87,0x53882b8841a049eb,0x55aa492c89400000,0x2400000090044979,0x307745ba7e430d82,0x470164120da0a0de,0x9049fde104939a68,0x343a5c413c42047e,0x9419d2489493fbd0,0x30c00000040008,0x127e91f34d04d05d,0x1e0c2088dd0a0b59,0x65b73b6150a4a492,0x48949130e6e49ae3,0x76a3c861b20be28a,0x82a00189140a20ae,0x2e35010800082780,0xfe70000210003441,0x1c581f85017a4401,0xd05487f3aa402431,0x457bfe58502e2606,0xe6a240004302f003,0xfc0801004813c20,0x1100301f3791b659,0x1396500f491714d5,0x1750a3508bc0258,0x8079200003f7c284,0x1145cb0a05c48b08,0x80080410002002,0x2000100804135eee,0x1000000080000074,0x34d55cfeac01d58,0x557ff9a6aa227182,0x61ffe82260422101,0x4f6f48958644d26a,0x24077b8021a61008,0x1041048009211041,0x21a3121041088982,0x442a4b098168986a,0x24000434c2008208,0x208209211049cf39,0x6140000058000009,0x6000592ff72521ee,0x776c7c3092692fbf,0x320b942a2524927,0xf7a4120e29a1cde1,0xfce210687db8bcac,0xb0cb6db27efa47f8,0xa6a733a851a9f5e8,0x505acb2db9db0a92,0x49225244c47b92fd,0x772fb61e430d8fcf]:=by decide +kernel
theorem a44:Q 704 [0x182402180a0500a1,0x40000a4071b80080,0x800000000004000,0x840b127111f4030,0x82091148a03cb0a0,0x588be1511488678a,0x442fc0348887805d,0x200a4000441c0108,0xc5080384421fe00,0x421ee00ab0802080,0x2851514924924924,0x9214060962825c3b,0xc6180631a2e64567,0x22b39904545e042,0x62b385c13170b811,0x51795559555561db,0x6371ac8c00d85d86,0x485cca542045c8b5,0xb2db2a9502815624,0x500adb0100008800,0xa404900732b0cb00,0x100020100804100,0x804100000820439c,0x437c410d70008678,0xa15594caa95542a,0xaaac804020107100,0x8041008001071001,0x80000410096218,0xe2000410bf01222b,0x22b396458a05c2a2,0x100804100804100,0x8001000001008041,0x961c8e2000071b,0x800a84564545e585,0x2e2458402010080,0x4000800804000804,0x209b89241228416,0x448c6928962a2d4c,0x5b5312a627124a55,0xba114d49315d235,0x4491289511249a12,0xb0d904b54904812,0xd0853a4af86db884,0x42dc1a04ceb24b00,0x160000004b00,0x1309f252ae4b6d7c,0x30926930af08b44b,0x10a744b111209909,0xf448a925912b1a49,0xa000210680189e01,0xa210012090482493,0x610e4ba4b7098ff7,0x2493612ef3778bc4,0x584d1729a588f484,0xe99249211fca0925,0x240014d14d15d6e,0x2c11d584534512ff,0x2000000001067001,0x600b0871528e2bab,0xc581fab08a68a257]:=by decide +kernel
theorem a45:Q 720 [0x8bbac8058f802a,0x6dcd361df0c5bcd1,0x4780c3000000111a,0x1549619129100104,0x1008201001001,0x82008011002964,0x88000d4000,0x1ec459d54c788443,0x9c420d0287032422,0x9e8292a422090891,0x2104c38a688af886,0xf8841a04fe10cb4a,0x92492492d425fcd3,0x44221ae22ae0d027,0x708453f642e95249,0x244a496a825dcd34,0x42219e210688a38c,0x9241128a42209089,0x412de29a2110c71,0x83409bc2db0a2a3,0xca49249248259c53,0x41a217e2106889f8,0xa28422a000014050,0x8b028b0800800800,0x4087b849100000,0x142082145,0x281610000000001,0x2100201044,0xb91001482610410,0x1124400000000000,0x12d1200409681a9,0x104b44aab0ba24e8,0x1a2a220873880961,0x98096016c8018be0,0x1a2100120d06b201,0x2c000447c0488045,0x183137cb0a05c2a,0x20100804020c4bc0,0x2080402080010000,0x410ca25805400,0xa82038a8202a244a,0x49201a1340000000,0x400400082454200,0x42110ef40500a84,0x10d700100100000,0x340001029004,0x21000c10002180a,0x1168500000100100,0x8046c0]:=by decide +kernel
theorem a46:Q 736 [0x122f1644e147f,0xe911ef4152152012,0x18162ff96140b899,0xf9a890000242e01,0x9078040004008024,0x81e10088014b5492,0x4912800001000000,0x200227fc934189bc,0x861b057e950d2489,0x49475d0005200000,0x200040a074fb9a6,0x8268312f0610456f,0xce1b2c894a3ee93d,0xe29aa3fea146a157,0x804b11f724000081,0x4045172c281712a1,0x10011002080010,0x110000804400c34,0x45dd000002000000,0x80d3558f79a6ab0,0xab1e734d5454ea85,0x63ce820005706c45,0xbd0b29a800b27000,0x8400401157000001,0x200000210008284,0x10406c2814722e35,0xe8000100040,0x8000001080110280,0x163be2a7,0x9c58938a6ab08a68,0xb1a703209142a252,0x4928eb849209df14,0xd111f068841a233e,0x32c8a1524824904e,0xb8b1cf1117068841,0xa237e32dca152492,0x4139e29a221e238e,0x210688db8cb72854,0x924124138e29a220,0xe0d1083446bc5410,0xc68a30e446fc5c6a,0x1d00002011b700d,0x200000235e04207,0x31a7091119f44841,0x5de79444e4162a,0x1791632e800042e8,0x8228e2089f8918f3,0x440040230e39e79e,0x62ee28a8f3cae450,0x1b0c302a6fc53453,0x458bfc308a68a297]:=by decide +kernel
theorem a47:Q 752 [0x150aca3d20805,0x7293fca6ca6a0000,0xd0010008a380080,0x4084012cb2a96,0x552cb2ac7e50d86d,0x49e69a69b0c21b94,0x39a68bfc16e2e940,0x1b0a4734d861345,0xef27f1424901b614,0x5445c6a00001d001,0x89f8008000840,0x12010100205201,0x5258644a24000080,0x1008000820020820,0x82c9bc3a2a2c12e5,0x185d1df029a8b548,0x6aad1f41517b5151,0x7826ac59f4151781,0x98262a2f2aab19d5,0xcaedb6c8b196450a,0x924824903a78a688,0x7b834420d1277145,0x85210a55000c28a,0x5171a8000074000,0x1020000840022,0x1ca5120900053453,0x459178a6ab08a68a,0x2efe400000350001,0x24f000b26f1546e2,0xc89c535584534517,0x381904b908128242,0x4ae820a27164ce24,0x8e0d108340b7c0c8,0x25ca089482422014,0x3e29a24be247e210,0x6816b80b20905257,0xd84220820a1734d,0x6891b83442059e9,0x493d208949200061,0x8000000000100517,0xa83cd34134134184,0x1163819049728225,0x4844890820dc534,0x391c485c420d0167,0x145415006040a248,0xe28b8d40091f8000,0x91b8000340004200]:=by decide +kernel
theorem a48:Q 768 [0x5b0d9,0xc85448d9122a245,0xcb22450de165345d,0xb6da1db600040080,0x944c0a8c34133b19,0x6b00008290001040,0x82404824008210,0x2262152586889889,0x200402000208,0x820820c4921941,0x41412015258644c,0x3512000040080400,0x41001041045b0db,0x201b42a246c9362a,0x245406448a1bc2ca,0x68bb6db43b614544,0x5151451c2e171a4e,0x451c2e17224e470b,0x89171a49a2e97222,0xba2edb605ec186a8,0x410414c6a5562503,0x9653129521a552a1,0x354164dc8a413482,0x68d09a4a225444a0,0x90d964480120da15,0x4d0c924684904d2,0xa249b092d891455,0x9659142aca644e27,0x124a0da150a4ec8a,0x4924912922494120,0xd9035000400100,0x953800810074,0x30a9225049052b,0xa341a253e2106895,0x3804b000004a7c08,0x9102a4b0c8948800,0x8001008041008001,0x11001002010657,0x43aa811ca2312cb2,0x80d9a43562a23562,0xab4757555d54109a,0xaaa2ac59d559aaaa,0xaab1bd555511aaaa,0xaaaaa815d09d7427,0x421297401d40aee5,0x8502e25135120000,0x457c03a804000400,0x80202e100880101b,0x2184485430820090,0xc368901b94386c36,0x37ca2806180b270,0x69ec0022ae013d9a,0x7b02100594000,0x1008a78006374a5,0xf1aac38dc307d28f]:=by decide +kernel
theorem a49:Q 784 [0x854564,0x5659133142a2b2cb,0x29123b6171392493,0xa9249128200204a0,0x4844259644c59124,0x241a11000068,0x640048241248c484,0x104898054961a244,0x8000100440000020,0x24c701008801201,0x5258648000080000,0x24009002004,0x8a402a4b28922400,0x10000000106c,0x361b02abca951230,0xd8bc9a8a2409436,0x2f26a21b0dca1c37,0x16f1793510dad3c5,0xe45e61161150b051,0x4544517243044544,0x5c6a28903222e351,0x93f8bc8a0b171aa9,0xaa8a2c228a2e0008,0x908044c0a899d8c,0xb1868b000000881d,0x1012c4800800410c,0x89412084c1b01b52,0xbf5a537249041244,0xe44a44a4b1209142,0x8165b1a4a156254c,0xb293129542a149c0,0x8a8a49235449444a,0x889cb6c322a5c323,0xb6d8538256fa34d3,0x542a57e8d40ef189,0x2420a0410900a92c,0x32261a8900002004,0x200020800820826,0xc4a1446b2cb2262c,0x4ac4ac4a262970a8,0x5c6a26e492256a92,0x44a49043295ba01b,0x1b2484c1b0d80a2d,0x29b9264b80a24924,0x4a0122508964a542,0xadb4ba5db323f6db,0x2957a34d3542a56e,0x8d40e7c4e245154a,0xbf2994d8d250aea9,0x9625625133128368,0x5cda149c08a0a4c8,0x74945122512a2881]:=by decide +kernel
theorem a50:Q 800 [0x5,0x20397fd32994c065,0xeecb2cb20b213458,0x2082082082082082,0x9a324b0c0000000,0x2c0000265de4,0xab9cd36184934918,0x78c4841041130480,0x549619144c340000,0x8dfc7e7806934020,0x20800921104828,0x412030140bc8b8d4,0x93b80080000,0x236e01a040008400,0x3121041044c12015,0x258605a261a89000,0x236f20be0da4d00,0x104004908824189,0x82082260900a92c,0x302d130d44800011,0xaf8fc700d2680400,0x410012422414541,0x659144c345156589,0x591251312a8542c6,0x9c97dfe3593702d2,0x491aa149124c2894,0x49228a82a1018518,0x4445c6a0233e0020,0x4b9c012df0010,0x100084000508219,0x228022a190088b8d,0x9244a4684128424,0x30010448040502a3,0xcec7d3a652c0000,0x800120936082,0x898202112251868,0xcbc7cfa369351230,0x3452000244d88,0x902270480410c2,0xe46a0280000231e0,0x200025ae0420000,0x127719908209da4,0x2c8492c33a8da4d,0x4c8c0000d00812cf,0x42c38402008750,0x2463e0be31210411,0x3048101521816898,0x9b44ac0011878f87,0x10b0e100b0001040,0x2090018908208488,0x9805496510c88000,0xd4008c9638000104,0x753a294e88891,0x11212cb226634900,0x9000000000009]:=by decide +kernel
theorem a51:Q 816 [0x89089089089,0x4c498144630c329,0x10000122900,0x2401b0489812260,0x946133b196345801,0x520000002082434,0x15dceaa73aa6254,0xc48a2aa722629b1a,0x4a950a2342938548,0x4692491291296c10,0x511311304a30d1df,0x8ff71322e4c1d600,0x88a40004124bbc,0x10090d1b2e65414,0x4144a3ae0288057f,0x8a68341a21031f12,0xe71b0a2a4890920a,0xf714d131f068841a,0x25bf86410140a014,0x8002000100000000,0x80040003b0412260,0x4489461a39f1fae2,0x6666290000440200,0x2093100402435d7,0x69761309849a0b31,0x98ce3a9301041041,0x924930480430a050,0xa4000008e380080,0x800000004002000,0x1032092089e42110,0x4844103ab8a6898b,0x834420d01af00960,0x110000000a819151,0x796140b894880402,0x100804020104000,0x201000201100382,0x4021850280520000,0x471c00000080040,0x1a3321048074849,0x2c300c5399a71480,0x5201000148069c,0x400c30683661e68c,0x92c300000000001a,0x800004cc1c957792,0xe5ff0c249a48c5c0,0x25892f8800000051,0xa19151796140b895,0x804020100804020,0x1008001008801]:=by decide +kernel
theorem a52:Q 832 [0x1976976130984,0x9a0b3198ce3abb01,0x41041924904acaa,0x5d0820a545b14cac,0xd38cb28979405205,0x20f6052290711480,0x44619a00001aebb8,0xba6532980bacb2cb,0x2cb3aba082082082,0x8208208268cb243,0x4b000,0x33732f09ac1cd34,0xd36184261175861b,0x201b42a2561b2240,0x6d0a89586c8d1402,0x1bc2ca68bb6db43b,0x618261044c082101,0x1b48958646a2680,0xc3000801a4d00810,0x824004908820830,0x4c20898104202036,0x912b0c8d44d4480c,0x300080da4d020104,0x8009211041060984,0x1044c0840406d648,0x9191a89a89000618,0x100349a010200248,0x4082410401b42a25,0x61b24dec2ec120da,0x1708d65b22464437,0x84a68db6da1182a1,0xb4046b2c9368a6d5,0x5561184d609aca10,0x52a434aa5426a9ac,0x9b914826904d1a13,0x491213851aa146a4,0x12030e4648841644,0xf2b0a6e01b4924b1,0x2912924824510a40,0x8208b2104c228844,0x4b48a6ba6a747202,0x20520d74244011d4,0xd834009b06802564,0x2a6908210b214ab5,0x965128a6ba6a6472,0x520520d05807b00,0x424b840200840201,0xecf7327182610410,0x80a260e56193a922,0x4002005800460080,0x800106098411302,0x10108729123225d4,0xda25600f6041092e,0x104b000824020820,0x1d4e889d113a354,0x4849d7565b1ae800,0x5b000000740000]:=by decide +kernel
theorem a53:Q 848 [0x208464821a084,0x2b309211ac90871a,0x30c00216e0d3d9a,0x11018602d9c1a7b0,0x120d10835649618,0xd40000,0x2670e4ac3c9738f8,0x6124d2464e100104,0x892098124b248827,0x1a00001ec9857836,0x1a0160000d108009,0x482495400e8a412,0x1008d218548622ae,0x90d96150ac29d554,0x2180b5f1a84440e,0x84422c2348021006,0x401220251302a,0x30c8b909f1322e4e,0x1d6000088a400041,0x104120a4bacbc4,0xa266ff377c4a9894,0x4c9b7e245745754d,0x1f3aa6254c4a0da1,0x50a4e345452491a9,0x949128944a25d659,0x33679af930993572,0x426438ec45c25f57,0x610d8feb57d48724,0x922a0520901d0804,0xc90d509aae854461,0x50ad2aaa20745229,0x2902914ea000060,0x420240251302a3,0x24722c645c847ac0,0x9a78a4000410010,0x900258100004c7c,0x5120545e58502e,0x2512000200402080,0x4000810020080100,0x8292c96403632750,0x9912104906d0a9d4,0x254923424b369249,0xb4829436327420b2,0x591a1b013a8d9524,0x8d490cda0926d24a,0x5953ae854848d9a3,0x8944624aed2cb128,0x969e436052052350,0x20a5d99784452007,0x33f4d80000904300,0xd8c9d42644841241,0xb42a750c92468490,0x4d248d4824821806,0xc64e84106d0a9d43,0x2491a12413492352,0xa5954810411a251,0x1892b34e22512d3c,0xa0290291a810520e,0x2110089337340000]:=by decide +kernel
theorem a54:R 864 1 (p [0x60c354214,0xa08298d4aac49281,0xcb280e252a434aa5,0x426a82c9b9148269,0x4d1a1349446a88d])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p10u2d3 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (A (s a9) (s a10)) (A (s a11) (s a12))))) (A (A (A (s a13) (A (s a14) (s a15))) (A (A (s a16) (s a17)) (A (s a18) (s a19)))) (A (A (s a20) (A (s a21) (s a22))) (A (A (s a23) (s a24)) (A (s a25) (s a26)))))) (A (A (A (A (s a27) (A (s a28) (s a29))) (A (A (s a30) (s a31)) (A (s a32) (s a33)))) (A (A (s a34) (A (s a35) (s a36))) (A (A (s a37) (s a38)) (A (s a39) (s a40))))) (A (A (A (s a41) (A (s a42) (s a43))) (A (A (s a44) (s a45)) (A (s a46) (s a47)))) (A (A (s a48) (A (s a49) (s a50))) (A (A (s a51) (s a52)) (A (s a53) (s a54)))))))
end Cp10u2d3
namespace Cp10u2d2
def R:=j7 B p10u2d2 p10u2d3 865 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u2d2 i n:=d1 Cp10u2d3.safe ok
theorem a0:Q 0 [0x110d7a27345139,0xa28869d125125144,0x66894c90cfa25324,0xd6894d144944929b,0x6c94406ab25174d6,0xb255683a9924924,0x865dd7431eec2613,0x3d2430eebb1073d2,0x49299ad06838eeb1,0x3261add29c41b4da,0x70d683f6486b8db2,0x42fe49cd144e68a3,0x984c8d92894c661,0x7724a73d24a70a7e,0x85bc929a28924928,0x92533580d564a2e9,0xac17249232cc8d90,0x59059f41c5906d01,0xb2032dd2cfa03299,0x6c068301b23319b2,0xcdae3b5966db59f5,0x919da6bb7db6d659,0xb3b215f071641c5,0x90ab82c836853d56,0x53a4a6caac28eaba,0x556ab41aad9f5919,0xda13fb6e6c8cc66c,0xb36b8ed659b6d01f,0xdb6924c8d9059060,0x33d07184b20394c2,0x60cc929c25965919,0x8ced7193199eb3ed,0xb6c90d73d45139a2,0x137071441c590590,0x71b5144a6894d144,0xa60344065345d459,0x19b23374d76dcd96,0x59198cdd35dacb36,0xdaedaebacb74d608,0x4bc86090c1b5db4d,0x6e849dd35ba6b41b,0xa8377576d35ba53b,0x5c76b8ed71ba6bb7,0xd19db6db6da6bb46,0x66b08fdb6da6bb46,0x611765843c20fb30,0x7fb2c1ee0ef89839,0xc1be6bd59ae266b8,0x99ac6633718ce26e,0x306bb8c67137182c,0x160cfb418e09ced0,0x426092093bbf0582,0xca60b29db4b24964,0x82c905dbedb7327d,0xb6e76da4db6fa332,0x6db76bf6924924c8,0xd904192405fcc646,0x40724267a494e465,0x98ccf5919da33241,0xf7d041927b3d6590,0x5bb20820af98820a,0x780cc418caad5653,0xe1827e14d5715609,0x755a0e32336466cb,0x2cb368ced07d07d0,0x7df4107d04109823,0xc10f682081fe0301,0x80fb00ef6a0d0710,0x68369c699ae14edb,0x6db6d71dbb5fb4d7,0x681bc1041f7d0410,0x7d07d09819c0bf68,0x20815e620c06032d,0x27b4ca70a6d38d3,0xa9b4e5a33daf811e,0xdb9db680fedb6d19,0xda0fa0fa083e83ef,0xa082492cb7410648,0x37927b005eebb24,0x359324359253b6d8,0xedae3261add29c04,0x1067a0fbe809e7be,0x924807ed0419002f,0xe72496bee48dbf4,0x1f0a70992db6d19,0xc4c00e4dce5b68cc,0x907d07d80820cf7d]:=by decide +kernel
theorem a1:Q 16 [0x113,0x99cd145944944945,0x1449449449451f51,0x299220745b64873d,0x12993ea238765925,0x17422e0b2590984c,0x925119a273646fe8,0xe24b6d1399237744,0xe689cce68a234744,0x944945139a273244,0x2e89cc991a273243,0x2e89cd964945d658,0x2c96411e06724939,0xa8c6dea391a8c6ce,0xa339a8c67e2ef16f,0x8a9c53e23791859e,0x467365843c19f230,0x5b821c0becb00fa2,0x89cd1c71651641b5,0x145129a3ea253198,0xd7c06880d1751659,0x65174d76b3eb2336,0x7d4466331abba6bb,0x6e6cb36daeda894d,0x1398233988233988,0x234f87345151a38e,0x34ca6028a28b28b2,0x8ba8820e20838821,0x2f0410410410591a,0x38cfd9a60b9ce60c,0x632227107c0ef82,0x20719b94c65e3270,0xeb869c31f19642ae,0xfac8cc63e317659,0x21841c260820a704,0xfe0820bf0461fe8,0xc1c1f4117f820a25,0x398823398cf66305,0xef31451177a320b9,0xce72425145925945,0xd241041041d98324,0x921248b7d9a41931,0x15c8c80e484c0e79,0x25316b8b3e46598c,0xcf59198b1c57e430,0x7f930180bf07d041,0x927b056e894d1398,0x23398cf663055f0e,0x68a22a706493115c,0x2414492494492410,0x4107105960c98c90,0x6f092453f6820c9,0x224f176bee484c91,0xb9e925314b8a3edb,0x65b683dc9ddfda6b,0xb450f0104107d044,0xff24f609dd113792,0x73444ce3312f9273,0x8257127891c9c608,0xfc939a2888dd1461,0x309893c5a2892492,0x892480c29e4a2e83,0xbc1724922289cd14,0x51f5139b28b20da8,0xa2531980d101a2ea,0x2cb2ca2e9aed67d6,0x466c8cd119ba6bb6,0xe6cb36daeda888bd,0x139a289cd129a222,0x744068bed101887d,0x12980db6894dd35a,0x25344a63301a203e,0x1a2ea20355851c06,0x894dd35d2c06ab41,0x813dd7d924885c06,0xc883d98207243ff0,0x98480c06ab2994e0,0x6fc98496d573d019,0x4c3ee1ef80341837,0xc98ab41b4e7a0329,0xc3592fd9090f3938,0xa289cd146077c984,0xc2511992539e9253,0x9e92534515594ca6,0x345064d34d28ba6,0xb25c92484932301b,0x21d76613039e4871,0xe120301f0e06fc06,0x494db73d24b6ab80,0x329c1980ca6db0db,0xa0f564c55825e7aa,0xbf506d386b90d73d]:=by decide +kernel
theorem a2:Q 32 [0x49262f,0x180c1924313c30f,0xc80301c9099ec86d,0xb65b3db4a7e985ed,0x1993019e83e820cf,0x67b2484a68983d13,0x9a289cd144c0e892,0x8926a288cd129aac,0xbfe894c96da25324,0xd35a2892892db449,0x3512980d564a2e9a,0xc164aaea75324948,0x278002004005f700,0x83442300227d842d,0x403068855b6d5833,0xadb4a6e8db4d5680,0x2d168344220b4333,0xd16da5ef06da68b4,0x1f45a2d10835554b,0xcea977c45402a975,0xc2a152e780553443,0x9324457265c7c98c,0x9e4d5b726abc99a2,0x1562b6ab6cf55b6d,0x1e3aa6da6ab0930a,0xb6daaaaab2adb694,0xbd536d355b55555b,0x6d1ffab6aa6ab0db,0xab6ab6ab0aa68a2,0xa2c52df804500aa3,0x716dc038d088a4,0x8afb1457de19f62e,0xb45471a11d6ab6eb,0x67a2db68e3f3b6c2,0x29a49b95d6ccc8b6,0xda527c6da68b6e55,0x5b55b55355875bad,0xcee3492646c820c9,0x27b0b5f232039213,0x3d24a7232cc66d19,0x93ec067a0fa0833d,0x9ec84fb73145458a,0x5a7008b680551862,0xcf8071a2114915f6,0x2da2bef0c2eb45a5,0xe3442adaadba0b6e,0x36d375aadba0b6eb,0x67b8db4d16d07dca,0xab6ab6aa6ab0eb75,0xba1c6965d6658f2c,0x395fc139da57704a,0xde56704abe0da695,0x5e9653a594ed89d2,0xca9e54769bee96fb,0x69da53fb478f6b6e,0xd1c7da69aed29bda,0x52fb5b76949ed348,0x5e6dbedb6da6db6d,0xa49251f28b820c92,0x143e141e1b2125be,0xe484cf49b9c36436,0xdb2db4d199b0107d,0x7d04d0619ecf643,0xd27f93dc9de4e72,0x6f935c99e4c725f9,0x2dcd257c4c94e49f,0x6db6ee6db6d925c9,0x1edb24390bcd23ff,0xbefa6fbefbb04f5a,0x1542088ee014687,0x55a08dfadd534165,0x6e751a1d533ed5aa,0xdaa9d6ab5919eb6d,0x217eb5919a555b55,0xb55355855aadb691,0x9d5aad50a35456eb,0x6d22fb21322bb20b,0x20b244f0488ec9b4,0xc3690fe9a692db23,0x32d9ae936986da9b,0x2cb233646769acc3,0x6da4376466c8ced8,0x5936db6df485e427,0x9907c82f6820c06,0x240f8407065aab5,0x5c55aac1f5565341,0xcb6d1ffdb683eda5,0x3f47ef68ced4d820,0xfa0fa0c20fa0fa08,0x20c3e84c7de3e7b4,0x1047bf31047af018,0xcb479ed329c29b4,0xe34ea6d3968ced1e,0x3db6db6da33b41f4,0x1f4137d04104d07d,0x4124991da083248,0x3bf83b792d01c909,0x9e925392db65b3db,0x4a7e8ebed1993019,0xe83e820cf61b0df4,0x92474f6820c839f8,0x739072f25afb9236,0xc929c6d9325b6c19,0xda38f96da33241f4,0x1f60208321f6433d]:=by decide +kernel
theorem a3:Q 48 [0x2da1169a622,0x80944cf42249cd13,0xd08c871248a1059,0x121144e4512c545a,0x9916a625130c5f91,0x24e68986e449852a,0x85448ab3249ef8d0,0x99b8169220fa1f7a,0x35428944a25128b2,0x59c3c27098707254,0x70d2614592da7538,0x4c37392677869308,0x4cbcf1172468b2c7,0x947c9de13348ae69,0x29b8d369905da63e,0x7699ad38648e0e9e,0x430d145458041546,0x18dbe01c6844515f,0x628229369bff0c2e,0x18a8e342395c2e6,0x45b6d2bbe36d345b,0x7456dd05b6d37be6,0x67a2db69bbf1b69a,0x2da4a6f2aadaadaa,0x9aac3add6e771a09,0x8b16882004033d1,0x139806d34490804,0xb00820000dae2005,0x2205cb0a0062a38d,0x4880080080402095,0xbc0209a010002010,0x804020100805269,0xaa0480004400880c,0x7e0411120fa10051,0x81c1a2054bae22b6,0x83e85402a959c126,0xbaa6b26a09800804,0x208f5c0209a0110,0x20fa010481e0107,0xd008268041840201,0x8071220b441041,0x27a24c4404d12420,0x54c0120022244448,0x152584c8a3512000,0x2006133c0209a010,0x410410410411298,0x24104104180084,0x44c6d88891040a8c,0x26b67a262afc263a,0x3593512008010080,0x40201104104120ef,0xc49e890d1246f120,0x916804022093d121,0xcc49b47121a31200,0x241041112054961,0x3228944800022006,0x12fc0209a0102082,0x8208241cb892111,0x298000090d0e2026,0x883001088911133d,0x1040a8c262cfc287,0x89ad9ea359351200,0x402010080402208,0x2093d10412424926,0xe736f9b5c1924337,0xc849663792130c4e,0x494cd9e6c79212fb,0x973e16de7a6bf35b,0x9abcd4e477227929,0xb808240f07d04183,0xbf9e9a7cd2f2484d,0x1e09048b40201104,0x1048680480100243,0x438889908152584c,0x8a25120002006141,0xc0209a0100410410,0x410411129a273046,0x70e73d98cf61ce1a,0x67f45133b8321324,0x3493238289249289,0x2482082082447064,0x9244a6000020266f,0x10491b1800844488,0x2088986670a8c26b,0x612dd1ac9a8956eb,0x4000804020100804,0x4104104104865fc4,0xa825bea820265750,0x4504864f18908208,0x444c323892360549,0x613228944800080a,0xaf095e1da6100b00,0x410410410410582a,0x2c515162bec531f8,0xb85c637151c68a8e,0x698b3415f78073d1,0x517d94f1b5334546,0x422db6e1754c5c03,0x151c68a8ec9971f0,0xafbc031696fb2a7e,0x36a668a9bd93c9aa,0xf263cfc99b938700,0xf3ef3b8d4a6c1088,0x9084448889194801,0x422244448c9899f7,0x1b63098a8f093e8d,0xa4d44801561a60d1,0x8809624f412c971,0x3121a21061104104]:=by decide +kernel
theorem a4:Q 64 [0x1234dfa6,0xdf1c6678ccd35e9a,0x74cfa65d31f8a61d,0x2fe977c4663346f8,0xcd10e85fc713ff9e,0xfcf2e72f393eba9e,0xf53deaeea4b4b7ea,0xb95ea2b3da0e567,0xbd656ea0d2cfa8ad,0xd67b41ba8325d2c1,0x72b41c2e5695f750,0x64b3d82e567b8592,0xd060b71a0d2af2b4,0xa7ba2b15a51d9c5d,0x7456236446eeaeea,0x93f744633745623c,0x5d15eb880ce7e231,0x188ddd406937d456,0xeb1188d56abd447a,0x96f511ea5b644608,0x20c07182b060292f,0x8c88c11183888c56,0x96f13d88d919e28,0xb36da0820820e20e,0x209fbc185820b223,0x64577b493838b20b,0x291fa51a522e90f0,0x4462b11c2d911b22,0x34556334188d9c59,0x19da907b456c8cf1,0x4466cdb6c2d166d3,0xfbdb6da8a28828a2,0xcd2ce288ad1fe8f7,0x51451de8a2caad1,0xce3346fb38a22b19,0xa35dd55a288cd919,0x8cedb59659c51c6d,0xb6db6d3bfda8cf65,0x18ec8ac1c59059a5,0x9a517e8b705915aa,0xd15ecaad955b2ab1,0x9a0d56ce2c8ced45,0x3da71f659646633b,0x6d42bb2cdb6db6eb,0xa9ec13deb6ea4b44,0xf824b44b822b3dd2,0xcf7ada88f44392f5,0x25caf515db6db6da,0x6b95db6db6da7efb,0x4676db69dfed1988,0xc462343f8ad0ee0e,0x22306762311da234,0x37a19c111c2c462b,0x1188e162311a2ab4,0x2fd2c476e368aed1,0x9da71fb6d85db6a1,0x5ed35caedb6db6db,0x5144104180c07182,0xb0509f114414412d,0xe20e288af1423bba,0x828b2c838a233b6d,0x71c410410413b38,0x283f64b60820e305,0x60e30180a0de32ab,0x712da0bc12d825b,0xc5065b6466c8cc16,0x5966db4141382717,0x71c413eb82083ae,0xa0820c060281f80a,0x5e0acf74b075407,0x828073ff92f50657,0xa8ac1b4fef6db6da,0x9fbed199f9cfbe0,0x827d70617ba70410,0x4ece0e2131182083,0x8cecf9f310603013,0xe3ca4474c2c462b0,0x446096cf7e7b11da,0x33b4560db6db6da0,0xe209c5c104185ee9,0xc1075d4104180c04,0xf6f013d7c159ecf4,0xe0ea09e7cf2e4bd4,0x171ea2b3c79e1c1b,0x6db6db413bfda333,0xbb9dbc10410413b3,0x83882e37184cb608,0x20c0713af9d5e0ac,0x1874f04e8f295582,0x5ba4a65b39f825b3,0x9b9cbce4e832d836,0xda33b4e3f6db6da0,0xe209c5c104104171,0xb8f1248a10411211,0x448450a82c89c8a2,0x422810d350450444,0xc31384636d130d08,0xc852a85448a59724,0x9ff8d64dc0b4904d,0x4d1aa144a251289]:=by decide +kernel
theorem a5:Q 80 [0x8d76e,0xee223c5d15a38ba2,0xbd575eee2e8ac562,0x374477b75177559b,0xba2311a95c46e8ad,0x101a83f574562311,0xa28c7d446896f511,0xea5b64474e3882b8,0x780c0565f1911838,0x88c56ba75cf82230,0x540e9b73d88c1651,0x64f62307164560e2,0xcc8c144b82b97041,0x410416457310719,0x8838cc415c7cc5d7,0x69c71a5d05dd564f,0x19659641671d5904,0x10410419d8208208,0x20b223bd82b87a60,0xaf106620ac7e3223,0x4462b071118af15,0xbf825bc4f6230594,0x8f838b2334593d88,0xc107104107107105,0x2e0addc105d15ba,0x2b8b6f77198922b8,0xb6727175d8ec15e3,0x98b1726911c7600,0xe67abb29469d4472,0x4922288208320af1,0x561f114414412de,0x20e288af15afbba8,0x28b2c838a233b6d0,0x4107107104104104,0xf5e0ad5dd15ba2ba,0x569eee3312457168,0xe48add763b31260a,0xf18b0726911c7600,0xe67abb29a69d4472,0x4921d3f559feab37,0x565faac9c158fc5,0x8b82b0f8b0782b53,0x79ed49e0ea0a7fd3,0x5e4bd4195ea2b57f,0xabdc148ba3fd17e4,0xb437828975778cd5,0xceadf0410410502e,0xe208209ebc1c55a,0xeacf533a91d46ea2,0xf50fa7dd34e96f49,0xfab1d57eab7497a4,0x3d1ee8b744fa19d5,0x5eaa754fa13d06e8,0x1f3e3aa5d51e7b73,0xa3aa1d4fea777457,0x3104673198cc6630,0x56ebb242613056a6,0xf1188e3b00699fd5,0xd80820820c9248c8,0x8d9659c6915b34a3,0x49ed4ce2311c2e17,0x488d12da75cf6236,0x594593d88d9c5915,0xa38b2a5f21cac470,0xb4593dd27ba4462b,0x6711188d4ae23644,0x6234446a4f52388c,0x47888e168e2ab457,0xd2d47e231588e170,0xb1188d155a73d072,0xb1188c468a3bd574,0xb11c2d155d2c467a,0x755b22305906038c,0x15830151bca44623,0x15e2096f13d88c16,0x41c5919a2c9ec460,0x820820e20e20cac1,0x85820ba2b7456eba,0x2b11b22315ba8bba,0xa8bdd11c2c470b47,0x101a0bf5513ba2b1,0x188c462bc5101a71,0xf595ba2311a2abd4,0x46896f540788f52d,0xa28820830180e305,0x60a87e22882896c6,0x78bba828b2c838a2,0x33b5104107107104,0x104105c60a85c062,0xb018ac072301a83d,0x40ec96c065b01a7f,0xd3ee0355a7bd568a,0xf2de203417a79d3b,0xe0339f96d3aeab4e,0x796f101a71cb633c,0x50696701a4dcb6ab,0x55a39d5688f5596c,0xb68072d9e7cb6737]:=by decide +kernel
theorem a6:Q 96 [0x25c8e4b,0x8fdc6ee2f713b87d,0xc2ee0f05c0f1bff1,0xbef1bdf1bceddf6e,0xbc6e792db8f24261,0x30d6df9b216dbb6b,0xe369db3f0b65cd80,0x82ce704134186490,0xc36430d5df9bb5da,0xebbbdaeb2b1aab4b,0x1aa3d8d5363c6a1d,0xd457b20b2c8d74d0,0xea99d4aacd6d566c,0x3e77535a545551aa,0xc2b5541d5afe9285,0x1aa221a851aa26bb,0xead6f15d15d74562,0xbae8ac5743ac8ad5,0x4186720c339ace19,0x15d75abe20a2bb86,0x170b9d453611c08a,0xee82bba0abcfcae1,0x70ad57ceea6bcaaa,0xae755676cee673ba,0xd51497bc230c8b40,0x20110405a9e249d8,0x441800844484202,0x68815184ce8d11b9,0x900c000201004104,0x1048689066208906,0x906236a3aa230c80,0x6d69f8808ac036b4,0xdc022d1019d8b402,0x361d09b4bc40034,0x9d040d44d1157552,0x18542a1505535564,0x400804168f804134,0x300200201061000,0x20c2010080534d34,0xda2ed0f5510c8b40,0x22d008b40201b5a0,0xe202cff1c8010422,0x241ac9a20559ee15,0xab3bc167388aba0,0xb37c5355b4004020,0x8040200820040201,0x8061a0106369a6,0x9a6cd7667aaab0c8,0x6d6638808ac036b,0x2fc022d008b40219,0x6e1d10008206b268,0x81d5595e150a8541,0x54d56d100201077f,0xe0104d0002080402,0xc20004020100ad5,0x6bab29f6a3500dac,0x9f008b4022d00880,0xcec6002081ae9a20,0x82054618146e746b,0x9d0000082e300020,0x1100201008801483,0x48311b25d5118640,0x36b23c5a2033b168,0x45a0101b11d6438,0x80408209b453622a,0x4355d0a90c2a1505,0x5855644008040200,0x20020105c6000402,0x100a8a451e44322,0xd0080440088202c7,0xf1231dc600208444,0x8809a205461a099d,0x8c6f46e740004008,0x402241041041242,0x2435452319f16c32,0x2d00880b17c482b0,0x8918ae011060044,0x488821013440a899,0x89e30d11bad00804,0x201124224344,0x8248441045148c47,0xda8d45a0110161f8,0x80110482b1800821,0x14d8822242a302c,0x68a1ce899d001000,0x2011003186e04126,0xf1c41041145230bf,0x8c322d00880b09c,0x224158044180101,0x60f8810420268815,0x443ce8c3446e6402,0x100000804410012,0x6f1c411452305f6a,0x3516804022080b03,0xc412301c60020840,0x536208890a8c3450,0xe744cec5ff800004,0x220062fdc010410,0x4127aa2917df8b61,0x916804022080af9c,0x2245ef8c004202b,0xd710224404d102a3,0x2d72f3c65e3c5dfa,0x375a000402000402,0x2080082093d74562,0xb65d65d45dd567ee,0xb22365d440723d5d,0x671a616ce2e8ad1c,0x6999eb2b7456cb28,0xb3a88d167509ea13]:=by decide +kernel
theorem a7:Q 112 [0x163b09f15d74562,0xba2bae8ac575d158,0xae86e12e2bba862b,0xba11e2bba862cd05,0x77415dc6ea68a8c8,0x4575dc2ea18b85c6,0xea68a8e0dbc3f0ae,0xe15cef8d15174a78,0x37cb2df1a1b876ce,0xe373b8d5149087c2,0x3c23107f42310183,0xba2641bc02a00541,0x94801410809a8901,0xb133b20ce30d11b8,0x60000d10881d101,0x2c48689210041041,0x14905f52621dceba,0x2b0ea744060aea00,0x5400a81d50450450,0x404d44c840aa4586,0x46a26a24000080d0,0x8800082484010410,0x451497bc23c23104,0xf42300a820304744,0xc81f80541a860148,0x9814101351203633,0xa267640dc688dc03,0x1a4e20040068840,0x82082082434491b1,0x4d09817e24915e2,0x71248ac574575409,0xf3aa6254c4a773aa,0x68a625131378d86a,0x15644c59130dc8a0,0xda150a4e34545249,0x1aa149128944a254,0x52407f2235168040,0x22004410180b8920,0x1e30012260809a20,0x5461a099d900746e,0x7400040080402008,0x2082082090d1246f,0x425fff89245789c4,0x922b15d15d4ff7ce,0xa98944c7f7e253a2,0xba9fcfa298944c4d,0xe361a85594c89889,0x86e4506d0a85271a,0x2a29248d50a48944,0xa251249aa47efa91,0xedfb5da87ebad402,0xa005444c158476a0,0x148805400a8899bc,0xf1c8c3446e744cec,0x7e780003426c400c,0x7e38020820820820,0x91f7e8bedd17d7a2,0xfa745f3e0be5e3e3,0xc17c3c7bfc7bbbdb,0xdece8a20a20b9bdb,0x7ee9a8a6c1d5ebe0,0xa2cb2e9a8a6c145e,0xae0820a6c1341041,0x4d826820bd3c124b,0xd1c138924561d4e8,0x541141140ea8015,0x4504500a92c3226,0x6f3c000081d08800,0x820020820890690,0x623bde1186420c32,0x233887599d841864,0x3cfc323002274208,0x1a89a21542613586,0x72fa37320000d0c8,0x81d103cdc1ba9a19,0x83300420d1083554,0x186d0623797aaea0,0xde4e2338aa230c36,0x676a90d06f1f0caa,0x830caaf170c86c91,0x150dbc3c360361b5,0x437c9a89a21562a4,0x3562acaf54d04d55,0x9761542613555555,0x72baa6accd559555,0x559eeaaa6aac90e1,0x55556154d56154d5,0x1497bc230c841864,0x22080e20982b008,0x83001088908404d0,0x4a573b0688dcc802,0x40068640104104,0x121a24198820ae8a,0xeba2b15d75e0e1d6,0x4562ba1d6456aa0c,0x33906186ccef3bfc,0x322922ba28aee19d,0x170b8d44d08e21aa,0x43d05627e7758453,0x5d372b9d985727e3,0x75345472aaab8d55,0x9db3a0b871b9dc6a,0x8a451e44322d0080,0x4400882038891dee,0x3001042224404d10,0x2a36062373a00020,0x402010041041041,0x48689380e2bbbc5,0x77380ddbe2bb5dd9,0xeec70eb22b15d7e0,0x375b8757b2ea755d,0x3e19ce970ce747ba,0x1dcfe1914915d149,0x62b9df0c2e171ae6,0xf3442ab99d5657e8,0x2b13f43ac229abcf,0x37397d572be82b93,0xf0331ad87345b5aa,0xe9bcaaacef571aac,0x3b6871ba1c6af1cd]:=by decide +kernel
theorem a8:Q 128 [0xeba2b7,0x456e8ac5720f11ba,0x237517757dbba231,0x188dd4406eb7d656,0xe8cc47888e1623c5,0xd858ae40e8e2038f,0xfba331588c468aaf,0x511a25bd447a96c1,0x22ba086a089d113a,0xdd4d0e8aeba2b0e,0xba2b0434e821a744,0x49d3a05cb0a05c6a,0x26a4406180e80eaf,0x6805dc40001a010,0x3a010e805d15ba2,0xb6616ee2ce2e8ad9,0xc5d15ea6cadd7446,0xe88ddd5dd5f5eeb2,0xcced96456cb2ea7d,0x4d6456cb2cb3ab2c,0xb3ab3ab29069071f,0x78f7aa830431018c,0x78b4022d0080d810,0x444831e708206a26,0x88152188aba0c77c,0x2a15055355640040,0x40209a0110020c7,0x5c02010083080010,0x804028384bc1fc1,0x82bdb0778e78ae38,0xf1bf827c09ed7fbb,0xf5df4e0a0d06f1fb,0x71418ae36f1af41a,0xed74fb81e9683b6,0xd69bdb6b2fed64fd,0xb0dad4fb634e2b8c,0xfdad07b4676c30bb,0x6db6db6dc4a81d50,0x450450404d0ee75d,0x8cb8753a20318f00,0xa801500a92c32351,0x3512000040680400,0x4124200820823a2,0xb98b22b98838c158,0x23382b04d8c3bae8,0x8e08dd05dd5f3f19,0x65964165bffab208,0x208209a0cec10410,0x410545245ff20c10,0xc5a0112620110600,0x2111322ee10809a2,0x546133b22de3446,0xe640100200040200,0x9211041048688204,0xe860820c0608f057,0x1678af83017cbc41,0xa0c141838a0c5715,0x78a782e976fb9ed0,0x60da0b53ed19db6d,0xb682082c3f04d058,0xfe0e209b0b041c4e,0x243a9d00a8228248,0x413892628e194e80,0x5412622280549619,0x130d4480030c0801,0x81001040208243,0x4410915922b6456e,0x8ac119c15cc60ae4,0x313f65d9213098f8,0xf8cb3199dc65bdfa,0xb3019d820820c8c5,0x790c15c8a29226fa,0x25e224e2d0080441,0x242bc60020891113,0x223e202688151867,0x47c6f389a22f221e,0x8dc9b00000804020,0x100412441c410490,0x8824342708f04106,0x31fde0c05e0ae1f,0xf0f705f0f1e7ef17,0x5dfe0ba1dcfeddf,0x6eb838c3be1cf0df,0x86bb63dace0db6db,0x6b41ed19db682082,0xc7f071867c31c104,0x1607826826c2fc13,0x890ea7402a08a092,0x104e24985b8653a0,0x150450490af02a4b,0xc8986a240000801,0x80008200208209,0xd245648ad915ba2,0xb04670573182b90c,0x29d976484c263dfe,0x32cc6632dcfd5980,0x820820c924862f7d,0x3a9d74562ba1d00b,0x22b04ba2b0830e80,0x986404c322bae801,0x40d44d088540a05,0x25e3454444131112,0x22241b0d08825300,0x686400e8343a0d]:=by decide +kernel
theorem a9:Q 144 [0x100af2256e8,0xa45144a430540451,0x551555947aaaaa2a,0xa2aacb74639a69a6,0x9a6c30c309a6e4c7,0x9e04abc4a9c2729f,0x1008252e00015442,0x78a242b28f552aa8,0x5440080400002000,0x410032bd15e69b0c,0x269b0c269b68f1c6,0x242082080a92c309,0x9198800010400cc4,0x41008c7f869a6,0x830c360efe421148,0x805411411411442a,0x212ca25100000000,0x1000009250f18e,0xe49a09b2186c1dba,0x28a8d19249222892,0x4928c44104106029,0x3924918de84734d8,0x6186134df475e100,0x948825041248948,0xac0b4800483d8001,0x2026026000092649,0xfe319cd361861b0d,0x83a7189082089814,0x2a426461cd61801,0x31260010410000,0x41224c41008c5f86,0x9a6830c93bc360e7,0xc02d041091268489,0xa0b09244c490000,0x402010086c6,0x2b926826c861b072,0xe01ec49bc4020004,0x15455442ab3150a,0xb3542a0100800100,0x20000313d05e69a,0x69a69b0c269b68e3,0xf1248ac5743a9061,0xd5012a0250a82cb2,0x261a114087541141,0x141023214aa150a4,0xe345452491a99491,0x28944a25d763b098,0x4c7ef930ba2b7457,0x20eeee3208e4e320,0x2e4e24c22b41a0e3,0xb1ddee47d5d88369,0xb4f541c92482ba2b,0xaa4cfa2989531289,0x86e249158ae8aea8,0xfbe754c4a9894e8a,0xea99d5312a625130,0xdc8930a0da150a4e,0x345452491a994912,0x8944a25d764beec2,0x6130d92b9ae8add1,0x5a0e3deec65e45fc,0x98a3c89b930b741a,0xe3b1dcee3fd4d74,0xe7106d369ea6a0e1,0x92430d90c35d15ba,0x2b11c93ddc66248a,0xe6248ae1b2477456,0xe8ae421dd15cbd92,0x2b901f24570d7b79,0xa48ac46238ec01b8,0xdf57608da2ecd7d4,0x4724920ac5723f15,0xdec5723715bdbcd9,0x17dede5f7b15a8dd,0xbee2fdd8aef6d476,0x87b33d94ec9751b1,0x9d88ec2f60bafbc5,0x74575d15875d15aa,0x830ee4186744bc32,0x28ae8a08a4bb227c,0x30b85c6a268472b8,0x5c2baff1ba9a2a3a,0x2a43d0521bb21fd0,0x590b8a8ba33caaaa,0xe355676cee373b8d]:=by decide +kernel
theorem a10:Q 160 [0x199082242,0x24212a01a2468a74,0xf860290200040208,0x2080005a6e69a69a,0x9a0cedc1341053a,0x28c4675f0984c241,0x44e60b20a3116930,0x4104180c06491a5e,0x92734d34d86134df,0x413f852a8414e9c2,0xd39f412aca072281,0xcb32aaaca552aca5,0x426904d448269269,0x3a47cd34d34d3618,0x4d35a60970104000,0x2208818500000000,0x9011004d5c008800,0x53974d17469a6a8,0x51a883ea61e10010,0x402691092592413c,0x88136f0009b384e6,0x9e090884d46004c0,0x4c2600241338f9c3,0xb4da1e69b0c269ad,0x320bb4e60e304c20,0x820806d258613233,0x1018600124cfc400,0xcc4080400412620b,0x41cd34d341841341,0x2078337f488a8a07,0x4534534534488a8a,0xca65329923b6150a,0x924912924949bbc6,0x7f9269a6c861b080,0xe04dbc002000061a,0x5505486aaa150a80,0x80082000083b300,0x8040019ee8ef34d8,0x6134d34db47ff6cb,0xfc09b38020800022,0x4a8991692c300082,0x4020ecc400890,0x2002033bd1ce69b,0x6cd7cd36184d36d9,0x7b92e6af34f9a3c9,0x24933f2427337099,0x21345c45820ccbc1,0x6449c8ce746f9a6,0xcc9e63f0c269becb,0xbd145468c9249014,0x4924946220820830,0x149c9248cdf46b9a,0x69ae62f0c269be8f,0xdc2730f983da0830,0x180c06370db50683,0x883418353699b21b,0x6d97fdb6836cbdfd,0x977da68ccdb4a608,0x3e820fbe826fa082,0xc209a0c3e80104d,0x8104c2000196000,0x4404400000000029,0x73a66ba34d3542a1,0x46a1f7840f61112d,0xf01041209a4504d2,0xc90444abc0000098,0x2404c001309812d7,0x967b4d99e69b0c30,0xc269ad31f38c1300,0xb414082839132331,0x49618400c4980001,0x41041224c410000,0x598e69a69a0cb1,0xc18413411ef8c130,0x82242084add22468,0xb0c04a5c08001008,0x410000b2fcd34d3,0x4184195f826823d7]:=by decide +kernel
theorem a11:Q 176 [0x2d400a82282,0x449a8922d244c491,0x3800000000001001,0x218dff34d0688f21,0x86c2678c48412904,0x4854961302e74c60,0x10031260082080,0x1048df786d2de87,0xe0c30d90c263805a,0x580541141224d44,0x282d02d24a444a00,0x804100121,0xb1bde49a0d0de430,0xd84bf18908209131,0xa92c26058981712,0x6000008208208208,0x2449c6efc3695f42,0xf06186c287cad382,0xc1759facbd63e130,0x9d6a9e492482e02e,0xb0f537a83934ef92,0x4cfe4957f6f3b75c,0xd3694f42786134da,0xbbd5bc02d02c02a0,0x8a08a25aa05a5924,0x4c00000000000400,0x4ab3c6e79268341f,0x90c36141f924f693,0x7be41ef9aaf8aab,0x8140b54f0a84d524,0x505545aa084c5545,0x45aa2aaaab4ff155,0x598aaab33754515b,0x8e9bf7dd51cd35f7,0x49786134d7d929f0,0x2450828016822420,0x45c492a6592aa0ab,0x327a6854904d28b5,0x516a944dbc3691f4,0x786186c36127c0a,0x9f800082002a6e12,0xa909916b0c010400,0x10080440080624c,0x2036dd32e69b6d2,0x1e186da979a6da49,0x702a4e2a3e13a8b8,0x804150f000a83854,0x161349a255569fea,0xa5550a8801008200,0x10665e006d7a63,0xcd36186da3fc309a,0x6da48f00f629ee20,0x100020a7785416aa,0x2d555662a1566a85,0x4020100020800100,0x369d30e69a69b6d1,0xde184d36d243d39d,0x174dfa6bd33c1a63,0xd2fc1a5b834afa53,0x8369b49f85f7c37d,0xd25e91ed3a9beed7,0xdd4cd7dc36d21eda,0x3fdbb1fb68ef6db6,0xcc9edb4db61b6db6,0x1b4db4da379b467a,0x2fd15e89f447a1fd,0xde85f427a0fd05e,0x81f407d8fec7f863,0x3e1eae7fe33198ce,0x63e339fbcfbc6633,0xd5cf9e7be6cf5c62,0x42082080a92c2646,0x6230000801988100,0x80002091a9f0d34d,0x6186c8602fc208b,0x33cf088a40a50412,0x4522994b32904432,0x4c120261924,0x4c00439e3a0da8e,0x69a69b0c269ad305,0xb8c8841408981044,0x4c8c39a4b0c20066,0x2000041041049888,0x2000000b4fcd34d3,0x419df830826820af]:=by decide +kernel
theorem a12:Q 192 [0x284121850,0x28e42a0100000002,0x10004000000039d,0xf8dd67fc6ab0e37,0x167f5d1c7373f091,0x17374484173ca227,0x20b150bc8e6e5e00,0x20b6b882d8e2417,0x27004005c7dd1ee7,0xf34db5bd9dcd3618,0x4d36e2f70fe4907b,0xe41ef9b838b7f814,0xa0b0aa209cd5598,0xa135491415516282,0xe2ab354109aa2aa2,0xa2d51555559478aa,0xacc555545aa28ae7,0x75079a69a6beeccf,0xc269afb2a78140a,0x170a48a8502e4a,0x85151566854a8515,0x156685490542b940,0xf8dd65fc6c30e371,0xb8a8e05200020800,0x15484c8ac300082,0x100827300004004,0x4400880101cce9,0xef34d34d861b6dee,0x69b694fc02580008,0x2002042a42645ac3,0x8000040801120,0x4072fa75cd36db2,0xbc309a69a6da5370,0x2dde2dce20105b7c,0x2dae1505a25555,0x9552aa8540209cc0,0x2200403126010082,0x20ecc00e574,0xe79a6c30db64f861,0x34db4a5e01ec5b3c,0x402000416c70a82d,0x545aaaa22a1566a8,0x540209cc02010080,0x6004000820000801,0xc9e9c734d34db6c8,0xf0c269b6949c5151,0x62dafc022da01546,0x1ad6e31a2115f62b,0xec5b457de185c2e3,0x45855b55b75a2dba,0xd56dd68b6eb6d16d,0xb7dcaab6aaa9aac3,0xb6871b8db4db57a2,0xed4f6da7c1b4bda3,0xc1b438367fb3b836,0x9b66f86de1beeccf,0x65f69d4df76beea6,0x6bee1b6caf6d93ed,0xd8fdb647b46633b6,0xc7f6a6c676db6cd7,0xedb4db61b6db61b4,0xdb4d198a0bd4583d,0x41005adce585028,0x8826222444488890,0x12c004b91c93,0x49369cf46786124d,0x249fe1668f6026a0,0x2502c02e24d02c50,0x5ebcacb0b81686a0,0xf60907b048058240,0x2c00001357001363,0x725c6e49a8ba2fc3,0x926924f73deb62f,0xd49d49b13eb607d4,0x268b24164d67f5a9,0xfd49c93d921309cd,0x3c2649361fb0bb8f,0xdc5f4dfa2bc309a6,0x947c9de2c1fcd81d,0x571c162b6e82058a,0xcba05f3cd57c4e41,0x75ffafb8a85e4720,0x2004415ef06bce,0x2b2f2bbe01004d1c,0xe2770f9a6d35e9,0x9f5d7ae7c309a694,0x5c9ce0168f601500,0x2a25aaae382d2495,0x63d0000000100800,0x80006b7ee177079a,0x6834c706104d049b,0xe304c56dd2260422,0x55574891302e24d6,0x180a878801893000,0x82082091262499f8,0x8002e0734da5fd13,0xc1841ad7826824d7]:=by decide +kernel
theorem a13:Q 208 [0x884422d8a4041,0x2a8a442655652aaa,0xa8121904895788c8,0x5bbc0136f0010f,0x3e83797c309a6c3,0x9a6979c2ce11442,0x4605021807411451,0x47108a22a1511280,0x4220e22004414838,0x880100002dce0000,0x3af2734d7702e69b,0xc269a5df0af8959,0x8908b61052a244b,0x7f712d32ca250290,0x252e01148005b7c0,0xa430c004378f9a6c,0x309a690f01e69a5d,0x70abaa15c03a410c,0xafdf285402000040,0x1000b6b80010030,0xc000155e2e69aac2,0x69aac269aa973d5b,0xffca2994532a225b,0xfb8945fbc2a8b273,0x5550595555555595,0x4105555555955555,0x5559555947aaaaa4,0x355555e1ea5734d3,0x4d86186134d2e385,0x1c228848c0829020,0x8a28a27308a22a15,0x108804220e220044,0x14838880100002d9,0xe00003af0734d761,0x34d86134d2df84dc,0x5092436145442201,0x20008005b1c0,0x8000073bff1b8d,0xc6ab0e3716df5f9c,0x229100a822822822,0x8922a25925100000,0x10000097df8,0xef724d04d90c3616,0xbc00adefd0405447,0x2022922044826104,0x100000000057778a,0x68a68b6af14d5611,0x4d14b2e0f69107b5,0xa80103da56f6e910,0x7b5aaa85545b9fa1,0x489578241ec12c5b,0xbc120f6212009b38,0x1177d7773bb7d17,0x6a734d86134d4596,0x3d555081005aa00e,0x790a8598e4000004,0x40000205f3c000,0x57678a68b6bf1,0x6f8e29aac229a296,0x1c5eff9bdb857678,0x2eae8281408f28de,0xbce639b838a85e47,0x20117a7052620044,0x179f06f2e2004000,0xbc780000ed77639,0xa6de1eefe69b0c26,0x9a5a72bf807b0200,0xb9b85554445416,0xdddc542aa150001,0x220041bb789002,0x80075fbadcd36d,0xb4f9a6c309a6da57,0x700b47b10149a801,0x5002a09126a25aab,0xb382d24922500000,0x10080080006ebe,0xeaf7539a68369706,0x104d04adea856eae,0x82006945bfd05402,0x94b8100040005b,0x7c08002000000002,0x40aba7cd355b479,0xa6ab0ab74f34d54a,0xce28410030a050a8,0x5980001000400008,0x200000ce97c6eb,0x43e355871ba1c55f]:=by decide +kernel
theorem a14:Q 224 [0x18,0x1200448015199,0x8931991a0d000400,0x6000020800827300,0x102000ae1cd36184,0x13413413410dfa28,0xa8d1924922289249,0x28c4410410602939,0x249206eb7f34d34d,0x86134df436e85451,0x5965a2c9115144e6,0xa6454c4a98953129,0x1db0a85492489492,0x4a40be26c934d364,0x30d81af5b0c32151,0x384172230b85c8e5,0x2e4723b6db33b281,0x3a351a69aa1587f4,0x6a0d3e048a105022,0x8208558944e454cb,0x255415142a149489,0x49448a8b54a2dbe1,0xa69b0c31370d819f,0x800822424964912,0x9100000904844951,0x8000243200241330,0xef203e69b0c30d86,0x2f868c4841041015,0x2586440000820066,0x200020800824c640,0x5e1a69a0c30d8627,0x86845228a8c02a08,0xa08a08a2452212cb,0x2880000009000009,0x261be403c934,0xd36430d861f45151,0xa324924451249251,0x80b04104180a4e49,0x24803ad7cd34d361,0x84d37d30ba151450,0x3965968911514715,0x322a6254c4a98948,0xed8542a49244a492,0x51fff30ce49a69b2,0x186c307ad86c2542,0xa27082e446170b91,0x404b95ccedb6c43d,0x93fdd611d1a69aa1,0x585f46a3038a2a22,0x8a8a28e170b91470,0xb85c8e17122e4454,0x74b91dc82f6db605,0x92fef2707e49a69b,0xc249a4e15f0a550,0x828114104aac4a27,0x2281cb2559515459,0x39a552a134994826,0xa24545aa4fe75a79,0xa69a6c30a0f09e69,0xad32ff924b2dd770,0x8eec2660fc986929,0xb75d8ecf4986bf49,0x26135a0d071d8fb6,0xdea6925388369b4f,0x535070c92186c34d,0x682406c300400200,0x10000060bc08002,0x43cfc1a8d1083,0x41a0bee306e01ec0,0x104000182f015132,0x292c3004020a4c00,0x4000804022080100,0x20079ba97cd34d3,0x6dc13c309a6da5ef]:=by decide +kernel
theorem a15:Q 240 [0x124e3ddd041,0x924c77eede4871ce,0xebb2426130d90db6,0xc765b567b4d74a70,0x104104d06192430d,0x86e37d0a8a2b45a2,0xca6488a8a38a0722,0xa6254c4a98948ed8,0x542a49244a492521,0x3f0d24d34d90c360,0x8bd4b2ca0548a245,0x111951184a0222a3,0x2a32cb2dfdc54654,0x65b7fcb2b7165459,0xdaa1b84b9a69a69,0xa6c3086f1ae69a63,0xf113a160a28a88a9,0xc11151144445440,0xc88a88a8dfbc5e45,0x58aa8ab30daa28a,0x2acf423f1b8dc6c3,0xe3718df633f0a45,0x8281141042ac8a2,0x72281cb255965022,0xa2c9cf0a8509a492,0x8915104d2a1aedcd,0x34d36184d34d35a6,0x21f0828220824912,0x9159200121125460,0x480002422091a8,0x1318f210e69b0c30,0xd86c10ba08644a4b,0x2244a854c89562bd,0x2414499492290410,0x83f834d3442317e0,0xd0681078c4841041,0x152256180100331,0x8000209311040,0x241de1a69a0c30d8,0x6c103845228a8c02,0x910ca822444488a8,0xa442c4ac2e140011,0x480000000580000,0x4e2dc98379269a6c,0x30926921ffc09142,0x8908a08217124a9,0x964aa150a4a49225,0x22895aa5174f0d34,0xd86186c3607dd145,0x468a38af44944945,0x144964949a24b2cb,0x24a24acfa64b2130,0x9924c19d73e69a69,0xb0c269adb0f7a151,0x4565a2cb2445451c,0x54c8a9895312a625,0x23b6150a92491292,0x49482fcc539269a6,0xc861b03cfb128545,0x659658958958948a,0x245270a854894922,0x522524a415e4269a,0x69b313f0d81df410,0xcb11f28cb227252a,0x1533280a24a74e02,0x8924885124524008,0x27834d3442312e0d,0x680eb8c48410410,0x1525860001003310,0x200208000209208f,0xd34d06186c36073,0xc544545151a20a33,0x41662459a0b05445,0x45147623c5c48b89,0x17228e245c2a3854,0x74b9111ee417b4e7,0xf6d8164e21c981f9,0x269a6c30926921c7]:=by decide +kernel
theorem a16:Q 256 [0x28a82a1,0x146111088440b9b,0x800100019df00675,0xc08066bc00003a25,0xf8dc6e355871b8db,0xfb28e0508219222a,0x19228289244a0a20,0x828339e224f8d068,0x841a0dae327e3121,0x412260152586440,0xb97cac3880189,0x30001040041224e4,0x3fe671cd341861b0,0xd9f32de8a2a34649,0x2425145924946220,0x820830149c924911,0xf87b9af37e69b0c2,0x69be9b1c5082400a,0x5e42a01000005f3,0xc000017270200000,0x743bf1bb36f8d561,0xc6e35fecb3807b19,0xaf10022000000155,0x11aaab3150aa8540,0x2010080440080402,0x10088010000222f,0xe734db734e69b0c,0x269b69adc6242082,0x44c02a4b0c0b1302,0xe24c0000b93caef8,0x820020912721b,0xf0dccfe65c1861b0,0xd5f32be0b05e63ef,0x4f24924d56649248,0x2e02c10410602939,0x249221f0d734dcc3,0xe5fe184d37d3538c,0x4841048980549618,0x162605c498000171,0xf957f10031260002,0x804867c34d34186,0x1b0d3f32ae0b05e5,0xdc19249202b32492,0x4170160820830149,0xc92491078639a69a,0x6c309a6fa6974a60,0x2410134600208,0x9111332de2026881,0x5186b8bcabb89b2c,0xf32be8d64d448000,0x40201008020932a,0xe24844124249394f,0xca3e4fc192498ffd,0xd7c3726e4bc67c90,0x984e15e1b92f3643,0x837bffcbf3cba3dc,0x3eb4f56fc939b91f,0x3494dc0410413418,0x6490e45e186c8721,0xf91c8ac82c91c91c,0x8a09e4513915b0b8,0x5c89292496a92491,0x3907271ee4c2dcd3,0x6184934933ba1515,0x9159642a2b2cb247,0x6c2a149492489492,0x48998ef90af24d34,0xd90c3663fc608208,0xa92c30d00000804,0x24ddbc34d,0x341861b0d0f375e0,0x9048740201104100,0x2400801222642054,0x9619128900002004,0x20002080082090d]:=by decide +kernel
theorem a17:Q 272 [0x45151832132480,0xa2c924a311041041,0x80a4e49248f3c6fc,0xd7a7f34d86134df4,0x64e3321226041095,0x2244c8cc56180a40,0x201008209311040,0x18db9a690f4ee0c,0x20e93c134118fa28,0xa8d192492228b24b,0x28c6410410602939,0x24923bf1af34d35e,0x9be184d37d18b8cc,0x8412260425592244,0xcccc46000a4400cc,0x4080400082080c69,0xcd34d341341841d2,0x38230fa447a67064,0x92480b2cb2893086,0x820830149c92491,0xd78cf9a69a69a6c3,0xfa3074906a81200,0x6d8406c08015a,0x5f074ae1040d44d1,0x2a4300aa430749e,0x150a82a9ac9a9900,0x100100826804020e,0x91c020100020c201,0x80427a3fd1b90d,0x860ccffcec180c06,0x19590f1af8bf989f,0xc4be1fc1c2fe8bcd,0xd139b212190f01e4,0x3218374fad7accdd,0xf9a1319820cedc1,0x657e09ba1704106,0x1d07c209a0c209b9,0x108ac910b2c91c8a,0x272289c8ad91470b,0x85492491692493ba,0x77617632e69b0c2,0x69b5317784484484,0x4844815118618000,0x9000009000240240,0x243231e69a69b33,0xff0d82e714541658,0x5156c892b2550a89,0x15125468525244a6,0x5249128999f7917f,0x34d86186c860b7c6,0x2420948101525860,0x10230e60400410,0x412459e26cd34,0x1861b2182d745151,0xa28c261309451249,0x25188b2c928c59f4,0xe49248bbc57cd69b,0x34d86134d6d8b3c6,0x242094810152584c,0x8c398c0000400410,0x412455e1b0c20,0xc30d90c163a28a8d,0x1924933911449249,0x46220820830149c9,0x24916f8a79a6c30c,0x309a6fa2bf151151,0x451c3222e1514454,0x7322a389151451cc,0x8b9127122e5722ce,0x5417b33b6c0b273d,0xe49a4c51cd361849,0x3491538a2a0b2c88,0xa2acb1391252a854,0x2dcfc9acfa2453d9,0x398f492413413491,0x289272ef33cf226e,0x69b0c30d86e7994f]:=by decide +kernel
theorem a18:R 288 14 (p [0x614aa104,0x5408a08255624944,0xe459c503964ab2a2,0xa8b2734aa5426932,0x904d448a88269499,0xe49e69a69b0c283d,0x839a6b4c6fe49acd,0x64b2dd7755eec261,0x249a6b74d6e9ae63,0x1dd35cd5926b9877,0x24d64c26b41a0e3b,0x1f7637d4d74a7107,0x397973ea6a0e1924,0x30d90c3424892194,0x1049229948ac9014,0x824234a8c002c5e0,0x5204b7c121101307,0xb0087ae792fc8fcd,0x3618487aff34d387,0x8dbc20024892124b,0x248a252200001ec9,0xb138241ec9d7b800,0x9809800904cd6f,0xc91b9a6c30c361c1,0xe6bbdd35bacb21eb,0x9dd65cd592cb9adf,0x2596ebbaa7761309,0x24d659a1321c7622,0xec3fa9ae9ce10e71,0xf2d7d4d21c324861,0xb21869ad97a9fd03,0xe7df3df9e7c83eb5,0xcdd67eaf03fab35c,0x4efaf617899af573,0xc79c3cb3e27ac789,0xc9fe27ab89eafd14,0x5460a30992405164,0x925188820820c06e,0xef2492489e41e69a,0x69b0c269a6ff1afd,0x34dee980c99d333b,0xf1964166768b20b2,0x820820820820837,0x6f04190fc81cd34d,0x34d36184dee35700,0xf6335e2010000675,0xc0055442ab3150aa,0x8540201052620044,0x80008010002009,0xbc7fcd36dd5b9a6,0xc309a6da6ef75d65,0xba6b15824304860e,0x73c174d15baea0dd,0x41bbabba9aec36da,0xe3b5d35db6dd7dd1,0x99aedb6db6d36d86,0xdb6d86d36d86d344,0xa8544ac36c2eca54,0x2e4722464565a503,0x23b6d808f05aaf51,0xf7469a6a8568fd1a,0x868eaca822b2caab,0x914566564ab28955,0x16546954a84d2652,0x9a25328e99d04d0,0x4d2d53ea7d071ef3,0x4d86141e8dcd35a6,0x33f586184a8544ac,0x30950a89c22c34b9,0x1c8edb6cceca39eb,0x52e8d34d50ad2fa3,0x50cdc664244c0821,0x2a44ac3014880198,0x8004020104126220,0x80031c7d47ea1cd3,0x41841d2b8268232f])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d2 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18))))))
end Cp10u2d2
namespace Cp10u2d1
def R:=j7 B p10u2d1 p10u2d2 302 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u2d1 i n:=d1 Cp10u2d2.safe ok
theorem a0:Q 0 [0xcb2dfecb7b838b2,0xe2cb7782c82dce0,0xaaca7494d955b6fa,0xae955aaed55b3eb2,0x33b7db53dd9198cd,0x966db593d966d547,0xb6db4e9ca9cd3618,0x4d36184d3459c17c,0x92646c82c83019e8,0x38c05901ca613066,0x494e12cb2c8cc672,0xd6dc667acfb6db24,0xf636ce7ca7cd34d3,0x6184d34d37960ae8,0xa27345b5c1c51071,0x641641c5b3c144a6,0x894d144a60344065,0x345d45919b23377d,0xb52fd9659198cddb,0x591d966db5db4e5c,0xa5cd34d34d36184d,0x3457c13c92596e82,0xc9249ec6c775d92,0x13099e9253b6d8ed,0xbefb010419e83ec9,0x3d9e9c79479a69a6,0xc309a6d6c55cd35a,0xfd66d6ed5ed4e09c,0xed69f05a5da3c168,0x7059fd9dc1a594e9,0x653b6274b66f6676,0x9bee976d2ed65fb5,0x3ded6dda97f6b2bd,0xac9f6b6ed647b7df,0x6db6d53fb6db4e1c,0xa1cd358fd8dcd361,0x84d3453c51d8bd89,0xd87d85d83d81d7fd,0x7dd7bd79d77d75e2,0x6b9eb8edb6ddcfdb,0x9adfadbb6d6bfdf7,0xd537f7df4dfc9fcd,0x3569d67e184d344f,0xc4dc92646c820c92,0x2cbcc64640724267,0xa494e12cb3199eb2,0x3396fa0fbe820c93,0xd9e9b39339a69a6c,0x309a6c30d6c0bd96,0x563d90415879882a,0xff0198831955aaca,0x7c357785355c55ab,0x7aac155b2336466c,0xb2cb20dbe83e83e8,0x3efa0fa08209af92,0xf9a69a69a6c309a6,0xd6c09c26aceabf68,0x20c0603015578a9f,0x6a0d071068306a60,0xfa8329db6aa3db68,0x36a9ffaa6e0fb694,0xfd52f041f41f7d04,0x107d07d35725734d,0x34d86134dad88fd6,0xd49c26a3ea2f6820,0xa87cc4150780c065,0xa9fed329c29b4e34,0xea60d4ed19da9ef6,0xdb6da0dbe83e83e8,0x2083efa08269e49e,0x69a69b0c30c269b5,0xb11724965ba08324,0x92277c4e775d9213,0x99e9253b6d8ecb7,0xd9eba53f537e0208,0x33d07d9efa66e46e,0x69a69b0c269b5b10,0xf8612494d7b41064,0x4cf8739131e4b5f7,0x246d92538db26136,0xdb0676a5fcb65be8,0x3e83ec041067be99,0x79179a69a6c309a6,0x9a6d6c41d2dd2bd2,0x9d27d25d23d21d1f,0xd1dd1bd19d17d15d,0x13d11d0fd0dd0bd0,0x9d07d05d03d01cff,0xcfdcfbcf9cf7cf5c,0xf3cf1cd3bf34ede1,0x3af3a739f39738f3,0x8737f37734dbd366,0xce6be6ae69e68e69,0x9fc266e65e64f098,0xf9a62f09879a60e5,0xfe5ee5de5ce5be5a,0xe59e58e57e56e55e,0x54e53e52e51e50e4,0xfe4ee4de4ce4be4a,0xe49e48e47e46e45e,0x44e43e42e41e40e3,0xfe3ee3de3ce3be3a,0xe39e38e37e36e35e,0x34e33e68cbc33ee3,0x1e30fcbe5faeb62f,0xfeb177e59bcb845b,0xc59f962bf5b15714,0xf14713f13712f344,0x9cdf5a6eb75bad88,0xfd6c45eb66d6e1ad,0x887d6c41eb70d6cd,0xff0f70ef0e70df0,0xd70cf0c70bf0b70a,0xf0a709f09708f087,0x7f07706f06705f0,0x5704f04703f03702,0xf02701f01700f007]:=by decide +kernel
theorem a1:Q 16 [0x1129a27304673104,0x673107d87345151a,0x38e34ca643bc4516,0x51651751041c4107,0x1041697041041041,0x35c93a3ba379a69a,0x6c309a68f386fb32,0x3f22ecd322fce60c,0x632fdef9f1e7c17,0xc790f29c83c7fbcb,0xbb382e5ecb2dde0f,0xac8ce3de3bd96416,0x8f60704157f04150,0x70565c18e7f637c1,0x55707d04146745f3,0x4d34d8618d78cf34,0xd1df0d744a731046,0x7319ecc67b314518,0xc74648bf39c90945,0x164965188820820c,0x57fe49248614574,0x4f34d34d86134d1d,0x70cf2498b7669064,0xc4572320392131e3,0xc929c57c53c25966,0x333d646713f12f1a,0x1d7de03165c1f410,0x6489df3d44743f34,0xd34d86134d8611cf,0xc744a689cc119cc,0x67b319ec39a28c47,0x8324988ae4051249,0x25188820820e3015,0xef9319244c734d43,0x742f34d34d86134d,0x1c70bf24988787f8,0x770649205e03c96f,0xcf242612e4f1d3c9,0x29c37c33b87b73c6,0xcf8cfeceebcebbf3,0xd85f85784f847808,0x2082aae0fb244ef9,0xec1fc1ba13a0f9a6,0x9a6c309a68df8dbc,0x17c13a25344e608c,0xe1ce7b319ec39a28,0xc0f832132481780f,0x512492518882082,0xc0575e49248077f,0xf41740f34d34d861,0x34d1af1a745139a2,0x8a3ea27365164125,0x82894c660344068b,0xa8b2cb28bb6c4d9f,0x5919b2334466efb6,0xdcd966db5db501cc,0x1cd34d34d36184d3,0x67dc29d17f744e68,0xa27344a68bf7a203,0x45f9d101befa2530,0x1b6d129bbea25344,0xa63301a203e1a2ea,0x20355b6f80d129bb,0x4b66f01aad069fee,0xbecffcbfcd34d34d,0x36184d3463c27c92,0x5f5c06cbe7b31f1c,0x97bf84c240603559,0x4ca71dfc98496d57,0x3d0194deddebe00e,0x333ae3c55a0da73d,0x194e7a4b89c87ee,0x5ee69a69b0c269a6,0x9a30e12e4bd3938a,0x289cd1463cf93098,0x4a23324a73d24a73,0xd24a68a2ab2994c0,0x68c469a694634db7,0x24921f7977c309a6,0x9a6c309a6f2c23c9,0x26460365e5d984c7,0x8f25e1e120301f0e,0x3bf80c929b6e12db,0x2daae00ca7066032,0x9b6ddde3edb7156a,0xdf3d55fa8369c8db,0x9ec6d9f39739a69a,0x6c309a69a6f2c21d,0x176f44e68a273451,0x76744944945119a2,0x5325d7d12993ea25,0x345125124a6db251,0x1aac9449a5dcc95,0x5a0ea64927be5be6,0x9a69a69b0c269beb,0x7f24975775d0649,0x2474f8e8eebb2424,0x929fb6db1d96fb3d,0x74a7eb9fc041067a,0xfb24f67a7ae5ae6,0x9a69b0c269b5b17f,0x34d45cdd139a289c,0xd145cbd125125c9d,0x14466894d56e3e89,0x4c96da2534512512,0x5b689253f406ab25,0x1269773255753a99,0x249e7967fadc5cd3,0x4d36184d37d62eec,0xb32364164167d071,0x64170f0590196e96,0x7d0194cb603b406c,0x8cc66cb36dacaecb,0x36dacfac8cedf6d7,0x7b6d3af2af34d34,0xd86134d34d16f067]:=by decide +kernel
theorem a2:R 32 4 (p [0x11399cd14,0x5944944945144944,0x9449451f512992f8,0xe8b6c978f44a64ba,0x7a2db65925125afd,0x8bc96426132494b7,0x4af34d34d34d8613,0x4d2070ff446689cd,0x996f47125b689cc9,0xf5139a27339a28c8,0xfa24a24a289cd139,0x92fae89cc991a273,0x25d5d139b2c92892,0xb362725956751f24,0x935cb3a53a4b9a69,0xa6c309a68ff87b9c,0xd472bea391a8e55d,0x467351c8bc63c5bc,0x47c43c0fc8dbfe46,0x7365b5bb0fc8d63d,0x57d45d969af29f28,0xe93e91e69b0c269a,0x3ee1de8a273471c5,0x9459061fc145129a,0x3ea25319c9f80d10,0x1a2ea2cb2ca2edad,0x3ecfac8cd9f51198,0xce4dddf6d92f659b,0x6d76d48747f34d34,0xd34d86134d1ef0e7])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d1 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u2d1
namespace Cp10u2d0
def R:=j7 B p10u2d0 p10u2d1 36 7
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):g6 p10u2d0 i n:=d1 Cp10u2d1.safe ok
theorem a0:R 0 1 (p [0x47d174,0x3d073fcf73bce737,0xcd733cc72fcb72bc,0xa727c9723c871fc7,0x71bc6717c5713c47,0xfc370bc2707c173,0x4d34d86134d03c07])=true:=by decide +kernel
theorem safe:∀ i t,p10u2d0 i=some t->¬b9 full b4 t:=by
 apply d0
 exact (s a0)
end Cp10u2d0
theorem close10u2:¬b9 full b4 (b7.p6 10 2):=Cp10u2d0.safe 0 _ (by decide +kernel)
end r2
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13:Circuit:=⟨[⟨.and,[2,5]⟩,⟨.and,[0,6]⟩,⟨.or,[0,3]⟩,⟨.or,[4,8]⟩,⟨.and,[1,4]⟩,⟨.or,[1,2]⟩,⟨.or,[8,11]⟩,⟨.or,[5,10]⟩,⟨.not,[9]⟩,⟨.not,[7]⟩,⟨.and,[13,15]⟩,⟨.or,[14,16]⟩,⟨.and,[12,17]⟩],18⟩
theorem upper13:HasCircuitSize 6 (fun x:Fin 6->Bool=>(6872034942181441620 : ℕ).testBit (tableIndex x)) 13 :=
 ⟨witness13,by simp [witness13,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_127556__k13
open PEqualNP.Outside.V_meta_127556__k13 in
theorem PEqualNP.Outside.V_meta_127556__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872034942181441620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872034942181441620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := jr.b7.kg ok
  by_contra! short
  by_cases h8 : b ≤ 8
  · apply r2.close8u4
    exact ⟨b,u,by change b ≤ 8; omega,by change u ≤ 4; omega,run⟩
  ·
    by_cases h9 : b ≤ 9
    · apply r2.close9u3
      exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
    ·
      apply r2.close10u2
      exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩

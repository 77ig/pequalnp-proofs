import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127685__k14
namespace jm
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def b5 (d:Nat) (conj:Bool) (a b:Nat):Nat :=
 if conj then (a&&&b)&&&d else (a|||b)&&&d
def b6 (d a:Nat):Nat:=d^^^(d&&&a)
def g6 (d a:Nat):Prop:=a&&&d=a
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
theorem Read.valid {d v:Nat} {bank:List Nat} (r:Read d bank v) (all:∀ x∈bank,g6 d x):g6 d v:=by
 cases r with
 | zero=>simp [g6]
 | full=>simp [g6]
 | mem hv=>exact all _ hv
theorem gg (d a b:Nat) (conj:Bool):g6 d (b5 d conj a b):=by
 cases conj <;> simp [g6,b5,Nat.and_assoc,Nat.and_self]
theorem gr (d a:Nat):g6 d (b6 d a):=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [g6,b6,Nat.testBit_and,Nat.testBit_xor]
 cases d.testBit i <;> cases a.testBit i <;> decide
theorem cb {d a:Nat} (nc:c6 d (b6 d a)):c6 d a:=by
 constructor
 · intro e
   apply nc.2;simp [e,b6]
 · intro e
   apply nc.1;simp [e,b6]
theorem gl (d a:Nat):(d|||a)&&&d=d:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or]
 cases d.testBit i <;> simp
theorem cp {d a b:Nat} (cmp:Bool) (ha:g6 d a) (hb:g6 d b):c6 d (b5 d cmp a b)->a=0\/a=d\/b=0\/b=d\/a=b->b5 d cmp a b=a\/b5 d cmp a b=b:=by
 unfold g6 at ha hb;intro nc h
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
theorem Step.valid {d z:Nat} {bank:List Nat} (h:Step d bank z) (all:∀ x∈bank,g6 d x):g6 d z:=by
 cases h with
 | existing a=>exact a.valid all
 | unary a=>exact gr _ _
 | binary conj a b=>exact gg _ _ _ _
theorem gk {S:Finset Nat} {a z:Nat} (hz:z∈S) (ha:a≠z):b3 ((S.erase z).erase a) (decide (a∈S)) a=S.erase z:=by
 ext x
 by_cases i:a∈S
 · by_cases e:x=a
   · subst x
     simp [b3,i,ha]
   · simp [b3,i,e]
 · have no:a∉S.erase z:=fun hm=>i (Finset.mem_of_mem_erase hm)
   simp [b3,i,Finset.erase_eq_of_notMem no]
theorem pull {d b4 z s:Nat} {bank:List Nat} {S:Finset Nat} (all:∀ a∈bank,g6 d a) (h:Step d bank z) (contains:∀ x∈S,x∈z :: bank) (nz:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=s+1/\(∀ x∈R,x∈bank)/\(∀ x∈R,c6 d x)/\Run d b4 q R:=by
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
    rename_i a;have nna:=cb useful;have ma:=r.old nna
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
      rw [show b3 R (decide (a∈S)) a=S.erase (b6 d a) from gk active az,
       Finset.insert_erase active]
      exact run
   | binary cmp ra rb =>
    rename_i a b;have va:=ra.valid all;have vb:=rb.valid all
    have clean:¬ (a=0\/a=d\/b=0\/b=d\/a=b):=by
     intro hs
     rcases cp cmp va vb useful hs with eq | eq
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
      rw [restoreB,gk active an,Finset.insert_erase active];exact run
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
inductive f5 (d:Nat) (h7:List Nat):Nat->List Nat->Prop
 | raw:f5 d h7 0 h7
 | step {p:Nat} {bank:List Nat} {z:Nat} :
  f5 d h7 p bank->Step d bank z->f5 d h7 (p+1) (z :: bank)
theorem f5.valid {d p:Nat} {h7 bank:List Nat} (h:f5 d h7 p bank) (raw:∀ z∈h7,g6 d z):∀ x∈bank,g6 d x:=by
 induction h with
 | raw=>exact raw
 | step _ new ih =>
  intro z hz
  rcases List.mem_cons.mp hz with rfl | inBank
  · exact new.valid ih
  · exact ih _ inBank
theorem f5.reduce {d p s b4:Nat} {h7 bank:List Nat} {S:Finset Nat} (h:f5 d h7 p bank) (raw:∀ z∈h7,g6 d z) (active:∀ x∈S,x∈bank) (nontrivial:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=p+s/\(∀ x∈R,x∈h7)/\Run d b4 q R:=by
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
theorem h8 (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (i:Nat):Read d bank (w.getD i 0):=by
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
  · simpa [d6,op,h] using Step.existing (h8 d inBank i)
  · simpa [d6,op,h] using Step.binary true (h8 d inBank i) (h8 d inBank j)
 case or =>
  rcases h:g.inputs with _ | ⟨i,_ | ⟨j,js⟩⟩
  · simpa [d6,op,h] using (Step.existing Read.zero:Step d bank 0)
  · simpa [d6,op,h] using Step.existing (h8 d inBank i)
  · simpa [d6,op,h] using Step.binary false (h8 d inBank i) (h8 d inBank j)
 case not =>
  simpa [d6,op] using Step.unary (h8 d inBank (g.inputs.headD w.length))
 all_goals simpa [d6,op] using (Step.existing Read.zero:Step d bank 0)
def l5 (d:Nat) (gs:List Gate) (w:List Nat):List Nat :=
 gs.foldl (fun l g=>l++[d6 d l g]) w
theorem w8 (d:Nat) (raw:List Nat) (gs:List Gate):∀ {p:Nat} {w bank:List Nat},f5 d raw p bank->(∀ x∈w,x∈bank)->∃ finished,f5 d raw (p+gs.length) finished/\(∀ x∈l5 d gs w,x∈finished):=by
 induction gs with
 | nil=>intro p w bank prev supply; exact ⟨bank,by simpa using prev,supply⟩
 | cons g gs ih =>
  intro p w bank prev supply;let out:=d6 d w g;have step:f5 d raw (p+1) (out :: bank) := .step prev (cn d supply g)
  have kept:∀ x∈w++[out],x∈out :: bank:=by
   intro x hx
   rcases List.mem_append.mp hx with hm | h
   · exact List.mem_cons_of_mem _ (supply _ hm)
   · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
  obtain ⟨fin,ready,values⟩:=ih step kept;refine ⟨fin,?_,values⟩
  rw [show p+(g :: gs).length=p+1 + gs.length from by simp; omega]
  exact ready
theorem p4 (w:Option Nat) (k:Nat):(w.getD 0).testBit k=(w.map (·.testBit k)).getD false:=by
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
theorem y8 {C:Circuit} (fan:FanInTwo C) {d out k:Nat} {raw:List Nat} {q4:Fin k->List Bool} (domain:∀ i,d.testBit i=true↔i < k) (rawValid:∀ v∈raw,g6 d v) (rawBits:∀ i,raw.map (·.testBit i.val)=q4 i) (b4:∀ i,C.eval (q4 i)=out.testBit i.val) (masked:g6 d out) (nontrivial:c6 d out):∃ p S,p<=C.size/\(∀ x∈S,x∈raw)/\Run d out p S:=by
 obtain ⟨bank,arrived,supplies⟩:=w8 d raw C.gates f5.raw (fun _ h=>h)
 let root:=(l5 d C.gates raw).getD C.output 0
 have target_eq:root=out:=by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases hi:i < k
  · have step:=bw d C.gates raw i ((domain i).mpr hi) fan
    have output:=congrArg (fun ws:List Bool=>ws.getD C.output false) step
    rw [rawBits ⟨i,hi⟩] at output
    have bits:((l5 d C.gates raw).map (·.testBit i)).getD C.output false=root.testBit i:=by
     simp [root,p4]
    rw [bits] at output;exact output.trans (b4 ⟨i,hi⟩)
  · have off:d.testBit i=false:=by
     cases e:d.testBit i
     · rfl
     · exact (hi ((domain i).mp e)).elim
    have root_masked:g6 d root:=by
     by_cases rvalid:C.output < (l5 d C.gates raw).length
     · apply arrived.valid rawValid
       apply supplies;dsimp [root];rw [List.getD_eq_getElem _ _ rvalid];exact List.getElem_mem _
     · have zero:root=0:=List.getD_eq_default _ _ (by omega)
       simp [g6,zero]
    have both (a:Nat) (m:g6 d a):a.testBit i=false:=by
     have h:=congrArg (fun a=>a.testBit i) m
     simpa [Nat.testBit_and,off] using h.symm
    exact (both _ root_masked).trans (both _ masked).symm
 have root_member:root∈bank:=by
  by_cases rvalid:C.output < (l5 d C.gates raw).length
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
def j7 (d out:Nat) (src:Finset Nat) (i j:Nat):Prop :=
 i≠j/\∃ x y,f7 d out src i x/\f7 d out src j x /\
  f7 d out src i y/\f7 d out src j y /\
  (i.testBit x≠i.testBit y\/j.testBit x≠j.testBit y)
def l9 (rel:Nat->Nat->Prop) (src:Finset Nat) (k:Nat):Prop :=
 ∃ c:Nat->Nat,(∀ t∈src,c t < k)/\∀ i∈src,∀ j∈src,rel i j->c i≠c j
theorem j2 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {S k} (h:l9 R S k) (a:Nat):l9 R (insert a S) (k+1):=by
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
theorem m0 {R Q:Nat->Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (h:l9 Q B k):l9 R A k:=by
 obtain ⟨c,lt,diff⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
theorem jx {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ;apply sep;apply run.agree r q (dr.trans dq.symm);intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
def bop (c a b:Bool):=if c then a&&b else a||b
theorem d1 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
theorem f1 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v3 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem r7 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j6 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t3 (a:Nat) (tail:Finset Nat):=insert a tail
def x3 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def h5 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q2 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem j1 {d a b c ka kb tail v}:v∈q2 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q2,Finset.mem_insert,j6,or_assoc]
theorem j9 {d a keep tail v}:v∈x3 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x3,Finset.mem_insert,j6]
theorem r3 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j7 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j7 d out S i j):j7 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l4 (d a i:Nat):=if i=a then b6 d a else i
theorem n3 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t3 a tail) i row):f7 d out (x3 d a keep tail) (l4 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j9.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l4,hit])).elim
   · have base:=same a (by simp [t3]) (Ne.symm hit)
     simp [f1 dr,f1 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l4,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x4 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t3 a tail) (pal:l9 (j7 d out (x3 d a keep tail)) (x3 d a keep tail) k):l9 (j7 d out (t3 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j6.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t3 a tail:=by
  rcases j6.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m0 (l4 d a) _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l4,hit,x3]
   · have it:i∈tail:=(j6.mp hi).resolve_right (fun h=>hit h.2)
     exact j9.mpr (by simp [l4,hit,it])
 · intro i hi j hj edge
   apply r3 (K:=K) (l4 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l4,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l4,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l4,ua,va] using ne
   · intro u hu p sp
     exact n3 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l4,f1 sp.1,f1 sq.1] using diff
     · simpa [l4,hit] using diff
def j0 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r6 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k8 {a b ka kb tail i}:i∈r6 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r6,j6,or_assoc]
theorem g0 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q2 d a b c ka kb tail)) (h:f7 d out (h5 a b tail) i row):f7 d out (q2 d a b c ka kb tail) (j0 d a b c i) row/\(j0 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q2 d a b c ka kb tail,z≠j0 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases j1.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [j0,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [h5]) ai
      have eb:=same b (by simp [h5]) bi
      simp [d1 c dr,d1 c dq,ea,eb]
  · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
    intro eq;subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [j0,inside])
  · subst z
    apply same b (by simp [h5])
    intro bi;have drop:=goneB bi.symm;simp [keep] at drop
  · subst z
    apply same a (by simp [h5])
    intro ai;have drop:=goneA ai.symm;simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jx c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [h5]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [j0,d1 c dr,d1 c dq,←eb] using change
   have fact:=v3 c _ _ _ g
   exact ⟨by simpa [j0,d1 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [h5]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [j0,d1 c dr,d1 c dq,←ea] using change
     have fact:=r7 c _ _ _ g
     exact ⟨by simpa [j0,d1 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [j0,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem v7 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉h5 a b tail) (c9:Run d out s (q2 d a b c ka kb tail)) (pal:l9 (j7 d out (q2 d a b c ka kb tail)) (q2 d a b c ka kb tail) k):l9 (j7 d out (h5 a b tail)) (r6 a b ka kb tail) k:=by
 let K:=r6 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈h5 a b tail:=by
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [h5,eb]
  · simp [h5,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases k8.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
  · exact (bn ti).elim
  · exact dropped
  · exact (ab ea.symm).elim
 have other (v w:Nat) (hv:v∈K) (ne:v≠w) (vi:v=a\/v=b)
  (wi:w=a\/w=b) {r} (sv:f7 d out (h5 a b tail) v r):w.testBit r=c:=by
  have tr:=g0 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m0 (j0 d a b c) _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [j0,inside,q2]
   · have ti:i∈tail:=by
      rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact j1.mpr (by simp [j0,inside,ti])
 · intro i hi j hj edge
   apply r3 (K:=K) (j0 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm;have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [j0,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [j0,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [j0,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (g0 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(g0 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1;have eq:=(g0 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1;simpa [ep,eq] using neq
inductive l3 (d out:Nat):Nat->Finset Nat->Prop
 | done:l3 d out 0 {out}
 | unary {b tail} (a:Nat) (keep:Bool) (an:a∉tail)
  (fresh:b6 d a∉insert a tail) (useful:c6 d (b6 d a))
  (c9:l3 d out b (insert (b6 d a) (b3 tail keep a))) :
  l3 d out b (insert a tail)
 | binary {n tail} (a b:Nat) (c ka kb:Bool) (ab:a≠b) (an:a∉tail) (bn:b∉tail)
  (fresh:b5 d c a b∉insert a (insert b tail)) (useful:c6 d (b5 d c a b))
  (c9:l3 d out n (insert (b5 d c a b) (b3 (b3 tail kb b) ka a))) :
  l3 d out (n+1) (insert a (insert b tail))
theorem l3.oldRun {d out n S} (h:l3 d out n S):∃ s,Run d out s S:=by
 induction h with
 | done=>exact ⟨0,.done⟩
 | unary a keep an fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.unary a keep an fresh u run⟩
 | binary a b c ka kb ab an bn fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem n4 (d out:Nat) (S:Finset Nat):∀ i,¬j7 d out S i i :=
 fun _ h=>h.1 rfl
theorem l3.color {d out b S} (h:l3 d out b S):∃ k,l9 (j7 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_⟩,by simp⟩
  intro i hi j hj e;have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm;exact (e.1 eq).elim
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih;have hcore:=x4 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t3,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j2 (n4 _ _ _) hcore a
      simpa [t3,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih;obtain ⟨s,run⟩:=c9.oldRun;have hcore:=v7 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [h5,r6,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j2 (n4 _ _ _) hcore b
      simpa [h5,r6,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j2 (n4 _ _ _) hcore a
      simpa [h5,r6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=j2 (n4 _ _ _) (j2 (n4 _ _ _) hcore b) a
      simpa [h5,r6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end g8.f6
namespace c3
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open g8.f6
inductive j3 (d out:Nat):Nat->Nat->Finset Nat->Prop
 | done:j3 d out 0 0 {out}
 | unary {s u:Nat} {tail:Finset Nat} (a:Nat) (keep:Bool)
  (notTail:a∉tail) (fresh:b6 d a∉insert a tail)
  (useful:c6 d (b6 d a))
  (c9:j3 d out s u (insert (b6 d a) (b3 tail keep a))) :
  j3 d out s (u+1) (insert a tail)
 | binary {s u:Nat} {tail:Finset Nat} (a b:Nat) (conj ka kb:Bool)
  (distinct:a≠b) (aNew:a∉tail) (bNew:b∉tail)
  (fresh:b5 d conj a b∉insert a (insert b tail))
  (useful:c6 d (b5 d conj a b))
  (c9:j3 d out s u (insert (b5 d conj a b) (b3 (b3 tail kb b) ka a))) :
  j3 d out (s+1) u (insert a (insert b tail))
theorem j3.binRun {d out b u:Nat} {S:Finset Nat} (r:j3 d out b u S):l3 d out b S:=by
 induction r with
 | done=>exact .done
 | unary a k na fresh useful _ ih=>exact .unary a k na fresh useful ih
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  exact .binary a b op ka kb ne na nb fresh useful ih
theorem jj {d out s:Nat} {S:Finset Nat} (r:Run d out s S):∃ b u,b+u=s/\j3 d out b u S:=by
 induction r with
 | done=>exact ⟨0,0,rfl,.done⟩
 | unary a k na fresh useful _ ih =>
  obtain ⟨b,u,n8,run⟩:=ih
  exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  obtain ⟨bb,u,n8,run⟩:=ih
  exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem gn {d out s:Nat} {raw:List Nat} {S:Finset Nat} (r:Run d out s S) (sub:∀ w∈S,w∈raw) (essential:∀ x∈raw,∃ i j,d.testBit i=d.testBit j/\out.testBit i≠out.testBit j/\∀ w∈raw,w≠x->w.testBit i=w.testBit j):S=raw.toFinset:=by
 ext x;simp only [List.mem_toFinset]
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
theorem d7 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):∀ x∈l,a < x:=by
 induction l generalizing a with
 | nil=>intro x hx; cases hx
 | cons b rest ih =>
  simp only [b2,Bool.and_eq_true] at h;have hab:a < b:=y2 h.1;intro x hx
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
theorem h3 {ws:List Nat} {m:Nat}:∀ x∈c8 ws m,x∈ws:=by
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
theorem g4 {ws:List Nat} {m:Nat} (h:b2 ws=true):b2 (c8 ws m)=true:=by
 induction ws generalizing m with
 | nil=>rfl
 | cons w ws ih =>
  simp only [c8]
  split
  · rfl
  · split
    · apply f0
      · intro x hx; exact d7 h x (h3 x hx)
      · exact ih (f3 h)
    · exact ih (f3 h)
def full:Nat:=18446744073709551615
def b4:Nat:=14699974609364715271
def h7:List Nat:=[12297829382473034410,14757395258967641292,17361641481138401520,
 18374966859414961920,18446462603027742720,18446744069414584320]
def q4 (r:Fin 64):List Bool:=List.ofFn (fun i:Fin 6=>r.val.testBit i.val)
theorem dom:∀ i,full.testBit i=true↔i < 64:=by
 intro i
 have mask:full=2^64 - 1:=by decide
 rw [mask,Nat.testBit_two_pow_sub_one];simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem jr {C:Circuit} (fan:FanInTwo C) (rep:∀ i:Fin 64,C.eval (q4 i)=b4.testBit i.val):∃ b u,b+u<=C.size/\j3 full b4 b u h7.toFinset:=by
 have rawValid:∀ x∈h7,g6 full x:=by unfold g6; decide
 have rawBits:∀ i:Fin 64,h7.map (·.testBit i.val)=q4 i:=by decide
 obtain ⟨p,S,le,sub,run⟩:=y8 fan dom rawValid rawBits rep (by unfold g6; decide) (by unfold c6; decide)
 have ess:∀ x∈h7,∃ i j:Fin 64,b4.testBit i.val≠b4.testBit j.val /\
  ∀ w∈h7,w≠x->w.testBit i.val=w.testBit j.val:=by decide
 have equal:S=h7.toFinset:=gn run sub (fun x hx=>by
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
theorem cm {w x:Nat} (l:List Nat):x∈f4 w l↔x=w\/x∈l:=by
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
theorem hy {S:Finset Nat} {l:List Nat} {a w:Nat} {keep:Bool} (eq:l.toFinset=insert a S) (missing:a∉S):(c9 l w a a keep keep).toFinset=insert w (b0.b3 S keep a):=by
 ext x;rw [List.mem_toFinset,w7,← List.mem_toFinset,eq]
 cases keep <;> by_cases same:x=a <;> simp_all [b0.b3]
theorem hn {S:Finset Nat} {l:List Nat} {a b w:Nat} {ka kb:Bool} (eq:l.toFinset=insert a (insert b S)) (ne:a≠b) (na:a∉S) (nb:b∉S):(c9 l w a b ka kb).toFinset=insert w (b0.b3 (b0.b3 S kb b) ka a):=by
 ext x;rw [List.mem_toFinset,w7,← List.mem_toFinset,eq]
 cases ka <;> cases kb <;> by_cases sa:x=a <;> by_cases sb:x=b <;>
  simp_all [b0.b3,or_comm,or_left_comm]
theorem hg (l:List Nat) (w a b:Nat) (ka kb:Bool):c9 l w b a kb ka=c9 l w a b ka kb:=by
 simp only [c9,Bool.and_comm]
theorem fl (d a b:Nat) (op:Bool):b5 d op b a=b5 d op a b:=by
 cases op <;> simp [b5,Nat.and_comm,Nat.or_comm]
def d8 (d:Nat) (l:List Nat) (z:Nat):=z != 0&&z != d && !l.contains z
theorem fw {d z} {l:List Nat} (nc:c6 d z) (new:z∉l.toFinset):d8 d l z=true:=by
 have h:z∉l:=by simpa using new
 simp [d8,h,nc.1,nc.2]
def g1:=[false,true]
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
   have hle:w<=h:=Nat.le_of_ble_eq_true hb;simp [hle]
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
  have hbeq:(z==v)=Nat.beq z v:=rfl;simp only [n9,List.contains_cons,hbeq]
  cases Nat.beq z v <;> simp [ih]
def l2 (d:Nat) (l:List Nat) (z:Nat):Bool :=
 match Nat.beq z 0 with
 | true=>false
 | false=>match Nat.beq z d with
  | true=>false
  | false => !n9 z l
theorem m4 (d:Nat) (l:List Nat) (z:Nat):l2 d l z=d8 d l z:=by
 have h0:(z != 0) = !Nat.beq z 0:=rfl;have hd:(z != d) = !Nat.beq z d:=rfl;simp only [l2,d8,h0,hd,ch]
 cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
theorem bt {z x:Nat} {l:List Nat} (h:x∈f4 z l):x=z\/x∈l:=by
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
    have hlt:z < a:=Nat.lt_of_le_of_ne hle hne;apply f0 _ hl;intro x hx
    cases List.mem_cons.mp hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact Nat.lt_trans hlt (d7 hl x m)
  · rename_i hnle
    have hlt:a < z:=Nat.lt_of_not_le hnle
    have ht_ni:z∉t:=fun m=>hni (List.mem_cons_of_mem _ m)
    apply f0 _ (ih (f3 hl) ht_ni);intro x hx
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
    intro x hx;exact d7 hl x (List.mem_filter.mp hx).1
  · exact ih (f3 hl)
theorem z8 {ws:List Nat} {z a b:Nat} {ka kb:Bool} (hl:b2 ws=true) (hz:z∉ws):b2 (c9 ws z a b ka kb)=true :=
 r4 (x9 _ hl) (fun hm=>hz (List.mem_filter.mp hm).1)
theorem m6 {d z:Nat} {l:List Nat} (h:d8 d l z=true):z∉l:=by
 simp only [d8,Bool.and_eq_true,Bool.not_eq_true'] at h;intro hm;have hc:l.contains z=true:=List.contains_iff_mem.mpr hm;rw [hc] at h
 cases h.2
theorem bd (b:Bool):b∈g1:=by cases b <;> decide
def p1 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a =>
  let z:=b6 d a
  if d8 d l z then g1.map (fun k=>c9 l z a a k k) else []
def l1 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a=>l.flatMap fun b =>
  if b < a then g1.flatMap (fun op =>
   let z:=b5 d op a b
   if d8 d l z then g1.flatMap (fun ka=>g1.map (fun kb=>c9 l z a b ka kb))
   else []) else []
theorem jy {d l a} (ha:a∈l) (k:Bool) (pass:d8 d l (b6 d a)=true):c9 l (b6 d a) a a k k∈p1 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,?_⟩;simp only [pass,if_true];exact List.mem_map.mpr ⟨k,bd k,rfl⟩
theorem fv {d l a b} (ha:a∈l) (hb:b∈l) (lt:b<a) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l1 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩;simp only [lt,if_true];apply List.mem_flatMap.mpr;refine ⟨op,bd op,?_⟩;simp only [pass,if_true];exact List.mem_flatMap.mpr ⟨ka,bd ka,List.mem_map.mpr ⟨kb,bd kb,rfl⟩⟩
theorem kg {d l a b} (ha:a∈l) (hb:b∈l) (ne:a≠b) (op ka kb:Bool) (pass:d8 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l1 d l:=by
 rcases Nat.lt_or_gt_of_ne ne with lt|lt
 · have h:=fv (d:=d) hb ha lt op kb ka (by simpa only [fl d a b] using pass)
   rwa [fl d a b,hg] at h
 · exact fv ha hb lt op ka kb pass
theorem jc {d out b u:Nat} {S:Finset Nat} {l:List Nat} (r:j3 d out b u S) (repr:l.toFinset=S):(b=0/\u=0/\l.toFinset={out})\/(∃ u',u=u'+1/\∃ t∈p1 d l,j3 d out b u' t.toFinset)\/(∃ b',b=b'+1/\∃ t∈l1 d l,j3 d out b' u t.toFinset):=by
 cases r with
 | done=>exact Or.inl ⟨rfl,rfl,repr⟩
 | unary a k na fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fw nc (repr▸fresh);exact Or.inr (Or.inl ⟨_,rfl,_,jy ha k pass,(hy repr na).symm▸run⟩)
 | binary a b op ka kb ne na nb fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have hb:b∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fw nc (repr▸fresh);exact Or.inr (Or.inr ⟨_,rfl,_,kg ha hb ne op ka kb pass,(hn repr ne na nb).symm▸run⟩)
end c3
namespace c3
structure State where
 words:List Nat
 bin:Nat
 inv:Nat
deriving BEq,DecidableEq
def c2 (d out:Nat) (s:State):Prop :=
 ∃ b u,b<=s.bin/\u<=s.inv/\j3 d out b u s.words.toFinset
def y0 (out:Nat) (s:State):Bool :=
 s.words.contains out&&s.words.all (· == out)
def n5 (d:Nat) (s:State):List State :=
 (if s.inv=0 then [] else (p1 d s.words).map fun t=>⟨t,s.bin,s.inv-1⟩) ++
 (if s.bin=0 then [] else (l1 d s.words).map fun t=>⟨t,s.bin-1,s.inv⟩)
theorem dy {d out:Nat} {s:State} (fits:c2 d out s):y0 out s=true\/∃ t∈n5 d s,c2 d out t:=by
 obtain ⟨b,u,bfit,ufit,run⟩:=fits
 rcases jc run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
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
theorem gf {s:Finset Nat} {b:Bool} {a w:Nat}:w∈b3 s b a↔w∈s\/(b=true/\w=a):=by
 cases b <;> simp [b0.b3,or_comm]
theorem fj {d out a b k:Nat} {ss:Finset Nat} {op ka kb:Bool} (prev:w1 d out (insert (b5 d op a b) (b3 (b3 ss kb b) ka a)) k):w1 d out (insert a (insert b ss)) k:=by
 obtain ⟨h,rng,prior⟩:=prev;refine ⟨h,rng,?_⟩;intro r q dr dq sub;apply prior r q dr dq;intro w hw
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
   have hr:=rng r;simp only [f,pow_succ]; split <;> omega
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
     obtain ⟨le,stable⟩:=prior r q dr dq c9;simp only [f,same]
     exact ⟨by omega,fun eq=>stable (by omega)⟩
   · have ar:a.testBit r=false:=by cases e:a.testBit r <;> simp_all
     have aq:a.testBit q=true:=by cases e:a.testBit q <;> simp_all
     have hr:=rng r;simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
     exact ⟨by omega,fun eq=>False.elim (by omega)⟩
def d2 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>(if out.testBit r && !out.testBit q then 1 else 0)+d2 out q rest
def k7 (d:Nat) (s:Finset Nat) (r:Nat):List Nat->Prop
 | []=>d.testBit r=true
 | q :: rest=>d.testBit r=true/\fx s r q/\k7 d s q rest
theorem w5 {d r:Nat} {s:Finset Nat} {xs:List Nat} (hc:k7 d s r xs):d.testBit r=true:=by cases xs <;> simp_all [k7]
theorem z5 {d out k r:Nat} {s:Finset Nat} {xs:List Nat} (rank:w1 d out s k) (chain:k7 d s r xs):d2 out r xs < 2^k:=by
 obtain ⟨h,rng,stable⟩:=rank
 suffices h r+d2 out r xs < 2^k by omega
 induction xs generalizing r with
 | nil=>simpa [d2] using rng r
 | cons q rest ih =>
  obtain ⟨dr,sub,tail⟩:=chain;have sum:=ih tail;obtain ⟨le,eq⟩:=stable r q dr (w5 tail) sub
  by_cases drop:out.testBit r=true/\out.testBit q=false
  · have ne:h r≠h q:=by intro e; have:=eq e drop.1; simp_all
    simp only [d2,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true];omega
  · have zero:(out.testBit r && !out.testBit q)=false:=by cases a:out.testBit r <;> cases b:out.testBit q <;> simp_all
    simp only [d2,zero,Bool.false_eq_true,if_false,zero_add];omega
end b7
namespace b7
def y9 (w r:Nat):Bool:=Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem x2 (w r:Nat):y9 w r=w.testBit r:=by
 simp [y9,Nat.testBit]; rfl
def j4 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>Nat.add (match y9 out r && !y9 out q with | true=>1 | false=>0) (j4 out q rest)
theorem s5 (out r:Nat) (xs:List Nat):j4 out r xs=d2 out r xs:=by
 induction xs generalizing r with
 | nil=>rfl
 | cons q rest ih =>
  simp only [j4,d2,x2,ih]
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
theorem fz {ws:List Nat} {r q:Nat} (ok:t9 ws r q=true):∀ w∈ws,w.testBit r=true->w.testBit q=true:=by
 induction ws with
 | nil=>intro w hw; cases hw
 | cons u us ih =>
  simp only [t9,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok;intro w hw hr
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
 intro w hw hr;exact fz ok w (List.mem_toFinset.mp hw) hr
theorem gb (ws:List Nat) (r q:Nat):bc ws r q=t9 ws r q:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp only [bc,t9,x2,ih]
theorem gj (d:Nat) (ws:List Nat) (r:Nat) (xs:List Nat):x1 d ws r xs=v4 d ws r xs:=by
 induction xs generalizing r with
 | nil=>simp only [x1,v4,x2]
 | cons q xs ih=>simp only [x1,v4,x2,gb,ih]
theorem fd {d:Nat} {ws:List Nat} {r:Nat} {xs:List Nat} (ok:v4 d ws r xs=true):k7 d ws.toFinset r xs:=by
 induction xs generalizing r with
 | nil=>exact ok
 | cons q xs ih =>
  simp only [v4,Bool.and_eq_true_iff] at ok;exact ⟨ok.1.1,dk ok.1.2,ih ok.2⟩
end b7
namespace b7
open c3
theorem t5 {d out b u:Nat} {s:Finset Nat} (run:j3 d out b u s):w1 d out s u:=by
 induction run with
 | done=>exact gq _ _
 | unary _ _ _ _ _ _ ih=>exact gd ih
 | binary _ _ _ _ _ _ _ _ _ _ _ ih=>exact fj ih
theorem m9 {d out b u r:Nat} {ws xs:List Nat} (run:j3 d out b u ws.toFinset) (h:v4 d ws r xs=true):d2 out r xs < 2^u :=
 z5 (t5 run) (fd h)
end b7
namespace b7
def p0 (scope w:Nat):Bool :=
 let yes:=scope&&&w
 yes != 0&&yes != scope
theorem ck {w:Nat} (nz:w≠0):∃ r,w.testBit r=true:=by
 by_contra! no;apply nz
 exact Nat.eq_of_testBit_eq (fun i=>by simpa using no i)
theorem r0 {scope w:Nat} (ok:p0 scope w=true):∃ r q,scope.testBit r=true/\scope.testBit q=true/\w.testBit r≠w.testBit q:=by
 obtain ⟨yes,ne⟩:=Bool.and_eq_true_iff.mp ok;obtain ⟨r,hr⟩:=ck (bne_iff_ne.mp yes);rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
 have neg:∃ q,scope.testBit q=true/\w.testBit q=false:=by
  by_contra! no;apply (bne_iff_ne.mp ne);apply Nat.eq_of_testBit_eq;intro i
  cases e:scope.testBit i <;> simp_all [Nat.testBit_and]
 obtain ⟨q,hq,hv⟩:=neg
 exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def k1 (a b:Nat×Nat):Bool :=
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
  simp only [tile,Nat.add_mul,Nat.mul_assoc];rw [ih]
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
theorem s1 (w:Nat):clip w < 2^64:=Nat.and_lt_two_pow w (by decide)
theorem dz (w r:Nat) (hr:r<64):(clip w).testBit r=w.testBit r:=by
 have f:full.testBit r=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 simp [clip,Nat.testBit_and,f]
theorem fn (w:Nat):cg w=tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64:=by
 apply Nat.eq_of_testBit_eq;intro j;let q:=j/66;let p:=j % 66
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
 rw [cols,fn,dg];congr 1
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
theorem rbit (w q p:Nat) (hq:q<64) (hp:p<66):(rows w).testBit (66*q+p)=(clip w).testBit p:=by
 rw [dj,n7 66 (fun _=>clip w) (by intro;exact lt_trans (s1 _) (by decide)) 64 q p hp]
 simp [hq]
theorem km (w q p:Nat) (hq:q<64) (hp:p<64):(cols w).testBit (66*q+p)=w.testBit q:=by
 rw [gm,n7 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),dz _ _ hq]
 have f:full.testBit p=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
 cases h:w.testBit q <;> simp [hq,h,f]
theorem witness {mono:Bool} {ws:List Nat} (ok:kc mono ws=true):∃ p q,full.testBit p=true/\full.testBit q=true/\b4.testBit p=true/\b4.testBit q=false/\∀ w∈ws,(if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q))=false:=by
 have ne:=bne_iff_ne.mp ok
 obtain ⟨j,hj⟩:∃ j,(b9&&&bad mono ws).testBit j≠b9.testBit j:=by
  by_contra! no;exact ne (Nat.eq_of_testBit_eq no)
 rw [Nat.testBit_and] at hj
 have h:b9.testBit j=true/\(bad mono ws).testBit j=false:=by
  cases h1:b9.testBit j <;> cases h2:(bad mono ws).testBit j <;> simp_all
 let q:=j/66;let p:=j % 66
 have hp0:p<66:=Nat.mod_lt _ (by decide)
 have eq:66*q+p=j:=by dsimp [q,p];omega
 have hit:=h.1;rw [←eq,z4,Nat.testBit_and,Bool.and_eq_true_iff] at hit;have raw:=hit.1
 rw [dj,n7 66 _ (by intro; exact lt_trans (s1 _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
 have hq:=raw.1
 have hp:p<64:=by
  by_contra! ge
  have no:=Nat.testBit_lt_two_pow (x:=clip b4) (i:=p) (lt_of_lt_of_le (s1 b4) (Nat.pow_le_pow_right (by decide) ge))
  exact Bool.noConfusion (no.symm.trans raw.2)
 have dom (r:Nat) (hr:r<64):full.testBit r=true:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 have neg:=hit.2;rw [km _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
 refine ⟨p,q,dom _ hp,dom _ hq,by simpa [dz _ _ hp] using raw.2,by simpa using neg,?_⟩
 intro w hw;have clear {vs:List Nat} (h:(bad mono vs).testBit j=false) (inc:w∈vs) :
  (m2 mono (rows w) (cols w)).testBit j=false:=by
  induction vs with
  | nil=>simp at inc
  | cons x xs ih =>
   simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
   rcases List.mem_cons.mp inc with same|rest
   · exact same▸h.1
   · exact ih h.2 rest
 have dl:=clear h.2 hw;rw [←eq] at dl
 cases mono <;> simp only [m2,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,km _ _ _ hq hp,dz _ _ hp] at dl ⊢ <;>
  cases a:w.testBit p <;> cases b:w.testBit q <;> simp_all
theorem gx {s:State} (ok:kc (s.inv==0) s.words=true):¬ c2 full b4 s:=by
 obtain ⟨p,q,dp,dq,op,oq,agree⟩:=witness ok
 rintro ⟨b,u,_,fit,run⟩
 by_cases h:s.inv=0
 · have eu:u=0:=by omega
   subst u;obtain ⟨rank,bound,stable⟩:=t5 run
   have le:fx s.words.toFinset p q:=by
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
theorem jf {w i p val:Nat} {ds:List (Nat×Nat)} (mem:(w,val)∈ds) (ne:w≠i) (h:val.testBit p=true):(d9 i ds).testBit p=true:=by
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
theorem q3 {w r:Nat} {ws:List Nat} (hit:(f2 (c7 ws) w).testBit r=true):f7 full b4 ws.toFinset w r:=by
 simp only [f2,Nat.testBit_and,Bool.and_eq_true_iff] at hit;obtain ⟨q,hq,yes⟩:=y1 hit.1
 have dom (i:Nat):full.testBit i=true↔i<64:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
  simp
 have hr:=(dom r).mp hit.2;change q<64 at hq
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
 have yesPair:=good.1;simp only [br,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit b4).1,(atBit b4).2,hit.2,Bool.true_and] at yesPair;refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
 · intro eq; simp [eq] at yesPair
 · intro v hv ne
   have inside:(v,rows v^^^cols v)∈c7 ws:=by
    rw [y7]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
   by_contra diff
   have d:(rows v^^^cols v).testBit (66*q+r)=true:=by
    rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
    cases a:v.testBit r <;> cases b:v.testBit q <;> simp_all
   have falseBit:=jf inside ne d;rw [good.2] at falseBit
   contradiction
theorem p5 {i j:Nat} {ws:List Nat} (ne:i≠j) (pass:k1 (i,f2 (c7 ws) i) (j,f2 (c7 ws) j)=true):j7 full b4 ws.toFinset i j:=by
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
def h6 (ds:List (Nat×Nat)):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,f2 ds w) :: h6 ds ws
def q7 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>k1 a b&&q7 a bs
def q1:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q7 a rest&&q1 rest
theorem t8 {a:Nat×Nat} {bs:List (Nat×Nat)} (h:q7 a bs=true):∀ b∈bs,k1 a b=true:=by
 induction bs with
 | nil=>intro b hb; cases hb
 | cons b bs ih =>
  simp only [q7,Bool.and_eq_true] at h;intro x hx
  cases List.mem_cons.mp hx with
  | inl eq=>subst eq; exact h.1
  | inr mem=>exact ih h.2 x mem
theorem w6 {ds:List (Nat×Nat)} {vs:List Nat} {w:Nat} (hw:w∈vs):(w,f2 ds w)∈h6 ds vs:=by
 induction vs with
 | nil=>cases hw
 | cons v vs ih =>
  cases List.mem_cons.mp hw with
  | inl eq=>subst eq; exact List.mem_cons_self ..
  | inr mem=>exact List.mem_cons_of_mem _ (ih mem)
theorem cy {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:q1 (h6 ds vs)=true):∀ i∈vs,∀ j∈vs,i < j->k1 (i,f2 ds i) (j,f2 ds j)=true:=by
 induction vs with
 | nil=>intro i hi; cases hi
 | cons v vs ih =>
  simp only [h6,q1,Bool.and_eq_true] at hp;have hlt:=d7 hord;intro i hi j hj hij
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
  q1 (h6 (c7 ws) vs)
theorem s7 {s:State} {mask:Nat} (pass:l6 s.words mask s.bin=true):¬c2 full b4 s:=by
 simp only [l6,Bool.and_eq_true] at pass;obtain ⟨⟨ndb,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have nd:=d0 ndb;have nvb:b2 vs=true:=g4 ndb;have nv:=d0 nvb;have high:s.bin+2 < s.words.length+vs.length:=y2 highb;have included:∀ i∈vs,i∈s.words:=h3;have covered:=cy nvb hp
 rintro ⟨b,u,hb,hu,run⟩
 obtain ⟨m,⟨c,small,proper⟩,fit⟩:=run.binRun.color
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i < j):c i≠c j:=by
  have edge:=p5 (Nat.ne_of_lt lt) (covered i hi j hj lt);exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (i:vs.toFinset):Fin m:=⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
 have injection:Function.Injective color:=by
  intro i j equal;apply Subtype.ext;have eq:=congrArg Fin.val equal;change c i.val=c j.val at eq
  rcases lt_trichotomy i.val j.val with lt|e|gt
  · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
  · exact e
  · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
 have n8:=Fintype.card_le_of_injective _ injection;simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at n8;rw [List.toFinset_card_of_nodup nd] at fit;omega
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def s0 (b u:Nat):State:=⟨h7,b,u⟩
end b7
namespace g8.f6
def y4 (d out:Nat) (S:Finset Nat) (w:Nat):Prop :=
 ∃ r q,f7 d out S w r/\f7 d out S w q/\out.testBit r=out.testBit q/\w.testBit r≠w.testBit q
namespace z3
open b0
def q8x (R:Nat->Nat->Prop) (P:Nat->Prop) (S:Finset Nat) (k:Nat) :=
 ∃ c:Nat->Nat,(∀ t∈S,c t<k)/\(∀ i∈S,∀ j∈S,R i j->c i≠c j)/\(∀ i∈S,P i->0<c i)/\0<k
theorem j2 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {P S k} (h:q8x R P S k) (a:Nat):q8x R P (insert a S) (k+1):=by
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
theorem m0 {R Q:Nat->Nat->Prop} {P V:Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (forward:∀ i∈A,P i->V (mu i)) (h:q8x Q V B k):q8x R P A k:=by
 obtain ⟨c,lt,diff,positive,nonzero⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
  fun i hi hp=>positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
theorem jx {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ;apply sep;apply run.agree r q (dr.trans dq.symm);intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
def bop (c a b:Bool):=if c then a&&b else a||b
theorem d1 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
theorem f1 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v3 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem r7 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j6 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t3 (a:Nat) (tail:Finset Nat):=insert a tail
def x3 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def h5 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q2 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem j1 {d a b c ka kb tail v}:v∈q2 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q2,Finset.mem_insert,j6,or_assoc]
theorem j9 {d a keep tail v}:v∈x3 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x3,Finset.mem_insert,j6]
theorem r3 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j7 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j7 d out S i j):j7 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l4 (d a i:Nat):=if i=a then b6 d a else i
theorem n3 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t3 a tail) i row):f7 d out (x3 d a keep tail) (l4 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j9.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l4,hit])).elim
   · have base:=same a (by simp [t3]) (Ne.symm hit)
     simp [f1 dr,f1 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l4,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x4 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t3 a tail) (pal:q8x (j7 d out (x3 d a keep tail)) (y4 d out (x3 d a keep tail)) (x3 d a keep tail) k):q8x (j7 d out (t3 a tail)) (y4 d out (t3 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j6.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t3 a tail:=by
  rcases j6.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m0 (l4 d a) _ _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l4,hit,x3]
   · have it:i∈tail:=(j6.mp hi).resolve_right (fun h=>hit h.2)
     exact j9.mpr (by simp [l4,hit,it])
 · intro i hi j hj edge
   apply r3 (K:=K) (l4 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l4,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l4,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l4,ua,va] using ne
   · intro u hu p sp
     exact n3 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l4,f1 sp.1,f1 sq.1] using diff
     · simpa [l4,hit] using diff
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;refine ⟨r,q,n3 an (gone i hi) sp,n3 an (gone i hi) sq,yo,?_⟩
   by_cases hit:i=a
   · subst i
     simpa [l4,f1 sp.1,f1 sq.1] using diff
   · simpa [l4,hit] using diff
def j0 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r6 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k8 {a b ka kb tail i}:i∈r6 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r6,j6,or_assoc]
theorem g0 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q2 d a b c ka kb tail)) (h:f7 d out (h5 a b tail) i row):f7 d out (q2 d a b c ka kb tail) (j0 d a b c i) row/\(j0 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q2 d a b c ka kb tail,z≠j0 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases j1.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [j0,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [h5]) ai
      have eb:=same b (by simp [h5]) bi
      simp [d1 c dr,d1 c dq,ea,eb]
  · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
    intro eq;subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [j0,inside])
  · subst z
    apply same b (by simp [h5])
    intro bi;have drop:=goneB bi.symm;simp [keep] at drop
  · subst z
    apply same a (by simp [h5])
    intro ai;have drop:=goneA ai.symm;simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jx c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [h5]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [j0,d1 c dr,d1 c dq,←eb] using change
   have fact:=v3 c _ _ _ g
   exact ⟨by simpa [j0,d1 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [h5]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [j0,d1 c dr,d1 c dq,←ea] using change
     have fact:=r7 c _ _ _ g
     exact ⟨by simpa [j0,d1 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [j0,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem v7 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉h5 a b tail) (c9:Run d out s (q2 d a b c ka kb tail)) (pal:q8x (j7 d out (q2 d a b c ka kb tail)) (y4 d out (q2 d a b c ka kb tail)) (q2 d a b c ka kb tail) k):q8x (j7 d out (h5 a b tail)) (y4 d out (h5 a b tail)) (r6 a b ka kb tail) k:=by
 let K:=r6 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈h5 a b tail:=by
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [h5,eb]
  · simp [h5,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases k8.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
  · exact (bn ti).elim
  · exact dropped
  · exact (ab ea.symm).elim
 have other (v w:Nat) (hv:v∈K) (ne:v≠w) (vi:v=a\/v=b)
  (wi:w=a\/w=b) {r} (sv:f7 d out (h5 a b tail) v r):w.testBit r=c:=by
  have tr:=g0 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m0 (j0 d a b c) _ _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [j0,inside,q2]
   · have ti:i∈tail:=by
      rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact j1.mpr (by simp [j0,inside,ti])
 · intro i hi j hj edge
   apply r3 (K:=K) (j0 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm;have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [j0,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [j0,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [j0,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (g0 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(g0 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1;have eq:=(g0 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1;simpa [ep,eq] using neq
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;have vp:=g0 ab an bn (dropA i hi) (dropB i hi) c9 sp;have vq:=g0 ab an bn (dropA i hi) (dropB i hi) c9 sq
   exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
theorem n4 (d out:Nat) (S:Finset Nat):∀ i,¬j7 d out S i i :=
 fun _ h=>h.1 rfl
theorem dl {d out b S} (h:l3 d out b S):∃ k,q8x (j7 d out S) (y4 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
  · intro i hi j hj e
    have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm;exact (e.1 eq).elim
  · intro i hi mark
    have eq:=Finset.mem_singleton.mp hi;obtain ⟨r,q,_,_,same,different⟩:=mark;exact False.elim (different (eq▸same))
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih;have hcore:=x4 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t3,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j2 (n4 _ _ _) hcore a
      simpa [t3,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih;obtain ⟨s,run⟩:=c9.oldRun;have hcore:=v7 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [h5,r6,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j2 (n4 _ _ _) hcore b
      simpa [h5,r6,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=j2 (n4 _ _ _) hcore a
      simpa [h5,r6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=j2 (n4 _ _ _) (j2 (n4 _ _ _) hcore b) a
      simpa [h5,r6,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end z3
theorem l3.markedColor {d out b S} (run:l3 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j7 d out S i j->c i≠c j)/\(∀ i∈S,y4 d out S i->0<c i)/\m+S.card<=b+2:=by
 obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩:=z3.dl run;exact ⟨m,c,fit,apart,pos,cost⟩
end g8.f6
namespace b7.c4
open c3 g8.f6
def j5 (m:Nat) (pos:Bool) :=
 if pos then m&&&b4 else m^^^(m&&&b4)
theorem y5 {m i:Nat} {pos:Bool} (high:(j5 m pos).testBit i=true):m.testBit i=true/\b4.testBit i=pos:=by
 cases pos <;> cases a:m.testBit i <;> cases b:b4.testBit i <;>
  simp_all [j5,Nat.testBit_and,Nat.testBit_xor]
def p9 (w m:Nat) :=
 p0 (j5 m true) w||p0 (j5 m false) w
theorem z9 {ws:List Nat} {w:Nat} (hit:p9 w (f2 (c7 ws) w)=true):∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q/\b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
 have take (p:Bool) (pass:p0 (j5 (f2 (c7 ws) w) p) w=true) :
  ∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q /\
   b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
  obtain ⟨r,q,hr,hq,diff⟩:=r0 pass;have a:=y5 hr;have b:=y5 hq;exact ⟨r,q,q3 a.1,q3 b.1,a.2.trans b.2.symm,diff⟩
 exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def g5:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>p9 a.1 a.2&&q7 a rest&&g5 rest
theorem t2 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g5 (h6 ds vs)=true):(∀ i∈vs,p9 i (f2 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k1 (i,f2 ds i) (j,f2 ds j)=true):=by
 induction vs with
 | nil=>exact ⟨(fun _ hi=>nomatch hi),(fun _ hi=>nomatch hi)⟩
 | cons v vs ih =>
  simp only [h6,g5,Bool.and_eq_true] at hp;have hlt:=d7 hord;have hsub:=ih (f3 hord) hp.2;refine ⟨?_,?_⟩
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
def g3 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 (!vs.isEmpty)&&b2 ws&&Nat.blt (budget+1) (ws.length+vs.length) &&
  g5 (h6 (c7 ws) vs)
theorem t0 {s:State} {mask b m:Nat} {c:Nat->Nat} (bfit:b<=s.bin) (small:∀ i∈s.words.toFinset,c i < m) (proper:∀ i∈s.words.toFinset,∀ j∈s.words.toFinset,j7 full b4 s.words.toFinset i j->c i≠c j) (marked:∀ i∈s.words.toFinset,(∃ r q,f7 full b4 s.words.toFinset i r/\f7 full b4 s.words.toFinset i q/\b4.testBit r=b4.testBit q/\i.testBit r≠i.testBit q)->0<c i) (fit:m+s.words.toFinset.card<=b+2) (pass:g3 s.words mask s.bin=true):False:=by
 simp only [g3,Bool.and_eq_true] at pass;obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have notEmpty:=v0 neB;have nd:=d0 ndb;have nvb:b2 vs=true:=g4 ndb;have nv:=d0 nvb;have high:s.bin+1 < s.words.length+vs.length:=y2 highb;have included:∀ i∈vs,i∈s.words:=h3;obtain ⟨hboth,hcov⟩:=t2 nvb hp
 have used (i:Nat) (hi:i∈vs):0<c i :=
  marked _ (List.mem_toFinset.mpr (included _ hi)) (z9 (hboth i hi))
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i<j):c i≠c j:=by
  have edge:=p5 (Nat.ne_of_lt lt) (hcov i hi j hj lt);exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (v:vs.toFinset):Fin (m-1):=⟨c v.val - 1,by
  have h:=List.mem_toFinset.mp v.property;have p:=used _ h;have q:=small _ (List.mem_toFinset.mpr (included _ h))
  omega⟩
 have injection:Function.Injective color:=by
  intro v w equal;apply Subtype.ext;have eq:=congrArg Fin.val equal;change c v.val - 1=c w.val - 1 at eq;have hv:=List.mem_toFinset.mp v.property;have hw:=List.mem_toFinset.mp w.property;have pv:=used _ hv;have pw:=used _ hw
  rcases lt_trichotomy v.val w.val with l|e|r
  · exact False.elim (distinct hv hw l (by omega))
  · exact e
  · exact False.elim (distinct hw hv r (by omega))
 have n8:=Fintype.card_le_of_injective _ injection;simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at n8;rw [List.toFinset_card_of_nodup nd] at fit;obtain ⟨w,hw⟩:=List.exists_mem_of_ne_nil vs notEmpty;have positive:=small w (List.mem_toFinset.mpr (included _ hw));omega
theorem n0 {s:State} {mask:Nat} (pass:g3 s.words mask s.bin=true):¬c2 full b4 s:=by
 rintro ⟨b,u,fit,_,run⟩
 obtain ⟨m,c,small,apart,pos,total⟩:=run.binRun.markedColor;exact t0 fit small apart pos total pass
def jv (w:Nat):Nat:=Nat.mul w3 (Nat.land w full)
def jw (w:Nat):Nat:=Nat.mul (Nat.land (Nat.mul q6 (Nat.land w full)) w3) full
theorem kh (w:Nat):jv w=rows w:=rfl
theorem kl (w:Nat):jw w=cols w:=rfl
def r9 (scope w:Nat):Bool :=
 let yes:=Nat.land scope w
 match Nat.beq yes 0 with
 | true=>false
 | false=>match Nat.beq yes scope with | true=>false | false=>true
theorem bf (scope w:Nat):r9 scope w=p0 scope w:=by
 have h0:(Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0:=rfl;have hs:(Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope:=rfl;simp only [r9,p0]
 change (match Nat.beq (Nat.land scope w) 0 with | true=>false | false=>match Nat.beq (Nat.land scope w) scope with | true=>false | false=>true)=((Nat.land scope w != 0)&&(Nat.land scope w != scope))
 rw [h0,hs]
 cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def r1 (a b:Nat×Nat):Bool :=
 let shared:=Nat.land a.2 b.2
 r9 shared a.1||r9 shared b.1
theorem bh (a b:Nat×Nat):r1 a b=k1 a b:=by
 simp only [r1,k1,bf]; rfl
def p3 (m:Nat) (pos:Bool):Nat :=
 match pos with | true=>Nat.land m b4 | false=>Nat.xor m (Nat.land m b4)
theorem x5 (m:Nat) (pos:Bool):p3 m pos=j5 m pos:=by
 cases pos <;> rfl
def v5 (w m:Nat):Bool :=
 r9 (p3 m true) w||r9 (p3 m false) w
theorem cw (w m:Nat):v5 w m=p9 w m:=by
 simp only [v5,p9,bf,x5]
def r8 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>r1 a b&&r8 a bs
theorem z2 (a:Nat×Nat) (bs:List (Nat×Nat)):r8 a bs=q7 a bs:=by
 induction bs with
 | nil=>rfl
 | cons b bs ih=>simp only [r8,q7,bh,ih]
def s3:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>r8 a rest&&s3 rest
theorem ff (xs:List (Nat×Nat)):s3 xs=q1 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [s3,q1,z2,ih]
def k0:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>v5 a.1 a.2&&r8 a rest&&k0 rest
theorem w0 (xs:List (Nat×Nat)):k0 xs=g5 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [k0,g5,cw,z2,ih]
def v2 (x:Nat):Nat :=
 let a:=Nat.lor x (Nat.shiftRight x 66);let b:=Nat.lor a (Nat.shiftRight a 132);let c:=Nat.lor b (Nat.shiftRight b 264);let d:=Nat.lor c (Nat.shiftRight c 528);let e:=Nat.lor d (Nat.shiftRight d 1056)
 Nat.lor e (Nat.shiftRight e 2112)
theorem cv (x:Nat):v2 x=p8 66 6 x:=rfl
theorem bz (a b:Nat):a|||b=b|||a :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_comm]
theorem p6 (a b c:Nat):(a|||b)|||c=a|||(b|||c) :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_assoc]
theorem t6 (a b c:Nat):a|||(b|||c)=b|||(a|||c):=by
 rw [← p6,bz a b,p6]
def m7:List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>p.2|||m7 ps
theorem m5 {i:Nat} {ds:List (Nat×Nat)} (h:∀ p∈ds,p.1≠i):d9 i ds=m7 ds:=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have hne:(p.1==i)=false:=beq_false_of_ne (h p (List.mem_cons_self ..));simp only [d9,m7,hne,Bool.false_eq_true,ite_false]
  rw [ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))]
def g7 (ds:List (Nat×Nat)):Prop:=∀ p∈ds,p.2=rows p.1^^^cols p.1
theorem cf (ws:List Nat):g7 (c7 ws):=by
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
theorem dh (w:Nat) {ps:List (Nat×Nat)} (h:g7 ps):g7 (bg w ps):=by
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
    let d:=Nat.xor (rows w) (cols w);let r:=b8 ((pw,pd) :: ps) ws (Nat.shiftRight m 1)
    match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2)
  | [] =>
   let d:=Nat.xor (rows w) (cols w);let r:=b8 [] ws (Nat.shiftRight m 1)
   match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2)
theorem s6 {pds:List (Nat×Nat)} (hp:g7 pds) (w:Nat) (ws:List Nat) (m:Nat):∃ pds',g7 pds'/\b8 pds (w :: ws) m=let r:=b8 pds' ws (Nat.shiftRight m 1)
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
theorem bv (ws:List Nat):c8 ws 0=[]:=by
 cases ws <;> rfl
theorem m8 {ws:List Nat} (hnd:ws.Nodup):∀ {pds:List (Nat×Nat)} (_hp:g7 pds) (m:Nat),let r:=b8 pds ws m
 r.2.map Prod.fst=c8 ws m /\
 r.1|||m7 r.2=m7 (c7 ws) /\
 ∀ i∈c8 ws m,r.1|||d9 i r.2=d9 i (c7 ws):=by
 induction ws with
 | nil =>
  intro pds _ m
  exact ⟨rfl,by simp [b8,m7,c7],fun _ hi=>nomatch hi⟩
 | cons w ws ih =>
  intro pds hp m;obtain ⟨hw_ni,hnd_ws⟩:=List.nodup_cons.mp hnd;obtain ⟨pds',hp',hstep⟩:=s6 hp w ws m;obtain ⟨ih_map,ih_or,ih_ex⟩:=ih hnd_ws hp' (Nat.shiftRight m 1);let r':=b8 pds' ws (Nat.shiftRight m 1);let d:=rows w^^^cols w;rw [hstep]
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
      subst i;simp only [d9,beq_self_eq_true,ite_true]
      have hni_r:∀ p∈r'.2,p.1≠w:=fun p hp' hpw =>
       hw_ni (h3 w (ih_map▸List.mem_map.mpr ⟨p,hp',hpw⟩))
      have hni_d:∀ p∈c7 ws,p.1≠w:=fun p hp' hpw=>by
       rw [y7] at hp';obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp';exact hw_ni (hpw▸hu)
      rw [m5 hni_r,m5 hni_d,ih_or]
     | inr mi =>
      have hne:w≠i:=fun h=>hw_ni (h▸h3 i mi)
      have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d9,hbf,Bool.false_eq_true,ite_false];rw [t6,ih_ex i mi]
  | false =>
   simp only [c7,m7]
   have hmw:c8 (w :: ws) m=c8 ws (Nat.shiftRight m 1):=by
    simp only [c8]
    cases hm0:Nat.beq m 0 with
    | true =>
     have h0:m=0:=Nat.eq_of_beq_eq_true hm0;subst h0;exact (bv ws).symm
    | false=>simp only [hbit]
   rw [hmw];refine ⟨ih_map,?_,?_⟩
   · change (r'.1|||d)|||m7 r'.2=d|||m7 (c7 ws)
     rw [bz r'.1 d,p6,ih_or]
   · intro i mi
     have hne:w≠i:=fun h=>hw_ni (h▸h3 i mi)
     have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d9,hbf,Bool.false_eq_true,ite_false]
     change (r'.1|||d)|||d9 i r'.2=d|||d9 i (c7 ws)
     rw [bz r'.1 d,p6,ih_ex i mi]
def k6 (pt out:Nat):List (Nat×Nat)->Nat×List (Nat×Nat)
 | []=>(0,[])
 | (w,d) :: rest =>
  let (suf,acc):=k6 pt (Nat.lor out d) rest;let ex:=Nat.lor out suf
  (Nat.lor d suf,(w,Nat.land (v2 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
theorem t4 {ins ds:List (Nat×Nat)} (hnd:(ins.map Prod.fst).Nodup):∀ {out:Nat} (_h:∀ p∈ins,out|||d9 p.1 ins=d9 p.1 ds),(k6 c5 out ins).1=m7 ins/\(k6 c5 out ins).2=h6 ds (ins.map Prod.fst):=by
 induction ins with
 | nil=>intro out _; exact ⟨rfl,rfl⟩
 | cons p rest ih =>
  rcases p with ⟨w,d⟩
  intro out h;obtain ⟨hw_ni,hnd_r⟩:=List.nodup_cons.mp hnd
  have hrest:∀ q∈rest,(out|||d)|||d9 q.1 rest=d9 q.1 ds:=by
   intro q hq
   have hne:w≠q.1:=fun heq=>hw_ni (heq▸List.mem_map.mpr ⟨q,hq,rfl⟩)
   have hbf:(w==q.1)=false:=beq_false_of_ne hne;have h1:=h q (List.mem_cons_of_mem _ hq);simp only [d9,hbf,Bool.false_eq_true,ite_false] at h1;rw [p6,h1]
  obtain ⟨ih1,ih2⟩:=ih hnd_r hrest
  have hni_r:∀ q∈rest,q.1≠w:=fun q hq heq=>hw_ni (List.mem_map.mpr ⟨q,hq,heq⟩)
  have hex_w:out|||m7 rest=d9 w ds:=by
   have h0:=h (w,d) (List.mem_cons_self ..);simp only [d9,beq_self_eq_true,ite_true] at h0;rw [← m5 hni_r,h0]
  simp only [k6,m7,h6,List.map_cons]
  change (d|||(k6 c5 (out|||d) rest).1=d|||m7 rest) /\
   ((w,v2 (c5^^^(c5&&&(out|||(k6 c5 (out|||d) rest).1)))&&&full) :: (k6 c5 (out|||d) rest).2=(w,f2 ds w) :: h6 ds (rest.map Prod.fst))
  rw [ih1,ih2,hex_w,cv];exact ⟨rfl,rfl⟩
def l7 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length)&&s3 (k6 pt out ins).2
def l8 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 match ins with
 | []=>false
 | _ :: _=>Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length)&&k0 (k6 pt out ins).2
theorem x7 {pds:List (Nat×Nat)} (hp:g7 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l7 c5 pds ws mask budget=l6 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m8 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g4 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t4 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l7,l6,hnd,Bool.true_and,ff,hlen,hsens,hmap];rfl
theorem y3 {pds:List (Nat×Nat)} (hp:g7 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l8 c5 pds ws mask budget=g3 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m8 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g4 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d9 p.1 (b8 pds ws mask).2=d9 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t4 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l8,g3,hnd,Bool.and_true,w0]
 cases hins:(b8 pds ws mask).2 with
 | nil =>
  have hmw:c8 ws mask=[]:=by rw [← hmap,hins]; rfl
  simp [hmw]
 | cons a rest =>
  have hmw:c8 ws mask=a.1 :: rest.map Prod.fst:=by rw [← hmap,hins]; rfl
  have hlen':(a :: rest).length=(a.1 :: rest.map Prod.fst).length:=by simp
  rw [hins] at hsens;simp only [hmw,List.isEmpty_cons,Bool.not_false,Bool.true_and];rw [hsens,hlen'];rfl
theorem s8 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g7 pds) (hnd:b2 s.words=true) (pass:l7 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 s7 (x7 hp hnd mask s.bin▸pass)
theorem t1 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g7 pds) (hnd:b2 s.words=true) (pass:l8 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 n0 (y3 hp hnd mask s.bin▸pass)
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem gc {b u:Nat} (run:j3 full b4 b u h7.toFinset):10<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g3 (s0 9 u).words 55 (s0 9 u).bin=true:=by
    change c4.g3 h7 55 9=true;decide +kernel
   exact c4.n0 cert ⟨b,u,by change b<=9; omega,by rfl,run⟩
 · have bound:=m9 (r:=0) (xs:=[16,17,19]) run (by decide +kernel)
   have two:d2 b4 0 [16,17,19]=2:=by decide +kernel
   rw [two] at bound;by_contra! small
   have cases:u=0\/u=1:=by omega
   rcases cases with zero|one <;> simp_all
theorem kd {s:Nat} (ok:HasCircuitSize 6 (fun x:Fin 6->Bool=>b4.testBit (tableIndex x)) s):∃ b u,b+u<=s/\10<=b/\2<=u/\j3 full b4 b u h7.toFinset:=by
 obtain ⟨C,fan,size,eval⟩:=ok
 have sampleTarget:∀ r:Fin 64,b4.testBit (tableIndex (fun i:Fin 6=>r.val.testBit i.val))=b4.testBit r.val:=by decide
 have rep (i:Fin 64):C.eval (q4 i)=b4.testBit i.val :=
  (eval _).trans (sampleTarget i)
 obtain ⟨b,u,total,run⟩:=jr fan rep;obtain ⟨binMin,notMin⟩:=gc run;exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end b7
namespace b7.dd
open c3
open b0
def mask (mode:Bool) (w:Nat):=m2 mode (c4.rows w) (c4.cols w)
def bank (mode:Bool) (ws:List Nat):=ws.map (fun w=>(w,mask mode w))
def rest (ds:List (Nat×Nat)) (a b:Nat):=ds.filter (fun p=>p.1 != a&&p.1 != b)
def k9 (ds:List (Nat×Nat)):=ds.foldr (fun p r=>p.2|||r) 0
def w4 (pred:Bool) (x:Nat):=if pred then x else 0
def n8 (n:Nat) (a b:Nat) (ka kb:Bool):=n+1+(ka&&(a != b||kb)).toNat+(kb&&a != b).toNat
theorem dm {s:State} (pos:c2 full b4 s):s.words.toFinset.card<=s.bin+1:=by
 obtain ⟨b,u,fit,_,run⟩:=pos;obtain ⟨m,⟨c,bounds,_⟩,total⟩:=run.binRun.color
 by_cases em:s.words.toFinset = ∅
 · simp [em]
 · obtain ⟨w,hw⟩:=Finset.nonempty_iff_ne_empty.mpr em
   have h:=bounds w hw;omega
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
 rw [lengthEq];have seteq:(c9 ws z a b ka kb).toFinset =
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
theorem gv {x:Nat×Nat} {ds:List (Nat×Nat)} {j:Nat} (mem:x∈ds) (high:x.2.testBit j=true):(k9 ds).testBit j=true:=by
 induction ds with
 | nil=>simp at mem
 | cons q ds ih =>
  rcases List.mem_cons.mp mem with same|tail
  · subst q; simp [k9,Nat.testBit_or,high]
  · simp only [k9,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inr (ih tail)
def k3 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 base|||zmask|||w4 ka amask|||w4 kb bmask
theorem gw {ws:List Nat} {z a b j:Nat} {ka kb mode:Bool} {v:Nat} (mem:v∈c9 ws z a b ka kb) (high:(mask mode v).testBit j=true):(k3 (k9 (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true:=by
 simp only [k3,Nat.testBit_or,Bool.or_eq_true]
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
theorem jn {ws:List Nat} {z a b maskAll:Nat} {ka kb mode:Bool} (cover:∀ (v j:Nat),v∈c9 ws z a b ka kb->(mask mode v).testBit j=true->maskAll.testBit j=true) (cut:(c4.b9&&&maskAll) != c4.b9):c4.kc mode (c9 ws z a b ka kb)=true:=by
 apply bne_iff_ne.mpr;intro bad;apply bne_iff_ne.mp cut;apply Nat.eq_of_testBit_eq;intro j;rw [Nat.testBit_and]
 by_cases yes:c4.b9.testBit j=true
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
 · cases bx:c4.b9.testBit j <;> simp_all
def s2:List (Bool×Bool):=g1.flatMap (fun a=>g1.map (fun b=>(a,b)))
def r2:List (Bool×Bool):=g1.map (fun k=>(k,k))
def q9 (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):List State :=
 let tail:=rest ds a.1 b.1;let base:=k9 tail;let zm:=mask (inv==0) z;let nd:=b2 ws
 pairs.filterMap fun k =>
  if nd&&Nat.blt (bin+1) (n8 tail.length a.1 b.1 k.1 k.2) then none
  else if (c4.b9&&&k3 base zm a.2 b.2 k.1 k.2) != c4.b9 then none
  else some ⟨c9 ws z a.1 b.1 k.1 k.2,bin,inv⟩
theorem kk {ws:List Nat} {bin inv a b z:Nat} {ka kb:Bool} {ps:List (Bool×Bool)} (mem:(ka,kb)∈ps) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (pos:c2 full b4 ⟨c9 ws z a b ka kb,bin,inv⟩):(⟨c9 ws z a b ka kb,bin,inv⟩:State)∈q9 ws bin inv (bank (inv==0) ws) (a,mask (inv==0) a) (b,mask (inv==0) b) z ps:=by
 apply List.mem_filterMap.mpr;refine ⟨(ka,kb),mem,?_⟩;simp only [q9]
 split
 next denied =>
  obtain ⟨nd,large⟩:=Bool.and_eq_true_iff.mp denied;have card:=dm pos;change (c9 ws z a b ka kb).toFinset.card<=bin+1 at card;rw [hh (d0 nd) ha hb fresh ka kb (inv==0)] at card;have greater:=y2 large;omega
 next good =>
  split
  next cut =>
   apply False.elim
   exact c4.gx (s:=⟨c9 ws z a b ka kb,bin,inv⟩) (jn (fun _ _ m h=>gw m h) cut) pos
  next=>rfl
def n5 (s:State):List State :=
 (if s.inv=0 then [] else
  let u:=s.inv-1;let ds:=bank (u==0) s.words
  ds.flatMap fun a =>
   let z:=b6 full a.1
   if d8 full s.words z then q9 s.words s.bin u ds a a z r2 else []) ++
 (if s.bin=0 then [] else
  let ds:=bank (s.inv==0) s.words
  ds.flatMap fun a=>ds.flatMap fun b =>
   if b.1<a.1 then g1.flatMap (fun op =>
    let z:=b5 full op a.1 b.1
    if d8 full s.words z then q9 s.words (s.bin-1) s.inv ds a b z s2 else []) else [])
theorem t7 {ws:List Nat} {z:Nat} (h:d8 full ws z=true):z∉ws:=by
 have:=(Bool.and_eq_true_iff.mp h).2
 simpa [List.contains_iff_mem] using this
theorem cl {ws:List Nat} (mode:Bool) {a:Nat} (ha:a∈ws):(a,mask mode a)∈bank mode ws :=
 List.mem_map.mpr ⟨a,ha,rfl⟩
theorem jz {s t:State} (member:t∈c3.n5 full s) (pos:c2 full b4 t):t∈n5 s:=by
 rcases List.mem_append.mp member with un|bi
 · apply List.mem_append_left
   by_cases zero:s.inv=0
   · simpa [zero] using un
   simp only [zero,ite_false] at un ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp un;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;apply List.mem_flatMap.mpr;refine ⟨(a,mask ((s.inv-1)==0) a),cl _ ha,?_⟩
   by_cases al:d8 full s.words (b6 full a)=true
   · simp only [al,ite_true] at h ⊢
     obtain ⟨k,hk,rfl⟩:=List.mem_map.mp h;exact kk (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (t7 al) pos
   · simp [al] at h
 · apply List.mem_append_right
   by_cases zero:s.bin=0
   · simpa [zero] using bi
   simp only [zero,ite_false] at bi ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp bi;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp h;apply List.mem_flatMap.mpr;refine ⟨(a,mask (s.inv==0) a),cl _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),cl _ hb,?_⟩⟩
   by_cases ord:b<a
   · simp only [ord,ite_true] at h ⊢
     obtain ⟨op,hop,h⟩:=List.mem_flatMap.mp h;apply List.mem_flatMap.mpr;refine ⟨op,hop,?_⟩
     by_cases al:d8 full s.words (b5 full op a b)=true
     · simp only [al,ite_true] at h ⊢
       obtain ⟨ka,hka,h⟩:=List.mem_flatMap.mp h;obtain ⟨kb,hkb,rfl⟩:=List.mem_map.mp h;exact kk (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (t7 al) pos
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
def k2 (a b:Nat):List (Nat×Nat)->Nat×Nat
 | []=>(0,0)
 | p :: ps =>
  match Nat.beq p.1 a with
  | true=>k2 a b ps
  | false=>match Nat.beq p.1 b with
   | true=>k2 a b ps
   | false =>
    let (cnt,msk):=k2 a b ps
    (Nat.add cnt 1,Nat.lor p.2 msk)
theorem bk (a b:Nat) (ds:List (Nat×Nat)):k2 a b ds=((rest ds a b).length,k9 (rest ds a b)):=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have ha:(p.1 != a) = !Nat.beq p.1 a:=rfl;have hb:(p.1 != b) = !Nat.beq p.1 b:=rfl;simp only [rest] at ih;simp only [k2,rest,List.filter_cons,ha,hb]
  cases Nat.beq p.1 a with
  | true=>simpa using ih
  | false =>
   cases Nat.beq p.1 b with
   | true=>simpa using ih
   | false =>
    simp only [Bool.not_false,Bool.and_self,ite_true,List.length_cons,k9,List.foldr_cons];rw [ih];rfl
def bl (pred:Bool) (x:Nat):=match pred with | true=>x | false=>0
theorem fh (pred:Bool) (x:Nat):bl pred x=w4 pred x:=by cases pred <;> rfl
def jk (n:Nat) (a b:Nat) (ka kb:Bool) :=
 Nat.add (Nat.add (Nat.add n 1) (ka&&(!Nat.beq a b||kb)).toNat) (kb && !Nat.beq a b).toNat
theorem gy (n a b:Nat) (ka kb:Bool):jk n a b ka kb=n8 n a b ka kb:=rfl
def v1 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 Nat.lor (Nat.lor (Nat.lor base zmask) (bl ka amask)) (bl kb bmask)
theorem cr (base zmask amask bmask:Nat) (ka kb:Bool):v1 base zmask amask bmask ka kb=k3 base zmask amask bmask ka kb:=by
 simp only [v1,k3,fh]; rfl
def v6:List (Bool×Bool):=[(false,false),(false,true),(true,false),(true,true)]
def x6:List (Bool×Bool):=[(false,false),(true,true)]
theorem cx:v6=s2:=rfl
theorem dn:x6=r2:=rfl
def k4 (st:Nat) (ws:List Nat) (bin inv tlen base zm:Nat) (a b:Nat×Nat) (z:Nat) (nd:Bool):List (Bool×Bool)->List State
 | []=>[]
 | k :: ks =>
  match nd&&Nat.blt (Nat.add bin 1) (jk tlen a.1 b.1 k.1 k.2) with
  | true=>k4 st ws bin inv tlen base zm a b z nd ks
  | false =>
   match Nat.beq (Nat.land st (v1 base zm a.2 b.2 k.1 k.2)) st with
   | false=>k4 st ws bin inv tlen base zm a b z nd ks
   | true=>⟨gh ws z a.1 b.1 k.1 k.2,bin,inv⟩ :: k4 st ws bin inv tlen base zm a b z nd ks
theorem dw (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):k4 c4.b9 ws bin inv (rest ds a.1 b.1).length (k9 (rest ds a.1 b.1)) (mask (inv==0) z) a b z (b2 ws) pairs=q9 ws bin inv ds a b z pairs:=by
 induction pairs with
 | nil=>rfl
 | cons k ks ih =>
  simp only [k4,q9,List.filterMap_cons,gy,cr,dc] at ih ⊢
  cases h1:(b2 ws&&Nat.blt (bin+1) (n8 (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
  | true=>simpa [h1] using ih
  | false =>
   have hne:((c4.b9&&&k3 (k9 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2) != c4.b9) =
    !Nat.beq (Nat.land c4.b9 (k3 (k9 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.b9:=rfl
   cases h2:Nat.beq (Nat.land c4.b9 (k3 (k9 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.b9 with
   | false =>
    simp only [h2,hne,Bool.not_false,ite_true];exact ih
   | true =>
    simp only [h2,hne,Bool.not_true];exact congrArg _ ih
def x8 (st:Nat) (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (nd:Bool) (pairs:List (Bool×Bool)):List State :=
 let (tlen,base):=k2 a.1 b.1 ds;let zm:=jd (Nat.beq inv 0) z
 k4 st ws bin inv tlen base zm a b z nd pairs
theorem db (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):x8 c4.b9 ws bin inv ds a b z (b2 ws) pairs=q9 ws bin inv ds a b z pairs:=by
 simp only [x8,bk,fk];exact dw ws bin inv ds a b z pairs
theorem j8 {st:Nat} {ws:List Nat} {bin inv tlen base zm:Nat} {a b:Nat×Nat} {z:Nat} {nd:Bool} {pairs:List (Bool×Bool)} (hord:b2 ws=true) (hz:z∉ws):∀ t∈k4 st ws bin inv tlen base zm a b z nd pairs,b2 t.words=true:=by
 induction pairs with
 | nil=>intro t ht; cases ht
 | cons k ks ih =>
  intro t ht;simp only [k4] at ht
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
  let cur:=match l2 full ws z with | true=>x8 st ws bin u ds a a z nd x6 | false=>[]
  cur++n1 st ws bin u nd ds rest
theorem df (ws:List Nat) (bin u:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):n1 c4.b9 ws bin u (b2 ws) ds xs=xs.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then q9 ws bin u ds a a z r2 else []):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih =>
  show (match l2 full ws (p7 full a.1) with
   | true=>x8 c4.b9 ws bin u ds a a (p7 full a.1) (b2 ws) x6
   | false=>[])++n1 c4.b9 ws bin u (b2 ws) ds rest =
   (if d8 full ws (b6 full a.1) then q9 ws bin u ds a a (b6 full a.1) r2 else []) ++
   rest.flatMap (fun a=>let z:=b6 full a.1; if d8 full ws z then q9 ws bin u ds a a z r2 else [])
  rw [dv,m4,dn,db,ih]
  cases d8 full ws (b6 full a.1) <;> rfl
theorem s4 {st:Nat} {ws:List Nat} {bin u:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈n1 st ws bin u nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [n1,List.mem_append] at ht
  cases ht with
  | inl h1 =>
   cases hal:l2 full ws (p7 full a.1) with
   | false=>simp [hal] at h1
   | true =>
    simp only [hal] at h1;rw [m4] at hal;exact j8 hord (m6 hal) t h1
  | inr h2=>exact ih t h2
def n6 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)) (a:Nat×Nat):List (Nat×Nat)->List State
 | []=>[]
 | b :: rest =>
  match Nat.blt b.1 a.1 with
  | false=>n6 st ws b1 inv nd ds a rest
  | true =>
   let z0:=r5 full false a.1 b.1
   let c0:=match l2 full ws z0 with | true=>x8 st ws b1 inv ds a b z0 nd v6 | false=>[]
   let z1:=r5 full true a.1 b.1
   let c1:=match l2 full ws z1 with | true=>x8 st ws b1 inv ds a b z1 nd v6 | false=>[]
   c0++c1++n6 st ws b1 inv nd ds a rest
theorem fr (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (a:Nat×Nat) (xs:List (Nat×Nat)):n6 c4.b9 ws b1 inv (b2 ws) ds a xs=xs.flatMap (fun b=>if b.1 < a.1 then g1.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d8 full ws z then q9 ws b1 inv ds a b z s2 else []) else []):=by
 induction xs with
 | nil=>rfl
 | cons b rest ih =>
  simp only [n6,List.flatMap_cons,ih]
  cases hlt:Nat.blt b.1 a.1 with
  | false =>
   have hnlt:¬(b.1 < a.1):=fun h=>Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
   simp [hnlt]
  | true =>
   have hlt':b.1 < a.1:=y2 hlt;dsimp only
   simp only [hlt',ite_true,g1,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    fm,m4,cx,db]
   cases d8 full ws (b5 full false a.1 b.1) <;> cases d8 full ws (b5 full true a.1 b.1) <;> simp [List.append_assoc]
theorem v9 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} {a:Nat×Nat} (hord:b2 ws=true):∀ t∈n6 st ws b1 inv nd ds a xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons b rest ih =>
  intro t ht;simp only [n6] at ht
  cases hlt:Nat.blt b.1 a.1 with
  | false=>simp only [hlt] at ht; exact ih t ht
  | true =>
   simp only [hlt,List.mem_append] at ht
   rcases ht with (h0 | h1) | h2
   · cases hal:l2 full ws (r5 full false a.1 b.1) with
     | false=>simp [hal] at h0
     | true =>
      simp only [hal] at h0;rw [m4] at hal;exact j8 hord (m6 hal) t h0
   · cases hal:l2 full ws (r5 full true a.1 b.1) with
     | false=>simp [hal] at h1
     | true =>
      simp only [hal] at h1;rw [m4] at hal;exact j8 hord (m6 hal) t h1
   · exact ih t h2
def q0 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest=>n6 st ws b1 inv nd ds a ds++q0 st ws b1 inv nd ds rest
theorem fq (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):q0 c4.b9 ws b1 inv (b2 ws) ds xs=xs.flatMap (fun a=>ds.flatMap (fun b=>if b.1 < a.1 then g1.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d8 full ws z then q9 ws b1 inv ds a b z s2 else []) else [])):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [q0,List.flatMap_cons,fr,ih]
theorem v8 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈q0 st ws b1 inv nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [q0,List.mem_append] at ht
  cases ht with
  | inl h1=>exact v9 hord t h1
  | inr h2=>exact ih t h2
def k5 (s:State):List State :=
 let st:=c4.b9;let nd:=b2 s.words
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
theorem fc (s:State):k5 s=n5 s:=by
 simp only [k5,n5];congr 1
 · cases hs:s.inv with
   | zero=>rfl
   | succ u =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,fs];exact df s.words s.bin u (bank (u==0) s.words) (bank (u==0) s.words)
 · cases hs:s.bin with
   | zero=>rfl
   | succ b1 =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,fs];exact fq s.words b1 s.inv (bank (s.inv==0) s.words) (bank (s.inv==0) s.words)
theorem hf {s:State} (pos:c2 full b4 s):y0 b4 s=true\/∃ t∈k5 s,c2 full b4 t:=by
 rw [fc];exact jl pos
theorem s9 {s:State} (hord:b2 s.words=true):∀ t∈k5 s,b2 t.words=true:=by
 intro t ht;simp only [k5,List.mem_append] at ht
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
namespace g2
open c3 b7 g8.f6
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
def h9 (pt:Nat) (pds:List (Nat×Nat)) (s:State) (code:Nat):Bool :=
 let tag:=Nat.land code 3
 match Nat.beq tag 1 with
 | true=>c4.l7 pt pds s.words (Nat.shiftRight code 2) s.bin
 | false =>
  match Nat.beq tag 3 with
  | true=>c4.l8 pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
   let p2:=Nat.shiftLeft 1 s.inv;let rs:=y6 (Nat.add p2 p2) (Nat.shiftRight code 2)
   x1 full s.words (rs.headD 0) rs.tail&&Nat.ble p2 (j4 b4 (rs.headD 0) rs.tail)
theorem f9 {pds:List (Nat×Nat)} {s:State} {code:Nat} (hv:c4.g7 pds) (hnd:b2 s.words=true) (pass:h9 c4.c5 pds s code=true):¬c2 full b4 s:=by
 unfold h9 at pass;dsimp only at pass
 split at pass
 · exact c4.s8 hv hnd pass
 · split at pass
   · exact c4.t1 hv hnd pass
   · rintro ⟨b,u,_,ufit,run⟩
     obtain ⟨chain,high⟩:=Bool.and_eq_true_iff.mp pass
     have hp2:Nat.shiftLeft 1 s.inv=2^s.inv:=by
      change 1<<<s.inv=2^s.inv;simp [Nat.shiftLeft_eq]
     rw [gj,hp2] at chain;rw [s5,hp2] at high;have lo:=kf high;have hi:=m9 run chain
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
   simp only [n2,Bool.and_eq_true] at h;rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def q5 (o:Option State) (t:State):Bool :=
 match o with
 | none=>false
 | some s=>Nat.beq s.bin t.bin&&Nat.beq s.inv t.inv&&n2 s.words t.words
theorem ct {o:Option State} {t:State} (h:q5 o t=true):o=some t:=by
 cases o with
 | none=>simp [q5] at h
 | some s =>
  simp only [q5,Bool.and_eq_true] at h;have hb:=Nat.eq_of_beq_eq_true h.1.1;have hu:=Nat.eq_of_beq_eq_true h.1.2;have hw:=dx h.2
  cases s; cases t; simp_all
def g9 (pt:Nat) (pds:List (Nat×Nat)) (syms:T8) (next:Nat->Option State) (split ebits emask:Nat):List State->Nat->Nat->Option (Nat×Nat)
 | [],s,prev=>some (s,prev)
 | t :: ts,s,prev =>
  match Nat.beq (Nat.land s 1) 0 with
  | true =>
   match h9 pt pds t prev with
   | true=>g9 pt pds syms next split ebits emask ts (Nat.shiftRight s 1) prev
   | false=>none
  | false =>
   match Nat.beq (Nat.land s 2) 0 with
   | true =>
    let h:=T8.get syms (Nat.land (Nat.shiftRight s 2) 3)
    match h9 pt pds t h with
    | true=>g9 pt pds syms next split ebits emask ts (Nat.shiftRight s 4) h
    | false=>none
   | false =>
    match Nat.beq (Nat.land s 4) 0 with
    | true =>
     let h:=T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 3) 7))
     match h9 pt pds t h with
     | true=>g9 pt pds syms next split ebits emask ts (Nat.shiftRight s 6) h
     | false=>none
    | false =>
     match Nat.beq (Nat.land s 8) 0 with
     | true =>
      let h:=T8.get syms (Nat.add 12 (Nat.land (Nat.shiftRight s 4) 31))
      match h9 pt pds t h with
      | true=>g9 pt pds syms next split ebits emask ts (Nat.shiftRight s 9) h
      | false=>none
     | false =>
      match Nat.beq (Nat.land s 16) 0 with
      | true =>
       let h:=T8.get syms (Nat.add 44 (Nat.land (Nat.shiftRight s 5) 63))
       match h9 pt pds t h with
       | true=>g9 pt pds syms next split ebits emask ts (Nat.shiftRight s 11) h
       | false=>none
      | false =>
       let r:=Nat.shiftRight s 5;let code:=Nat.land r emask;let tail:=Nat.shiftRight r ebits
       match Nat.blt code split with
       | true =>
        match q5 (next code) t with
        | true=>g9 pt pds syms next split ebits emask ts tail prev
        | false=>none
       | false =>
        let h:=T8.get syms (Nat.add 108 (Nat.sub code split))
        match h9 pt pds t h with
        | true=>g9 pt pds syms next split ebits emask ts tail h
        | false=>none
theorem cd {pds syms next split ebits emask ts s prev rest} (hv:c4.g7 pds) (hord:∀ t∈ts,b2 t.words=true) (later:∀ i t,next i=some t->¬c2 full b4 t) (ok:g9 c4.c5 pds syms next split ebits emask ts s prev=some rest):∀ t∈ts,¬c2 full b4 t:=by
 induction ts generalizing s prev with
 | nil=>simp
 | cons t ts ih =>
  have ht_ord:b2 t.words=true:=hord t (List.mem_cons_self ..)
  have hts_ord:∀ z∈ts,b2 z.words=true:=fun z hz=>hord z (List.mem_cons_of_mem _ hz)
  simp only [g9] at ok
  split at ok
  · split at ok
    · rename_i hcut
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h=>subst h; exact f9 hv ht_ord hcut
      | inr tail=>exact ih hts_ord ok _ tail
    · cases ok
  · split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h=>subst h; exact f9 hv ht_ord hcut
        | inr tail=>exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h=>subst h; exact f9 hv ht_ord hcut
          | inr tail=>exact ih hts_ord ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h=>subst h; exact f9 hv ht_ord hcut
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
        · split at ok
          · split at ok
            · rename_i hcut
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h=>subst h; exact f9 hv ht_ord hcut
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
                | inl h=>subst h; exact f9 hv ht_ord hcut
                | inr tail=>exact ih hts_ord ok _ tail
              · cases ok
theorem fg {pds syms next split ebits emask s code prev rest} (hv:c4.g7 pds) (hnd_s:b2 s.words=true) (past:∀ i t,next i=some t->¬c2 full b4 t) (hnd:y0 b4 s=false) (ok:g9 c4.c5 pds syms next split ebits emask (dd.k5 s) code prev=some rest):¬c2 full b4 s:=by
 intro run
 rcases dd.hf run with terminal | ⟨t,mem,r⟩
 · rw [terminal] at hnd; cases hnd
 · exact cd hv (dd.s9 hnd_s) past ok t mem r
end g2
namespace g2
open c3
def jh (dictionary:T8):Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>match Nat.beq v 0 with | true=>[] | false=>T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: jh dictionary k (Nat.shiftRight v 9)
def cz:List Nat->List Nat->List Nat
 | [],acc=>acc
 | w :: ws,acc=>m1 w (cz ws acc)
def fp (dict:T8) (total code:Nat):State :=
 let u:=Nat.land code 7;let xs:=c8 h7 (Nat.land (Nat.shiftRight code 3) 63)++jh dict 6 (Nat.shiftRight code 9)
 ⟨cz xs [],Nat.sub total u,u⟩
def h4 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬c2 full b4 t
theorem A {bank start a b} (x:h4 bank start a) (y:h4 bank (start+a) b):h4 bank start (a+b):=by
 intro i lo hi
 by_cases cut:i < start+a
 · exact x i lo cut
 · exact y i (by omega) (by omega)
theorem jb (_i:Nat) (_t:State) (h:(none:Option State)=some _t):¬c2 full b4 _t:=by contradiction
end g2
namespace g2
open c3 b7
def jg (pages:T8) (width i:Nat) :=
 let word:=T8.get pages (Nat.shiftRight i 4)
 Nat.land (Nat.shiftRight word (Nat.mul width (Nat.land i 15))) (Nat.sub (Nat.shiftLeft 1 width) 1)
def d5 (dict:T8) (total n width:Nat) (pages:T8) (i:Nat):Option State :=
 match Nat.blt i n with | true=>some (fp dict total (jg pages width i)) | false=>none
def x0 (pt:Nat) (syms:T8) (bank next:Nat->Option State) (split ebits emask:Nat):Nat->Nat->Nat->Nat->Bool
 | _,0,_,_=>true
 | start,len+1,code,prev =>
  match bank start with
  | none=>false
  | some s =>
   match y0 b4 s with
   | true=>false
   | false =>
    match b2 s.words with
    | false=>false
    | true =>
     match g9 pt (c4.c7 s.words) syms next split ebits emask (dd.k5 s) code prev with
     | none=>false
     | some (rest,prev')=>x0 pt syms bank next split ebits emask (start+1) len rest prev'
def l0 (book:fy) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x0 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code (T8.get book.symbols 0)
theorem fb {syms bank next split ebits emask len start code prev} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:x0 c4.c5 syms bank next split ebits emask start len code prev=true):h4 bank start len:=by
 induction len generalizing start code prev with
 | zero=>intro i lo hi; omega
 | succ n ih =>
  simp only [x0] at pass
  cases e:bank start with
  | none=>simp [e] at pass
  | some t =>
   rw [e] at pass;dsimp only at pass
   cases hnd:y0 b4 t with
   | true=>simp [hnd] at pass
   | false =>
    rw [hnd] at pass;dsimp only at pass
    cases hord:b2 t.words with
    | false=>simp [hord] at pass
    | true =>
     rw [hord] at pass;dsimp only at pass
     cases he:g9 c4.c5 (c4.c7 t.words) syms next split ebits emask (dd.k5 t) code prev with
     | none=>simp [he] at pass
     | some p =>
      rcases p with ⟨rest,prev'⟩
      rw [he] at pass;dsimp only at pass;intro i lo hi z get
      by_cases eq:i=start
      · subst i
        rw [e] at get;exact Option.some.inj get▸fg (c4.cf t.words) hord later hnd he
      · exact ih pass _ (by omega) (by omega) _ get
theorem d4 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:l0 book bank next split ebits start len code=true):h4 bank start len :=
 fb later pass
theorem d3 {dict total n width pages} (safe:h4 (d5 dict total n width pages) 0 n):∀ i t,d5 dict total n width pages i=some t->¬c2 full b4 t:=by
 intro i t get
 cases h:Nat.blt i n with
 | true =>
  have hlt:=y2 h
  exact safe i (by omega) (by omega) _ get
 | false=>simp [d5,h] at get
end g2
end jm
open jm jm.c3 jm.g2
namespace w2
abbrev f8 (a b c d e g h i:Nat):T8:=N (L a) (L b) (L c) (L d) (L e) (L g) (L h) (L i)
abbrev q (w:List Nat):T8:=L (p w)
abbrev q8 (a b c d e g h i:List Nat):T8:=N (q a) (q b) (q c) (q d) (q e) (q g) (q h) (q i)
def B:fy:=⟨[],(N (N (f8 0x13 0x127 0x504380 0xbae9a0 0x1d 0 0 0) (f8 0x203 0x2482104 0x323 0x3288300 0x1bb 0 0 0) (f8 0x20b 0x14b 0x5f 0x1b3 0x1754550 0 0 0) (f8 0x143 0x11f 0x3144504 0x396d344 0x3451080 0 0 0) (f8 0x1758608 0x313 0x7b 0x506100 0xe7d758 0 0 0) (f8 0x8b 0x197 0x85 0x3080300 0 0 0 0) (f8 0x243 0x307 0x1259754 0x11d 0 0 0 0) (f8 0x233 0xd 0x1ab 0xfb8400 0 0 0 0)) (N (f8 0xb 0x283 0x659268 0xc21868 0x91 0 0 0) (f8 0x10b 0x97 0x3082450 0x3554400 0x26b 0 0 0) (f8 0x83 0x73 0x119 0x247 0x2382450 0 0 0) (f8 0x8f 0x2104308 0x19 0x3dfb450 0x35 0 0 0) (f8 0x4b 0xaf 0x10d 0xe28b6c 0x2451344 0 0 0) (f8 0x123 0x287 0xdb 0x3080304 0 0 0 0) (f8 0x93 0x3554504 0x1345080 0x167 0 0 0 0) (f8 0x193 0xe7 0x205 0xfeb080 0 0 0 0)) (N (f8 0x23 0x1a3 0x209 0xfba480 0xb1 0 0 0) (f8 0x43 0x67 0x3451000 0x3659268 0x555358 0 0 0) (f8 0x33 0x263 0x12f 0x404380 0x23acb28 0 0 0) (f8 0x2b 0x443 0x49 0x61 0x45 0 0 0) (f8 0x403 0xcf 0x1a7 0xfae180 0x33ef964 0 0 0) (f8 0x133 0x483 0xf3 0x32eb8a0 0 0 0 0) (f8 0xcb 0x608304 0x2388300 0x191 0 0 0 0) (f8 0x413 0x18f 0x29ac308 0x175b450 0 0 0 0)) (N (f8 0x1754504 0x57 0x217 0x2181050 0xb9 0 0 0) (f8 0x213 0x117 0x105 0x3965800 0xb28eb8 0 0 0) (f8 0xc3 0x2f 0x609268 0x2180300 0x2554400 0 0 0) (f8 0x47 0x2182450 0xbb 0xc1 0xfb 0 0 0) (f8 0x10f 0xd3 0x23b 0x1754400 0x3451344 0 0 0) (f8 0xc7 0xf7d750 0x14f 0x71 0 0 0 0) (f8 0x303 0xeba480 0x2544504 0x1b1 0 0 0 0) (f8 0x147 0x3451044 0x25 0x238a180 0 0 0 0)) (N (f8 0x103 0x12b 0x253 0x2183044 0xc9 0 0 0) (f8 0xf6d344 0x1c3 0x28b 0x15 0xb6d350 0 0 0) (f8 0x7 0x1759268 0xb7 0x2451044 0x26baca0 0 0 0) (f8 0x113 0x5b 0x137 0xdf 0x15f 0 0 0) (f8 0x27 0xf7d758 0x1757450 0x2101050 0x3459268 0 0 0) (f8 0x53 0x3659754 0x16b 0x77 0 0 0 0) (f8 0x21b 0x3082104 0x2cb8608 0x1c7 0 0 0 0) (f8 0x207 0xd7 0x199 0x2cba688 0 0 0 0)) (N (f8 0x1b 0x9f 0x1345068 0x2183450 0xeb 0 0 0) (f8 0x63 0x9b 0x293 0x129 0xf7d744 0 0 0) (f8 0xf 0xb6d344 0x157 0x2dba480 0x2c70400 0 0 0) (f8 0x187 0x1869208 0x2a3 0x15b 0x177 0 0 0) (f8 0xbae180 0x163 0x1759244 0x2183050 0x3c71868 0 0 0) (f8 0x1345050 0x31 0x189 0x89 0 0 0 0) (f8 0x1208304 0x3659344 0x2db8400 0x308400 0 0 0 0) (f8 0x4f 0x6b 0x1cb 0x3155758 0 0 0 0)) (N (f8 0x3145000 0xe3 0x8d 0x23ae9a0 0xef 0 0 0) (f8 0x183 0x309268 0x40b 0x185 0x136f964 0 0 0) (f8 0x11b 0x20f 0x2c3 0x3458608 0x3082144 0 0 0) (f8 0x3450400 0x22b 0x1359268 0x273 0x25b 0 0 0) (f8 0x18b 0x37 0x29 0x26b8c20 0x3cfb658 0 0 0) (f8 0x504308 0x99 0x506180 0x9d 0 0 0 0) (f8 0xa7 0xab 0x3f 0x555758 0 0 0 0) (f8 0x423 0x153 0x401068 0x3555758 0 0 0 0)) (N (f8 0x87 0x343 0xb3 0x2659344 0x19f 0 0 0) (f8 0x107 0x19b 0x306180 0x18d 0x1751000 0 0 0) (f8 0x223 0x30b 0x304450 0x3965868 0x3145080 0 0 0) (f8 0xa3 0x13b 0x3658608 0x603 0xb6d358 0 0 0) (f8 0x3b 0x109 0x6f 0x3051044 0 0 0 0) (f8 0x17 0x24b 0xf6d358 0x115 0 0 0 0) (f8 0x1f 0x1269820 0x173 0x659344 0 0 0 0) (f8 0x1345000 0x227 0xbae388 0x3c70400 0 0 0 0)))⟩
def E:T8:=(N (N (f8 0xcc00cc00cc00cc00 0xfafaaaaafafaaaaa 0x777700007777 0xeeeeeeeeeeeecccc 0xffff3333ffff 0xfffffcfcfffffcfc 0xff00ff00ff00f000 0) (f8 0xf0f0f0f0f0f0f0f 0xaaaaa0a0aaaaa0a0 0xffffffffdddddddd 0xffaa0000ffaa0000 0x33333333ffffffff 0xfffffffffcf00000 0xffffffff0d0d0d0d 0) (f8 0xfffffffff0f0f0f0 0x2222222222222222 0x33333333 0xffff888888888888 0xaaaaa0a0aaaa0000 0xf0f0ffff 0 0) (f8 0x3333333333333333 0xcc00cc0000000000 0xaaaaffff8888ffff 0xffffffffff000000 0xcccc8888cccc0000 0x10133330505ffff 0 0) (f8 0x505ffff0505ffff 0xfffffffff0f00000 0xffffffffcccc0000 0xcc00cc00cc00ff00 0xf0f0f0f0f0f0ffff 0x505373705053737 0 0) (f8 0xdddddddddddddddd 0xf0f00000f0f0000 0xcccccccc04040404 0xfff0f0f0fff0f0f0 0xfafafa00fafa0000 0xaaaaa8a8aaaaa8a8 0 0) (f8 0xff00ff0000000000 0xf5f5f5f5f5f5f5f5 0xffffffff88880000 0xfafa 0xfcfcfcfc00000000 0xcccccccc0000ffff 0 0) (f8 0xcccccccc 0xffff0000aaaa0000 0x505070705050707 0xa0a00000a0a 0xffffaaaacccc8888 0xf0f0f0f00000ffff 0 0)) (N (f8 0xffff0000ffff 0xfafafafaf0f0f0f0 0xaaaafafaaaaafafa 0xfafaf8f8fafaf8f8 0xff00ff00ffffff 0xffffffff00000f0f 0xff00ff33ff00ffff 0) (f8 0xffff 0xffffaaaaffff0000 0xffffffffffff0505 0xffaaff00aaaa0000 0x555555555555ffff 0xffffffffffaa0000 0xffffffffa8a8a8a8 0) (f8 0xfffffafaffff0000 0xf0f0fffff0f0ffff 0x33773377 0xffffeeeeffff0000 0xaaaaaaaa88880000 0xf3f3f3f3 0 0) (f8 0xfffffffffafa0000 0xffffcc00ffffcc00 0xcc000000cc000000 0xfffffffffff00000 0xcccccccc88880000 0x10501050105ffff 0 0) (f8 0xaaaaaaaaaaaa0000 0xee00ee00ee00ee00 0xffffffffffff8888 0xcccccccceeeeeeee 0xf2f2f2f2f2f2f2f2 0x50537370505ffff 0 0) (f8 0xc8c8c8c8c8c8c8c8 0xfaaafaaafaaafaaa 0xccccccccccccffff 0xffff3333ffff3333 0xfafafafafafaf8f8 0xaaaaaaaaa8a8a8a8 0 0) (f8 0xeeaaeeaaeeaaeeaa 0xfc00fc00fc00fc00 0x7777 0x7070707 0xfcfcfcfcfcfc0000 0xccccffff0000ffff 0 0) (f8 0xffffffff0000ffff 0xa0a0a0a0a0a0a0a 0x5050555550505555 0xfff00000fff 0xffffaaaaffff8888 0xfafac800fafac800 0 0)) (N (f8 0xfafafafafafafafa 0xfafafafaaaaaaaaa 0xeeee0000eeee0000 0xfafafafaaaaa0000 0x505000005050000 0xffffffff05050000 0xffffccccaaaa8888 0) (f8 0xfafafafa00000000 0xffffffff05050f0f 0xff0000ffff 0xffaaffaacc88cc88 0x55555f5f55555f5f 0x55ffff 0xffffffffaaaa8888 0) (f8 0xffffffff 0xffffffff33333333 0x55555555 0xfffff0f0fafaf0f0 0xaaaaafafaaaa0f0f 0x3030000ffff 0 0) (f8 0xeeeeeeeeeeeeeeee 0xffffffff0f0f0f0f 0xccccfcfcccccfcfc 0xf0f 0xccccccccc0c0c0c0 0x10533ff010533ff 0 0) (f8 0x50505050505ffff 0xfafafafaf8f8f8f8 0x22222222 0xccccccccffffffff 0xf8f8f8f888888888 0x50537ff050537ff 0 0) (f8 0xcc00cc00cc000000 0xfafafafafafaaaaa 0xeaeaeaeaeaeaeaea 0xffffa0a0ffffa0a0 0xfafafafafafaffff 0xaaaaaaaaaaaaa0a0 0 0) (f8 0xff00ff00ff00ff 0xfffff0f0ffff0000 0x5050f0f 0x3333ffff 0xfefeccccfafa0000 0xcd05ffffcd05ffff 0 0) (f8 0x505ffff 0xfefafefafefafefa 0x888888888888ffff 0x11110000ffff 0xffffc0c0ffffc0c0 0xfafac8c8fafac8c8 0 0)) (N (f8 0xffffffffffff0000 0xaaaaaaaa00000000 0xff00cc00ff00cc00 0xfafafafac8c8c8c8 0x505050505050707 0xffffffff0c0c0c0c 0xfffff0f000000000 0) (f8 0xffffffffcccccccc 0xcc00ffffcc00ffff 0xc0c0c0c0c0c0c0c 0xfff00000fff00000 0x8888000088880000 0x105ffff 0xffffffffaaaaa0a0 0) (f8 0xffffffffaaaaaaaa 0x33330000ffff 0xaaaaaaaa 0xffffffff8888cccc 0xaaaaeeeeaaaaeeee 0xf0f55555f5f 0 0) (f8 0xffffffffaaaa0000 0x7777777777777777 0xeeeeeeeeeeee0000 0xf0f0f0f00000000 0xccccffffcccccccc 0x105ffff0105ffff 0 0) (f8 0xfcfcfcfcfcfcfcfc 0xffff0f0fffff0f0f 0xf0f0000ffff 0xeeeeeeeeeeeeaaaa 0xfaaa0000faaa0000 0x505ffff5555ffff 0 0) (f8 0xcccccccccccc0000 0xfff0fff0fff0fff0 0xeeeeccccaaaa0000 0xffffffff05050707 0xfafaffff0000ffff 0xaaaaaaaafafafafa 0 0) (f8 0x505050505050505 0x33ff0000ffff 0x77770000 0x37373737 0xfefefefefefe0000 0xcdcdcfcfcdcdcfcf 0 0) (f8 0x5555ffff 0xff00cc00ff000000 0x8888cccc8888cccc 0x3f3f00003f3f 0xffffcccc00000000 0xfcf0cc00fcf0cc00 0 0)) (N (f8 0x8888888888888888 0xfffffafafffff0f0 0xff00fa00ff000000 0xfefa0000fefa0000 0x505050537373737 0xffffffff77770000 0xfffff0f0aaaaa0a0 0) (f8 0xfafa0000fafa0000 0xa0a0a0a0a0a0a0a0 0x1111111111111111 0xfff0fff0fff00000 0x888888888888cccc 0x1111ffff 0xffffffffeeeecccc 0) (f8 0xaaaaaaaa88888888 0xcccccccc88888888 0xf0fffff0f0fffff 0xffffffffa0a0a0a0 0xaaaaffff8888cccc 0x333355557777 0 0) (f8 0xf0f00000f0f00000 0xcc00cc00cc00ffff 0xfafafffffafaffff 0x3333333300000000 0xcececececececece 0x202020202020202 0 0) (f8 0xfafafafa88888888 0xffff00000000 0xcccc0000cccc 0xf0f0f0f0ffffffff 0xfafa0000aaaa0000 0xf0f0f0fffffffff 0 0) (f8 0x5050000ffff 0xffff8888ffff8888 0xeeeecccceeeecccc 0xffffffff0f0f0000 0xfafafffffafa0000 0xaaaabbbbaaaaffff 0 0) (f8 0x505050577777777 0x5555555577777777 0xc8c8c8c8 0x5050f0f0 0xffaaffaaffaa0000 0xeeeee0e0eeeee0e0 0 0) (f8 0xfafafafa 0xffff000000000000 0xaaaa0f0faaaa0f0f 0x555500007777 0xfffff000fffff000 0xfcfcccccfcfccccc 0 0)) (N (f8 0xfffff0f0fffff0f0 0xffffff00ffff0000 0xffffccccffffcccc 0xfefafefafefa0000 0x50505055555ffff 0xffffffff8888ffff 0xfffffafaffffaaaa 0) (f8 0xfafafafafafa0000 0xf0f0f0f0f0f00000 0x4444444444444444 0xffff0000cccc0000 0x8888aaaa88888888 0x55555f5f 0xffffffffffffcccc 0) (f8 0xff00ff00ff000000 0x8888ffff8888ffff 0x5555505055555050 0xffffffffc0c0c0c0 0xaaaaffffaaaa0000 0xcccc00000000 0 0) (f8 0xfafafafafafaf0f0 0xffaaffaaffaaffaa 0xfefefefefefefefe 0xa8a8a8a8a8a8a8a8 0xecececececececec 0x50505ff0505ffff 0 0) (f8 0xaaaaffffaaaaffff 0xc0c0c0c0c0c0c0c0 0xffff5555ffff 0xfcfcf0f0fcfcf0f0 0xfafac8c8fafa0000 0x3131313131313131 0 0) (f8 0xffffffff05050505 0xffffffffcc88cc88 0xeeeeeeee00000000 0xfffffffffcfcfcfc 0xfcf00000fcf00000 0xaaaafafaaaaa0000 0 0) (f8 0x5555000055550000 0xaaaaaaaaaaaaffff 0xf0f05050f0f 0x7777ffff 0xffaaffaaffaaaaaa 0xeeeeececeeeeecec 0 0) (f8 0xf0f0f0f000000000 0xfffffffffafaf0f0 0xaaaaaaaaa0a0a0a0 0x555533337777 0xfffffcf0fffff0f0 0xfefacc00fefacc00 0 0)) (N (f8 0xf0f00000f0f 0x33ff33ff33ff33ff 0xffffffff22222222 0xff00ff00cc000000 0x505ffff00000000 0xffffffffeeee0000 0xffffffff05053737 0) (f8 0xaaaa0000aaaa0000 0xff000000ff000000 0xbbbbbbbbbbbbbbbb 0xffff0000f0f00000 0x8888ffff88888888 0x55557777 0 0) (f8 0xfafaf0f0fafaf0f0 0xfcf0fcf0fcf0fcf0 0x5555ffff5555ffff 0xffffffffc8c8c8c8 0xcc00cf0fcc00cf0f 0x10101010101ffff 0 0) (f8 0x5050f0f05050f0f 0xfffffffffafafafa 0xffffffff0505ffff 0xaaaa8888aaaa0000 0xeeaaeeaacc88cc88 0x5050f0f00000000 0 0) (f8 0xffffaaaaffffaaaa 0x72727272 0xcc00cd05cc00ffff 0xfdfdfdfdfdfdfdfd 0xfafaf0f000000000 0x88888a8a88888a8a 0 0) (f8 0xf0f00000f0f0 0x505050507070707 0xeeeeeeeecccccccc 0xfffffffffefa0000 0xfcf0fcf0fcf00000 0xafaf0f0fafaf0f0f 0 0) (f8 0xcccc0000cccc0000 0xafafaaaaafafaaaa 0x777777777777 0x30f0000030f 0xfff0fff0fff0f0f0 0xeeeeeeeeeeeeffff 0 0) (f8 0xffffcc00ffff0000 0xf0f0f0f 0xaaaaaaaaaaaa8888 0x5f5f00005f5f 0xfffffcf0fffffcf0 0xfefef0f0fefef0f0 0 0)) (N (f8 0xffffffff88888888 0xcc88cc88cc88cc88 0xffffffff55555555 0xff00ff00ff00ffff 0xd0d0d0d0d0d0d0d 0xfffffffff8f8f8f8 0xffffffff07070707 0) (f8 0x5555555555555555 0xfffffafafffffafa 0xf3f3f3f3f3f3f3f3 0xffff0000fafa0000 0xaaaa8888aaaa8888 0x57575757 0 0) (f8 0x77777777 0x50500000f0f 0xaaaaafafaaaaafaf 0xffffffffeeeeeeee 0xcc88cc88cc888888 0x1010f0f01010f0f 0 0) (f8 0xcccccccc00000000 0x33ff000033ff 0xffffffffcc000000 0xcc00cc00cc00cccc 0xeeeeaaaacccc0000 0x5050f0f5555ffff 0 0) (f8 0xffffccccffff0000 0x55550000ffff 0xccc0ccc0ccc0ccc0 0xfefefcfcfefefcfc 0xfafaf0f0aaaa0000 0xaaaa0a0aaaaa0a0a 0 0) (f8 0x505050505050f0f 0xeeeeeeeeaaaaaaaa 0xf000f000f000f000 0xfffffffffffff0f0 0xfcfc0000fcfc0000 0xafafafafafafafaf 0 0) (f8 0xf8f8f8f8f8f8f8f8 0xff00ff00cc00cc00 0x303030303030303 0x30f00000f0f 0xffff0000fffffafa 0xf0f0c000f0f0c000 0 0) (f8 0xffffffffcc00cc00 0xf0f0f0f0 0xeeaa0000eeaa0000 0xffff0505ffff 0xfffffcfcffff0000 0xff00ff00fc00fc00 0 0)))
def p10u3d0:=d5 E 13 1 9 (L 0x1fb)
def p10u3d1:=d5 E 12 25 15 (N (q [0x77727ec3fd8,0xbfb6ff69fe937d05,0xfa0af59ee89fd13d,0xa67f4cfa90fd21f2]) (q [0x9,0xfbfbf68fee0fd99f,0xb53f6efec6fd9ffb]) Z Z Z Z Z Z)
def p10u3d2:=d5 E 11 214 26 (N (N (q [0x1004fe44,0x13d904087c8f821,0xf211087c88021f20,0xc087ca2021f21d08,0x7c81821f2101b7c8,0x421b224087c9c42,0x1f210477c8a421f2]) (q [0x4015e84,0x405fa20017e83005,0xfa14017e874057a0,0x6015e83c057a0101,0x6e89005fa03017e8,0x5ffa00297e8140,0x5fa1b017e8014bfa]) Z Z Z Z Z Z) (N (q [0xc087e85,0x21f200447e87421,0xfa06087e83c21f20,0x1b7e80421ba2408,0x7e80c21f20038fe8,0x1421f21b087c8011,0xdfa0014fe84005f9]) (q [0x1cfe80,0x1c7fa004a7e87426,0xfa0609be83c26fa0,0x109ae89026fa0309,0xbe84d00fae509be8,0x1426fa1b09be84c7,0x2fae309be84d28fa]) Z Z Z Z Z Z) (N (q [0x3e0cfa84,0x433ea140cfa865bb,0xea530cfa87433ea0,0x60cfa83c33eaea0c,0xfa80c33ea900cfa8,0x64a3ea8f0cfa8102,0x1fa3e087e88021fa]) (q [0x40dfec0,0x11bfa0409be8f826,0xfa1109be88026fa0,0xc09be85026fa0609,0xfe83c27fa0109ee8,0xc27fa00407e801c,0xbfa0509fe86c27fa]) Z Z Z Z Z Z) (N (q [0x140cfe80,0x1bbfa0029fe87433,0xfa060cfe801d5fa0,0x10cea89033ea030c,0xfe80121fa050cfa8,0x6c33ea0028fe8011,0xffa19017e41033ea]) (q [0x1400eec7,0x403bb0600eec008f,0xba005c7e81007fb0,0x6fec1807db0307,0xfcc0c03bb2401f6c,0x69fa0402fec001,0x1fb0102eac00b9fa]) Z Z Z Z Z Z) (N (q [0xc04f685,0x13da096e7696c13,0xda0f04f6824d3da6,0x404f6804139a0504,0xf686c13da0946768,0x24f5da040cfe8443,0x3fa200cfa83033ea]) (q [0x84fe80,0x2bfb0048fe80127,0xfa004afe8100d7b1,0x10376c0093fb0003,0xfe80039fb000bfec,0x2fdb004bfe8100,0x3bb1100eec3003ab]) Z Z Z Z Z Z) (N (q [0x1104f680,0x1b9fa002dfe87413,0xda0604f683c13fa0,0x34fe800c9fa0104,0xee89013da0304f68,0x119fa003d7e8240,0x5f90404f688013da]) (q [0xb6ec,0x45fb00057e802c,0xbfa003ffe80051fb]) Z Z Z Z Z Z) (q [0x17e41,0x67ba3e19ee84467,0xba2019ee83067ba1,0x419ee87467ba0619,0xee83c67ba2419ee8,0xc67ba0519ee86c6,0x7ba0404fe8f813da]) (q [0x137e80,0x827f93e015e84405,0x7a20015e830057a1,0x4015e804053a2401,0x5e80c057a0217de9,0x48057a05015e86c0,0x57a0252de898057a]))
def p10u3d3:=d5 E 10 438 35 (N (N (q [0x40084364220,0x1086c8300210d144,0x421b21d0084364,0xc01086c8042036d,0x9001c46df2710084,0x3640810477c81052,0x10f90022421f21d1,0x4843e40c29087c8a,0x40210d10039c21f2]) (q [0x401867f4005,0x301fe8001a19fd03,0xc33da030086754,0x48030cf28000890f,0xd0201433ea000406,0x7d4081b0cfa80008,0x51fd000010ffa000,0xe947f4000628fe80,0x251d50000245fa]) (q [0x7180bf2000,0x24a7e400000afc80,0x54057a110080a74,0x1801014a85002029,0xd01804053a240180,0xab4020217ce80c04,0x2fad29004053a000,0x400af40205014a80,0xb802bc90098057a]) (q [0x181fb4001,0xc01fcc000697f902,0xc03bb000680776,0xc0300e6c000647d,0xd0000d71da00020d,0x3f40000177e80000,0x2e7d0001869da000,0x78d3e400011a6e80,0x4834ed0001415fa]) Z Z Z Z) (N (q [0x44027b2b61,0x4f64006c09ec88,0x24d3d96408027b2,0x21004e64005209e,0xc8002469d9000b04,0x3640028087c8100c,0x10b90881821d2000,0x825be408101b5c88,0x2036f9060406df2]) (q [0x1049eb34011,0xd04f6800320afc80,0x64fff90014067d4,0x150cfa8100c19b,0xd0881833da002981,0xbf4001903fe41002,0x19d50880433aa140,0x86754005300ea87,0x40219d50300433aa]) (q [0x2e00bf2081,0xb015e8011a02fc80,0x104d7a001009bf4,0xc137e8000226d,0xd0000c4df2040104,0xcf21e0209de40404,0x13dc8180827f9007,0x280bf20a0209fe46,0xc0413fc8000873f9]) (q [0x40300676220,0x600e6c000207dd00,0x108fba000891f74,0xc23ea8002847d,0xd000748fba000311,0xf740000aefe8002c,0x3dd800001dfb000,0x182bf400000d7ec0,0x21fd02018075b]) Z Z Z Z) (N (q [0x3880bf2008,0xe017e4005202fc82,0x4013f93e08027b2,0x5b087e4742009e,0xc8304013d9001b02,0x7f2021004ee49020,0x9ec801c413d9001,0x4827f2081004f648,0x2009ec8604013d9]) (q [0x3b827b4005,0x204f64100209cd06,0x4138a140082734,0xb60104e68041269c,0xd32004139a040282,0x7b4000804f68040a,0x9c50206c13da004,0x6827b20809467680,0x28809ed07824f5d2]) (q [0x1d0080a740c0,0x1014e8017002fc82,0xc057a000680af4,0xc03015680c1e02b,0x90180405ba001a00,0xbf2000117ee80006,0x2fed00010a57a002,0x9007740805015e80,0x1002fd0081405aa]) (q [0x302af4000,0x63ff6800010bfd00,0x100f7a000881fb4,0x4c7e800003cf,0xd000003ffa000b87,0xfb400000ff680002,0xadd00004ffba000,0x85756000148ea80,0x293dd000052bba]) Z Z Z Z) (N (q [0x402843e4000,0x8087c8040a10d102,0x6c21f2000223bf4,0x414fe8000089f,0xd0007453fa00030a,0x7f4002900ea80000,0xe7fd020400579200,0x800bf21810017e40,0x11002fc8084005b9]) (q [0x240480bb2060,0x901764011802fc80,0x1e805f90013027f2,0x3fe4002c09c,0xd0008813da001402,0x7b4001504f680012,0x91ec8002527d9000,0xe027b4009704f641,0x1269ad003b413da]) (q [0x1100af4000,0x23ffe4005002bd00,0x42405f9000a80bf4,0x248fe4000493f,0xc88818055a002480,0xaf4001c015e8002e,0x2bd0005c055a040,0x80a742201016e83,0x202d50a00405ba]) (q [0x1,0x2dd000003ddb000,0x42bf400002a7e80,0x75fd0000147fa]) Z Z Z Z) (N (q [0x60dbf4080,0x1086e8300210d50a,0x421b2004400774,0x3a01086e8180210d,0xd000046dba040184,0x3e4000d087c81806,0x10e90000c6df2030,0x843644803087480,0xe20ff9001c403ba]) (q [0x401827b4005,0xb01f68001a09ed01,0x83c13d2003200fb4,0x60104e6800088cf,0xd0000289fa00079e,0xbe400013d6e80001,0x1dfd020240579110,0x480bb200dc017e43,0xc1202bc8082405b9]) (q [0x684df40c0,0x309b680c1e137901,0x80426ba00098f5f4,0x1ebe89006136,0xd0084d00ba0309a0,0x1b4020509aa81826,0x397d0084c72aa030,0x98e5f402134a2e80,0x1c4137d00058053a]) Z Z Z Z Z) (N (q [0x447867d4001,0x6086e8004410f900,0x4015f90014043f4,0x15087c8002095f,0xc82018217a002484,0x3e400004b7e80020,0x7fc8007021f2000,0xb843e40017087480,0x836bd000806dfa]) (q [0x482bf2080,0x604d68009209ed00,0x7013fa000b827b4,0x9704fe4000869b,0xd00001dbfa00001d,0xff4080104ee84402,0x9cd0016c03ba1d0,0x827340c0104e680,0x269dd0019003ba]) (q [0x1a03b4080,0x509be80010137d00,0x81427aa002e04ff2,0x81b09be8000c39f,0xd0000473aa00018e,0x7f400014a6e80000,0xe2fd0012426fa000,0xb84df4001709b687,0x402135d0300426ba]) Z Z Z Z Z) (N (q [0x5303067d4004,0x90cfa8003819f500,0x5c33ea000b86794,0x8030cfa94c0619f,0x50003433ea060186,0x794060f0cf881120,0x19f502064a3ea004,0x3867d43a1928fa81,0x83251f50048833ea]) (q [0xa8cf74080,0x619ce8440c33cd00,0x12467ba000e0cf74,0x1719ee8002e33c,0xd0200c67ba00068c,0xf740c0319e680c1e,0x33d91200c679a040,0x28cf74000819ee81,0x3633dd0005813ba]) (q [0xe04df4001,0x709fe8002e13ed00,0x25c27f9040084d74,0x220109ae83002135,0x50a00426ba060084,0xf74080309be8001a,0x13fd0300c27da030,0x784fe4060109ee80,0x3dfd0000501ba]) Z Z Z Z Z) (N (q [0x223ff4081,0x9015e4443202fc8a,0x6405f9006e80bf2,0x53017e4743202b,0xc803a80579030c80,0xbf20090017e400a2,0x2fc8023c05f9000,0xb0675400220cfa81,0xc19b50881833ca]) (q [0xc1300af4022,0x6014e80c4c02b900,0x100579000880bf2,0x20017e4001802f,0xc8005005f9000780,0xaf20001016e40048,0x2fc8000c05f9000,0x280bf2001b017e40,0x4433dd000a067ba]) (q [0x2021f6000,0xc7e8100205d580,0x2003ab000291f54,0x42e7e800025cd,0x50006c15fa000223,0x7f4001609ae80044,0x137d000a026fa000,0xa84df40806099e84,0x40c136d0001c27f9]) Z Z Z Z Z))
def p10u3d4:=d5 E 9 395 43 (N (N (q [0x17027b20,0x2e04b640000c8,0x34ec800082469990,0x40825ae4005010,0x1b5c820180210991,0x1030042192080108,0xda643002101b688,0x1c40236d904030a,0x4217208290084344,0x1120108688e8a40,0x210d1061480421a2]) (q [0x80600866544,0x40c010ce28014c0c,0x1d5000003833fa0,0x30c82bf200001a,0xcfe80000a60dfd0,0x6443f9080601,0x866b400a60601f68,0xc3207ec840180,0x433aa00530180754,0x1a010cea8300c0,0x219c5000024015f9]) (q [0x3008bf340,0x3417f640010a4,0x19d0002020047a0,0x1063f2100205,0x14a800200202d50,0x2170057900012e,0xb5200088d015e4,0x5026bd000009,0x82bf2000013247f2,0x801134e800300,0x226d500018044db2]) (q [0x1876800000898bd0,0x5c3fd9000000,0x9d75400000151ea8,0x18020a9d000300,0x4ff9a00040081e74,0x220103e6800002,0xa47d500020188f3a]) Z Z Z Z) (N (q [0x80108027323,0x21004e24022002,0x9ccdb0084013990,0x11b02732042009,0x34e6720042009cc8,0x20a413d9000044,0x827b200b62904f64,0xa41269ec80320a,0x413d900290082712,0x98476400101,0x234ec800016c69d9]) (q [0x104a47120,0x20949e64200412,0x698d00009dc139a0,0x520082732000808,0x4b6800001218ec8,0x400814138a000800,0x8271400088d04f64,0x1352ec800059,0x813d900060c9ffb2,0x81903de400443,0x207ec800014c0ff9]) (q [0x10a80b540,0x20249ee4881802,0x28d000b00c053a0,0x700af400001a,0x15e800700602b90,0x401804053a000d00,0x80a7418060101468,0x106802bc80000b,0x805f9000017009f2,0x1e34015c400046,0x802dc800000043f9]) Z Z Z Z Z) (N (q [0x11b027720,0xe20104e64001052,0x9fc800016c53f90,0x1d14827b2000c29,0x4f6400a40209d48,0x39c13d9001608,0x273200501004f64,0x542009e880020d,0x8135900201b027b2,0x183604f6403b42,0x9ec803b84013d1]) (q [0x113027720,0x62604f44000008,0x7bc80000440fd90,0x81f72000003,0x3f6400021409ec8,0x1d413d9000004,0xa8fb20000091e764,0x121fec800000,0x3fd9000004d47b2,0x87704d6800017,0x409ec8000854138a]) (q [0x1098f5740,0x61eb68000270,0x3d7d00000047aba0,0x1ead5f40c0213,0x4026830042639550,0x684c72fa0c0309,0x8e5b40c02131caa8,0x7a397d000007,0x8055a000000153f2,0x75017e400000,0x4a3fc8000808ffb9]) Z Z Z Z Z) (N (q [0x8010800a723,0x210016a4022002,0x2dc803880405b90,0x44700af2000829,0x15e400011202fc8,0x1480405a9001608,0x2772100c1004d64,0x12c09ec80020d,0x8137908010802772,0xb601086e4e8042,0x9cc86008401399]) (q [0x80300827340,0xb60300e68003402,0x9cd003200c039a0,0x4602bf2002c09,0x14e400701202bc8,0x4008240539220104,0x80b3210060901564,0x341202ac830082,0x4059900044600af2,0x1e7a015c40004f,0x402dc80020981379]) (q [0x30f7b40,0x11eee8000c02,0x80cd040081426aa0,0x80084d5400085c,0x9be40004b813d48,0x31f9000003,0x8e7f2000c011cea8,0x1a39fd000300,0xc73da0003008e754,0x1a0109ae8300c0,0x2134d000304c7ada]) Z Z Z Z Z) (N (q [0x3008db640,0x808083c8000020,0x18f8840081421a20,0x8008434400008e,0x57e40000520afc8,0xa52bf9000403,0xa6f400002903fe4,0x105201d5000022,0x403aa001d1480754,0xc2900ea800582,0x29c80140400579]) (q [0x1c018cf640,0x80819ae8000216,0x9ec800002479f90,0x7ff2000004,0x3bde80004120adc8,0x403004131a000400,0x9a6740000013bee8,0x580609cd000003,0x813da00030482bb2,0x1a04f6800001,0x221ec800e00c13d2]) (q [0x10a84d541,0xc01098e8881802,0x134d000081c27b90,0x160184d7400000e,0x9be8000034137d0,0x8427f9080601,0x84cb400060709f64,0x700613790001a5,0xc27f108030084d74,0x1a0109ee8300c0,0x213cd00000107afa]) Z Z Z Z Z) (N (q [0x140daf40,0x151b7c8000420,0xadc800085421a20,0x10825772100c01,0x84e800042007dc8,0x20046d3a000c00,0x8db54002c03086c8,0x1c10f9000006,0x821f2080601842a4,0x100601086c800340,0x210d906018042192]) (q [0x40080a720,0x2201016e4003002,0x2d4800a00405b90,0x40180af200000d,0x15e4000c1e02b88,0x180405b9000402,0x80af2000008017e4,0x40a02d4800206,0xc057900000f0cf34,0xe19ee800003,0x433dd040300c671a]) (q [0x2061f40,0x205056a8001010,0x155800000431aa0,0x40291f54000008,0x23ea80000b80afc8,0x2004b9aa000046,0x82bf200001e09b68,0x100e133c800881,0xc26d900000f84ff2,0x2e1f09f6400003,0xe13ec800000079f9]) Z Z Z Z Z) (N (q [0x1d2880af20,0x88f015e400003c,0x19e5000b00c33aa0,0x7067d400001a,0xcfa8014c1a19f50,0x40300c334aa60601,0x867940038030cf88,0x20183251b5004381,0x833ea00000f043a4,0x102a7e400000,0x896bd00020400f79]) (q [0x282bf20,0x1b057e40000ea,0x2bc8000854052a0,0x601010be34000002,0xc5e400200202950,0x970052900260a,0x80ae4300226014a8,0x18044c0299000005,0x8053900001100af2,0x28015e400002,0xa02fc80000700579]) (q [0xb0d3740,0x34057e4000008,0x2e7d00002285cfa0,0x172a5f4000806,0x1a56800005c06ed0,0xb80cda00001a,0x1fb200001c1a7c8,0x100234dd00000b,0x803ba00001700574,0xc011a66800006,0x8b8ec800002014fa]) Z Z Z Z Z) (N (q [0x404065d40,0x51057e400100c,0x51bd000021c0dfa0,0x2881ff2000801,0x28ea800010e01d50,0xe804a3aa000600,0x9475400008f057e4,0x200c3202bc802980,0xc05f9000d0c80af2,0x890015e40010a,0x202bc800021c05f9]) (q [0x1c0104cf21,0x202098e4200c04,0x133c800680827790,0x60f0104ee20c0202,0x9ee40000043dfc8,0x4028082679020501,0x4f52103602099e4,0x40439d4800180,0x873f900010125372,0xe2017e400000,0x20adc800000c15f9]) (q [0x110311f340,0x3816e8000000,0x23fd000000077fa0,0x60182ab4000803,0x3d680000063cf90,0x3803bb000300,0x82b7400001a00eec,0x221dd040300,0xc031b00030081f34,0x80323ee800001,0xa47dd000300c8f9a]) Z Z Z Z Z))
def p10u3d5:=d5 E 8 192 48 (N (N (q [0x44804138905b1,0x4804138902900824,0xd389064148041389,0x16e11d90000,0x62413d90000b024,0x6999000020b812d9,0x450b812d90001,0x72a412d900400824,0x69990002d8046999,0x1700413990001,0x7004129900032004,0x6999806148042122]) (q [0x181c73d90000,0x680473aa00601804,0x738a0060084c7a9a,0x30047a9a0009,0xc0047aba000030f5,0x6ada000008f56aaa,0xd0084c72aac030,0x84c728a000008f4,0x72aa000009d405a9,0x7004053a0000,0xd004053a0000b0d0,0x539000020b80479]) Z Z Z Z Z Z) (N (q [0x4480405a90000,0x2258135980600840,0x1319004008d81339,0x4030a413590041,0x480413a90002d8a4,0x3a901d148041389,0x61480413890001,0x40d813590000a8d8,0x13d10010a8401381,0x4008d8131900c0,0x8d813890013b840,0x1391004148041389]) (q [0x40181c26590000,0xc79f100007004,0x26ba0000d00426ba,0x88427b98060,0x1804261a0030081c,0x2799000020187a5a,0x1c7bd90000,0x20047aba00003004,0x7b9a0040097026a9,0x1030f90000,0x431a90000081c,0x73a90000008473f9]) Z Z Z Z Z Z) (N (q [0xd06405790002,0x9834057900400840,0xf39000008546da2,0x700421b20000,0xd00421b280601804,0x21120000204030f1,0x40400420a20000,0x84031a1000020a4,0xf790001480415a9,0x148052ba90040,0x30a4032a00014804,0xfa9004148040529]) (q [0x8d015b90000,0x20b802ba000450b8,0x2ba00403004691a,0x17018039a0001,0x7018029a000008d0,0xf990000400414aa,0x200430aa0000,0x20208eaa0000011c,0x31a90000097015a9,0x40081c26390110,0x81c26990000008c,0x26f90000000077f9]) Z Z Z Z Z Z) (N (q [0x82431890000,0x6447f900000064,0x77f90000014c43f9,0x4018640f590002,0x980c0fd900007004,0x33aa0000d00433aa,0x2983403aa8060,0x1804330a0530300c,0x38a000021440f79,0x21c0ff90040,0x3004a32a00043818,0x3aa000070640579]) (q [0x447ba0000,0x477ba00601804,0x151a004018040f1a,0x388fba0000,0x688fba0040300c,0x8f1a0000000047f9,0xb814f90000,0xb9e2f9000020b8,0xc5a000450b80c5a,0x1701952da0000,0x20d00f59000000b8,0xfd9000000b80ed9]) Z Z Z Z Z Z) (q [0x80300824051900d0,0x824051900400898,0x1339003008981391,0x20040f390000,0x88040f990000200c,0xf59000018040f99,0x61d90000,0x22e81359000009d4,0x1389000008254789,0x4009dc131a0000,0xae8139900002024,0x30d900404004128a]) (q [0x6805790000,0xe00c057100401804,0x539000068040539,0x202004790040,0x814052900004004,0x5a900002004ef3a,0x2447d90000,0x2477d900001824,0x79d100007004139a,0x30082415990000,0xd004139a00000824,0x4399000070240559]) (q [0x1c0180826718030,0x808263900d00808,0x2739000020087a79,0x8087bb98010,0x2808262900006808,0x73790030080873a9,0x180415b90000,0x81415a9000009d4,0x529000008083129,0x11305405220000,0x85405a90000b00c,0x539000000380579]) (q [0x450b804790001,0x72a404f90000e0d0,0x571004008d00539,0x1700405b90001,0x700404b900000004,0x43b9000008d05f99,0x200830790040,0x4004042a00000808,0x31a9004009700529,0x98ebf10000,0x8982ba200007008,0x26790000d0082679]))
def p10u3d6:=d5 E 7 45 48 (N (q [0xd0080873290000,0x700405390000d004,0x539004040040429,0x82447990000,0x824779900e00824,0x519004018040f19,0x400ae813190040,0x824308900400840,0x30a1004148040f29,0x8061480413090010,0xa8d8138100417004,0x129908a170041299]) (q [0x477b98030,0x81c26190000201c,0x7a59004030047a1a,0x81c7b990000,0x200430a900000884,0x73a90030081c7389,0x6008f56a8a0041,0x7004043908a17004,0x439004008083029,0x898eba100e0,0x808263901a00808,0x2639004008087a39]) (q [0x11c47b9,0x11c77b90001,0x72a40ed900000004,0x47b90001700414b9,0x17005e2b90041,0x7018021a08a17018,0x21a004008d00f19,0x170040f990001,0x70040e990000211c,0x30a90000088c26b9]) Z Z Z Z Z)
def p10u3d7:=d5 E 6 1 39 (L 0x40081c7a19)
def p11u2d0:=d5 E 13 1 9 (L 0x1fa)
def p11u2d1:=d5 E 12 28 17 (N (q [0x37fd,0x437e83ff44ffab0f,0xd367e807f403ba5e,0xfd337e893f49bfa0,0x3fd02fe86ff405f9]) (q [0x7df,0xd027e8c7f47dfa11,0xfd107e833f489fa1,0x4fd27fe877f40dfa]) Z Z Z Z Z Z)
def p11u2d2:=d5 E 11 313 27 (N (N (q [0x780af2b0017,0xe4d802fc80405f90,0x80b725e017e4cc0,0x2fc89005f92680bf,0x203017e4042ffc94,0x805f90280bf21b01,0x7e404a5fc89805f9]) (q [0x35bf4009df,0xe80266dd00157fa0,0x2093f40098fe800e,0xefd04449fa0a093f,0x424987e80141fd09,0x3bfa03093f4241b,0xfe8480ffd09c49fa]) (q [0x1f111f400257,0xe8004abd00085fa0,0x10bb40057fe8287,0x9fd000f3fa0a157f,0x4002afe80814fd05,0x7dfa0a083f40c0a,0x7e828447d0c49fba]) Z Z Z Z Z) (N (q [0x200af231017,0xe47c02fc84405f91,0xbf20c017e4880,0x2fc85005f901197f,0x2001d7e49e02bc87,0x405f90300bf23701,0x5e50c02fc83c05f9]) (q [0xe807740600e,0xe86e01dd00535ba2,0xd007740107ee84e0,0x1dd15c03ba190077,0x4042f7e8185efd00,0x193fa00123f40024,0x7a8bc01dd010cdfa]) (q [0x2047f404107,0xe85020fd00051fa3,0x8083f400387e818c,0xefd030f1ba001e37,0x40c0afe80015fd36,0x19fa02033f41106,0x7e81820f503040fa]) Z Z Z Z Z) (N (q [0xd913f44f0df,0xe83a1bfd01837fa0,0xda0ff40041fe8363,0x7fd09c37fa0d98b7,0x400316e83601dd00,0x13dfa1206ff41b02,0xfc83605f501005f9]) (q [0x3007f4002d7,0xe8d801dd000affa0,0xcbf47d00ee8080,0x1dd0f803ba088077,0x42000ee81801dd03,0x3aa00967744000,0xee80244dd05003ba]) (q [0x202bf200057,0xe40046fd0107dfa0,0x1cff4731f5e8007,0x3bd10c7dfa218fbe,0x40021fe80043f900,0x19ffa78047f4008d,0xfe9dc11fd0017dfa]) Z Z Z Z Z) (N (q [0x817d40102e,0xe80205d500c0bfa0,0x1817e4001c7e8700,0x5ed00071da3e86ff,0x4040dfe8621bfd0f,0x837fa0dabbf40057,0x7e83620fd03037fa]) (q [0x22c3f4009ef,0xe8006afd000d5f20,0x21b3f400667e800a,0x8fd01003fa188077,0x41100fe81801f500,0xb3fa00103f41400,0xfe89e01dd07403fa]) (q [0x102dba0005bf,0x4000b6e8084efd00,0x9dfa020b3f40016,0x7e80822fd00045fa]) Z Z Z Z Z) (N (q [0x18817f43e02f,0xe82205fd0800bfa0,0x6017f44402fe8280,0x5fd0200bfa00023f,0x44f02fe83a05fd01,0x80bfa1b817f42702,0xfe8010cfd1b40bfa]) (q [0xe03ff4000e7,0xe83a0ffd0181ffa0,0xb83ff4000bfe82e0,0xfed0002fda002b7f,0x40413de84e3efd04,0x44ffa13883f40c13,0xfe82827fd0504ff2]) Z Z Z Z Z Z) (N (q [0x1877f40601f,0xe80c03ed00c6ffa4,0x300ff40307fe8060,0xff909c07fa01807f,0x40300ee8062afd00,0x55fa1200ff42401,0xf68fa05fd0100bfa]) (q [0x39bf4009e7,0xe8018efd0110dfa0,0x8a1bf414437e8008,0x4dd00221fa0203ff,0x43107fe87c0ffd04,0x41ffa1003ff40c07,0xfe8880ffd0501ffa]) Z Z Z Z Z Z) (N (q [0x1880ff40305f,0xe8000bfd00c16fa0,0x2df4002ffe8063,0xefd04407da01883f,0x40c01fe82803f913,0xc07fa01837f40006,0xfe8a003fd000a1fa]) (q [0x881bf411037,0x680c20fd0300dfa0,0x3113f414037e80c4,0x9fd00093fa03077b,0x4060ede80c07fc80,0xff9088dff40050,0xfe86e44fd0506ffa]) Z Z Z Z Z Z) (N (q [0x121cb7400396,0xe84801dd001bdfa4,0xf093f42433768084,0xdfd0309bfa00357f,0x40f26fe84e4dfd00,0x1d7fa0093774008f,0x7e8fa03fd01007fa]) (q [0x367f41127f,0xe8284ffd001d3fa0,0x2077f40030fe8181,0xdfd0503bfabe877f,0x4410efe80041fd00,0x309fa003c3f40403,0x7e80806bd01863fa]) Z Z Z Z Z Z))
def p11u2d3:=d5 E 10 885 35 (N (N (q [0x3100b72360,0x1016e4013c02fc82,0x94b79000155bf2,0x1e0252de4022802f,0xc820980579201300,0xbf21826017e4001e,0x2bc8089805b9004,0xe80bf20626017c40,0x4c2ffc802f005f9]) (q [0x4f0080a72d80,0x1016e4006402fc82,0x405b9040080a72,0x7c01016e4440202d,0xc9000405b90c0080,0xb721801016a404b2,0x2dca000405b9012,0x200b722801016e40,0x40465dc800e803b9]) (q [0x40d82bf2001,0xb057e4008c1bfd00,0x34837fa000034bf4,0x280dfe8003615f,0x90018437fa040306,0xef40c1b107e80001,0x75fd0006c0ff9000,0x51ff40000bffe81,0x4e1bbd0206cc5ba]) (q [0x140180764060,0xd00ee8001a01dd28,0xc03ba030e80774,0xc0300ee8180601c,0xd018dc03ba0300a6,0xb74b40300ee80c02,0xfd91380c03ba003,0xd80774ae0300e680,0xc6401d90200c55fa]) (q [0x241b80754000,0xc57e8002c4ddd00,0x13415f9000b937b4,0x24fe801d60fb,0xd00001fff9040093,0x774180126ea801aa,0x1dd138049bba007,0x580774081601ee80,0x2c03fd0005807ba]) (q [0x216af4000,0x307e410d801dd00,0x33003ba000895fb4,0x4197e8109c01d,0xd0013803ba00020a,0xf74000015ee81002,0x22dd0000445ba040,0x82b720001056e40,0x8601dd0010c03b2]) (q [0x110601bb4000,0x621768000185fd02,0x500d7a0c0a01bf4,0x80624de800018cf,0xd00002edfa040307,0x6b4006103768000c,0x41ed020180f79110,0x301fb2004903fe40,0x807fc800100f79]) Z) (N (q [0x15bf2081,0xb017e4103602bc98,0x86c05f91b5700bf2,0xae017e46c4002f,0xc8606c05f91b2200,0xbf2360232fe40074,0x1bfca786c05791b4,0x180af20083015e46,0xc6e02bc8d98805b9]) (q [0xe00af21e0,0x232de45c1e02bc8b,0x83c0559045800af2,0x6a017e400d402f,0x8821b00579006600,0xaf200a8017e41002,0x2bc9880405b9110,0x80bf21801017a40,0xb202fc8a00405f9]) (q [0x306817e4a00,0x302fc8180605e901,0x8040ba20000523f4,0x111c768107005e,0xd0002071da380081,0x71401481c7680028,0x38ed0000c71da040,0xb06f7400160dee80,0x89cfd0000139fa]) (q [0x2000ff49e0,0x300ee8001a01fd03,0xc03da002b80fb4,0xfa0300ee8100601d,0xd0182c03ba030580,0x574005f00ee80c7c,0x1dd0880c039a031,0x774180300ea80,0xc0259dd2000c03ba]) (q [0x40099b7400d,0x600ee80008abfd00,0x265fa001202bf2,0xa07e800016af,0xd00002d3fa040309,0x2f4002403fe40000,0xe8fd000902fda041,0x3892f40004396e80,0x2272dd00050e5ba]) (q [0x21abe4006,0xa927c80000cdfd00,0x1b02dba003602bf2,0x6d7e80008a8f,0xd0000415f9002300,0x77400010afa80000,0x3ffd000007f7a040,0x3006f40c3100ee84,0x40c01ed000040ff9]) (q [0x5aff4000,0x6dfe4000c16dd00,0x1859fa000302bf2,0x439de8100c169,0xd020189d5a04030b,0x2f40806115e8100c,0xabc801180d7a040,0x881ab40006145e80,0xc15fd020300d7a]) Z) (N (q [0x440280bf2280,0x5017e4200a02fc80,0x2005f90501197f2,0x3a02fe53c0a02b,0xc9b8140579008600,0xaf20205017a4040a,0x2dc8081405a9030,0x280bf20605017c4e,0xa02ec801580bf9]) (q [0x200780bf2180,0xf017e4003802fc8e,0x83c0579060780af2,0x17017e4002e02e,0xc802b405f9310780,0xaf27c0f015e4441e,0x2bc9003c05790c0,0x780af2880f015e45,0x1e02bc8e03c0579]) (q [0x270081754da0,0x102ea8c80205d100,0x12003aa0401817f4,0x801fe8001a05f,0xd0300c0bda270181,0x7e4060102ea9f406,0x5f90200c0bf2030,0x5817e4060b02bc84,0x40605e90002007f2]) (q [0x5eff4000,0x3887c8003803fd00,0xc2fda040183fe4,0x620307fc80c160ff,0x90182c1ef2110183,0xfa4062007fc87006,0xff90007007f2030,0xb83fa4082701de81,0x601fd1880c03ba]) (q [0x2f05b74005,0xe057e40000cbfd00,0x295fa0002123f4,0xc247a800006ef,0xd0001091ea003712,0x3d4085e00ee830bc,0x1d50032403ba000,0xb19b740066057e40,0x93bbd00001f9f9]) (q [0x7405fb4001,0x724f68002e1fec80,0x3fd900022b7f4,0xc6fe8004e43f,0x9000a04f7a00139c,0x3e400009cfe8004e,0x15fd0a09cabf2005,0x802bf200049ede80,0xfafc80010d5fa]) (q [0x2157f4001,0x4057e4002828fd00,0x11fa000a1e374,0x140afc8001855f,0x50203028fa000005,0xb74001174f68002c,0x1ddd0007459fa000,0xe82bf2001d0afe80,0x841fd0003083fa]) Z) (N (q [0x11010bfb21e0,0x217de404042fdc81,0x8085fd9004d80bf2,0x82017e4010402f,0x8821480579520780,0xaf2a401016e4100a,0x2fc820140579310,0x280bf22205017e48,0xa02fc8601405f9]) (q [0x112780af2284,0xf015e4103a02bc80,0x18405f9002080bf2,0x806015e4440c02e,0xc8012405f9111b80,0xaf200a1015e4dc88,0x2bc8a0dc0579009,0xe00bf20886015e40,0x10802dc8203c0579]) (q [0x4007746e0,0x102ea9f40205d502,0x40baa3e0081754,0x220102ea804b205d,0x5200040baa012201,0x754280102ea82002,0x5d50002003aa1d0,0x817540c0102ea80,0x53405d52d0040baa]) (q [0x60182db4005,0xf03768180620ed06,0x1807da140300fa4,0x60bf68000017e,0xd0000c93da000303,0x7b40c0306d681806,0x7ec8000c0fd9110,0x18dfb400a101fe80,0x1cc03ed0021007ba]) (q [0x111380774182,0x700ea8504e01dd0a,0x9c03b2042b80774,0x225700e68025c01d,0xd004fc03ba062b80,0x734083200ee83064,0x1d50a0c803b21d1,0x9007740c3200ee80,0x18001dd000026bfa]) (q [0xb883f4000,0x6fe8002e1ded00,0x5c3ff9000007ff2,0x1c0bf685c1e1fe,0xc8003c3fd9000205,0xfb400310bf68002f,0x27ed001f82fda000,0xb883b4000c0bf680,0x2e44ed000502fda]) (q [0x2057f4000,0xc057e4002278dd00,0xd1f90025466f4,0x4a115e8009468b,0xc8011485da000a34,0xfb40014537e40000,0xd3fd00001a7da000,0x29bf200000e7e80,0x2816dd0005045f2]) Z) (N (q [0x1d00ff29e0,0x3015e4001a02fc81,0x8340579000680af2,0xc03017640c6e02b,0xc8183c05f1030780,0xaf2060f015c40c02,0x2fc8180405b9031,0x500bf2002a017e49,0x602ec820085f79]) (q [0x5780bf2287,0x9015e400f202bc8a,0x15405f9002a80bf2,0x814015e4504002f,0xc8605005f9000200,0xaf2011c017e40022,0x3afc800e841f9000,0x60ebf200141d7e4c,0x49e029c803640579]) (q [0x413816f4282,0x702fc8001027fd00,0x163fa00002c5f4,0xa202fe810da05b,0xd00020dbfa0002a0,0x7f2080102fa8c402,0x5d50002003ea4f0,0x81754080102ee88,0x205d5060040baa]) (q [0x6887f2000,0x10fe410a003bd00,0x10a17a0008943b4,0x14287c8100c03b,0xd000002ffa000192,0x7e4000606de80006,0x7fc803c007da040,0x300fb4080601d681,0x86203ed0300c17da]) (q [0x81f7200a,0xae810b4019d08,0x96803ba0c2d00754,0x285a00ee802f001d,0xd00004c1b9040083,0xf74180107ea80038,0x1dd0e8041fba060,0x83f74001700ee80,0x2e01cd0209c033a]) (q [0xe111f4001,0xc1e7e400003cfc80,0x1841ffa000e077f4,0x4107fc8100c0fb,0xd000700dfa000781,0xff2001c0bfe8001e,0x1ffc800102ffa001,0x885ff400003f7e80,0x2e3eed000442fda]) (q [0x1002bf2002,0x2a7e400507cdd00,0xf9ba001437ff4,0x282a7e4000054f,0xc800a0e1fa00021c,0x3f4000c80fe400f0,0x15dd00030c7da009,0xd057f4000031fe80,0xc615ed00000c7da]) Z) (N (q [0xf2680af2024,0xd016e4023c02fc82,0xc05f9040180af2,0x6203017e40c1602f,0xc8002c05f9030580,0x9f2000b013e400be,0x2fc8880c05d9031,0xbf21803017e45,0x602f881808cbf9]) (q [0x281000af2002,0x8015e5c04002fc80,0x1c005f900b9083f2,0x18ce015e430f002d,0xc8605405f9000a80,0xbf3b00c017e41018,0x2bc8883005f93e2,0x2009f2004a015e40,0x8402fc8010805d9]) (q [0x57817d4080,0x802be8000a18fc80,0x28811fa0000057f4,0x4047e80008087,0xd0002062fa000408,0x1f40008223e80010,0x18fc8000031f9040,0x3016f4220602f680,0x1006fd000140ff9]) (q [0xc0a00fe4624,0xf01ee801b203fd00,0x3a407da0005837f4,0xb06be8003403f,0xd0000c1ff2000188,0x7f2000406fe80062,0xdfd000681bfa000,0x6bf4000d107e80,0x180dfd0005c1bda]) (q [0x2080774080,0x600ee8100c019d08,0x81803ba110300734,0xc2000ee8300c01d,0x503004b3ba400300,0x7740c01226e8500c,0x1dd0300493ba000,0x927740c1d00e681,0x83a019d030040fb9]) (q [0x782bf2000,0x657e800e60fbd00,0x10c1ff200004a3f4,0x2807fe80000acf,0xd000541ff2002503,0xef4004207f68001e,0x3cfc801f839fa000,0x46bf40000117e80,0x221cfd0003038fa]) (q [0x5502bf2007,0x6057e400008bfc80,0xf815f90000293f2,0x7388de800e6a4b,0xc8001087fa000210,0xfe4004392fc8030c,0x43f90004703ba000,0x8b6ff20011c06e80,0x2216dd0004415f9]) Z) (N (q [0x6b00bf2026,0x6016e4015602fc82,0x900579009880bf2,0x3a127e4926002b,0xc920dc0579240780,0xaf24872016e400e4,0x2dc9200405b9006,0xf00bf2084d015e43,0x9a02fc8035405f9]) (q [0xb00a72084,0xe015e4105802bc80,0xb00579041100af2,0x22015e4008c02b,0xc820f80579003980,0xaf20043017e40086,0x2f88046c05f9005,0xf00bf20811015e41,0x4002bc800a005f9]) (q [0x347f4081,0x602ee8002c05dd02,0xb00bea0016017d4,0x82202fc8004405f,0x90201415f9000282,0xbf2004602fe80001,0x23fd0033c0bfa001,0x4017f4004a02fe80,0x9405bd001080bda]) (q [0x120182df4240,0x3059e800240b7d00,0x48167a002102db4,0x4305bc80000d0f,0xd00010bffa040880,0xfb4002801fe800f0,0x3dd0000189fa000,0x1857e4080c01fe80,0xf203f90205007f2]) (q [0x2500674004,0x200ee8008401cd00,0x2bc03aa003c80774,0x285500ea800aa01d,0x50205003ba0c0a00,0x7542801222e8103a,0x1dd0018403ba0c0,0xe80754281d00ee80,0x2f801dd2087403ba]) (q [0x210dfb4000,0x907e80142147d00,0x45cdda00002fff4,0x5ffc8000028f,0xd0021815f9000060,0xff40004426e80022,0x84dd0005109ba000,0x62ff40000617e80,0xc2ed000581fba]) (q [0x2393f4001,0x6116e8009c22fd00,0x103dfa000207bb4,0x460fe800001ef,0xd0007845da000007,0xbb4000060fe8002c,0xadc8013815f9001,0x602bf20022057e40,0x1900adc8048415f9]) Z) (N (q [0x1d0080b720c0,0x1016e4dc02029c80,0xa680539010780b72,0x20f014e55c0202d,0xc9900405b9002600,0x772085e015e430bc,0x2fc803240579002,0x400bf20048017a57,0x80202dc821980579]) (q [0x4198b74000,0x4316e8103601dd06,0x6c03aa1d0d80774,0xc1b00ee8010601d,0xd000113dfa040d81,0x7e4081b02fa800c4,0x5d50005805b9001,0x600bf20022017e41,0x2c029c800580579]) (q [0x68abf40c0,0x3157680c022ad500,0x1055fa000035ff4,0x1156a800e403d,0xd0209007da007700,0xfb4480305b685048,0x3e90050407da240,0x18dfb4487201e689,0x601cd0000dbdda]) (q [0x203bf4000,0x3077e800000efd02,0xc59fa00018b3f4,0x803117c8000622f,0x90200c15f9000182,0xbf2004601fe81006,0xb7d0004807fa000,0x900ef4000405be80,0x12fd00000257a]) (q [0x6780774000,0x15f6e8102201dd00,0xa003ba000085774,0x18ce00ea8300215d,0x5000042baad80600,0x754080c00ea84418,0x1d5000fc03ba001,0xf80674000c00ea81,0x80015d0012803ba]) (q [0x1881ff2001,0x103fe4002207ec80,0x800ff9000601ff2,0x4403fe4002807f,0xc8000285f9000e81,0xfb2005203f640130,0x7fc800018fba000,0x44bf4000079fe40,0x9437bd001086ffa]) (q [0x4dc2dba009,0xb05b740016276e80,0x86bfd0013859fa]) Z))
def p11u2d4:=d5 E 9 1157 44 (N (N (N (q [0x1305405f100000,0x7005790400898053,0x90c0089805a90002,0x2740579000003405,0x79004e80405b9040,0x18980571000183c0,0x571030089805b100,0x20985f790000898,0x5fb9000026c4df90,0x22f00579000035,0x5f90000af005a9]) (q [0x703ff900000,0x5c15f9000000167f,0x9000000043f90000,0x1842fda00000103f,0xf900000c43ff9000,0xf83fd900000443,0xfd900000803ff900,0x97f90000074,0x3fd9000005c79d90,0xe05c3fd9000007,0x3fd9000787df3d1]) Z Z Z Z Z Z) (N (q [0x20a8057900003,0x5c05f900000e855f,0x900008a805a90412,0xc0559001d09007,0xd924018dc0559240,0x18040599000b0085,0xf3900160085f7900,0xe0085f790400808,0x5f3911008085f990,0x1078085f39040180,0x85f5900068085f59]) (q [0x5a,0x31aa0000058d7ba0,0x583dba000001,0x61f900000583d9a]) Z Z Z Z Z Z) (q [0x2130033900089,0x3003b9000613003a,0x90000130b3b9000a,0x13003b900004d405,0x79002f0580539000,0x32c05f900005280,0x5790002120057900,0x612005e900001b8,0x5f9000212005690,0x3712005e9042f00,0x405390c2f00405a9]) (q [0x21c00579003c0,0x5405b9000003133f,0x9003185405d90000,0x2642bf9000205405,0x79000a0580539000,0x21540579000a0a00,0x579000002005f900,0xa05405f10006154,0x5e9040605004790,0x43805f900000e,0x82bf900000e8abf9]) (q [0x81431a900510,0x2003aa00000042ba,0xa000202003aa0002,0x2002aa0004004b2,0xaa000400431a9000,0x431a904030040,0xb2a11030040b8a00,0x401803aa0000814,0xfa900500040aaa0,0x42d0040b2a000416,0x803aa0000814c1a9]) (q [0x603403aa00200,0x3403ba000b834039,0xa00005f803ba0006,0x80443b9000000443,0xb9042800c033a040,0x300c033a00030340,0x33a00018040fb904,0x300c039a040300c,0x31a060182c039a0,0x60182c029a002f81,0x8039a0601880039a]) (q [0x2c42f900000,0x3415f9000003477f,0x9000006877f90000,0x77f9000000267,0xfa00000342bf2000,0x6819fa00000682,0xfda00000343fd900,0x6843f9000005c,0x43d9000001043f90,0xc443f9000008,0x43f9000003043f9]) (q [0x88040f9900100,0x40fb900060040fa,0x900009640fb90020,0x40fb900009100f,0xb9000a0040fb9000,0xe8040f9900290040,0xf99000045c03b900,0xa600fb9002d004,0x2baa0002004c1390,0x8804c1b9000600,0x4c1a9000a004c1b9])) (N (N (q [0xe95cf900005,0x1c0579040d988053,0x9004198805390002,0x1880539040d80405,0x390c0d80405a9004,0x1804053900022780,0x57900000a0057900,0x24500579000b098,0x539001609805790,0x4580579001409,0x80579000045405f9]) (q [0x3d497900000,0x2c1f9000003ca9f,0x9000003cd1790000,0x7167f900001f879,0xf9000004479f9000,0xf1ebf900000747,0x9f9000007083f200,0x303c15790000018,0x79f9000203c0f790,0x700ff9000000,0x17bf9000005c79f9]) Z Z Z Z Z Z) (q [0x1d00c03b900068,0x405b90306804053,0x9000680405390601,0x8040599031b80405,0x390300a680539030,0x83c05b1030083c0,0x531003d80405b957,0x180405990319004,0x5b1000193003b90,0x4018a8057900068a,0x8057903008a805a9]) (q [0x40083c05390c008,0x3c05a9000e00405b,0x91d0083c05390600,0x83c0539000b80405,0xb9000b80405990c0,0x83c0529000e0040,0x539042b804053911,0x2b80405990097004,0x539041900405390,0xc1900405a9141900,0x405b100600040539]) (q [0x23900579000b0,0x8805390027088057,0x9000207805790002,0x780559000230405,0x79000f0880559000,0x210c0579000210c0,0x5710021c94057100,0x8858053900001f0,0x5b900141f005390,0x1f00539001437,0xc057900141c00579]) (q [0x34403aa00020,0xac0baa00000ac0ba,0xa04008880ba20000,0x8880ba2040081415,0xa9000081415a9000,0x48c03aa00678040,0xbaa001f8040baa00,0x1f8040b2a0420004,0xaaa00250040baa0,0x250040b2a002100,0x40b8a04040040aaa]) (q [0x18042ba204060,0xc03aa001f80c03b,0xa001f80c033a0420,0xc02ba003c80c03,0xb2040a00c03b20c0,0xa00c03a200058340,0x3ba000583402ba00,0xd00c03ba0001804,0x43b9000203403ba0,0xd03403ba000006,0x803ba000688003ba]) (q [0x20bf900000,0x301dfa000200c2bf,0x2000600c15f90000,0xd4df1000a05807,0xb2000a00c15f1040,0x605006f200000580,0x7ba00000481b7a00,0x902c1a7a0000038,0x16fa00000001dfa0,0xc77f9000007,0x7f2000002c43f9]) (q [0x1106018038a00030,0xfc033a0420018023,0xa0003108039a040a,0x18033a0c0a01803,0xaa0403004933a040,0x3074031a00308180,0x39a0003104039a04,0x30040f391103004,0xf9900009240fb90,0x20040fb9000200,0x40f3900088040fb9])) (N (N (q [0x9580ba900000,0xe0add90000010ad7,0x90000030adf90000,0x4adb9000b06c05,0xb9000027005f9040,0xb06c0539000b06c0,0x5390002270057900,0x2700579002306c,0x579006906c05790,0x3480579001406,0xc0579000206c0579]) (q [0x20500f7900060,0x500ff900020740f5,0x900001840fd90000,0x1040fd900022600f,0x7900000dcd179000,0x255da00004a97,0xfd20000000a9f900,0x2abf90000210,0x15b900000029ff90,0x173f9000030,0x973d9000000173d9]) Z Z Z Z Z Z) (q [0x401804057931018,0x405b94f01804053,0x9000680405790401,0x80405b9040180405,0x39030580405b9030,0x580404b9002f8040,0x5b91101804059903,0x1000405b90c01804,0x5a9030096405b94,0x180405b9140180,0x405b10300808cbb9]) (q [0x142a80405a9002a8,0x405a9040a004053,0x90c0a00405a90002,0x40539008e00405,0xa900088e803b9000,0x60e803a9000a0e80,0x3b9040e804053900,0x3080405b90020804,0x5b9040300405391,0x1030040599000092,0x405b900500040439]) (q [0x29bf900000,0x2b1f9000d98815b,0x9000018815b9000d,0x80415b9040306c03,0x3a000d8040fb9000,0x269fa00002781,0x5f900021880baa00,0x7805d9009b858,0x539009b05805390,0xb138053900021a,0xc057900270b00579]) (q [0x2c5ecf900000,0x1565f90002020da7,0xa00001b431f90002,0x150379000002103,0xf9000081415e9002,0x30040baa00020200,0x2ea00040c402aa00,0x431e90000814,0x15b900140040baa0,0x202002ba000408,0x2aa000000431b9]) (q [0x3803ba00020,0xc57ba000000c57b,0xa040180445b20401,0x80415b9000180415,0xb9040182c02ba000,0x900c03ba000900c0,0x33a120182c02ba12,0x182c023a0000340,0x3ba000217c03ba0,0x40880c039a001400,0xc03ba000031003aa]) (q [0x182c5af912428,0xc163a0009038167,0xa450900c165a1201,0x82c4472120182c5a,0x79000002c5af9000,0x902c5a7900000020,0x1f9000000035fa00,0x17c15f90008858,0x79a000880c15d90,0x1f007ba000000,0x24dfa000000ca9f9]) (q [0x40605002aa00000,0x7457ba000e80415b,0x9000e8042baa0002,0x10403ba000610403,0xaa000001857ba000,0x300415b904031380,0x31a0002018573a04,0x3004453a0403004,0x15390408818031a0,0x30a0033a000300,0x42baa0406018032a])) (N (N (q [0x400c05f900068,0x140579030081405a,0x9040181405710305,0x81405f1030581404,0xf1110181405d1000,0x400c05f1001d00c0,0xbf10306814057103,0x81405a1041c014,0x55900040e005d93,0x8008140589000215,0x80b790000020adf9]) (q [0x4060500c7a00000,0x29df90002018835,0xa00021240f790000,0x580fb900000b00f,0xf900020580f39000,0x21380f5900020b00,0xf7900020880f7900,0x1180f7900000a0,0xf7900000540ff90,0x20300f79000883,0xfd900001080fd9]) Z Z Z Z Z Z) (q [0x40300c055900030,0x34055911018dc055,0x9005080c05790401,0x83c0571000e00c05,0xf1000e00c0579310,0x183c0571030583c0,0x571030583c047111,0x183c0551031003c,0x5711c0183c05710,0xe00c0571030780,0x8cb71030b83c0551]) (q [0x14004053900008,0x5405b90c67004052,0x90c0085405a90000,0x85405a9d80600405,0xa904060040529110,0x600405a9001f8040,0x539000600405a904,0x2000404390025004,0x539002100405b90,0x210040599005780,0x405a9003c8040539]) (q [0x1c01415d900020,0x2070da00000e031d,0x9041c0040b8a0004,0xe0038a00000e1e5,0xd9000b06c15b9000,0x27015f9006406c1,0x5b900005dc15f900,0x6d17f9000006d,0xf7f90000001f7f90,0x6ca9f9000206,0xc0f79000d8800ff9]) (q [0x208cfa00000,0x2050fa000028831f,0x9000202030f90000,0x2169f9000001031,0xf9000001030f9000,0x6169f900020200,0xc7a000001831f900,0x20140f790008814,0xfd900000200ff90,0x20204e7a000009,0xc31f90000001edf9]) (q [0x3f07007d200088,0x7007d2000e00c79f,0x1000000c79f1000e,0xc2fd2000183c3f,0xd1000003803fa000,0x180415f9002300c0,0x3ba000006803fa00,0x443f9040300c,0x35a061880c039a0,0x18040fd9000203,0x803ba000183803ba]) (q [0x4ac15f90001a,0xa815f900019d815f,0x1000000253fa0000,0xd17f9000b00c16,0xba000021407ba000,0xc5bf900092140,0x73a00000481d7a00,0x22848075a000900c,0x4572000900c5b790,0x5bf9000004,0x85b79004280c16ba]) (q [0x618c038a009d0,0x42baa00318042b8,0xa00020042baa0006,0x415a90000004e9,0xb9009f0fc033a001,0xf804e9390000004d,0x1b90025004d13900,0x22908039a0000005,0x4db9000215403aa0,0xa00415b9000002,0x3aa000a0042ba2])) (N (N (q [0x40081405a904008,0x140529110081405a,0x9012c81405a94000,0x81405a9012201405,0xa9140081405a9080,0x81405a900040040,0x5a90102808cba900,0x1d0040ba9014d014,0x529320081405a10,0x2400405a9002600,0x40ba904018140579]) (q [0x503dd200001,0x5415f90000050a9f,0x9000000031f90000,0x1010fa000005883,0xba000010415f9000,0x1149790002018d,0x75a00020183d5a00,0x1cc15790003058,0x153900030b015790,0x30881579000201,0x82b7a0000002a9f9]) Z Z Z Z Z Z) (q [0x88e807d900060,0xe807f9312780c053,0x9006c80c05790002,0x340579000006805,0xf900058340579000,0x58340479000d00c0,0x5790018834057900,0xd03405790000068,0x579000688005790,0x60340579000680,0x8cb79000b8340559]) (q [0x85405e900000,0xfc05790436004053,0x9006600405390002,0xc8057900000ac05,0xb9000088805b9042,0x7004053900020ac0,0x53900000ac053904,0x88805390000888,0x539002180405b90,0x2180405b10000af,0x805b904088040539]) (q [0x40300c0b5206018,0x2c0bd2060182c0ad,0x2000401807d20601,0x8340b5200018140f,0xd17d018040ba2040,0x18040ba203058040,0xba203058040aa211,0x18040b82000400c,0x3a203068040ba25,0x18040ba2060180,0x40b820000001e5f9]) (q [0x5501415e9003b0,0x1415f100002ec0bf,0x9000001517f90000,0x14a9f90000014d1,0xf90025014d179000,0x201430f900000216,0x5f9000002015f900,0x20202cba0000020,0x2cba000202058ea0,0x2058ea000202,0x44f2000202014f9]) (q [0x18340f5900002,0x740fd9000031c07b,0xa000000de7f90000,0x2c3f9000000c79,0xf9000000c3fd9000,0xb00c1fb2000183c1,0x5f1000032807f200,0x900c1f72120182c,0x1e720001b0c16f20,0xd59f2000183,0xc79f1000000d87f2]) (q [0x1343fd900009,0x3415b90000005ffb,0x900000581dba0000,0x1047f9000000c47,0xf900000781dda000,0x3847f900000004,0x7f9000003859fa00,0xb00c45b2000b00c,0x15b9000003815f90,0x18b015f9000188,0x815f1006400c15b9]) (q [0x2700445ba00020,0x7803ba0002078039,0xa0000078039a0027,0x415b900000ac15,0xb9000088815b9000,0x10bbb900908041,0x5b9000017415b900,0xbbb900009d8,0x15b9000880415b90,0x4a9b9000018,0xc039a000600603a9])) (N (N (q [0x408004f900040,0x8caf90002014057,0x9000043c05f90000,0x2075f900002c405,0x7900002c40479040,0x814056931008140,0x5a9000400405e94f,0x81405290400814,0x539200081405a90,0xc0081405a9000400,0x405b937008140529]) (q [0x55fbf900000,0xdff90000054dfd,0x9000018c16da0000,0x18cdfd90000000df,0xd9000005415f9000,0x1283d5a0000464d,0x1790000088d17900,0x108b1d90000051,0x6dd900000016df90,0x34d6dd9000000,0x16dd9000000079f9]) Z Z Z Z Z Z) (q [0x902c047900210,0x2c04d9002182c04f,0x100004b016f90000,0x3400579000217c05,0x79040880c0559001,0x400c057900003100,0x5f9000185405f104,0x600c0579003c80c,0x571040a00c05710,0xc0a00c05f1000200,0xc057900000e816f9]) (q [0x2103c0559003f0,0x7005790000468057,0x9000008805790008,0x8700579000607004,0x79000e05c0579000,0xe05c055900021a80,0x57900021a8057100,0x3549005710000334,0x579003605805390,0x368057900022a,0x57900230040539]) (q [0x40182c0af200090,0xc0bf2000900c0b7,0x2120182c0af21201,0x82c0a72000189416,0xf2000000c4bf2000,0x202006f2000000c3,0x1f100058340bf200,0x58340af2000d00c,0xbf2000400c1bf20,0x181443f1042800,0xc0b72000414007f2]) (q [0x40180455aa00068,0x455aa0601804558,0xa00000a815f90000,0x1e9f9000200455,0xaa000035c03aa001,0x200c15d924018dc0,0x38a00000016ff900,0x20780bd20000078,0xbd2000b01415b90,0x1601415e9001101,0x415f1006401415b9]) (q [0x680dda00000,0x1843d9000d018075,0xa040300c0f590000,0x5c0fd9000200c0f,0xd9000200c0f59001,0x880c0fd9000182c0,0xfd9000182c0ed900,0x17c0fd90001880,0xfd9000600c0fd90,0xa00c0fd1000050,0x807d900000340fd9]) (q [0x10dcfa00000,0x125f9000005891a,0xa000012015e90002,0x1b890ea000012125,0xe9002f00415b9000,0x32c03aa0000011f,0x979000099815b900,0x2ac15f90000002,0xa7f900020900f790,0x903fd900001c,0x815b90000002a1f9]) (q [0x1a815f100002,0xa015f9000000517b,0x90000000e9f90000,0xfce979002301803,0x3a00020040f79001,0x88040fb900088040,0xfd90000010c17900,0x33403ba0036004,0x15b9000036803ba0,0xc815f900021a,0xc03ba000013857ba])) (N (N (q [0xb014053904160,0x1405690016014056,0x9041101405710011,0x140571002301405,0x7900140140579002,0x5014057900210140,0x5d90404014047900,0x5405f90000518,0x11f9000202005790,0x202004f9000202,0x47900040c404f9]) (q [0x43415f900002,0xa8edf90000002f3f,0x9000044549790000,0x10c15f9000010c15,0xf1000010ec9f1000,0x2e3f900001f0a,0x9b9000037ca9f900,0x608a9b900005b4,0xa9f900001c0a9f90,0x1c015f900001e,0xc79a0000030dfd9]) Z Z Z Z Z Z) (q [0x40b00c0539000b0,0xc0579000b00c053,0x9000203805790001,0x8380579000003805,0x7904018b00579000,0x18b0057904018880,0x5710001888057100,0x2300c0579040182c,0x479000900c05790,0x202c0479000004,0x80579120182c0479]) (q [0xa83c05f100060,0x7004f9003083c057,0x9000e07405790020,0x83c0571000e01805,0x79000205c0579000,0x205c0559000b8800,0x5d9000605c05d900,0x22b405790000328,0x579002183c05710,0x4a0057900002b,0x579000a83c0571]) (q [0x201bfa00000,0x1443f9040300c0b5,0xa000401807da0001,0x8140fd9041380c0b,0x72000409c07f2040,0x18040baa000400c0,0x3aa00068040baa06,0x18040b8a2701804,0xba2000034407f20,0x18380bf2000003,0x80bf2000181415f1]) (q [0x41380c033a00021,0xec03ba000031403b,0xa00031ec039a042b,0x80c039a009f80c03,0x9a04018c803b2060,0x18c803920001b000,0x3b2000003855fa00,0x18a815f90000068,0x55fa00000a843f90,0x40300c555a000303,0x4555a00018a80fd9]) (q [0x300c1d5a04030,0xc595a040300c155,0x90023018075a0403,0xc165a000901807,0x5a120300c165a000,0x217c0d5a00030a00,0x75a000300c2bd204,0x6018075a0002018,0x2f5a00000183fd90,0x5c3fd9000000,0x3fd900020181b5a]) (q [0x4e403aa00138,0x42baa141395403a,0x200004bc03ba002b,0x80415b9000052403,0xba0000005efb9040,0x315c031a002b8040,0xf99001900415b900,0x47c03aa0019004,0x2ba204030c8033a0,0x190040fb9000000,0x297f9000012015f9]) (q [0xc43fd900000,0x803fd900000303fd,0x900001103fd90000,0x503fd9000007ebf,0xd9000012c3fd9000,0x7e07d900001903,0xfd900005d03fd900,0x7df3d900005c0,0x3fd900002b415f90,0x1fdf9000001,0x1f57900001a815f9])) (N (N (q [0x3008085f99004d8,0x405a90001a6c05d,0x9000220805790002,0x20805710008a0805,0xd1004103c0571000,0xb148053900290b00,0x579000e148057904,0x290040539520083c,0x539000b01405b90,0x1601405e9001101,0x405f1040b0140539]) (q [0x207816da00021,0x143d5a000207861d,0x9000001061d90000,0x61f9000008861,0xd9000007816da000,0x7861d900000006,0x1d900001ac15f900,0x39015f90000078,0x15f9000007815d90,0x30415f9000038,0x15b9000038415b9]) Z Z Z Z Z Z) (q [0x648040539000b1,0x9805390400998053,0x9006b00405b90002,0x2ac057900004c805,0x7900005000579000,0x21c80539241b8040,0x529000b134053904,0x93405390c00934,0x5a9006a80405b90,0xb00c05b9000003,0x805f900018b005f9]) (q [0x580539000b0,0x740539000e8b0057,0x9000210405790003,0x58053900030b005,0x79000031c0539000,0x448057900210dc0,0x57900210dc055900,0x48005790050850,0x479000221005390,0xb03c0539001403,0xc057900002b005f9]) (q [0x4138040b2a14138,0x40ba2000409c03a,0xa00510040baa0436,0x8040b2a00041b403,0xaa000081503a9041,0x90040ba200040c80,0x3a2000212003aa00,0x1b803aa0000038,0xbfa000181415f90,0x202006fa000000,0xc31f900000680bfa]) (q [0xc0300c038a06018,0x4b39a400300c039,0xa140300c03920003,0x5c039a000303403,0x9a0601834031a060,0x18040f9900018040,0xf99005000c02ba04,0x2d00c033a00005e8,0x3ba002d034033a0,0x1804c1b9040180,0x41fb2000e00c03b2]) (q [0x860ff900000,0x13ff900000845fd,0x900000181d7a0000,0x3ff900000680d,0x7a000200c0f79000,0x340f7900000003,0xdda000000db7d900,0x3058079a0000018,0x1dda000300c59da0,0x300c15d9040305,0x8071a00020181d5a]) (q [0x83c15b900008,0x541fa2000607002a,0xa000000479b90030,0x8041fba000e07403,0xba04030041f3a000,0xe01803ba000083c0,0xfb9000205c03ba00,0x3403ba0000004,0x3fb9000205c039a0,0x605c038a000b80,0x43f9900000043f99]) (q [0x5bc3fd900000,0x5c15d900001cc2f5,0xa000010c2fd20000,0x5d67d9000005c2b,0xd200001282f5a000,0x205c3fd9001885c3,0xfd9000049c3fd900,0x1f83fd9000b880,0x3fd9000012c2fd90,0x3a03fd9000012,0x43fd900000103fd9])))
def p11u2d5:=d5 E 8 789 52 (N (N (q [0x4b40579000,0x68057900044e,0x8040539000006804,0x539001601898053,0x1000316098057100,0x1c58057100000,0xe00c057108030089,0x8053100000b0985f,0x390000160985f790,0x4008985f390000,0x4d8044da90000023,0x500479000400af00,0x52900006a00405a9]) (q [0xd0040539000,0xd100040539000c06,0x8040529004006804,0x539000d00808cb3,0x9001706804051908,0x601804051900060,0x6804051900a00180,0x4043908030083c05,0x31001c0180405b10,0x1c0180405310004,0x3d80405390000628,0x405390857018040,0x5190803190040531]) (q [0x38008141589000,0x4040e0028a00001c,0x4318900040d804,0xf39000000002aff,0x900000b460052900,0xb1ac053900000,0xb078053900000b07,0x8051900040f02c04,0x5900000018d33d90,0xb10405390000,0xe104057100000b8,0x5405d10000668040,0x53900006d0040539]) (q [0x400569a9000,0x200431a9000002,0x430a9000000861,0x69a9000404018022,0xa00000300431a900,0x4008140f2900110,0x8140f8900000400,0x40fa900040416802,0x2a00002d00431a90,0x400814c1290000,0x4004c1a90004040,0x9c022a0000138043,0x1a900000081565a9]) (q [0x2000443b9000,0x8860fb9000000,0x27c03b9000000884,0x5f990000005cc03b,0x9000003038033a00,0xd018033a00040,0x18040f3900000680,0x40f3900000303803,0x9a00000300c579a0,0x60180415990004,0x3038031a0006018,0x38031a00040300c5,0x71a0806018041519]) (q [0x2c5f9000,0x3047f9000000,0x382bf2000001854,0x15f10000000345b7,0x90000058345a7900,0x2c46f900000,0x47f900000000,0xc79f100000004843,0x7900000902c42790,0x2b3f90000,0x682bf20000000,0x3077f900000005c7,0x7d90000000683fd9]) (q [0x21146159000,0x586199000002,0x12c60d900000002c,0x60d900000012c3dd,0x900000012c3cd900,0x12c61d900000,0x12c60d90000001e,0xdf9900000002cde,0xd9000000620ded90,0x12861590000,0x1030f90000020,0x1861590000021ac0,0xf590000020780f59]) Z) (N (q [0x4040e00459083,0x800814050900081c,0x40589000002020,0xac790004009580b2,0x9000004004ada900,0x20e0ad5900001,0xc004ad8900000005,0x8ad39000002004ad,0x39000006004ada90,0x4d005790000,0x3e09805390000158,0x980539000000c540,0x5a900011305405a1]) (q [0x30085405a1080,0xc018040529003f01,0x8040539084001804,0x439007901804053,0x1081401804053118,0x140180405a100040,0x1804053900111d00,0xc0399000c1d00c03,0xa900040680405390,0xd00405b9000b,0x68040539000b068,0x40439001a018040,0x539001a068040539]) (q [0x180431a1000,0xb068040ba2000b06,0x8040aa2001a01804,0xba200080183403a,0x200030081443a108,0x50018040b2200082,0x800c03a208060180,0x40b020c03058040b,0x820c03058040a820,0x80300c03820c03,0x68040b020003008,0x140f810000000e17,0x7d90000020e030d9]) (q [0xaec0ba9000,0x814e9a9003f00,0x814e929000000814,0xd1a9004a00814d12,0x900040081430a900,0x400565a900000,0x400415a900000202,0x56aa00000002056,0xaa00040400444a20,0x40400414a90000,0x40fc02aa0000040,0xfc022a0000510043,0x1a900040400430a9]) (q [0x580442b9000,0x680415b9000006,0x80477b900000d004,0x77b900000000477b,0x90000068042ba200,0xd03003aa00000,0xd10002ba00000d05,0xc039a0000068043f,0x99000000006b7b90,0xd00443b90000,0xb80443990000020,0x443b90000100044,0x3b900000600443a9]) (q [0x7847d9000,0xb047f9000001,0xb8015b9000001b84,0x15b9000000002bdf,0x9000000048477900,0x900cb15900004,0x280c5b3900000003,0x85b790000018885b,0x7100000902c46790,0x120182cb0590085,0x182c5a390000070,0x2c5a790003058885,0xa7100000000077f9]) (q [0x5861b90000,0x2078b15900000b0,0x78619900000202c6,0xd900000212c3cd9]) Z) (N (q [0x12018140571240,0x3058140471000312,0x82c04f1000001894,0x5f100040400c047,0x1000b06814057100,0xb068140471001a0,0x1814057100080183,0x4057108030081405,0x21060b0081405a10,0x60b0081404a12203,0x81405810008018,0x405a1003a018040,0xba1060d008140521]) (q [0x700405b9000,0x18ac05b9000407,0x40539000307004,0x539000007004053,0x90004018ac053900,0x18ac053908030,0x888053108030580,0x4043900120180405,0x3924030580404390,0x6800405390004,0x2f80405390811018,0x405190028018040,0x53900006200405a9]) (q [0x3058140fd1000,0x3058140ed1000004,0xc0fd1000306814,0xf5100006880c03a,0x20003070040ba200,0x70040ba200030,0x81415a108030580,0x40aa20012018040b,0xa20012018040b222,0x403058040aa22403,0x58040a220003128,0x2c02a20000018940,0x3a200040400c02a2]) (q [0x20210279000,0x81517a9000004,0x11802aa000002004,0x30e9000000814a9a,0x90000040a002aa00,0x200430b900000,0x56fa900040f00,0x40b8200000f0040b,0x8200001581415a90,0x11101415a10000,0x21740ba900002e8,0x1415a90000001740,0xba900013b01415a1]) (q [0x603803aa000,0x4018042ba2000c01,0x80415a9000001804,0xe9b9013e1f80c031,0xa003f01804e93900,0x2003802ba00000,0x18054db100140180,0x415b1080c0a00c02,0xa2000009034033a0,0x1205834023a0000,0x702c02ba0000000,0x3803ba0000018047,0x7b900000580443b9]) (q [0xb8041599000,0xb8042b8200040b,0x8043f9900002585c,0x3990000020043f9,0x90000060043f8900,0x258043f9900000,0x87e079900003200,0x43f99000000005fd,0xa900042b8040f190,0x4190040f390000,0x1124f90000021,0x2124e90000000584,0x7b900000003861d9]) Z Z) (N (q [0x81900405a1000,0x4240040529000037,0x405a9000426004,0xb290000261640ba,0x900000413003a900,0x7014057900040,0x400c047900000d01,0x4057900000403405,0x7908030081405290,0x80180405a9000d,0x81405290003070,0x1405710000070140,0x5710803058140471]) (q [0x60b00c0519000,0x30380559000601,0x8b0055900000d018,0x55900006380c053,0x900160183c053100,0x6500c057100036,0x182c0471000001ab,0x571000001b0c05,0x71007e0e00c05510,0x110e00c0551001c,0x185c05510000070,0x405790046018040,0x53900000d0040579]) (q [0x183431f1000,0x581443f1000005,0x81442f100000400c,0x43f1000404140067,0x200002800c31f100,0x6018380b5208060,0x182c0a5200120300,0xc0b5224060182c0a,0x5200060189416d20,0x300c4bd20004,0x401806520000030,0xc31d1001a0300c0,0xb520004018140f51]) (q [0x1461d1000,0xf01415d1000070,0x1415a9000070814,0x15a90000551d80be,0x10000020203cd200,0x405814b900000,0x40b014e900000205,0x830b90000020b030,0xe900000208830f10,0x51430f90000,0x201830790000020,0x200e7900000209c3,0x790000021b43079]) (q [0xcbbb9000,0x3009d815b1000001,0x8045bb9000009038,0x33a00450900c031,0xa0012018045b3900,0x3058045ab900120,0x702c023a8a120182,0xc021a2403058045a,0x3900000000601b90,0x6803ba0000,0x2f80415b90011018,0x41599000001804a,0x9b90000000060ba9]) (q [0xc0a0040fa9000,0x40e8040f19000030,0x8040f99000020804,0xf99000400a600f3,0x9000000854c1a900,0xe80479b900060,0x83c153900000300,0x479b900040083c0f,0x3900000e0040fb90,0x57bb90000,0xb80415b90000000,0x443b90000020043,0xfb900000012c03b9]) Z Z) (N (q [0x840008140429004,0xa008140529004200,0x8140589080800814,0x42900000085405a,0x90000a302003a900,0x404004052900040,0x400404a900040400,0x4042900080096404,0xa9000800808caa90,0x40081405290000,0xc3c05a90000040,0xe803a900a0008140,0x4290832008140521]) (q [0x4a5879001,0x10b00c051900003e,0xc0539000000498,0x579000006038057,0x9000401854057100,0x140b00c0531080c0,0xa00c047100001d00,0xc2bf100000b00c05,0x3900000702c04790,0x3805790000,0x4cc05790000068,0x54057100000d0300,0x57900000d05c0559]) (q [0x2403058145a71000,0x900c4af2000009,0xc4a7200000182c,0x6af100000000c6bf,0x100000400c1cf200,0x200c4af200000,0x200c30f100000000,0xccff10000090340b,0x720012058340a720,0x702c0af20000,0x1282c1af20000018,0x1477f10000000941,0xbf200000d02006f2]) (q [0xa877f9000,0x3038555a00000d,0x18555a0004018a8,0xf590000068a80f5,0x900000700455aa00,0x3008a815a900000,0xd00455aa0000008a,0x843a908060180455,0xa0003008a80f890,0x8a815a90000,0x5e9a90004228,0x780b5200040f0146,0x1d100000201461d1]) (q [0x477f9004,0x60300c031a000401,0x8040f59003101804,0xf9900000200447b,0x900000180447b900,0xf038039a00000,0x700447b900000000,0x447b900000003857,0xba00000700415b90,0x18ac15b90003,0x88815b10000020,0xcbbb90000958041,0x5b900000197415b9]) (q [0x4030042b2a080,0xc0a018022a000403,0x104031a000400924,0xf390000000ac0fb,0x90004270040f1900,0x20ac0f3900040,0x8880f3900001400,0x40f390000008540f,0xa90004060040f290,0x11060040f890000,0x1f8040f390004200,0x40e390000210040,0xf9900040a0040f39]) Z Z) (N (q [0x41180479000,0x40a00479000002,0x200479004600814,0x529000404004046,0x900081880404a900,0x2800814052900040,0x4004043900081000,0x404a900001581405,0xa900011101405a10,0x41581405290000,0x1581405290801110,0x1405210001110140,0x521003f008140529]) (q [0x8f80405a9003,0x20085405a1000026,0x42ba90000000fc,0x99390000021b8047,0x900000b120052900,0x437120046900006,0x580405a900000b03,0x8053900000f03805,0x590000070b005790,0x160188805310000,0x4a405790016018,0x2c043900004280c0,0x53900850182c0439]) (q [0x80300c038a000,0x3008140f89082701,0x8040b2200081380c,0x3a200000000d6ff,0x100000181447f100,0xf0380bd200000,0x701447f100000001,0x447f10000018145b,0xf10000090380b720,0x450900c0b520012,0x18145b710003058,0x145af100120702c0,0xa728a120182c0a52]) (q [0x401804c139000,0x6804c139000300,0x83c15b1000001804,0x79b100000031803b,0xa00003d80415b900,0x3bc03ba00000,0x6b9b90004031e,0xc031a00000331403,0x1a00003d8040f990,0x570180415990000,0x1805ef990003190,0x415b10003190040,0xf910000000a847f9]) (q [0x20340f59000,0x680fd900000d,0xc0f59000000003,0xff900000183c5b7,0x100030583c5a7100,0x182e0cf100000,0xe0df100000e00,0xd67d100003f00c79,0xd100000880c79d10,0x18f1ebd10000,0x185c79d100000e0,0xc3fd10000000044,0x7f900000180517b9]) (q [0x4df99000,0x6004df89000000,0x855fba9000000854,0xdf8900000085415a,0x900001f805f13900,0x21004b19900002,0xa80415a900000000,0x431a900000202002,0xaa00002080415b90,0x4031ac031a0004,0x3078031a0000030,0xac15390006008881,0x539000002018bb39]) Z Z) (N (q [0x3160085f59080,0x3008085f19000d00,0x8085f1900034d804,0x5890000415b8057,0x100000e208057100,0x290ac0539001c2,0x9004053900000f01,0x405d100040f01405,0x5100000405804b90,0x40b004e90004,0x405804390000040,0x5804390004040b00,0x4690000040b00469]) (q [0x1d15403a9000,0xe8ac0539000420,0x80405390000030ac,0x53900010a83c05a,0x1000c0e00404a900,0x610083c0539001c0,0xe8040539001c0300,0x4053900040b80405,0x3900040b80405190,0xc0b80405890001,0xa83c0521000c0e0,0x404290000978040,0x5390000a48040539]) (q [0x3431f9000,0x2043f9000404,0x18065a00000300c,0x31d90004018140f5,0x900000400c0fd900,0x40409c067200001,0x380c31f100000700,0x40baa00030081415,0xa900040400c02aa0,0x180431a90000,0xd0040baa0000040,0x3403aa0000008144,0x3a90806018040b0a]) (q [0xb8040f99000,0x4018040f99000401,0x8040f19000305804,0xf990003058040e9,0x900002f8040f9900,0x3100040f99000c0,0x18040f8900030096,0x40f990040018040f,0x990014018040f910,0x68040f990003,0x68040f1900004e8,0x40f99000001c5c0,0x399000000006c7b9]) (q [0x20184359000,0x205c0f5900000b,0xc0f99000000038,0xfd90000018b00fd,0x900040b00c0f1900,0x20380f5900000,0x18380f590004018b,0xf5900002300c0f,0x5900040182c0e590,0x900c0f590012,0x182c0e590000140,0xc0f590000018540,0xfd100040600c0f59]) (q [0x1283f59000,0x50c3fd9000000,0x50c3ed90000005a0,0x3fd100000059c3fd,0x10000230040f3900,0x200461b900042,0x2878031a00040f00,0x4619900000200461,0x9900000000461990,0x3580415b90000,0xf00415b900000f0,0x41599000000c341,0x5a9000000174edb9]) Z Z) (N (q [0x3600040531000,0x4019300339000001,0x930b3b9000006930,0x3390000070a8057,0x900000d0a8057908,0x3008a80529000d0,0x8a805290004008a,0x8052900006b80405,0xa900001d00455a94,0x8031b80405090000,0x158085f39001c008,0x85f390016018085,0xf190000070085f59]) (q [0xf0040599000,0x4358040539000027,0xac0539004e00888,0x53900040f004053,0x900040f004051900,0x600533a900630,0x8540589000000a6,0x42ba900040085405,0x2900042a80405290,0x400405a90014,0x85405a1080c0a0,0x40429000000c380,0x5a900001d0042ba9]) (q [0x4041b4022a000,0x3680431a9000400,0x8150329000004005,0x3a900320081415a,0x10004040c802a200,0x1900431a100002,0x400415a90000021b,0x802aa00000000525,0xa900000001447f90,0x201cfa0000,0x200c30f90000000,0xcff90000000147,0x7f900000006810fa]) (q [0x8060182c021a001,0x20300c031a240601,0x82c021a00042f818,0x31a00061400c031,0xa0006018042b8208,0xc0300c030a00061,0xf80c031a08400300,0xc021a00040305c03,0x1a0000030043f990,0x403034031a0000,0xd018039a0000030,0x44399001a0300c0,0x31a0806018040f19]) (q [0x5443f1000,0x313ff9000000,0x380f79000000068,0xf7900000000061d,0x900000001847d900,0x30581d1a00000,0x2018475900000303,0x8595a00060b00c15,0x1900000303815590,0x6018b015590004,0x300c2b520000020,0x183f590000030341,0x55900000001877d9]) (q [0x122779000,0x20540f79000406,0x500e79000002104,0xf5900000000209d,0x90000002fe09d100,0x1d9f900000,0x3b185d90000003b,0x173d90000005b079,0xf100000010479f10,0x117b790000,0x1843fd90000001,0xcc3f5900000010c3,0xfd10000000543fd1]) Z Z))
def p11u2d6:=d5 E 7 317 61 (N (N (q [0x2403,0x58040a021080018,0x9416010128400000,0x6250080b42000808,0x18040421000b068,0x40a029080058340,0x2050108400680601,0x280a42001003068,0x405210004040e00,0x2020480000101001,0x2b0a400000838009,0x5a12000000968040,0x5390000000680202,0x9c800000c5626014,0xc40000002b130be7,0x20000046a0040429]) (q [0x4a21f880000,0x10a0030c1c400000,0x2819fe2000012,0x300c4a520000030,0xc16356880000000,0xc031af4400001006,0x1838a4000004030,0xc4a520000020180,0x6182880000000c03,0x33f440000060e028,0x1ea2000803058140,0xe5100000900c0a07,0xa8800900c1605039,0x44000006250581da,0x2000000018940fd1]) (q [0x5834022d1c80000,0x160111ae400000,0x88f72000000,0x900443390000090,0x2c02211c80000003,0x4010ae880000000c,0x8ef520000000b8,0x477990000000680,0x21fcc80000000215,0x10e840000000c4f8,0x752000000070040,0xf390000000680207,0x9c80000000c0111e,0x64000008060088e3,0x200000003038571a]) Z Z Z Z Z) (N (q [0x70040a029480020,0x200601010a400003,0x4010280a52000008,0x6804052900000f0,0x380a02a880000480,0x625011c400001003,0x7008e2000004018,0x94047100000702c0,0xa02388000094160d,0x11c400000025068,0xae200001a0400c0,0x4710003070040a02,0x9080000380205014,0x84200c1601028084,0x2002403008140521]) (q [0x900c4a2d3880000,0x24031abc400000,0x12018d4e2000000,0x400c46f10000000,0x1006357880000000,0x60e0c3c400000004,0x199de2000000068,0x145b710000058340,0xa2d3880000001605,0x11bc40000000b068,0xd5e2000000000346,0xbf10000000680618,0x788000000240510d,0xc40000240b02884e,0x20000001282c42f1]) (q [0x1c5ddc80000,0x240111ce400002,0x4030096232000000,0x70045b390000000,0x4806a79c80000481,0x601118e40048060b,0x9603200000e058,0x45a3900000900c1,0x6a71c80000000001,0x1dee40000000c008,0x8f52000000070042,0xba20000018042a0a,0xd080000fc06017c4,0x64000000400088d7,0x2000000068045b39]) Z Z Z Z Z) (N (q [0x411802021480000,0x205001010a400003,0xc010280b0200081e,0x81405010000000,0x2056025480000101,0x2b010a400000008,0x15808520000081f8,0x404290000020200,0x2021480020206401,0x10840000086e008,0x8520000001f9300,0xb290000020209801,0x148000000104c2ca,0xa40000000807008f,0x20000000d0200479]) (q [0x300c0218c480020,0xc020503c2400001,0x30081f12000808,0x1380c02220000138,0xc0218d080000001,0xc05187440000001e,0x288fa2000000090,0x14477100000900c0,0xa58a880000001c05,0x16dc40000240b028,0x8ce200240305814b,0x5100000702c0a2d,0x388000000062516b,0xc40000001207094e,0x40000450900c4a52]) (q [0x4,0x605002071480000,0x10820103c6400000,0x400af672000000,0x8543f810000000,0x2a23f880000000,0x151dfc400000000,0x4f857e2000000030,0x5847190000000185,0x823ac80000002c0e,0x3c640000000e160,0x1eb2000004018540,0xf5100002300c0207,0x8c80000001c01186,0x640000001e0088f3,0x2000000000ac47b9]) Z Z Z Z Z) (N (q [0x68042a029080000,0x681801014a400003,0x440008087200001a,0xb80405190000030,0x3802028c80000180,0x62b0146400003406,0x80a32000000630,0x405390000003bc0,0x2029c80000001c4c,0xce40000003f019,0x32720000000d1300,0x3390000070045402,0x948000068022a014,0xa400001c01010be3,0x2000003158085f19]) (q [0x1c187c80000,0x433be400000,0xd061f2000004,0x300c30590000000,0xc67ec80000101,0x30396400000827,0x1860e2000000000,0x9ccff10000000040,0xa23d48000000100e,0xaa800000803008,0x6152000000008147,0x7a90000000681001,0x5500000001a010c6,0xa400000008008875,0x20008080300c020a]) (q [0x258583c990000000,0x1096452c80000009,0x616182640000081e,0x96232000004258,0x7802990000021140,0x2308c80000109601,0x1826400000004008,0x6152000004030046,0x1190000021ac0207,0x8c80000103c0103c,0x640000000400c4e7,0x2000004008540f29]) Z Z Z Z Z) (N (q [0x400c0207c080018,0x34020503c0400000,0x3800aef12000004,0x1c00430890000001,0x8c0299c4800005c0,0x215016040000000e,0xa80ae200001e070,0x405190000000385,0x6029c80000301c01,0x14a4001006010a8,0xa42000040070040,0x439080c0a00c0202,0x1080000e806010ae,0x8400001c0b008087,0x2000000070040539]) (q [0x10105d5480000,0x10013a2a400001,0x3f009d052000000,0x20ac30a90000020,0x444185080000028,0xa010c2a400000806,0x86052000004040,0x40e290000021680,0x2181480000101001,0x300a400000827008,0x6052000004368043,0x290000020200281,0x14800001064010c2,0x840000000400a495,0x20000000002046f9]) Z Z Z Z Z Z) (N (q [0x58040a215080000,0x20060110e8400101,0x500180444000050,0x180431a10006018,0x38020581040300c1,0x6010280800480c03,0x81604480c03058,0x40a020006018941,0x6014100000180625,0xe0800101006018,0x404000006018043,0x181001a0300c0205,0x81000200c020503c,0x4000c16010281f0,0x200060b008140e81]) (q [0x45423d480000,0x22a1dea400100,0x6011501e12000004,0xf014b1510000021,0x2c3c056880000108,0xa05185440000084b,0x28c1a2000000020,0x7830d10004228780,0x2058100020780205,0x1860400000801028,0xc302000000008146,0x18100000f0040a0a,0xc08000000ba7602e,0x84000008080f0050,0x4000000040ac14a9]) Z Z Z Z Z Z) (N (q [0x900c4a015100000,0x4806250088800000,0x60b008d542000000,0x18046ba10000040,0xc1c015100000100,0x62500a8800000803,0x86142000012068,0x40b220012058340,0x2051100000381601,0x2a8800004a0b068,0x544000003008147,0x7a10000000941a01,0xd10000068100300a,0x880000060d008634,0x200000b0081443a1]) (q [0x12,0x182c02070c80000,0xa0060103c6400000,0x6010a81f0200080c,0x18040f0900001f8,0xc02078c80021000,0x601038640000080d,0x81e320000000d0,0x40f9900000d00c0,0x2078c80000000001,0xad6e40000000000d,0x3372000000033180,0x31a0000003bc0c01,0x8d0000010f60103c,0x64000000c50081e3,0x2000000070a80f59]) Z Z Z Z Z Z) (N (q [0x202006072880000,0x68060503d4400000,0x300adf42000003,0x81447a100000f0,0x380205c100000380,0x20511e8400000001,0x288f42000000019,0x740ba10000018040,0xa2dd080000481c01,0x2c8801142403008,0x1604002403008145,0xb210003058040a2d,0x5080090381601028,0x8a2848060b008140,0x448060b008145a21]) (q [0x3038020a8c80000,0x18062b0546400000,0x8060197632000806,0x18042b020000020,0x18021f8c80000181,0xa010546400000006,0x8ef32000004030,0x4431900000205c0,0x2078c80000001c01,0x3e6400000003158,0x1f32000004070040,0xf190000018380207,0x8c8000010062b03c,0x640010060b0081c3,0x2000012018040f19]) Z Z Z Z Z Z))
def p11u2d7:=d5 E 6 90 59 (N (q [0xc4a0b0081,0xd0200000c4a0103e,0x40040400c020700,0x803403008140f010,0x1c010a80a4200,0x103f260a4000,0x403802021480001,0xa04004042900781c,0x10280a0200900c4,0xa010108400801838,0x202108008031280,0x4042100381601028,0x84201282c1a0101,0x840001283402029,0x803408018040421]) (q [0x34030086,0x142000048020510c,0x84012058040a2110,0x8000250580442a10,0x25008874200,0x214006010c084012,0x300c4a0101000c0,0x3058046a8100000c,0x3008d7020040180,0x60e008080040300c,0x4a01010008060180,0x43001000c1c01028,0x1e0240182c020503,0x804012018040a078,0xc8060b008140e01]) (q [0x900c16010296,0x200702c0205168,0x840120182d4e0510,0x800003128045aa10,0x240e128044402,0x2848062500808012,0x1894022d1080001,0x2018046aa1000024,0x3008d4420000200,0x60111a840000200c,0x2355080000d0081,0x45b21002c1a01028,0xb44200002c020511,0xa840000583402355,0x800000068046ba1]) (q [0x42819,0xce20000480c031a9,0x4400002018063528,0x8000040300cce510,0x24031281ca200,0xc163503b40000,0xc6a07e800000,0x8018380e51000008,0x31281ca20000380,0x205186040000f004,0xa23c08000120081,0x4472100480601029,0x6202000038020516,0xc840000900d4e059,0x80240b008144621]) (q [0x10961e0081,0x5020021140205184,0x4004258040a3040,0x8000040f00430810,0x40319cb200,0x827339c4000,0x2002235480000,0xd00430a900100c,0x300860120020200,0x601038240041380c,0x218108000000909,0x4467100002403129,0x60a20000001c2516,0x9c4000000481c353,0x88000450900c6a51]) (q [0x212c8a010c80000,0x85447a1000000,0x10a8ef420000013,0xe010ae8400000018,0x56238c800000070a,0xc0f19001006010a8,0x1e020000018c0103,0xc640000212c8a052,0x880081e00814b101]) Z Z)
def p11u2d8:=d5 E 5 17 52 (N (q [0x12018d4b050001,0x2018d40e50000401,0x8d40e50001212804,0x4621240312804b00,0x1000e128045a2100,0x12018954e2100120,0x70046a218a120180,0x46a012406018046a,0x10806018046a012,0x403128040e01060b,0x8d40e800003008,0xd40f801003070040,0xe010803128040e01]) (L 0x84b228040a01) Z Z Z Z Z Z)
def p11u2d9:=d5 E 4 3 50 (q [0x240300,0x8d4b000900c02350,0x3800803008d40e00])
namespace Cp10u3d7
def R:=l0 B p10u3d7 (fun _=>none) 0 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p10u3d7 i n:=d4 jb ok
theorem a0:R 0 1 0=true:=by decide +kernel
theorem safe:∀ i t,p10u3d7 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp10u3d7
namespace Cp10u3d6
def R:=l0 B p10u3d6 p10u3d7 1 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p10u3d6 i n:=d4 Cp10u3d7.safe ok
theorem a0:Q 0 [0xcca4bab6527,0x4906f9c86ae0b205,0xb82e6481b815c33]:=by decide +kernel
theorem a1:Q 16 [0x7f312a01f903807,0xe8e6807d0e50bab6,0x50259735d7e03711,0x62a166a19a400ae5]:=by decide +kernel
theorem a2:R 32 13 (p [0x438a1c0f981d,0x981f563e91f681f5,0xe7e91f6ac7d563f9,0xbcff302b8b604125])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d6 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d6
namespace Cp10u3d5
def R:=l0 B p10u3d5 p10u3d6 45 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p10u3d5 i n:=d4 Cp10u3d6.safe ok
theorem a0:Q 0 [0x4385c770,0x10eb2000ae180579,0x2be97caeb98001,0xe2fd9a4336019dc0,0x300570802b82273,0x325ff91910002b8,0x807825ff02b9dc64,0xca80fc25ff15c32,0x7719032a01fcc647,0x300057501fe17c87,0x5748c80aef70cc3,0x2ce6175cc003f2bc,0xe6172be60af26618,0x7c570b95f305700,0x1cdc33b806770677,0xae4873700cee036,0xc1981f78be4be4ed]:=by decide +kernel
theorem a1:Q 16 [0x243091005704,0x850e14887503fb57,0xb7ae8601fc40ae07,0xf680057900576600,0xc07f15c0000c01,0xe921c017c01810e,0xe715c2eb9800be01,0x9dc19dc2b82e0cee,0x19dc010e2e17c02f,0x8870b887002ba57c,0x15c01b6078bf0018,0x43bdc15c021f4bf2]:=by decide +kernel
theorem a2:Q 32 [0x2484f0,0x427cc47c5413ed48,0x9da181c302f893b,0x4919fc4be4ed25fa,0xe3c97c9da07d88fe,0xc9da59b966e0b985,0x5f883733806f211,0xe7d417e71eaaf8d0,0x17e51dd9805c28cc,0x15c2e0ae1766170e,0xe04f841ce73981ca,0xe3306066170cc030,0xae07027c0ff476,0x827c15c0000310ec,0xdb7b8aecd64cf433]:=by decide +kernel
theorem a3:Q 48 [0x20df71c5c,0x7509570b21142e04,0xb1ab84eea909e287,0x48213c40575af190,0x6d79204f4c93813d,0x324e3a04f4d2704f,0xb5ee9f24e2a3daf0,0x9eb3f49ed7806d7c,0x827daf4d2728f6bc,0x27a693884f1043e6]:=by decide +kernel
theorem a4:Q 64 [0x4fc21c3dbf,0x3047d61be5700001,0xf6f5ede5cc2b800d,0x301a601800a11fd5,0x166515c280570004,0x7c2908fe60ae0007,0x3700c021c2ea2770,0xcee00cee062403,0xfc12810e176cf75c,0xc0cee00677065818,0xeea7706770c0a2cd,0x33b800063b80c0bc,0x7fa57f41fe0ae00,0x1b600c0f1c3c7059,0x6f8573810e1502,0xf106f805e87aaf93]:=by decide +kernel
theorem a5:Q 80 [0x438,0x10dfcb4010ea8704,0x3be10e5dcf5437e5,0x706038000624ba92,0xea4ba86050cfcb41,0x6f086c2a2a0cf8c,0xd433143090cf8cf4,0x42e695d0903e9336,0x40a7319cc17f121c,0x224ee914e6320af8,0x2006d9410015cb29,0xbc27e17f264bf408,0x7981857d37c37c99,0x2fd0ae00006d8a4b,0x90c813f087019cc9]:=by decide +kernel
theorem a6:Q 96 [0x2c810625f0a3,0xa21f2ba847e8750d,0x43ff2daf85492e91,0x92887f312421f43e,0xa1c0e1a95d9e9273,0xa497140657910015,0xc3fea087fc0751d1,0x4f5980e5d660c156,0x5d420660c330b99e,0x8410e7bb67bae603,0x6c36c0c0d8338e0e,0x8be0c0b71d42bc4a,0xb85ab822b9c11615,0xeaea241380e182f0,0xd1be038745f0f59a,0x76403360000f4184,0xb00438227304b0a8,0xef840708728cae6]:=by decide +kernel
theorem a7:Q 112 [0x4bfe,0x10e196c32115fcb4,0xf22571500870a1c,0x421c2df5cca1aca,0x95c316f95f4303e6,0x18afcafa57060380,0x677000c2b80000c,0xcc33be600eae0677,0xc4588b15008a7,0xf3533292ead94943,0x922070a7c4178a37,0xf371eba08a7c15ce,0xe5015cc598a81980,0x837846e42a29332a,0x43391009fc0c2404,0xed0c0e182f1a189f,0xc12fa4070a14998e,0x65724051211fe629]:=by decide +kernel
theorem a8:Q 128 [0x18f93a,0x1ff19fa649e47463,0xe07d24e875afb2f4,0x71a8750bfd0e32ea,0x3834afacbd1cd117,0xfb2ea3b687e2ff00,0x9c65c1aa1fe665da,0xa3e6b5f565cd51d6,0xbe004e32e0d51d98,0x57900cd8018004fe,0x19897c0e13f09f13,0xccffa0711fc37c27,0xc4f71fa0872ff801,0xf988709101c12ff,0x843865b0a845bf2a]:=by decide +kernel
theorem a9:Q 144 [0x951ef921dfe,0x648a6c500ae4ccc4,0xbe41f4df47372e23,0xf4df47350e28719f,0x8ffd473f2071efed,0x1cd1ef8438637f0c,0x7d981511cfc81e47,0x7e28e340efd39821,0xc645398dfd2138e7,0xf2e21f4df473473e,0x87d1bf81e8e6813b,0x8433721516726648,0x6635f2cdcb3750c5,0x90a35f906be51dd4,0x770170b9cb30570b,0x82b85d985c3b8128,0x4a118fa84acc0cfc]:=by decide +kernel
theorem a10:Q 160 [0x147c072e,0x60c53f3326f947f4,0x5be03f32fb5992fc,0x9ffa2bf00f997da4,0xdf4381f493ee9f34,0x9bf9b48fe0759fb4,0x97f9857688be181c,0xb3f1a49f2ba91fc3,0x22fe6007c700036c,0x28024197146fe679,0xf5d285d5b282472e,0x14f8837c43fcc17e,0xba19050246f890fc,0x8df263421f847748,0x5c39848ae1702b8,0x5c0ee17199216726,0x6a0d266170cc2e00,0x5447bea24974010e,0x292031399483e039,0xa8425a2a021ff814]:=by decide +kernel
theorem a11:Q 176 [0x4390,0x7c0e17f09e59f25f,0xb9703857c2795fc9,0x7ec80709e85f03ec,0x81c7be49fb5ebff8,0x8fe89d89e59f2615,0xff62793688bffd4d,0xa11406453f054394,0x54201d451f1513b,0x82b80a8403a89fe2,0xa2770570740a4df1,0x3b4613e3a7f17b4,0x292fc40ed1a5f8e9,0xfc5ed5d2af81cb3f,0x68486613f249f289,0x613e192bc88351,0x1fc34bf1157caf23,0x22006e76c45f0003]:=by decide +kernel
theorem safe:∀ i t,p10u3d5 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11)))))
end Cp10u3d5
namespace Cp10u3d4
def R:=l0 B p10u3d4 p10u3d5 192 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p10u3d4 i n:=d4 Cp10u3d5.safe ok
theorem a0:Q 0 [0x30,0x712c4b12cae9e677,0x4dc4b4dc415e208f,0x857807a6f99dd370,0xf4dc03c3232322e,0x700fe0015e0e07f8,0xaf01be77139dc4e0,0x3d07ebb1c4f07ebc,0x1d95f00be0009c01,0xe0643914bc8b9e0e,0xcaf91807cc1db19e,0x8c6e8d8e007e475,0x918dc461b80bf067,0x70cae0cee013e196,0x5701fc4e02f84627,0x1fc746fc698613,0xfdc0db0d30c27fb8,0x313831386586270d,0xb0db0c270399640e,0x25e938d039856c8,0x1c12f49c690ed802,0x1f343801f503b528,0xf897824e43b621d4,0x21c2b825e9dfd40e,0x93b39672fcf9995,0xc0e097a4e0d090b9,0x2015d2afb4303897,0x8364212d8c0e9389,0x7a4e364007d40fb2,0x8f8979270ae9cc2e,0x5719007f39ccc6f,0xb4e3c4bc12716608,0x240015d276b8f038,0x978d33000db181c1,0x2f049e400f8ae000,0x6d5dff181c4bc127]:=by decide +kernel
theorem a1:Q 16 [0x21db10eda9b4386,0xe43a6180021d2e04,0xfe876efc87647c02,0x1f0872817e10e776,0xc29fcc2e18ee173b,0x83fea0439ef876cf,0x70bae606770d2e09,0x7c34c0cee19dc34c,0x33b819dc33b86770,0xd30c6e3b9bcc2e77,0x7fcd8ee18dc138e,0xe10e1710e3dd733b,0x8031b819dc033b81,0x9dc38c00db15cee0,0xc4e2ba79a889f31c,0xc33b8007570077c0,0x6d804f8604fe04b,0xe0874d0ef750c23a,0xe3ac8c6e8d38c37f,0xb8469c6372356b04,0xfa3a37e34dbbf0c4,0x390657011c1c01bf,0x11d6047e23a37d,0x19b06a18838c3708,0xdb475c61ba34c047,0x58033e04625e007f,0x190ed8876c872c87,0x6c06021c3790eddf,0x90e58087c8790871,0xb8ee19dc9e66cee0,0x9c7700875cc0031d,0xc1ff00038c03138a,0xe5861b818e60032c,0x3be00bf80dbbf10,0x6570469806fc047d,0x70c9811c07e15c19,0x186e8cb11b646670,0x8cb00cf88e0e2304,0x3ed9dc1ff6deed9d,0xc4e0ef800df833e3,0x77dc009d2000bf86,0x5c82be02383c7d79,0x2c3138032e4b0db0,0x36c34c36c313832c,0x34e409f834862706,0x32f790c4e325a408,0x11f4e6339d5be02f,0xc243850e24403c2b,0x807a6e2970857cd3,0x7173c803c0315e06,0x9809f036c0db019b]:=by decide +kernel
theorem a2:Q 32 [0xe7e3032be8,0x60011b03e8d34701,0xf88c4e008e4e47b1,0x9310e6cee0cee10e,0x770718ddb4c236c8,0xc1bb60ddb0cd8613,0x866da7806d80cd80,0xc37f1d06be0ae80,0x36aa4e1b4182be60,0xd3019f834c00cae,0xd199c08cb018f83,0x2c43700119b0dfc4,0x188c6e8cb90dc008,0xcb017f88f401afc6,0xd867706770cae07a,0x1867e0c7c17f811e,0xc763f86270db0db0,0xc4e1b6189c309c3d,0xc4e07a189c31387,0xa003780300de53c4,0xb0233698376c019b,0x909c36c03d010e6c,0xf736f759043b725e,0x78792f390db06dc9,0x61a72581b72d8698,0x6d81b9c373813f0d,0x30043b610e1b8c97,0x21b8c961810e5816,0xfa1f3004392010e6,0xdee0ceea571186f1,0x960afc466c29f01b,0x8181bb60db031dd4,0xb0c4e25e189c361c,0x439ef398043a72b2,0x9fc10ea087548b5,0x2d9d5bf98005be00,0x874d2da926621d8,0x7015f8874c873ba8,0x10e012f8007210e9,0xdb192e43138c960,0x350c4e0c9dc39190,0x8015c12ddfa730e3,0x6e4b8e457c7211d7,0x25c7d72363823f46,0xdc9611b725a380fc,0x8dd78ccf1d71f5e3]:=by decide +kernel
theorem a3:Q 48 [0x21c57,0xdb15c375365701d,0x4deae6575cc73466,0x4fc73d15dc78083e,0xaed1d2b99c6cff,0xc8720ffc33919d90,0xcda80e180e0db00,0x61707a0f4185d9,0x81db55d43590c3ff,0x50d1e8eb30b99c99,0xc800c0700030b8cc,0x38c07501c046370,0x8eb47a08d8e023d,0x13dc0998dc20384b,0x480020333dc0766d,0xbdc407cdb7b90ecc,0xb2665717995c41f0,0xe8cf467233c8b905,0xa634e84b244000ff,0xc007181f3107e30c,0xae187fe57ce30caf,0xa1cde303c6078c4f,0x181e36e303c6dc60,0x7023b1fe3d8cc78f,0x631391ec6c78c4f1,0xe920c89232322000,0x1b60d81f069836c0,0x6674ea7649a5b48,0xc884819192e730f7,0xc6730efd425106fe,0x4ea7440f7c043a72,0x775915e08cb8c6f2,0x5918dc469c9611a7,0x1b6462e373a3ebc6,0x992a091039f48871,0x92f319617e41919c,0x9d9000c3bf50e7f5,0x581f143a86bf9b57,0x400613b6d0da98ee,0xf36d5bcd730cee0,0x1b03e0d3036c033,0xf00cae01801186e0,0xc4e0d30c3711d601,0x8f80460efc350c41,0x8236d1d68c6e8d30,0x475805fe023d47a]:=by decide +kernel
theorem a4:Q 64 [0x21f315f3,0xda0607d271a2,0x7b85ee32f7043c8c,0x89fe267fd451f38f,0xc8f8939451f562a,0xb50c9b9b02e7225a,0x8adc7137c0656039,0xb89581abd0f43138,0x4385c21c77004ff1,0xf9824cffb4e3cc8,0xf824e22467919c13,0xfc8705d233843a46,0x667499c2e26fb5c7,0x81d3df8d012001ac,0x4033d0e84b334e6,0x712b80f1ce5995c,0x5e657127c1e62708,0x319eb3ac33138031,0x199c232c08fe000f,0x432600608bea07d1,0x2fc1bf92712fc310,0x301196043f119602,0x3d475846274615d3,0x985c0ae3222fe627,0x3127db9883e1af84,0x3e0938b301708240,0x15c51c3ff039dc1,0xff1a660006d8c0e0,0xc7c311fc127908be,0x2b80006d087f181e,0x30bfc127010e1793,0x3b617933a926d985,0xe4b6c2f25866179a,0x5ff333c99f396d2f,0x2f76deedbdc2b85f,0x30be6176c2e024f7,0x87330b880f203a4,0xb915c1204067a9d9]:=by decide +kernel
theorem a5:Q 80 [0x2cc0ad903b,0x642df49c6c88167c,0x196036c6076c615f,0x893b4de6575cc59b,0x60715d4072b80ea2,0xb993f1cc18aecff8,0x93e00573b86358a,0xed1d15c4e906667c,0xc17002cf80617060,0x3b80bb59ff0389c2,0x9f049c00c0004758,0x8fe000c4e0f41e8,0x309e7314fd50e22f,0x81f45bf0efe4fa2d,0xf8350c40c0046c9f,0xa38384758087e008,0xeb47a8f5189f30e5,0x9a1df9f33495c0ed,0xe7c27f49c1b218b,0x3e485c9002b8613d,0xa181c3097c1a56cc,0xc280015da0181f12,0x715b2a1c54b94415,0xfc52c428637c04bc,0x49ca0570288abe09,0x79c7825e24e00053,0xf502076a37f1a24e,0x2bf82b829f90ec9f,0xe8c0fc9da157cae0,0x61700369c7825e0,0x93853f90ae0c2e00,0xda64fe303b4127]:=by decide +kernel
theorem a6:Q 96 [0x21c2791,0x96008c0e8c6e011c,0x1d4970146e203b31,0xb800a0819814dc2b,0x85d440001b600db0,0x4f62f12721cb021,0xc0015c013d8bc989,0x38872c0872c010ed,0x82bc8009e4c49c31,0xae043802784c49,0xc14c04f4d2700021,0xc04f5af26c5e24e2,0xa2a3daf09e9e2f49,0xc010e2b30013d8bc,0x27221c13ed79324e,0x21d47b5e13c9a4e0,0x5375021700030b80,0x12e5a6703825e24e,0x12da407901c92b8,0x122750418198ce9d,0x4ea44e0730b2071b,0x21efa4e3448c8890,0x416fe425198dfc73,0x338654425f93a9d9]:=by decide +kernel
theorem a7:Q 112 [0xaae1ab8c828,0xc4fec5e95fc2624,0xe8c9cff7e69ccb96,0x65709e1ccb07989c,0x20c19827818ceccc,0xf2197cbfbe8e34f9,0x324e28c7ea38cfff,0xbc9a4e34f86233f8,0x3011daf232c11c1c,0x2313918ce8e0e1a,0x730b8cc488cbe120,0x9e4c12710902e09,0x23382e218ff31911,0x9817d013c9893998,0x1809e13049e432,0xf95c63f0000d475a,0xf04f260938012509,0x6d420c0cc674e93a,0x187c087084f0ae63,0x2753350c84182efa,0xc0fe8709eb274e3b,0xf117fd430bbe2309,0xe2383918dd1968eb,0x1185c2580011924b,0x8497125c125c092c,0xa025b99ee43b36d,0xee43b36c2e39969a,0xa4ccae13c3996193,0x80cccf233c8b0298,0xd23384b2464443fe,0xf10e9cc278579389]:=by decide +kernel
theorem a8:Q 128 [0x50b80a87036f9465,0xf013d6bc9824e50b,0x9457150e057547ea,0x3ad7827824e21c30,0x10f210e35f8a3ad7,0x82793127073f502b,0xa68e30f87df4e4e1,0x81fc278862b98435,0x3306206a10e3ea3d,0xfd1c5ff272706ff1,0x51c5df0f3e9a4ea1,0xc8f3e0c008c2788e,0xe0011968db04627,0x4658dbea181fe8e3,0xbfa0ff939446bf51,0xc75f81fcecfa4e3b,0xfe61a860ebf20047,0x6bc2383808fae231,0x391c1c462791cfc1,0x5c1b7e409ec5fa64,0x9c4ae03d22b84aef,0x74e7237f88d7e066,0x4c04f317e4c49c38,0xf8dfe00617000c01,0x3c9824e1b7e4ae23,0x5f830b8000351d6b,0xc13cecf824e04b00,0x15b0919c3a1496c]:=by decide +kernel
theorem a9:Q 144 [0x589eae27,0x1e5a783c589cbeb,0xc1c4e5809c67aef0,0x44f8270b5715bac0,0xd4eed8152e475aab,0x1380d584ff7289c0,0xd5b6227066c313aa,0x6032a43f805e0ddf,0x92f26bde43f82b80,0x36c00300bc26217e,0x308fc996f7aa6a77,0x2f1ca218955808c3,0x754d5b54d6b8d38e,0x3f1ae0e30701194,0xf72bdcaf70438840,0xfa8178907e05e134,0x3b23e4c241fab156,0x2ad4271c0b21ac55,0xb8e3ff9408380656,0x3c7089d43ae17b88,0x73b82b8040f88748,0xa0017a1d91f098a7,0x39ef21481f3dd4f7,0x928438ab3338ae75,0x5c7ff002f7bcf7e4,0xd2d810e1b8c96180,0x43e610e588712019,0xd58ab505c0af0525,0xd7157c72810700ca,0xc1138875c010e6de,0xe0c08cd9646d806e,0x6dae066c1b6ac1ba,0x619b0627561b804a,0x6a3f02581180,0x2a06d7812c1dfc,0x4a32a21a7d730086,0x54001daf025800,0x60163149622c1454,0x8716d7a875f43a89]:=by decide +kernel
theorem a10:Q 160 [0x137f180f43000469,0xa380fc133e8d3004,0x701fe934737fe84b,0x4ce321c89de478e,0x962591a0e8cb04c,0xf919611a6374d199,0xdcf1a6475c99e530,0x162c840165042c52,0x5fc094127e3a5814,0xe85850857880b0a0,0x8580192e257c000f,0x425fc257cbc72886,0x2adb5560234eb0b5,0x848fc7b58c1d1eab,0x647aa3714e3d093f,0x4ce22be43912e44,0xb05071199c29c1c1,0x23e46584698c1e3e,0xb91d729c99c021cf,0x71b590465b718deb,0x92c8db006e06d81b,0xb6062d44e0c2723f,0xc3700873b8636a57,0x8db46376cb23364,0x5f803701b60dcb03,0x9d44e0c272de1b8,0x512baa627008eb5,0x5613913e00d584ed,0x700c270313869ab0,0xae3ab5149b028bce,0x46b52d78e00cb560,0x1a6ad899c341d530,0xc4ea9a400db915e1,0x9722bc08faf3078f,0xaf25862701b72d86,0x5c9606dcb61a72d8,0x6d86270cb0d306f1,0xb3bb677138af00df,0xaf076fee0009c670,0x16c17905c0af0219,0x25ca62588af04968,0x384a62d81a61875c,0x4887f14805e13cc8,0xdf377e4c237d3987,0x1c8af8d392e3908c,0x4e8d392d1b1c42f8,0x8d392c47078d38db,0x2341e373a32e34c0,0x870b90ee75cc0cee,0x6770677033b819,0xdc00bc14fb645f93]:=by decide +kernel
theorem a11:Q 176 [0x54f,0x82b8b253fa6f27fc,0xbf26c0fe80ce5b9,0x59015ccf984de1d2,0xf0c09f0986c0f8a5,0xf2b8000326f13bf1,0x947e138c97930900,0x63b80333c84df1d2,0xf8c03f037be05970,0xd60133ac13a10,0xce0873389690037,0x9219d203782f2ebf,0x82e3392f712d4870,0xb8a5ccccf2672467,0x4b60438dc25a8087,0x900439d7fce421cc,0xe1220de12c106f21,0xc3237514b8a80a80,0x44ffcaaf7c857295,0xd49bf097f060e22c,0xa8604b513b80540,0x34b800257c393af,0xe0a1f961d0e98c6e,0x438b0f2a92e42909,0xff0a419617d9892c,0x24fc92e633fcc38e,0x639cd25cd6277c04,0x75cd71d72378c6f2,0x83cc1fae008faf1b,0xae8c9ff12b9600c2,0x77d19608c6e46a5e,0x8eb0232d1c07e8d8,0xe0004cf848fc627b,0x8106f0cc2e12c24b,0x84804399ccc93,0x6465811d721790dc,0x8eb02305daf182eb,0x5c758ae0c40c08c3,0x7461ba3ac0475800,0x8e6ff469a3638009,0x109bf4e7398cb0bf,0x98c96cd2c2fa4679]:=by decide +kernel
theorem a12:Q 192 [0x508b98532,0xfed189ed02620b94,0x2ea1828918a7ccbf,0xac5f260938021cd9,0xdc18232e31bc9646,0xd806eac0376c0c5a,0x89c3138613fdc34c,0x90d2124523220005,0x5f834c1b600cce12,0x2749602d89dc03d1,0xe38227183847a298,0xb62d862701e8972d,0x8b72d889c42703d1,0xae4b9d022c7c5903,0x8137824e0094082f,0x5fbca02a53f84b5,0x1ae45418a831acae,0xa0c358532b602a1c,0x5090e005e130efc9,0x7930543a8a1cb1f1,0xfde1378093963e0a,0xe00185c01b630393,0x127096660a80015,0xc9be5d7f27209f93,0x9607c98258941172,0xa153e0ae2c937c94,0x3e4e4aff2724bc98,0x92e41125a730829f,0xe41c89cace467191,0x3b3061227489e420,0x15c195297e4adf26,0xf98cfc2724bc989c,0xc38e639ccb915e08,0xccf1b1e60f1f5d8e,0x28fc1197258469cb,0x6465c69c6ebfde34,0xc54aae15c9cc0957,0xe4de2ebf93125e13]:=by decide +kernel
theorem a13:Q 208 [0xb5a9c755d6aeda,0x2f55caedaae3a585,0x73aaae3989570a2e,0xfc5745af80577b8a,0xfa5ad5570a20c53d,0x5d02a1ca0380034c,0x61ce50cc5f91d5,0xb87385191d50dea,0x7503aae7386d9ce,0x1a6ba07aad8a61e,0xb33dd57506a63a83,0x14d9eb390c2b800c,0x700034f430fc183,0xe2038407438646e1,0x509615085df942a3,0xa25730e8258bff0c,0x8723212c4b05cf82,0x32c60e03cd620790,0xb881c740e11f5c74,0x11e82f705b0872f7,0xd44231b91d61199c,0x8c6f20711bcd68c6,0xe23d01cbbf52b9dc,0x185cfc603a301c1,0x18dc8eb08d347a08,0xd32363808f44f702,0xde16c6e290b880e,0x248b7f02d7c39825,0xa86633a8b516058c,0x9d1160b7f566a3a2,0x1443c859fa8cae89,0x1038b5f031872259,0xfce8cdc40e20716c,0x40f1b7181e5b1038,0x8d8e8d8f298ea363,0xa3ae746b8d38f676,0x58e27b80bdc40710,0xe15008b2b8540107,0x7005c0001803bb42,0xf13ccbf824e09615,0x4b0085c057cc5b3,0x13ccbf93049c2057,0x265fdb313c9824,0xe0014840f2fb4127]:=by decide +kernel
theorem a14:Q 224 [0x52cba880e1,0x1d419be10635e60,0x960c331399e87446,0x705202a08b2b831a,0xc20633b3d066010e,0x6c376d73230dccbf,0x119ee58231bc61b8,0x1e32c46376c0ed96,0x46ad1cd7f181db0b,0x821cf721d2eb980d,0xb06d83036063f830,0x1c6e0bdb897c076c,0xcbf317f45660a770,0x6d80600ea13d5e5f,0x1e34d4bc016e3a8,0x5785b01664f94085,0x85ab82160570b0af,0x5a81c40ea1704b9e,0xf2504b9ef2aba843,0xe1cacf0e332cc9f0,0x1c3782f7bc4be039,0x67fa03786d17f1ce,0xe06ff71bb5c6ee78,0x39bfb86ed704efb8,0x13a431fc0cb080f1,0xc7bf182f8ef3f01e,0x39afe3d15db915cc,0x7f54802b84f01c30,0x5e1de3e00e1e815c,0xdb000db0c14be30,0x9f1c4f01e3d025c6,0x705917a5c338e718,0x7e672cf7160b8043,0x99db03c99d493623,0xbc9608c6ed81e43,0x703918dcd85e40e4,0x75c7aa5c60b802c2,0x4169de02d5717217,0x1620b55c05b501d0,0x74cf5993b20231b9,0x185c4070c5f01196,0x8f51ea30339ee2,0xd9eec382e33a8670,0x43b0e0ba46709ee2,0x410e5efc8866679d]:=by decide +kernel
theorem a15:Q 240 [0x1771d4,0xee3aae3b82e205c,0x5572b8e0cc14dffc,0xe5980ae3710be7a3,0x59985c4b12d0712c,0x457970bc4b0eb16e,0x507913d6046efc8e,0xc88d5f01cdc03e38,0x3e383d019b938fe0,0xe3f901d203aa4974,0x8ca86ef85233b236,0x7c331ccae9d04b0e,0x1c3e9cc43e60dbf9,0x1480e14539f5c45e,0x621a7f180124b829,0xbfe3228a445151eb,0x89444d64a9bbe210,0xfa8736fc0758c0e1,0xd35fd438cae68fe8,0xcff8d5870d9f1399,0xe9cf459710901c5,0x4e7d7101cd7f064e,0x737041b304972d93,0x9c49ce925d24b880,0xf232a1abe92b9217,0x102b82e905c9361a,0xbe248766cb83d165,0xc4a81d52189c4072,0xba4518000aec7066,0xfcb65c709e3880e2,0xa465526710d22005,0x7003c100f9ce745c,0xe2e7cb89620712c0,0x3cafc700f4dc4b08,0xd1f94c76442be8d5,0xe46b94cafb2c72bc,0xec9dc4d3f01ca347,0xc74218ec6115c185,0x76601180e8eb501c,0x11b1c046274613c,0x6d3303904617101c,0x11d600232d1e8465,0x5c15ceaab8b36d2e,0x5038aab95cab9ee1,0x467f8a6ba337c57d,0x56c2beab75779e29,0x95f4096128203880,0xe1510cff50635a84,0x6751d0329ae60c1d]:=by decide +kernel
theorem a16:Q 256 [0x660030b830b80,0xc9be3038678f81bd,0xf269006587203e6f,0xbbc397b8475a313a,0x740e3c7c0cb00eb0,0xdb0d586270e6e1a,0x6e0870fcf940e356,0xf7824e24ba92ea4b,0xa86053b7e50f2207,0x1dfe362f882f195f,0xf371eba0eff0c8cb,0x1ca022e612c25875,0xf89398a840199612,0xc106f086c2a2a3b7,0xc66a19c81c6afc82,0xf96cfcaee3e4e9f1,0xd143093b7c661710,0xb9a550e123afc72e,0x20bc5b3fcdc789ee,0x41bc2d8dc521709,0x62485d40e9f0e693,0x39406633858e3a7c,0xc61c8cde5319b8c,0x1c60e2d8b1e36e36,0x3c89c46e2363cd68,0xd31ad1b1d197298d,0x7198f1a71b1e58f2,0x9c9ee10e3301d25b,0x3125724b04cc0126,0x615b2076c82fcc27,0x8d9101cbe065ab63,0x3b6305f1c3bed1c,0xfece55201184f08c,0xce008d4747a47acc,0x32cdf9f439995c0e,0xd26fc1795c278359,0x85d219cbe48015c3,0x9ed0c0e182f06a1,0xf30ae0036c0185c3,0x6c6076899f8c278d]:=by decide +kernel
theorem a17:Q 272 [0x334e72019b00,0xe5f0657cbc60be,0x36cfe367fc84f8af,0x9b603008c078c072,0xd60046c70233b88d,0xa8cee56c5705438a,0x82f007109e2d5f8,0xeba12c010e089cc,0x55c7f989e40fe5d7,0xf4384f9a5fc74258,0x5420fe0b610e5195,0xcc471fcc4f903c94,0x3e30f84f9637c740,0x4381417e54640e38,0x7e627cc67e2ff84f,0x971e3a0087543810,0x38dff189e3efc5d7,0xf4384f5d41fc21ca,0xfcfe687039bbe7cf,0x93fe13e87b27faa8,0x2f95c0db0000cdbf,0xcbc60713bf184f8e,0x27c6e3e3d660ae0d,0xb0001cdc1800f184,0xf8dabf01e3d103f2,0x40743a631ba40749,0x72b20901f49f3e20,0x4e62acc4ea764207,0x11605640ea8f1c20,0x7101f0321c867546,0xb020388713dfc2bc,0x80f6a82071ffe08f,0xdf0e467478e30710,0x3881c60e03cf5c40,0xf23710383d7c47a3,0x584707ebeef1d23d,0x1ae44f3a25b03efc,0x871bac918dc8cb04,0x75c75c8de4378cb4,0x758230de375e3ad1,0x9f3e063dfe33d7c1,0xa301c118dd180e8e,0xb003c7c8eb236380,0x8f51ea33cfc0321,0xc8ce8f1c0a0e232e,0x740e0f3f11e89611,0x97d71d23d1ae4b9d]:=by decide +kernel
theorem a18:Q 288 [0x467d0e5728,0x217e0677000632e,0xa380d021d40439ce,0x245fc43c844fd0e9,0x1971471a04319055,0x15f6b2e137a8e344,0x5fc0875457c06d80,0x6d888f81b6031975,0x1c1a89fa8888f806,0xd80d9709bd471a9a,0x7cb9814ee00db0b2,0xed51c684de10c42b,0x832286fc8a0cb8d1,0x4743fc0f2facbd1f,0x5470c50df76fd597,0x6d1f54743fc50df0,0x217e067700019dd9,0x76b2e3451ddbf511,0xbf0001b6cb84dea,0x38d51c27b8892d41,0x3dc0006d8060385e,0x2780e3709e0399f4,0x2c2400b55d217a1,0x6ab8105b5d408bd0,0x755b19e759a41c80,0x8c6e4617465884f8,0x11d600039fe319c3,0x19ccd200475a32d1,0x84f08cb002349d19,0x9c025020bc046596,0xb2302f000047586b]:=by decide +kernel
theorem a19:Q 304 [0x98f86443a,0x83295f8b497fc81c,0x51c692df21c3cdb7,0xb86570c2ba57e1c8,0xae17015da6bf81c,0x9bd4706a86de62cc,0x61700db181da4c,0x6930277086361510,0x19ce5e4d5f26f1b,0x294fb414171de43b,0x85ce5999c15c2e0a,0xe1710b83b832e0d0,0xb1c058e18c6e290b,0x8745473485c094f8,0x73499c40127fccc7,0x14a7c2716c271dc2,0x71dc2710bb68bc08,0x79857638a6033bcc,0xdc1a6209cee0cb94,0xc4ee18ee0271dd25,0xf09ca93fab155a98,0xe936050e44b515b8,0xe92f80cac073712b,0x357a189c3d01284,0xa048fc5247fd4119,0x91b4507056c5cd44,0x2a37e0da48fc40e4,0xc127477e43a69f92,0x1f4c93c91bf1d47f,0xc0ed24ea1b9d995f,0x315d1df546fc0ae1,0x700571dda68f81da,0x4c127010ed8032a1,0xd0ff065d470690ed,0x998310ea119f45fc,0x87c3a1becc65daa3,0x8364539e1c573467,0xe4edf89232e28e0d]:=by decide +kernel
theorem a20:Q 320 [0x21db10e2,0xb80db06d80db06d8,0x19dc1961b2e13786,0x3fdaa4b801535f05,0xe207151fc9bd470,0x6a92e10e05049bca,0x2f881d4706851fc2,0x8be165c2438ceab2,0xe250cc1d4533f50c,0xc1d6418ca47ea2a2,0xa3a46138b4100075,0x4f8019c7f1a4dea3,0x8d04b013bf05b242,0x4e63271fb6543f26,0xf51c680490a814e7,0xe72f270f84dea38d,0x4e621d9e8b2e273,0x914dfc90e69090f8,0x80a0fcb402a135f0,0x931f240f29ff8d51,0xc684ffc4b0f990e2,0xcbe62cb9229cfae2,0x99fa449cd2ff1cc8,0xff889339227914cc,0x1415c1e5c4dff1a4,0xde28e002dc872acb,0x82a2a00065838380,0x9ef869df9b064d7c,0x96fe797377f537d1,0xcd273e87cc39477c,0xdbf4dfd37d1da4d7,0xc43e60d2bf237f29,0x9f81f68ed1553e08,0x621db0a84c7c14b7,0xe72f26cf84dea38d]:=by decide +kernel
theorem a21:Q 336 [0x2cdcb3750c590,0xaa7fc8e5c77f8b2f,0xe20fc717e628fae8,0x2a2a8fa840cc1866,0x17330b857cbc81e4,0x17cb67e5767fe549,0xf1d06e671910e08a,0x8f94ff1dbea40f94,0xdf913fc53fca3ba8,0xee02e1739660ae17,0x570bb30b83be5ce,0xbf327c578ffe52fc,0xee26f85f411dc242,0xe04a6fc881206cfc,0x9824e1417105c29b,0xe505c23396416667,0x333382ea5f8d9fc4,0xbe4c685217287348,0x5ca149f0831af349,0x9c4181989c33ac46,0x7119c285ca3bb30a,0x1548c829293e4a7c,0x4e9f2609380092b9,0x2592270830019ea6,0x4e041206d80036c1,0xb6032c1703b46f5f,0xfa8e340670734867,0x93385c151fc12109,0xffce99c170259e8c,0xc0ce043b0f219e4c,0xe17010e2c170a8be,0x2443e8cccfa12c,0x3cb0f188767a2cb9,0x232200007d706d80,0x313cb42587961e3,0x10ecf45972464400,0x3eb836c00189e5a,0x1ceadc75673a0f3,0x8702e7235abdd78e,0xdcead807c756c0,0xc4ead862753ae032,0x9b82e12db02245ce,0x8e819dc4e89609ef,0x8658e81e889e4b9d]:=by decide +kernel
theorem a22:Q 352 [0x228b6be040002bb,0x6503f6813f0f178d,0x24195bfc52039203,0x8655ff041c89c122,0xe715660c2753a95c,0x7d55715b5f00ae77,0x2d7eaaef8adfed1,0x407da208fb17f8bd,0xa56d7c15ca27702d,0x3eaadf8adbed13ff,0xda207fb17f8bdb9a,0xacfe2a00aed3f7c0,0xed0c0df317e34025,0x2d7e1567c21e40ed,0x9597c83ff178d002,0xd7e512b8aaafe34b,0x1f881c767f17b416,0x9f52cfe57150002a,0xbe01b4b0fc1c0e3b,0x3f8bda2cbe9cc38e,0x4b8e563febac3f1c,0xbdc23ad1f5e7af30,0x7c3953f232c23ac2,0x36e357189e3ad1ba,0xff70a22e628cc12f,0x13efc12f2be2f682,0xbcabbeacff6f43ca,0xbffa7cf817ec5f9a,0x1c99c82ecc2bbe15,0xe730b95f30cabf99,0x8d3dfc0e5701fcc5,0xf8d0d5bf0570b95f,0x315c557c0019dc0c,0xee067769ebe07138,0xbe62fc6959f15d5,0x7f2abe0006d806d2,0xa7f181cecf834029,0xdc644e2af70aac23,0x83a89c560313ab06,0x9ab6a6c356227560,0xc4e4c16445547c09,0x453e227fcd9ff5d]:=by decide +kernel
theorem a23:Q 368 [0x142e52b88,0x28126f143c5abf04,0x9c259982000aed98,0x9ed260938450192f,0xfe0a87057287f207,0x965fe4aff1f7c27c,0x92f1d1500afbe00a,0xf397903cb2ff256f,0x8f7e13e4978e8250,0x5efc0a401e67df20,0x7f09e038e80179f0,0x920727ff2f2fcacb,0xe3bfdaf98dfc7453,0x6280572d472e2071,0x65fc4978abf0c27a,0xe894efd07f5ffca9,0xf1cfd77f15fc5efc,0xa1b3079703abfe53,0xf84fa1ec9feafbe9,0xcfa0be52f8e3ebaf,0x8abe15c000069bfe,0x5e3038a3f8c27c76,0x6fc64be3d15efd35,0xf5e7d59f1b7d73f1,0x4fd79fcc15c000e6,0xe01a67f978c0e54f,0xe3b5f1bcbf1b27f1,0xeaefe0ae2e7e9287,0xe936975f2b80185c,0x368b37c9824e5c,0xfe42b830b80018af,0x30f2fc6d5fb4127]:=by decide +kernel
theorem a24:R 384 11 (p [0x870ba89,0xdc0033b8033b806e,0x7affdce0713b2fed,0xe2f6c9789f40e659,0x38d905f984f1a02,0xd89dc03d1e383071,0x83847a298b62d862,0x701e8972d8b72d88,0x9c0f46b94e752198,0x2f982e031dc00cee,0x19de4007763fd09f,0x32fc4e45f824e903,0x33385c000181dc04,0xf13913e09382b602,0xf7e515007105e213,0xc5abf01d74515c00,0x180178d47e05f192,0xf5d001579f43a8b3,0x103947f105e36bc6,0x878b7f28fae94570,0xa0570305e517c40e,0x36bc687873bfaea4,0xcc176667660c7700,0x33b830b8301dc6cf,0xe25f26093942e028,0xa973f020a1e4c127])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d4 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24))))))
end Cp10u3d4
namespace Cp10u3d3
def R:=l0 B p10u3d3 p10u3d4 395 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p10u3d3 i n:=d4 Cp10u3d4.safe ok
theorem a0:Q 0 [0x21db,0x91ef27be1db79ec3,0xe6270c384386fcd8,0x759009f88761f301,0xfe08759003fb3323,0xf69c7897824e6f33,0x63b9b0ee138ee438,0xd8ae1721c57008f8,0x33ba9dc0cee0c1,0x2f71e0712f049db0,0xb805f06f18705c6,0xc037c3780ee7d7ed,0x71e0712f1b3d705c,0x2707705c017c1dd2,0xee0bb30ee003338,0x300ee35c781c4bc,0x1270439b7b866c87,0x7186e0023003756,0x189c007e0da47038,0x25e093c61bb6013f,0x8f90ed90ea1c6d,0xc6178db8c6f1b1e3,0xbc61b80231bad60,0xfa3699af91c0e2,0x5e093b301ff18657,0xc06f95f38c38ebc,0xc2e0461b8002fe3a,0xe37b7e8d8f1d7198,0xed3c8eb8d8ed55e0,0x712f49c1a1605029,0x702c0002fc8db012,0xd1d72dec0e24e25e,0x93b496e42e033b87,0x20cef3d790b80017,0xf198f22731e44e01,0x84e31c4e0c4ed71e,0x749c4bc1270cdc0,0xaeb8507096032005,0x323f69c7825e093a,0x66e0d21b9c64b90e,0x6e0c48809f5cdce3,0x9ae69719cc03f853,0x23f69c7825e09389,0x63b89dc5bc7709c7,0x70802b80018ee017,0xc00349dae3c0e097,0x893865706232c236,0xc003f01b60cb006d,0xb381c04bc1279009,0xf0d4311d68cb4627,0x8eb0007d1d6236,0x99afd9c0e097824f,0x3700fe0017cee171,0xdc01f801f18fd731,0xc009dae3c0e25e09,0x3802c03017b71611,0x82dae2c0c4e00c59,0xd76f60712712f127]:=by decide +kernel
theorem a1:Q 16 [0x20efbcee9,0xb699dfeeda67705f,0xed92f1679dd301bd,0xb3bb62ef1380fdde,0x83b6c76e0f77ebc1,0xc0efc0027c1e272d,0xc1d70c6e9b87371b,0x94f92c4e33c39bb1,0xd67c96da69032b86,0xe76392f901e1a720,0x3c4fbbc39bb1c23e,0xbc971f5e4b470703,0x9f075c961a72581d,0x73070d302df039b8,0x73712f0d37043e1a,0x6049f61c23f845f7,0xbe1dee9e1d7788fe,0xb820fbbadd4e23d6,0xe06fe107a6b75391,0xc20f4d07c5c8e5b9,0x4f5773fe11f097c4,0x7a6cda8fb32bc657,0x1f1f5cae9c7d72b,0xc657af3087e16711,0xf9f65711f9a79adc,0x8e06beb3f79f6574,0xf3ecb3d798decfde,0x6b72ba6057e59ebc,0xc6e5711e57ecaf58,0x9795c23c20f95c47,0x95d32b847c25f2b8,0xdc989b890e30d6f3,0x70d39838730775d,0x370c6e9b86b71b94,0xf92db5386b71bc5e,0x4b6d30b3ade4bcd6,0xf25e6b723819f832,0x3c961a7258191e7b,0xd3029f035b86b71,0x2f0cb7037e1a607f,0xe376c1ef8ddb1bb5,0xdb64fe374db077f5,0x839f041f1741f774,0x1e0dfdb4c1af833f,0x1ba2ec9fc6f171ba,0x63745c13f83bdae3,0x78b8dd31bc5c1dee,0x7fc77e9c067c77a6,0x63e0dd36c17f8dd,0xb1bb7582df107bef,0x6d30057e0a7d07a2,0xe98dd4e3745c13f8,0x77a2e04be3bd31b,0xc5c6f1703bc08fdd,0x76389d8e27ddec79,0xb821f63a73703feb,0x3c0ef96e23d6e23c,0x97adc47adc0df88f,0x84beb74c067c1df1,0x7077a6b7538ef8b8,0x3bcd7b1d31df1763,0x94f63c5d8e9c5c09,0x706f1612e0de672c,0x6de7b62cd8b4dda7,0x1e09789380097022,0x5d77812ec392e227,0x9761c2057c561c,0x14b438f04bc49c4,0xbb5c04b88710025c,0x8728438817f08702,0x7e510e2ca027cb03,0xb4f9fc12f12712ed,0x70970438b5012e10,0xe500c5780011f00c,0x12f40df2c0e09380,0x5fc08af092c4b011,0xd72671ac8d8e24b1,0x2c465c9635919718,0x9dab703825e938d1,0x9c1cd23381092c1c,0xc07f8049722d2fc6,0x617038097a4e3522,0x2be92b89469106,0x65866edcc0e097a4,0xe0d24670926724b1,0x93ba4544006f8019,0xbefb6303825e938d]:=by decide +kernel
theorem a2:Q 32 [0x19c224b9d12c0,0x6701c6701c7b1ee5,0x6e3dcf61771e0338,0xf3e59cb9d12e48e,0x33cbb976a71def49,0xec7b9ec77311ecf4,0x48f3dcbbd10383bf,0x808cfb133ce8c1c7,0xb1ec7b1ec5b1ef36,0xe40f3d80e2ed4e0f,0x627b12e746b127b9,0xec4b94c767b9ee74,0x7b9779a79ecbbd97,0x6a7cc0e0ebeccaf1,0x95cb8c39f95e32bc,0x657d8faf9bdf303d,0x9c0f670395fb55ec,0xeff32c072bb7981c,0xaede6072ce5aaf53,0xe6595c47aaf0e3e2,0xcfb9adece5e7d859,0xda9fd9f4aeb7ecaf,0xbde95d8fdc9caeb7,0x2bf657d2bb1caec7,0x2be81bfd25ba5b8d,0x31adc64b98d6e325,0xcc7a933848322036,0xfc8c9739869f19cf,0x440cff20a734e6e7,0x1962fe39a6321bd4,0x216fd9a4ce9d4ec9,0x3010f59deef2dc69,0xcb61769be23cc1d2,0x5bc96f1710e3792f,0x35bc979c820f1ba3,0xae4b8d392d4083c3,0x76bc86e6be30dd39,0xde2f3079bc75cf7,0x1a718dc8eb8eb8d6,0xf19d8041c3d41e60,0xe938b6d983b45349,0xc0415f25796d6e4b,0xc6af258d5fb19e06,0xe47071ae60e2980,0xcbe0db16e4b16c0d,0xb1ae0ec5fe4b9ba6,0x3586d8d72986167d,0x216f33723ae60f1a,0x7307461675bc979a,0xde4bcdef3d85b831,0xfa3ae4b8d392d184,0x7c8de3ac6f179ed6,0xe6be34d8e9cf6378,0xbcf6b78eb9ee34c1,0x5fc8d6f1d71ade34,0xe5b96c0dbe9ce3cd,0x6f307cd3983e7307,0x91bcb798de5bcd6e,0x3725f25add4f9adc,0x4786bf92db4f3d11,0xe1675bc979ade4bc,0xf656e0c3eb391e4b,0xcd392cb391e7bcd3,0x55f2ceb7ccb7dcc,0xb7dcd3034f92b79e,0xbe71e739a722bf3d,0x98392b795b96723c,0x979ecf72b795b82f,0xf8b3a725e7b3de62,0x3e56f9bde7b5bb17,0xfcd311e9cf6b776f,0xe59d3b38efcf67b9,0x17996f27cf732df7,0x35b93067f8c6e189,0xd189e30e3ac313c6,0x986278f430cbe0c7,0xe0c3e1671df67238,0x2ffd9d3b3e86d4fe,0x31bc6378c6f18ef8,0xc3bf4f1877b17f8c,0x3bd38c3bc2efc61d,0xfa78c77c69c61de1,0x4fe3d8c4f1d718ef,0x8d38c77c7b18ef8c,0x3be4f1ed7b1877ec,0x62726123796c8eb9,0x6e34e5b512b796c4,0x38de7bcd6f29e690,0xde2e20f1ba3ae6b8,0xd39ac8c37d3c86f1,0x78c374e4370a3f1e,0xd71d73dc69c6378f,0x631bad7196fb196f,0xb1a601bd36d778dd,0xb1bb633eb839dbef,0x6d31bb63725fdadd,0xda7da9c177c1ba9c,0x1de9828f8dde75be,0xacf1bacf01de35e0,0xb7e46370c4f19618,0x9c23d0c2cf80afe0,0xabf67ec32c2cfa1b,0x53f8c6f18de30ef4,0xe32e30ef0a7e23d8,0xd6f1877a71877851,0xf8c6f18de31bc63b,0xe35ba71877ec6c72,0x71ade3ee3d8d8f1b,0x1e3d013fd87438dd,0x87cf0e3725f25b6d,0x7cf0e378bc96da79,0x88f0c3821d2f21bf,0x34e437ac821f0f25,0xe1cb7e7877b849f9,0x2f36a3f207fe43a5,0xe4bcd392d48764ff,0x24bf34d0e0c7d655,0xcf9b9c08ff34c10e,0xd8de30ddb8c376d4,0x308720f04df438df,0x34b823fa1d32b871,0x8dd18dc41f5c75c6,0x9c7591d718de34e3,0x1b9186ed78c378bc,0x61ba7186f1711e35,0xbad71d71b1e306e6,0xc36c6f170c376c6e,0x12fc33bb7f70d31b,0xa619ddb05feacd82,0x1db0dcdbdc336775,0x2b846dc697045f8d,0x323360f7c1b61b61,0xa61b606d86d86986,0xd8189c31386270d3]:=by decide +kernel
theorem a3:Q 48 [0x4b60876d21b,0x8c972189c013be10,0xe5e6099f04396126,0x6bed38f0c9fc1271,0x2c46c46cf7367ba6,0xe01e113be6c439b1,0x900f021e446cf712,0xfe015eae4dc4dfb5,0xc781c327f1279b89,0x9f0ee176c2e25fc7,0x700dcc70dfdc2769,0xe6fee13b4f139a7b,0x5c781cc9fc1272cd,0xc166e2e38180a12a,0x5c73028191f825e0,0x93866e1491385070,0x960100a12257da21,0xdfc26093a66e0d21,0xb9c64b90e6e0c488,0x8ff5cdce29cd2e33,0x988bf289cc49fb73,0xebe05bf063e0938,0x963b89dc5bc7709c,0x7793b89c2015c400,0xc77113e0018a387,0x3f03b44e0bfc49c3,0x2b83119611b6043f,0x80db065800db6703,0xb415fe3123e093c8,0x47f86a188eb465a3,0x1380475810be8eb0,0x46d08dfb381db670,0xabe093cdc45f8089,0xf3b85c7710fe217c,0x63f5c4fd7004ed3c,0x6784ed0e3e070a7e,0x9fc12700580602f,0x6e2c2305b5c58189,0xc0ab019675dbd81c,0x49fb0a3e24e041f8,0x2f20705caed82f98,0x5db647f2580f985c,0x792c2ed7cf40e24,0xcc2f267cc2f267cc,0xba4ae1ffd985e4b,0xcc2f25866179653f,0x999e4cf9ce95dc7c,0xb23f077f075f0ae1,0x7cc17dcc17dcc2e6,0x7200cc3666e4207c,0x576d407cc0766e70,0xc03395933900570b,0xa7b67da7b67a9ed9,0xb1d9eb3d66c7667b,0x82f182e9465766be,0x933b30bc839fb3d4,0x89cce56441c808c6,0xea03c603a31b81f7,0xc0000462747a8f51,0x89c3381c676dc19d,0xd8cf191e439f85b8,0xcfa2599e4e0ce0f6,0x248679d12c19c40e,0x20705c40e0bbb01c,0x7bf11e89623ae60,0xe3a47a227919d4f3,0xa576cae1ffc38c38,0xc3ef86570f8f1b8f,0xc57c61efc3d8d8f,0x6703d9c0e18dcaed,0x86372b81c355e378,0xb95c8e0386abc072,0xb91db3de16723d9d,0x94fd9fb079fb3b53,0xfb3e8655ee3c355e,0x1f61957871f0f431,0x386470d5787d86ab,0xc3d0d578627ee4e1,0x957e87bde8655f27]:=by decide +kernel
theorem a4:Q 64 [0x48ce14c62f,0x7c92c64ee9151015,0xfe0019befb6303b6,0x308be938d036619d,0xd984f23be613c8ee,0xe59cac8b5f6739e,0x1f32b8b1f21c52fa,0xc8267c045f8ccae2,0xefda570ffe19fc1f,0xf893c80ee2e7c170,0xc05c44fa4663bc99,0xf302e031de437857,0xf8667063b86770ce,0xf200773ebf687df0,0x389c1efb537003bf,0xdc00ee91999ccc0b,0x800cce00c03b8d71,0xe07327f049e7ae0b,0x84e0ee0b844f8077,0x483b82e6605c0070,0x700601dc687bf038,0x9c1df824e2b80600,0x4613831383ac189,0xc1b6021fc06db381,0xc18fe316fe24f185,0xaf838c350c2309d1,0x8dd1b1d185c00143,0xe8eb231b8085f11b,0x42cfece07b3861f1,0x27662c7e30cae18a,0xff2be71871d7985c,0x8db8c6e009ff8eb,0x8dedfc6c7475c663,0xb4f23ae363c61bb5,0x5781c2ff837f49c1,0xa0adf02afd5c714b,0xca3582a5ca87152,0xe0a7f514b8297c87,0x14ca7da018bf893,0x8296153e510c4155,0x91c1ca5a96051f88,0xdb5570bc5b5ac4b5,0x2c11b4e3c04bc49c,0xa5829fc52d78e218,0xab62ab85e475896a,0x58aac46580a1f23a,0xc8c58d71b4ca7fb0,0x38d1272a5c5738bc,0x710c55ee2d6b594b,0x27fc8db23ad6b4,0x758d6b58d71b4031,0x7f49da14be1b6c7f,0xb8677067706770ca,0xe0cee147f18dc143,0xe013fe8c27fb8627,0xdb0c4e184e0c4e0,0xc4e189c31386270c,0x4e0c4ed0317f049c,0x27775c036c0d611,0xd61ac062706b556d,0x70d62586138558d7,0x2dec0e1befb449c0,0x2814b80b008c4e14,0x1c10b0baeb59d769,0xc789389789392dc8,0x5c06770e419de7af,0x21702313c98f2273,0x1e44e184e0331c31,0x38613b4f0313b43c,0xf81d271de177c127]:=by decide +kernel
theorem a5:Q 80 [0x5,0x9b8289c4d90e2706,0x87004f09824e,0x125b12e4b12c092,0x6712e4ce25819dd2,0xd897258964b615be,0x1962586d8cde66e1,0xcdda17107e06ff09,0xfe938400db12d258,0x1189c4b13b5c1712,0xc0c4e96c4b096c42,0x718fe92e5b1ae44e,0xc58647e097824e0,0x5c24cc2f267cc2f2,0x6793385c481ccc2f,0x2580f985c0792e74,0xe92b8bbf661792f,0x30bc979ecf617f39,0x985e594fe667933e,0x6179d2bb35f9647e,0x12be127e57d2bb1f,0x305d4f982fb982fb,0x982f270019b82192,0x270d62eb84b0c829,0x748bff1cc04512d0,0xc5f9103ed909be93,0xa400db97b833b811,0xb72585ef88c27173,0xe0db92c036c309cb,0x7831386d86d8313c,0x8eed66be0768ef09,0x7e093a408eb983c6,0x9cc1e3d983892dcb,0x3ade4bcd6f25e7af,0x702dfd1d725c69c9,0x718b723ae7b8d39e,0xe35bb1e3ae7b8d30,0x91f8f67b8cb793c6,0x5bec65be84793089,0xc0a8a81145452e32,0x30fd45af88a2a14f,0xe325aa1ca23fe40e,0xd9183ed90dbe9384,0xdb12d20462712d,0x258189d2d89612d8,0x84f0be5b12e5b1ac,0x8c5b42e0704bc127,0x61f8115e1258960,0x23ae4ce3591b1c49,0x62588eb92c6b232e,0x3138ab6adc0ed5b8,0x6bf49c68307c4f5f,0x38f35bcc1f333cc1,0xf3d933925b8b3ade,0x4bcd6f25cf6b702c,0xfd6723c979f725e7,0xb3d96723cf6b7653,0xf9f623fcf3dceade,0xce479ef3ec237ecf,0xb3de65ba9f32df73,0x2df732de4e00b4dd,0x4ee9b80788160a20,0x1e22c284671ac2b8,0x5c014ba412f38f04,0xbc49c1559dd559dc,0xc2d6b5ad6b5846d,0xa96b5a96189c06da,0xd625a962275ac44e,0xb5836f607012f127,0x5d6779b9dc4e58a,0xc41c13b4f009cb09,0xdbe703825e24e338,0x39882e021258398b,0x1f01229791697e33,0x1161703b40d3e127,0xd271a911217ff989,0x5c242a20ccb0cdc2,0xdcc0edcc23fa4e0d]:=by decide +kernel
theorem a6:Q 96 [0xa2c025,0xe300590828cff147,0x5af04f098938021d,0xb96d641198e2792c,0x8c4f2d86c38309c,0x36c309dd78075875,0x809e13049c006f4d,0xf36d3716d3700f16,0xc10e9b8a6e204392,0xea205706f066f82b,0x802784c49c10e1bb,0x6186ed8195c8c6f1,0xd7189e31b846586d,0x86270c4e03138627,0xdb5ac3ac3138627,0x5ac3138351c16bc9,0x89380de376c4ed89,0xc07806f58dc02775,0xe013a8e0b5e24e0d,0x9f035fd0e6c43b64,0x389c1821cb021cb0,0x68f810f2224004f6,0x2f2624e10e218af1,0x3721b83136219666,0x1869fa8cff000572,0x6009ec5e4c49c10e,0x586af843869f88c3,0x747591971b608c6f,0x1b7186eebe313c6d,0xad71d608c004f262,0x4e43b60d1f10e1bc,0x36c876c33fc8c377,0x5e8c3747588c3746,0x37023ad18dc46375,0x1d6bc04f62f12704,0x3e1c0db21c66fa95,0xc465a31b808db062,0x7036c313ad606270,0x4f62f2624e1e385,0x58b8e060d6025805,0x904013c09893a66e,0x34862748758c969,0x8cbf92c9690c8b4,0x394013c260938b62,0x589625a6f9b69b8b,0x69b89606734dc537,0x4ae327e46440ae0,0x3c40780aea3809e1,0x31270cae25708eb0,0x36c006583139404,0xf026093c865f8619,0x3e08c4e475a32c02,0x3ac46372a8eb5e09,0xe13049c10e586d83,0x6c0cae46dc65a31b,0x846586d803138627,0xdb0c4e1d6189c1d,0x606d8027b1793127]:=by decide +kernel
theorem a7:Q 112 [0x5b010e2713696c,0x7304051dbed51b,0xbe13049c03cbbc03,0xc7b00f101ed84f12,0xc6fb72bb601f203d,0xb5de25bdf6f29b9c,0x4b133ce7267173c,0x803c101e2bc27897,0x23203c4b01fb7909,0x62670ebf93388e5f,0x9193cbedf2b84f90,0xb8961c7e1bbe2bc6,0x5f933c85c3d88078,0x12c25cc69ec258ca,0x6a35802a2a05c3c2,0x584b118dc2584278,0x12c0234c235609e0,0x8cb096ccf700f051,0x8f6b1d7195c4786b,0xe5398c4e6731920,0xc11d68eb235ba30b,0xa383a309e2333800,0x4698609e234c8e0e,0x8c00ce01eec9d12c,0x19c5b19f36c6705,0xc07176a707b120ce,0xa79d12c2cfd89729,0x8e8ae35f73a3582f,0x9ade53cf65decbb5,0x39cedb9cedb873aa,0xea5a9cf988f5ac5c,0xe17a3aa65a61ce0a,0x39c645350de1cea9,0x75e1eab9cf9bdce7,0x15cf5709ea2a29ab,0x650e9f14d64e669a,0xb629e6f47c0006f2,0x1d8714ba88006f09,0xe2588701bd4f201b,0xc8761c7b39c48e2e,0xd4e2efcec3a1d079,0x87038bbbb891fb61,0xd0e479ec4b438dff,0x1039672e7b2c0e5e,0xdc09733c1cce2d4e,0x581cb03960723a9d,0x17adcf79607eca71,0x645e05b876047aee,0x5ba1c75f895cee8d,0x51c8e9f46039fd67,0xecb3b9df59c8eb39,0x1d6741e59d6eb3f6,0x2ce13c2cfd8b3f6b,0x391d6711e12d394d,0x6793967238b3adcb,0x3a659c479674e304,0xf2cfd9677a3f1cf6,0x9ca62470e5f04b12,0xc513a2371ec7b176,0xa7176071ec7b5238,0xf72b71ec4b12c523,0x89d1ed44790b8962,0xed4e2ef57b1ec14c,0x741d51b8a73b9bdc,0x38fd995e32bc6578,0xcafde6387cae9c7d,0x7cdef9bdc37fecff,0xbcaede6f72bb7988,0xf2b85db3df99623d,0x4e59c27aaf09e2cf,0xde6588f5395d3cd6,0xe167eecfdd9d3b3c,0x9cae472b91cae11e,0x574caec72ba65711,0xe574fb4cae11fe75,0x386ef80ae75accf,0x560ea47503a81d40,0xeada81d4473dea58,0xf9b7207148e523a,0x9667abd8a4752c67,0xb14d745d8f73d8ea,0xf625ba9d4b7dcd3c,0xf409706f1612f371,0x625c0afc1e1b3e15,0xe9b809e131270087,0x6c36e407ac8230dc,0x313c86ed702313cb,0x61b0e0c4e1b6184e,0x36fc06275ac3ac04,0xf09824e25dae025c,0x4388012e439421c5,0x821c49721c68f832,0xfd404f5af0989389,0x76b84b8439b10097,0x8728192e00064b8,0x362f51d6bc13c127]:=by decide +kernel
theorem a8:Q 128 [0x467c01821fe4,0x27ca321248bfd1c7,0x5f990fa7270a218a,0xf171e558ae0c54d8,0x6db315f3227e2437,0xc041fc02b8a38e9f,0xe1e190f93127522b,0xe870c44fc00105f1,0x1d646278d5a31388,0xc4eaac046a3d9c73,0xf93b3911f2693887,0xfc86870621be8c4e,0x46371189c00207e1,0x1d608e0e23ad4710,0xbfb3b9df0dbfd271,0x9f0dcec719e19dc,0x19dc32b833b86572,0xfe20bf1d6103f23,0x1388eb0c4e184ed3,0xc3ac189c309c3138,0x189c309c31386270,0x13cc87c9824e016d,0xd7036e4046e46271,0x189c03ac189c309d,0xae0c270613c89c3a,0xd22751c8f14fc266,0x43e24e16c1166c21,0xdb004b008700480f,0xb4472f8131270cdc,0x86270bae12d2270,0x7ff8c825844a896,0x250dfd473edf0982,0x4e3589c7138eaba6,0xe2da6eab847ffb8e,0x2a6e155c2c84a06a,0xe35715c0782bb17a,0x8eecfde0f84c49d3,0x37043cdc4d818008,0x74b84389004f0982,0x4e99b83487370690,0xc4e325a423efe432,0x5ce63d7c325944e6,0x3f7d47cc71f84c12,0x712c4b12c4b4df33,0xba6e25a6e25819ce,0x403d3704ae3e7e46,0x442b80f0b8f3f002,0xb8a38e1ffde13127,0xcae25708db01e3e,0x6d800cb07580d47,0xb38dff026093c87d,0xf861f3e231384627,0x475803bfc8eb11d6,0x2351c3dfecffbc26,0x93cdc7af8770b87,0x70b8f3f1e3e3bfce,0xfd713f5c4fd70013,0x9a7809e4c127056d,0x4ee53b8185ad6b2d,0x611b6a58189c06da,0xd62275ac1d622706,0x2756f7167c693127]:=by decide +kernel
theorem a9:Q 144 [0xa77,0xa77032d5ee0a271,0x1d6aac27fb80d5b6,0x51381ab6c309c02f,0x9d6e7fc9d6177c0,0x4d9dc03026cb0233,0x6d706ed8033633c3,0x751389619b15606d,0x80178dc94f931b92,0xf262ec025899e739,0x338b9c6b7b81e1e2,0x58965700f90b8962,0x9bdc101e2bc27897,0x23203c4b01fb794c,0x6b01fa712c4ce22f,0xf2671203f298d730,0xdfcae13e403d31ac,0x13c3f7c3b7cae995,0xd8f201ea7900f4c0,0x9d84b1139199c78e,0x29c1c093f8962596,0x7338973d8a60a0f0,0xefc4b23838a0e6be,0x5dd625891d18ef93,0x39d877cf5e3ae5da,0x62adaf18ef1ae363,0x8a7283a9e5074c05,0x808702f07812f227,0x1633804bc8b112e0,0x4590e14802784c49,0xd201c9dc36e6ae1c,0x84627462792c08c4,0xf2d8627913831386,0xd861396f0313832c,0x36d4774fef07c260,0x9396b0005438023f,0xe152e10ff28a1c7d,0xf8787a8e2497c269,0x396b0a1805438002,0x3be152e06124fea3,0x891f8f0f127125c4,0x9700878c0043c821,0xc8df90df147121f5,0xe1e13127092f8123,0xf12c60f31cf62487,0xe5dd60bb09625967,0xec4b14fb05ddaf12,0xcb3f62ed4f298d62,0x58f610bfb3f63d89,0x1fb95bd9c8f2ed31,0x11e8f671efe24794,0xece23e5da9e5da6b,0x59ceae73bb39f39f,0x3139ce01e0e714e7,0x19150de11ff539f3,0x39c45109f1566a2c,0x3d7f3004f26093b8,0xe3ba87710ee21dca,0x71ca15d70e11df00,0x19dc19dc031dc33b,0xaa1df809e4c1274d,0xc000eed3c1748cc3,0xbb333803838033b8,0x30ef2077321f013c,0x9824ef70c3edc2ed,0x3cce0de61dd3c2e6,0x711bf7b86f0b86f3,0xdc41fc1726027931,0x270aad6ae50357ba,0xab00230ad070c4e8,0x3ab06561e3e1809e,0x13049d5585c23fe1,0x1df28862237eb5ad,0x7189d6b113ad6aac,0x475840fc23561df,0xf1a8eb5e09e4c127]:=by decide +kernel
theorem a10:Q 160 [0x28,0xbe9cc38db92e3915,0xf1c8475c97189c8d,0x8e273e8db92c236e,0x4b47072333c75c6e,0x78c02f098a1f88f0,0x83e4c5def0b4cb19,0xee7accf073382ca7,0x11d6e76bb96996a7,0x23937f1d88e996a7,0x5ba7dbb7fed4fe71,0xd96e025d1792e876,0xc971138009721ca0,0x974392e24efd44c7,0xd0e221c2801784c1,0xff92f264b9dca0f8,0x5cee0973be1cb739,0x2e774b8af7380ef8,0x3c9ff801783df25e,0x4cde66ceedfdf31b,0x1dc271dc21f0e21c,0x6ed8ae00c6e06770,0xcee067709c9ef80,0x5e136d93f935600e,0x386daae15ce50afc,0xc6b2c006d857801b,0x60db2601784c1cf9,0x2f2613bf08af0c87,0x23258d5c08d5cf5c,0x4758b611963591d7,0x1939f00bc260d7c9,0x793ec9bf8ab85739,0x443156d6b35d5771,0xd578eb6c67aae046,0xac60e04637463700,0x2f09833f25e4c2d8,0x2d8876c21b84b900,0x9af843972131f043,0x825801784d0ec9fc,0x266d4e3a8d9ee6f3,0x57aae526be6d4da,0x9bcca043894f725f,0xe002bbddc7267e01,0x784db64fe4c4c7db,0x7bb6776dee4bfc4e,0x3c037ebc1cdfdcd,0xfdc13fdc138cf002,0xf8bb27f0985b05b1,0x3601801909643a82,0x17c92df2724bc9,0x896f8376c6ed8dd3,0x6d77d7370107c5db,0x4c47adc6f170374c,0x6e8bb2f077a2e1ba,0x2e0ef45c63e9c6e9,0x878e0f1ca2507096,0x25a4044801784d4,0x9784c02c6cf73620,0xaf0059b536116087,0x95eea010e392bf0,0xbc26d92f26014b0,0x1808cb13a89c52c0,0x36c00c2706138cf0,0xbc275b9ff27592f]:=by decide +kernel
theorem a11:Q 176 [0x16122eb00,0xb538b16f05aa5c7b,0x95b8f616a702c245,0xd6ab7523cbb12dd3,0x176a7242c45d6123,0x8a6ab79ee5395b8b,0x6f92585c17cf5f38,0xf3983e7307cd3983,0xcade56f25b96bf92,0xdd4f988f95be6b73,0x6df95be623e7b52f,0x92e7b169f2cfd967,0x4e7bb3f7247cc2e0,0x3f32dd39ed6eedfe,0xce23cb3f79a73de6,0x17cc2f9a7996e577,0xf32dcaafe698f62c,0xfe0233ec4b9d1ac7,0xb1ec7b1ec5b1ef36,0xc7b92dfce2ed4e0f,0x633ec4b9d1ac4b12,0xc977298e93a35cf7,0x985e53cf65decbb5,0x380b891999f30bc9,0x9f34e4ce02f2b795,0xbe6dcadf30bb6597,0xc17cc2ed9ef92c2e,0xa7058fcb3979f725,0xe69cf6661790bcf6,0x17cd39ecae4715fb,0x9ef34e7bcd3cc178,0xbf982e9e60bf9c2,0xc3e4ade7af9c79a7,0x227ce73d98392b79,0x5b9672df35bc979e,0xcf72b795b8afface,0x9c9659f67bcc17ca,0xdf34c17a73dadddb,0xfe6f79ed6e577ece,0x9cf659f67bccb776,0xff9e93ccb780bf9e,0x856fc16567dcf599,0xe0fd94ed70b29c23,0xadc5a6a708e55fc7,0x7a5a9c8e0aaff7aa,0x73bd2e2fda6b7d02,0x5c1bc584bb6599cb,0x6d179b0b3638e017,0x84c27f92f26010e7,0xb9b7bac8232db0de,0x4b6c6791b600dc0d,0xb0376c0c4e0c4e18,0x4ff700bc263725e3,0x72a7e4c05808702d,0x17812f2d8b19c025,0xe458ce24b8021400,0xbc26137c97930087,0x3b866deea5708db8,0xc378cb2336507c01,0xb80db06ed8189c19,0x6184ff700bc26097,0xe372a3e4c0b75ea7,0x2ebe399c579699af,0x5d65adfb79cb29c,0x6bc9ff807794e35e,0xcbc077b5cd7829fe,0x3bd379eb4c39ebe3,0xd6d73de2763a6ebb,0xca796f5adeb5b96f,0x11eb763e9d6e989e,0xf8077a75a9c077a7,0x5c5d8eb3cc735d8e,0xb3eb4c00de367b9b,0x3ddc712cd8439ee6,0xc54408725e45b7b8,0xae5cb9ca6f805e,0x136c979361c1bb63,0x76c6e9b7f7afae04,0x1ea78bbdd47ddc47,0xadc6f170374c6ea7,0x1de98de2e0ef29e,0xb73fe11f17297e52,0x7c6e98ce0e6919c0,0x84961277e0012332,0x8be0178351f25e4d,0x7bc02ce38b96c415,0xe0b0aab8ce23382c,0x82975ab800573394,0x7f00bc2610fc9793]:=by decide +kernel
theorem a12:Q 192 [0x6,0x2fc189f09618644e,0xc25812c4a096190,0x5ffca204987f26f9,0x2dbe4e411f93962f,0xe4d40e386aba0eab,0x828dcbfba8e625ab,0xdc28dc0f8e05f7c1,0xb8e0603d426f83d2,0xf2707043e4e0ec5f,0xc04b130bf21c8c88,0x232e7ae35896258b,0xdf8236c5b96c44f3,0x58ab0464deb72d7e,0x4d6e60fc9adc9793,0x13380c4c0f83e38,0x12c4658189c0cb00,0xc2791381d6909dae,0x4deb76dbe4d6e4bc,0x9add8bf932ae15c7,0x5738862ad8aae355,0xc6b13b5c2d6232c0,0xbcf91d64707509bf,0xba5e4fb037e1a9f8,0xbff86db1dae19dc1,0x9dc32b833b832fbe,0x2f7f1d61189c179f,0x8c27fb86d86d8627,0xc270c2769e06270,0x62706270c4e189c9,0xbcb4fd2f1de067c2,0x63bd8bf930cdc166,0xe2507171c052e0a0,0x25dfda259fc2609,0x3800971b3dd3712c,0x12e6c5371043842,0x1c2e00571a5d2f09,0x89380449690118b0,0x31392584b6227109,0xe5b00c276ba8e172,0xcbe13049d9818ee1,0x5c770c770b82309e,0x309e31b80c270c4e,0x1809fee0004ea396,0x3fa5e4c049c056d4,0xee0605ad6b02356d,0x752c31380db5ac5d,0x7075884ed75ac356,0xaa3f60709824e0ba,0xf819fce19f6e21bc,0x67cc478cf2670bf9,0xc33ede530b80ce12,0x4ce25c806712e3e2,0x433a403c4b05e4b6,0xf82e25af782cff25,0xa730b8b9c2c3f98c,0xe56fe419fce33b6e,0xce3d8ce0bbaf233,0xc8ce98966719e0ce,0x490cf298960ce01,0xe33c63719c1712cc,0xe5bc5bfc11a62584,0xa625a373ca71f5e4,0x672b3f20019c33d1,0x2c019c00fcdb19c1,0x701c4b33a9c215e2,0x433ce896224bee53,0x1d482e2479d12c17,0xcd6f29e7b233ec8c,0xea7334bc63704385,0xc5cfd0edc7d75664,0x7cc8e8741e10e17c,0xfb2bb7985cb391f3,0x4b95d2f9adcdb7ca,0xe1702fcc83ff795c,0x17e623c4385f35b9,0x5dbcdb2ce11e597c,0xae23d42e575b95c2,0x3cf795c47f7772b8,0x4795c4795c478f62,0xe3e258b7f860e198,0xe4578d7298d63da9,0x78bb05e3d8f63d8f,0x76741e3dcf6fde24,0x752f1ec4b12c7b95,0xbd9cb4fca6b74c48,0xfd937f95bd9e7b12,0x3ca635967ec48f29,0x891ece58fc48f29d,0x9caffcbb2aff2ed3]:=by decide +kernel
theorem a13:Q 208 [0x3384,0x93389625803382f0,0xe633c99dfbc4b12c,0xce264fc486794c4,0xb33a9c03c4b05c61,0xfe4674c4b33a9c17,0x7f92e531af30b8b9,0xe53cd6f233a9e467,0x4c2dae162c840582,0x814b859162599d4c,0x8f800a437801784c,0x36f92f2600873677,0x608cb0de4b236c0,0x375601bb606270c4,0xeac309c02f098dc9,0x78dccdf93011613b,0x80d227571c10c2a1,0x50a800607c15cb19,0x333e4df25cfc2724,0xbc04b13b806271e3,0x830712c23838d625,0x896189c062712e5b,0x16e5b113c84e0627,0x1ae44f22726f5bfe,0xf26b7297e4d6e4bc,0x9848de44e11a7227,0x8d6f307256f2b716,0x7779adc8f9ade7b9,0x1bc8de31de234e4b,0x8d6f3dc63791bc63,0x790ef62ff1877a72,0x1df17234e7b8d6f3,0xdc6ee32de4f1ade3,0x2dccbfc61726058b,0x20284670a63fc094,0xa5cb02932be67fd,0xe04de093800971b2,0x5c44e004b89ee2d4,0x12e2a210ef7002b8,0xd2ff784c49c32be0,0x64396c5b91e38183,0x918dc4b913818df4,0x6d896119635a3ae3,0xac5b475b56e07098,0x24eaad5c70bc7065,0x1ae55b0150e0c8f8,0xa263fd0e145ffc4c,0xd0f9a1c4c9f93789,0x71f09867f25ee3a9,0xc7538e3b84e3b8d6,0x5850b942b957001e,0x1c4ee00677067709,0xbcb7fd2f0989c979,0x30dc001b0c4e6c43,0x8f721f0e43b8f983,0x6c018360cbefb8e0,0x6137d74bc09865f2,0x5e556b57571ca030,0x2383a8dc05683862,0x751bd68380064dfd,0xd2f02618fc979355,0x6770c8f978e510c5,0x5b56d6b56d6b8db5,0xac6b83811d6b58c1,0xc08c6e8c6e005e13,0xc3e4bc9863fc2f1,0xca218d6af75ad6b0,0x8c6f58c1d1d6ad,0x91d6a378c4f198df,0x6f7fbc9809387b84,0x3e1c876c8750db1b,0x9b1bbee7bb63de31,0xb89fee7bb6378db0,0x46370bcfc759184,0xde47a5e4c1a9f92f]:=by decide +kernel
theorem a14:Q 224 [0x3300c770c,0x770b8ae2309e309e,0x32c118270c27db83,0x13b605fb65f2,0x6024e1633c162c84,0xb2822c8b128343,0xe025aa4143c9824e,0x17b70594215e200b,0x2810316000658193,0x78a1e67683e093a4,0xc00ee08cb09e4b0,0x4604f213b4f06000,0x9da7789e4c049c1,0x9c7710ee005c0673,0x3005c12433a40cff,0x82b82e6665bed0bc,0x4f2609382589dc4e,0xe27700c30712c44e,0x307023ac44f21711,0x3c85c4b913889e42,0xe22790b889c0c4e0,0x6d5bc4f32df26093,0x8ce1dc02e8383ae0,0x2769e09dbcbe279,0x96f824e1a5f09608,0x5c30c89c3227012c,0x2a0961a1f0a81330,0x8287b49824e09634,0x7e190e464141c465,0x9196283b4f9ac44f,0x217113c85c4b008e,0xe46d5bc4f32df26,0x93842e1a1f13388,0xaf90e44b90a0ed3c,0x8c2f2eb88d071199,0xc047d74707466790,0xdefd6ed07da09382,0xc704ee06267fe412,0xc267004627913889,0xc0c4e0c4e0c4f2d5,0xbc4f693049c085cc,0x700cee242e1189c4,0x613edd213a44e0c2,0x70189c189c189e5a,0xb76cbe4da093813b,0x8427084e12c42705,0x233be39825e60960,0x1467f69e9f930127,0x4dd4e3a87750ee0b,0x88170cef947751dd,0x982e5339660ae170,0x2b85d42ecccb7ca1,0xed97c9824e04ee23,0xb818427000233810,0x50f26024e00b2822,0xd2e02cb21169705a,0xf1c0616738b6338c,0x5f833716e4cead93,0x799cbaf84c37f92f]:=by decide +kernel
theorem a15:Q 240 [0x18,0x2e90718dd2d8719c,0xff19caa439be001b,0x8780f1bd3f8c17c7,0x22fc01e3d039be19,0x5c36c36c067708c6,0xf1b81f0e5f9184ff,0x70db0c4e036c3138,0x6aca5e0bc7784f1,0xdef4fc01d57e8203,0xc115f21c8b722970,0x1cbf23ac231bb1da,0xe8d072383c98e8c2,0xe8c6e4603ade2784,0x7ff09e03f7a0e4fb,0x6e581db7aba2f6dc,0x2e71fdb70bb6e0b3,0x9c339b7175737fe0,0xce39c6dfcce5e9af,0xf353e672c17d0b03,0x8b6dc16738b19d07,0x12fb4c74bd002ca0,0x8b4b802c0739c5c8,0xdc5837be2316d88e,0xe2599d31d045b62,0x5ce8738291cb33d5,0xc38073b8e2ae038e,0x738bf9b61cee3947,0x399ea8dc55d4b191,0x4d742bea8dc7b9ec,0x74cfaaf72eee29e7,0xa73b6e73b6e73b6e,0xac475719c3f9338e,0xf7aad96d70e70523,0x96323aa1bc39d6b5,0xad5739e31b9ce2ab,0x377e23d56c234d74,0x8f55b14e3d0cfe71,0x9db70677683c6471,0x9e4674c74cfa0ce0,0x4919e744b0671038,0x81c1710382eec070,0x6e7c47a2588eb94c,0x748f46b919d39d05,0xdb1bb6376c2ed81c,0x2e707cee17107c5c,0x8ff385c0e7701b3,0xf41e075b81cf781c,0x47adc6fced81f8ed,0x91fce77d3be81c8e,0x7ab9bff1bdfe3d6,0x6eff8f571b9f15fb,0x594f2381c8e0723b,0x5c8e0723b5c8e075,0x5f172381c11c6c7f,0xb4c8fa357eabfbd2,0x3c5cabfbd239efed,0x355fa00738a27446,0xe039d4e7380e3d8f,0x6ab9cf2b71ec73a9,0xce70aae27446e3d8,0xf62ed3111f54470f,0x6298e83aa3714e74,0x7b1b7f04b01f83c6,0xe183cc7235ce8d6,0x3d8f62ecdaf89603,0x8f63d80f2b71ee7b,0x5b9b3f1ec4b12c1b,0x1f2ce479d1aece47,0x1ee5da63bdec8f72,0xee535ba63b6711e3,0x3a24794e5de881c6,0xbfc02578e7b135bf,0x3a3d71ec7b1ec7b1,0x6c7b2bb7981e4b7f,0x38960382ecd5f8b3,0xf625ce8d62ce23e7,0xb176a794c74aeee7,0x448e574cafb2ef65,0xda9c7b1a9f012c4c,0xe578e46746b1ec7b,0x1ec7b176cefc4b01,0xe5b1ee5b1ec176a7,0x12caeabc59f448e2,0x58f61674c765da63,0xbde95ddce891e539,0xd48060b8605d9846,0xb82792c2fb70460,0x9e42734fe0c00009,0xda7789e4c049c00b,0x905957172171625,0x85f6e05aae916339,0x40096660a1e4c127]:=by decide +kernel
theorem a16:Q 256 [0xb07,0x388e08b4b802c73b,0xf1603b8e2e5b058,0xe761e2dc7022eb39,0xc5859c5ec85c5897,0xda9c74bd0afaa371,0x2e7405c90bc99817,0xcf64cf26700bc81e,0x40e3bc81c779ec07,0xcc2fdc8f92c07079,0xfc59f67bcfb92c59,0xfbcd6f3b9f73d857,0xd96395fb1e5f2b82,0xf27cf73ed27cc2ed,0x36e059ce19c5bc16,0x739c2e6dc5bc5d5,0xcf1f833b6ea7dbb2,0xf39c787c2e997a77,0xfceef85f6af170ba,0x617d0087367ba5d7,0x3230dcecf88cf72c,0x118ddb0bc61bedc4,0x6376c6edd6073fe3,0xae3ac076db2fa0f0,0x5edbc1f01db3b7e7,0xff4025c46c5804b,0x8439412e0db160db,0xc14bc6e13c6f1,0x3c0737bfa0ecfbde,0xae0976f0e5b9c365,0xf1cd95739bf0bc27,0x80eebc17aef89e03,0x9bbfd01b6b81b71c,0xd843e1c871b15c01,0xb60cd830d81b1c30,0x71b82f6c27b6d97,0xc07373fa874bb6d7,0xdb21db21db0876d,0x438c376bc6378db8,0xc6f189e3703e8c6e,0x8c6f19b1d7f461bf,0xdc231b88ce5f8297,0xa0f09e83e2780e6c,0x7f430e7b821db4b0,0xe09ee4d6461bb5d2,0x1ba7ae8c37118dc2,0x38380eb76cbe8afe,0x3bde29f80fde80b,0xa08b4b8161d7f8d,0x59ce2316d96d708c,0x5b6465ab65b5c075,0xb82f5b84f5bc4f01,0xfb4d4bc0e714e719,0x153383afe539c047,0x5ab1c231ba30b896,0xae701eaedefc8fbe,0x13c075ba6a5ea975,0x6c2f1ca218ab6ada,0xd6adad71b71b81f0,0x2356307008c7ef52,0xfec27f713c0723e8,0x4b9eec3aaea009,0x73de557501d3f4b8,0x9410f8728332ceaf,0x80ef76cbe1bc17bd,0xde0f80e6b7f406f1,0xb7b9d3fe39dc0dfe,0xe1bfddcf0737f736,0xd7009c0751e0be2e,0xeefc078b9d1f357f,0xa00ded8ddb038dda,0xfc7639d9ef8b9d1f,0x83c0fda9d6e083c,0xf7adc0f7703f6a75,0xbf66c7bdb1ef5b9b,0x1ef2af5b81dbf3c7,0x26618cd18a415cce,0x91b815d8e101c389,0xe5705e184f001f3d]:=by decide +kernel
theorem a17:Q 272 [0x5ee423e012bc7217,0x1ae531eb8f63d8f6,0x3d8b63d95dbcc47c,0x96fe7176a705da0f,0xf167ec4b94c6b167,0x11f25bf9c4b94c48,0xe2bbb97729891cae,0x11e574cae23e5da9,0xe5da627b80bdc258,0x870a804595c2a032,0x71edf9a1f20bc83,0x7cae13e591f8ec81,0xc837c495c67dc99f,0x3d983cade40f2079,0x3e6dc81f36e40f9,0x85c0792dd4e59d57,0x8cfb92dd4f9ecf61,0x67ee7bcd6f3a572d,0xc5708fcf67bcc47c,0xd6f9ee65bee65bc9,0xc67073499c0b8092,0x374839a05f0122d2,0xfe452e330b81c696,0x1f05f197c278d488,0x105fc8257128d423,0x32c35a36e6076e60,0xbcae13c1a48ce14c,0x6d84b98d04f92322,0x203f0038d03fb63,0x3b6305f1bb3f1ac,0xd02fc6195c3407e5,0x7ccaed86178c3023,0x9e313c63708eb8d,0xedf8807e331c67c6,0x278d8e8eb8d8e8da,0xabc0e57fc17aaf09,0xe0d2a5c5738bc710,0xc55b16b5aca591ab,0x201f236c8eb83b5,0xc8eb175d189d5bd8,0x1c6f6577de8f84f6,0xa579aef85c0e6703,0x85c0e2be1785c0e7,0x764be170385f40e1,0x7f3e5c6715e7f7c0,0x170078fdf85ccfa1,0x7339f1f3dbe4dcce,0x3be83bf9f41dd5aa,0x5d5b8eac77503b2e,0xa173b9fff09c772a,0xb0a1752c2b9dd42e,0x7dfd40ea073b81c,0xaf9888f55b8a1750,0x381f1d5b10b87a24,0x756c31dc47791ead,0x80e19dd5b12d9705,0x79fdf41c592fa0e2,0x3d9741c2bdd72be,0x5e77afa35765c4b1,0x3a0e25a0e15e1d6,0x15f3df5cd78d5c07,0x23ebf3071d9ec6a,0xe3dfe0f46b915f37,0x3d7e24703d1e3c8a,0xf1e3c89c3d1e7f0f,0x8f215e78fe7b6ab0,0xe1fbf1267961d2c3,0xe6438b2f39e8b2e0,0x7e7e407480ea953e,0xfe9cd6e20387d7c5,0x1c849338cece67cf,0xc2589cfae339adc4,0xaf23d3e24ea7b078,0x7e5a0005848b4b80,0x5a9c580e0b0e795b,0x802d57022eb55c5c,0x85c58bb53888faa0,0x45e822c6e25cea9b,0xf8f8488793dc597,0x90f459712281d985,0xc40790d57880e1ef,0xf4a3912b92179191,0x57d905d3dc82e,0x1dff96a9b0f6f824,0xcf2c38643a43d165,0xc1337101c5486b71,0x1d26710d1c89232,0x29338ce8ae170960,0x777caed003c040,0x1f39ce8b9c6b001e,0x25881c4b12cafc70,0xf919fce2580e080,0xf15e7afc646746b9,0xb89611e9f94c767,0xb12c2be8d72995f6,0x7b2b85e42ed9ed47]:=by decide +kernel
theorem a18:Q 288 [0x12e10e50462d,0x5b009716e31bab75,0x837804629780fd84,0xfee2780e47d556d8,0x8efcbc728862adab,0x6b5ab6b5c6dad635,0x9616b116fc75ad63,0x7008c01fb05fd84,0xfeda0f80e47d003c,0x467d897298d6007,0x8f63d8f63de6d8f7,0x25bf9c5da9c1ec67,0xd8bb53ca6358bb25,0x6e2ee531ec2b8b94,0xc6bcc2e24794f35b,0xcbb53cbb4c473e11,0xbf84b05b438646e1,0x509615088c7ca151,0x697e25730a5e40e3,0xf7f343c8afe4b6f8,0xebf09f2ca7c7412c,0x8d7c321c8c84b12c,0x22ff04658a0e53e6,0xb11bc85c46e35c1c,0x23eb8d608e0e7e7f,0x2eb789eb703adcb5,0xf8e7f09eb771fde8,0x5b04ce22be43912e,0x478e0a0e53c8c6f2,0xeba383b9c22df232,0xc23838c1e3eb8466,0x70075bb41f1cef84,0xf01fbd05ee0b610e,0x8cfd44231b91d611,0x99c8c6f23711bcd6,0x8c6e2341cfbfe5d6,0xf13c897d6edb7d07,0x84f5b81fbd8d18fa,0x95cee00c45fe8eb0,0x8b7c118dc8eb08eb,0x46f6fc043fe46c70,0x11a01f3ebf97223f,0x169fb384fb3d0fb3,0xb29f903915f89ebe,0x71e7307cfb9453eb,0x744ff9ecc1e56f20,0x7903cadc07cc47c8,0x1f35b88f44bf207c,0xd6e03c96ea7088fc,0xb3979f725e7b3de7,0x2b7cc174f6b7cd6e,0x23d0efced9c8eb3f,0x76711f9ecf7988f9,0xadf32df732df732d,0xd10f85abab8e503a,0xd42ead6b0231b82b,0x687fd0706adbafe,0xe06adb1ac313d7f7,0x26fec0e4c1a9f92f,0x2611070af0197225,0x83071189c35c1c21,0xff0683807370313c,0x9730726f5b81c9ad,0xd0ef86a7e4c025c4,0x38825c10e5043a1b,0xf288715697e20a58,0x1c1a5def12710dfa,0x1db0db0876c8750e,0x3371b718dc08db8d,0xb8db8c6f189e37b7,0xe047591b48e07691,0xc9bf824e27b8106f,0xb6371485c258924,0x33e0857c39825a86,0x633c81c7c7e5e9fc,0x82f97dbe5771f284,0x7c7545a8b02c6919,0xc458433eacd466e2,0x1443c884fd46550e,0x2485fc72e343c417,0x8bb3fcdc78b1c857,0xc0c61c8a13f93b8c,0xdc60e30716c58f1b,0x71b1e5b16388d8e8,0xd8f3071ad1b1d1d7,0x2771ae313c6c7913,0xcb1cf7fe5d6e0bd6,0xed27d57b8f5ba0ff]:=by decide +kernel
theorem a19:Q 304 [0x21cc,0xed85e4cea49b1185,0xe4b046376c2f21ba,0x49f231b9b0bc8dc8,0xeb8c2ea5c60b9dd9,0x2fb713c4782f6c27,0xb6c8fdb0385f400c,0xe0926712c4b0019c,0x1789633e64719e5d,0xa9c4db8483e2ce67,0x12e433892b793381,0x78962599c9338973,0xd897267cd6f985c5,0x6f233a9e7b26f005,0x8482d3bc05aae2e4,0x2e2c416ab80b6a02,0x9704b33417e676bb,0xe670399e8799c178,0xf09e207dc797a0c,0xe01ecb24679d12c0,0x19c5b19f36c6702f,0xe712c070857890cf,0x3a258490cf298e85,0x701e179d1af30b89,0x1e53cf646748ff23,0x3eb324390118dc8c,0x2e8cb11ff808cb00,0x104fc633a31b95f2,0xe57817f6705e5774,0xfe5766be5748be00,0x78080f338ce72c71,0x738b9c0078963d89,0x62595c8e01f2ed4e,0x2ed4e0bb09e2cfd8,0xd73d8bb53859fb12,0x3cf625857ec6b12f,0xb963903f921f95c2,0xf3da8f2ed4e02e24,0xcc1767b267933805,0xe40f2071de40e3bc,0xf603e61701e4b753,0x847be2cfb3de7dc9,0x62cfde6b79dcfb9e,0xc2becf79f65711f9,0x82fd3f3dcc17cfb6,0xe60bf9c2dae14215,0xe202c140a5c03162,0x2c8efc0033ae0bc0,0x1cced07f8784f01c,0xbd004385e5b524d8,0x8c2f258230ddb0bc,0x86e53c230bc8dc8e,0xb465c61701db89e2,0x3c17b613c01c2fa0,0xce7b8b67bb0e0b8c,0xea19c10ec382e919,0xc27b89043a33f910,0xcccf2670b81c7ffc,0x2f13cb9f82f7b84f,0xbb8f33e8258b62f,0x716c21d425896237,0x11bc637047588de4,0x2e23792c60f23711,0xbc85c46f3d718382,0x301d6f13c7ef41e1,0x3c07ef4677bb6f76,0xc2ed85cce0dfee3a,0xe037ebc1c0c701cf,0x7c4f01cf784f01fc,0xfab5a9c755d6aeda,0x2f55caedaae35961,0x5ceaab8e6255c291,0x8f8aa1bf215f00ae,0xf715d02f8af038af,0x3fbe5c7c178af09e,0x2be8787ff71f57d2,0xd6aab8510635e6ad,0x8150e11df8003ab8,0xc907c592f8b7f8,0x84f1a1f1b8f0e728,0x68ffe442ea170e70,0xa3221750dea975e3,0xaae7386d9ce01d5d,0x5b030bab62170d01,0xfc1c2780fcbc1c17,0xc1e8787df71eccf7,0x55d41a98ea0c6b66,0x176721857000fae0,0x6170c8f7caf978,0xc17c613e3a1f1b8f]:=by decide +kernel
theorem a20:Q 320 [0x3784396,0xa203784cbe21e401,0xbca7b0e261c1bce7,0x12c21d4251f43a59,0x768cba8e3403794f,0x10ed987139c01bc4,0x3b0e273884c7e21c,0xb910f21bd30fa5df,0x21f0e49fe2a5c8cb,0x8d51c6800df22a21,0x18dc8eb08c6e8c1b,0xe40de73a31b88cb9,0x65c6b2ea3b2ed265,0xf43a5c4c7e0871ba,0x1d438c376bc6378d,0xb8c6f18dd2ffa59f,0x8eb463746378c272,0x55f461bfdc49be46,0x3723ae365dacba8e,0xd12987e398e73c3,0xc8afcdcf2584bfe2,0x3ebc8de30bc9611b,0x9e46f197237092fe,0x31bc6c78c6f1d718,0xde3ae31bb2e137a8,0xe0d01bd2efe1db1b,0x86f73a5bf0967c1b,0xf5c06ee7095fc6ee,0xbb2e137a8e340378,0x43b0e483788c6e90,0x6f901bdae261d2c7,0x461ba46e8c6e232e,0x5971476a8e342c14,0x8b4b816255f8c37,0x39d1f5c22eb08c5d,0x71d612d46e32ea38,0xd09bc1ce2b9d4645,0x4ce12af94e70231c,0xeac708c6f1baed74,0x6ad5971aa3b426f0,0x1bdb7bb6f7e39dc0,0xdfee1bfddce0dfee,0x6dae02719e2765c2,0x6f0c97da06319149,0x612c32094fc293fe,0x406465c26f51da28,0xe4a7f0701e2701f3,0x73b89cee83926ff5,0xd8e27638138cf09d,0xae09c6789c65c68a,0x3a51f149fe8c4126,0xf80497e46c746370,0x231b823ae5971acb,0xa8ed14700af703ad,0x52e05ae3ad196a37,0x5ac189c184e33d44,0xe5ac0cb51386ac65,0xd4701a08731cb087,0x2b86461bb5e32e31,0x3823ae31b81185e3,0x1bc6178cb8c6e8eb,0x2365c26f1471a04b,0x8ce0b22f4b8671ce,0x473e672cf7160bca,0xf6bbebbe27975f05,0xebbc27883f71fb7d]:=by decide +kernel
theorem a21:Q 336 [0x12cced7065775c,0x6ae2776c09647072,0x32c27bf068380737,0x313c8b96adc0e34,0x9b49858e02c70c63,0x70b0e12c547304b0,0x4f3e1cc12c08cf39,0x793e3e137a8ed94e,0xbed75d4b569bab71,0xd5a6e63a6e2ac0a1,0xc8a80f15c74efe03,0x9b8073700e6e0c4e,0x18cb84dea38d31c5,0x3cf84e2d84e3b84e,0x3b84e2173ba77f02,0x1e7232c710b80cee,0xcef307104e77067,0x793b89dc04e3b8cf,0x93b9eff039378d13,0xa73f08f14ebeecc7,0x7683bb31e341e63c,0xeadf466e376b8063,0xce42e3b223c53050,0x74e7e23d12e531ac,0x46c7975d378ecbba,0xd198f263ca635c66,0x3c6c78d3931d38fc,0xa6d0b1c058e12e31,0x90a801165708ce72,0xf27b7c26f1471a14,0x438286541cb5809b,0x7d49a7c46d26ff10,0x384c12739cab99cf,0x9dc1779e8bc9b7f8,0xee73bb9cee1771c9,0x9fceee7077fb9dc6,0x79dda7afc0e4c127,0x58eb15c195c1a6bf,0x54d3e0d4133f801c,0xdc1d600eb03138b4,0xf4f81c693049d981,0x38ee15c077011e1c,0x278c6e00c1386009,0xc678009da79fc0e4,0xde024e900db92c19,0xdc3908ccf3581184,0xff792c31380db9ac,0x31387586270da79,0x7c0e137824e010e5,0x9ef25b3231388cc3,0x8230de30bc86e53c,0x467bc8dc23ae30bb,0x2e137a8ed65da000,0xde10ea20037c6370,0x8d8706f61c1bce71,0x2d8706f61c1bce70,0x6f046cbb465d471a,0x378c385cce0dfee,0xdc2e037738dc0c7,0x65dacba8e344b821,0xc5011804b8b718dc,0x5ad60de8e0e0460c,0xba8e0d00974389c9,0x716097021c5a825c,0x874c7e2d41bd0e29,0x4fc4388a0cba8e0d]:=by decide +kernel
theorem a22:Q 352 [0x67,0x31c5b31d3705c679,0x13d60448b9338819,0xdc00a2fc0189e44e,0xbe5c2e7ffc26f51,0xc6804b0b620de16e,0x43900a8000707556,0xe0e0eb01c81db2,0xa9fc9bd476803398,0xe2d98e9b82e33810,0x9338960677126712,0xc03838d60737113c,0x89e44e17038a97d5,0x1fa8ed00179c3c8d,0xcabcc71dc178f4ef,0xb26765c48cc67cf4,0x770bc99c8c4e23d9,0x2e30bcf60a27e333,0xd69be7635bcf647b,0x2c78d8f2c78c178c,0x2f185e305d50fc61,0x76ad6a71d575abd6,0x33d572b89d571acb,0x14ef8aab95d5712a,0xe14a1fc549e7c570,0x1e0577b95d457e5c,0x579fdf26f51c1aac,0xda8da8d86e6c5b2c,0x537e043882b60db1,0x2b16c18af003192f,0x81c9bd470684bb6a,0x7fc2e7745fbbc25d,0xb7380f0b86c57b60,0x3b832e0d31cd84e6,0xc336d73618d82700,0x87eb8ae00db036c1,0x9dc0db009c19751c,0x1aa4ba92e14ef853,0x7e525ca43850ca35,0xc6a17146b43941fa,0x8d718a8a6df8d50e,0x8ca67c40e4dea38d,0x14bf852be12c16e3,0xc8dc2a09628ff02,0x287f284a07c27319,0xcbc9fbf1a4dea38d,0x96293f0ca1e405,0x450be2a099c90cc1,0xd4589afc8e4fcfb6,0x548f937a8ed05b0a,0x3fc0837ca1e42584,0xce48c99d40cc1d54,0x1f854653ffaca69f,0x5096251bf2071aa3,0xb4005b90e54a2fc1,0x5000383803ac64fb,0xf8d26f51ca27e350,0xfeb1d6570db8cae1,0xb7195c36e30e32b8,0x6da85f5507e1c657,0x677027df06d809e,0xfc0cee267f006270,0xcfaf81da4dea38d4,0x1c540fa0e2da0e2d,0xbae576dd70579ddb,0x29ffe464660e258,0x4fbe032d0700cb1a,0xc0e6e189e44f2276,0x9f3f0384dea38d14,0xe396ae541c353bb6,0x5ac08eb51b8560d3,0xdfa0e0d5b606adb1,0xac313b7b0384c693]:=by decide +kernel
theorem a23:Q 368 [0x9ee17b8cbdc,0x64438655df8960f9,0x5ff90cf8cefa935f,0xfff09df4abff562,0xab531d26c0a1c896,0xa2b71d5cf80cac07,0x3712b0356d86270d,0x7cba17f3abec765,0xbe267f07c5ec7137,0xf37d0a17283b8512,0xbbf5024af7c9e7c8,0x57c498f95bf84cf9,0x58fe6246705c4577,0xe4382e20b8843c88,0xccce93395cf93bfa,0x13f3a7f5725fe56b,0xe1712ff3756fe077,0xbab5f3b85d07138,0x75c2769e13b4f04f,0xf709c6789c693eee,0xfc9824e59b82cdca,0x189d422dc7284b15,0x9096158f96422c12,0x567e4ebe2847c260,0x93cdd58f8770b83b,0xbcf1589fae63813b,0x4f13fdc13b4f09da,0xe2769ff74e7ec97d,0x7f9d1f260938290,0x1504595c18d61031,0x9d9d60ce72f20797,0x97f20bcabfcae13e,0x591f8e866e0312eb,0x84b0039825840955,0xfed941bed925be09,0x382ce70b8672b19f,0x58672b297f339606,0x39aef84dea38d008,0x719cf792c2ed7664,0x62711987046373de,0x43755be463793de4,0x6e475c6abc75992f,0x84dea3864bed0b65,0x7e02d57172171620,0x5aae91620b55c12,0x20cc35df09bd471,0xa021c6e4385f32ca,0xe19186ea7fc46178,0xcb046378c2f186fb,0x7118de31bc7591d6,0x8cb8eb65c26f51c3,0x25f68b16f00b1642,0x2c2c8b10b154ef81,0x282a3fc6701499c0,0xe67557e137a8e345,0x8b782c08706f1160,0x87162160438ce553,0x7e004526f2a9f338,0x1c51c68155f8019d,0x54f8078e5c179c3c,0xe85f46765c0ce0e6,0x1173d85fce2582a6,0x7c48679338962146,0xfce99e7b0bf9c4b2,0x744b26ff92c17cf7,0x35b8ade46753cf6d]:=by decide +kernel
theorem a24:Q 384 [0xbd7c13388af90e4,0x4b912c141c46670d,0x7070b9fc8cb08c4e,0x3078fae475c89e4c,0xea37f2eb703addbd,0xfadd67f90bfb5eb7,0x653fde821c574e65,0xcc5e7e517ea8cfc6,0x7fcb37c607cae337,0xc15ce29dc06d85ac,0xa591d63700c4e06d,0x8184e0eb109dae0e,0xb5513f9700c5fc49,0xd78f82b8ba7d2bbf,0xd43fa31f597e5ffc,0x84fae5f14be5dbe5,0x70030b801a85f4cb,0xe45fe5d7e2f7e20b,0xe5c7f18a3f2e9f90,0xae0c2e00062be541,0xfa63f2e7f22df2c5,0xf103f2e1f8c50f97,0x2f86e7638cf0cee0,0xcee0cee0cee195cb,0x8fe3ac5c3e462711,0x84e33c31386270eb,0x6270c270c4e0c27,0x69e0c270c4e1943e,0x27b49824e04c700c,0xee901e0462726b03,0x13935a44e19b489c,0x5b0c4e0c27913c89,0xd475bc57f26b7587,0xe1bef9316ff813b8,0x619138644e12c114,0xb6fc5abe0cb1bf2c,0xbf50090e90caddf6,0xca2bf6c823f643f8,0xbc6ad6a5b8ea71d5,0x72bb799dc4b538ea,0xb6fdc7538eab857e,0x6770af55c2ad3f15,0x150b27c00ae3514f,0x81da2bc0ffb21fc5,0xedad6cf9c72d7f3b,0x89cee2b5a3f07ac4,0xf5858fe00276a27f,0x3b4d781df643f8b,0xda13b8b57c321c8a,0x5e4569fc1d68f88d,0x8f2376d1c1c58e11,0x8dd1c1c60e58be47,0x5918dc461bb4b3fd,0x6e071b7fe2f1a013,0xb818acdf9113811b,0x88eb031381b6036e,0x5b113884f2d80c27,0x6add12f825e3bf17,0x897b4b2fc19dc19d,0xc32b833b87595d64,0xf89d63f8b17c2313,0xa3733f18dc1b60c4,0xe19b06138613fdc1,0xd6184ed3c189c3ac,0x313866da88fc0e3b,0xc0cf990f83402770,0x19dd444e058e8c37,0x11b60db03703360d,0xb16c3706d86dc9b6,0xadc0edad61f990f8,0xd0a4560fa87304b5,0xaf7c20c6bcc12c1,0x8662733ac467119e,0x72f20798cff20be6,0x1bf95d9afcab3f1d]:=by decide +kernel
theorem a25:Q 400 [0x21db0010eba7c617,0xe53be60fe323e23f,0xeac07c5af813f21d,0xb21c57021c613eaa,0x6fcc17c8efc477cb,0xffc3023e307f182f,0x978e510c55b6aac0,0x4637ac2d62e7f8c6,0xf58c1d1d6ad91d6a,0x371ae363a99fcbf6,0x7ec17f76bfba1e2,0xcfd9af91f56b52ae,0x73e62739c5ce7767,0x3e0e70a58c807860,0x3e5cce700f14b97c,0x54adfd98b660a1e4,0xc12771c7750ee21d,0xc271dca71ca170ae,0xa2fff00067713b83,0x3b83160c9bca1f13,0xc9824e58303f05f6,0xf2bc582e0cee385c,0xb19c0770a1f13c98,0xd4dc00ee33c07748,0xccce1dd980383803,0x3b83003bb4a1ed97,0xc9824e155ad5d5c7,0x32ab00230ad070c,0x4e83ab41c320e0db,0xdc4f09824eaac2e3,0x1f17ff978e21896,0xb5ae313ad63075ad,0x55800b87e383a383,0xa3168c50feda0f93,0x49c200196258046,0x2712c4ed70313892,0xc4276b80c4e21386,0xd8309d470bfef098,0x24e56ccc50005729,0x7f1473e5fbe5bfe3,0x17e1b3e18adf15b5,0x15c54b8178f8a582,0xbc94af91bf8d2f97,0xdf8c4f919f1afe15,0x7e04b0940962f7f0,0xa88bbfd418d6a119,0xd46b032675cc1835,0xce5e40f304fcb77e,0x4c3f917f09f2ca7c,0x74a015c1576f97cf,0x949f91af8d1f8c2f,0x915f1abe153e0190,0xe464b1e38141c465,0xcc1fae175f88cb12,0xc232fae25919635c,0x972da91fcbadc0eb,0x765beb7307e447c2,0x7adc97f7a00174fa,0x8bdfca3fcbd7c687,0xcb57c87f8d1f0a7f]:=by decide +kernel
theorem a26:Q 416 [0x1650,0x4970b22c42c5617e,0x45a85efe2160aa4,0x1ccef2fce1e13c0,0x72f402c2824b8462,0xc42c08c2cc27c008,0xe0e0017927fc5eb7,0x25e5e840032c4b01,0x19726712c0c4e24b,0x12c0613c84e2581d,0x635c8b0be5c2e074,0x9d6e66fc1270162c,0x840165042c560fe0,0x4a17af8a5cb02962,0x7e6703955f99e879,0x9c17925fb5e307df,0x3f97a1614215e202,0xc282160064b982f8,0x18af3382f2a9f3,0x381ccf43c91fdafe,0xbc0df2f4627e0457,0x92d8969023138d69,0xac8d8e92c4b08cb1,0xad1d71d635a36adc,0xed5b82f11e13c68,0xce0329b82e12db02,0x245c89c4b033b892,0xc4b05e7e1963581c,0xdc44f25cb617cb85,0xc0e1765be667ca6f,0xb1c2785c9799f405,0xb13b80658f1c1138,0xc1c23838d62d8b61,0x89c0658972d8b72d,0x889c427032c6b92e,0x5b54ff975b81d6ec,0xb7c52fc77daf5b92,0xfef405b13b806271,0xe38307183847071a,0xc5b16c31380c4e25,0xcb62dcb622703138,0xd7227913aa5fcbad,0xc0eb765be3bed7ad,0xc978378d9ddb3b89,0xc57806fd783b7f70,0x4ea8ff2ec3c0fa,0x765bf17b5f1725ec,0x47f4ab82b9d55716,0x6da5c617e2aae572,0xae7b852eff1ad5b2,0xbdf15ceead8573ba,0xb75779e3595c4e2b,0xf2e2bc0e64fc178a,0xf09e2be878bbf647,0xf57d2958a7728356,0xc4e309f023ad46e1,0x44e0c4ea6c44e0d5,0xb606adb0c4ead937,0xa41fa5e4df07877e,0x4de3bc9789f52198,0x2eccce031dc00cee,0xc01dd4ffa3ff3b3,0xe283e607e173e276,0x1fe738ab89c17e9e,0x33c56277389eb001,0x3917986f89c04f35,0xe4ffc3ebfa3eb305,0x70b8ae09c1dc0478,0x70c770b803138758,0x6002769e0013b51e,0xf81c7793df321f06,0x82b8e5033bab6556,0x475c1c00eb20e0d,0x5b606adb0c4ead93,0x7f6070262dfc9793]:=by decide +kernel
theorem a27:R 432 6 (p [0x59570170b02e338,0xe72fdf0b961dd9cf,0x8776caf89e4c1270,0x29ba810b800185c0,0x67752adf33a49f1,0xa7f315f0dbf138c7,0xf00892e4b12c0462,0xe5d712c0c4e24b12,0xc075c84ff712c36c,0x1d635c8b0bb25f0b,0x81d275b953f049c0,0x2c2400b55d216970,0xb55c082daea045b6,0x119d5b19e44e676b,0xbe670399e8799c17,0x80f09e317dc797a9,0x393b865cb60462,0x7465c960613b0ff0,0x1972580c4e184ff7,0x92c189c3ac36c309,0xd8ec97d22f9dbf49,0xc77951f049d20069,0x1e27008c4f25818,0x4ec37c065c84ed70,0xcb0eb0309d47487,0xffbd271de53fc127])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d3 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27))))))
end Cp10u3d3
namespace Cp10u3d2
def R:=l0 B p10u3d2 p10u3d3 438 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p10u3d2 i n:=d4 Cp10u3d3.safe ok
theorem a0:Q 0 [0x2cf80afeb75,0x9e23c7788f25eb73,0x5e23d35b9af11fab,0x70abe029fa4f0a3f,0x73d27dcf25e93c87,0xdcf09fe93d3b9fbd,0x7753eb76ebeb751f,0x14fc26fadc4792f5,0xba9c47a6b75388fd,0x5bf9c47b6f49e12f,0xc4792f3de4bd6fa3,0xdd2fb6df11e9b6f4,0xd6fa3d47849f8a7f,0x5bd6e4bc47a714fc,0x23fdcfd5be8f11e7,0x4bf2711fa4bf4479,0xd2fe88f9393045f5,0x1f17087e107cf792,0xf29edf7cf7a653c1,0xffb6f07bee4fca7c,0x37ff5edd7c97b93f,0xb1f0dfc1dfb93f4c,0x1cf837f6ebe0d7d4,0x79ef25ea3e379ef4,0xd47c6f6de6ebedf7,0xdbaf92f6de9b75f0,0x67f5bdd2fb6f7ebe,0xdbc97b6f063e7bd3,0xbfc5bd2ed716fc,0x394f16f33f9c0b78,0x4b8378b097057e0d,0xe6704be25f0e07fc,0x2c1bc580df017e6f,0x3ed38f04bc49c4b8,0x6b8ddb2e6f0bc11d,0x7723aefb3fb6fb23,0x82ee37fbab06eafb,0x8b8de2e53d653d4e,0xcbcc7690f0380978,0x939ae771ae19edc5,0xceed71af0cf0971a,0xed9ddc715829f6eb,0x83d600ef804f83c1,0x3825ee3c0e097893,0x806f367bdaf5cdc0,0x6f1bb0f1702df047,0xf8706ff70dca78dd,0x4e1d78b8ddaeeb8c,0x753b1f4ed71e0704,0xbc1271ba9df76fee,0xa765efba2efb89fc,0xe77013e037b6776c,0xf7b5dce7701b810f,0xb1c6df7037e00273,0xd3f6b8f03825e24e,0x5a9cb6bb4e19ed38,0x6789e2e77013e2ce,0x3c2f3bcdcee6753e,0xdc56676399cbbb80,0x33e009fee138d71e,0x704bc49c04b9ae8,0xbc375611d77edbec,0x8e0bb8dc0bfab0dc,0x23f7171bc5ca7ad4,0xf5807f690f038097,0x89391d776b80afc2,0x5c14f86f1b97591e,0x2e4753f71723ddfb,0x4fe47bb8475dc83,0xfb083c0af847ec47,0x5388e017da717e43,0xc0e0978938097c67,0xee0e08fc10f85cce,0x175399f078ec5b94,0xeec47813f0b753f6,0xa75bf6b7ec08fadd,0x4fdc33f047a9c47a,0xcf6b8f03825e938d,0x29e07fc077c037ff,0x779e33c0cf817f02,0xbe1ef013f51e22fa,0x701fe003f40f6b8f,0x3897824e01bdaed,0xb5c6ed86eac23a9d,0xbbb841fd88e8bb8d,0xf1ba9c1bc5c0efd3,0x800f8ef45ebd383b,0xdae3c0e1bef89789,0x3816d72c67ab8389,0xfb2fee16a72eee23,0xf647ec08f9614e00,0x7f83bdafdc5c007c,0x83e9cd7f7a7ebb5c,0x781c49c4bc49c037,0xc41eb13adc4fda9c,0x4f83c760b753f777,0x2bd38ed4f5a9eb3b,0xd3f6a7adaec769da,0xe3c0e097824e017e,0xebb1c4ec76b89c04,0xfb1c4ec71396e01f,0xc02f88f61eb753b1,0xd6e23d6e0ef8bc0f,0xd5eb753b1d67c0f0,0x7e077b5c007c077,0xb4ed71e0704bc127]:=by decide +kernel
theorem a1:Q 16 [0xeb84f2,0x27efce1398e13862,0x7638b5f93b89c678,0x6270bf9e4ee270e7,0xe240e6e63b7203c3,0x73c9dc08c4f21bc2,0x7fe3638184e26fc1,0xb72d862796c0db0c,0x4e189e44e1b6189c,0x31386273d3f6865f,0x3b477841f49cb53,0x867b4e19ed386789,0xe2e19e2753edc58e,0x3cdc0789d4e58cf1,0x599eb3397770267c,0x13fdc271ae3c0e1,0xbef89396a72daed3,0x867b4e19e278b9dc,0x39f89d4fb71671e1,0x79de6e7713a9cb19,0xe2b33b1c4e5ddc09,0x7f004ff709c6863f,0x3b4d783ff127083,0xb115e46eeb977582,0xecb3f62479ec48e0,0xec257d1bbae5dd64,0x6eeb977596e3dcf6,0x178b8d7de9e4b5ba,0x9c6bed4f18dc48f3,0x5c61c7da93c0ed05,0x3f5b8b3f49c5d89c,0x163e060f31cbbae5,0xdd63d8f72b71ee7b,0xb8aff123f7779ed,0x6e2b7c48fdddc176,0x59fb123cf6247024,0xfd67ec48f25891cb,0x3f6247ec45fc96b7,0x53891ece83c48f3d,0xd9c37fb42afd2781,0xda93c28fa4e0cfd8,0x9d8e270bc5cce2a7,0xc2e271d8b73dfda9,0xc1df03cb78bf6a70,0x1df17ec53ff9c52f,0x820fc77c5fb59e63,0xf653b4e3c12f049c,0x147e33f707143e27,0xfc2e670ba9ccf83c,0x762dcf7f6a77623c,0x48f85ba9fb53adfb,0xbf6227d6ea7ee19,0xf823d4e23d67f653,0xb66781c09fe0efd2,0x71ac713be026fc4e,0x7713fdc267c4e33c,0x25fc4af893f139dc,0x4e23c4f03c47a8f5,0x5e247ceea3c077c5,0xc21fc77e9c207c77,0xa0787bf13c0f13e9,0xc4e81e1b7c4f1713,0xc0f13e9c4f03da18,0x7c0e137c1af89380,0xc1c44e11bbae5dd6,0xf63d859fb123cf6,0x247176b3cb72363a,0x7b11bcd623790ef8,0xb8a0fa7975f4e247,0xec35fc608fec48fd,0x885f90efd3891e31,0xb891e6b8faed49e0,0x70f4fd2784bf49c2,0x3fcadaec3f57d633,0xd58cf8389fbafee0,0x46f91eee2388bfec,0x8fd889f11daf5a9c,0x87f077c5c77c5eb,0xd3f6d38217c77e9e,0xbd3f7a71ded00db7,0xc49c0b6b9633d5c1,0xc4fd97f70b539777,0x11fb23f620fcb0a7,0x207c1ded7ee2e0d,0x7f0769c83e9ebd3f,0x5d67d6d0bfe07127,0xd1e127c49d6e1ffc,0x1bb6376c6f176c3e,0xfb1c4e020f8badd4,0xe23d6e0dd170f7e1,0xbc5c6ea701df171b,0xa2ecbc3bd67d7a76,0x39af63967b5c781c,0x37df049c1e7c2b6b,0xd633d8e27ec4e047,0x61e47bbf647ec11d,0xa7d9f5a9d8f03c0e,0xf6bd7a701ded3f7a,0x763e9c6f3e0704bc,0x127077f107ac4ec7,0x41d4e27c1e3b05ba,0x9fbbb95e9c76a7ad,0x4f59de9fb53d6d7e,0xf4fde9fb69da177c,0xe13049c1d7dd763,0x89d8ed713873f638,0x9d8e272dc38f86ff,0x11ec3d6ea763add8,0xeb7077c5e07eaf5b,0xa9d8eb3e0786df03,0xbdae0d7e03bcd7e9,0xd8e6bd8fa7685bf0,0x3811fc19f824e170,0x3834f82e93d6e19f,0xc32f9ddbcf85dc79,0xde5785c31f9df42f,0xe70bccf0b81d2781,0xd2781ceef07d2781,0xceee3fd7b8f0bedc,0x73bccf01c2fb799,0xf9bc93fe7861f0b9,0xddc785c879dcc785,0xc879df42fe7b9e93,0xceee3d27b7ffb9e6,0x3c2e17fee7ba9f49,0xfbf3dc7a4f6f3e0b,0xbff3c2dfdcfd9bb6,0xf3bc9cc7c9cefae3,0xf4efa63f4ee99f27]:=by decide +kernel
theorem a2:Q 32 [0x4b86b8,0xdd47b65b9c11d772,0x3aefb3c83c4705dc,0x37ed770dd5f7171b,0x94f8bb8df29eb539,0x8e02781312735db1,0xaefba2efb966bdb6,0xb84b8d7365d5c070,0xf86e58dc027fb9bf,0xb813b17809e13127,0x1bbef7dd177dd177,0xdc4eb3df706f06fe,0xed79b80f00deef58,0xdc027fb9bfb813b1,0x7809e131270175a6,0xe33f6e0b6396172d,0xe72eee01de6bcf38,0xd7b2f01de53b5c63,0xa9eb8b809e1349c5,0x1cb53965bcb2de5b,0x5dced7abb5e6eb3e,0xaff705b9eae6701e,0x6719fb717c71bff3,0x72cce5b9c0afc1e5,0xe0f0d3f0af4dc980,0x9e13127012e6ba2f,0xdcbe38475dd0784,0x705dc37ed770dd5f,0x7171bc5ca7af4e31,0x7eb013c0989391d7,0x76b838fc25c70f86,0xf1b9637fc8ea723a,0x9c377d07a9cb5391,0xd4e11d7741e23820,0xfec8f7720f19fe0c,0x3f23a8eb5e09e131,0x271876389d8e3763,0xc5e6e36fd8f37041,0xea7f391c083fceb7,0x6b877a8f066f8ef8,0xb8ef1b3ea3c6bf80,0xefd3b1f4e02784c1,0x272d17965bc09733,0x8dc2d4e5a9c8ed72,0xd4eb751e5a9c107b,0xb29c8e1da9c83dd9,0x6ea39304f0989386,0xaf8376ba8fd5edfd,0xc37fb86ff7ac69f8,0x1a3e83d4e0cff0cd,0xf41e4720f538ddae,0x6f170ef8b8ef59e,0x376b8dd17af4e0ef,0x8b8027b17931270c,0xbf2b6bd6d7ac4f07,0x13f7c73bbbf6a710,0x78ed4f5b5eb0ef4e,0xb751f5b5c1de5396,0xe0278131270c9f75,0xd8e276389d8f3763,0xa9e6e31fcb718be3,0xfd8eb763add8fa7,0x5ba9c077acf5bacf,0x63a9d6ea759ecbc0,0x77a9c307c77a2e02,0x784c1270bff01bb5,0xdbfb86ec79b811ee,0xeda9c83c08ed7ada,0xe077e9eb6bd6d70d,0xe2e0ef45c04f0982,0x4e05ef8ce3d8cf9b,0x1c6793385c5df896,0x276bc99c2fe712c4,0xed70ce0493389725,0x8960458f926712cc,0xe5be4ce17147e258,0x7313be9338972589,0x6499c447fc962583,0xff83cf83bfe61d7c,0x2e2e7da170d3e059,0xf08be938220f21c8,0xdc2fe71ae4b19bf7,0xbc0bb1766bcb3f6,0x2479ec48e0ee313a,0x3775cbbac8ddd72e,0xeb2de35bc98f1717,0x5f4f263a9c5d753c,0x6371ae6b8d8ed49e,0x76adc2bfb527090,0x73763c63799bc75c,0xcdc4c7211e16ff9b,0x1e70e143f9cdc8c4,0xe8d8e5bc63791bc7,0x5c8dc08f9ee31bcc,0x1e3ae60f18de363c,0x75c6c78cc78bc98f,0xa78cc753c98fa768,0x67f03b447843f127]:=by decide +kernel
theorem a3:Q 48 [0x1d,0x793ae1398e138627,0xaf4f2d89fee189d8,0xeb3e5c7fba4036e4,0x7862731e6f203c2,0x31bc8dd1f6199e6b,0x309c93fcb606279,0x9c6786dc89c189c,0x313cd6189c36c313,0x8627377f51c7cff0,0xf09a4e02eb53d633,0xccf37011d8e5bce5,0xddcaf4e20e53b4ec,0xbc07794ed731ebfb,0x8cfed4ec735ed1ef,0xe0702635b53bdcb7,0xb65bdeed714f7bb5,0xdb3de53e6eb3deff,0x701bdb7bb67bdeff,0x77380f06f12ff6de,0xf370de36bbde7925,0xf6dce3623be9b8a3,0x8f5fe1e131270155,0xf1d4ac8d5b6288ea,0x47523d9d5da80048,0xfc47230476b82391,0x808ed708ea77718e,0xf3b538478bbb8d07,0x883fc7da8e73c79f,0x81349d48eb584cfc,0x98faa5d6b18c4b1,0x2ff5ad48ea23ddd4,0x47bbd9d8ea47176a,0x7511d4e288ea4752,0x39672d48e288e487,0xd48e59c8ea23ddd4,0x8ea4708cfd9cb523,0x8f76741f6720bebd,0xa8e25be73f8784d2,0x74ba2f4b96f025c1,0xbcbadbbbf6a76daf,0xda9db8bf9fbf3f77,0x7041f17eeeeec6d4,0x78ec08e34878f1f0,0x9893b0f257e253e3,0x3dc7feef24fe6bdc,0x7f925f247e487c67,0xb0f81ec3cd7b0f69,0xc45fcd7e9d03f4e6,0x5f03c81fe9c04f26,0x93816d72daf589c,0xce27ec16a72eee10,0x7f62da77cfe53807,0x7e9fb35f078bf6d3,0x8457c77e9ebd3bae,0xa3bfdf903e04c49c,0x47fc8eb11ec3c313,0xa313c6370c4e8c4f,0x1c1c323be08dfd9c,0x8e119fb3a0f0d07c,0x63bd67ec323c75c7,0x591877917f8c6e8d,0x6f18ef8c3bf4f18e,0xfaf4f1877c5e30ef,0x59f1ab53c6378c3b,0xc8afc663c61de6be,0x323c61deb3e31bc6,0x3be30efd3a8e3bff,0x8786efe4d27113f0,0x6ed76dae376c3756,0x76a76d4e20f1da9f,0xb538378b81de8bf7,0xe7ed4e378b8de2e0,0x8ed1dbf2bfc09893,0xadc88f90713b1c4e,0xb78bcdc87fb1e6e3,0xb6396e6bfb5396e0,0x3bfcfdb5d6e6bfb3,0x5e1deb3d6f17eeee,0x6bd9783be2fdc5fb,0x45d477fbf05fc260,0x93886f80ddaedfdc,0x3763cdc107a8f6d4,0xe41e47083d17d9e3,0x75381deb3c6ed71b,0xc5c077967b1e2e37,0x8b809e13049c42fd,0xd76389d8e276389d,0x8ea79b909f2dc83f,0x905f63add8eb763f,0x9d6ea7077acf81e4,0xfc0ef53add4eb3d,0x9780ef53880f8ef8,0xbb1e2ec7d3c5d471,0xd7ffbc2609387ff8,0x838ddb1b94f6feec,0x7138083fcedddcb7,0x6f170de2fda9c07,0x7c5fb53d7de9eb69,0xeb8bf7a768e9f038,0x4c12701ebbc3f7c0,0x3c3efc5784fee04f,0x87cfcdc7bf80f1eb,0xf374fb61e03d7780,0xf5de1e7e73f878af,0x9eebc2780f21ebb,0xde6ffcff5e03dcef,0xcdcc794f77fe03c8,0x7aef1e3e1cf09eeb,0xfc2780fdbcdce7cd,0xdcef80fdbb9dfcdf,0x374c07b0f39e13c0,0x7bfdf0eff49e63ce,0x78edf49e99cf93a4,0xf7fbff3c27cdd331,0xe98afa3827fcf1d7,0xe73c74fcdd3f9f09,0xfe6f4731f479ba66,0x3d3039fc5bd2ed71,0x6fc38e5f16f339af,0x2de12e0de2c25c7,0x1fe1c5bcb25c0de6,0x716fc38d5f2c65f8,0xc9f17fe009e13127]:=by decide +kernel
theorem a4:Q 64 [0x6d4e19,0xed8cf53b2f0cf6cb,0x6f9dfee35e19e097,0x45ed76dee5d5c56d,0xa5e0eac33cacf800,0x2735e5afc02f0984,0x1f25e4db7de776b8,0xd79dfeedc5ceff72,0xcf3b8cf01bdb7bb6,0x7bca789c07a0edbd,0xdb83ddfaf07157f0,0x9f07967969f00b,0xc2653dbef930175a,0x6f0bf6e0bacb0b99,0xde72ca785e0eb8a7,0xeb94ed718fb7ae2,0xe01784db792f09bc,0xa72cb794e5fdeb8b,0x9633e6e53cb19e2c,0xe3d5cceb3c2be17e,0xdc57d720ed7acaaf,0x8041d375de4c02f0,0x983df25e4d8706ed,0x8ddb1bc5db2cff5f,0x5c107a9e2e23d6e3,0x78b81bc5c6ea701d,0xf171bc5c141f0efd,0x388ff3e9dc6f805e,0x136ebe4bdbaf965f,0x26163f19c07c1c2f,0xd70b99c2ea733961,0xf1d88f7653f654fc,0xb753f6a705be9fb,0x53823f4e23caff80,0x5e13073e4bc998f2,0xbbe5a2f2cb782dcf,0x599e0e672dae5a9c,0xb5391dae5a9d6ea7,0x29eed7cb53823add,0xd94e472a3e01d96e,0xbbc00bc260dfc979,0x315bf6b8cf2b3ed7,0x45eebcabfc2f2abe,0x2ef17bb953f2a3e2,0x97f1769d1709ffe9,0xc02f09835f25e4c5,0x3fc1bb6376c6f176,0xca6fd7070107c5fb,0x53addda2e52fc0de,0x2fda9c1de8b83be2,0xfdd6a75b8d7b8df0,0xbc26dd7dbef84c5,0x27c1bb5dbfb8ddb1,0xbb75c1cedf7b6a70,0x83d6eed17d9fda9c,0x6f1700ef59fda9c6,0xe8b81de005edd7ca,0x3f936ebe4bc98a2f,0x883bae41d4fc7287,0xe0470b7d3f6a7af4,0xe01dea7ad4e0ef29,0xc83a9eb8b805e13a,0xde4bc261cf589eb1,0x3e0f63cdd8fb773a,0xef2deb5bd6507d6e,0x23d6f07d3add4e27,0xfe5717077a9eb53d,0x71703bd4e27be3bd,0x67c5c02f09b6f7eb,0xe4d87849f1cee07c,0xe75ace7573d6e07d,0x4badaf9b1ce7173f,0x7a752dce5bc7382a,0x5d4b1912d4378133,0xf54ba9799ce25aa5,0xc573d5c95fa962a2,0xe752dce5bd52ea58,0x8ff896a44fc447c4,0x37c42ff31ffe03c9,0xdfa8e03c7ef84d27,0x56a56aadbadaeadd,0x6d741c2712fbd39c,0x76b8515b6a77032d,0x5ee04c7d52ea3723,0x2d45613929f56c0c,0x4ea138cf56d44e0c,0x4e25ab11386d8627,0x541c9cfa8e3eff87,0x84d27025c6ed94ee,0x73de12ebba5c9bfb,0x1d2ec70976baee1b,0xb1eb6b8bb86eac6f,0x171bc5dce7bf0798,0xe02784c1272d4e19,0xe58cf53b2f0cf69c,0x33c4e4d7ceff7138,0xcf35e0b739dc4e03,0xc4e33cb19e2b1396,0x272c04e33cb19e01,0x38a3c09fe1e13127]:=by decide +kernel
theorem a5:Q 80 [0x5a9cb19e35e,0x5fdc4f172c6789ca,0x7b7789e47acf05b9,0xcee0af91e5a9c5b9,0xcb1396672e778d5f,0x800275de137987fa,0x5e1359e4bc982ca7,0x2e479ce8382ce75b,0x96f397772b19e20e,0x29d590719f23cc77,0x9eb8b99f6eb735ed,0x30be0709824ebb80,0x35db8b9af0735e6b,0x825c45edbdcb35f5,0x715b5c3783d6366a,0x7d58d8677d584dea,0x7a5e04c2af92f161,0x4e5e0f5620e08eb7,0x77e72eee14f59a7f,0x1dab8bd6d779fb35,0xe5ddd4e3b2dc9bcc,0x7d2f02614fc97932,0xca719e1bdf16e7ac,0xcf073396d72d4e5a,0x9c8ed72d4eb7377e,0x5a9fb53f9c11d6ee,0xd4e5a9c8e697c03b,0x2ddf7801784c28f9,0x2f261237913847dc,0x9b9f8d6f307256f2,0xb78d2ef35bcf7237,0x91bc63bc47dc971a,0xde7b8c6f2378c6f2,0x1de667e30ef8bc87,0x79b7f23ee7b8d6f3,0xdc65b98ff8d6f196,0xfe78cb78b937dcf3,0x7e13b9e4bee79b5,0xf0d9f82dcf599e0f,0xda9c6c7c2d4e5a9c,0x475b8239a3f1da9c,0xb5391c7777539da9,0xcb8badfceb735fed,0x31ffbc26093845e0,0x4bcef6c6e5d66b91,0x7b6bbb71722feeee,0x6bddaf917847bb91,0xdae41fd91c6cd0f8,0x8e6c197f11c26f21,0xf4bc263a9f25e35b,0xf5b5c4e6afd58cfa,0xf8f0713c1c67d66a,0x7c69fc697c11c779,0x1fb347e343e478bd,0x6d7adaf5e9fb35e3,0xbccaff66bc77f7a7,0xae2e0efd3d7171de,0x637eb8b937981fa5,0xe1309be4bc12e6b8,0xcf5683ab3b53b6a7,0x11c6e3b35f679776,0xbd61d9afee2fdb4e,0x76d7adaeae2e4de5,0xffe97813097e4bc9,0x8cff9076bf9f5789,0xf77f5c4eb7138cf5,0xbc1ccef8337fda9d,0x6fdadcccff6b7197,0xfed4fda9c657c1de,0xa7077c5fb8badcd7,0xacf1deb3c1dfa75b,0x9af5bf9c9bcbefd2,0xf26e97c18f9374be,0xdb7c98c9f9589d59,0x753cdcc8f811c2d,0xd4fda9caf4e16ea7,0xad4f5b5eb6b9dc5d,0xae76a75bf9da5efe,0x9784c12719c41d8e,0x270b89c6785f6e67,0xc1e3b5bf61731ffd,0x85fcfdddc18df077,0xb5c2ef3a9cebc5fb,0x35fde9cd7b1e2e63,0xa9fb317ea3979fa5,0xe13049cce63c627c,0x3382f33987f01fd8,0x5d6e1730bfda9c2e,0x9f6a73398f3398f3,0x398f52f338c782f0,0x1ee77cce63ee7983,0xf3398f0b98f7ef33,0x90f52f3382f3398f,0x39e607c24f31e672,0x1e174ccea701e0bc,0x5ffd2782f17df49e,0x982f4cce43cc795d,0xf05efd2790f0ba66,0x721f73cbcf80fc9e,0x174ee7977f0b8c79,0x75f0b8c7a60b9f8b,0x7a5dae2df872e3e2,0xde67f3816f09706f,0x1612f8716f33963f,0x2d2e56fc1bc14ff2,0x93e517cb39c00bc2,0x6117c979304ba2f6,0xb8ddb2dce12ebba5,0xcb7f8dd2e03dcf5b,0x5d5b5d771bab06f5,0x86f171bc5ca7ad4e,0xac02f02610fc9793]:=by decide +kernel
theorem a6:Q 96 [0xdb81c7e7db721e,0x7dfcfaf9f3f1f1f9,0x5faa765fb7cdfb70,0x390f0390f03ccf7d,0xbe43c0f33cf7fedc,0xe21edcfcf6f831f,0xbb765f93cf5f8f4f,0x98f4c87e9e7f3cbe,0x63f487d1cc7a733f,0x4b53b6f5719edb85,0xcf1fb6e17dbf9dea,0xf86dc59ce19c2cee,0xf9ce176dc2e39c74,0x7c2e59c7f387e17d,0xbd5c17050f260938,0x5867b8ef3a0e1653,0x9653be7f11c4eec2,0x38eda7af4ef3f633,0xcd7c9ff79ca73b53,0x827698f89e13049c,0xb5397b713e9cb19e,0x59edde27f397b70b,0xcf739dc15e1676f,0xdce589cb139604fb,0xbc04f83c13937943,0xe2793049ce738f23,0xc6789cee271cee3b,0x4ee73c3e277389ca,0xbb4f5a9c4fd731c1,0x38cfac6bc4e1afac,0x6784e50f89e4c049,0xeb53867b4e19e3bf,0xe7769e2719fe77ab,0xe19e7387791e33c4,0xe173b85c5627739d,0xeb0013833c270a1f,0x13c9824e67f385f6,0xe35edde27d385da7,0x85fce17db8ce1dc1,0x7f3acf05d0702e67,0x5382e04e33c04f2b,0xc13b4a1eeefc9824,0xe0b29cbc1eac838b,0x29c475bbb11c76af,0x4f5e9de7ecd7bce5,0x39da9eb2dda63e27,0x84c1272ca7db8777,0xc59dbf73d66783f6,0x591f4e5a9d6e767c,0xb53f7e72d4e594e2,0x3addd88e0e6f876a,0x72396e28798f72fe,0x4c12705c1383bf9c,0x75fc772dc11ef38e,0xe072fc77f9d6e757,0xe079d3f01dfe713c,0xf13c0f027f389f4,0xed783f13c980938e,0x785f58cfac4eac83,0x9cea7ed4e08eb71d,0x9afecd7f7a7f3bd5,0xfad4f5b4e1c9f0ef,0x4e31ca1f13c26093,0x8e8fc1e17b91f7cf,0xe27dde83eefeb89d,0x6e2719eb715e39ff,0xda9dd9cdf5bf6b73,0x97fdadfb1dfa7ecd,0x7adfcfda9c393e3b,0xde7077c0f0ef35e1,0xde6bd6e50f89ed26,0x93b1ce3f8027f39,0xdce2f89cee3b1388,0xf13f9fb5389fb03b,0xe0789fcfda9cd7bc,0xbf0778d789cd7f66,0xbc13f9c4fe76c61f,0x777e4c049c70fc83,0x8cf13b4f0139dced,0xc8ff6a713f627ec4,0xeed4fd9af00778d7,0xbd5fed4e271af13c,0xf04e50f89e4c049,0xc1c1f0594e1633d6,0xb172b71625f6a70b,0x6b80165045a5c02c,0xdef964589667367e,0x29705a9adf021673,0x8a5c6719ff064fc5,0x2f26750de6737fe4,0xde67313e130b3e4b,0xc09779db14ed7165,0x39653ecf11c6e761,0x776b8762eef3f653,0xcd7be7f2daf0bdd8,0xac02f02615fc9793]:=by decide +kernel
theorem a7:Q 112 [0x473e33f70746fe8d,0x7c2e53cce33c2e67,0x1d8b7f3f2f0bf2fe,0xd4eec47a33f2dd4f,0xda9c5bf6b753f70c,0xfc2fda31f11fa7ef,0x4e23fb6ccf03b4bb,0xf82f84fe13c685c0,0xecb845fe95e17cb9,0x9f2e676f7e03dd9f,0x80fcb9a785f2e17d,0x69fa17dbb2e95e17,0x399c0e67039de17,0x99c0e7745be17038,0x5cc7b4f807e17db8,0xe338af457e02fa1,0x75385e5785f6e01e,0x453e17f399f42e63,0xcce89fd12fa23f0b,0xe99e8f37443e6743,0xfe17a39df4877cee,0xe3fc2e95e86fc2e6,0x3da05bc973af7b8b,0x16f35c7611cec47,0x22fbbb7e7ed17bef,0xd5edb977753b2f1d,0x96e0398f89e63c17,0x80eebc2780e43f41,0x6f1bddcb6b9479d7,0xb6e5b5c0b792e376,0xc5842fe1b8b01bba,0xf6dcb0dc5baea5e0,0x3a8f89e70f09e039,0xf7fd04bddcb79ee5,0x8e735c22f539ee58,0x22f4ba9dbc396e73,0x659bf3b67bcbdbb9,0xd4fc7403e03aef89,0xebbc17baf09e00e7,0xd7f6b6ba9f579aeb,0xb9ae37433ed94f83,0xf9cd704bddcb78df,0xe5b9cacd742be0d,0xcbac0dcbac372ae7,0xffdc3c075df13c70,0xf01cf9fe8dd4edb5,0xc6ea73af1bdddb29,0xe17f3b653c06f30e,0x51e17338427e0dc2,0xe0376bb9e0e1bd5d,0xee17f385c01d47bb,0xbf38784f01cf8fe9,0xbf8857dae8bdd7a,0x13f85e33c5ddf7a1,0x1f41be827c817e2e,0x6bc8b9af69cfef94,0xbc17f8f09fe3e278,0xe7b7f44b96fadae,0x12eb71b9673aefab,0xfb53bb22f23876fb,0xfb51fdf9fb5391d7,0x7107f876472dc075,0xdf13dfbd4bd77c81,0xf01cf5fe81bcb7ae,0xf76be3775e0deebf,0xe375b8ddaee783f,0x6a7ed4e108f883ee,0xeb720fbbf6a3d6fe,0x7ee3af883fd07bce,0xb7417fda0f3dfdad,0xfb2dcfdf80ee4fe2,0x7870f09e039e9fd0,0xdb8b39c339b70b41,0xbe05b9b72c20bf5b,0x94e0b7539777047a,0x9eae7bf6ecbc0799,0xf13ce1e13c0731e9,0xa9785edcb6b8b73d,0x6678399cb6b96a72,0xd4e11d04f8ec47bb,0x96a75b9efee3af91,0xc76538ecb701cc7c,0xd9f0e1e13c0721fa,0xded8ddbf3bdd03,0xff1d8e767be2e817,0xc20ff3f6a75b820f,0x3dedf9fb539efd5e,0xb7edb1ef0abc8ea7,0x5bf9c07727eeefe9,0x782f727f05fc0772,0x7e80fcf3fe806f2d,0xe3729ed8ddb1bb9d,0x8e76a78bb2fed4ed,0xc5c41eb776a7ed47,0x841eb7ed6fe76cf7,0xb63deb76cb701dc9,0xfc4fa5e0bc07f5e1,0x3c073cbfa02c2f57,0xb8cfb72f6e166bc,0x23fce5a9cb02dd4,0xe5a9cb7eca7047a9,0xf8e7bc0799f43e67,0x82f703f207c0731f,0xa63c78f82eb7eba0,0x1f3ffe7745e1729e,0x770b9dc2ee8fcb75,0x5e7f7c23fce17538,0x8f5b88ff3ade3af,0x9dd6e7efc47add57,0x9ef5b9ef55eb711e,0xb73bb0ff380ef07e,0x14f9c3c27803ccfd]:=by decide +kernel
theorem a8:Q 128 [0x140fb6e5a9d,0xb7aba2f6dc2e9ffd,0xb70bb6e0b39c339b,0x717574cfe0ce39c9,0x67cce5a49f48be8f,0x7cce582e8e7e5781,0xc8bfe57d0f313e0b,0xc7ef84f0d3ee3f6f,0xa16a716db82ce716,0x33a0e25f6a713b96,0xd7002ca08b4b8016,0x9c7ce71723716132,0xf88c5b6238389667,0xc1e35822db12e60e,0x4fbe676f7e67a1e6,0x730fe3efc27addc7,0x8738291cb33ad70e,0x1cee38ab9178e74,0xf7f9b61cee394739,0x9d6a3715752c646b,0x50de15eb51b8f73d,0x8d66785eaf72eee2,0xc7cd1bf80f767e03,0xe8780f05e2bc2780,0xf4f3e19fdc79cedb,0x9cedb9cedbab11d5,0xc69dfe4ce35f6a75,0x6cb6b8738291cb19,0x173a86f0e75ad6b5,0x5ce78c6e738aad31,0xf88eb56c23ad46e4,0x75ab62278d1af93a,0xf80fcbf743fb05fd,0xc09f0cbee3c33f9c,0x676dc19dda0f191c,0x67919d4e2599c678,0x338124679338960c,0xe30718382e30705d,0xd99d4e130f88cce2,0x588eb9838d647071,0xae46753c99c9cfc2,0xf970bd0f5b82f1f3,0xe13c2ee3c016f25c,0x1bc580b791d2ff8e,0xc473b6dcbbb91eef,0xdddfbf3f6fbcbbba,0x9c765b80e63e27a9,0x780e3cfc2780e43f,0x4b29dae0b4e3ee7a,0xccf073396d72d4e5,0xa9c8f772d4eb74df,0xe5a9fb53edc23a5d,0xf1d88e12aff6a72d,0x4e3b2dc01cc7b97f,0x38784f01c87e82ed,0x8ddb1bb6176fce17,0x4dbe770b883e2e04,0x7f9c2ea73b8129fa,0xff3add35f9ef4d3,0xe23d6e37e76cf7f1,0xdb23f9cefcbceee5,0xe8b7f2febe27983f,0x5febc27faf71feb,0xc0f33f48e8beae99,0xfc997f8f5a63fe3d,0x5c987c578cfaca79,0x2ff92ef91dae47bb,0x91dae4791eabe2e4,0x791e08e4a3fda4df,0x23a47f241f55fd8c,0xf23c5cabfb19e473,0xdfdc0f55e8cfd15f,0xe5cc0f82f75fe13d,0xd7fd0f0c3ee3c00e,0x7144d623701cea71,0xcea71ec7b55ce795,0xb8f639d4e7385571,0x3588dc7b1ec5da9c,0x44753a88e1ec6b12,0x3835a8dc7b9ec07e,0x5c07d0f25bf17ff3,0x9eff7d27b8f1ec96,0x7c12c07e0f183860,0xf31c8d73071ac7b1,0xec5da57f176a71ec,0x5da55f95b8f73dad,0xd29f8f625896128f,0x96723cf635d9c8e3,0xdcbb53891fb867f2,0x3dcbb9ed6e92fc48,0xf6711e33d891e7b9,0x768c7d14fe5d27d0,0xf24ff49e5f7c77f8,0x4f49edffc05e0f56,0x41d4e596f165396a,0x711d6e2eeea72b49,0xbe3b14f58497e76a,0x7ae2fda9d6e6bd4f,0xb3c9bcc781c263a9,0xf25e4c493e25daf5,0xb5c970de372eb08e,0xbb91eee47bb907f6,0x23c5c8ea7107a47f,0x8fdc5c8ea7efce4,0x7867fd811da43c0e,0x348795df12717b92,0x2f804af1cf6290fe,0x58e3d71ec7b1ec7b,0x16c7b2bb7988f92d,0xfce2ed4e0bb483e2,0xcfd8973d8d62ce23,0xe7b176a79ec48e57,0x773d891caec72b88,0xf976a7976a744bf9,0x749f187d2782f49e,0xff7fe7b8f49e8ffc,0x7b23df012c4ce578,0xe4658e358f63d8f6,0x3d8bb723e2ed4f2d,0x8f72d8f60bb53896,0x5755e2cfd891c4b1,0xec2cfd891e5da9c6,0xbef4e57773d891e7,0xb9ed11fe5d27d0f4,0x9e0bc8effe784f49,0xede7c05ab33a0f0b,0xcb2de0475396a716,0xebb958cf0b75396a,0x7ac76a72e2e76a75,0xb9af698f0384c127]:=by decide +kernel
theorem a9:Q 144 [0x73d7c7adae,0xe76bb1d37fbb5ce7,0x2b3fadcec773b1d4,0xee72de56e07c67ab,0x1fad8f5b1f6f5a9d,0x5957fb1d4f5c5c63,0xe9d8fe76a21f0384,0xc127025c6e53c3de,0xdfdcb9b820ff3b63,0xdedb1d2e0dd1771b,0xebb8de2e077c5d77,0x1de6bd7731da87f,0xc0e1378a3b46720f,0xe713b1c4e1729e67,0x35e6719e6bc76179,0xb85fb2de17f3f777,0xab7c0ef79d4e077,0xe9c2ea7ef4e31f4e,0xc7557ed43be0709b,0xc12702de4be1c2c0,0x5bc8ea8fc7611cec,0x47bb91eefdf9fb7d,0xedb96a706f765bb2,0xe04dea38d05bd2f7,0x716fc3aa9f16f6dc,0x2de4be1cb6dcb12,0xea87c0de6725c0de,0xa77db7037a8bf2ce,0x719709bd471a30e3,0xdf6e7bcee17107c5,0xc3dcf785d4e77029,0xbf41fe7c3aa7f3de,0xa97eaf871b3ded9e,0xf55e83c3bc8f3bf9,0xd9709bd476b2ed54,0x7ea87c6ba2f8ba2f,0x85e33c5ddf7a99f5,0x23f23ca37e2e6bd4,0x4fddd1735e50bfa7,0x19751c1a25f6f5b5,0xc25f0e972ce75df5,0x791d4e11eee20fec,0x8fdbef5ba8fedc8f,0x91d4e475dc1bd49f,0x9647008f65c51d97,0x51c6853fe1bcb783,0x7a9dfc38df0ea6fc,0x37b9e0fda9fb5385,0x33e20fbbadc83eef,0xda8f5bbef52fea57,0xfb538a4fd07bceb7,0x51fe41e7bca1ffb2,0x3a9d6ecb8d65d471,0xa1b7175706736e16,0xa47c0b76dd4e2c51,0xfeb76dc16ea72eee,0x23d87807a9eaea3d,0x9709bd47684de165,0xbcb6b8b39f0e599c,0x5a9cb5384791e3b1,0x1eee5a9d6ea3cb53,0x88e76db8047b2e04,0xdea38d006f6deed9,0xef7bedf8ec73b3df,0x1751be1079efed4e,0xb7041e7bdbf3f777,0x3df007d6fdb63deb,0x7ec8e83c8ea75bf9,0xd9709bd470defda0,0x1bd778ddaed8ddb7,0xbb9d8e76a78bb2fe,0xd4edc5c41eb776a7,0xed47841eb7ed6fcb,0xdb53b63deabd0796,0xecb84de28e3403ca,0x2ffb63aaf01f3763,0xadf6ec7db9db91f3,0x5ea27fb5bf6b7ed6,0xf2bfb53bb287f5bf,0x6b753f7772afeca7,0x55fdadd4eabcf7b2,0xe137a8ed14704ba2,0xf2dae4ba0f2cce58,0x475df5796a723ddc,0x7623ddcb5388e764,0x1ea3cb53907f6538,0x8ecb84de28e3439c,0xef591c2fd3cee17e,0xe4785f6e11d42f80,0x47a9c2ea70475388,0xf61e47ed4e477de2,0xaf23f6a723a83f3b,0xf9cf7b2e137a8e0d]:=by decide +kernel
theorem a10:Q 160 [0x59,0xb82cdc5c70300152,0xe39852f1f2b5f23d,0xf1c3f1293e5dfe21,0xbf9879f2eff10763,0x89d8e275ba9e6f83,0xc760b7f3f777077c,0xf0b753f635ecbc0,0x77a9fbd3b1c6bcc7,0x59e6bd6e8bb51df8,0x1dae97ca3f824e17,0x6fb6e5a9db7abc8f,0x6dc2ebafdb70bb6e,0xb5cbe7385db70b9,0xb717575afe0ce39c,0xb37cce5abdf56be0,0x3cb05e57e5e57a2f,0xf09bd471a005bd97,0x92f870b016f23e9c,0x7611ddb6e5a9c8f7,0x723ddfbf3f68bdf7,0xeaf2ca71dadfce47,0x65c26f1471a5396d,0x729cb6bd7772daef,0x39d799d4fb705ae3,0xfacb1b96672cad6a,0xf88380ddd799ca7d,0x39072b1bdf81c26f,0x51c687391d57bbb9,0xd74faaf7380fac23,0xe9c4761e47538023,0xeee4753f6b708f2a,0xfedf791eefdf9d6e,0x7bc8ebb847bb3f03,0x84dea38352fb735e,0xb6ba00f9aebb9ae3,0x75cfed94f63b5dc8,0xf812e377380f7395,0x9aeb4fc1bb1eb037,0x83d631daf5b5d58c,0xb84dea38d33f4f6f,0x6ef3b6d71ba9cebc,0x6f776ca785cd7b0f,0x1bc2f370b99d4e1,0x7338375a3e3ae037,0x6bbae0c735e17f38,0xcb84dea38d162de2,0xc5bc0b97c00b5c7e,0x73aa5c6710de1639,0xc5c85c5896175389,0x1cbbb81659096675,0x38a5c559fe04591d,0x42c9f12ccea71238,0x567e2979ed7b2e1f,0x3381c26f51da002f,0x38791b95798e3b82,0xf185dbf3c99c2eb7,0xfc4998cf985e4ce4,0x6271185e4b8c2f3d,0x82c7f8c2f2b77c2e,0xb6fe35bcf6461796,0x3c6c7963c6178c2f,0x182fe78c17db9dd1,0x6f84dea3b4eeb67e,0xb45f575afed3f1d6,0xafb4e7771fed75a7,0xed38678d79dd68fd,0x6b3fce3d5c4f5715,0xf23ceef3c5658bf0,0x7583f594f2b9f09c,0x67eef563f5c5c138,0xcfafee55be27fba2,0xbf03937a8e35d8ac,0xdf7683897da9c457,0x8ddd7bb115e3775e,0x5b86372dc78e376b,0x8597e258564fc8ca,0xc7f19ec78e258961,0x62f91d73071ae3ac,0x60f307ebac3f156d,0x747d7919e7bebabf,0xf1ae3638abfe3ae5,0x7d3cf68a7c0e349,0xbd4768b0a72d4f5f,0x1de7839633d4e0b5,0x388eb776a72eee56,0xb07c7629d58affdd,0xbcf5c5fb53adcd7b,0x4c781c09b4984b85,0xddb19e376d5847bb,0xb77711c6edf64717,0x706e53c0ef8baefd,0x9af5dc03bda89fc0,0xe04de24e11e2af7d,0xd98eed077663c683,0xcc790bb7e719bb1d,0x5df8063ce42e25c8,0x8f19b8283ab9f118,0x5c4b9638d62363c8,0x5c4b63ede5dd7198,0xf2c71ae363c6c793,0x1f4f263edd12f81c,0x26f51dab756feec5,0x5afbb31dda0e25f6,0xa71338dca795798e,0x5b98e02c712e4646,0x7b19b82838cf12e3,0x1388d8e358963070,0x8ddd7263ba3f156d,0x78cc78d8f1b1e58f,0x3da23f0384de28ed]:=by decide +kernel
theorem a11:Q 176 [0x2,0x6e0077fb80ee9199,0x9d9877001c1c0180,0x343f3bad1f4c3e84,0xfc55fc49fcccfc4e,0x267c10e6dee19b21,0xc1c61b8008c00dd5,0x862756075aa3f25f,0xf1a7f341f123f23b,0x31f12be05fe30ddb,0x19ff8cf7c876c875,0xe36e30bc6dc6378,0xc4f18de30dc0118d,0xc62bf1d646b3fd50,0xf99df92ef8d2f890,0xf91d97f893f02bec,0x3d9cf99bf867b35f,0x333fddee3fd98fb2,0xff19ec3e07b0f723,0xec3da7313f35fa72,0xf7f81e6bcf57e07e,0x9ca1f13c9824e739,0x589d590753b9d778,0x8eb776a7eeee57a,0x7aced4f5b4ecbeb4,0x5c311fed1718e6b9,0x96fade2ea3a5bffd,0xe131e9fb7df2632b,0xf0ca7d5c714b0ca3,0x582a5ca87152e321,0xf28c67c8709264fe,0x59be4b3e3a3e61fe,0x33fe47fc6af888ff,0x52cc97ca21882ab,0x11d6a5a9618bf88d,0xb5570bc5b5ac44eb,0x5823597ea7fc95fc,0x73fcc8fc66fc8df8,0xd1fec46f94b190f8,0xa5af1c43156c5570,0xbc8eb141c2ab1196,0xc57c8eb2383aac9,0xf53be63fe4abe39b,0xe613e467c67ff622,0xfc15ce29dc0cc77c,0x2d652c08c4e06d80,0xeb12d6b1ad563fa9,0xbfed29f8e5f983f8,0xccf866f8ef637e63,0x3e1b6c7fb8677067,0x706770cae0cee62f,0xf18dc62be1189d18,0x4ff70c4e1b6189c1,0x89c189c309c309da,0x78189d62fa99f4a3,0xe847cc17c657c45f,0xcc4fc77887f009dd,0xd700db035847586b,0x189c1ad55b5c213,0x8309c189dd7527fd,0xa0ff1c9f311f303f,0x115f1de217cc3fc4,0x1f77f5c4eb7138cf,0x5ba9c57b0df35ec2,0xfc76c27d6fdadd83,0xff6b781bfdddc305,0xf077b5d6ea7ed4e3,0x3f1def3bbd39af1,0xdf170ef538ef59eb,0x745da93fc0ed74be,0xc7dbbfe2f1a59b8,0x2cdca189ca8394b2,0x84bffd6452c5f7e5,0x914b2980f95ef922,0xf8e3f894ff111fcc,0x3ff97af896236236,0x7b9b3dd3712c2bff,0xcd8873629b8810f2,0x2367baf9f00ae03d,0x25fbe577e90fd03f,0x8e2ff1ca6f887f83,0xefcdd7df8770b877,0xbaf9f1589fae27a,0xc09da784e33c2769,0xe13fdd5cfa8df483,0xe817cd794bf2f7f8,0x1e1efcd7af3f5baf,0x5f2b13d6276389d8,0xfb7afee023b1d6fd,0xa9c8ea72b69d79f8,0x1dea7ad4e077acfe,0xc6bdc6fd6a731da7,0xeda763acf8bab7f6,0xf7e8ffd01f84c127]:=by decide +kernel
theorem a12:Q 192 [0x2ce791e,0xd733cdccfa75382e,0xb2d8e599d4e5a2f2,0xb19e20f0bca75641,0xc538c7703eebd8fe,0x7ae2ed4f3e070982,0x4e900393b865cbdc,0x8c4e8cb92c0c276,0x8fe032e4b0189c32,0xc309cb7831387586,0xdb1d73fa77f433e3,0xbfe2dbe26be16be3,0xbdb1f873d627adae,0xa7ad8e9baefd3808,0xec773f6a723ddcad,0xa768be077a9eb69d,0x9780ef53d71718e6,0xb9b0fb1fcea3a75f,0xe1ea3e8f2d7e1e9f,0xd1f46710763cdc2e,0x53fce338cf35e3b0,0xbf617ecb785fcfda,0x9c343f03bde75381,0xdfa75ba9fbd38c7d,0x3b1d6785c53da9cf,0xc0ed74be5a7dbbfe,0x2f1a02d5907db96d,0x70594e23addda9fc,0xe56d07c7629eb1da,0x9fce77a72daeb7f3,0xd71726f31e070262,0xcfc979312ed7012e,0x21c4009721ca10e2,0x4b88767fe288643e,0x535ff2e5f359f1dd,0xf2cdef933f1c7e2c,0x7c15f8976b84b843,0x95c7012e10e500c9,0x700cf7c0335df2d7,0x1f9abf938f8edf93,0x1f1c3f07053e1000,0xcb12c0465c89c4b0,0x313892c4b0184f25,0x884f0bc0cb1acaa7,0xc2e9bfc767c6efc3,0x77c2bfc77b5bf1ac,0xf82dabfb9eb33c1f,0xb29dae16538475b8,0xbbba9c23b3bf1da9,0xcb5391c31ffeeeea,0x73b539717ed4eb76,0xabeb87f2e63c0e63,0xe8798f05e4b7ed78,0xabf717e43f40169b,0xa9dd3700f19c160a,0x201e33828125c2b8,0x5c031df15cd4fcb7,0xfcce9b7c75fcdcf9,0x67f0dbf9b8a9f055,0x67755677030b5ad6,0xb5ad611b6a5ad6a5,0x862701b6b5889d6b,0x113ad62275ac1add,0xf54ffda6bf1d5f35,0x1f1b7f0d9f1de29f,0xc1759de6e7713962,0xb10704ed3c004eb6,0xfd52ff9d34f8e9fb,0x4ff69beb3c6bff9c,0x52f833f6276389c2,0xe670bedc4f0bc761,0x6e5385fce7bc1df0,0x3c2dd4fda9c18df8,0xef53c5dc6ff6a718,0xfa7ef4e1729d6cfe,0x5e6781c36be597c1,0x2743b723de4f7c3b,0x6f3d87cc4e187087,0xdf9b0eb233ff10e,0xc3e6c384398cf97d,0xf999a5f96bf933f9,0xadf2b7e257f57673,0xe277c0ff9bccd8ee,0x6c3ba87721c6c570,0xb90e2b8cf7c0019d,0xc19dd4ee06693fc7,0x5abe997d0bf8d5f8,0x94f99bf89c0efb60,0xd1fc2e0de30e1733,0x86c2e1bc077345f7,0x1feb4fd31fa15f15,0x9f19ecd7c4df81bf]:=by decide +kernel
theorem a13:R 208 6 (p [0x970,0x6f1612e0de672c6d,0xe7b62cd995fa6e5d,0xbfb7503e6d7e707c,0xb9fb81f1cfe2f7c1,0x7f80449725896023,0x1722712c4ed70313,0x892c4b01d725884e,0xda7c313832c6b2eb,0xf0ba7ff1e3f171f0,0xe5f0bbf1ded9fcdb,0x8167386716f05b5f,0xf39c2e6dc5bc5d5d,0xa5f833b6ea7dbb2f,0x39cc9fc2ea72e2ec,0x7d78f85f6f578b8,0x5d4e17f3cafcbcaf,0x3caf843e6ffc179,0x3bf09e2e7dbcfedf,0x4058cf539cef3a0e,0x6bfce023adddbcf0,0x7cbbb958cf1d8a7,0x5676a7f39de9cb6b,0xadfce53d97d71769,0x8f038131a0b14e5d,0x62741cb6b96f05b5,0xdfacb5b966753977,0x70d27c0ef14e0779,0xaf2cd720e53b5d6e,0x6beb35e4de9f7e97,0x84de4e7f17ba5f25,0xe6bf4004b8112ebb,0xc09761c97113804b,0xb0e109761c082974,0xf9b2f93df8f0f965,0xbfdce4dfc5bf82df])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d2 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13)))))
end Cp10u3d2
namespace Cp10u3d1
def R:=l0 B p10u3d1 p10u3d2 214 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p10u3d1 i n:=d4 Cp10u3d2.safe ok
theorem a0:Q 0 [0xa7b0be60,0xfc607feef3c67aff,0xebefaf7e1ef51f03,0xd4788be9d6df2c7e,0x40f52fd33f43fcf1,0xf2bfc91f0e7f27fa,0xf3e18f813e01bdae,0xdb5c6ed86eac23a9,0xdbbb841fd88e8bb9,0xbe37538378b81dfa,0x723e9c6e8b8b5f88,0xec3d31f437ceff19,0x7e5dfeb795bec3c7,0x1f0bfc07f2ebe56d,0x761fabeb19eac67c,0x1c4fdd7f70b9f91e,0xee23ae3fd91fb5bf,0xc476bd6a70b6f83b,0xe2e3be2f5e9c5afc,0x7794e3bd67d6a4fa,0x5fe85f9dbe327cb4,0xf8abf1bfc4dfd1e1,0x6fadd67f2b13d627,0x6389fb53cdd65f01,0x1d8eb7ed4e475395,0xb4eb1f81dea7ad4e,0x77acfed4f5c5f4e,0xcbd8ed3a87e94fa0,0xbe73f8c7fd1e47f8,0x6bf053edbd61f2bf,0xe15b5eb19ec713b1,0xeb023b0f23ddfb23,0xf608ed3ecfad4ec7,0x81e077b5ebd380ef,0x69d41f49fd03f397,0xc62fe8f237caef86,0x9f6de13fb37edd5b,0xf66fdbb2f53ab3f0,0xbd57f61eaafb83ea,0x9fa43f78fd51f6dd,0x4ea7fc8f707d4dfd,0xbcafcdfb77d7ca79,0x1ea5f8f3c17ea765,0xe61e527fcea3fa9d,0x45f50fd41f747d3f,0xf53a7bfcbd3bf61e,0xfef9fbe0709bd476,0xc83ecbd39f4dfe23,0xfd5e9afc83f0afc1,0x7eb1f15fa67f63ea,0xdfb1f21f9f9f4c7e,0xdf4bfd2df4afd29,0xf49fd25f48fd21f8,0xb7d9709bd471bb7c,0xde47fdb721e8efa3,0x7e8cf917f95f05fa,0x9d97edf37edec791,0x5f21e89fccf8b7c8,0x7bf3f33d11fdbe6f,0x10f6cfd0ff063f37,0xedd97e4f437c85f9,0x8f427c87a0fe82fa,0x7e63d01f21efcf9,0x8fcdf33cfff3f7f2,0xf48fd0f297c178c7,0xe13c21f71f20fb2f,0x3efcf9f3dfcf5fab,0x7cf3f857e0bf58f8,0xafcf1fb1f56fd8f9,0xfcfcf9dff06f9db,0xe75f9d3e73f9cbe7,0x1fc57f21f9c3e03e,0x1ff13ce1e13c0737,0xff7379bbe6df9b3e,0x6bf9abe34fe29f85,0x7cd1f33fd16f99bf,0x9be29fcdf22f997e,0x327e75f8de63f98b,0xf14fe17f27fcebf6,0xff943e2793049c61,0xf8a7307cd797fec3,0xf4fe735fe72f7d4e,0x5df82e7c8796ff93,0xc5af90f31e59f8b1,0xf21f1bd4f1beb795,0xfea7f3a9fcf1bd4f,0x1bd87c8bf5bcadff,0x3cebe2afcd1e54fa,0x9dc9f797ca7f61fe,0x3c9bca5fa5e1307f,0xc978a3f32f287c9f,0xf7f7c9df26fc99f5,0x8f7e7e2bf25fec79,0x2be49fb93e48fb2f,0x7f7c11fe46f917f1,0xbc89f917c02f0983,0xbe4bc9887f61fa71,0xbf23c83fd3903ee,0x8f8fffa3c7df707c,0x7bf64f1e7c77f91e,0xfcfe4fa3fdb7e4f6,0xdf9bf278ebeadedb,0xe45f93fc73f61ecb,0xdb7d6f6df22fb0f6,0x5f22fd1bedbdc9f6,0x1e38f86ffd1f1beb,0x78dbe1afc34f867f,0x6de32fa8e31ff0f0,0x9a4e187ccbc5ff17,0x7dfdf16fc59f15fc,0x157c53f147ec7e6f,0x13fce4fbfbee4fce,0xbecbe8dff1e26fc6,0xf12fc49f11fc04f0,0x9893845ff3843f35,0xe20f87ffcbdfdf35,0xe1eff2f82fcd7877,0xe31e1cf86ff33e0f,0xf6de1af98fb1f33c,0x33f31f63db7f9db7,0x863fe76defeff9e3,0x7b6f8dfe78dedbc2,0xffe5fe3f4785bef2,0xfc6ff3857e0a7c13,0xf825f6de11fb421f,0x380ff83be9381bf,0x32f067c17f057c13,0xf82fc11f58f03fc0,0xdf837dfff02fec7b,0x93f1be19f027c8df,0xe3c07f8de02f807e,0xfb5c781c12f127]:=by decide +kernel
theorem a1:R 16 9 (p [0xd5f8b7a5,0xdae2df8729e2de67,0x6a7c0b784b8378b0,0x97657c1bcce2de4b,0xe1d85f0b06f2d75f,0x59fd5ff34fe56fc8,0xffedcddf30fca3f2,0x1fc61f117c1bf12e,0x1ae376ca7ac11d77,0x23aefb3fb6fb2382,0xee37fbab06eafb8b,0x8de2e53d653f4ee6,0xfab53ab3e3efc6df,0x90f307cd2fc8f17f,0xc43f067cd73b8d70,0xcf6e2e776b8d7867,0x84b8d76ceee38ad9,0x3f6eb13d6183f004,0xe33c27347f0bd57f,0x477cf9f1b3e2ffc8,0x5f177cd782fe01bc,0xd9ef6bd73701bc6e,0xc3c5f0ed0fb1f0e0,0xdfee1b94f1ba9c3a,0xf171bb5eb838c753,0xb1f4e557d1bf3dfc,0x6bfb0f287e47907e,0xc3d9ff107c15f1ba,0x9df76feea765efba,0x2efb89d9df3b8cf0,0x1bdb3bb67bdae270,0x1e01b89c378dbeec,0xf8009ccdfb83ea9,0xfa33e7af8d5f13ff,0xa7207c3ff04fcb53,0x867b4e19ed386789,0xe2e19e2c71e6e03c,0xcea735e2b33d6672,0xeee17ff004ff709c,0xccfbc7ea8fa2fe79,0xf8d3f13be3ff8b7e,0x6bc3df012e6ba2f0,0xdd58475dfb6fb238,0x2ee375f7d586e11f,0xb8b8de2e53d7a711,0xd4e9cf915f1a3e2e,0x7c87b2fe3cf8abe1,0xcf81fe475ddae32b,0xe12ec9f86f1b9759,0x1e2e4753f71723dd,0xfb647c8f7708ebb9,0x7f6107af7e11fb0,0xb8f88ea7fa6fe63f,0xc89f8cff21e5bf8e,0xfe29f86fe06f833f,0x6276389c2e670ba9,0xccec6f8ec5b94e0e,0xf81e16ea7ed4e0b7,0xf8ef53f6c5ff9d89,0xf18ea7ed67a9be9a,0xfccf447c66f96be4,0xbf851f06bedbd87f])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d1 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (s a0) (s a1))
end Cp10u3d1
namespace Cp10u3d0
def R:=l0 B p10u3d0 p10u3d1 25 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p10u3d0 i n:=d4 Cp10u3d1.safe ok
theorem a0:R 0 1 (p [0x18f9978bf,0xc5be2bf14fa47c4f,0xeb1e25f11fa4fd0b,0xe21fb1e4ff8de9ff,0xff91bfc7877e378,0x6fc33e17f0af84fc,0x23e0ffb5f837c17e,0x9f03f817c07e01f])=true:=by decide +kernel
theorem safe:∀ i t,p10u3d0 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp10u3d0
theorem close10u3:¬c2 full b4 (b7.s0 10 3):=Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d9
def R:=l0 B p11u2d9 (fun _=>none) 0 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p11u2d9 i n:=d4 jb ok
theorem a0:R 0 3 0=true:=by decide +kernel
theorem safe:∀ i t,p11u2d9 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp11u2d9
namespace Cp11u2d8
def R:=l0 B p11u2d8 p11u2d9 3 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p11u2d8 i n:=d4 Cp11u2d9.safe ok
theorem a0:Q 0 [0x5f01f80,0x7c0be027c02f807e,0x1f01f80fc03e01f]:=by decide +kernel
theorem a1:R 16 1 0=true:=by decide +kernel
theorem safe:∀ i t,p11u2d8 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (s a0) (s a1))
end Cp11u2d8
namespace Cp11u2d7
def R:=l0 B p11u2d7 p11u2d8 17 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p11u2d7 i n:=d4 Cp11u2d8.safe ok
theorem a0:Q 0 [0x4f81fc03e05,0xf00fc01f04fbf208,0xffede87ff6f41ffc]:=by decide +kernel
theorem a1:Q 16 [0x7df9ce5984f503,0x827c0dfd037c0fe0,0xbf102fbbfc07fa07,0xd03807c0bfd177f8,0x213c03f00f8409f9]:=by decide +kernel
theorem a2:Q 32 [0xbf815fcc3bf09f,0xb60710af867c23e4,0xc42fe0703ff42be0,0x76f5309fb07c06f8,0x47c1fe0663bf03b0,0x7f305f8077f9b07c]:=by decide +kernel
theorem a3:Q 48 [0x4f,0x1be1df105f86fc2,0x7827c1df0ef81fc3,0x7e05f01f807c1bf6,0x69190efc477e19f9]:=by decide +kernel
theorem a4:Q 64 [0x1,0x9843f2fff10fa437,0xff0809e19f0bf83f,0xe15f6c23e01fe1ff]:=by decide +kernel
theorem a5:R 80 10 0x4887db919087dffe=true:=by decide +kernel
theorem safe:∀ i t,p11u2d7 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5))))
end Cp11u2d7
namespace Cp11u2d6
def R:=l0 B p11u2d6 p11u2d7 90 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p11u2d6 i n:=d4 Cp11u2d7.safe ok
theorem a0:Q 0 [0xff28,0x7d037c27017c0df0,0x3e804fa601f81f53,0x4817e339e1e5409f,0x127449ccae01fc80,0xfe017f32b803b302,0xbe6007c03f007c0e,0xa4b949756ca27424,0x9756ca4e92525d4f,0x72848661497293a9]:=by decide +kernel
theorem a1:Q 16 [0x13f1,0x9827e8796811f2b8,0x23e00ff43a23e438,0x1bfa13a23e02fd0e,0x88f90e04fe880fe0,0x5f447c01f800f80,0xfe3702fe5b01fd9c,0xb303fc01e43301fc,0x87d027c279660733]:=by decide +kernel
theorem a2:Q 32 [0x292e673a04,0x92e673a091910013,0x801fe9cf0ecd2ce4,0x6583f27412217325,0x7424173144e92097,0xce4a25c87c38ab3c,0x394cecc24973395d,0x57c492ead949d0,0x9cc587095124b953,0xa9102be024ce0372,0x41b815f4809f811f]:=by decide +kernel
theorem a3:Q 48 [0x597c,0xae038015d65f59ce,0x4ae067266fa40033]:=by decide +kernel
theorem a4:Q 64 [0x77c0837e914a7c07,0x3067d29f02b82414,0x2ead8a0121009dce,0x2b812200005fc4e0,0x3fccc17f017f21e7,0x5990e96607007f33]:=by decide +kernel
theorem a5:Q 80 [0x77f2330,0x3839f9006ff981c2,0x70d7da4c1afc827,0x85be09ff40e4c2bf,0x384bed26a3a0708,0xff498867e07087da,0x4d433f07fc0e0c7d,0xa15fae83be0705ff,0xa0b7c15f8a207053,0xe20df8d0429f4a8e,0x63294f884f1337c0,0xe067f49827f025f9,0x1037e0097e411f83,0xbe2043f98907fc49]:=by decide +kernel
theorem a6:Q 96 [0x16fecc3,0x3f167c0dfd147c98,0xafe2af86629f81da,0x5713fc2621f8a3e1,0x3fc31f02bb3025f9,0x5d257041f0bfc199,0x6fe216fb03e05fe8,0x9be4cb7fcc2bfcb8,0x13fa25f939607c67,0x30bc86be20a7c909,0xe24e893e1ef89b31,0x1ff43bf1312dfc07,0xf117f44f32dfd405,0xf10ff439f279703a,0x7403f107c37f2666,0xfe5c3ff007f4987f,0xe94fe721ef95c37f]:=by decide +kernel
theorem a7:Q 112 [0x71f0dfe19,0x6fcb7f067d42401,0x388be26f81c9d03f,0xc6df1afc988bf234,0xfe8d7f2021c01d0e,0xa04e089127c0e2b8,0xe8cbe34f89a8e8cf,0xe07d26079cc65f03,0xa1d98c7e23f81c2c,0xf922bf8bbe30fe89,0xc8abe2ff81da4c5d,0xf03a1f453f09c5bf]:=by decide +kernel
theorem a8:Q 128 [0xdf,0xe435f1ffc7ff09ea,0x19f81c77f68fbe98,0x3ef863e3af8f7e10,0xbfc73f0b7dcff1c7,0xda074c2bf038dfed,0x1efd30b9fe06429f,0x1e7c79f509e1c7c2,0x7f5097c6ff48e611,0xf8843e3bfa477f07,0xfc3af8dfe0ef873f]:=by decide +kernel
theorem a9:Q 144 [0x21,0xc85f503a1c53f2be,0x82baa7e0fbe147c4,0x1f903e027f815ccd,0xf0389be5754fcae3,0xdf84bf973fd81f2b,0x87ff1e7c27893e11,0xfc117ccdf2b887ea,0x9f841f12dfc3ffcc,0x3df0efcaf995c39f]:=by decide +kernel
theorem a10:Q 160 [0x8ff909e46f95c8,0xdf103917ed2645fc,0x827c886df1aff31a,0x7c7319fc465f9187,0xc89fcc5ff21fd22e,0xf885fcd0e07167c5,0x7f1217c44f907e4c,0x455f21fc0ed207d3]:=by decide +kernel
theorem a11:Q 176 [0x14ddf2b897f257c,0x48f91fe4bf92fe23,0x7c8bf257c95f09e4,0x9f89bbe09f927e9b,0x4ddf2bc91fe45f84,0xf65c91f047d36923,0xe92ba81c8ff237cd]:=by decide +kernel
theorem a12:Q 192 [0x1be8c90e08017300,0x914975cd2ba00af,0xa4533281228099f4,0x81982a4b247f853e,0x10059237c1bfd511,0x21700009d0961d22,0x45f8925ca1756c5,0x492ead82744e69,0xb8424a17282493f]:=by decide +kernel
theorem a13:Q 208 [0xe8716ff2c9f94,0x3ecc451f93ff9b27,0xe51f93be664df864,0x52df0899f9647c0f,0xa50f93be4c6df331,0x43b5be4ff93bfa1b,0xe1c66043b5be4df9,0xf04fa806e1bd642,0xe0004e174e722687,0xc640e09d24ce0929,0x91f51687c499f307,0xe6b7da28a813a09d]:=by decide +kernel
theorem a14:Q 224 [0x33087c53fce,0x610015ca7f125b7f,0x2dfc19f03a1c0e3a,0x52f81d3681f6f7a6,0xd297e6f7e615cb7f]:=by decide +kernel
theorem a15:Q 240 [0x245,0x40e29ff52715db7f,0x2ba5b7f153f25bf8,0x4fe54fc825fcc23f]:=by decide +kernel
theorem a16:Q 256 [0x3311fcae2,0x2fa1c1efe61df95f,0xfab2fa69395fe56f,0x802b82b7f343957e,0x574388a9f2afe8ed]:=by decide +kernel
theorem a17:Q 272 [0x9,0xd3f98cff20cbe66,0xfc99bf231f861f0b,0xff984e2ef8cdf0b7,0xe58fce82fe58fa69,0x3c81ccd21b893e57]:=by decide +kernel
theorem a18:Q 288 [0x146401bac80,0x1385cb1f2bfcadf,0x12864abf0abf4381,0x2a7ca22a7e453f8a,0x5b90dbe35f957e87]:=by decide +kernel
theorem a19:R 304 13 (p [0x14cc,0x285c14b3f28fc54c,0xca1f9d9167e4ff8b,0x3f277d9937e50bab,0x65048ae87254a7f9])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d6 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19))))))
end Cp11u2d6
namespace Cp11u2d5
def R:=l0 B p11u2d5 p11u2d6 317 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p11u2d5 i n:=d4 Cp11u2d6.safe ok
theorem a0:Q 0 [0x12c544027c08728c,0xb40438101fe5a04f,0xf6f50ca03f95c180,0xe000184a202f8879,0x2c166325e6017d42,0xa008701504010ea8,0x7073017c873324ce,0x1f86464b54803f0,0x3f0cc2b80039b83,0x4c0624ba92ea4b81,0x401f96820de0ae15,0x15003e66a198a184,0x803e67a21734ae89]:=by decide +kernel
theorem a1:Q 16 [0x1497525,0xca4ba860503fe752,0x83784d84d854540,0x7f99a83302fcb371,0x4324078a07f867a2,0x1734ae82497525d4,0x9750c0a06fcb4458,0xb8e2482a037f3280,0xbf198533d240df19,0xe88ce574124b9497,0x50db02817f2a100b,0xf0a1c8a80f54b94e,0xe0db063b80e6e298,0x1cdc1b61a6181048,0x4b84843b9c20cc52,0x5c302887198a67a2,0x402b824b022f310e,0x12a125700641995d,0x5995c7b780be01f8,0xaef700ae05900d40,0x300673b200db0003]:=by decide +kernel
theorem a2:Q 32 [0x392,0xbb30d9843e2baa1c,0x2ff943883ffa1af8,0x305bea1af81c1dfd,0x1031f057e181c1bf,0xd14d587961e433f1,0x9cf0f2a18f893983,0x3fa2905ff30c2bf9,0x2b860af85fe0b7f3,0x2b803b3057cc0a7c,0x13f057e0a7c11f43,0xe613f84be6e407cd,0xb7b8aecd423f9ce4,0xcf99ec8008fd9ec,0x82fe087c0fa1837f,0xb215c15f01ff03c8,0xe57cdb339cf641d,0xfd919a60cc903869,0x66989191002b8120,0xdf882419fcc4cf44,0x11f01c407cd29e8a,0x53240f6498cc4840,0xe203800bf815f027,0xe57047c0301c0003]:=by decide +kernel
theorem a3:Q 48 [0x43004d,0xf13a0e6245448292,0xe2b85097e33d0cca,0x184897e67a21734a,0xe890a1705908fea0,0x66908be2849f0cc4,0x8608fe43ea422fe6,0x4389087e1ff9983,0xa2087e8790f7da04,0x1f0efc08620f873e,0x7fe10ecc3df6c86,0x1efae873e03a1c0f,0x3a4f41df839f0603,0x80c070000617fe61,0x9f84ff221c2ff499,0x95c25f0dfc01e466,0xbfc43847fa18fb3]:=by decide +kernel
theorem a4:Q 64 [0x4f7106f094,0x25f8cd40cd21cdf6,0x4033600003d0cd3b,0x2019b00007a667b8,0x83789b136a2a19a8,0x81fea0006fb34ec8,0x66c0001e8310e00,0x91240a4b9734b85c,0xc17348ea74902bfa,0x86a3a1442e695d04,0xa5c28abe9714fd73,0xd27db51d038512ff,0x391d141ef833e2ba,0x9be08fecf433149,0x70a28fb666ba022f,0x8cf40cd40ae6a13f,0xf315066041bc21b0,0xa8a84ff19a819a8a,0x8018800300c88712,0xa40e0406f043a5d,0x440677906f019dc1,0x9dc185c06592dbdd,0x27b866909be33133]:=by decide +kernel
theorem a5:Q 80 [0xa4ba92e18517fc,0x9d0925d4970c28bb,0xe33a2497525d4975,0xc0a27fcb4150bfe,0x41bc061566a1994,0x97292ea18051514e,0x812205ff0b9cb351,0xd195d090542ef810,0x6f018559a83325d4,0x97292ea1802e7a00,0x3300bbe56d9ae8cf,0x403350afe2a05bce,0x4cc2a00cd42a000b,0x7e00180b6f7190a8,0xa855f0cd43300de1,0xe977b8a7ea206f2,0x1def20df226dee6d,0x2ea2170572c106f1,0x90a8a8e93e02cfe6,0xa198043a5db51019,0xb03836c18d80c6c1,0xea4b05428f8a820d,0xe030ae6150093ecc]:=by decide +kernel
theorem a6:Q 96 [0xc3,0xe330c7e30fa867b6,0xf95c0301c0366057,0x3360000e6e1257,0x196c406604d9204,0x9cca10a870adf6f2,0x8650ea2b87992322,0xb7e0184b0e0df,0xd39e1c874b319c1f,0xc9cc59f9d1221443,0xc82bfa8cae812205,0xce415fd465742497,0xa4b97301455f968,0x4394029fa5c4508,0x7c38a83314970b98,0x1455f96804394029,0xfa5c4a087c38a833]:=by decide +kernel
theorem a7:Q 112 [0x43800,0x18dbe2cf598e79d,0xf8d7e6634f95f3bf,0x619fc10e39884,0x38cbe119fc21d773,0xd5197cae0c070000,0x6292e14d802e833,0x1430910000005708,0x70120439dc00db00,0xc128d5c461f51928,0xa5f31403f15c52e0,0xae3309338c3e0cb3,0x4960031f92203e69]:=by decide +kernel
theorem a8:Q 128 [0xa00571f7,0xc7bf0f6df077e34f,0xeb6ede92b863ffa8,0xfbe2b80e002ba8ae,0x3dfe65027c30f3e5,0x70000db1dfc75f07,0x9ea473f15c00190e,0x77021c9700019dc0,0xc21f432b86240087,0x7bb61a1c321d471f,0x10e5d6637f95c180,0xe000184396410e66]:=by decide +kernel
theorem a9:Q 144 [0x722ff32,0xba7485f07ff0301c,0x7a034c0191be10,0xe22fd487f6af6f06,0x439753cc6bfd113e,0x872ee608700315c0,0x34395c876643fc8a,0x1c443fe81207c21c,0xbb9ec90f21842f8b,0x39101fb7b3d0ccc1,0x8e7e994ae207c060,0x5ff320fc15c180e0,0x438ae00af83207c4,0x3a8cbe04ff5479fd]:=by decide +kernel
theorem a10:Q 160 [0x57661877fcd,0xa9b3edea3afa1cba,0x9e7a23fd9ee641fb,0x633fe813fa1c41f8,0x1c07f11be44f8ae2,0x47c07021c74318ff,0x4ae1ff84be36fe91,0xfe21cbb98874b810,0xe4b8871ede030f90,0xef743880be21d441,0xf843ae8611f90ea5,0x7207c190e5d4c21f,0xd20fd990e5d060ff,0xea80fe2b8301c018,0xae0180fe21ca2b90,0xece757b7843aee7a,0x282b8800db00003d]:=by decide +kernel
theorem a11:Q 176 [0x250,0x4ce48c8ebe50c809,0x40c8efe15190e60e,0xbf20a85478e3239f,0x804b004382273102,0x1c0a820021c121d2,0x10ea21d5ee5010e2,0x2840a921d210e050,0x21d50e20a043aa1c,0x4008754388a2087c,0xc57b7843aee63a28]:=by decide +kernel
theorem a12:Q 192 [0x9,0x710e10561c0000c1,0x2c48871438a412c0,0x438a089cc13b7840,0x708728ca8424fc46,0xf849f887922ff429,0x9c00870421d243f8,0x570390be12c010e0,0x89cc107e103dca12,0x8b9e542ff04b0a82,0x7c2038439465730,0x4ede087065b95f83,0xff8603800c91cafc,0x7df0410ea08f3f2a]:=by decide +kernel
theorem a13:Q 208 [0x152b200,0x600cd3b2037b800,0xf403348001b40c0,0x4386fce564873de4,0x7be60870d7f9e824,0xf99892ea4ba92e01,0x44bf968097020970,0x5c282e70099c925d,0x497525c0a12ff39d,0x488000030961510,0x47fc826708728cae,0x60207150891f9508,0x72837f111ff989cc,0x21c410e05404ede0,0x80e10e5196810e04,0xa24a1c12c0438a08,0x9cc421c50251250e]:=by decide +kernel
theorem a14:Q 224 [0x2b821c120,0xa3a1443a8ca1f431,0xe5dcf4150e15b28,0x875f28ca1d9cb390,0x12be000f448625a,0x15dee015d3900fe,0x700fe5721c070ca,0xe1a43043b4336cdb,0x7b8aecc57933d332,0x43257c2440015c02,0x1f0edae6036c19b0,0x38306c18d8301e1e,0x81e407bb3010eb21,0xb7b80aeabe7a0280,0xe292e063a51d143e,0x8292e15c0a3a287d]:=by decide +kernel
theorem a15:Q 240 [0x660af20002df8,0x3207c21cbb9e814,0x74290e3aa3287d06,0x207c481f08756e64,0x8f9b66dbdc57662b,0xce72cf4167d9821f,0x59920015ccd3b201,0x9b066c000f412fec,0xc900c078025fc01b,0x4366dbdd99b15d98,0xaf9ce6a13fc22ff3,0xd0cf730525ca6c28,0x4ff19e8662861227,0xf8cf442e695d0270,0xf25713a488015c09,0x61e73c3cb72a913f,0xd9ca9243fe89669d,0x900cd80003d03263,0x31349cc2070217c9]:=by decide +kernel
theorem a16:Q 256 [0x55975080cd4330b,0x99e826fc46706e67,0x1908704b97133ea0,0x7f931a5267c7751d,0xd4770170b9c8cdd4,0x15c2e298570bb30b,0x8770059821612025,0xc4825c17044b85ce,0x70e133a42580087,0x53982584388021c,0x108791cc27b8892d,0x46709ee496908791,0xcf0e0ccf7090e331,0x5c519d9a41003738,0x4bf8003684b00438,0x29cc4043aa1d4244,0x257c00300525c1,0x85d330512e205d33]:=by decide +kernel
theorem a17:Q 272 [0x934f,0xcae7733338ee02e6,0x1f973f9c953f9cb3,0x15c2e5709e15c07e,0x617330b9a3f25731,0xfc40bfe983e2667f,0xc9999bf265fb30bc,0xb32b82bed2b97fe0,0x4d262f94fe64f813,0xfd1331fcc5fcefe4,0xc3f023fa5ef93307,0xf32ffc5ef8ae0603,0x8001a600f32efc0e,0x68985dfc973ed03e,0x930b7f0b5f15157e,0x640ed9297da1316,0xbe12b967e56fe947,0xe07693485c14963e,0x257f850fc81c684c,0x56f852afc32b9dfa,0x8953ed13fe2071b2,0x53fe77e15da193be,0xd0c0e13494be51f9,0x43e57ce43927fc39,0x3389df0069cdc1cd,0xc34c0e6e0dce0e6e,0x1026fc001964e966,0xe2cdd431642933f2]:=by decide +kernel
theorem a18:Q 288 [0x213f241fca,0x3f407c559a0be14e,0x650f9281f8890b40,0x7e4a970fff14aeff,0x50c93fe667efddfe,0x13be006d80802768,0xfbf903b42666fc9a,0xfe2dff304ffa7cf8,0x9c99be323276f892,0x7bf82e4b73097cf5,0xf3cfc0986c17e739,0x65e7303c80e0cf73,0xd9334c078f866fe6,0x572d7cd5fc17c23f,0x689e632579347cb3,0xf1dfe10fe898ae9c,0xe73339dbe75f866d,0x3a7c0ed02666f895,0xccff2c7cdff39fc1,0xff6899cbe71f806e,0xf827387c0e340999,0x7e6ff8ddf2bfc027,0x77c0ed0cdbf026f,0x357caf257495cc7f,0x2b7c66d06fc0ed2b,0x9b3e1309afea3267,0x1357d44bbf5157e1,0x59cb8d3f9067da13]:=by decide +kernel
theorem a19:Q 304 [0x127,0xfbbfcc3f2b96525f,0x307c347fd23f9330,0x3e6572ffc90fc811,0xffce40e5ef84bbf0,0x3a3be69323be4973,0xe8dfaa27e5bf90bf,0x681c996be88f81d0,0x9f349a8967fa0741,0xfda4c4b1f467c0e8,0x2f9a4d519f2bfd03,0xf03b517f51d11f52,0xb7f501f03b515f4c,0x227e223ea2afc40e,0x43fc4fff1a4c21fe,0x29512b864bbbfc32,0x54f90df5a4fca7f0,0x38fdf69310bf2509,0xf11ffe9cca5f124b]:=by decide +kernel
theorem a20:Q 320 [0x10ea3f81d0e270,0xf87a9ff81a95e7df,0xae8cf9bfea2f86b,0xed4f7c9943f283e0,0xddf04e9ff81c6869,0xdf84d2bf4f7c34ef,0xd17f506df80315c0,0xcb26fe0d9862ba53,0xe8afa86cf8057273,0xef8513f35fd35f0c,0xfda9cf932bcfbe2b,0xa23e6afe5c31f6a6,0xfe4d33794d7c6439,0xba51df121fe4e669,0xfa67e3299f83cc31,0x1bf437c2b84f15db,0xae58ae68f8ea63e,0x497c4ccff2b8a5fe,0xd48fc4ccdf19f7c2,0xff25bfa265732fe7,0xdf50b7c95fea43e4,0xf2e07327e463fae8,0x57e4a7d1ff26349f,0x98bf9749fc29f693]:=by decide +kernel
theorem a21:Q 336 [0x15d61,0xf157ff55bf039aae,0xfe6570cadfc80001,0xa60f3567c0e68995,0x9f955fda07d26484,0xfbf0032696fa73e,0x73e7c184f7fd0df,0xcaafaa7e4d2df954,0x7f4f5f54fe408700,0xe1e7e8750394c7c0,0xe277f80cedf1d537,0xca8f89a89d7faa7f,0x81da4c0f25743a9b,0xe074389d3e0aea97,0xf81c4e7f145f072f,0xca87ea3f94bfd139,0x38fd41f527c0e693]:=by decide +kernel
theorem a22:Q 352 [0xbdfacbe,0x9031563f587c0ebc,0xfaebed4f579f92bf,0xebbfaebeaef84317,0x5f56fc559f03ae7e,0x6935cfd2abfae3e2,0x5b7c4e87feb7fa64,0x9f3cb807100d6dfc,0xc2b0fab3f975afc3,0xdfd4dab5fc873766,0x195c3cc57597e55f,0xf2afe0ae13c0015d,0x67f5a7f43bf4c939,0x5d67f0acbfa1cfac,0x7e9b4358fc570000,0x6b0f81caefe927]:=by decide +kernel
theorem a23:Q 368 [0x85c,0x64ce3210e0940e62,0x7d587f2635497158,0x9f6620b9a4660910,0x6f136320a987f19a,0x8331430961fd992d,0xb3257402597240cc,0x199e921748642671,0x40e5cc2f889be4c6,0x8c2f847791dc05c3,0x9848ae1705703b85,0xc532f250660c0cc2,0xe0c1b99c870572e6,0xfd44bf263460fca,0x3b8cd30b85ce5982,0xb85c0ae0b877607c,0xb7f80adbebff887e,0x607c9e97ff0e579f,0x5cfd6bf5f7d7df03,0x15d77f5c7c22b84f,0xae58015f2e5a7c0,0xacff975efc41f13d]:=by decide +kernel
theorem a24:Q 384 [0x1992cd2980cc,0x285cb985d98a970b,0x9c894091599f547e,0xb9b2feda8a85c64f,0xcac7fe72c5f8acdc,0xa5afcd3f15185f66,0x97330633657d4001,0x5c043850e2b0f957,0xe503993f5647c98d,0x64fca438b9c8859,0x57fca9f0a860054c,0x8f839abbe52f8a8c,0xab3045702a005728,0x69191f28a4b25956,0xfc9ffd5112133801,0x281cc7fab1be4c69,0x42e18ff508b9c881,0x201531be335066a1,0x89637d9926704e84,0x842e15054567c640,0xf2c5fb498d961c96,0x2fd9865655221733,0x55fc12000185c0f4]:=by decide +kernel
theorem a25:Q 400 [0x3300,0x26fc00f41533be2a,0x2de7219830019a9,0x9bf15041bc5bce59,0x854024f83348737d,0x500cd8006006690e,0x6fb2019b00007a0c,0x27710db136a099a9,0x89f19a899f066566,0x4b34b620333393a5,0xcc965c17391284b3,0x126727406f210e04,0x687cccfa8abe4c68,0xdc67481b99e4599,0x9d999d2670bd47e2,0xbf8a7e4c68438168,0xfcb93fab2fed27c9,0x89380d0f9593f851,0x548aea7419ff2740,0x3733c80de425a8fc,0xcefa8a3e4c688919,0xd20dcce3223333a4,0xce17a8fd9bf03931,0xa142e66173356601,0x20b8a175cd4574a9,0x705ce54915d95109]:=by decide +kernel
theorem a26:Q 416 [0xa4ba92ea4ba860,0x561fe75215647e2a,0x20660c03301b99e5,0xe096a3f5c8fd45f,0xf2634b37166ea185,0x48a2a2242ac87c54,0x40cc1806603733ca,0x1c12d47eb90fa8bb,0xe4c694ee29dd4305,0x66140cca0b81982e,0x7df86d8185c1b,0x6182ea7bf864ce19,0xc8a9a3f6bfc1969f,0xdb22cfb5bed5f84c,0x20b8496001385d2d,0x16fc0e776a7c260a,0x8b43ea100cd46617,0x33d01564fea100d3,0xfb351985ccf42175,0x430bb30a267fd424,0xab2ea200ea660c1,0xa5f66501999c000f,0x1f061706170cd597,0x510075330666697c]:=by decide +kernel
theorem a27:Q 432 [0x87c3a,0xe677000c776a7c00,0x33ba7316cfe32079,0x14e6d3fc8c9dd3a4,0x9dd20ab2ea101983,0xcc2e67a119c1565,0xd420660c661733d0,0x45d032c145acfa9a,0x3f1d9fc5b1f60fe3,0x33f262896445687c,0x49d268e4e9456443,0x43ea2af74e84e859,0xb943509642b33e4c,0xdc286a2591599f90,0x591597f4b63e0a18,0xcaf95c0b21593f9,0x5e7d0ff1001591f9,0x5d7cfffd525b4830,0x9cd8bf5cfc925cb3,0x72cdd431642b13f2]:=by decide +kernel
theorem a28:Q 448 [0x39bdf067df,0x383fa0724f3ff81f,0x6f7893b83eddfa6f,0x795c1ef3e001933e,0xf93a33fb7fe99275,0x1d40f3d99ffdbdf,0xd197d324e15c301c,0xe7df1039bbf,0xd24eddfe60ae0f79,0xf00039b8619a4a06,0x60c336c19e940cd3,0xb80030b80c01dd9,0xeb3ed7f81f5b9f36,0xbe4caaf857143e67,0xedbfb6bfad6f90ef,0x710ef7057043e67e,0xd9fa1fcff21dabf5]:=by decide +kernel
theorem a29:Q 464 [0x16af9773db57cae,0xd985706cd970a,0xe900ae98ae393e4e,0x8e3ee6f936a80e5d,0x661cb8fee5fe8dfe,0x4da15c301c0001b9,0x3e20738bfa9b5c7f,0xccaed387e181c127,0x717f30571c3f0039,0xb83390798ae48007,0x37000cc1e6057000,0x7370181cdff850e5]:=by decide +kernel
theorem a30:Q 480 [0x3df,0xe0ae0001edf7afc3,0x4ba7f9cbd3ef3fbc,0xbf995de3fbdeecfb,0xabf21b77ee2fdef2,0xbbe52f99bc7e4bc3,0xe0651f8eff8ae199,0x2cca1f015c3057bd,0xf98571ddf0f3032b,0x86edf9d9f9cc2000,0xaeebf86cc18ae3ab,0xf20e439b848401d3,0xf747cae0019dc31c,0xff15c1ef3e009df0,0x3bdf98ae00798576,0x72000dce06600003]:=by decide +kernel
theorem a31:Q 496 [0x16be0778,0xff5476c967fa0778,0x7f536c963e0777ff,0x5476c81db7bd368e,0xbbbe07d4da7e7c73,0x509c2e013b4edf86,0x76893bf3ea07a39,0xd9f36475d7f03ea6,0xd1039d5fd4db2073,0xdfefbfd1da19f7f1,0x5c0003bcfdf5f3a7,0xef8fd1daf9f9d1f1,0xcfe8ed7c7c570677,0x1cffe53f81ce7f,0xea6d0d306f7fe7a9]:=by decide +kernel
theorem a32:Q 512 [0x2b8607d002b8705f,0x805700033300039d,0x827c0e4da07d81fc,0x9b609f2ee7b03f8a,0xe000313dbe3bfc0b,0xf476af3f13d7e3af,0xea6d1f5fcf641c03,0xe2fff9e9f80fe8ed,0x9f7cb7f3cffa074d,0xb00f8bfbe797f536,0xbffefefe61e9fbf9]:=by decide +kernel
theorem a33:Q 528 [0x85ff30570c,0x33017fe02b9f5fcf,0x41c23f21a13fcb95,0xd0ef9f80768b4f81,0xaf80ae170aed0ff,0xe1c1be4c49e15f84,0xfe8fa3efa6d9cbe8,0xf7e4db08f879f83f,0xe8ed41fe570000cc,0xc06002b87a985700,0x3edfa1be3ed0ca,0xe1c1be4c17e00057]:=by decide +kernel
theorem a34:Q 544 [0x453e0,0xd1f48df8afd36c53,0xecc5f9f89fc45fea,0x693a27f5cb80ea19,0xf6f01d0e5079ec8e,0xc4be07d4dabdbc07,0x21cba9e635fe93a4,0x4fc47e4da18cc000,0xd30333cba4cd222e,0x5e8e21ff49c9a3fb,0x10fc33e4db267fc3,0xffb0bf936a4cdf20,0xfe1dfd26d13a40fc,0x37e4daa03b7be4c6,0x4f8ce19f0315cc1f]:=by decide +kernel
theorem a35:Q 560 [0x121b633006,0xd80078f860661ac4,0x3e03a1ca1dfe0d27,0x6fec73f1ef936c9d,0x7fb1df81f53681d4,0xaf1cf80e4397533a,0x7e37fd87fc074381,0xcfe6672fc63f1afe,0x936e671fc67e07d5,0x1db18f80e4397419,0xc3f17fe82b80001a,0x2dfd01fc9b433303,0x9983d93301cbacc1,0x850b9982ecd30b85,0x1dc030b8196a0077]:=by decide +kernel
theorem a36:Q 576 [0x1590740f,0x23fea6d1912647f0,0x312dc83e0e03fd43,0xc3be03b7fe1f3e66,0x7bf891f917e43fa3,0xb61dfce3dfd90fd3,0x3d7c3457f11f8574,0x3c0be01f40f25943,0xadfe79f80ae403e9,0xd23fe41f26d0fffe,0x7a47fe3fbecf5987,0xa3311ff82b8fdfa5,0x407330d407286cc3]:=by decide +kernel
theorem a37:Q 592 [0xcfffdbc0e9f,0x8a800c8a9d1f00a8,0x5cff5bde3f7c40ad,0xa15d73004381504,0x21c2502a08288031,0xe065829b0a200ae,0x5815e5530af2ad94,0xcc28965665330a09,0x650873302571452e,0x400572c29b1402b,0x96057954c2bcab65,0xcc0548714072eb3d]:=by decide +kernel
theorem a38:Q 608 [0x67ffede191,0x51e38cbe3e003dfe,0x2a0019ffc54f5f81,0x4800960c8a9edf15,0x19ede2f5f9249be0,0x3cbe19126fc97e03,0xd3e2a320542f3fab,0x83e15217e325fbcb,0xf20048fe0a404f1f,0xc8944b427c04a277,0x2a787c141fd402a,0x77fe425173a0bea0,0x1ddf0924fc95c20,0x1dbf0032d24f9d9f]:=by decide +kernel
theorem a39:Q 624 [0x4a,0x7e020df00c594fd0,0x5f82a413e1519151,0xcc0181fe4542010e,0x17513b8006770067,0x700c094323219817,0xd0e20403ea2d1937,0xda328f8938947e4f,0xf0c89478e3301fa1,0xd00f8ec97e93fc93,0x82502fef94190250,0x7ffc15190bfbe957,0xe7c0e927da9385b0,0x151e3865f7f02a3e,0xbe0a8054190cbe7e]:=by decide +kernel
theorem a40:Q 640 [0x2819,0x76f0144afe457f14,0xf8e927e95fd349e4,0xf13f806054443e0,0x80e10ea32a98f887,0xfc04a080e10ea32a,0x97f8032877c12864,0x96f9408a03286fc1,0x50e0ae29b1402b93,0x8a357019867c192,0x4be5006617f0451a,0xb8c923f01941dbc0,0x542bf2afee57e4d2,0x74abe427e0a8108f,0x8148100ae06560ff]:=by decide +kernel
theorem a41:Q 656 [0x215d406,0x521f852a9f82bc9f,0xf20f90e14072eb30,0x3501cbacc15c065d,0xbc050228d5c0663d,0xf064a8f9402513b8,0x15477e054ff90258,0x87108728a82250e0,0x961511cf8203843a,0x8c94dfd004381500,0x331af8251ab8c94b,0xf28054633f504a2e,0x7527ccc21ca2a04a,0x1250e231f0407087,0x50945cf251ff421c,0x2502a0540516f814]:=by decide +kernel
theorem a42:Q 672 [0x879ce7,0x3038cc18330b8308,0x2400270ba5a4af81,0xcef2cf893860ae0d,0xf7f68015c0e40ae1,0xef70570438643de,0xf0870b9de59f6602,0x1d640015c300ae1c,0x8057bde575cc33b8,0x36c067b8570cd80,0x6770018e70666766,0x9851dc000c2e2ab8,0x7700717d454e2fe6,0xba4cdcb371642b07,0xe13372cdc509307f,0x98908a251f0c8641,0xf02a1ca02d8944b0,0x5ee32a48be36155f]:=by decide +kernel
theorem a43:Q 688 [0x295,0xd9a5ff080b2efa1d,0x44a2b8165465df0a,0xe001cdc0ef7e639a,0x4cc2e00003d06872,0xba9981c876695cde,0xff96fd415c996fc1,0x5c00db007a01a60c,0x70302b8003000ae,0x1befed0066072057]:=by decide +kernel
theorem a44:Q 704 [0x943bf3e07d9,0x87d324e87281e8fb,0x2ffa6d103a5dfd4d,0xa7bff30acc54caf5,0xfea8b39543b30166,0x7f43a88015e5fd51,0x943b3997c663f001,0x5ddfd5133987c575,0x6600edf8003d0609,0x87c25ff15d9fd549,0x4665728330acc526,0x575ff54466b87660,0xaeafea8b3285733,0xb80000ef7965ff9]:=by decide +kernel
theorem a45:Q 720 [0x12e10ed94,0xee4b80cee033b819,0xdc19dc0625c77660,0xb810ef7285c2b85c,0xae170cd2cc19b00,0x3d0604385c87c3,0xae677033b833b806,0x770677033b831dc3,0x32f39ab2f3981c08,0x9ff3061985ccf418,0x5662a65897f54466,0xb876650aecd42e00,0xf0e0c532f250cc,0x180cc2e67a4d7e51,0xdd4770170b9cb305,0x70b82b85d985c3b8,0x37338c88704b974d,0x7ea27f931aa03a83,0xcc1881d33fea6d91,0x3a65f9a7e8ed054,0x380fef94650e2e60,0x7121db0003f7e875]:=by decide +kernel
theorem a46:Q 736 [0x10e17513b80,0x6770067700c2015,0xc100575cc200ae00,0x373867700030802b,0x8032c0cee0006584,0x15c0033b8001960,0x2c8ffaa2cd70fa0,0x570e69fd43cb5fe0,0x74e7f37fd1db22f8,0x57943ce3f37feb5b,0xe10ef7057026df21,0xeb5f1abf0870b843,0x85d733b80063bb53,0xe001a80ea0d98350,0x1c1a7b98195e734e,0x6070cf469fc330b8,0x66acba8419831985,0xc033000c2e1a5f03]:=by decide +kernel
theorem a47:Q 752 [0x14c7fa2a2,0x58530fc93eb22b2f,0xf8025df0a4021c2e,0xa27700cee033b819,0xdc0cee019dc021d2,0xea27700cee033b81,0x9dc0cee031dc14d0,0x50aeb981415c50ae,0xacc40870e606acc8,0x7150402b8438a015,0xc0a5bf512d40402b,0x82b984015e6e0062,0x6c000c29b10e57b8,0x19dc015c010eb9,0x80063bcb3e000677]:=by decide +kernel
theorem a48:Q 768 [0x5ee0254efe0c,0xcdfedaf89b010e17,0x519d7c087916dee3,0x6970aef702b84ee1,0x4ebe015c0cacdbed,0x9f80b609036c024b,0x11dc36c030505701,0x4b5064a660a2e420,0xb570033b800ceea2,0x43820ae9094cc02,0x1c006e70cee00cee,0x30043b613b80677,0x497033b800c0974,0x96084b8048b1dc01,0x8405700cb019dc00,0xc021c2ea277000c,0xee00cee06266e59b,0xa862c859afe42770,0x128f1c3334fa1c01,0x33f864004cbe2a32]:=by decide +kernel
theorem a49:R 784 5 (p [0x4502a0,0x15c00549cfc2a6,0xe7c0b6cc553cf82a,0x5702d90e240ca,0x1ca2872e89e7c52c,0x15c04efe9c7d5b7f])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d5 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))))) (A (A (A (A (s a25) (A (s a26) (s a27))) (A (s a28) (A (s a29) (s a30)))) (A (A (s a31) (A (s a32) (s a33))) (A (s a34) (A (s a35) (s a36))))) (A (A (A (s a37) (A (s a38) (s a39))) (A (s a40) (A (s a41) (s a42)))) (A (A (s a43) (A (s a44) (s a45))) (A (A (s a46) (s a47)) (A (s a48) (s a49)))))))
end Cp11u2d5
namespace Cp11u2d4
def R:=l0 B p11u2d4 p11u2d5 789 10
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p11u2d4 i n:=d4 Cp11u2d5.safe ok
theorem a0:Q 0 [0x3,0x39d90118dd180e02,0x1f08cb023d8c19cf,0x716cf761c1719d43,0x3821d8705d23384f,0x712087023f221999,0xe763062b86097c57,0xdb07a1e6575cf73,0x8d8e206fc07f809f,0xd001f800ae671823,0xf90e3043fb2673b2,0xdb0603800185c3,0x9d7c01ff0e57f190,0xc84b0a8d601bf128,0x65aa02580ef86439,0x19096258033e08cb,0x18380f35881e42e2,0x71d03847d71d047,0xb181bf52b9dc1e86,0x19f4603808eb08c,0x4e02300bf8080e05,0x7c3204fc642a2a35,0x80ff1464b0a8b319,0x2d73282f705b0870,0x23ea2118dc8eb08c,0xce463790388de6b4,0x63711e80e03fcae0,0x7a1a301d180e08c6,0xe475a3ac08d8e46c,0x708c01be00bf9660,0x24ce027e432325b3,0x27404f80f7300046,0x2746c74698003f81,0x1eb34830011e800f,0xe011f5d1a61b4469,0xb33dc0837887499c,0x407124017c001f85,0x99406633a8b51605,0x8c9d116002f8a3a2,0x1443c8007d465744,0x881c00fc0c872200,0x7e7466e2071038b6,0x2078db8c0f2d881c,0x46c7234c74475ce8,0xd72c7469c7b3b2c7]:=by decide +kernel
theorem a1:Q 16 [0xb082c012e0812,0xe0b828106633b6e3,0x39ee2d9eec382e33,0xa8670438919c27b8,0x9043c8833d02d89b,0xb6030a805415c02,0x6dee0030dc40e011,0x960ddb00dc74376c,0x3ac36c0eb4e805a,0x2f138e2e5b1622c0,0xa0858a03ab57014b,0x8f05f02bec62b86d,0xa9b0c570db03d2b3,0x57cf4057338eb90,0xe30cc2bc80deea03,0x80034c1e8019b7b8,0x37b90e030de30380,0x46d8376c0370f437,0x6c0c4e031383d161,0xc029f101c4381258,0x8bcc2a10058482d,0x3bc05aae2e42e2c4,0x16ab80b6a03a0e99,0xec9ee10e66f7101c,0x6624ae01033d0499,0x85e4ce3333a4ae09,0x7d985e4b1999cccc,0xf39d7f3902ff980d,0xf92bbde5ee0af57c,0xc1733566195c304b,0xf22331cafe057c05,0xf8aef7015cced80e,0x15c04381e4ce331,0x9d26d985e4b03303,0xc81db9027f9cb667,0x903815c2ed81d4bc,0xc1750be7a0009fc9,0x2b99bdccc57240c8,0x83305901185c4070,0x47e00011ea31ba3]:=by decide +kernel
theorem a2:Q 32 [0x1bf818c39d19b,0xc81af825a3ad184f,0x2271ac46c794c751,0xd6c7063e8d8f3a35,0xa3ae34e3d019f816,0x391d515eb596b2d6,0x8c6e8d58aac18f88,0xf55b11f5c535d475,0x8ea89e34e306705f,0xe152ea0b83381406,0x71416f8121738741,0x9ea8b28b16348e88,0xb0a20015f800602d,0xf0057e510c755b15,0xb5ad5b46da3565ac,0x46c714d7458e8cc7,0xd56c8f546f1a71e8,0xa805ee12c43822c,0xae1505425b3d0330,0x5c0a8ce016384b91,0x904595c182a0cf59,0xe8cc02f709621c2a,0x116570540025899,0xc21d4096da2f12cd,0x887c3a84b1c3843c,0x8a99c5eed9ee0ae2,0x7b8487190a804595,0xc2a6600096267087,0x510b825b68bc4b36,0x21d425881c21e45b,0x4b881e42e20752c4,0xed9ee057d009ee0,0x2f7101c4385422ca,0xe054cf41981c027b,0x80bdc40710e1508b,0x2ba85425808581c0,0x5848169de02d5717,0x2171620b55c05b50,0x1d33d33d009ee02f,0x7101c4385422caea,0x15096013dc05ee20,0x38870a804595c2a0]:=by decide +kernel
theorem a3:Q 48 [0xc863060e3eba1b,0x7c074381c34fce93,0xd06ff036f8067f11,0x80e2301d217101c1,0x1c1c02383c61aff3,0x2b9dc1c60d3e0c0c,0xff180e8c07118de3,0x1c11a68f411a602,0x34d1ea3ccf766197,0xc31f80f203e6dbdd,0x9b63766a187d20af,0xe665709be9d9066e,0x7061f67b2157c17f,0xc0e212ff630b3fb2,0x1998ae14fc0bbe07,0x901caeccdb32b849,0xf546ce73d90b7fb2,0x19a60cdce4b71898,0xd3124644006d808f,0xe000cb939c0b3f23,0x1c8ab602bfce639c,0xe7a3209fe03880f9,0xa7308bf229e8a530,0x253064c0632d9210,0x6038043f00c2af82,0x9f95c28f8613fc02,0xf82301c46370047,0x5c607cc26f84bf09,0x3e1c61847f2be71e,0x6117cafa1843f041,0xf8c0f1b71f5c078d,0xb8c0f1b7181d1b1e,0x34e3d47d746c78cc,0x74e3d46c78f6363c,0x7b1b1c4f7020de16,0xc6e191b880e2481f,0xf8107be9cd419833,0xf2e1d45816327454,0x57807fea66a3a214,0x43c80efd46574244,0xe07be0630e441df,0xce8cdc60e20716c4,0xf1b7181e58edfdc,0x40e2363ca63a8d8e,0x8eb9d1ae34e3d9d9,0x31c18f88b1162a58,0x433a852073e037f0,0xe6a2a067e66a2c05,0x8d23a22c073eacd4,0x7421c01afa8cae89]:=by decide +kernel
theorem a4:Q 64 [0x2b7c,0x318abf190ce858e2,0xa123e2a3d70257ce,0x5985419820716c45,0x4fb629fc40e5714b,0xed8a3f16e5b103ce,0x81c089ff2be72224,0xfc4cf88ff9d16384,0x1afc26fc883df91d,0x40f81f7c0f3e2be,0xa41bf840e16c3187,0x2194d4740a8a8407,0x47f034c00c02a,0x11be2a05b080e114,0x3e181e40b1cae150,0x77f0aec70af58ce,0xa8d61e8163840e18,0xc3483df8ceb30b81,0x3fe1519d502de72c,0xc2a0330af98e71b1,0xf7308c3746038277,0xc0137e0023d025fd,0x1ea363a366c766d8,0x8620e5367a6633b2,0xc070001a619b1c,0x207031b39d673704,0x4cf8ae32c719d502,0xdb397ba80ecd40ef,0xc54033d0835f5c3a,0x81c287bfcc4bfc8e,0x84afa81c24fc48f8,0x8ff0237d7363c884,0x5fe842fa81d40ea9,0x7503e6f7903941a7,0xc22f8a6ba07ffcf4,0x1d7f34f3d5369191,0x17e327712a075910,0x89f2ba4518000571,0xfe75d535d5d4dcc,0x79d1d4ddd75eb85c,0xe44217ca07281c18,0x1c181c021f839b83,0x9b836c001bc41f84,0x3a5c1801bc0e8db4,0x6d88db06d9ce3583,0x76c0706ed80e2138,0xcb903840fa4ae00,0xfff9eccde40f2078,0xdb8c0f1b72078db9,0x3a36388d8f1a73b,0x1a71e91ec6c78f63,0x63ad60fbe01efca2,0x18eab6b5ad6adad6,0xadad71b7181c11b1,0xc535d163a3d51b88,0x5d1ea8de34e3d03c,0xf8baa17077f58c31,0x75f155ad6b58469,0xae88d8e8eb8d38f4,0x756b46c74637073f,0x10f9871f0d7fa3a]:=by decide +kernel
theorem a5:Q 80 [0x590525c28bdf6f3,0x57fa83cd74cdb33,0xd1982e1519c08b9a,0x85df8445f83662a0,0x667b8106f0b63714,0x85c4071242efc044,0xf87304b50cc670a4,0x5401185c407043f8,0x11e88ce22c459,0x7010f22010f2052,0x70c885f10009700,0xce00097006709702,0x87738419812e0ce,0x56d710701b94f41c,0xc713dc407041bc2,0xd8dc642a0a85bf81,0x9190c99a8ccb066a,0x16be2a20382e7c0b,0x79c812348d633aa3,0x5e61501981635102,0xdfc16beacd474549,0x7501c2e725128e8a,0xbde574243dc021d2,0xea200379b3dcd8d6,0x7131c46c7906f11,0xb1cdd68eb119605b,0x13616c21b8437501,0xc540a858f812b8a8,0xd5d400016f85750a,0xff150407059f8430,0x3c82570a802bd633,0xaa3580ae058e16c3,0x18675985c1515003,0x36a0380dce0007a0,0x2bf675aaae16b2b9,0xcb1b31d66d8163e0,0xaff5057d91497501,0xcade65cd7467acc2,0xe198037810e97060,0x3788db475b633c8d,0xb01bb606ed80e358,0x376c1b60eb032e4b]:=by decide +kernel
theorem a6:Q 96 [0x4385c52e,0xf718bea201bc53f8,0x4385c52ea210ef79,0xb896f7dbc8b67b8,0x15cb92c2e0bfc4f7,0x2dbdc642589430f,0xc08a9fcc25a8ccb3,0x30021d2ef7183ea2,0x1bc53f821d410ef,0x7912defb791367b9,0xb4b80e0572e4b13d,0xc08378c84b128eb7,0xf02297d98cdf096a,0x332ccc00874b8dd4,0x40378a3f00230dc0,0xe8c376b88c371185,0xc0747aa5c961485f,0xf84f7020de4690b8,0x80e2a0b9f099825a,0x83319c290bdf09ee,0x41bc8d217101c54,0x22cfc9cc12d40665,0xb3263af640463723,0xb880e0277c04658,0x47a8f6319ccc9d9,0x118dc8c2e203826,0xfc04658047a8f631,0x9c4f713dc41bc5b1,0xb8c8dd45404cf8ab,0x35107fea0039f664,0xec808c6e4617101c,0x12fe0232c011ea3d,0x46370087908b010f,0x20a412bf994580ea,0x4b8525cb9a5c0173,0x27405cd23a2893f9,0xd24b065f8327d635,0x1d516511605ce412,0x3ea32ba125a5dae5,0x18fe9718be1461fa,0x5c60fae7adfc6ea3,0xa0702e723aa5816f,0xe2c7c47fa8a88a0e,0x3e15fc57419e8515,0x25c05ff9443c945a,0xf8356d9a8e8cae89]:=by decide +kernel
theorem a7:Q 112 [0x146,0xef95c03cc1b7e047,0x5a301c2313a36380,0xd9f02363a31570ae,0x7288629ab6b5ad6e,0x3aaee3aaf1b6ab80,0x367e34d46e307469,0xab6469a8dc538c03,0xf99a40c1180e8c07,0x463701b3e0046988,0xd311f5e4f7087337,0xb880ecfae203b302,0x4ae002067a4e8b4e,0xf016ab8b91afe2c4,0x2c240b55c1203a0,0xcf41628117a02c23,0x1637059ce2e66e2d,0x6b022c6e08b1b897,0x3a266e1981c357d9,0x9189c466792c118d,0xe303c81d8e0747a4,0x6679039199e3d8cc,0x7016140a5c16069f,0xa814b9ce2e42e39d,0x7d40966702905438,0x69f9497292e52db,0xcafe141438287022,0xc401d4642a0862a3,0x58868fc864ce2a32,0x1501c01a7eb19441,0x50ea370a57037ea1,0x543aa1d75b062347,0xc308c37461ba3038,0x8c0e004614865f8a,0x8110f9a42e12c22b,0x7d22b98258a80cf4,0x4670a864f8a805bc,0xe4258456f83cc258,0xa8ccb067a0a85400,0x8cb055f80cff4658,0x8cb11e8106f0b6f,0x71485c2589218fe0,0x454fa7304b50cc67]:=by decide +kernel
theorem a8:Q 128 [0xa4b8525,0xca4b880eadd6001d,0xfe0297a06667d516,0xa2c0b193a22c2880,0x3b7c0000186c180,0x4380e075f8019614,0xe1dfe051dbe218e,0x875fad6b5ab6b5ab,0x6b5c6dad65acb591,0xa6ba5ad1b1c7546e,0x2c747aa3714e3d16,0x1c101c1cf0e48dc9,0xe609624a4e8093,0x280d5a0a00196020,0x1d3e087ac004637,0x1980d180e03a7c2,0x31b91d6234c08fae,0x4627047a06708483,0x3edc0e7f1090ce20,0x71fc9667092c52ec,0xc06f82f9bdccf3bc,0x946ae08e7f1411b,0xfea2928d5d2080ea,0x380bf15c52e2407,0x158c486701e43093,0x38e5f50c9632cc24,0x6af88b00e7f18c08,0xea0380546ae2377,0xd464546aea009f15,0xc6ae12c40d44ee05,0x4006038001d60c39,0x7d4ae4759181c046,0xd8023139180e0e3f,0x387c37fe5985d20,0x80e0499c6ef8659a,0x4b04f1dfcc38e739,0x8e40dbf002303cba,0xf30701c047d747d7]:=by decide +kernel
theorem a9:Q 144 [0x32657,0x6864c0195da8e730,0xb897f92df2b8301c,0x301c03afc0010fc3,0x12bf8c94f87a1822,0x3e011b1c047a8d30,0x11927f125f0e3247,0xe060f1f047a8c070,0x4637000107c47b1d,0x6487c8ffc623be19,0x1bfcafe467e3117f,0xe3ae322be03c6dc,0x6078db8c0f1b7181,0xe3d03801b7f1e833,0xf801f3e8f438c89f,0xe607a1a3638234c2,0x23e046c7047a8fae,0x23d21db010e4ba3,0x25d181c01d3e4607,0x46d8236c1190ed8,0x21fe4392e8d5a35,0x68c0e0460708db08,0xc071190df2b842fc,0x191d646c70234c08,0xd3008f50ed8876c8,0x76c21c84fa8718dc,0x4627231ba31bc6dc,0x6378eb46d8460723,0xd01c83fa95cee00c,0x20bf180e8c07011d,0x6469a3d46991b1c0,0x8c81f8798068c074,0x6038231b91d611a6,0x47588d323eb808f6,0x3203e570068c0746,0x383ffc08c2e8d8e,0x234c08d3236391e8,0x8c7efe6576c03efc,0x307cf80231b91a68,0xf518dc469808d8e8,0xdb187bf810e1e7eb,0xa1cc7547afc8603c,0x7c4603a301e49710,0x1c02383804707463,0xcfd4ae770060f1f8,0xc0746038231b8469,0xa3d0469811b1c23d]:=by decide +kernel
theorem a10:Q 160 [0x165f,0x43a88663a39a8ea,0xc658ff2bf80e43a8,0x47b19743cc7421ce,0xe021eb501d180e11,0x80e8c072325d192e,0x8d8e23cafe1a96,0x1f0e451d68eb0046,0x39192e203800238,0x3e95ff06577e3d8d,0x63257e227e437cba,0x9e7a56fcacf957f5,0xf980e155f153f1,0x51f4386faa29ff57,0x28fe517c9ef939f2,0x6be8c79fa8effcd4,0x83f880dfe881fe62,0x377f4ae1afc26f90,0x1f1fbe01ffa0729f,0xe33dcc93f8537c0e,0x872e91ec6184bfd0,0x6497d414bf03e603,0x88715c36c2b9dc0a,0xe9e95f4cf4cc15d3,0x127c015f438ca4f,0xb6ab86a63a8314f4,0x3d0ca3f857060380,0x6980060386dac75,0x7030ae9e81ca2fa8,0x2b92ff06038036c0,0x34c047f001ea91df,0x1c50fd0e58d7630,0xcaf1ec7a43ac6507,0xd21c64ffc570393d,0xf5cdce133f2b92df,0x8df86038301c06d,0x806983d00d3003d5,0xcafe0384efd0e58d,0x7630cae3efe3d8f4,0x8750064e7d748cf8,0xe872ea79e871937,0xf6e630ba30e36383,0xd0f44d7c3099f8ae,0xc070603800d300d,0x300d44322fe03a93,0x1f0e8c61c6578f63]:=by decide +kernel
theorem a11:Q 176 [0x80e17ff05,0xf7c5efc52670c805,0x46b099c919227e15,0x151d915074025e7e,0x439191e3811a7d70,0x447c47a1181c740e,0x47a47a90b843b646,0x876c01b6030bb,0xf825880e101c21c6,0xe2a05ce043d62087,0x44e60baf805b438,0x542a121be9506541,0xd2d60a2d5d2d6286,0xa8751b82d62962a4,0x2fc57514f4a25e8a,0xe070e20384070871,0xba80704b021c4087,0x482943a83a000871,0xb821cb9fa80a8009,0xee0877ba8821c08d,0xc10e5b7ca3582a00,0x26c64f7513629b82,0x670872e3ea2e793d,0xc6dee9b89b05700f,0x86e326e46dd7026,0x7043969f51036c0c,0xb00cce0db0185780,0x10e10871ba5421cb,0x7fa8a4016e454421,0xd188790872cfea2a,0x1d2b62dbe5ad4b5f,0x8bdc56c57b82d3e4,0x3b65ac10e427ca21,0xc60ea2a1bc4b0508,0x51488a28d46e58c4,0x813f05ee0b610e59,0xfd44231b91d611b1,0xc8c6f35a31b88d07]:=by decide +kernel
theorem a12:Q 192 [0x145829,0x6014982ba1da0a28,0x7501c25fea21418f,0xf115da3180e4b7c0,0x96031be439621c50,0x8728a822730637c1,0x1603840708700e02,0x58438821c1139839,0xd7c1cafe32190960,0x257e099c9151d950,0x60e22c0920b47430,0x70a8d6025e7e4644,0xa7c546536a804b09,0x60c95e5464049fc2,0x58627c183ca351ae,0x546b080e10ea32a1,0x57c0962584324be3,0x23212c62fc203e4a,0xf235791ab89622bc,0x793b881e5b16c74,0xf23233371d053f0,0xf40c4f880e101e4,0x32371504b0a8248f,0xd47af8ca8e892a14,0x7c3a04cafe0961ce,0xbe19239040708751,0x95019191904b0487,0xc1303f2322a3b2a1,0x2c4b12c5b94b8b72,0x1716e4b16c08c1fc,0x8c8c1c2c3e47fc64,0x646464678ef8e86f,0xf1914ea63108efc8,0xa407672038c987f6,0xe4651e628e464318,0x38312e45b1071985,0xf1915307f18811bf,0x60380062c3c8822,0xff22901c28c8c81f,0xfcc51cc648081c4c,0xfc87232058e2071,0x15f0047d71d90b88,0x1e42e2071d03823d]:=by decide +kernel
theorem a13:Q 208 [0x16,0x9de05957172d8b10,0x16ab811758589ab8,0x8b4b9667fd408bd3,0x3d11b8973a000b71,0xc582e02dc7021612,0x1624b1169733d11b,0x8cf3a0002ae00781,0x53708e7094c754e7,0x74e70535d1d5638,0x19ff09705c401e,0x4b82e109730e07,0x389708e70489603b,0xe06439191e389625,0x89630701e6b103c8,0x5c40e3ad8293e008,0xfae3a08f403be26c,0x38bfc21c32d84284,0x6704a3fca826c33b,0xe08af21c32d85425,0x8194c2a145f0ac87,0x409615066fc199f1,0x1c203a1c3237082,0x87e2854744ae60e8,0x52c506214580e08c,0x6e0283e231608f44,0x5808f40e657f30d3,0xa63fc0c2f9180e23,0x1b827fe047a11a60,0x475832fe10e2a195,0xf15323e4f7da011f,0x15ce2f1c872b65ad,0x6b5ad6b5ac46e536,0x26fe08e0e475896,0x23e0c9f8bc7140,0x743814ceacc0647c,0xa4d7c743b2506521,0xd2323fa133f031be,0xc4f880e101d0e19,0x1b854258542131f2,0x854744ae610012e6,0x1c1ce025d1789704,0x9705c212e11ce09]:=by decide +kernel
theorem a14:Q 224 [0xd7f84b04ce870c9,0xa9f0a84b0a80955f,0x2854744ae61d0096,0x872c25808773a82,0x2c07080e10e00ea0,0x89cc08d2fcef1c5f,0xe19df087327ea12c,0x4b099c54fc43b9d4,0x50e971c3c99c73af,0xc8e1e46791c7e287,0x7b8a8a40bf86bfc0,0xb66afc643212c2a0,0x56fc13392151d95c,0xc18bf040e15012b3,0xea3dfc65474203c8,0x646e25092a197c3a,0x8c5f81c077c22bc,0x65fe478f2203c4b1,0x2c2cbe55fc646425,0x89adf01e52e20790,0xb881e4b1d03c8c8c,0x8e1f1d0e7e18fc64,0x53a357e10e2abea9,0xd0b310ef700054fc,0x21cf7925c87038e5,0x7f21f0e21c0e0dff,0x21deeadc8dc54057,0xc353e04b05b43854,0x150951f566a0ca83,0xa0bdc5b0b610e047,0xd44231b91d6475a3,0x33918de40e23790b,0xa31b84683812c2a0,0xc6f834fe20384074,0x38646e1058fd42a1,0x51d12b9a87434be0,0xc5f880e101d0e197,0xb8414ff2854744a3,0x5892a187c3a10382,0x58545478e1a3f062,0x7c407080e870c8dc,0x20a6fa89412d4740,0xca6a17fc183a2d3b,0xc0b2ae2e5b16202d,0x57020b13570a5db7,0x501d067a160700b1,0x3588b4b968bc5a77,0x80b55c5c85c5882d,0x57022db5022f4cf4,0x5b12e74343e0c5f8,0x80e101d0e197b841,0x4bf512825a8e8a8a,0x8d6065350bbe8c1d]:=by decide +kernel
theorem a15:Q 240 [0xf70b870,0x8729b5acd9ee6cf7,0x367ba86e08d8e46c,0x70231ba3d0025c66,0x97198971915057,0x6f97b8b50bb3052,0x5ca03a80e18005d0,0x2bd1f4b5aaae0ae,0x728831d66d816400,0x60333dc05ee1361,0x91b84a902570150c,0xf4cf40e7144873ce,0xf39c2ab804b39d57,0x39c42e20711cea03,0xa0cf4016120b4ef0,0x16ab8b90b8b105aa,0xe02da80e83a67a2d,0x3bc05aae2e46e2c4,0x5828902d57094ba8,0xe833d009708728b,0x71857a92e01d3e8c,0x4b837a30dc463746,0x870ce901bc6619,0xccd2338905c52e0a,0xe02e016c18407501,0xc541505750015f44,0x57150cd45400cda8,0xe00034c3a5ad557,0x288314d9e816400,0xc0961515039d7,0xc25825ffe4325d7c,0x415df912825a8e81,0x94d73060e8807825,0x88315173818384b0,0x4befc8c82bfe2a09,0x9c905a3a329ae62a,0x15cafea5efc6450e,0x577d52ba14f3083d]:=by decide +kernel
theorem a16:Q 256 [0x873643e9b,0x7bb6bbf32b821f0e,0xd8f76c7bae610fa4,0x387ef80f3e15f457,0x871b21f4870dd43,0x10e9800d87087,0x30e19bbf930e21cc,0x3e787959060f796c,0xd30f4034c3d063d,0xc21f0ed9eeb990e6,0xf31b21f0ef7373e5,0x7010ef751f7e6c0e,0xfe0570bc643838cc,0x715d367a1b637672,0x668c0003260c1605,0xcedb80b3dc582e,0x19c0b3dc4170a0b9,0xc20cf40161205a96,0x9736be0ce0b3dd41,0x70a0b9c020244a2c,0x7008c5829611e88,0xb0d8f802316db80b,0x3dc582e03382b0e0,0x82cf70482e70833d,0x525c292e203a92e2,0x3b6006dfc03ef8b,0x57085cf403333ea8,0xb516a3383193a22c,0x288003738030916a,0x2d4582ab8c9d1160,0xdbf851d10a21e40f,0x7ea32ba241b5f016,0xa97160b819c0a6cf,0xc06701f7d417120b,0x9c3a052e9d516a2d,0x467063274458367e,0x147440b9a41eff35,0x195d12a7ba80e0a4,0xb90e0000fbea2cf4,0x6606c7d635105156,0x1d4070006983d003]:=by decide +kernel
theorem a17:Q 272 [0x23062b86d81,0xeae6571cc21be39b,0xe57397fa002be99c,0x675fc643391d5fce,0x401b60727c006981,0xeb363e6aba86a1a8,0x71b31687acc6f9c8,0xeafe63b31f5ce8f9,0xcff10f9b739e1c85,0xfa7a0669e8e9f863,0xa3e230380463710d,0xc033e00118189cff,0xc08eb08d8e46070,0x39bf187180c033,0xf180f180f180e000,0x8d347a0234d1e808,0xc0f99cbf8c32b867,0x27caf9c6195f439b,0x88afc6078db8c0f1,0xb7181e36e303811a,0x71ec6c747b189c8f,0x6363c69c7a038fe6,0xc7ba80439ef876ce,0x2fae6031b0cd81c1,0x81b06e387a1e81cd,0xa1c6f31b3dcd9eee,0x3e6d843e1c717db3,0xdcde6b9b1c0213e3,0x97c68fa1dee00aec,0x72be870fd407280e,0x292e438005107f1d,0x5d1481f8e8a1f4aa,0xb96b1418a7a05439,0x407000d3001ad638,0x3e178e510c4b5ad6,0x3ab6b5ab6b58b71,0x81d76b02383ae8c1,0xc08c6e8f6315c36d,0x4d862b86d83937a5,0x6657cc2b907f203f,0xa07df057d040f815,0xcce337ff21c66f7c,0x334ec80deea0380c,0x70034c1e8060b99,0x82e0e30bb363c83b,0x8cd3b20301c001a6,0x336f706f721c06,0x1bc6076c0e00fff2,0x36c1bb60376c070c,0x270db00313a89c3d]:=by decide +kernel
theorem a18:Q 288 [0x337bb,0x36d4350629b3d672,0x185700180e00034d,0x981c7afc0f4f94ae,0x18e8effad6b5ab6b,0x5ab6b5c6dc607046,0xc714d74b58b1d1ea,0x8dd1b1c7546f1a71,0xee67ba9b10ecdb7b,0xb36deecca51ff353,0xd7f9ab314f391e5f,0x6657464d7f4330f4,0xf89ccf3f89c3c9ce,0xa5759669a7493cbf,0x9c99e880f9ce6203,0x933f4f425395ad4e,0x3aaeb576d17aae57,0x6d571d2c2b9d5571,0xcc4ab85131f15d08,0x9f00aef715f455c2,0xb9ca218eae1d6b5a,0xd559c755e36d5702,0x34d7478fd1eab647,0xaa3714e3d4d87d36,0xdc10ea5710e4c10,0xeba010e0388725fe,0xa00de21e4f0f881b,0xd0e9a1cc38379ce3,0xa03790ec38a890e0,0x7906f906f21c4b7c,0x961d3a75c872bc86,0x77fe430015c99233,0x985701cae900eefa,0xc600a3a144edfeae,0x8a1f4b5aaae0510d,0x45aba5ac150ea372,0x80e074fca29e8ab6,0xa875d8cedfa80601,0x9f8c0746038231b8,0x4758469a3d234c8d,0x8e023d2d6a03a80e,0x3b3eb1944b582a1,0xd46e14ae51113f5d,0x5d1543aa1d74b596,0xb503d5d02a1c0698,0x62b8620602301,0xe30dd40708d8e001,0x1a6469a3d0979ded,0x917b6f771c5621ff,0x7ac20fc013fdc27]:=by decide +kernel
theorem a19:Q 304 [0x1570ae7,0x555c731d2d6abb8e,0xabad5db45eab95db,0x55c5c70a287e2ba1,0x67e2be815dee2be8,0x57062bb988db8c07,0x230dd186ea03823a,0xb811b1d1d68f5189,0xc047a8f518dd4e73,0xde50750c3810e50d,0xe7bab67b9ce7bb0e,0xa7b80036c66f766d,0xc61c862beb30bb39,0x15d900cd8336a038,0xdce000f41e87cff,0x303e67b7cae195f3,0x8f33cff1e67a7caf,0xb99e1f8c0f181e36,0xe303c675fdb38ff1,0x81e36e303813ff0f,0x8fc69c7a1bdf0dff,0xc7a377f1a71810fe,0xc7b19eff4e1e4e75,0x9669a7490c244001,0x5c39d40e73ab9d2f,0x3bce7cdb39c74b2e,0x67b7e47555729ce3,0x2797c473944f7c57,0x4678767a140ea739,0x44aecd395d143660,0xa87280e00ae9815c,0x55c2b9d5571cc757,0xeb5ad6e3aaeb576,0xd17aae576d57171c,0x289df8a6ba143e2b,0xeab615f55ef57373,0xe2995f439ca1897f,0x91d50b87385191d5,0xdea07503aae7386,0xd9ce01a6ba07aad8,0xa61eaae45e2b8e5a,0xbb68bd4aea3a5857,0x38e6255c289cf8ae,0x84ff80577b8afa2a,0xe15ce51cfae3ab87,0x5ad6b71d5771d578,0xdb55c55811a6ba13,0xbe8f55b23d51b8a7,0x1e853b940343a80e,0xa03a80ea03800234,0xd1e808d347a0462a,0xee38ae72887d71d5,0xc3a81d40ee3aaee3,0xaaf1b6ab811a6ba1,0x37e8f55b23d57b8a,0x71e8ab857394731d,0x5c3ad6b5b8eabb8e,0xabc6daae0469ae84,0xbfa3d56c8f546e29,0xc7a1ee10f8708750,0xe6e6e36c07367b9b,0x3dcdc78701c31dc0,0x26fe46c70119de3d]:=by decide +kernel
theorem a20:Q 320 [0xcd3b319e,0xf180e08c6e0023d4,0x6270023d4600b091,0x697169de02d57172,0x171620b55c08b6cb,0x45ea045e83aad897,0x3a203f501c149721,0xc0051512e8ceb201,0xf0bc7288625ad6b5,0x6d6b56d6b16d6b50,0xdc047a2c70231ba3,0xd13dc05ee1362901,0xc4a9022cae909599,0x633d198ab8573aaa,0xe398eae1c777d4ec,0xfb8eabb8eab95db5,0x5c2d5c577c535d0a,0xdf15f55b15c2e3aa,0xf714cafa2b831cf7,0x3008eb8c3747581f,0xff0157e008d323d4,0x7aa0381fbf1f9f00,0x28e851fdf1d5d143,0xea9fbf55dc755cae,0xdaae3a58573aaae3,0x989570b57155f15d,0xa9f02b85c55ee2b,0xe84bcef6c8bdb7b9,0x75709745e2a7e39f,0xc69f853fb658dbcf,0x71d77f1c12f9f9f0,0x62b866d4aedeae65,0x7cc730a8f8fbf95c,0xfafe8297c0057d03,0x3610ef70cdbdd4ae,0x8c1bc61b81d1814,0x7e0375006e0d587a,0xac3d038ccee0e630,0x1c67ba80e0237bc8,0xe23ac234d1e8236,0x380469a3d0174de5,0x9cdd999ccf64cf38,0x705e36e3038ee0b8,0xee0b91b1c469ce84,0x69c7a01dc2e05183,0x5008c07501c23ab8,0x11a65d501d4da8,0xe149721c05128fe,0xa2980528be3a287d]:=by decide +kernel
theorem a21:Q 336 [0x2,0x4d821cced81e4cea,0x49b1185e4b046376,0xc0f21b81c8c6e6c2,0xf20723ae3d8c1702,0x1e4080e10ea21c22,0x1cb5fc840012ed71,0x98025ccc025c65ee,0x2a0ae0df20716a5b,0x3008733b607933a9,0x26c461792c118ddb,0x3c86e07231b9b0b,0xc81c8eb8f54b8c17,0x119c2d810f204584,0x38421c221cb4fc84,0xc3b5cc3843b63795,0x36087c3a5c43ac81,0x9b38be001b6006e7,0xf40c1c407101c40,0x7087504b08708010,0xe047e4410e59fe41,0x673dc5b3dd8705c,0x6705c19cf71961c1,0x748ce13dc4821cb3,0xfc8866679d161c2c,0x3880e21c91b880e9,0x3981503a2509d1,0x9dd3c6710de33aae,0x3382e3389ce04243,0x38505c22c83a167a,0x9001bca0401bcac3,0x82d68ce71d61d6b0,0x1d871ac558230581,0x40676dc05aa5c033,0x8165407e0901d067,0xa00b0492e00ce025,0xc12020cc5b6e02d5,0x2e00338140ce2a01,0xf0480e833d525c0a,0x4b94d8002d5c2e83,0x333e8ab8573aaae3,0x98e96b55dc755d6a,0xeda2f55caedaae2e,0x385163f15d0b9f0a,0xed82bbdc2fd3c57d]:=by decide +kernel
theorem a22:Q 352 [0x33967201196,0x1d7f1196205f0232,0xd1e91ea8cf233931,0xc84b245a001b61d5,0xf000d31210f24381,0xc640efaa43274fc0,0x640f98224045840e,0xfa8c808604e8faca,0x92a281fd410021d0,0x3fa88463723ac463,0x723ac460711bcd68,0xc6e2341c30711604,0x75190a83070862a,0x3584a8d63273fd44,0xb00e75f060e20388,0xe2038870a84b002,0x39be485474919516,0x867eb3e338c1c67c,0xdee3382e33ce81c1,0x838848670e672fc0,0x48c8e833d24412da,0x4074eedf6657128e,0x4419e86b2467919e,0x4670a6340be4e84b,0x2464400393e00313,0xdc05ee2038b6f719,0xa804595c2a0660c,0xe04240ce7b881cf7,0x61c1719d43384f71,0x233843973f910ccc,0xf3a30e0b693dc437,0xa809ee930e231ba3,0x55c7527b8d70703a,0x31ef591a0e0c385b,0x49ee48c384f7093d,0xc5ee039eec39ee35,0x80eab8e81c475811,0x85e7404b133c9ef2,0x2a04b12cd8875096,0x2070872dff232971,0x3c85c40ea5881c0,0xae179d0021f0e375,0xcc8c3738fe00461b,0xedd186e070460711,0x86e075ae383c7a07]:=by decide +kernel
theorem a23:Q 368 [0x9719c,0x1645e970ce39c637,0xcce59ee2c1700594,0x100b1ddf504a08ce,0x3a738a5c67209f1d,0x2c0a74003bbe2874,0x50972b9c43a80744,0x13e0c1c40710e198,0x3854258a843b7ea1,0x50a8ea5730e80165,0x2970b1ce2e42e2c,0x4b3383b3ea052ea0,0xbff8858148150e0a,0x5a92e52db2883b3e,0x5efca1438287136,0xe12e3382c8bd2e19,0xc738bbf99cb3dc58,0x2e0ce0870de419da,0xe901bc4867046370,0x5c4370388c171ac4,0x60b882e53b800043,0x897281c04607281c,0x46010e6c281d4cec,0xdb0a6ca1752c08c0,0xea0702333ad62179,0x3a92e333612c4b0,0x876cb012c4b36012,0xc40e0475ad621710,0x389627b88c2e90ce,0xd70ce04386e90673,0xdc8733d6919c27b8,0x47581199e45a778,0xb55c5c8dc5880b0,0x902d571239c07419,0xe8021c2f267524d8,0xcc2f25b302ebe870,0xbce75f0bf59fce46,0xc2f2f70ae17cf730,0x5c127ba487198ae0,0x19ddbe2067a059a8,0x46e12c43842cae0,0xc2a2a0cf59e818ce]:=by decide +kernel
theorem a24:Q 384 [0x13dc05ee136191b8,0x54398095c1280332,0x76404637230b880e,0x97f008dce008f51,0xea31ba8ce919c10f,0xa06f8c410e00f9f8,0x6664ec808c6e46,0x37101c3e3e00047a,0x8f4417ecc482383a,0x4b07bfc00417e046,0xdccf701d9b6f766d,0x8dd9b617101f4579,0xcd2177e66573dbe1,0x95f0e65e867a6606,0x73dc717f9ee33a86,0x7043b0f233a827b8,0x4843993f910cccec,0xc970a4b9497101d5,0xbac005df81ebf05c,0xf40cc38711605412,0xc04b0e10e2598a24,0x5a8b02c64e88b02e,0xfd59a8e88510f21e,0x9f5195d04e1e40c6,0x7448800c070f3f80,0xcb007a919ca338a1,0x2c28800030961e58,0x7961e73c3c872a0b,0xbf4e692ca9399e5f,0x323fa9664ec808c6,0xe4617101c3c7e023,0x2c011ea3d8c67900,0x18b4745c964e6081,0xd2101e733c3e18ff,0x2c9650043a8e0cdc,0x960c0870077fc003]:=by decide +kernel
theorem a25:Q 400 [0x27b,0x80bdc26c32370a80,0x4595c15665804021,0xcced85e4cea0ba4d,0x9996d85e4b6606a7,0xd0e179423e1741ff,0x9cb6f7361797b857,0xbe7aa5e60b92092,0x7e7c0640f98998c8,0xdd181c64c4fa8c82,0x12211f0627c40710,0x1c40710e150960a8,0x8fbf92151d24654,0x7731083fc67135be,0x33e6f719c1719e74,0xe106f8892e43387,0x33ebe0246474337c,0x33d13dc05ee2038b,0x6f7190a804595c2a,0xccb0199b04399db0,0x3c99d4936230bc81,0xc118dc8c6e6c2f20,0x723ae3d5ae305c58,0x70b0e203887260e2,0x3892c2480e60540,0xe8942746774f19c4,0x378ceab9ce0b8ce2,0x1ceab8a588ce219c,0x282e11641d0b3d48,0x6f2b60401bcac3,0x82d68ce71d61d6b0,0x1d871ac76b046012,0xe338e2ff19c02c21,0xc2c12e214133be33,0x80a4016122d2e00b,0x55c5cbdc16ab8916,0x975022f41d56c4b9,0xd0058480b55c5cbd,0xc5882d57094ba80e,0x83a67a04b99f0e0b,0x22f4b99f0e2d7792,0xe337e672cf72ae09,0xfc127ba48724b915,0xc033bb7c4067a046,0x67b80bdc4076c323,0x708a57284a332d98]:=by decide +kernel
theorem a26:Q 416 [0xce0218,0x92cce04919e74740,0xcee2744b33b5c032,0xc740f4313c973a01,0x3b807a3c7044e08f,0x4530b6189c07a25c,0xb60627109c0f46b9,0x2e74166042b820c2,0x5a8e82bd602b8580,0xa0b6016590ab8a04,0x5ead5c08b6cb6b8e,0xfdf0eab625ce8576,0x6570db0395d40af9,0x818a62be80573b81,0x81f50cfa624e867c,0x3501800234d1e808,0xc16c054b8c85702d,0x1053ed142fe4c49c,0x960008bcc1ac467,0xe83090a17283b80,0x2b7efb5c17c9824e,0xce099c44973a258,0x338c1c40e0b881c1,0x719c1fff11e89611,0xa63a19fe8f444f29,0xce802c124b803380,0x970912e133841980,0x2c240b52d2e857c1,0x9c167ba467141738,0x1c38cc00b28200b1,0xfbf504a08ce3a738,0xa5c67213f117a581,0x4e884fc189f101c2,0x3a1c32370a84b0a,0x843fbea150a8ea57,0x30e8003f7e0b58e8,0xa12e57390e3aa01d]:=by decide +kernel
theorem a27:Q 432 [0x14b,0x2ea20384075050ff,0xa418d6cd4331399e,0x874447e27b85ee21,0xdee3221c32877c4b,0x97221f507fe13127,0x2a21f56aad55a98e,0x936050e47aea2b71,0xd0df80d5b6039b89,0x5839b8abd0c4e1e8,0x50b947728ee14487,0x7d409143fed107be,0x4c12700f105d2338,0x2e0a1df05e417105,0xc421e446667499c2,0xe86fda0efc0e4c68,0x58a0a602c23162b,0x1380c2c06271360a,0xb6e44f3a0a405411,0x65728d608319d9e8,0x66912c0a822cae0,0xc66e0a833d00cd20,0x2a08b2b840c67675,0x8066901504595c18,0xd61063301060200e,0xa08b2b83040c6767,0xa330083017ba4541,0x16570635840c6767,0xa0cc01612002d574,0x85e85aae0416d750,0x22f4cf55b19e7410,0x605ee91504595c18,0xd610319d9e8cc000,0x96433e0a802a203]:=by decide +kernel
theorem a28:Q 448 [0x273f0538,0xfa933f81945feb20,0x76ca61f1a13271f0,0x869bfd16fa69fd4b,0xfe07349a4ce0294d,0xbe19457e29afc977,0xe40e0d09854d3e21,0x33fa87362df5229f,0x14cbed25bf1038d2,0x64c7f8b7c089fc1b,0x634b3e3630384c4c,0x3f24bfe977c3ce63,0x94b7f1c80f0967c4,0x6674a78723ebb1d1,0x2f919611a646ad1b,0xaf0bc9080cee0737,0x257f01b63038d02,0x72957d29fb3190bc,0xe61702ba4ff19194,0x83e8cfc48bfc914e,0x6947db984df68139,0x49ff9cb390b86576,0x6570ba3df24df24b,0xf45be0ae770243f0,0xaed097e071a04f34,0x77f2493e91fc3945,0x7e1c8720e6e0c578,0x245f073707370677,0x93e071a04c4171d,0xc00b8730b849600a,0xe02e137847f03b42,0x61cd21f925c8ce14,0x83f985c92c17237f,0x463f228a7e45999d,0x9b9c2e8ffda117c0,0xed09a3dfcd1df91c,0xf95d1bf8227f0067,0x70036c6107db1a35,0xf027995cee467f22,0xba31f0c770018d8c,0xed02610b8517fa2,0xdf457e579191453e,0x19dc0c578315e44f,0xe0062bd22bda44bf,0xd703b42602c50530,0x16118b1589c06160,0x31389b055b72279d]:=by decide +kernel
theorem a29:Q 464 [0xd44f8834e3e93fd4,0x9ff81f0c3e689862,0x90c51be9bfe526f9,0x56f85ff68983332b,0x80f2abf553e092fc,0xaed54fe071a04c3,0x513e228bf4dbe1a4,0x9f53bea97c2ef9a2,0x6547ea87c123f814,0xdf81a9ff0383409a,0x87f29df29bf4d7e0,0x917c00c2df81c6c6,0xa67da13527e0f30d,0x986a0fc9a7c243f0,0x2bb42cf81c686a5f,0xc2616c203c54afa8,0xc80f0a93f277f526,0x7f19483eb397291f,0x90afe34269523eeb,0xc86c72b87203cc74,0xa6da53ffa75f0e53,0x2f8721d7201cdcee,0x8ffc0db0a3fc0c57,0x869ba60f4351be8f,0x7e43507e20abed4f,0xbe26a2fe4ccae8ef,0xd44fca87f6667166,0x570a7e34ae9efc09,0xce6aa07d31fa39f5,0xbe0a3ed13507f2a,0x7f16fa37fcd3ff8,0x27fb53cf934fbf9a,0x7bf279f064603808,0xd7c008d3047595d3,0xbfa33f038d1313bf,0xb3463e9d7da07693]:=by decide +kernel
theorem a30:Q 480 [0x286b87d62f,0x856ffe86df2ddf27,0xa8d6ef830460382c,0x3f011c1c0047a8e0,0xeb6fd560f81cb5fd,0xa49ca1aadbf157fe,0xb67f56af81da9ead,0x7fcc38c5abf2002b,0xdf00475a34c47070,0xd69fabbf038d132d,0x3fcd5cfad1f681da,0x4d67f82b8b2fe560,0xfabbf59be0d7fa99,0x2712b80f4b30cef2,0xb2fc4aef7495f30e,0x562f8abff2b9f033,0x2bac9f6869f03b49,0x8d2c7f2c5f000c2e,0x185c01b419fe358,0x7e4c1272c1f92b86,0x2affc185c0003695,0xefc6076824f995df,0xc95c55cf830b8000,0x636303b409815001,0x2bf83695bfc81c68,0x4d44fca95f273f4a,0xbe2b832fb55af89c,0xa89f0caabf12734a,0x7eacfe4ee4b730c7,0xe2b1f55fe04e3781,0xf4b2f3981e407672,0xccae947d41e62767,0xb9ec8cd31989cceb]:=by decide +kernel
theorem a31:Q 496 [0x242f20c90982f8ae,0xfc9cc0e349824e13,0x384ae085c5408364,0xe04c2670ca85b05,0x82fa5731914ab9f1,0x9607e3640e4c68a3,0xb94774833603ed10,0x393049ca17285d47,0x751144bffd412207,0x68afbf2609384ce0,0x642d82bffd210f22,0x912afdf697cfa81c,0x98d17df818c3915f,0x3f3a33705b46da36,0x3b6131c46c746c79,0x4c751b1d1d73a35c,0x69c7b26383985c90,0xba405ebe2095efed,0x9103e4c1270a0b84,0xce17af9417105c59,0x5999d985d79fb43,0xff81c98d021c2ecc,0xbbfc87122af1f6a,0x87df260938920b88,0xbbfc8705c9087911,0x999c0baedf687bf0,0x3931a5d3f2ab3fc9,0x17439f975fa649f3,0xcb803acdf0c74401,0x8ba7cae15b7eb4fd,0x65fe5d73f871f693,0xd5cff1cc758af187,0x195c1adff95b3e1a,0xd1f460b27c0172f8,0x3d00d3000c2e1f2c,0x7f55c7fa1bfc9927]:=by decide +kernel
theorem a32:Q 512 [0xcd7c2,0x13884f9c9ddbfb88,0x5c3b810f393b8afd,0xf9638e80cef2771e,0x39dd0dfca6209cef,0x27713b8273b809c7,0x7cc9339267052206,0x67f2c8fdaa072635,0x21982eccce031dc0,0xcee0c03bb44bf81,0xc9824e04399c3267,0x642f70879143823,0x31f563bed5127e4c,0x6899c21d97f85d96,0xf8cb2bf0b85ee087,0x5dff22317f21d86f,0xc8b05f21cb2fd20f,0xa57afb29fcbb21f6,0x37e247c47f931a08,0x705d98870b88764f,0xe1764bf9c86c2e2b,0x85d985c3b85cef94,0xfc46f81c98353756,0x47e3baae3b82e3b8,0x2e321f28eea3ba53,0xba6173931ffcf41,0x5c2e29aeb30b8ea8,0x5f30be7b3763bec6,0xfcef573be53f0b9d,0xfee0ba68bf8ec57c,0xc2fceec0fd8cf85d,0xc72c9f47fe2be6e2,0xf3f1dd179de4e772,0x85c02a1d58bfa4b2,0xb07d17fa8a1c40ed,0x1627e4c127285ca2,0xb8543815c26f311f,0x103824e10e18317f,0x21d64644438abff4,0x53e562bed30ff503,0x931a313f188f8630,0xe4587fce885c5070,0x11a7070c1d1b1d5e,0xfa25f47071d83a3e,0xba3ae746b8d38f67,0x660e0a170ccce142,0xe030b80c2e2e3830,0xb836dac7107e4c12,0x7285c0a261be0488,0x1da2c27c9824e0c8,0x4ce0b0df4e63204a,0xc2fda60fea072634,0x613e0630e4583fce,0x885c109c11eb1c46,0xc746c794c751b1d1,0xd6263c69c7b3b2c7]:=by decide +kernel
theorem a33:Q 528 [0xce10af0480c,0xef23382e2580095f,0xc199da6a3fd70393,0x1a2e61766144cbfd,0x4048b4bf688a9f26,0x938282e333385d9,0x6f850be722a17285,0xc570b8a85d985d98,0x5c15be29fc9bc127,0xa1766144cafd40d,0x3fc91693ed114be4,0xc127280ccce17006,0x1706170182ed37c1,0x801dc157e28fc9bc,0x1270697e12bb49f1,0x902a2ca7d47ae266,0xa3a66a068fe67a09,0x8e03972be722cc7d,0x9719bbdc207081ca,0xf981e440e3a07096,0x6fa51f9143ff298e,0x8bdfc5e3e57d13bb,0x45f687f2995cd07f,0x67659ff813390e17,0x914dc400606d3710,0xb80c2e9abb6b0384,0xc69598285c033b80,0x36881c26f049c144,0xc9fc285c0605ce44,0x25a67be2287c9824,0xe0a0b8ccce1764be,0x285d739150570b8a,0x85d985d985dacefc,0xe4c127505ca1714,0x4bbfd4091cbb444f,0xf93049c4865b00c7,0x70018ee006d339f8,0xc4ef93049d20ccce,0xccce1779e031dc00,0xcee0c03bb59bf81c,0x9824e91dc660bb33,0x380c770033b8300e,0xed137e0726f049d4,0x17285d47751dc429,0x225ffe94390ef923,0x97335f1133e4c127]:=by decide +kernel
theorem a34:Q 544 [0x16ad37,0x6702121629dc085,0x80dce2560e8ec89d,0x74900c07c23ac065,0x80189c0f42589ee1,0x6c2f7197b8c8870c,0xafff1281cd87d5af,0xf84c49d5870d87d5,0x9880a1a44b2e818b,0xa55fbe1908909ee2,0xde2d8dc642e0a4d,0x7fc0afbf4e6096a1,0x99652c058c9d152c,0x6bfeacd4560e10e1,0x7cfa8cae8480ab2e,0xa0803a832320cea8,0xd6cc18ccb339b99e,0x84289adf850b80ca,0x4b4d77c45cf9304,0x9c17b8877b8c8087,0xc8a84b97359f516,0xfe131a0873de446b,0x7e10f22361714dc0,0xae03d3579be53f16,0xbe07098d1acfacdd,0x94fd42e556a63a4d,0xacdd42e1439129dd,0x66e27759b89dd5c7,0x6b80e6e039b836c3,0x138601565d408575,0x1d412b8a8d5c182,0xbea889c0573b857d,0xe878e144d57c285,0xc065025a6afe22cf,0xc9824f20b90e1710,0xe1790c021c9112b9,0x7353f5163e4c1270,0x4382ecc1aaf90f9c,0x80ae176c2e03b85c,0xef94fc57f81c9834,0x6a7e29debca7ea17,0x56a1383b8a7750b9,0x43cc6b5d53bacdc0,0x677157a2770cee23,0xba8ee0cee09db027]:=by decide +kernel
theorem a35:Q 560 [0xbdc65ef221c196b,0x7e2babfd769fa8bf,0xf09893817b8cbde4,0x21c32d57c5757fae,0xd1f517be131272cd,0xc166e50e6e512ca6,0x6174647e057094dc,0x59b966ea1a8ae952,0xe02e72a915d190fa,0x8ca8848b01430ae9,0x4cd5318ff815c133,0x7059b9439ba84b2e,0x952e05ce44b22e8c,0x77cb21096dfed5fe,0x15b6fd794fd736d7,0xe37512d5b06cfe5c,0xe5b1f896bd70d67d,0xa9fb1bf515114b9f,0xd48f8a819918a2da,0x7d44b18cf8000060,0x87121d8bf8adbf4,0xcfea07367f56cbe1,0x312706cfe290e0a1,0xc84b2e80c57cb2b6,0x7d32f84b11800153,0x65f0627e1cd6bfa6,0x1f04b503a09610c1,0x2c0a80311f000cb0,0x28b2c629d116365f,0x145454870c3fd465,0x6afa5bfd5120b610,0x6150cb05f5a7e320,0x796c7ed09893a66e,0x1b1fcb30c8b2a919,0xb8cec8339b03f168,0xf8412000b569b833,0x80584858a7702160,0x37389583a3b2275d]:=by decide +kernel
theorem a36:Q 576 [0xa,0xb2ea203880ea0b79,0xf06337cc25830377,0xfcc67055975101c4,0x7505a0f831af309,0x60c0ddfd9e849019,0xff80088fc231381e,0x8a5b4fc184038407,0x50d77c20d9825830,0xceb19e88ce296d1f,0x6073080ea1abf84,0x18d798258300cf42,0x5b3263ac1808c6e4,0x617101c19cf808cb,0x23d8c67664c75e,0xc808c6e4617101c6,0x6fe0232c023d47b1,0x8ce163858e318dc6,0x46ea0b35361f066b,0xe2acd4887c0e94b0,0x1854b299ac1c433,0x3f0aef7015e8e4ea,0x8b017327445ab2e0,0x2e7225910cc7d455,0xee9d268e4e89ee08,0x77b86421c32cbfc4,0xdcfcdbfd463f84c4,0x9c021e44087911b3,0xdd96f805701e4df5,0x7f8cbf18be131270,0x2f7087910e1965fe,0x26e3e6dbea30fc26,0x24e010f22043c88d,0x9eecb7c02b80f26f,0x94fc64f8c1f09893,0x810e19657e16ebeb,0xb5fd5b5fb5bf84c4,0x9ca586e7e06e3e56,0xd7f0a22d64574653,0xea2bba7d3a4d1c9d]:=by decide +kernel
theorem a37:Q 592 [0x72be0ae3,0x8df9727e1e7fa992,0x7391f2b83c5fe00c,0x2e0006d0f1f8dc7f,0x93049ce37e42b830,0xb803c5fe00c57b4e,0x2fe303b41272920a,0x1e4389f28356c14,0xb06336c67acdb33d,0x2ab0694c4e02341,0xd45613b87f019580,0x65606af431387a10,0xe170871dc087024a,0xe27daa3bfc9824e2,0x2e0824015c2ecc,0x5dc3fb476f81c98,0xd0000e606b096253,0x2a26b0746601b60,0xcef2d8c74f93682,0x4e54dc0a07aa9804,0x65ae8b373bb51f01,0xea960adfc32db4d7,0x41d63aba1a6eba10,0x1e567e1901e05795,0x375f70be1969fe32,0xdf7db2337c707ee0,0x7c26053705717380,0x18eed37c00ceed1,0x9fe07689dbff84c2,0x916e7ea1cc12d416,0x97e48d798258a867,0x3733d0e88ce1516e,0x3ea1cc25a82d2fc1,0x8cdf30962a332d98,0x9ccf43a0ab6bfa87,0x3096a0b49f062276,0x6df7c258a8662766,0x5b3d0e82965d4407,0x80ea1bdf87304b0,0x619cdcceb119c467]:=by decide +kernel
theorem a38:Q 608 [0xd0e4abbf,0x39a4daedfc2b8eb,0xfd2ed7c41ff49b4e,0xcfcae3adf00c2e00,0x6d105f8dd8f93049,0xcebfe42b830b8eb7,0xc0c57b4eafe303b4,0x127057122ea7f481,0xfa7a9b490c20c2e0,0x315f2d3a7f8c0ed,0x49c15c25d2f880f,0xea649c90c2000315,0xed3a3f8c0ed049c6,0x60001b631ffed260,0x93a5cefab95f02ba,0xce8f7f3a1f4c93a8,0x7727e197420f303,0xaee6fce47d5cffe,0x8f5f2649e40e301c,0x8c07038ff008e0e0,0x8f423d4758373bea,0xe37c40e733ed24ee,0x6fcae01e2ff00db1,0xb97f6c607049dccf,0xe61c818e5fc01c5f,0x8011d68fae2383a3]:=by decide +kernel
theorem a39:Q 624 [0x10ca,0xe1bf5f3f3f1cd457,0xb802b8a39e8f860,0x706e67e3e1c87af3,0xfc0fa99a0aefbfe4,0x5af37c0fa9b440c6,0x457815015c69e5fc,0x81da1393edf15c00,0xda7bff181e37d7e,0x93be9f7cfe57006,0xd3c9f111f8df2f82,0x4f99f1f8ae01e2ff,0x44fe1b6378fed8c,0xe093c61be1fcc0f,0x431eff811b1c11a6,0x11ea3eb808f637bb,0xef6fdecfbd7f3d5f,0x7a7e1bd1f79fef37,0xe30de5fc6185cf27,0xde3f82363a34e979,0xc5f8757f1a678bf1,0xb1d5efa25f23138e,0x8fc787f1a71b1e43,0x6c0ae00cd8006170,0xdb190ff693049caf,0x90fc240e77ffa4da,0x15c00c2e001b6303,0x86f07c9824f90fca,0xe00da77bf181c982,0x4eeffd4ae7700cae,0x3bdf004758469a3d,0x46991b1c047a2ba,0x5ddf886fea649c57,0x482ba730be61332b,0xbb9f085f909f6813]:=by decide +kernel
theorem a40:Q 640 [0x4ae1,0xc35f1867e015c2e3,0x314711bf0e10f931,0xa15e18fcb48cfc1f,0xf26d42ff2b8001b4,0x457d0b7e384fe093,0x85700036c6070e15,0xf93049e3853e1e86,0x8f4427f011a6008,0x4bf1a11f87087f2b,0xfc1ff8c383bfa1c1,0xbf46f97c0e2303a3,0xae3d03811a7067e3,0xd2c3f47b189c8f50,0x5fe34e3d2ba1d28c,0xfc0e693687057c43,0xc81d047f49b609f8,0xae0036a07fc60726,0x93c11f52bf1c38c,0x3207f804758469a,0x3d0046c7011ea06f,0xc0bf1f4fc8c09f3d,0xdf227fa9b4380ff0,0x17e01fc86fffdfcf,0xbf3f7dfe2fb7c71b,0xeebfcb07d17fcc01,0xf038f87dedfb4127,0x97ffe293fdf068b7,0xf5ecf81f5476b30b,0xc8337f7e48528afc,0x7aff981c6824f218,0x5cae18aefe7f30ae,0x34f57c303824f99f,0xbf869d7a7e07d4cd]:=by decide +kernel
theorem a41:Q 656 [0x45df2,0xbcdf30b8ae172be6,0x1e667435f0fd7c01,0x9dc19dc19dc185da,0x4ffc0ed2624f17fc,0x668bbe89be2fcfe2,0xdfd1c4f7f536ce69,0xf062be69f97e3e57,0x4a2cf93bfd26d90d,0xb332be79a7e62bf8,0x2b85c00ae172bb62,0xaf81da4c127453f2,0xb8fbfd397139fd26,0xd0c660006d137f8e,0x28fb409e657661a6,0x26f8627f84d7f44d,0x2675cc2e39ae6588,0x9bf398e654a8e349,0x9f81da134e712fd1,0x17c0e51ef893fec4,0x1f26d893f982bc47,0xf330ae170182ba3b,0xf0c92fb4387fe4c1,0x2788be15c877c7ee,0x47d1cfc43f123fd2,0x6d883e5787fe00d1,0x80f180e01c7f8469,0x8234c235f011ee69,0xf3e9f987bfa4afe1,0x2f936cc2ff877fa4,0x87e14f9368720057,0x867f0c7df3fc13fc,0x87e8758ff0e7e1bf,0x84a7c8ff937824f9,0xb34fe91df847e4cd]:=by decide +kernel
theorem a42:Q 672 [0x1a2,0x3fb71a7d17fe29f9,0x5c3479fc3c0df82b,0xf90fd0e927e185c0,0x57cd67fa53f0aff9,0x57f923f23fc9bc12,0x791be92b900fd322,0x7c557f49b6436ccc,0xaf9e69f9817e0ae1,0x7002b85cae15df2a,0x7ed260938572643f,0x8a8fea649e45f922,0x7e43fe71ac01fd2e,0xb390bfa8d75afd5e,0x33fc65f8b7f9789f,0xe1a1e1efa9027c3b,0xbf03e81dc9fab89f,0xcd5dafa629a41fe9,0xd4fe62195d3d2bac,0xdf4a3e3a5f240fc7,0xff0d1f7f623fa419,0xfffca4ffd6be53fd,0xa4da1cc45f062bc4,0xbf97fbe57949be8f,0x7e537f49b4390db3,0x32be71e7e63bf82b,0x85c0092fcaed8ebe,0x7693049e23fa41c,0x49f97f7e1ca49f8e,0x7e52fda4db1c7e63,0x7f80e6e00048fe1c,0x6df03b426f049c8d,0x3e570030b801b452,0x7e38d7e4c1278d3e,0xcc5797f3f19fda51,0xfc9b45766438c65f,0x4de28bfa9b6734fa,0x4573f7f4a31f943f,0xd26d0857885c570b,0xc8a885c00cee0617,0x6dc85c0c2e033bb,0x4a0f81c4f187c98d]:=by decide +kernel
theorem a43:Q 688 [0x10e0663295feb,0x2b7daa5afc693043,0x8198c937acabf6a9,0x69f1a4c01656f885,0x2be6a370b4015d30,0xaeb585638b2afc4a,0xeda9b0a972962a3a,0xa0773e06d81a6062,0xbc52a7d307aa0875,0x87ccb99653fb54b,0x3f8d594be4c04ce0,0x3194be0f8e046e23,0x2c0c4e07580613c8,0x9c0eb909d3959502,0xbce965f4a3f26d51,0xe660ca2ba2cd40,0xe734fa45749df4a5,0xf963fd26d24593f,0xfa587c4db95fc1c8,0x83046038011ea36c,0x47a8eb06a15081,0xd26fda9b53277c0c,0x3b267c0ed4db26fe,0x4cf8798391480008,0xfae08e0e23eb88eb,0x2383a348df203fa6,0x45fe95bf92fe4db1,0x1fc343a02fb95f15,0xd2af8acfec95f26d]:=by decide +kernel
theorem a44:Q 704 [0x101e22bc32e,0xfe4391e3c860e0f1,0xfc8eb0e5fc8e0e47,0x70d707259f08e0e,0x1bde099c457c8723,0x2050708eb1b878be,0x118ad998a000ae,0xd12efe3498938173,0x832acba805400eb0,0x199cba01a6007a10,0xf52e7c0c1e3138,0x8f4740c4e03d12c1,0xb606138e81e875c9,0x73a0961072501516,0x8001960f4034c030,0x16cce53c4ee033b,0x83e3830711b9189c,0x8d316c5b0c4e0758,0x1b62dc84e189c0eb,0x94e44eacc2015da2,0x5d7c69312702504b,0x99d45ddfa831ac5,0x40ca6a20c3a021c0,0x2bb54b9fa4e34265,0x331402bb465bf8d2,0x624e2800632d7c68,0x4de24e0438006a5c,0x7c6acb3f684c43a8,0x4015daa5bfc69312,0x7041c941680094fe,0xd3003021c421c02,0xbb54b6f8d5963e13]:=by decide +kernel
theorem a45:Q 720 [0xa2af9f,0xc670fb52f7c4bcf8,0x24e137fc321c8c8f,0x1c08e0fd7dde3074,0x7d72303ce81cf97c,0x8f405438af8fd0,0xee6fd31f881da32e,0xfc6893860e024c53,0x8dc0546b09bbe32,0x29339f0f85454764,0x541d26ef8115f21c,0x8ce8960a0e08d383,0x87bfe23d12c47071,0xd8391e8d729ce936,0xfc4d9f4d7f1499c6,0x425802584bff1914,0x99c54f77c1489abe,0x4d3f9a3e99fe3267,0x1910de265f8def4c,0x1f912e460e49bf7b,0x7e3225c9ccf8c8de,0xf5afe987c6452670,0x1337c15499f0183,0xca3097212c2904cb,0xf044a8972a258264,0xf8a82f67d4328d46,0xb9512d2ffa810078,0x331fc93384b3381c,0xdebf925a73486712,0x5a4b25df3363ca72,0x67115f0704319057,0x86f7864af2322006,0x9b67abe00184c621,0x2298bf227a7f2291,0x983a59c86b90d691,0x630718c1c730fc6,0x4277983f2578c100,0xf47c00c05ab59eb8,0x4058a5a814b8bc70,0x192e1e5f8032c0db,0x2d5a8b8e338a5c2,0xc52d4116970032c0,0x61705b0301ea4bff,0x32f7e439190c1d1,0xf5c8e0e29c1c3c9f,0x8e0e35c1c67823]:=by decide +kernel
theorem a46:Q 736 [0x150,0xe0b017d0ee77d539,0xfb4668f8d103893c,0xeff807e19d3e99fe,0xd24e13b7c4ebf4e9,0xf1499c0946b09380,0x3e151efbe2a3b234,0x7074001277d45a20,0x7199be3449c015ff,0xf90e9c7c40e332fc,0x1a24e054380501e0,0xbfdf54dfed1038cc,0x9f1a24e014578517,0xf7e43a6df1038cc7,0xf0689380a1757f3e,0x2071a37bc127000f,0xdfd45a98be2071a2,0x4e9cfe2575067700,0x7ebe0da987f181c6,0x893a73fabf3f03d1,0xd307da9e978e00fb,0x7d440ed19bbed19c,0xbe24e2f713b9397c,0x321c8c8f1c5b11bc,0xb62c796c46f3bd70,0x23d1839f5f8011e8,0xb627700f478e0c1,0xc60e11e8a62d8b61,0x89c07a25cb62dcb6,0x22703d1ae539d06f,0x1b3bb677138af00d,0xfaf076fee0009c5c,0xbff9a7c1f4fa8ce3,0xf68cbff68cdff127]:=by decide +kernel
theorem a47:Q 752 [0x24643789ce4,0x60ef921cd20cc625,0x40e56e3a8e387ae3,0xa0eba5ac2a7ef882,0xb8e03038837e0018,0x9cc38e73915f1c82,0x303c62703cc1c0e8,0x33e000469a3eb851,0x82be515968cfbf6,0x881c989380b62770,0xf478e089c60e11e,0x8a62d8b6189c07a2,0x5cb62dcb6227109c,0xf46b92e7405827e,0x2a20768cf9f09893,0x89f7e002582a0182,0x3e50a8ec8654730e,0x84f9f08af90e4640,0xc1c81fe08cb18384,0x75c1e7ae47071d83,0x823d029ba810b800,0x185c006775699c0e,0xd13cf7f127013380,0x65896270231384b1,0x38189c92e467034c,0x44e189c0c4f29c89,0xc029608b97fd02fd,0x45a9b7e25ffc6893,0x8005140df516a6cf,0x897df68cf5f12790,0xe69f5817e14d7f2f,0x7ed24e0094133923,0x24c271f8c8a4ce2a,0x813e151ac5476463,0x744f3f0100fd433,0xb7da3357c689389e,0x7f3bfc0407f50ceb,0xf68cd3f68cf1f127]:=by decide +kernel
theorem a48:Q 768 [0x285f84ce0791912e,0x740e04af0ffc6467,0x46b099e739173ce8,0xb9e46464b0b8e93d,0xf8afa35c973a0b2e,0x2a271f8a887be2a3,0x582672454745b181,0x65c540b4877e2a0d,0x3f91915126d5003,0x232151ac121cfea8,0xb5418380a82fc878,0xf9703387c0f23225,0xce8e927fe1bf8c8c,0xe8972323258eae3f,0x19d113c973a5019a,0x7c05768987f68d09,0xf2624f41fc10d7c1,0x9dc0db1985f6c73f,0xfc989382b41fe19f,0xd05fa3e983f13d02,0x820585fe340fda26,0x7da3407c49c05b1,0xa03f21c8c88232e7,0xae298b62da16f823,0x6c5b96c44e29c1c1,0x180646433a151ac0,0xca14fea8ca6d5003,0x21c8ce8f1c0a0e23,0x2e740e213f88f44b,0x8d3eb91e8d729ce,0x873af8395fc6433a,0x128d64dff0cec25f,0x64502500672bf81,0x9234ea8ab900e315,0x124539c23f914a35,0xcc0d1a7435a4418c,0x1c20e39ffe29d097,0x18acfdf01087c003]:=by decide +kernel
theorem a49:Q 784 [0xa,0x31c1c9dc75531381,0x189d196ba284f187,0xc07aa595b0309d74,0xf57431387aa51bf,0x22ff8d1f4cbfa8ef,0x93d51bf0ae339fe2,0xefd19f195f6a6938,0x54a33e25cb80f16f,0xc3501978e2b9c5e3,0x895c1b616b29646a,0xc1147c0db034e0e0,0x758a7074c1ea8439,0x6215d3994cc6a993,0xf1a132d6299d59ae,0xae82e5db280e203e,0xac4ff15d5b5d5d28,0x9615c6622c4dfcbd,0x1c647da4cad998a0,0xaed131be349893,0x8515c0897e280f05,0x751bed1a2fed1a1b,0xe4c49c0893e150e2,0x8af01a8bf1a2be34,0x685f9312715b0111,0xfc52c12a1d44f898,0xbf68d13f09bc49c5,0x6d457152e088be29,0x60af2d1313ed1a23,0xe4c49c12c2504071,0x1c2d0c43f506e7f,0xc324c740ca650be0,0xc1d0438ae9ccb996,0x87fb5408f8d09803,0x39ca8a7545ce286f,0x819220f80c1e51a8,0xd69d51e38c93ef94]:=by decide +kernel
theorem a50:Q 800 [0x28af880e0203c8,0x665af8a891cfd518,0xd6a096a3a250194d,0x552fa30745000063,0x49fc684de24e0471,0xf166e0950ea8fc69,0x2fb4695f84de24e2,0xcdca21637f90ea87,0xd4a7c40e0d127140,0x31a47e3426f1272,0x93f8a4be20384074,0x386691f891b7d518,0xd6a096a3a251ac0c,0xa6aa7fd183a0005a,0xae2e5ee17a05aae0,0x439dae1626ae1ce0,0x45e99ea8dc4b9d16,0x9de02d57172f7016,0xab8117596d70b135,0x714b9667fd408bd3,0x3d51b8973a115e06,0x43919d1e38141c46,0x5ced6235f88f44b0,0x8cbeb8e91e8d725c,0xe9402b82c69f1a43,0xed103be131270c1c,0x2846751d0a8403aa,0x33f8a89dc15c1d0a,0x582a5466137899df,0x1a24e04b0329a812,0x84070aa32f8544ee,0x2a3b22b83a56ccc2,0x8002bb44cdf8d262,0x4e0a970669f14b05,0x768999f68d1ff262,0x4e0961506080e203,0xc85448c7ea0c6b50,0x4b51d0329ae60c1d]:=by decide +kernel
theorem a51:Q 816 [0x4b0,0x94101c403a8320fc,0x18d6a1933ae60350,0x1e9cf86928693306,0x25080e20385463e,0xfa831ad464b119d4,0x598c99d7306054b8,0x334f8a582bb44d3f,0xb469bf9312704b0a,0x830203880e0a8928,0x7d418a846751d032,0x9ae60c1d0a0000c4,0xd2f8d09bc49cad99,0x8500057689a3f1a4,0xc49c04b0a830517f,0x101c203c8665bf8a,0x891efd418d6a119d,0x4740ca6aab7c183a,0x2b66628002bb4698,0xf8d2624e2b6a2b81,0x1e7c501e0aeaafda,0x34bfda34d7c98938,0x150e280f0423bfaa,0xa9f6a99f881c6893,0x94cc500aed1a5be3,0x49893840e0961515,0x1e394c7c52ff101c,0x203a1c334b7c48eb,0xea0c78ea096a3a06,0x53554fe0c1d00162,0x6b10005aae2e5ee1,0x7a16ab8105b5d408,0xbd33d56c679d0b03,0x80589ac45a5cb45e,0x2d3bc05aae2e5ee0,0xb55c08b6cb45ea04,0x5e99eab625ce8280,0x31343e3426f127]:=by decide +kernel
theorem a52:Q 832 [0x10e6cee0c,0x1186f307236c01ba,0x806ed80f4309c04a,0x10aea0382b830015,0xcee0ae9874ab8573,0x9443156dad608db2,0x86e08eb1d5d183a3,0xd56c8f546e29c7a2,0xb6a2b8a97279fa89,0x1be22960af2d135f,0xed1a87e4c49ca87e,0x5ba7be3219d0451,0xac9e3e19d497f054,0x394144fc2a0c101c,0x40706543257d41ba,0x1f0c9606532b5f06,0xe8296ad8280f524,0x9f82bab3f689adf6,0xaa0f8d3ff127144f,0xc418a8b9c535f032,0xd248f8a834ffe464,0x329958fea8307011,0x5ea3bf23c79d1e38,0x6f033d7c0f23225c,0xe81c74947f23fc64,0x6744b9191939c757,0x5faaff19d113c973,0xa4eff91bf20674d5,0xfa9efa649ca66100,0xaed1353e3498938,0x12c2502593b7c2a0,0x644f946b508cea3a,0x6535cc183a04b09,0x45ce0964ebf15122,0xfc54774f82672454,0x746535cc68e12ce9,0xf913e1aa5742cc20,0xc04a096133854643,0xfa831ad446750329,0xa8830e812c250407,0x101c2a069df94233,0xa8d6064ceb98306b]:=by decide +kernel
theorem a53:Q 848 [0x27b85ee32,0xf704386577f8ae5d,0x51fd4dbf84c49cb5,0x1fd5856eb514a737,0x287283a8adc75db,0xe0356e380e6e2560,0x6acd86270f40439e,0xe104392e11b0b88b,0x2b80f2b4b36be13,0x1270b0172e1005a8,0xb919c2c2f1f505c2,0xb6ba82e7117a0ea,0xb633ce89ee17b8cb,0xdc21c12eff915cba,0xa2fa9b3f0989396a,0x2fab0add6a294e6e,0x50e507515b8ebb7,0xc19dc1ab71dae039,0xb895819b0c4e1e81,0x64500f205e3e514e,0x577306066d830267,0x875100030b80677,0x4b4d8f81d2726340,0x5aae2402c240b55c,0x1203a0cf41598280,0x7d0a0c015db057d0,0xd4138248101c2a09,0x5c418d6041998cec,0xf419e805848016ab,0xa42f42d57020b6ba,0x8117a0eab633ce82,0xe700012c50451500,0x26cee018136c7023,0x37f706ed8036c379,0x561b81e86da742c0,0xa25b00b242f42d57,0x122db2daea045e83,0xaad8973a0141710b,0x230671589c48580,0xc2712b055b72279d]:=by decide +kernel
theorem a54:Q 864 [0x6f0496,0x18ce0b803338019,0x6d54df7381c98d24,0x2000c6c607260938,0x4ce12b815020d903,0x81300870b810e6c4,0x39ee068756a9c3f0,0x9824e0286280ea00,0xfa28bb5f514f5743,0xa9f514f4406ad830,0x10e7b998043a84de,0xa707c9824e55cb59,0x5ce510c7542e011a,0x7580e9fe3dac60e8,0xf55b231bd629c7a0,0x21dd7f940ed5a97,0xe4c1272a5f978e5e,0x39443156d55808d3,0xac1d5fc7ab58c1d1,0xe88f56b47a15d995,0xd9b6072ba807901c,0x2bbb5f74be0c5e3e,0x15d315f45efe015c,0xee18efa04399ccc1,0x70000601dda6ffc0,0xe4c12749982e3333,0x8185c00cee030776,0x9bdf0393049c31d7,0xfca1c40fb527d312,0x7a93e1a806003abf,0xe8fc47591a68f51,0xf5c0469e8b02a6e1,0xb2433858a77120,0xb01b9c45e83aad8c,0xf3a0565e40a01e42,0xf1f16ae106ad85cc,0x18cf59b633d66d83]:=by decide +kernel
theorem a55:Q 880 [0x1bccae2cd5,0xc7caea577b8eefd5,0x9fcaf57fd1800ae7,0x7057d480ccce1700,0x6170185c19577c01,0xdc3afe71fc9bc127,0x19c200b8209015cb,0xb8cc2e951c2f973,0xabe717c98d31f305,0x70bb2e18ee1383bd,0x73fadfe15f30f30b,0x81cae3be80ee7c34,0xc309cee0f404fa19,0xdc09d1a7f30e9fa6,0xf127469f2be75cff,0x4e8f89b434bedfae,0x3fb5b7d3127921ca,0xf2570d6ffdad7e73,0xfc9b6b6f831ad7e0,0xc0236387bfe0011a,0x6475a7c305721df6,0xfd67fd39bf58fc9b,0x51a7cae006170036,0x80cfc7597c9824ea,0xc7e1b619dc19dc32,0xb81e87587e3139f5,0xf811ec6986d86d86,0xd86270db0c4e184e,0x189c1e862703d0c4,0xe1a61e86cd3985cc,0xc0c4fb7c9ceaffb7,0x3397f56feabf824e,0x200bd5df0412000a,0xe28e727c0e77aabe,0x3556fc36c33b833b,0x865703d0eacfa16f,0x9f5f811ec6986d86,0xd86d86270db0c4e1,0x89c1e862703d0c4e,0x1a61eaabfb677aab,0xedbddb3b89ea9f81,0x547ea7f8dfee0027]:=by decide +kernel
theorem a56:Q 896 [0x503d60b,0xc712bbd5f1d5e396,0xf79627ca2571d5ac,0xd34b988f8018dc,0x1e828ae0b63fd30b,0x5abd3fd5106a46a2,0x13ab60ae143b1be5,0x71d50b962fcb13e5,0x57ff1d533ab8e00d,0x34b978e3d1f0f78e,0x7aad8a61e828ae0,0x5b0fe982d6f3ff54,0x415d5ee39c7d751d,0x43a8dd74178e2f1c,0x4351d956cb0be0ac,0xd4872bcdfd510660,0x48ca2708eb0160fc,0x11d6008f4a378ca5,0x73d5f0d6b0d418a7,0x21ed81f2bd7ff46c,0xc01e5f80034f4afb,0xe57bf2f1ca218a81,0x1a7585acaf3f18de,0xbfb8c1c0232def2f,0x1cbc728862556046,0x1b85ac78bf1c1c02,0x31ee438dc87367b9,0xb3dd4308c7ba31b8,0x47b1ea31ba3787e1,0xb5ad1a71ead71d77,0xf06a1e86001e2fa3,0x6388e0e008eb485d,0x21031dc001b55d7e,0x30393049cae396b6,0xd4aea255c2b9d557,0x1cc4ab853bff15d3,0x9f015def5715f40,0xa20c53d5d05cd5ee,0xd30019ce2875d,0x7e47542e39c28c8e,0xa99dcfd3ca55c06c,0x38069ae81b6e714c,0x3d8ca0d4c750629b,0x3dce51b300000d3d]:=by decide +kernel
theorem a57:Q 912 [0x10e6721cc,0xcae08726f147589f,0x5038d010ec3810f9,0x821df8fab561fd40,0xe4c1270010efbfca,0x76ad85f26093808,0x7066c0006d583f50,0x3937824e97f3e87b,0x3be103b6c0f936a1,0xcae2cecef968edaf,0xfe074da1a5f6f81f,0x6ccfa624e021ecdf,0x940ed5afbe4c1271,0xe2b821d426f57bf,0x503824f66fc2b800,0xc57cb55e7e303b41,0x272d6149aa65ac15,0xea370b33e57c3fa,0xba2a87543ae96b14,0x1b574b58543a8dc0,0x6980b33e0c40c01,0x1b1c3dff0008d323,0xd2d60b2feb19449a,0xa605951b95f7c15b,0x7d532bddfd51066b,0x657eb0b27eb23ea3,0xaa972def2c5f96c2,0xfac0f8ead616a5f8,0xc11f7b7ebb7bcc4f,0xd0cf8aaa4f8abdc6,0xbbfe96b051062d5d,0x5cd46ea03800003]:=by decide +kernel
theorem a58:Q 928 [0x119c64ce325a,0xdf0c865677c545cf,0x137c672ea3b64f2f,0x931a0008715d45aa,0x777c260938143280,0x3eaa30a36aff5745,0x4350d5b463300067,0x701b630384c1270c,0x2b966fd36afc76ff,0x49b45701e22b9dc5,0x2002b8a386076931,0xa0043e6087817ea2,0xd597f53b3e4c1275,0x25c050c14ae5126b,0xaa038571f5d2c09f,0x46ba2b1ac6a37460,0x21ed4f940ed5b2be,0x4c12721c2e0043c0,0x3f515b4bed5b27e4,0xc127cc879b4feb68,0xff6c8fa624e5ab94,0x705a5f5a3f02a1d,0x46e526ba803ebaba,0x2a87543ad0fae843,0xb621db3f9f021ca0,0x709bd6f7824e043b,0xe021dfbfab563fd,0x40e4c127959ff15d,0xe063b801faf81b5,0x637e30393049c870,0xb859ff059df10efc,0xfd40e28eb62fc98d]:=by decide +kernel
theorem a59:Q 944 [0x1e00b820b84960a,0xe0b815c0b8a3b9c0,0xe77b7be34908063b,0x818ee00dab77f181,0xc9824e91dc660bb3,0x3380c7791dc0300e,0xed3e3e0713db9f04,0x9c34e61748ee057c,0xe46456b7ecff845d,0xf273b6fedccf6f93,0x49ce7173b6ff23a,0xa170e755ca738ce5,0xd437b9ca07539f31,0xcec39516fc535d33,0xd56dcfd3c53cf455,0xc2b9d5571cc755b5,0x3a81dc755d6aeda,0xae576cab9ee15167,0xc535d33df15f55b0,0xafaa37ab8a657d00,0x439ef39821e2bfab,0x56d7d40e4c127157,0xae7555c731d5c3a,0x81d40ee3aaeb576d,0x17aae576d570a8ab,0xe29ae99df8afaad8,0x57d57bd5cdcf8a65,0x7d1570ae728e7d71,0xd56d6b5adc755dc7,0x55e36cab86e0469a,0xe99cfa3d56c8f546,0xe29c7a2ae15ce51c,0xfae3ab875ad6b71d,0x5771d578db55c08d,0x35d337f47aad91ea,0x8dc538f4870b821c,0x63b800dab67ea07,0x26f049d99dc15c2e,0x570ee0230b81e30,0x9c08a3e1a6da6184,0xe770009cee18ee1e,0x810e1748ee0b5be4,0x38256d8fb54f5f93,0x49d9b1cb19ff35b,0x63f9ab314d9eb396,0x5d995e7301e40767,0x13fc181985ccf444,0x8ce0b896b7c8705c,0x4171087911999d26,0x70bdaff69e9f0393,0x1a01e005c2090015,0xc05c69e7f0393127]:=by decide +kernel
theorem a60:Q 960 [0x15d117d74fcf,0x9312788be0ae43da,0x7f9b8ffa7dfee9f9,0x36c93f669cc2e057,0xcc646e8f8969ff9d,0xc5f6e67d7ee7fdcd,0xf049d20ee0b9982e,0xc34df0eed3ff,0xe0713dcbf049c050,0xca038b572e9453d0,0xa3727f57454350d5,0xb5d2ae0ae7555c59,0xe1eae5a5f15572b9,0x573dc2d5d227c535,0xd34bf15f55b15c2e,0xaf7abbcf14cafa8f,0x32be62cd68fcaea5,0x77b95d4af57243fa,0xe3fae2f95f4693e0,0x573b8629857d43b,0x6c39ef27bebdf733,0xb861c21c37e6c3ac,0x9687c43b0f9b0e10,0xe90bf9e8d1fccc05,0x438a03a803e828c8,0x3f51ac406a370655,0xc15ceaab8b3c3d5c,0xa0715572b957c381,0xc2a40f8d6a375ab8,0xd17c57abab615eb2,0xbdc1f61c3dfa79ee,0x770b806e7701ba3f,0xf9df4687e1dd1e65,0x71332b81c57501d4,0x7d038c83f8fbe0c,0xb87e1a0f80b83e2b,0xd65ac1519fc574f5,0x740a872803e9197d,0x7574415d5ee0d570,0x573aaae398eab650,0x3b8e555cae55cf70,0xa8c7e29ae9abf8af,0xaad857d56eae53c5,0x32bea41dc173305c,0xc2e063bc8ee0180,0xeedab81c4f6ffc12,0x70e7539c7767a771,0xce067aa98a7381aa,0xe01a6a0efaad877d]:=by decide +kernel
theorem a61:Q 976 [0x3,0x3808496670467539,0xc106f0a0b8744b33,0xfdcb214c7414d747,0x644e5121403c816a,0xe20d5b141819eb36,0xc1aae0ae7555c731,0xd56ca07555d4ab95,0xcab9ee15287c535d,0x35df15f55b0afaad,0xd5c532be802c2400,0x16ab8b97b85e85aa,0xe0416a045e83aad8,0xcf3a00b091697169,0xde02d57172f705aa,0xe045b65a2f5022f4,0x1d56c4b9d010ed80,0x43c9df56a81d6eaf,0x93049c00052c0a2a,0x214b937faa0735c3,0xe81645d5f1530b58,0xb58a5a351d956d64,0xcfea88cd70ecc052,0xc300a0000031be80,0xb55c480584816ab8,0x91ce03a0cf400087,0x3dc192d5407e1304,0x9c0b2059144a29ca,0xea83066d83010e7b,0xb310e12137aa01f2,0x6093824808b01d41,0x16574831ac2a0d99,0x6119d9e866338c45,0xf0572d4fa6e4f8fe,0xfe9368010e17010e,0x2ba8b54fdf84c127]:=by decide +kernel
theorem a62:Q 992 [0x1bc21,0xd4400de10f221b60,0xdb00dd58c1c0182,0x1deed872b210e1bc,0xe95f0e7390db06d8,0x6e00603757307066,0xc770ceedfdf33677,0x6ef0f8ee138ee087,0x7bb643ae60018ef5,0x57c000c0439ddb59,0x138230de60edddff,0x236c01b81b606ed8,0x6270c2719e006f1,0xb1dc271dc0439ddb,0x5100697033b80032,0xe4054b1c4e011d6b,0x751380356d806ad,0xb0313ab683857a0e,0x2d86d857bae15e18,0x3857ce44e32c7138,0xf8eaa7e00062bd,0x37bd39871cc731d7,0x3777faf76fc08d8f,0x5aa8f823ae5b08eb,0x8db2375fee2f710d,0xe06439191e38b623,0x78db163cc1dbbb3e,0x2370465cb1eb54ff,0x234c04d9dc0302,0x371638119bfb8376,0xc019bbafe1b8184e,0x9138052c0c4eaf70,0x51388e0e276ba89c,0x52c0d5b6a2701ab6,0xc309d201b7277018,0xaf08faf237463746,0x9862706dcb601b72,0xd80c4e184e0a402a,0x8b2b831ac20c67a,0xcf4675847382b6c7,0x73071d54c08c4e8,0xcb5d15ce77a9be03,0xd52c032d740f5743,0x1387a02ca2402c24,0xb55c1203a0cf400,0x203820381cc06b0a,0x84670e8a8304a61d]:=by decide +kernel
theorem a63:Q 1008 [0x900db915e06,0x9c8af08faf30746c,0x7ae3ebca6189c1b7,0x2d81a72586dcb606,0x9c89c309eecf8627,0xc270d30ce072e21,0x2599c081c90cfa07,0xe757fc4e8966785,0xe48ca63a67b989e5,0x39d0285c080034dc,0x36c1c0ed83de5f,0x1270ae38570b9400,0x33b801b6b038dae,0xf1f93016cce030f1,0xc4e060e11e896062,0x701e8960313884e0,0x7a22794e742015c4,0xc77abbe006774,0xb502f81da27bc3e2,0x4e05375021700030,0xb800ceead3381da2,0x7bbfe24e1cebe0c1,0xc277030ce84b0307,0xa8d6272f86754ab,0x7e110e29005402a0,0x6d844e00f41d600,0xc0c1c21c371562c7,0x86e283de5f04603,0x76c06006e6ef1f8b,0x1c5780341c7709c7,0x709c7709c779d138,0x402be89dc0069867,0x70003d915c189232,0x2000c370627001e8,0x6b4ab71d5b8eac7d,0xf5c741d74b58ac7,0x5ac7311382f1c055,0x9f003e3830136770,0xc08dc58e0466fee,0xddb006d86f21381,0xe86da74010e6cee0,0xc11b1c3798391b60,0xdd40376c0c4e1e8,0x61381bf97f8b6876,0xc1bd8716e44e01bc,0x875183821c1be6f,0x78aabf887510ea29]:=by decide +kernel
theorem a64:Q 1024 [0x5b,0x9dc069262982185,0x46b0a8540094be02,0xb960597054101c20,0x1d406b3f831ac908,0xcea3a4865351d060,0xb6030f1c4e060e1,0x1e896062701e8960,0x313884e07a22792e,0x740321c8ce8f1c0a,0xe232e740e2b2f88,0xf44b08cbeb8e91e8,0xd725ce9402b85cc2,0x6f103b46f3f89387,0x3af830709dc0c33a,0x12c0946b1397c33a,0xa563f108704a0128,0x5400db089c01e83,0xac003010e1b81b1c,0x21b8a0f797c1180d,0xdb01801b9bbc7e35,0xc1c01a0e3b84e3b8,0x4e3b84e3bce89c77,0x8057d13b800d30c,0xee0007b22b831246,0x4400186e0c4e000f,0x435a55b8eadc751c,0x70f5c741d74b58ac,0x75ac7311382f1c05,0x61f003e383016c6f,0x3f803011a62d8b61,0x89c01b62dcb62271,0x9c01819cc7194dc,0x17096d81122e7474,0xcee2744b094fe1a,0x63a07a22794e7402,0xd84ee0349314c16c,0x430a8d6150a80129,0x7c15c9801bc6cf73,0x67bb8e22bcd8439e,0xe6c5460e04392f22,0xdbdc00572e402960,0x30238389d44e2960,0x189c0184ea13dd9f]:=by decide +kernel
theorem a65:Q 1040 [0x25b0cc0f3875,0x24d88ccf2582383b,0x607903b1c0e1199e,0x40e46678f6331c02,0x77498e9d12c04759,0x72eb8e819dc4e896,0x3ae4b6c740f46b9,0x173a04b692d25709,0x13833bb7d180cf40,0x21cced81e4cea49b,0x1185e4b046376c0f,0x21b81c8c6e6c2f20,0x723ae3d8c1700b60,0x1a8a6106a358a820,0x95fe0ae082432588,0xae2a12b412b7c2bb,0x54104864b51d05b1,0x5095a0957e15f415,0xd41c83196e452290,0x667254f832c039b,0x84dedf050e2a095a,0x1ae7e0a4aaf5f8cb,0x45a4600ae566b7af,0xdaa81fc684c90646,0x4b4d71f0c8c99c32,0x74844b2e050e2a2,0x12a2971933a8e854,0x32adfe288b92ca46,0x48535b7c1933866,0x6ef8c844de9f08b0,0x115ea320e84b0430,0x25854555afc4a25a,0x8a4258bd3e0457c8,0x7233a25830708eb9,0xd14c569f11e89623,0xae0ed79d1d8391e8,0xd7283a73a165c10c,0x5404ad000a1fe0cb,0x7a094fe0d307a0c]:=by decide +kernel
theorem a66:Q 1056 [0x1bdea0965fbf19,0xd81f512d415030a,0xe55fbfaffe1162c8,0x402ca08b16bef812,0x8bf3e2972c0a4162,0x822bc40585045859,0x92eb5efc00525f9,0xf022be43912e40c1,0xc46670a70715e7c8,0xcb047078fae1199c,0x48c892323307aefe,0x19057bc64ce32191,0x480a07533b36c29b,0x2d6a5811d6b5808e,0xb10bc81d55a3029b,0xa810b80196030b82,0xd81960ceead3381d,0xa27befe24e053750,0x2970032c061705b0,0x33bab4ce07689efa,0xf893805848016aba,0x42f42d57020b6ba8,0x117a0eab633ce804,0x941d3a258462726b,0x9d1d033b89d12c07,0x5c963a07a1d725ce,0x802c25b00b5485e8,0x5aae245b65b5d408,0xbd0755b12e740248,0x3396d808cb9d1d03,0x3b89d12c075c963a,0x7a189e4b93602d8,0x9dc03d5f3f044e30,0x708f45316c5b0c4e,0x3d12e5b16e5b113,0x884e07a1d725ce80,0xb627700f57c7c183,0x8c1c23d14c5b16c3,0x1380f44b0db16e5b,0x11381e862794e741,0xbc6ceed9dc4f7bfc,0x37ebc1dbfb80027]:=by decide +kernel
theorem a67:Q 1072 [0x10eb,0x3bea07a3edfbf13d,0xa417096d808cb9,0xd12c0c4e2744b018,0x4f3a3a07a22792e7,0x400b37ea103b46fc,0xf8d1271224853667,0xc19338666ef8c844,0xe802ca080162c853,0x2c597f5042d44dbf,0x1d2c116d8cf3a059,0x14b4c2cbfa83166,0xbfea8a8e86151d0c,0x5b66162c84016504,0x2c593f504a26af8e,0x96053a2c59080594,0x1162d95f025180fc,0x52e58148000593f0,0xb33ff5403a488905,0x3647c193386700f8,0xc82137ffc0165040,0x162c842c5babe042,0xd44cdf1d2c0b69d0,0x59410058b210b16,0xc7f80b6a262f8e96,0xeaa76fef8315d90,0x58df0261f919600,0x8f51ea31b8028b17,0xf7c53a05fbf0b62f,0xe60feac8515c142c,0x3151d0a0589f2b80,0x165141c4165bc0b0,0x464b8b07e230b11c,0x1c45ab23d16c679d]:=by decide +kernel
theorem a68:Q 1088 [0x663b8,0x8728015c2e28d2c,0xe371f9302b2f20b,0x9c8b63e506ad8b98,0x319cdc67acdb33d0,0xc1c05412c3a240c8,0x80e1cc12d4182703,0xfab155a98e936050,0xe44b515b8f6bfc06,0x56039b89581abd0c,0x4e1e89ee17b8cbdc,0x6443866d6f8ae5d8,0x1fd45df84c49ca5b,0x314002bb4504f8d2,0x624e04b128203880,0xe1512d5fa831ac2a,0xab1d1079830745a,0x7780b55c5cbdc588,0x584816ab8240741,0x9e8016a7d420768e,0x3f1a24e53b800b4,0xfea103b4700fb470,0x2f893801612d80b2,0x42f42d57022db2da,0xea045e83aad8973a,0x59414b96164588,0x58b4bea0a5cb513b,0x7c42c1548150e005,0xa5f04e9f2850e143,0xa9206464b9192d36,0x8fc3232670c81d20,0x84a1d67fe73fa81f,0x6fef9324e1eb813b,0xa4c74e896023ae74,0x53031389d12c0613,0xc84e3a07a35c8b9d]:=by decide +kernel
theorem a69:Q 1104 [0x664e,0xc88c6e8c2e0b77e0,0x232c011ea31b802c,0x7588b4c02c8cb08,0xb4c16a270185ab62,0xdcb62270b03d56e4,0x4f3a010e770cdbdd,0x4ae2708db46dc659,0x19bb73e036c36c06,0xd86d86d8189c184e,0x9809724b053dc000,0xcce92c0ed2f06fb4,0x49c060df1603ac45,0xa65a602c8cb08b4c,0x16a270185ab62dcb,0x622703d513c89e74,0x9706f6b8bc17e12,0xed96f2cce5adff80,0x278d979cd2cbce6,0x766101e5995edbf,0x841e627a33e1ccb0,0x60cc4e67acf59816,0x9ba810b800185c00,0x6775699c0ed13e09,0xf1270140ea6766d8,0x5365ad4b023ad6b0,0x2333ad6217903aab,0x46010e676c0f2675,0x24d88c2f258231bb,0x60790dc0e4637361,0x790391d71ec60b80,0x1650d620b2de0582,0x325c5b3f1182c678,0x8e0e3a591eab633c,0xe801bc6c7709c770,0x37821ceeda88034b,0x819dc001972115e0,0xb627700f478e089c,0x60e11e8a62d8b618,0x9c07a25cb62dcb62,0x27109c0f46b92e74,0x5ee27708af0c8723,0x3a3c71838c1c5b11,0xbcb62c796c58e047,0xa29c6c711e8d647a,0x35ca73a0debbc6ce,0xed9dc4e2bc037ebc,0x1dbfb8009c75c065,0x3705c25b60448b9d,0x1d033b89d12c287f,0x8658e81e889e4b9d]:=by decide +kernel
theorem a70:Q 1120 [0xa5975101c203,0xa8b87e10635e6106,0x3313833d119c0180,0x8f40006586d575c0,0xc4e06ddfc0025c64,0xa004b91804b9ee50,0x4b847aad8b5d2896,0xc3303ce1d4936233,0x3c9608e0ed81e40e,0xc703846679039199,0xe3d8cc7025849010,0x1c101c0e60358542,0x3387454182530e80,0xceab8a588672cce0,0x8cea73820de14170,0xe89667fb964298e8,0x29ae8ec99c0a0e29,0xdc1d16c0ab08f40e,0x1cdc3a8396b0339,0xc14db4c74ebb6c38,0x876e40de900de46,0x6f901bcf7481bd2,0x30e3a47b1b68ce71,0xd00b091697016aba,0x42f42d5712972dae,0xa045e83aad8973a0,0x4b692c92d2570913,0x833bb7e443319c9d,0xb09002d57485a5,0xc2d5712045d6119d,0x5b19e44e04e648b0,0x1d2570913820c331,0x9c1660c0b1c901d4,0x12b8831ac2a0ccc6,0x767a0cf40e690101,0xd412b8831ac2a0cc,0xc6767a0cf40a6e0a,0xee38019dc561c16c,0x1b5ce07689f07f8,0x9380c1fe4b9b1dc2,0x71dc04b90ed94ee0,0x19dc0c4bdbdf0003]:=by decide +kernel
theorem a71:Q 1136 [0xb37143,0x82e69783f141bed,0x1c47ed127280f015,0xe5d1f570be20768,0xe27f68e1ff127312,0xf8a83e13b8186742,0x58623f1515621f18,0x7fc33aa5cff08871,0x707e908c3be0de87,0x6c1bd8706f913806,0xf021d2ea386fc10e,0xdf3997c5737c43a,0x8e07d0ea29016c4e,0xe033bce8f1c4e089,0xc60e11e8a62d8b61,0x89c07a25cb62dcb6,0x227109c36c1e889e,0x4b9d00873dcdbdd6,0x44e08deed86dcc1d,0xbc13e46d80db96c0,0xdb06dcb606270613,0xa6059b8100cee000,0xa5e66ea6703b4cf8,0x67da24e02d99f0cf,0x89dc06779d1c2fe2,0x7c2be0c1c60e11e8,0xa62d8b6189c07a25,0xcb62dcb62270c4e0,0xf444f29ce80ded9d,0xdb3bee3f13e13fc2,0x3e83b6c76e0fd783,0xae5f80dffc04e04b,0x94101c4070a8972,0x7d418d6150558e86,0x535cc183a0a40541,0x165710635841b32c,0x233b3d033d025825,0x4070807501b8fe0,0xc6b24233a8e92194,0xd47730186703e0fc,0x44962599c081c90c,0xfa070e7717c4e896,0x67ea3e48ca63a6fb,0xecf7313ca73a0a40,0x54116570635841b3,0x2c1d67a19d612ae0,0xae7555c59b697281,0xd4b2aae572ae7b85,0x53bf14d74defc57d,0x56cb6b857d56eaef,0x3c532be9570573aa,0xae2cdb4b940e2aae,0x572ae7b85539f14d,0x756ae379f15f55b0,0xafaadd5de78a657d]:=by decide +kernel
theorem a72:R 1152 5 (p [0x439,0xee104392e11b0b88,0xce15dee501e5abb4,0xb42be131272b6662,0x8002bb4509f8d262,0x4e2b6566140002bb,0x4508fb4714f93127,0x314f822709dc0c33,0xa12c08a358c0be19,0xd52e9f8843848728,0x40b4dd4085c2810a,0xe17052e05701ead3,0x3a0ff312fe1df127])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d4 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (s a12))) (A (A (s a13) (s a14)) (A (s a15) (A (s a16) (s a17)))))) (A (A (A (A (s a18) (s a19)) (A (s a20) (s a21))) (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26))))) (A (A (A (s a27) (s a28)) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (A (s a34) (s a35))))))) (A (A (A (A (A (s a36) (s a37)) (A (s a38) (s a39))) (A (A (s a40) (s a41)) (A (s a42) (A (s a43) (s a44))))) (A (A (A (s a45) (s a46)) (A (s a47) (s a48))) (A (A (s a49) (s a50)) (A (s a51) (A (s a52) (s a53)))))) (A (A (A (A (s a54) (s a55)) (A (s a56) (s a57))) (A (A (s a58) (s a59)) (A (s a60) (A (s a61) (s a62))))) (A (A (A (s a63) (s a64)) (A (s a65) (A (s a66) (s a67)))) (A (A (s a68) (s a69)) (A (s a70) (A (s a71) (s a72))))))))
end Cp11u2d4
namespace Cp11u2d3
def R:=l0 B p11u2d3 p11u2d4 1157 11
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p11u2d3 i n:=d4 Cp11u2d4.safe ok
theorem a0:Q 0 [0x2c0e,0x37f05f1eb33c1cc,0xfa5b5cb0396072d4,0xe581c8ed72c0eb78,0xb960708e3b4cbd23,0xc8f1de9777ee677d,0xdef717ed35be95db,0x2b81af87187c78d8,0xe1c6067e195c38c3,0xd8d8f6703d9c0e1a,0xaf1b818f95c8e038,0x6372bb618dcae070,0xc6e570386472b88f,0x2ce9d9f434fb4c3,0x2afd0d6fd87a189c,0xf4355e1a61e8f60,0x2ff04b0be0f13387,0x313a358f63d8bbf3,0x896038f63dcadc7b,0x95b8f62ed4e25967,0x11e2747b97698bbd,0xb3a63b9f6cf448f,0x29ce8cec1e033899,0xcbc1e33e7c719e74,0xf26701c6701c086,0x619e419f6e10af06,0x619c42764ce25857,0x16cf417cc0afc019,0xc33d12c019c4b19f,0x3e38672cce05be10,0xaf13a25c86711298,0xecf62593a35ca79e,0x82f9adc0140eb570,0xafc750b955850ba9,0x615f8ea170ab7503,0xa81f8e072cfc755b,0x8ab7503866c42e1e,0x891d5b0c23d5b01e,0x40e02bf1266e7933,0x99ecc1e56f207903,0xc81f36e40f985db3,0xdf2580f9b72580e5,0x9d57b3ee4b33d9ec,0xcfb9ef39ef34e74a,0xfdcf657ec57d9ef3,0x2dd3ccb7dccb74f3,0xd0053e0bc81c172b,0x813f82f985c04be3,0xb82f9e81c49985e4,0xce67b2670bf9d257,0x1bf661792ccf64c,0xe66679017fce4047,0xf300bf9d2b802fc8,0xf0afb203f305cce,0x40661b301e4047e2,0xbb61a80e1819c8a7,0x39015cce9ec15f53,0xdb363c60b860bc60,0xba5195c087d2678c,0xae03fe67a93399ca,0xcec808c6e8c07006,0x7c0008dce0bb6376,0xc6ed85db0385c077,0xcee17107c5c08ff3,0x85c0e770007fa0f0,0x3adc0e7bc0e23d6e,0x37e76c0fc76c8fe7,0x3be9df40e570395c,0x6fc38c38c067c32,0xb87c78d8e1c61ec6,0xc7b381ece070c779,0x5c0e18ef2b81c355,0xe3be2e18ef2b91c0,0x70b3f6013f0037c0,0x13f67d0cabc007c3,0x55e1aaf07a1aaf0f,0xb0d5781e86abc355,0xfdc0f1ec02fe0960,0x3f6e3070cc7233a3,0x58f63d8bb015f1ec,0x7b01e56e3dcadc7b,0x12c4b0027e2cfa24,0x7b391c7b0b3f6b73,0x5e3a59f448f3dce8,0xf6011f0407830798,0xe46b9d1ac7b1ec7b,0x12c071ec7b01e56e,0x3dcf6b700ff0006f,0x96723ce891cb3f6b,0x7538cbb538ec8f72,0x11e33d85fce3b671,0x1e33a247002fc4f5,0xf38f34e60f9ce7b2,0x6795ba56f207cc47,0xace988fcc47c973a,0x70013eb3a725967,0xd9ecb3a73dadcd7e,0x73dadfcf674e7b2c,0xfa007fb385f32df4,0x7b002f8066393388,0x1fce8d63d8f63d8,0xf62ed4e3d95dbcc0,0xf25bf9c4b01c1760,0x3e2cfd8973a358b,0x388f9ec4b94c7457,0x2e744476bcf6575b,0x95d32becbbd976a7]:=by decide +kernel
theorem a1:Q 16 [0x5bf05b9c167c33e,0x96d72d4e08ec3cb7,0x3deeca708e0afe3b,0xd2d4e23bb61fda65,0xe9de97170ba617d0,0x157c00a7e12cae32,0x19d0f60a891c0203,0xc25c8c822cae2a0a,0x84b67a0660a3ef70,0x4ff1038f6207104d,0xf6c12fc4b01caed8,0x81e5b103ce81c04b,0x13395f3919d1ec12,0xc0efc0dfc4b2b81a,0xf8c8c84b102ff919,0x191d933880f2bcbe,0xfcf2f82be802a27b,0x84070127c0bdc407,0x10e08b2ba31eb812,0xc3d95f34891c6754,0x48e0a84b67a33046,0x7046790a896016c4,0x7101c208fe21c12,0xc10d180a84b51d01,0x5f5448e02b8581c0,0x59557099c45a5c07,0xfe002c070b045f71,0xc5cb600b71c08bac,0x16a045e9cea4719c,0x7b1d33e8a5cbbb95,0xc3a23712e742bb31,0xdcdb00e570db501c,0x87901c4ae087e181,0xd43e3a8657146b9c,0x8a6938a62be802be,0x95c48e9eb3ed981d,0x9f61465723c899e3,0x2bcbefa39d91acce,0x5cf398ec8237ba80,0xe08eb0067e0234d1,0xe82312cd22096c40,0x70b380e33da4ce00,0x59fb1674c6740057,0xd4f6a6d2ce58e099,0xb880e2c88107d267,0x10d1c89232294c67,0x526719ec00570473,0xae23ab5ac9a96d8f,0x55bb5623a91c152e,0x581ffa979c882d6b,0x5ad623ac556d752e,0x36388eb5ac235603,0xdc12c4ce10ea05da,0x9c4b3621dc710b9b,0x1ec5da9c4b01cd9e,0xe6c48e03885fb12c,0x7b02cfd8f6dbb057,0x136c7136f708750,0x2ec0e7c7b137d86e,0xb3b63d8b63d8167,0x5b8bbd96c5b96c5b,0x17619b06474e9eed,0xc1db03bdc0f7db7b,0xb6f79bb1ced4fd81,0xdb031fedbed6eec0,0xfd81dbedbed6fdb6,0x8bdb03b67bdb03f7,0xa0736b7ee8e5be84,0x9b0b88736f70e544,0x96ed790b86e439be,0xc2cedcadc43b73d8,0x59fb95b866d56f3d,0x86dcb72ecb3b603b,0xf04b1638438e4674,0x6b1ec7b176073e25,0x80e3d8f723716e46,0xe3d8963d81674c76,0x5da63bde86abc07a,0x2470ddce889e539d]:=by decide +kernel
theorem a2:Q 32 [0x2b,0xe62cd447fb980b3b,0x607901c0d1f59db1,0x1c095f00033fcb3,0x85c1674cef815f53,0xd8197e2be95c447e,0xce95c1766f766070,0x6314729cc7a66290,0x602301d185c40702,0x4fc04667011a647a,0x8cce17b840e012bb,0x39d51eb80cdf115c,0x67b19d50221d9cbd,0xd4070247c541b350,0x33f8a80cf420c3eb,0x872d4ea076dd4b52,0xd4b52d48eb5e6197,0xf2671def54327cb6,0xba81c18fe18be187,0xe0c1f00bff5ce88f,0xe4417bfa0b7f54ba,0x81d40ea0754ba81f,0x37bc81c056f851f8,0x47fa8a8eab6503ff,0x838f8a6ba67ab37c,0xd3cf54dcb390bdf1,0x96389140ecc2e203,0x882efc08df4a3912,0xb9217919100057d9,0x5e417485cf85b9d,0x754d7575d78d39d1,0x2daa5f5dae5baadc,0xb9c8960b7f0a071,0x181c4b52c0717aec,0x708bf1196a58037f,0xc65aa5fae5be3560,0x3dc043f62975100d,0xe157e10fd896738d,0x600379b3de4b7f38,0x91c071afb0877bcf,0x62ed4e59dd815cb9,0x76a7000378873697,0x510050f806f10e6c,0x2ea003790edcb624,0x76d1796736738f6c,0x386d80f26fce2d80,0xe2ec0cb976c3c01b,0xc0b81c2e16bfe70b,0x3f05cee2e16fe7ec,0xe17041e7bdb03f6,0x7f381c0b70eef38,0x81c163e0aff16381,0x2bc72215bf3a3d71,0x76157e3d80e3d8f6,0x2d8f6576f303cb63,0xd8f63dcadc7b95b8,0xbb9d5be8d7de9c59,0xc47c8f7298e8ae11,0xf2247ed4f3a2472b,0xa657d9d9ec5b054f,0x80a7f052f8438e7b,0x10a3f9d1638f63d8,0xbb0a1f1ec071ec7b,0xc6e5703cf6378b8,0x91c071ec7b16755f,0x3d891fb91f298e86,0xb7ee756fa227ee8e,0xc47cf62479d1238,0x6987b2ef65d82bf8,0x8f0384ff84eff613,0x7e133e12fe12be12,0x7eb7091f08ff08df,0xd63845ff607ec0e0,0x89fec0eabe2e23c0,0xeb78bf6077607bf0,0x6bf5bf60cbeb74fb,0xd2af087f5bf610be,0xb7d041faaf4d57ea,0xdf56e0bfe07081fc,0xcae7747678e41ffd,0x1803efd9c0759c07,0x16741f6701d675b8,0x80e00f7e00b3a6b3,0xe82cfdace981674d,0x676ced9e7bcc0e07,0x9fcc0efe0ebf195e,0x3073f2bc657cc1c7,0xcafa06ffcdef981c,0xdbf670395dbcd6e,0x395dbcc0e57edb3,0xdf981c2ce23d5783,0x5f9672395f735bac,0xfdd9d3b3eaceb72b,0xf65711e5708f4caf,0xa57d2bd1cafa5711,0xfdb0f10381a7c025,0x78e7b1067f9d1eb8,0xf63d8f63d8b63d95,0xdbcc0f3db67bc4b0,0x1c1760cbe2cfd891,0xe746b16711f298e9,0x5ddce891cae995f6,0x5decbb05df018fc0,0x2578e747af3d8187,0xc4b025ace47ce5dc,0xbb53891c1760bfe2,0xcfa35cf6258b388f,0x94c767b123f60bbe,0x57773a2472ba657d]:=by decide +kernel
theorem a3:Q 48 [0xce0719c14baf,0x298966719e0ce049,0x4c4b9019c03c678d,0x8e19cb01c20fe234,0xc4b094c4b234e3eb,0xa375c3d7c66c72bc,0x6578cae07cc42fca,0xf195f8f985c082f8,0xb385f32cb3f1f30b,0x8b3adc47b0f2b81f,0x30388f03e6b711e5,0x9c2f981cb3f1eced,0x95c2e5711e572395,0xc23c3cfcae11e571,0x1e03896109f041fc,0x3070cc7298d73d8d,0x5c7b01c7b1ec4b1e,0xc7bb3882f8f62470,0x1c0f607ffd9c8fde,0x9e56f6794c6b9ec4,0x8fd87ef9674c48f3,0xd891e53b3804fcf7,0x6755fdc8f903840f,0xc90bcf5f38f3933e,0x69cc1f3933cade40,0xf25b880fc81f311f,0x207cc23d87c81e7b,0x1c07ff967ef34e7,0xb0b3a73dadcd7d9c,0x47ace9cf607dfd9d,0x3ccb7f3e7de6b715,0x7052d6b573a8c629,0xa8dc55d40ea07511,0xd17a9603b8ea580e,0x576d57144761ea5a,0x88e1fbe2ce9a8dd4,0x8ebda85c07dfd9d3,0x5a38f657ec53ed35,0x1b97170ae9f69a8d,0xc532b803fc81c1f3,0xe27ae66e7933e667,0x983e7b30795bc81e,0x40f207cdb903e611,0xe7be4b01f308f0f3,0xf92c072ceabd9f72,0x5e7dc979ecf659fb,0x9ef3ee7bcd39d2bf,0x73d95fb9ef3d9ef3,0x2dd3ccb7dccb74f3,0x2df4b0383dfc161e,0xbe7399e0e67d2dae,0x5a9cb0396072c0e4,0x745e581c1e7eb703,0x84791e3bd2dae471,0xda65e9de9777ed35,0xbe80f1f0580e0b50,0xeff172b7163a0701,0x614116972eee0b14,0x3afc08b4b9ce2e42,0xe202fea04b33822d,0x2e25ce921791ba73,0x8f39cfb90edfce60,0xf2dc85c074f8b3f7,0x259676e42f9addb3,0xdf2b7cfb6c0f3dad,0xc0e2cfde7dcf6b70,0x3e6b711e59fb9ecb,0x3f79ee65ba81c1d7,0xeb575ac2d6518c75,0x46ea4701d40ea470,0x1d48ea07523a81ec,0xe1d3ea07523a91d4,0x8ea47b3aaf009f81,0x6723f7a71eece3ab,0x472cfaa83c48f67d,0x39fc01cbe12b871,0xf8a7b09633a17ba4,0x18be2a2b70095f34,0x85c25813fe0ae609,0x62a033d119c4387d,0xee1bfe2071ec40e2,0x1bbed86df881cae1,0xb3ed86bf881e42ed,0xf9c4b01e740e012b,0xe721710c7f0cdf0c,0x3f9d111e02c7c2a7,0xc277c64642e25c82,0x81f079f90b8960d,0x3fb791d2bcbefcf2,0xf82bec85e418fc2e,0xb7e0520c1f1513d,0xc20381abe110f9a4,0x2e203815fe146358,0x259d3da891c67544,0x8f98258a80cf4467,0x81c20702578d3d8,0x4b194d4740545408,0xe08c6e2038137e0,0x39f91968d3008f4,0x2581660bff1500b6,0x101c21a7e181c65b,0x501c0a7f13346095,0xc545ce2a05763857,0x5b8cf6a24719d512,0x382be85ce17b840e,0x1ec12ba39d511380,0xa8a80231ba80e052,0xf808dce008f4059f]:=by decide +kernel
theorem a4:Q 64 [0x2,0x3ab5ac9af1dab593,0x563aaddab6d11d48,0xe2a5dce343ebc728,0xcff8677c55b16b5a,0xc072d60391d6b5ad,0x6a5813ff231b846f,0xe3ac115f8c581bfe,0x30cdf87b0ccf8960,0x3e778c1c307087ad,0x42ed4e25815bf10e,0x4755b891c5da9c4b,0x1c7b1ec0795ba1c,0xf2b712380e247ed,0xe471ee7b1ee47b9,0x772b759dee167ec7,0xb0cbf8258657c331,0xc8ce8d63d8f63d8b,0xb17df95b8f72b71e,0xc4b12c09ef8b3e89,0x1c4b177e790b8f72,0x171ec77bd0b3a6b7,0x4c74b3e891e539d0,0x464fc578c8f8c1c7,0xb0c7f860f31c8d72,0x1ec7b1ec7b0277e5,0x9c8e048fecfdcadc,0x77bd1ec7b01e56e3,0xdcf6b700ff1ec77b,0x91ee5dcadc740dbe,0x16777a31bf07ec0e,0x317e313fdc1c61fc,0x617d6e183f83f6a7,0xec0e0acf89cff6b7,0xed6eec0fd8c0f80e,0xb761fd81d6e7bfb0,0x3f7a075bf6b7ed6e,0x203fde83eff6b7ec,0xb7d099c7b0bff826,0x7183cc7225ce8d60,0xbbf3967ee4b7194d,0x6e98f63d8bb17df1,0xee56e3dc96fe71ec,0x9bf9672e7448e59,0xd31def6ceb719d12,0x3ca72ef497bcdc67,0xcf5c17bf10e070bc,0xf90f075491e42e04,0xd7c875bcf79cf659,0xfb6e4bfe56f9addb,0x61f3dadc0f9f72b7,0x44fd0e079ed6e07,0xccde623d676e556f,0x3de65b9ef9ee5db3,0x5b8f6177f0407830,0x798e445d7e746b1e,0xc7b1ec5da9c7b177,0xe795b8f60131f2ce,0x479d1239677698ec,0x8f73d8f72985d31d,0x9ec67448f2ef497b,0xb7f791ba46e21d6f,0x307cc0f22e7ea95b,0xc85c43a0f21d6f3d,0xe6b79ecb3b72b7cc,0x47cadf395be6b76f,0x303c90781f311eb3,0xa0f9ef35bcf659c8,0xf996fb996e2e3e16,0xff16df1bf616bf16,0x9f1badc59fc597c5,0x8fe0e012ff10781d,0x6e20f5bf9fb5bf6a,0x3d6e07ec587d6ec3,0xfb5b9efed6fdadf4,0x715ff15df8d4ae7,0x7239123056fece03,0x82b3f6701d6701c5,0x9d6e203ace83cb39,0x1d6723816711eb3e,0xace3becea472ce47,0x59fb4c5359f459fb,0x1674cb388f0b391f,0x676cf3d967db381c,0x55fc557c54feae2a,0x3e33e314ffb38537,0xc52fe3149f147f14,0x5fb3c6287e283fb1,0x89ff84f7c4efc4e7,0xece4701ece07b389,0xbf80e135fb381c26,0x7f6703d9c4c7d078,0x97fd9c0f67121f23,0x88cfd9c47d9c8e12,0xdfb3a7da767009fe,0x8223e095fd9c47f7,0x6707ffa767db3aaf,0x7bf06bf59f6cf47,0x4a7ecfa127fb3a7,0x67006fe81c497d4a,0xe77472230123fb38,0xeb380eb3f659d6e,0x203ace83c0243e05,0x9cb4c5359f567ecb,0x3f62ce982ce4759c,0x47967da3cf659f54,0xe11ff015cea23be,0x318e846fd48ea075,0x3a81d44792ff503,0xa88ec3d4b01caeda,0x81c511c467ca4752,0xcb3ea8dca23a91d4,0x47539674d74572c7,0x568fdc5c7b2bf63b,0xdea847d1c532be88,0x1c22fe060e2671cc,0x9ae7422be3d8f63d,0x8f6038f63de6227e,0x3dc96ea3c7b1ec04,0x47cb3f73a247176a,0x7496e94d6e98ed9c,0xb74a63b9add9ee74,0x794e5de810ff0670,0x1c67110df19f311e,0x33c8cf26701c6701,0xc0ce12433c833edc,0x1109f0486710207f,0x2599c24ce3576601,0x7e0be61f3e670f7f]:=by decide +kernel
theorem a5:Q 80 [0x10e6c2e19b0ba9,0x986e0ae6fb0cd85c,0x2ceb76c36f303b60,0x70b3b61b61b61b60,0x6470f436c070db01,0xc31dd48e18efa2d8,0x7afc07a7c331cf62,0x3cff3a358f63d8f6,0x2d8f63d86372b81e,0x7b01c48e03859c47,0xf7298ecadc1f6247,0x9d1ac0fb123ce891,0xc34c3d9769cbbd15,0x7012c4b283a23715,0x71ec7b176a712c07,0x71d5796d5705da9c,0x4b71d41d11b8963d,0xaf60f6298e8f63d8,0xbb4c447d1ec3aa37,0x14e741e5f03c7e12,0xc1338f0f867b0ce8,0x7b096151512380cb,0xf84b045ffe4322ef,0xe20abfa89412d474,0xca6b98a83a1dff1,0xddf1dbf1038767c7,0x5fc757c4b01c7b13,0x380e3a7e3a3e2079,0x1cff5b8e6f881e74,0xe096393e38be1b5,0xf08d9f86afe4469f,0xe747b12c4b057fc5,0x57c645cf2125f11f,0xf102ff9338805ff6,0x4445fe4679103f1d,0x81f079f19148047,0xf40258545419bf08,0xe0e5f831be20384,0x790c8b8f882bbea,0x8c6b0961ec1ee6cf,0x2a24719d5123a825,0xa8e8194d73460e88,0x78393e04b04cf39,0xca8b9c67545ce032,0x7e203880e0e3f840,0x790c8b7f808a9fa8,0x9412d4741ee6cf2a,0x24719d51238194d4,0x1dfd183a1607038b,0xe0058738ce35963a,0x67d14b8687c0580e,0x70fc16ab8b97b80,0x2d57022eb02f6e1c,0xe338d5fb61e3a67d,0x14b96a75022f4cf4,0x46e25ce801e0af19,0x1f12c070af11c1f0,0xaf13380e9b807c80,0xf6c5b7c03c4b12c0,0x95c547c645cf3a24,0x72b9dc03e403d31d,0x1fa133ce722e79d,0x173c899e41794c2e,0x98e81d7c57d1a3ca,0x7201fa5cef2c0e58,0x1c37fe581cb03867,0x96073bfdcb0382c3,0x3c00fd2eee2c6f7c,0xe706efc07e86e7ce,0x73380f33a65e877d,0x3bd1cce99df460fd,0x8dbf8b6dbbb41e32,0x3a0f29f698ec1f44,0xe1b5f0321c8ce8f,0x1c60e2071038c1c0,0x79eb881e46e20702,0x9fe23d1ac234fae9,0x8e91e8d729ce881c,0x5b3381c12fbdb8ca,0xf2338ca6174c744,0xe1b3f04b338c872,0x3c79d0cff8c1c40e,0x30712c070bdfc607,0x9838dc5afc40e053,0x7c8cb9d1ac8d3ed3,0x1d039fa3d113ca72,0x83e8973a6ce19101,0x87f901d203a1d203,0x886c7e73169f0297,0xf2146b9caae33dc8,0xa633b9c8cf6ce734,0xc4ae8e42474e848e,0x4ec63d862078c7b4,0x7671aff91338c8c1,0xe3b38d6fa39d0c6b,0x38d5fae6e707671,0x1a5fd19df0185f8c,0x7460388c6e0149f,0x234d1e8469811ea,0xd6471a9f56d55ad6,0x4761ea11d6311ea2,0xaf6bd5ac34fe2d6e,0x7178e1a5f1d56d6b,0x5ad6b11c075ad4b0,0x1c60eb58050fd1ea,0xb6469f69aea3ac53,0x33a6ba3aa37561c9,0x33a433070183f901,0xd203aa5458fe4646,0x8fc141f147212531,0x9d499c67b139a632,0x33d95d1cd9c9d27b]:=by decide +kernel
theorem a6:Q 96 [0xb038b6dc01673,0xad6019f42dae0059,0xce24002c17160b8b,0x3f3e230b08c5e82,0x2db19e755b0fdf85,0xac523a8fcf8c63aa,0x37503a81d46ea075,0x1ba81d48e03a91c0,0x70c6ea07511ca472,0xce9ae8f60f546ea4,0x752381eaa0f1ec35,0x5e3bdead1c8f4714,0xc3d1ec3efe025899,0xe6391ae746b1ec7b,0x1ec7b17725fe2580,0xf2d8f73db67bc7b0,0x4b12caeabcb3973a,0x358963dc8f73d8ca,0x63a57238f72ed31d,0xef4aeb719d123ca7,0x2ef4e74ef00faf9c,0xe038f673ab9d2f3b,0xce795b9ce3a581ce,0x289007c7ce70aae0,0x90b8817f8079ceb5,0x72c117f0e833d002,0xc738ce1169701603,0x81f3f05aae2e5ee0,0xb55c08bac161ce3,0x38f63a67d14b96a7,0x5022f41d11b8973a,0x1bc9896d506f20,0xdc531d0006f10e08,0x37940e230381bda,0xe25958702671ae30,0xdc115f2801ce2890,0xe761e073855704f6,0x3d8f6223e8f63daa,0xe738f63d888ea238,0x7b0e8cc2e9d00012,0xe4388aba2f003dfe,0x970b3b79adc7b55,0xc04b8227e2ce2d48,0xe3d95fb511c5703d,0xc043f7387663dcf7,0x9ee93633ee7b666c,0xf76fb6fcf241e07c,0xc479ee875b9b920f,0x51edf7241e070b3f,0x73d857ef3dccb700,0xe70513a2371cec3c,0xe701c39c7b1ed573,0x9e56e3d8f63d8bb4,0xc447d0aae27448ea,0x2387b14c741d51b8,0xa72ec0e1f1f05d5e,0xb33c1ccfa5b5cb53,0x96072c0e581c8e8b,0xcb03adcf7960708f,0x23c2df4bbb91c769,0x97a77bdc5fb4d6fa,0x2ae16b28c63aa37,0x2af23d5701d40ea0,0x7511c7bfd5771d57,0x2bb6a071ef311e29,0xf69ae91f54470111,0xfb3a6ba3d95c7546,0xe478b857d57b8a65,0x7d0170219f625ce8,0x99c05c7b1ec5b1ec,0x7705e4b7f3896038,0x3d8cfb12e746b127,0xb0bcf62ed4f298ea,0x7b9ec7b9d123e69e,0x7b2ed3977a07b7c0,0x6716c171dc05c071,0x9c0702e04330ce02,0xe08f5f890ce66919,0xd3a905c6ae0ae00b,0xe88ce20b88ce095d,0x182e92d9ea4b0151,0x5008c07501c1e9f0,0x11a61d0b038b6d,0xc01673a0e019d30b,0xd0058a0ce0016738,0xb05c6703cfe230b1,0x18b117a08b6e539d]:=by decide +kernel
theorem a7:Q 112 [0x140e24d,0xf148e24bf2d6518c,0x7546ea4701d48ea0,0x7523a81ece473ea0,0x702ce9f69aea91d4,0x8ea475238f767249,0xf5d23e8f7671d51b,0x967d541e29d9f548,0xeb5a81c48fe122f9,0x6b28c63aa37523a9,0x1d48ea47b3921fa9,0x1c53ed352380ea47,0x503a91d40f67237f,0x5038523826ff674d,0x748fa3dd9c7568e5,0x9f55078a767d0974,0x5f59ae8bc971bb6a,0xc1eff2381c8e0711,0xc26bfd91c143e1de,0x6beb8bd6d75dfb8b,0x8dc0f5a2e077c5c3,0xbc25d17d6d725cd7,0x45ed7241f1bb6ac1,0x1d772381dae07099,0xff647044f80779af,0xae2fdc5c6ff701eb,0x8b81c3bcaed95c8f,0xfc38c38c8f7c32b8,0x7187d95c8efc3d8d,0x8e239f11bfd9c6e5,0x76c31b95d5795c8e,0xabcf780263f67eec,0xe46beabc8cfece9d,0x9f4355e0fb0d5787,0xa189c0fb0d5787a1,0xaaf0d3ed30f432af,0xd0231f1bb6376c6e,0x76c8bfeb138025f,0xe83c0e83c0f17038,0x82f874f8de2e1bc5,0xc6e0701df171b81c,0x1dfa71dfa3bf40ea,0x7116fad5d6b08af,0xcb594631d51ba88e,0x453ea4701d40ea47,0x1d48ea07523a81e,0xce83d40ea475238f,0x76712df14fb4d748,0xfaa47288e095fd9d,0x3ed35d1eece3aa37,0x2cfaa83c53b3e95d,0xb2b913f87187c78d,0x8e1c644be195c38c,0x88fc3d8d8f6703d9,0xc0e1aaf1b910f95c,0x8e0386372bb618dc,0xae070c6e570b80e1,0x91c25be0094fd9d3,0xb3e86abc8e10be1a,0xaf0d3ed30cabf432,0xaf087f07a189c32a,0xf0f4355e1a6774c3,0xd3dc87fc43bed8dc,0x86fdbd1b94f6c867,0xdefc7217f107c5de,0xedec5db8bbdd47aa,0xf083d341fa41e471,0x27f6f5b8b820fd57,0x91d355fa55e0857c,0x580e084fc05aa5c5,0x82e19c00584805a8,0x837c81fc0671480f,0xd233920b9c3a0cf5,0x45a8b0847d45a8ce,0xe64e88b01455875,0x1c00082fc8d347a,0x100f80119607107f,0x82dcf87033a9cb03,0x96072c0e1761fd81,0xc2e7bfb039653847,0x1fff05ba9c8e76c3,0xdd8047ea81c41be0,0xa5882fd5cea413e3,0x18ea8dd48ea07503,0xa81d44753a9603a8,0x8ec3d4b01caede60,0x71447085f52d4479,0x1ea58f6a3aa37523,0xaf6a475ed6711e29,0xae8f6572c77bd563,0x97171ecafd8ef7aa,0x11fe72ba657d2c0e,0x207f05b9c817c33e,0x96d72d4e581cb039,0x6070bb0f2c0e173d,0xfd81c23842fbbf3b,0xbd2d4e473b61fda6,0x5e9de97770ba617d,0x503880fd6aeb5810,0xf94631d51ba88e3,0xffea4701d40ea075,0x6d40eada81caede6,0x7523a91d447085f,0x5238a7da6ba47d05,0x9c478a6ba3d95c75,0x58e3d95c7544795d,0x32be81fdf039d5b3,0x9d5ce039ce03e6d9,0xce3a58155752ccc7,0x381fbf555d4b332d,0x5cb1915d02b85e47,0xdfc03d68e17a3b3d]:=by decide +kernel
theorem a8:Q 128 [0x11784,0xbcef6c8bdb7b9759,0xae47039ae4761e07,0x35c8ea701db8bbdc,0xe471ef0470adff6,0x47055fb658d97e72,0x39ef2af5038a6fd6,0xaeb585aca318ea8d,0xd447299f52380ea0,0x7503ab6a0756d40e,0x576d40ea475238f6,0xa4714fb4d748fa28,0x5c59d35d1ecae3aa,0x370afaa23c532be8,0xf6297f012c4ce578,0xe46b9d1ac7b1ec7b,0x1ec5dc97f89603cb,0x63dcb62580e0bb53,0x8965755e325b8ce8,0x91c4b1ec59c8f298,0xe95c23d4e3dcbb4c,0x77bd2b8478ce891e,0x5da73aa4755dc755,0xd6afc7295f55cae5,0x27eab8e8afd2ae8b,0xc2b9d5571cc7570e,0x4751e24df5247f71,0xd5771d572b91ffaa,0xe142afe29ae827fc,0x57d57b857d57b8a6,0x57d291f03d5c0fc7,0x6bd5c0fc728ff6b9,0x46fd5c0e517e513f,0x57038afd038a07f8,0xf57273fe3d5c9afc,0x4b7e2bf6af23c7ef,0xeafc722df1ebf155,0xf109f0ebfd0a9f09,0xdf035f15fc7113f8,0xafe390ff8af01bfd,0x1c7511cb572a0f18,0xea8dd40ea0752380,0xea23c8f56e3ab71c,0x31bb8e059d35d523,0xa88ec3d48ea471ec,0xae77287f285f1def,0x55ee4751e3d8356d,0x81ab6c530f540e47,0x3ab7581d48eb5a9,0x1d6b1283f0c53fc5,0x3ed35daf540e281f,0x511c271f28863a25,0x3f503a922f80ea97,0x503aa5d40f18dd40,0xe0457e0a6fc6107f,0x4d74137e8f55b23d,0x10efc69c7a38e2d5,0xdceae3895c755eea,0x7503ab71d48e03a,0xd5f8e4ffeadc70c6,0xee38a4752394297e,0x29ae829fc1ab6d78,0xea471ec355e3a2bf,0x55b239ef0356d8a6,0x1e95791e55c0e23a,0xb8c9f7c3638ef7aa,0xdd74715716aee728,0xe63ab875ad6b5568,0xbd6b01dc755e36d5,0x75ad6b08d35d052f,0x80cfe3d83eab75d1,0xc8f546e29c7a27bf,0x7381eb7393cf93bf,0x93afc1f5cf477381,0xdce4e7e271fabb9c,0x4b3e03f5ce4a3f58,0x1eb03d68beb0391e,0xf918fb9c0eac7a7c,0x527e0e9d7a225f01,0xfb590df80f4c067f,0x471c2d5d6afc712b,0x8eabdd40ea0756e3,0xaf1eb6bb8ea4701d,0x6afc726ff0c6ee38,0x291d48fc791e147f,0x14d74133e0d5b606,0xadbe390cf8f619dd,0x57f2f1d15faad91c,0xf78a61e95745e55c,0xee3ad6e3ab9eb26,0xdf0afcd8e3bdea85,0xeb29e15726bf2b8e,0xae75abf1c731d15f,0xab87503a81dc755d,0xc755caedaae1428b,0xe29ae825fc57d56c,0x2beabdc532be815e,0x838203c45711f2f7,0xf3a357103881d071,0x6d070af0c6e15f3d,0x80e24715e4d3e059,0xfb1267f15e4cbf29,0x8e8257c1f624715e,0x4c7f3a3581f62479,0xd1e3ca61ecef7a2e,0x39ef8dee23c987c3,0x6eb03c6470c53fe3,0x25ff2392ef86c78c,0x8e1b1e34fb4c3d63,0xec607cc96fe30caf,0x992cf95f32b88f97,0xbf2be8649ff181e3,0x3c6dc6078db8c0f,0x1b71adc070050fe3,0x4e3d049fa3d8cee1,0x11fc7a217f8d311e,0x9c7a0af038578101,0xe215f2571abb633c,0x4b103a0e25a0e15e,0x1d60afab8af257f0,0x2141f94c767b1238,0x237c1e8d722bc48e,0x2bc957c0f478f22b,0xc48f2987b3d86abc,0x6e07d1ba6de8df45,0x3c6fa29ec74e6fa3,0x703e1d47894fdef8,0x7251f7be1eae49fe,0x1b81c0dc0ec7c381,0xc0deb13ff045f8c7]:=by decide +kernel
theorem a9:Q 144 [0x67db99c0ef715ef,0x81dee577f870385c,0xae7cce070b81cce0,0x719c56fef7c395af,0x85e5efcce1733f9d,0xee677b917f99c2e6,0x70b99def870b9f8b,0x2f885f876f9ef577,0xb85fce17d00503a8,0x5f30bb6556142ea5,0x8573ba85c058fd40,0xea073b81caf98f1d,0x56e285d40e07c756,0xc42e1e891d5b0c77,0x51dc097c95bc8de5,0xb91b821c0f2567ea,0x95bc85e5b90ba1d0,0x7843ade7b2cedcad,0xf36e483c03ff311f,0x2b7cdb95be6dc907,0x8b0fe6076c0f988f,0x95b8875bcf659c8f,0x9ee65b82ed8ddb1b,0xb6176c0e172b1f3b,0x85c41f17023cf785,0xc0e77041e2c3e23d,0x6e367bdb03f1db23,0xc8f3be9df40e2c8b,0xc016038b01dc7172,0xd8b1001650405b8e,0x4a03a73ab9c6710,0xb957f956f8ce2972,0xe7780afa3d8abfc1,0x2c4ce125dd73a358,0xf63d8bbf3896038f,0x63dcadc7b92dd478,0xf6038962596711e9,0xec7b9d1ac4b1ef32,0x38f72ed3177a4f62,0x4794c7735b891e74,0x48f2ed3977a47038,0xab7c67abd617ac2e,0x670bed6ebfbf3f60,0x7155ff6072381c8e,0x7ede7f607ec2df9,0x7bbded4e23addda7,0xde96fda647def42f,0x470553e2c07054fe,0x2d52e2c17003381,0x406752a3f006702d,0x4a6fc1203a0cc670,0x38a97c16e7ac0cea,0x72c0e581cb0385d8,0x79607efce581cb29,0xc2394cf876a72387,0x7a011faa07151f81,0x6b573a96318ea8dd,0x48ea07503a81d5b5,0x3a88ec3d4b01cae,0xda81d48e523a96a2,0x3c8f52cb3ea8dcbd,0xa91d4b2ce9ae8f65,0x71d51b8f657ec77b,0xd508fa38a657d55c,0x8bd5701d40eabb8e,0xabad5db45ea580e5,0x76d571d2c55c2b9d,0x5cea5d5f6e398957,0x71c537ea5d5c2bd4,0x80fc2bd5715cea58,0x57fc574163e0ae17,0x2b94bf899d5ee17e,0x9e2be8ab857394ba,0xb8e63ab8755c072a,0xe543ea07503b8eab,0xa85db45eab95db55,0xdc7523b8eae723b0,0xf71d4b23a9c7bcc4,0x78e8afd5c391d478,0x50aef8a6ba0aff15,0xf546e15f55ee17e9,0xe2995f4a07555d55,0x72d6148e52c518a7,0xaba00543a92ea039,0x4071497101c011ea,0x36c52c8d3011ea38,0x3a3007396329ff91,0x56d80738a475191d,0x50de73a779ce03ad,0x6b5aae73c63739d5,0x75ac03c403f1ec1f,0x55bad778469ae91e,0xa8dc538f40738523,0x99eae1ce722f039d,0xc715701c7394efe6,0xd873b8e33d51bb9c,0xa78aba96e7538c8a,0x6ba15f546e3dc85f,0xb538e99f55ee17f3,0x8a79eb33dd578d57,0x675aa3523a35238c,0x6670c5398f4664c6,0x20e33de301c1185c,0x4074603808f5189c,0x8eb47a8cce8d3d]:=by decide +kernel
theorem a10:Q 160 [0xc,0xe406618576c2e3f6,0x6e70c0cd2322cffc,0xe4015fb0b87c57d4,0xf6cd333d667b82f1,0x82e946572dff33ed,0x30767a91399c8c8b,0x77f390118dc23df0,0x2cdf011a647a19f,0xce33b6e0ce258c1e,0x5ce30705c67919f4,0x74cfa19fce338149,0x6ef82e9d12fb5383,0x38b67c4b57c171c3,0x82e2599d4e1cc8ef,0xc4e896488bafca63,0xa67a2e7919d39d09,0x6e4b6ff38f39cfb9,0x2d9fcc4b721711cf,0x8b3f72582cfde7dc,0xf6b703e623e7736e,0x56f9b73dadcb5ff3,0xedb03cf6b7015f9d,0x5b967ee7b2cfde7b,0x996f2b790b89ebe7,0x1e739f725abf9cc1,0xe56f217cdb95be6d,0xc96b753e6988f046,0xfe2cfdc960b3f6b7,0xf3e7dcf6b703e69c,0xadcb3f73d967ef3d,0xccb71ec5a7e0bb83,0x8bb83cc7233a358f,0x63d8bb015f12c071,0xec071ec0795b8f72,0xb71ec4b12c7b1ec4,0x6be2cfa2479238f7,0x2171ee5da63bdeca,0xdc7b90b8f729add3,0x1def4b3e891e5397,0x607168f8cfdc1cb3,0xfcb37c2e670be99e,0x17f7e7ec0e181fec,0xe17e5fd81c2e7bf,0xb03bb11e467e16fb,0xda9d6fd85fb5ba7d,0xe823f7ba385d30be,0x881c597e0258c1ca,0xf1c8ce8f5c7b1ec7,0xb1ec5dc97f896039,0x5fb6cf78f72d8f60,0xbb538965755e2cfa,0x24712c7b0b3a63b2,0x171ee5de8ef7a57e,0xc674aec7ee8f29ce,0x817010e07933a926,0xc661792d417372b7,0x367b9b05db03b607,0x93385cb27c7705c0,0x5c7d0e0790385c0f,0x9c8d85e40e15c2f9,0xee60b92376c870dc,0x8736f75126c2e1b8,0x439b2c167ec36e7b,0x6c0e59cdbdc3367b,0x963f866c0f27b962,0xfaf1e7b0bf9c0db9,0x6c0cce1e8616e1bc,0x6d86f1b61bc6076c,0xf2d8dc0e11e1b92,0x376c10e0792b7f59,0x231b88c6f258230d,0xc5afe303c86e078d,0x8e231bc81c8eb8f6,0x375c10ef76c2b9b7,0xba9986e2b9b0b857,0x360702bb79adc169,0xf43b7981db0395f3,0x36c36c0db0db0cd,0x81c336587ebc70d6,0xebc70f43d038f73d,0xe1b9b0ddb1bb6583,0xe1bb6376fce1b637,0x3b8e1b821deed88,0x73df0e372b5f5cc8,0xc37231f119ee0704,0x6376c0f186e0708c,0x6ed81c8eb8f63d03,0x9b0dc21c2ed866c2,0xe97bf5330dc15cd8,0x5c33607059d6e1b7,0x9addb2bff0dbcc0e,0xd81cb3b60db0db0d,0xb0db032387a19b03,0x866cae7d48e18efc,0xbc31dc05cdbae6c1,0x71dc17010e173607,0x933a926c46179038,0x2383b60790385c0e,0x1185e40e46178f63,0x5cdc8dcd9ee6c1,0x71dc170439ee6d98,0x5dbf3a82e936330b,0xc99d402cfe870bc9,0x59f85cac7f391b0b,0xcbdc2b85f3dcc17d]:=by decide +kernel
theorem a11:Q 176 [0x5b6e0b6dc2,0xc0e12e33a0e33800,0x12e0425c20b04b80,0xe12e33881c49711c,0x1c6702319db70676,0xdc3381dda0e7b8ce,0xa0033821c67504f7,0x241719cf710382ec,0x382e2580e19c4758,0x2316e0bf7c05a97d,0xf8b95b8b10016504,0xb524df02504671,0xd39c5ce338be7c74,0xbd029d0b038b6dc0,0x16738b19c60e3a17,0xd1d2f42c0e02c504,0x5a5cbbb802c0739c,0x5c96df8b1492fc08,0xb6d4096674c74116,0xd8973a3d8be7c12c,0x60e198e46b9d1ac7,0xb1ec5d80af896038,0xf63d80f2b71ee7b5,0xb96bf8f625896092,0x7cb391e746b12c7b,0xb391c7b97698ef7a,0x59fb194d6e98ed9c,0x478ce891e53977a1,0x6a7160382f7f0580,0xe2d4bd7c5cadc58e,0x81c2d4e0165045a5,0xcbbb858e71721716,0x2599c5247f022d2e,0xa05ffc45e97a08b4,0xb8973a16a70581c5,0x8a141c45e97a00b0,0xa08b4b8462c4b33a,0x60b39c5cf5c58917,0xc462eb045a5c4b9d,0x171219f7267cf64,0xce02f207903e6dc8,0x1c7792c07cc2ed9e,0xf92c070487e2cfdc,0x979ecf62cfd85f3e,0xe7b0bf9f34e742bf,0x73de7b3de60ba79e,0xe60ba7982fa0025c,0xe25c0e2dcf5c7b3,0x9c004b8c94012e46,0x12e07462f7e01e4,0x62d40df207525d18,0x2f3f6dcb03960722,0xf4b81c2e5e3e6703,0x85c1b722f2c8bd2e,0x17174f99db71645e,0x585c58970bcf99cb,0x3dc582e10dc09b0b,0xb6176d410dc26c0e,0x15cd85d40b620710,0xed8977fb65dbe167,0x6c5b56c4b96c36e5,0xb01c4d975f8a6e07,0xd88ee7bc05cdbaed,0x85dbe5e0bb6176ee,0xf2d85c0e3b82e021,0xc0f2670b974fb617,0x6d49368c2f207023,0x3c81d1c1c231bc8,0x5db0bcbdc07941c1,0x1e05cef02c738ce1,0xd33e8a5c5b6e00b7,0xc0161ce338f63a67,0xd14b96d7005aae2e,0x5ee0b55c08b6d408,0xbd0755b12e74016f,0x8b01c5a7780b52ea,0xf3bc5cadc588173b,0xc0584805cfe02e42,0xe2c74ce155c252ea,0x3a0ea969d2c0e2e,0x7f059ce678399f4b,0x75e5a9cb0396072c,0xe4745e581d6e7bc,0xb0384791e16fa5dd,0xc8e3b4cbd3bd23c5,0xfb4d6fa0b97c1795,0xb82e576c171dc17c,0xf4ee24330bc99f30,0x2e92b91ff8cc2f25,0x86722eff985e4b4f,0xc2e5a3f9ce8570b8,0xb2fc2b85f3dcc17d]:=by decide +kernel
theorem a12:Q 192 [0xab8296b5ab9d4731,0xd5c38aba81d40ea2,0x3a9d4b01dc755cae,0xdaae288ea752d447,0x263f167d51ba96bd,0x859d35d065f95fb1,0xdef546e5c5caf33b,0xe571d51b8a657d06,0x776839ee3382e3a6,0x7d067010e33aa0e0,0xce7b8b60382ec382,0xe2580e3ad84f7008,0xeb02333c8ce0700e,0xf8cfdc1def870b99,0xc2e6785fda9fb03f,0x607ecd780e17bbf6,0x70b9efed4e0399f,0x40eedee4c3e05bf6,0x17ec6a7d6fd808ff,0x385f59bdd9d62c63,0x1d618a731eb32631,0x608c2e4617101d1,0x80e12ff80023ac47,0xa8eb469b3038c47c,0x309f573a986f95e,0x31d180fa91d40ea0,0x7503a88fcbd40ea2,0x3ddd4b01caede607,0x144725df291d4b2c,0xfaa372f6a4752d67,0x11e29ae8afd8eab1,0xfba38f657ec77bd5,0x11e5ddcae995f400,0xef8ce038313f19c4,0xe33e6f719e4ce17,0x997f19e740e0ce25,0x88dafe6623e33c8c,0xe98ce04307f93385,0xe43387325bf01223,0x4ff23a1999e752f7,0x939c4a99a69d24cc,0x12da4071187fe620,0x395c243220cf435a,0x53061bf233c8cf23,0x3c8ce14e6617e4e8,0x4b4e1e4e71439530,0x9f48a633a0c1fd39,0xa39cf46403887101,0xe73259f0697cafa2,0x53905ffedb96076d,0xeae8bdb70b95cfb6,0xe176dc167386736e,0x2eae4afe0ce39c34,0x7e672f42efc107cc,0xe582fa2ae0a5ad6a,0xe7518c7570e2aea0,0x7503a88e8bd4b01d,0xc752c072bb6ab8a2,0x3b0f52d447255f16,0x7d51ba91d4b0b3a6,0xba305f2bf63bdea8,0xdcb8b857def546e2,0x995f44ba625f54bb,0x812e0de4b8b5e380,0x25c9ae8e92e2d740,0x9706f439412e038,0xa892e21c94fc5103,0x3fe5000378c39ce3,0xa001be437e1e78fc,0xe7100df9a40df203,0x79ee9037a461c6b5,0x166738d606fd16cd,0x706f16f01bc5bc4b,0x9ac1be4c0fc4b003,0x7a1d343ec86f68b6,0x738e803784386fc3,0xcf1fa884381e4641,0xbc4386fc3928f8a8,0x870cefa42d30bd0b,0x85e02d5b8f2603e0,0x5a9c71d16259301,0x61412cce140e05b0,0x1c127f801b691b70,0x970ce1b72fff1645,0xe9719d2bcb2de2c8,0xbd2e339b725c337e,0x672cf7160b82fff6,0xdc8bcb03917a5c0e,0x5de581cb06dc25d3,0xbc33b6e2c8bc19c7,0x38667cce59ee2c17]:=by decide +kernel
theorem a13:Q 208 [0xe70523d5ccc3,0x9c8bc0e771ce7cdb,0x39c5572b8e51ce33,0x1b8aba96322ba15f,0x5403e4c87c74cfaa,0x5b3d2c0e5edc1673,0x8c3fccfa2cc9fe77,0x992f96072c0e581e,0xae8bcb03991f9ef2,0xc0e67d038bab93ff,0x96672cce5b5ce70d,0x8f99cbd0d3f043f3,0x3ed5cce047fa4b32,0xba4412da80e1a407,0x19321f660394390a,0x3243220ae98ce815,0xfb4e848f20bc8f63,0x1ff012c4cf39c85c,0x6746b1ec7b1ec7b1,0x767bc4b01e5b1ee5,0xb12c0704b12caeab,0xcb3973a358963d8b,0x391e531d2b91c7b9,0x7698ef7a575b8ce8,0x91e5da73a0006fcf,0xef751006f9d1b19,0xec0714bc9ee21f41,0xbcd8cbdc48ea2c38,0xe887ec48ea33ad8d,0xce71d0ae5891ce76,0xdd588eacf761ddab,0x65b5c39c15ce58c9,0x60e1ce7bad67b9ce,0x7bb0ea6c5564f7e0,0x46da339db71ce0,0x711d5c663bf2671d,0xef55b2dae1ce0ae7,0x2c6475437873ad6b,0x5aae73c63739c556,0x4dbe23d56c234d74,0x8f55b14e3d66f766,0x70c77f32bc73199,0xf4afb3189ccd22bb,0x20231b918dd40709,0xe7c046e70047a8f4,0x31bfcc0e315f6657,0x8caf195f330bf2b8,0x5f330df2be8c0ff3,0x7be607b381ece072,0xbb7981cae5bfed96,0xfe6072bf6df9f32,0xc07053fe4fbe4efe,0x2cfde6595f73eb80,0xd6fd9fbb396633fb,0x7b3a767d15e5f7ca,0xfd95c8e57d2bb1ca,0xe995c03ffa57def4,0xae62fe17f3a70f27,0x3c9ce548a633b233,0xa5b919c298cce9d0,0x9648c88004ebe003,0x1cfb739c0739d3bc,0xe75ace7573a5e779,0xcf98dce71d2ce76d,0xce752ce7ccc57e4c,0xe3a17d073aae5aea,0xe3260fe239c573d5,0xc9cfd454450d5f8a,0xe833d28b565ad4e7,0xa47510629eaea8b,0x516a2ca171831dcc,0x4ee02a1c280e0138,0xf8069806000ce838,0xce3b80b80ce83824,0x3386619c43385233,0x84b33e0f1d12c03d,0x12382ea05c42e36e,0xb39c675385db72d,0xe36e581cb0385d17,0x96070b95cfb6fd94,0xe11c9a7c76dbb5c4,0x70bbb4cbd0d1f77a,0x478bf6985f400bc1,0xe01650d622d2e02c,0x716038b01c580ea,0x5dfe2e56e002d499,0xfc08bace71ec671e,0xc5da6223e9ce3d8c,0xe3d896674c74bdb3,0x87446e25ce8db81b,0xdf2ce719d4e176dc,0xb78db96072c0e172,0xedf2c0e172bff6dc,0x5d5c997c19db76b9,0xce17ecce997a19ff,0xd99f6af470ba617d]:=by decide +kernel
theorem a14:Q 224 [0xdb8caf,0xd17cef189fcafdb8,0xd27d17946fcef1a3,0xfcafdb8fefcef1ed,0xf1dbf10ff0f1f0df,0xf04ffc1e8be57814,0xf8345f0580ea683e,0x2e4cefc588005941,0x2d4a47c094119c,0x74e71738ce2687e3,0x38e97a053aab917a,0xaea683e55cbabedc,0xaedaae3bc702b9d5,0xcea58e6255cae396,0xafc728ff52c54457,0x3ab9d5ce1d3f15d0,0x6ef8ae67510b95cc,0xffc4cea58afa04bc,0xef6c8bf6edbdf8f5,0x725cd725d17b5ca3,0x7d2e076d2e58979d,0xed81d2e070e8f886,0xf877f836fdb2f07f,0x1dbf3b6072c0fc70,0x3f1c09fc19ef82f2,0x677e0b95db02e585,0xdaf9e9dc48cccf98,0x5e4cf9817495ca2f,0xc661792c3391cffc,0xc2f2673e17337fce,0x741b3e2b85c66be1,0x5c2f9ee617cc17d0,0x5db1bb6376c2f32f,0xed81c2e03be770b8,0x289f083fce17039d,0xc039be83c0eb7199,0xf81c47adc1afe6fc,0xed81f8ed91fce77d,0x2381cefa071b7059,0xce19c05ffedb9607,0x6deae8bdb70b9ef6,0xdc2edb8bab950f83,0x39b739c397e672f4,0x357c127cce5d1c17,0xd1645e02dc7172d8,0xb100b555c6708016,0xe381280e9ceae719,0xc42e663e65fe338a,0x5cb2de02be96072f,0x6e0b85e7399e0e67,0xd2dae5a9cb039607,0x2c0e4745e581d6e7,0xbcb03f65384791e3,0xbd2dae471da65e9d,0xe9717ed35be8f633,0x1f04b01f83c4ce18,0x393d99c6b9d1ac7b,0x1ec5df9c4b01c7b1,0xee56e3dcf6b72c7f,0x12380e258960a1fd,0x67ec48f3a358963d,0xe6471ee5da63bde9,0x3d891e531dcc4789,0x1e7448f2ed3977a4,0x7038cbfc67ab8ddf,0xd617ae1785cce17d,0xadd791d8791c0e32,0xdf2381c8e072381f,0xb79e470382385ca1,0x7c8fde91e2e2388f,0x23f6991f7b23f699,0x1f7bd0bd1c39c0a4,0x755d4b33d50de01c,0xead9cea1701ce701,0xf36ce7148eaaba96,0x67aa372f6a4752cb,0x3a6ba15f546e3dcf,0x63bdea8dcb8b8a79,0xe8019c67dc867900,0xce2d8ce3b80b80e,0x3380e0a0fc59c33c,0x867127b02e2585f6,0xf298e95e4171ee74,0x6bcd3cc05d3105f4,0x580e2c070657e0b0,0x1c5aa5c5c8dc5880,0xb39c58ce1b5f12c2,0xe98059410b14a07c,0x9411b3f19c740a7,0x4e722f039dc739f3,0x6ce7155c16bab998,0x39dc728e7330aba9,0x6322ba0ae01f263f,0xe01ea5b3d0005848,0xb4b8329f016ab8b9,0xb8b1d33e802d571,0x725c7e0b55c08b4b,0xa8117a0ead1c4b9d]:=by decide +kernel
theorem a15:Q 240 [0x284ea1700c1,0x6b475a3ac275ac00,0xdb04ed80273b80eb,0x56f6073e4c049c04,0xbbcf51ee4b889c12,0xe0439409715125c4,0x38b9e1c0d37d4b35,0x9f69606fe4c1270d,0x9867791dc36619dc,0x18cd2355fce4ce59,0x95cd5fda57035f26,0x24f203bfdc170ee,0x49985cee0b8cc0c2,0xf2d80c7793b80314,0x7033f0393068ae06,0x46138313800db67,0x384c049e31aaf86,0x8707184e8c2e0002,0x368d4fece0726024,0xecc0c770b830b82b,0x88c2e8cee8c6e138,0x6270036c13b6009e,0xb036aaf031f26024,0xe115e0d47c5c7030,0x52e02a5c4934ff6,0x8817f8d2624e19b8,0x2cdc99b80212097d,0xf09824e59b82cdc4,0x3d60c0069bea9ddf,0x6a797c26093b669b,0xe01dc2e0372b009c,0x67813b6677c0e4c1,0x271b7059ce19db72,0xde36e2fdf2cbdfc2,0xe8bcb9de172e5f6d,0xc5d5ca57dce19db7,0x2de738797cce997a,0x1cfe0abe67d2e8e1,0x74c2fa2ae0573ab9,0xd4b1cc7570e2ae2f,0xbf52f5f71d4babce,0xf50bb68bd4bab816,0xf95db55cae396afc,0x7295f52c547546e5,0x73a91d7b0f0f8a6b,0xa0e5f15f4cfaaf71,0xecafd8e99f55ee5c,0x5c532be80b891999,0xf30bc99f3d93380b,0xcade56e3bcadc779,0x2c2ea7cc2ed9ef92,0xc2ea70527e2cfdc9,0x79ecf62cfde7dcf6,0x1734bfcd39d071f8,0xafdcf79ecb1f305d,0x3cf7305f7305f4b3,0x45f6deae8bdb70b9,0x9efb6e17d95e0b39,0xc339b7175728ff73,0x8671ce1dff3397a1,0xc3e0a3e672c17d01,0xb709706722f2ca9f,0xc8bdb72ef2c84fd2,0xbdb722f2c0e45e97,0x385fce581cb36e4,0xb8777cce59ee2c17]:=by decide +kernel
theorem a16:Q 256 [0x1b9f80d,0xc7c2595c640a448e,0x547422cae2a3463,0xe0a88cecf40cdd80,0x4b13395f390d6f70,0x207101e25c8c881c,0x740e0966b7e6b3e2,0x595cd5fc6467448e,0x6dfeb3c4b134ff91,0x9194c76530ba6236,0xdfd2bd14fceefce9,0x5d8f29ce80b37059,0xb94c74602b6152e3,0x98568dafc4127c26,0x9396b0166e0b372,0x98e8c15ce1152e39,0x8568da7c411fc260,0x938976b8012e044b,0xaef025d8725c44e0,0x12ec38425d87022a,0x5a367f2c117c2624,0xe02cdc166e531d18,0x2b9c22a5c730ad1b,0x2f8821f84c12700a,0x581815ce02313831,0x3807580c4e1d6192,0xfbe0709824e015b5,0x71c0c0054b80ae13,0x7881c2609396b000,0x152e355f05103b44,0xd8fc260938612a1d,0x74d87c0e4c49c055,0x6770302d6b5811b6,0xa5862701b6b580db,0x16d6b113ad61d6ad,0xec0e13049c363f03,0x712c60e6c3f1c8c,0xbbac1761ec4b0b3a,0x7d82ed4e258d4fc5,0x9f46b12c7b167ec7,0x7b97698ef7b67773,0xa24794e74058b78b,0x4dc4ee9b8078ce0b,0x59082822c2b85c0,0x2b93735ff699c0f7,0xc2624e0aacee53b8,0x1852d6b5ac11b6a5,0x94b0c4e036d6b113,0xad622703ac1b7b03,0xb7b35df2624e5ac5,0x4b944508152e3988,0x2881c684c1270a77,0x51dca77018005331,0x35bf6881df930127]:=by decide +kernel
theorem a17:Q 272 [0x3adfcceafc7,0x53e19d3f81cbf807,0xfe1189c47588db6,0x706df1b673a5f026,0x570c4e3a3f906743,0xf1bae46270070be1,0x18db381c681309dc,0x39ff11cef9cdf872,0x322733e462746371,0x63c96307072fe232,0xc4707eb9c1f91d68,0xda395f5b81c684ce,0x4fce47ce3fce37c1,0xc5f9dc2e270b9c4f,0x9c3f9c2f9dfae707,0xe77eb89fae13b4f0,0x9f7784ed3c2769ed,0x6bf03b40980971b,0x1dc271dc09702b82,0x5c00cee0067704e7,0x3ed2c0e13127001,0x2ed71dcd8ee138ee,0x25c0ae0970033b8,0x19dca1379607098,0x93966e0b37286272,0x8d652ca11befac8a,0x594de7c2489bffb4,0x41a7c2609385788d,0x88d9ee6cf74dc4b0,0x9bef9b13799b14dc,0x4087911b3dcddfc0,0x2b80f4bde6e6f7ed,0x67f0384c49e6e6f,0x3e1dc2e1dc2e6efe,0x2b13f5c4e33eb027,0x69e13b4f09feed06,0x5f0393049c04b8d8,0xee138ee025c15c12,0xe006770033b82737,0x5f6960709893802d,0x58ee138ee0504580,0x1ab030b801b696c6,0x99c0e13127054bb9,0xe77a9dca7701b62d,0x6b596b23acada960,0x627031386dad60eb,0x109c313ab7b038d2,0x624e166e52c35100,0x152e398289b9fb44,0x147c2609380ada96,0x1c8815cea971510a,0xd9dde7a9619dc0c5,0x7ab6a2bc034dc055,0xf04ff09bc1272cdc,0x50d440054b8e6504,0x89b8fb44137c2609,0x3bae056d4b0e440b,0x5aa5c54552e2b677,0x79ea5867701b6b58,0x6dad62275ac34dd,0x4053f04bf09bc127]:=by decide +kernel
theorem a18:Q 288 [0x90bc85d27fff187,0x9cc727fbf1c9fdfc,0x75cf5e3ae7ae1198,0xe01e4fa3eba3eba3,0xeb8d11e0726093a8,0x5c7f3e1fbf858e44,0x7ebeb5ad6b5ad718,0x9e7ae2d68c4e8eb1,0x388fae8eb4707463,0x768fcffb0393049e,0x6e7e3e0770b89c2e,0x7dfe839dc3ae13b4,0xf02769e13b421fc0,0xe4c1276cfb7c3b85,0xcfafdb0b8ee01b89,0xfae013b4fac6784e,0x33c4ed085f039304,0x9c7d3e0063e5f93d,0xbf3d5f1e8fa9f3f8,0x207da99270a218af,0xcdc75cd4ee18ae18,0x9f356cf97c310db6,0x6195c3ccf7fc4f67,0xc7a7e079fe00570c,0xf8fda0ffe071a4c4,0x9c7c3e1eff811d60,0x79be1189c23138a0,0xe8eb11d68db6707d,0xf6d9cf77c9824e3d,0xbf90e311ecfa3138,0x8eb003cbf046d1e,0xbfd9c0e341272b8f,0x57e419e9f88c4e00,0x793e118db381c68,0x131e8f873763b4f0,0xcee0cee195c309ce,0xe195cf3fc79bf1f5,0xc3cbf23138f27c8e,0xb0c4e0c4e184e0c4,0xe189c3138313b41e,0xfc0ed26093921023,0x1391b1c078fe1c9f,0x846dcc0e0d02699b,0xa4f17cf0fc18c9de,0x439ba43ac93bff0c,0x9d8f9d1f88e7fc9c,0xce47c14e6783edcc,0x1e7c68131dffc725,0x798caf3378e632b8,0x7373adf1def8eefc,0xe77c071fe0189c07,0x67e06d077f038340,0x9a733abf91dcf9db,0xfc72737f1cc6c790,0x23ebb1ce37c8c6e8,0xcce8e0e076be8e0f,0x1971f5c1d7c0e0d0,0x2623b8427ce47790,0xee10af3705717380,0x196031dce2fc0db0,0x6137839f81c684c4,0x6e0b6573b3fcd371,0x73a6e09d8f857895,0xe6f9c8b9d3704e9f,0xce87e44e67e440ae,0x3c2e713e057abcd,0xcebfda0e3e071a13]:=by decide +kernel
theorem a19:Q 304 [0x13791bcc77,0xbb7f79339e7b63d,0xc7705c445f10e176,0xd10fe4ce6e477910,0xe17933b739cb6179,0x7b82b85d42f985d9,0x85cee883ed0a3f03,0x93049c2ab50b80ae,0x170b588c6e1580ce,0xe0dbaca7ab0139dc,0x9c77fb833b836db,0xd850f93012754dc2,0x81a80f01198ea276,0x3b4f31d42e63cc1c,0x2f283e63ac1c2e87,0xfe0727e0e6e0e6e0,0xdb688f0384de093a,0xd6a17543df3ba1df,0xa85f3439f13a1bfa,0x85c44e3f9f54dc2a,0x14fe722419f421f4,0x17f103fca80bf9c9,0xfff88fdfca3d1f39,0x1f15379f0fc7d99f,0x6fa1afa19f813fe1,0x3be4de0938a3b942,0x70ae172ab55633c0,0x119dc415898e9bb4,0xf09d537431f06770,0x6db7b0384c127542,0xff1dd43b861dc43b,0x8a3b942bae1c40df,0x19dc18ee717e0c,0xee0cee0cee13784d,0xf81c9824e0a173b8,0x2b85cee82be29dd5,0x5aa16f9dd0afc3cc,0x542b71c67833b833,0xb833b836c138eed3,0xc138eff7684cf81c,0x98093a6e0b8eea1d,0xe43ba99c2e7d7e21,0x4f8a173b8ccce173,0x9150570b8a85d985,0xd985c684bf81c982,0x4ecc270570b89c57,0xb89c6788c278c27,0x8d09fc4e84be08c1,0x38613a11f8300002,0x741bf684af81c980,0x93a6e003ba4330b8,0x9d999c03fdf00677,0x601dc6849f81c98,0x24e9ba9fcf8eea1d,0xc171dc171087ca3b,0xa8eecc2e2719e173,0x910ba9faf82b85c4,0x2eaf70b9bbfb30b8,0x85d42e7741ff6848,0xf81c9824e03d077c,0x2f870b99cfafc2e8,0x37e6701e833e82fe,0x17c385d057cce171,0x9e677ba05f900fc2,0xe7f7e7b8f3fce27c,0x173eff413f411f68,0x47f81c98d0aad6ae,0x50357baab0046771,0x5683867713b4f41,0xd58383836dbd81c2,0x6093a85d42e207f8,0x81be58c31205fad6,0xb5c6278fae2275ad,0x55808eb47d73cbf3,0x83f475a383a31bb4,0x813fd81c9824e0a7,0x7556a17ad01fc15c,0x2e2ab1180ac67833,0xb8ab067706d8271d,0xda78271dfeedec22,0x7c98093a85d42e20,0x2f858e44807eb5ad,0x7189e7ae2275ac55,0x6023eba3ad1c1d18,0xdda401fec0e4c127]:=by decide +kernel
theorem a20:Q 320 [0x913920a4123,0x2fa733fff0f57c56,0x4b2e6071a13049c2,0x2708609dc4a01fef,0x806d83640e013080,0xf1160591955617b8,0x465f14a887190a8c,0x9fdf9e9f8ca31f8d,0x90384c49c0025cd9,0xee0b00097367b82c,0x2811b0b805701e4d,0xd187da585af84c49,0xc0976cee2c5620e3,0x7f7004eebd5a2ffe,0x5d4e167e13127556,0x1558189d4207f3e0,0xcb0345df6881c26,0x9396b2cdcb3750c,0x4ea838a122dfac94,0xfdfc322965103b45,0x15fc26093860e22c,0x2580879046e116fc,0x52043c852327ebe2,0x5459f69157d40e13,0x127115fc02578e7b,0x1455f9d1eb8f605b,0x59dbce7b6fce258e,0xf60bb3f3f167ec48,0xf3a358b388f9ec5d,0xa9e531d2bbb9d123,0x95d32becbb53966e,0xa9b859b943138302,0x8913fc548a2a1024,0xb1453f68858f84c1,0x27054dc39157bcdd,0x137d59147c28722a,0x159dd598eeb98ead,0xd7f701cdc1cdc1cd,0xc1b6d0aff0384c12,0x705ee2672c439ee9,0xb844ff17bb689be2,0x6721cd8a6e17b899,0xc21e4642e2f750b8,0xbdc15c07a6af3744,0xbf6856f81c2634aa,0xd42e140d5ee16b11,0x805663bae63ab758,0xe6e2ac1c1c1b6de,0xc2afc26093853ba8,0xee53b9427284f2ad,0x816488be299cae1c,0xacd0eb870cc5127d,0xa2153e4c049c1477,0x570b9dd10fcaac8,0x8fe50f3151580cee,0xceea770139dc09c,0x77fb833b836da14f,0xe0726024e9b800ee,0x50663ba99c018eea,0x1bc061dd477e9e01,0xdc51c297c0e4c127]:=by decide +kernel
theorem a21:Q 336 [0x2801,0xca0ea001184e33c0,0xd0700313836db33b,0xe0709824ea9b966e,0x59ba862751ac4548,0x916fc421f514a1c6,0xfbe51cb9247c4337,0xc2609385247dd82e,0xc6341e1cb1db3de3,0x3714c6e018f39638,0xa2cfc88f1d050741,0xff11b1c6b977588d,0x8f2c71ad8e6f7f2e,0xf6331e5dec6c78f6,0x4c7d0bdc10ef70cb,0xdc12c02b8291077f,0x3247faa3dfb540e1,0x31274801c9dc32e5,0xee04627465c96061,0x3a0df80cb92c0627,0xcb0c272de0c4e1d,0x61b6d0cbf0384c12,0x713dc2585ee0877b,0x865ee116021e416c,0x879143865067c49,0x1bea8ebed50c7f09,0x893896f76b8522fd,0xb489f087487f6d21,0x7c6520fc4e136021,0xe4411bfc8791465f,0x89fe88be82fe875,0x10e3e5f3b1f4a40f,0xe5d1e7d1cfc317c3,0xfc2624e09b08790,0xb611ffc21e440cda,0x26f8036c558062bc,0xebcc7f860f81c098,0x938087361c821db1,0xe8fbe1c819b443f,0x6d80073706acc79,0x8ff0bff0384c1270,0xaac069b80231b89f,0xee284e33c0758018,0x9c0eb31e467e88fc,0xe13049dd7547bf5,0x69bab71d5a6e63a6,0xe5479f562ab531d2,0x9cdd30287228efeb,0xa2b8e827e03d56c0,0x73714d740f574393,0x87a475f473febcc7,0xfcdebe3d731ff376,0x3c8cfa6e9b5eb9b9,0x1b7eb9bb1d18fd1c,0x7d4f37d0897e883e,0x823f5b1eb63ed6a7,0x563e3f3aff83a75e,0x8c7daf58f2763e96,0xb00150e46ff59152,0xe207f964f6fce7fc,0x54b9440ed146bf09,0x824e513943152e15,0xe01a5c1037c284d,0xe469f1038093892e,0x24b810e4b90f1a82,0x37f8875087910874,0xbf13d9f399f546d,0xf6919fd40e131271,0x1afc11a7c3678e7b,0x1467f9d19b82ec16,0x7ec4b14fb05da04f,0x8b3f625ce8d62ce2,0x3cf5fce57e7b176a,0x71deeceee74447a3,0xd9d3b3ecbbd976a7]:=by decide +kernel
theorem a22:Q 352 [0xf0a0e043c84b12c,0x4b12d378c4f5b5d3,0x700f4dc55b5c008e,0xe1743ff0078fe8c,0x6ed256fadc0e1312,0x70b3728737509652,0xca1245fac8a5950f,0x7c32296514a7f688,0x70f84c12700a1c89,0x6af79ba44f814391,0x2d4b9b96f15c743b,0xf0196ad80e6e25ab,0x7372de1a6e073f86,0xff84de093966e143,0x9ba894b28921fd64,0xa5950f7e4a5892c5,0x297da21bbe13049c,0x28722af79ba42f8,0x1439152e6e2b8e87,0x7e001cdc1b7372de,0xd37069bb5c0e5f0,0xdbf09bc1272cdc16,0x6e0ca5944907eb25,0x2ca873e94abf2962,0x4b14a3f6886cf84c,0x1272801c8abdc4e0,0x2313a32c4e284e86,0xfe00184e953e0c27,0x6b83560c276b81c7,0xe1afe137824e253f,0x81297c2574a3f148,0x5c258522903ea2b7,0x1cc12d474435f054,0x6727f304b150ce8e,0x67a1d119c5d80257,0xce42e291becb8f5d,0xee040e12be60790b,0x896038e81c229fa2,0x4fa19f8c8c85c4b9,0xd1ad287f4e11f3f9,0xe0fc85c4b37ffdbc,0xa63a57a29f9ddf9d,0x124ffd1e532b9277,0xf6742fb2937e1785,0xe2848ffe59b82cdd,0x195072962a452c45,0x1f2c8a595a499f10,0xd5f09824e026dee4,0x39de45d704371ac1,0x1800dd0c7c1806ed,0x7037562e3fdc0737,0x4b6d2381c0989385,0x2b80289c23139072,0xd6217f803acad103,0x8137824e2848fbe5,0x9b82cdd1a5072d61,0x6454b888fe59152e,0x56925fc434fc2609,0x3890646e02313a50,0x7465808c4e465a32,0xc427f046595a495f,0xcc347c26093a400e,0x407865c80f13fdc0,0x8c4e8cb92c0c2742,0x5f01972580c4e196,0x184ed70d5b524fc0,0xe13049c498e019dc,0x32e40781189d1972,0x58184e847e032e4b,0x189c32c309cb786,0xada19fe0709bc127]:=by decide +kernel
theorem a23:Q 368 [0x4a64f886261f,0x88eb025ef8462723,0x6c437475811d646d,0xb3891fb6ce98fe4c,0x127262fc8620d189,0xc23ac130fc04bbf0,0x8e0ead260fd9c0e,0x3412725ff873763b,0x4f0cee0cee195c19,0xdc19dc97bf18dc4b,0xbf08c4e8db0c4e0c,0x4e0c4e184e0c4e0c,0x4e184ed3c36890f8,0x1da4c1274b60876c,0x43b626e436c00874,0xb84b5f010e5854b9,0xf6a88ff84c12712c,0x46c46c77363b84e3,0xb810e6c544000c77,0x4b3f0009d2dfda23,0xbe0709893cdd2d7c,0x3b85c4b3f1dc0371,0x3837fb9bfb813fdc,0x2769f58cf13b4467,0xc0e4c127056dce53,0xd4ee53b80db16b5a,0xcb591d656d6b2d61,0x89c0c4e184ed75ac,0x1d622c313ab7b038,0xd2624e115e04b164,0x57835800b2296014,0xb1f6888bf84da24e,0x23b89dca77acb784,0xee27014dc0ae1700,0x33b80c2e0b606775,0x1478381c68938161,0x7ae482c11b1c1ac7,0x3cef28b175d26384,0x75cc1d4ce07098d1,0x270dca6d5bad4276,0xc5b138cf0142e15e,0xd882b601b6033b83,0x6c1b6a36b0384da4,0xc01e0537502d8d65,0x570bc283808eb118,0x5c1ac8d8ea28fd81,0xc6893920804aff08,0xdb000c4eadcc44fc,0x26d049c09dc2eb80,0x6d86b023acaafee1,0x9c0627044e184e0,0xc4eadec0e4c68938,0x90b98e06770e419d,0xd217095fe2313a30,0x9fee0c27061380c2,0x7dde06276888f81c,0x9b412702638065a4,0xb0119692c0c4e001,0xd60db685c0e34127]:=by decide +kernel
theorem a24:Q 384 [0x1,0x4d7c573b89da78ae,0x3b8ae3bb4f15c772,0x99f95c770ae172be,0x6a63e57cc1c1c4f9,0xf00cee0677067706,0x771a287e07681352,0xff2ba96f8a57e068,0xc6e279f812f7c118,0x9c1189c01c3fc6db,0x389dfb6cea53e4c1,0x27293fc6da92fa91,0xfc6521f0d47fe697,0xd477e30c4f5f50ff,0x4e7f46378db8d46,0xfc4ed3e36e313c6d,0x9467e313c6270079,0xbe4609ef89cfa8bf,0xa8af937824e570c2,0x7513f9cc2e034627,0x2313918dc4637001,0xc2fc636ce0769304,0x9c38db030ae08c37,0xc4e06770db67,0x3b4260938aea23e,0x87cdee1c6068c4e8,0xc6e08c4e143fc118,0xdc008faf1b4a1bf6,0x703b49824f186178,0xd42fd427d41fd417,0xca07ea03e1a7ffa7,0xefa7dfc61a7cfc69,0xefe2769e46171357,0xe3eb89c4f5f4f3f0,0x47d712efc26cfc7d,0x73cbf383f234d1f6,0xa78fa77f89bf81da,0x93871b60315c046,0x1b830dc189c12bfc,0xc4e019dc062706d,0xb389afb498093871,0xb60195c9dbe18118,0x6e0cd83360c4e018,0x9c06770189db6713,0x3f693012715d3afe,0x730b80c4e9f46370,0x9abe231384e7f011,0x8dc023ebc6d272fd,0x9c0ed26093938fc3,0x63819dc19dc32b86,0x574e1f461747d708,0xc4e0189c189c3138,0x6270c4e062704c7c,0x4bfda4c12715d37f,0xe730b80d189d18dd,0x189c8c4e118dc118,0xdc00793f18db381d,0xa4c12726ef86db1f,0xee19dc19dc19dc32,0xb833b936fe31b89b,0x3e04613fdc313801,0x84ed3c0da25be076,0x93049c9afe0cee1f,0x5c33b833b8657067,0x71357d18dc2313a3,0x9fee06270c27061,0x3fdc184e0c27dde0,0x6276895f81c9b412,0x7269f86c70cee0ce,0xe0cee0cee195d199,0xc4d1f267f82309da,0x78309da78309c184,0xe062706270c2769e,0x1b44a7c0ed260939,0x337c01a5317c97fe,0x2ca65f8497da9927]:=by decide +kernel
theorem a25:Q 400 [0x2d62b,0x6ae38a7703cd5b05,0x6ca398a0015c6881,0xc6931270caf3185c,0x3011b60c4e06270,0x758189c30dc186e,0x7370db6715bf1a,0x4c1279a5f15b7c31,0x5023ac8db46d8046,0x27230dd1d6046db3,0x8acfb6cead7e4c12,0x72b4fab3f8720c54,0x4462711d60002383,0x88eb4707231bb4ac,0xbf67038d049c0a77,0x52d4ee036c2d65ac,0x8eb2d65560c4e075,0xaab6b81d622c184e,0xc4eadec0e136893,0x81c617057046da36,0x391b1c8d8e11b1c1,0xcdc00727e1b6ce07,0x1a4c127563f561f5,0x5ff90db0e430b8ab,0xbe55bf2acf862703,0x2a9f951fd517d4f7,0xd4dfd4cfd49fca27,0xf8750bf511f509f4,0xebf4e3f4dff4bffc,0xd2d7e734ddf94d7f,0x333d1f391f4d3f55,0x7f555f055fc557da,0x4c1278d54fcae1b6,0x2b86778cae1cde30,0xc570ceea5ff2551f,0x2a7fa83f81cdc018,0x9c0c4e0189c038ff,0xda2a7e07684de09,0x395d4b7f30b9537d,0x52fe3cd417e30e3c,0xe363e7198ed3e30b,0xc6dc6c747d747d71,0x1f5d1b1d1f5e309e,0x331ce37c8d8e2a3e,0x7684de09386a93e,0x3b863bfdc770c3b9,0x51fc15c2e57cc571,0x40fc0019dc0cee06,0x771a29fe07260938,0x718dc0caf18608c4,0xe0c3700062700c4e,0xcee1b6ce07684c1,0x270c770cee2779e2,0xb8ee18ee18ee2a2f,0x95c770ae172be62b,0x85c18dc033b833b8,0x19dc31dce2fc0cee,0x1378a6f81da09387,0x18dc2b832ba90fe6,0xa03e543f036c19b0,0x6270062700cee018,0x9c368a5f81da4c04,0x9c2b9dc4ea83f985,0xc570b867713a9ff8,0xa7be577bcdd77e61,0x715c2e57cc3cd4c7,0xca3fe186f13ffc0c,0xee0c2e19dc19dc30,0x5c19dc51c527c0ed,0x263438c6e0ae195e,0x697f34fdf14efca7,0x3e06d80cd8313806,0x27019dc062768a3f,0x81da4c049c1c86de,0x619dc3cc33b87986,0x770f30ceea6ff21b,0x6cc3ccae1e6a3bf2,0x9f7e15c2e00570b9,0x5c68a2f81da4c127]:=by decide +kernel
theorem a26:Q 416 [0x2b,0x6a7700c2d6b596b8,0xeb11b6a58189c06d,0xaab85e1b6b5889d6,0xb07580dbd81dbdac,0xbf93127056dce53c,0x53b80db0b596b23a,0xc1189c0db07583ac,0x4b5ac313ab7b038d,0x2624e0515eae38a7,0x7128d79ab62b650d,0x4730a870002b8aca,0xfb445cfc69312705,0x15ee7941f53b94ee,0x36c5ad6b2d64759,0x6b52c0c4e06270c4,0xeb583ac4270c4ead,0xec0e37b593f12716,0x47c0a5860a872d65,0x2d38fc428ac7fb44,0x5dfc693127145705,0x3ac0b1be03688b,0x8f834989380539c6,0x44aeb37058bf5001,0xd60581f01b445bfc,0x684de24e29ce2c4f,0xa9ce2a046c7231bc,0x61714b0587f46589,0x6ae7163a80f16df1,0xa137893a8ee556a2,0x3b8877052c15cafb,0xe146e019dc0db032,0xd426f838b5f8d127,0x115ca0a8003ac01a,0xc2fb645a7c693049,0xc014ee214350402b,0xbf8ae2b07ed1167f,0x1a4c49cae3710ed9,0x607c876f357ff573,0x90ed843cdc43abef,0xae677087ac874bae,0x604e1f02bd5d5efd,0x5e7c175f165f1a13,0x5738a77032bbf85,0xaca581189c0c4e03,0xac6b56f62c3e37b5,0x75f1272d62a5c510,0xa972a1c54b944dff,0x21c51eaf881c0693,0x12715cfc03959569,0xf5092ca1d5c7c2bf,0xed26d98c6e0ae195,0xc356ff9a5f9567f0,0x1b60c4e062703138,0x1d6062706d800737,0xda2bbe071a4c127]:=by decide +kernel
theorem a27:Q 432 [0x473ca0f94588b12c,0xce08e71574fc12c1,0x65417c14bc80a5c7,0x37f25adf3381c1a2,0x4eb37ac67978f58a,0x181747ca25715000,0x281f80634b57f070,0x3824e0635066e28c,0x6b482a5cff280f8a,0x8546b9128dda5a9f,0x9038d049d454b506,0xaae3071ae6fa972f,0xc4af19419dc013ff,0xc18a3969fe3038d1,0x270025c376c60ea0,0x4b8874bb65036c0d,0xb036c04f9f031a5a,0x5f2c0e349aab2c5c,0x9f0bc710c4b5a962,0x275ac44eb58aac02,0x7bf811d68da5b7fe,0xc0eded71fc49c175,0x9de6e7713962b107,0x4ed3c004edf381c,0x5c5f5c3f12702638,0x65a4b0119692c0c,0x4e001d60db685c0e,0x3412705c1f0ab7fe,0x218a811d68e0e475,0x84f5f023ad1b4b43,0xfd8befb7b5bdf127,0x573af1cab77e218,0xab62d623acb58279,0xf918dc987e23ac39,0x7f8dbdacff8dec0e,0x24e2ee0e2dcf8267,0x183cc7225cbbac7b,0x1ec5dadbf8f72b71,0xee4b7f38f60bb167,0xec29f6984f1f2ce5,0xce891cb3a63bded9,0xd6e33a24794e5def,0x6b6beb67eb63e5af,0xf5adf83ad5fad4fa,0xd3fade0eb4beb783,0xad1f85a1f59ffed6,0xfdadfceed3a5e2b2,0xfa77ff6b7ed4eb72,0x60ff6b74cb3be7af,0xe72bfdadfba3add3,0x5bf9c13382b9dc03,0x28000cee065a84df,0x22f7e34127059bf1,0x5b171c53b8351ac1,0x4378a39a8dc5000a,0xe2b33ed1179f1a4c,0x49c0a7752d4ee036,0xc2d6b588cb052c31,0x381d6aadae075884,0xe0c27062756f6070,0x9b449c15b7394f53,0xb94ee036c5ad6b2d,0x647595b56cb58627,0x31386dad60eb116,0x189d5bd81c693127]:=by decide +kernel
theorem a28:Q 448 [0x7b305f,0x8663919d1ac0bb16,0x72e756fa3d8f6145,0xfc59f448e3d8bb60,0x9f95b8f72b71ec2c,0xe9add31d2cfa2479,0x4e5db03fb02fc1fb,0x83b01fb00fade0eb,0xfffb075fdf1dadef,0x81d6fdadfb03adf4,0xe2b5fa8aff6b7ed,0x6fbda9d6fdadfb5b,0xa6bf7fde9eeff6b7,0xdee8eb74d6fa5e38,0xa970152e54394513,0xf21ca1d1f881c069,0x312712e8bc4b8438,0x4004b816c4bca5c5,0x61c0a8aa4b038d09,0x89389745e021c540,0x12e236c970637006,0x37063700c9bc6960,0x7049d5b1bfdc1b82,0x1c4a0376c439b286,0xe0db0007070306d6,0x70265ac2fcf802a,0x5c5438a9702a88f9,0xea2519103b457cf,0xc693127055677556,0x77030b5ad6b5ad61,0x1b6a5ad6a5862701,0xb6b5889d6b113ad6,0x2275ac1b7b03b7b5,0xf7f2624e0ae714ee,0x36c2d652c8eb046,0x27036c075896b58d,0x6adec0e34989380b,0xebe5e38862a08eb1,0x6b143fc46dad611c,0x1c8eb46ded7c7dbd,0x81c98938be7e0960,0x3f078c1c5dc1e639,0x1ae5dd60bb5f1f12,0xc5d8f659fb0a7d89,0x6258f63d9437cb39,0x1e746bb391c7b976,0x98ef7b2b71ee7b5b,0x8ef76711e33a2479,0x4e5de8b2975af7f8,0xc8b12c4e052d4085,0xc00cb0185c16c0ce,0xe13af6fb4ce071a2,0x4e2962f5f85e9f2f,0x3fa84b00296082e0,0xfa8a84b285fa8579,0x7da5b5f117ff1a24,0xeb58bc7e2f0faeff,0x9777d44b2d60bafe,0xaba3e5cbf154b85c,0x9f51512c2b4fa84f,0xa8aa5d317c7b7e73,0xfeabb7e0716e7d6c,0xfc68938014594b04,0x1767c2b3f85ac519,0x6b1696c7c40e0d12,0x728b0bafe281438a,0x5ca2bc5aca205d5f,0x1541fc28d0ea3739,0xdf696bfc40e0d127]:=by decide +kernel
theorem a29:Q 464 [0xcc078aecc36d9,0x95cee6d5b0b95d99,0x5cb0e72db18f95d4,0xaf3195ca298fe6a3,0x8d1a5f038d09851b,0x8570062ff2b60000,0x6d119bf069312706,0x2ff15b171c52c185,0x5b056cb1e6280057,0x1a2333e349893852,0xc52d4ee036cb58b5,0x88cb0aadae07588b,0x2ab062703ac1d618,0x9d5bd81c98d12702,0xd654b8a398a1c18b,0x7c0297f94b189fc5,0xac51a1d46e28af01,0x9d6fb4464fc68b10,0xf93127062bf2b9ea,0xe2a2ab8a375aca57,0x52df512d6629f2b9,0xc7315c3ad6aabca0,0xf885d4ce2175ac54,0x54ae757ea2bc647c,0x68af61ff2624e031,0x3fab8e29dc4a3585,0x4b950e2a5c5bbf0a,0xa57e874c9f28753e,0x2c4bed118ff1a4c4,0x9c15ce29dc0cc47e,0x16b29604627036c0,0x75896b58d6adec03,0xfc69312701621f01,0xec3fe3070c1e6391,0xae746b07b1ec070f,0x603967ec7b9d038f,0x63d8529f2ce479d1,0xaece98fe3dca6b74,0xe47b97729add31d1,0xd2facfa35ca72ef4,0xb2ebe2cd2fa88296,0x1707c293f8a582a2,0xc3bed1197f68b03f,0x931270a0134be52c,0xb2ebe514614b01b4,0x4637c68b02f93127,0x28a8852c0a4be2b,0x7f8a8a8b0dfb446,0x2fda2c17e4c49d6b,0x52d4b52d5b53b8b6,0xa77113a9dd6b0530,0x8f882adffafaf8a8,0xaa5c56df523f5151,0x511f0fab0cfb0bf8,0x32be313e13789386,0x35054290f8a83374,0x886ea2c2be0c46d9,0x187f6cb01f93049d,0x41ad60d4b153ba83,0x8d84fd45847e3500,0xa3fe0677018a3c63,0xbed8d807c989380,0xb5ab07f886215588,0xeb16b52ca37e0233,0x3ad62275ad1b7b18,0x1f69837fb609f127]:=by decide +kernel
theorem a30:Q 480 [0x330f8629f5,0x39c52e328b9c0c57,0xe54b82ae9f894562,0x7d454df21ca8750e,0xe7ccbfe2383e3426,0xf12732ef8cb7ea97,0x2b2cfc6a2cafe5ad,0x6b02a5f918de3eba,0xd65ac463747d7116,0x3b7f8d957c0e3426,0xf12712eebc12e61c,0x9716380025d8725c,0x7ae04bb0e109702e,0x71152653f2c6ffc0,0x9bc49c6eebc4be1d,0xbeba5c06e53c2b6b,0x88394f0dd5baeca3,0xe07026f127025dae,0xc72cce580dfee004,0x1dae638def81c09b,0xc49c18729ec39ce5,0x620fbbc083b5c563,0x77e070684cbc752c,0xc9be14431055623a,0xd4b52d5b55633c5b,0x5ac44eb58549f008,0xda1b7fed93fc2624,0xe326fa8ee593ff05,0x7289dc5e38438174,0x7d551fc592fc688d,0xaf84c49ca3b8c93e,0x2f1c57289dc14b01,0x50e56c545f50b23f,0x84de2367e3449c15,0x2e5438c8be190fcb,0x58b58651ac152e55,0xcff128a87e438496,0x9907c46c7c693127,0x56dce53d4ee53b8,0xdb16b5acb591d65,0x6d6b2d6189c0c4e1,0xb6b583ac45862756,0xf6071a4c49c05b83,0xb5c4ee0ceeeb8313,0xb85071ac23138883,0x8184ea83e036c309,0xcb7bae2dc89c6b06,0x2701b46bfc0edebb,0x1ff9312731df81f5,0xc33b833b8195c078,0x613f0b9be4758230,0x9d4ffc0db0758313,0x86586270c4e1b46b,0x7c0e349893863df0,0x572863bf318f8ae5,0xfa9efb1cfd1c357e,0xd27a43b6311f887c,0x381b6a57118dd1d6,0x231b86378c6e1b71,0x8dd6b014d7c23ada,0x1a9f23b1bf8d098c,0x47e18d7c43b610e1,0x72b8876c43962903,0x18f90ed90e97533f,0x2b19f8d51a7f1a13]:=by decide +kernel
theorem a31:Q 496 [0x1a67c29,0x6d1bea20a972a1c5,0x4b8bc3e158fc52c1,0x591687f688ecfb45,0xa5fc98938629f16b,0x2a1c54b8bc7177fc,0xaac3e874cdf0b58,0x946b0a78bed11d7f,0x1a2d2be4c49d6b0a,0x629f6b9937cbc731,0xef8ab62d6a9766df,0x45e55e9f5f9f1515,0x4bab6a58ae7eabfe,0xa256d5a4feb5eff1,0x6d6b113ad62a23e9,0xf3c3f5078fc757c6,0x91f68ff26f1270da,0x37c2b862eefaaefc,0x814b42f874fda992,0x798f0e15c4579a5f,0x95e7f5150156fc06,0xd81b60eb062bc0eb,0x1cdc1ab0787c747,0xc693049c68bf0a58,0xa586054396b29655,0x59f190a2d07ed11c,0xff1a4c49c15cea77,0x29dc0cc47e16b296,0x475ad60189c0db0d,0xb03ac4b5ac6b56f6,0x39be3498938d13e1,0xa1fc258267685f0c,0xb41f809612891c12,0xc5dbf0a8e8aafea2,0xa3393ea119d4740c,0xa6b98d1c1d17604b,0x4caf992fc2c8fe63,0x9f9319f8d7970c3b,0xe2580e15e5f01e46,0x563fc40e3a0712c4,0xb15c7d557c645cf3,0xa35b40fe9d32fd2e,0x7c4d3fe530ba6267,0xffd914b1f919e530,0xba63a7cfe783e33a,0xcfbf4794e4cf7fa0,0xa972a1c62ff0cf3e,0x52c52c328d6054b8,0xbb3e28adfe438496,0x99dfc472fc693127,0x19d7c314fa9ce297,0x1945ce152e0bafe5,0x154fc872a1c53bff,0x4caf88e4f8d09bc4,0x9cb58152e5438ce7,0xe189fcb58b58651a,0xc0c5be54b8ababe2,0x5158bf51547c8702,0x77bed338f88e3f8d,0x2624eac2b75b5d6a,0xe5ab895c55ee66ff,0x19b7d52e566bf0d4,0x59a7cadab6153fc0,0xdb0e6ebc7062bc45,0x8eefc36b33f81c69,0x312712eebc12e61c,0x9716380097040976,0x1c212e05ce22a532,0xbe58e2f813789389,0x76b8004b816c4bae,0xf025d8725c44e004,0xbb0e4b8cdc25d870,0x22a5a665f2c70fc2,0x624e6b825ca78379,0x75729edaef12f374,0xbcdd2e36f3c057b8,0xe9bb598fc0e13127]:=by decide +kernel
theorem a32:Q 512 [0x30e10e7bc8330e,0x46c3a35721b80695,0xfe0dd581b48e3dfe,0x13049c0025cd8ee1,0x38b02822c000c2e0,0x63b8276a1f69607,0x98938042402c242,0xc53b890b0316119c,0x5b685c7b7c260938,0x338660019ccc0b8,0x6701c3382d3be243,0x3c833a9c526702e3,0xa905c6af3a3582f9,0x80ba605f4200189c,0x4b008c4e258189c4,0x89c4b019606271ad,0xa1703b56ed3fe093,0x840032c4b0119722,0x712c0c4e24b12c06,0x13c96213c2f032c6,0xb685c0e13049c020,0x92c08c6703138007,0x5c96227018a53f09,0x824e6dc167386729,0xdae160708e17a53f,0x16bb84769bf1db6e,0xa7239da9fbd2f4ef,0x4b8bf6985f40a770,0x6509e55b05953395,0xc38198b4efb447af,0xc98093a807702e50,0x663ba99c018eead8,0x1803b8a38f4f81c9,0x824e6c00007749b3,0x333b30ee0000c03b,0x84de3cfe07260939,0x9a5648d580008c69,0x5c0e4c049c0c3843,0xb79cacc6dc6373de,0x47bb0f189d878db0,0x46270231bad646d3,0x4df91c0e4c1271a6,0x7ca58a5865168bf0,0x54b950e2a5c5e3f2,0x855df190922d13ed,0x11dff1a4c49c0a37,0xae0056ca580186f,0x2b62ac52c036c01b,0x44777c1a4c49c14c,0xebeebd64ffcac93e,0x257131af8b2ebea9,0x72af5f8a8ac8f95b,0x52ca5956fc0c3786,0xda8af062bc458737,0x50797c76fc693127]:=by decide +kernel
theorem a33:Q 528 [0x8,0x76d984f26c300087,0xc3e72066ad5bed51,0xfbf26024e6c01dc1,0x73cf0077481dc171,0x980033b830b8303b,0x84de3f3e07260939,0x66e0b37171c328d6,0x142152e17314485a,0xafda23efe13049c0,0x6f10e0803794378,0x101bd77896561c2b,0x62db0e2d89635a1c,0x15ae71f5f02624e0,0x738a246e039c207,0x5240e3a0d47e7385,0x5713a23773c5c42e,0x34ff14c2e98eb9f5,0x6ae58963e298e83a,0xa3773c5c539d0012,0xe044baef025d8725,0xc44e012ec38425d8,0x7020ad354f963e7e,0x131270800cb92c4b,0x2313a4b12c0c4e2,0x4b12c0613c962139,0x6f0758758b6d0b81,0xc260938400db4962,0x5808cb9138960627,0x1258960309e4b109,0xe1783ac3ac6b685c,0xe13049cad8a1bc0,0x54b887284a0768,0xb53f8131271a9fc1,0x2c4b0c1ca0e8b60b,0xb538962ec16711c5,0xda9c4b0f6a475074,0x46e3d8f62ef4447d,0x511c3d888e0ea8df,0xb8b8a73a02d89dc0,0xc0258d6046adae83,0x8189c090711381d6,0x96f6071472624e02,0x2bc4ee06012c6b02,0x357bbd07031380d5,0xb5c6b120e184e075,0xa5bd81c27db52f89,0x385b052e00054b8c,0x8040e34098938975,0xde04bb0e4b889c12,0xe087040970425d87,0x6414b6a3f6963e3,0xe13127012e360e38,0x9705704b8184b86,0x770033b9426f2c0e,0x13127563bab1dd58,0xef2776fee3b840ae,0x141c00d58185c16c,0x6da46c1c0e13127]:=by decide +kernel
theorem a34:Q 544 [0x25c,0x804b8109792db6b,0xbf1606d88ce0186f,0x2b4b213f684c49c0,0x1624001648ce016,0xa6c1f6b9f033a617,0xa2b59fa43382d4ea,0xb9c45e83aa3719e,0x74136f7043b60c26,0xcb008db16f006e6d,0xae1bc89d070336d6,0x3e0c4e0189d2d211,0xf03a4e131270162d,0xe04ba6e2c6705810,0xe01e050458570b80,0x570de4ddb0fda590,0x7f84c49d2d821db1,0x92c876c4d8600d7f,0xe043a5e43edf10f8,0x72843c82b60fb548,0x37c260938963b89d,0xcbfb88d8ee138ee0,0x21c6e2a200063bbc,0xf061700db48a3905,0xf81c2624e2589b7b,0x8b788de66deedb5c,0xf74dc4b0b5ff9b08,0x71bb62a2043c88d9,0xee7d7e015c079376,0xbdf6904f81c2624e,0x1aefc09796c58ce0,0x971adfc2097125c,0x4583edf438ce1143,0x794b6b9f69640fe1,0x312712cf717b97f7,0x11b3dd3712c2d6fe,0x6c21c6eda8810f22,0x367b9f5f8a85c0ae,0x3c9bb5afb4817c0,0xe131274cde4d810e,0xd830021d210e7dbe,0x915acfdaa407ed26,0x9382776dac7cf79,0x109c0bdc4ce10ea1,0x1e2d80185cd80ce,0xe9147201f03b498d,0x4baf2170180f0e41,0x823ad18dcc70db31,0xdd731dd731dd7007,0xd75ac0da471fff49,0xc9824e0087365a40,0x4381be421db961c4,0xb033601963376b9c,0x7f7c260938e70155,0x752ccc6e0738a39c,0x7cc73e81c356faa,0xaea599eaf6e78bad,0x5cb1914d742bea8d,0xc42f2d57e3a17d51,0xbb9e2e29e7a25dae,0x25d8708025c0825,0xc109761c08296076,0x96d5fe131271abfc,0x167399e0fd94ed70,0xb0388e8bc2dd7708,0xf23c77a5a9c8e3b4,0xcbd3bd2e2fda6b7d]:=by decide +kernel
theorem a35:Q 560 [0x21cf761c0878,0xc3021c0637067700,0x64de3540e4c1270,0xdbfe0de10f2dbbe2,0x6f08751e386d83,0x7b0e2d806670b803,0x2d471ae703931a90,0xbcb0e99bcc60e3eb,0xcc6485d228c0c770,0xc2e07fbe060d8c0,0xe4c127133c1da785,0x7065796dbf19183,0x8a0e08af0723c790,0x383cc1c0e0e000c1,0xab7038131b67d0e6,0xc393610ed830010f,0x871b47c21d5377c4,0x3a6bf95b5fdaa45b,0xe13049c5736776fe,0xf99b15c3ba8ee438,0xd8570b90e2b831b8,0x33ba9dc0c26f22,0xbf0393049c43b66d,0x5f0876c8750d186e,0x231ba31bc6dc61bf,0xde36e36e36e36d6b,0x8c4e047591b48e45,0x3e13049c0c390e37,0xce5bce564f761e31,0x3b0e00026afc7591,0xb4da7e470393049c,0x876c6d1f21db21db,0x21d438c37fba36d1,0x86e46378c370009b,0x3f1d646d367f91c0,0xe4c1270d9867791d,0xc36619dc188ee669,0xce5b1ff39cf0f98e,0x66726efa69f87dbe,0xfc7d995db37da57,0x227f26024f203bb6,0x5f82e1ddb27c9330,0xbc99c6667030bcb6,0x32c770cee030771,0x47225f039306c803,0xbb4f07769e0ee481,0xdccccecc07070067,0x7018771a447e0726,0x938ae03008c2706,0x2700313861b81c1c,0x1b6ce07098093c66,0xc7f0d0e07184e8c6,0xe04667004d9f09a3,0xe8c6e470746d362f,0xd9c0e4c049d9818e,0xe1706170570475a3,0x31c270c4e7769e02,0x67f86d8276c04e3b,0xb4f0cee06d55e443,0xe4c049c004b81009,0x704162de04bcb62c,0x48381cdc46700c37,0x95a590afa4e13127]:=by decide +kernel
theorem a36:Q 576 [0xe4be,0xe47e47721f71ff71,0xdfadc6fdc67dc5fd,0xc57dc4ffbdade791,0xdc47c0e06eff11d3,0xa5e08ed9ffda86fa,0x77f91f5c3fc813e6,0xa7fde91e2e6c5fef,0x48ee1bfda6e17fac,0x387bf4f6de785cee,0x1700ddae7701b93b,0x7c80fe1ddb23c907,0xc9824e61de78873d,0xc871bb7398c3821c,0x37e6c3aca1d87ce7,0x361c21c9d7e405f3,0x3ab81db57707f260,0x9390e7bb0e043a86,0x439dc021c6e00061,0x379c17d40e4c1270,0x6f10f2e13e206f7,0x9e01bc21d4436c5b,0x90b8b60cc3800c51,0xce07f581c98d485e,0x587921c1c63798c4,0x8a3003838018d380,0xfc60726093821cdb,0xdc3364383460de31,0xb82301b830037561,0x89d581b48e070982,0x4eabb83f9c17f8f5,0xb81ff1eae2bdc07f,0xbdabbcf08ed711da,0x723aaf11f5178239,0x397fb4c8fa401f55,0xfde91e2e55e473df,0x23fb4d57ec60d986,0x7700e59cb79fe739,0xe1d38fcddbe6e7f0,0xccaedffed2b91ff9,0x30127901bf7c7702,0xe90663bc99c2edf7,0xe0199c2e030ee18d,0xcbe03ba8e11ef918,0xf937824e9bce1c77,0xcc3bc87705c7705d,0x3791999cdf7e7705,0xc7737afb78f99ce7,0x2670b809c3e570b8,0x3bb7cf8477e45fe4,0xde0939bdfc337af8,0x462702313a84e37,0x5f846db391cf84c0,0x49e3379f83378f81,0x185c08fae13dfc23,0x69bbfece46fe4c04,0x9cddbe1b619dc33b,0x867706770cae0cdd,0x7f18de31393dfc08,0xdb0c4e1b6189c313,0x86270c4e189c3138,0x6270c4e189c31381,0xb48d7c0e3bdba7c9,0x824f376e7f06e5f3,0xb85c7751bf4f7f18,0xfd713f5c013b4f04,0xed233f03b71fb70f,0x824e61fee043e1e7,0x3c389c61c10e1bf3,0x61d6457a1d87cf0e,0x43b0e10e4dff1fff,0x9999eae071a4c127]:=by decide +kernel
theorem a37:Q 592 [0x3abf86d86770755,0xf0cae0cee6ebf8c6,0xe396f8462746d862,0x70c27fb86270db0c,0x4e0189c184ed3c0c,0x4ed249f03b49824e,0x438dc876c871b81d,0x4fd0f18871b8010f,0x98731f06f3f21d42,0xfcaea3ed392fa923,0xf93049d0f871bfdc,0x8774ff6c1d37ce97,0xe439b0e8fe3a0f90,0xee77eae6fe10f877,0x33f43e1c21db47ca,0x23ea13e40ff355f5,0x6c7f749f038e57ee,0x47e4de09390e3721,0xdb21db043a86438d,0xc10e0037b80184de,0x721f50393049c39b,0x8dfee43bdc6e0876,0xd4aea07e870dc3a3,0xf8e7fe43a95c0637,0x6370081be06137b,0x94fb8ff922f81c12,0x70021cdc67b90e18,0xe8be21c6e87501f,0x54391b4e3bea0726,0x24e19b0b84386e8,0x7e574399cae171d0,0x7c73ff21ce6be1b6,0x1b6185c30de19b00,0x6d89ffe0c51ce37f,0x581c98d0021cd90e,0x6c871b8601cf7c21,0xc6e9fbe598e0ed38,0xcfa81c9809390e17,0x21db043b621db50c,0x1cefc010f9843a7d,0xfa8d38bfa81c9824,0xe51382804613a31b,0x84637039cf88c6e8,0xda715f1039301279,0x8c2f21b7190e5728,0x1f8718dc38c19cdf,0xcaee6be8c00e0e02,0x7cf831a713f8c0e4,0xc1278ce67e0d4304,0x617011f5c27bf846,0xd393fd9c0e4c049d,0x9818ee0570ee0231,0xb84f18dc01813861,0x3b4f00013b490fc0,0xe4c049c1cc7c72ff,0x21db21d43000118d,0xc72df8eb2369c47c,0x8e072609380dee43,0xbdc3364383000046,0xac0c01c26093a91d,0x6b1cafc729f2d651,0x8c7546ea47523a91,0xd48f67727f523a88,0xe059d323a6148e27,0x8fd9f48fa3dd9c75,0x68e59f55078a767d]:=by decide +kernel
theorem a38:Q 608 [0x30,0xe0efd3cf71385e50,0x7c037138dc0212f8,0x276bb6f81c9824e2,0x1db1bfdc33b86d8d,0xc33b833b90e0cee1,0xbc61bb6739f04600,0x6ea270c4e1b61b61,0xb61b6a270c4e189c,0xda4cfe0709bc127,0x61df70efd3cf71de,0x507db76bf1ef8713,0xe1c0211f8276932f,0x81c9bc12761c3b9e,0x79ee270b806e27c3,0x8041bf04ed263f03,0x93049d275e42e072,0x3c390602333cdcc,0x78c4ec769e63c8c7,0x90b98f3070bb4f01,0x4d7c39b81b44c3e2,0x3dda7c9824e9b800,0xee91999d9877006d,0xbf006003b8d25ff0,0x393049e6eecfe1dc,0x2eec7ed85c7700dc,0xefd7009da79bfbd6,0x33c13b4f692ef81c,0x9824f20bc82e15d3,0x985d3985c99b90ea,0x8ff39bb3fce6489d,0x7fd39b9bfc8c8af5,0x33f4e6ecbe37325b,0xf260938763f19c44,0x99c2eec3e201e338,0x2f205c670baffa41,0x7499c2e735fcc647,0x8e0a63ecccea38d2,0x59f03931a50276c5,0x462700a0009db2,0xf7e0726024e03aef,0xa1e300398f810e75,0x7f2badfb54937c26,0x939b43e1cd9ee6f,0x3363ddc7ccee6d0e,0x6c43e1db3dd7321d,0xcbfdee0defe8700a,0xf570ae137925f81c,0x9824e0871ee759f2,0xb821cf7c390eb986,0x6c0061b50b9d57c1,0x8a3d607098d8c061,0xb8ae770c37033300,0xcee0c6c6070982,0x4e21c6c0cd90e0e3,0x1bc6374637236c8c,0xdd586270370356,0x6d2381c26093818,0x5701186e000c4e0c,0xee1b6ce07684c127]:=by decide +kernel
theorem a39:Q 624 [0x21c3736f70336,0x4383461b8119b0df,0xee19b0dcd8dd5c6c,0x70085fe06d2381c2,0x6f049ca04e3b8571,0xdc43b808c2751b80,0x304eac2779e00027,0x6941f81c98093a1c,0xf791dd0e6c10ef71,0x5c43b60875547f00,0x747f10ea8be5787f,0x9bd4a07c9824e0c,0x3821c37e6c3aca1d,0xb91ef27be1db79ec,0x3e62761c87745f3d,0xc8761f361c21ca87,0xe447f3369e17eae4,0xffe4c12766061dc2,0xb8ee18ee17231dc2,0xe8c278c278c6e138,0x627018270c783f00,0x2719e09fee009da4,0xfbe0726024e3726d,0x3710037843a880db,0x36c36d8716d42e2,0x6700628e27bfade0,0x7c98d4dc1dc02e90,0x66671de4ce031de4,0x7790de030ee18eff,0xe01dc51c9e7c0e4c,0x1279bbbcf8770b89,0xc2eec3e270bbb1fb,0xacfba1f9ddc27cdf,0xbedbbe77df053ff1,0xdefc6c9f09db2fda,0x4efe072609380780,0x2e200b8412000ae0,0xa393af81c98d01bd,0xed837c86f0bf4f0,0x6f90b80de21e5de7,0xc40dec3a1e41bd45,0xd7fc741f43837c83,0x790e53df4b9dddfc,0x51dce4e7e4c68171,0xee0be605d40b9985,0xe477921c3de56473,0xff015c2ecc2ecc9b,0xc51c9c7c0e4c680c,0x384386fcd875943b,0x6871b9ef27be1db7,0x9ec3e62761d0eda1,0xdcf7cf793df0edb0,0xf99dd8708729df90,0xb7ccda775fab937f,0x93049d870f7e9ed9,0xe79dc2edbb9f8f77,0x9f873be1c36539f2,0x15f8776bb8f81c98,0x24ed820df85c1bc6,0x1c2e670d85c3780e,0xe28e4dbe072634c3,0x94f10e7b90f876de,0x7ce630e0870deb23,0x9df88761f361c21c,0xa6fe429f33abe5db,0x5726bf2609380c38,0x4386fce5660f1b71,0x8dcf791eec3c6276,0x1e36e31b9ef23dd8,0x78c4ec380427f236,0x9dbfc8e4d3e4c127]:=by decide +kernel
theorem a40:Q 640 [0x4b,0xa2f012ec384012e0,0x40979084bb0e0414,0xb03b4b7adf098938,0xf5be0b39ccf07ef4,0xb2de594e08e8bc2d,0xf54e11e4785be965,0x391c76997a77a478,0xbf69adf47abf9360,0x43b60c000875495e,0xa7daa537e13049c9,0x6cf4fe10ede72b28,0xc6e231ba31bc6dc6,0xdc6dcb71b72dad72,0x27023ac8da47299f,0x9824e004bb5d4d8,0xe3809702b825c0c4,0xb833b8019dca1379,0x60709893966e0b37,0x171c185c7142152e,0x52ca971cc2543a4b,0x245e97da252fe130,0x49c876c1e87cf3fe,0x3a7f887c3810e7,0xa3f2bcbfb54a47c2,0x60938873619b7b86,0x6c87068c0de30dfe,0xe0023003756189d5,0x81b48e0709824e87,0x7a1f91eec3e6770c,0x384386fcd87591d3,0x7c43b0f9b0e10f87,0x2aef90f7ccccf577,0x95f6d5ca3fc9824e,0xc387bf4f6cf3cee1,0x775df753f1ef8779,0xe77c386de7956fc8,0x77e1de57852be51b,0xe4de093bcff83661,0x8ef39b60e7395974,0xbfce73c3e739e1d5,0x67cf3be79bf10e7c,0x6657793f695ca2fc,0x98093b3031dc15c2,0xe18ee1701185c13c,0x63713fdc018270c7,0x99f086fe0009c293,0xf289f26f01275797,0xf55dc755d6afc779,0x5f55caef27e1570a,0xe7555c59e1eaea3c,0x749f15572b957dab,0xe852abf8a6ba435f,0x15f55ee15f55ef57,0x791f14cafb5722fa,0xb9e1ff8f57777fe3,0xd5f2e2bdd97eae53,0xf2eeb7eea3e07e3d,0x5f8f5703b7ffd5c0,0xf57d03b56fd5f8ed,0xafed3beaabe2bd37,0x8ffd449f433f357f,0x15fbc78b9b37c57e,0xf1feef1bef17e2bd,0x3789fd25b63fde42,0xe0cc7901e1c8609c,0xeeebc8dc08e6f267,0xdb0c4e184ff775c,0xc775c066386270c2,0x769e189c6389da50,0xfe07693049c676ef,0xef2bc17db82e2bc,0xce77eb8173382769,0xe009da50be076813]:=by decide +kernel
theorem a41:Q 656 [0x1783c5af1c5b0e2,0xc6702c087051720d,0xe208719c4388a677,0xbff699cab7c684c0,0xaad6ae0c15588c15,0x8341c0c6e0d070c3,0x7dde25656f6557e0,0x9384c00970200970,0x4162de04bcb60b04,0xbcbd5f8105696553,0xe04c49c009702012,0xe065b01606ed8006,0xd2ca9fc098938002,0xc48002c902d5ef7c,0xce985e85abd4f8,0x105a9d408bd07546,0xe33ce80b16f025e5,0xb058025c0825c116,0x21de9fc08284de59,0x52f84c49d2d80876,0xc4d860043a5c087c,0x3820af7bed52a3f0,0x9824e02ae15ceae7,0x52d97166370ab940,0xe285d4b01cae55f4,0xee39ea7d4bab857,0xab59f8e8afd51bd5,0xe2e2b9d4b2b8f8a6,0xba453f15f546e217,0x2bbd2f8e85f546f5,0x729e2995f4187043,0x86fcd875943b723d,0xe4f7c3b6f3d87cc4,0xec38f6be8761f330,0xf9b0e10e56ff228f,0x99b4f77f572a1f26,0x93933790b81c872,0x770e5ef33790b846,0x271189e44e189e44,0xe189e4270189c189,0xc189c1b6d29ff038,0x4c127000970225d7,0x7812ec392e227001,0x2ec392e33709761c,0x82b4f73e594ef84,0xc49c09706f2eaeda,0xef12eda5e6e971b7,0x9e02bc71daf6fe07,0x989390ed8000874,0xb821d2e08750874b,0xab4f8503b55ecfc2,0x6093804386f1b0e1,0xedc860f6be0438d,0xc438dc43d68d0eac,0xfead3d8fa81c2609,0x390ed80876c30004,0x38dc00061379ebfd,0x40e024e3d9f9ec7d,0x6b1ebfcb5ab9d4b1,0x8c755b523a91d447,0xa4752ece54c8ea4,0x7523a88e3da91c77,0xbd51b91e2e291d44,0x7538acbf67d238f7,0x671d51b8f767ec77,0xbd57b91df78a767d]:=by decide +kernel
theorem a42:Q 672 [0x45789dc0c025,0x8d6046af77a0e062,0x70241c309c1d696f,0x607147edf97c49c2,0x189c4b01197227,0x12c0c4e244e25818,0x4e06271ada1703b5,0x6efc7e093f6fe3ef,0xdfe27edfb7cfd7ef,0xd3e275b89d6fb077,0xe7f0c1bfdae3fadf,0xb5bf6b7ded3ee2fd,0xc5cdc7e077ef6a75,0xbc5cfcbe7e3f2c9f,0x83bf7ba3add35beb,0xef7e1f7dfffbbeef,0xbedfbecfbebfbeaf,0xbe9fbef3dea3cf7c,0x5df7be8fbe7f9b87,0xc8be9c8be9df37df,0x2fdf27cb37059b94,0xb50e6e0c002a5c73,0x2922f8fed12cbf09,0x824eac7713b8b78e,0xea71c4ee276b8ee1,0x5700030b800628,0xf070384c49c0059c,0xe1b85b102d4376b8,0xb61c58ce2c50dc02,0x319c08c691c0e342,0x60025c0d64b8b789,0x70870a5cb012f297,0x6c561c02a9696076,0x84c49c02c10e1b84,0x9790ddae141c118,0x6e046338118d2c0e,0x131270037821db9b,0x8a8d60037a6f1d69,0xb807a6e25811b1c4,0x603c2edbfe011b4f,0x8bee70384c49c904,0x1b77c119648dcc,0xe13049c227086a0,0x450036df8060d903,0x804c0016506b0016,0x39642f416e38117,0x596d75022f4e7573,0x8ce2177c1f7bff1d,0xbe891cbbb83aa37,0x12e744bb5c025e42,0x97020970425d87,0x20a581da5be1f84,0xc49c7c3f059ce678,0x3f653b5cb538b039,0x60b75dc23c8f1de9,0x6a7238ed32f4ef4b,0x8bf69adf422bc115,0xe2e3818358b8e00a,0x970a58642c850e0b,0xe0fb44abfc693127]:=by decide +kernel
theorem a43:Q 688 [0x45750,0x1500061b83ac01c1,0xc1d6036c81db301b,0xe4c127052cc9be51,0xc415588eb52d4b0,0xdd7e236d55c2f16d,0x6b113ad608dbd80a,0xfb7b819f2624e02d,0x6b02fe060b5811d6,0xa5862700189d6b11,0x3ad60dbd81dbdc04,0xf931270176271762,0x708ddd60f63d8f63,0xd859f4531ec7b1ec,0x7b8c7788f448f2b7,0x1ee56e3dcadc7b95,0xb8f63bde91e891e5,0x397702bf027e27ee,0x47d01ff01be275b,0x89d6fb0780bf1013,0xfdae3fadfb5bf6b7,0xded3ee2fdc5cdd3e,0x77ef6a75bc5cd4b,0xe69ff2c9f8efd8b8,0x3bf7ba3add35be80,0x2d3753ba6e01e338,0x5a6ea201e338281,0x25c2b85c02babbf9,0x37807f699cac7c80,0x5f803f127091bc89,0xc235bcc02fc7b307,0x256f2b78d2ef3d94,0xe46f2378c7788d6f,0x3dc7b3dc63791bc6,0x3790ef575f235bcf,0x71ecf7196e9c7b19,0x6e9b0e0ddb1bb637,0x8bb7007f5f5c1079,0xef8b88f5b8de2e06,0xf171bc5c077c5c6f,0x171003e1de7fff4c,0x2e83fc5ad62e66e2,0xc6702c5ad41055c9,0xf045965b9fc02a93,0x3bfefb4ce5a3e3f8,0xfbf0f89381650401,0x6502073705d75ac6,0x6e838907006d3381,0xc1fbfdf7fc49cb58,0xa772c64c702d6aad,0xfefc08eb52c33b80,0xe0f227113a8deb7,0xf9f06dec0ededfb7,0xda24eac77563b84e,0x3b84e3b829dcb0ae,0xbc70033b8019dc1,0x3bfbfb60e07689df,0xafc49c03203e6f20,0x21a44e3423e9033b,0xa66e2584c1c6b00c,0x4e35b4b3fc0e3f4f,0xbeef824e258ee277,0x2e178ee138ef2771,0x3bfaf8ee042b80f9,0xbc880018eedcbe00,0x18a3966f81da277d,0xbf12702638922c02,0x313896277f3f0313,0x89138960189c4275,0xeff0c4e0c4e189da,0x1703b56efb3e0938,0x2d58ee138b02822,0xc006d8185c00db48,0xd3381da277d7f127]:=by decide +kernel
theorem a44:Q 704 [0x2c06338,0x1180ce289c0018b0,0x1b617919f4bdf84c,0x127006731c60d7cc,0x74dc170670194dc1,0x7096675381122e74,0x740cee2744b057bf,0xd31d03d19bca723,0x3e5c33a0cfd8f37c,0xb85e467c6793e5c6,0x782ff829f0bcdc2e,0x672de070be99f58e,0x6763b7cf99c2e670,0xbe99d4ec7eb85d65,0x7d5e7e0c7d3ebe8c,0x7d63d1c2e985f404,0x6192d4c9be12846,0xf7f051817f284df2,0x5b7e13049c055656,0x4df1510a18b18ade,0xbe87050eb05be305,0xfed12d9f02624e50,0xd05be14b296046,0x27036cb58065ad63,0x5ab7b2d7f1a4c49c,0x30700451adbcfc51,0x2ca2b93e5982bf6c,0xc13f84c1272d624b,0x949705e38a88b585,0xc0318d658d5bc7d,0xea971829f6a097c,0x4b57c2624e413f89,0xebe71e739f7304bf,0x9ec99c92dc59cb5b,0xca6b70ddfe2cfdc9,0x79ecf62cfdadfcf9,0xf73dadd6dfe756e5,0x9fb9ef3d9ef32dd3,0xcf732de08fc0b594,0xee5aca77030ad8a1,0x82e600188fc0aeae,0xfe3043ed12b3f68c,0xff93127091bc89c,0x235bcc0ffc7b3072,0x56f2b78d2ef3d94e,0x46f2378c7788d6f3,0xdc7b3dc63791bc63,0x790ef575f8c3be2f,0x21deb8bf25b91ade,0x7b8f67b8cb74e3d8,0xcb74cb2ebe2d652c,0xb594b03056c0a970,0xb93e14ddbe0a82a3,0x3bed12d3f68c0af,0x9312700050036cb5,0x96b2d600036881c6,0x8c09f93127563bab,0x1dc271dc271dc14e,0xe0ae0bc70033b801,0x9dc13c0dfb60e070,0x9893814ee3263816,0xb556ff7e0475a961,0x9dc00707913889d4,0x6f5bfcf836f6076f,0x7023ed127563bab1,0xdd4ef5b5c7709c77,0x9c77056cb057054,0xb8019dc00cee0c26,0xf8381da2780ff127]:=by decide +kernel
theorem a45:Q 720 [0x2e121985,0xe4cf2670b8982bf3,0x32c2fb79d0ba4aed,0xffe330bc979ecf61,0x7f399cac7fe61798,0x1df0bbfefe69ce85,0x70b9f1fcafa5763e,0x69e7b982fa02c282,0x162814b816ebad6,0x2da0e241c0e6e016,0x37c1b4ce593e9384,0xc49c0277092c4078,0x8d584c71258b603,0xae4b1ae0eff7e065,0x8d6d5bc1ff84c127,0x2838a770bae3570,0x2ac0239b8bae8396,0xb01baea27adfe7ce,0xb8ddbd963f8d2624,0xe02d89653b85d705,0x7156d70465d620e,0x73701b6aae17890,0x775c5c7fb80c6e96,0xf658bedee0f7c989,0x380337043483214b,0xe60a3423e56a0efe,0x4b8fc2609380ada9,0x629b8816b54b86a2,0xa4b8ada9619dc06d,0xad60b0be1b6b5889,0xd6b06170f961f84d,0xe093a400e43901e2,0x701196270309dbf7,0xc00309cb78309dfd,0x7c06270613b5c2df,0xf2c1f09bc1270089,0x2e4b12c0462c0c4e,0x24b12c075c96213b,0xf9f86270658d6d0b,0xc1cf84c127026380,0x65c96258118b0313,0x892c4b01d725884e,0xbdfe189c19635b42,0xe57fe137824e0b84,0xc6638eecc2ecbc99,0xe44e17126633e7b3,0xa46271185e4cf1ec,0xf60b07f185e6087c,0x2f00ff1a73a46179,0x63c7b2c78d38f630,0x5f5402029dc0aecc,0xb23357ff41bf8c1a,0xfb44af7c2624e010,0xe376e4d96db5d202,0x1c0de9036c5870dc,0x4b606e0dce0d58d6,0xd7395df84c127008,0x92e4b12c0462e44e,0x2589dae062712589,0x603ae4b109d7bfc3,0x13832c6b685cae7c,0x26093a8b29dd4020,0x525c15c515cb2335,0x7df26f1833f6895b,0xf84c49c01ed70961,0x3b82b9dc4e0215c0,0x7b632200373b6063,0xbb7df8019dd2a3cd,0xf2e5bbe56be13127]:=by decide +kernel
theorem a46:Q 736 [0x26380db12d2,0x5846ac467ba5b12c,0x36c6b00cb1ada17,0x2edf09bc1270a639,0x5b52c194d82b6a5b,0x9dae2c3846da967b,0x856d6b00db0db12d,0x6b06dab975f84c12,0x70b6b8162c8400b5,0x5725b620231b9185,0xc08c6e4df2edecba,0x7c2624e00976ba9b,0x28ee025c0ae09700,0x33b8019dca137960,0x7098938400cb12e4,0xb12c08c4e25c89c4,0xb0313a4b12e4b12c,0x92c6b92c427851f0,0xc4e358758d6d0b81,0xc26093812e6c5806,0xe27037fb8084ff09,0xdaa70384c49c004b,0x8112ebbc09761c97,0x113804bb0e109761,0xc082b509be5816f8,0x4c49c2e47fc00584,0x8dc2127c05c85c58,0xe85f474bd016a5d5,0xe42f42d57122db2e,0xeea045e83aad9747,0x12e7400f0282e384,0xb1ac5b12d375ad37,0x1ad371ac23ac16c8,0xc2e046374b5097fd,0x81c2624e25d77812,0xec392e227004b810,0x25e4212ec381052e,0x127da5973f84c49c,0x4b8d838e025c15c,0x12e0612e19dc00ce,0xe509bcb0384c49d5,0x8eeac77563b84e3b,0x814171c00d58185c,0x16c06da46c1c0e13,0x127005a9c74ddc71,0x2c4ed71605042c00,0xd58185c00db26f08,0xfed3381c2624e0ad,0xa9dd559dc0c2d6b5,0xad6b5846da96b5a9,0x6189c06dad62275a,0xc44eb5889d6b06de,0xc0edee117c989382,0xe6e779b9dc4e58ae,0x6e41c13b4f0013b7,0xce07210fe107c49c,0x21258960492cce0,0x6771258960b23e19,0x632ebe67a0ff032c,0x66ed0b972f84c127]:=by decide +kernel
theorem a47:Q 752 [0xb,0x2820021afc2c5909,0x2e2bd8f8105b5c0b,0x539cea4719c7b1de,0xf42eeea16c7c74b0,0x458dc679d0b0380b,0x39c58ce838ef7a3a,0x5e802ca08b4b9777,0x580e2c234c0b390,0xf88c5b6738c1c671,0x838e9608b6c4b941,0xc0ea70b73966715e,0xb57e67d2e178bbde,0x2dcf0c7e6715e67d,0x2d4e2dce5f5c5a65,0xbdebfdc7fcb33966,0x7234fc1cce5bafa0,0x1cea472c64755b07,0x38523a96e7869fcc,0xa9a5c38ef95cea58,0xa8ea8dc523a96e75,0x3896a7e75ce361f1,0xd51b8f73d8ef7aa3,0x72eee29e7a23ab5a,0xcb53ab11d5c70cfe,0x1c1c77bd56cb6b90,0xcbe10c7ea472d0bb,0xe3aaf71558234eb1,0x55b8df88f55b05a7,0xf8f6b23d56c538f4,0xce19eccf20cfb7,0x3382cfd89667538,0x96670e2be2cfd897,0x219c495bcf62599e,0x187c74cf674f6247,0x9d1ac17cf6467d12,0xddf7bb41dda0eec4,0x57c1d6afe323a0f2,0x9f698ec1f485ff02,0x2bd0bbf3d99e744b,0x50708eb14e0e1c4,0xfc47a2588eb83ad2,0xf8ec1c8f46b941d3,0x9d005bdb1aede9ae,0xdb97a16f097bb837,0xb6e5806e672c6de7,0x8b06ead68fd37216,0xfc170b3ee7accf07,0xecb0475b8b4d4e11,0xdc47c76238857fee,0xeea7d9e3b2dc5def,0x5c2f73d66783f60,0xb29c475b8b5dc23b,0x87f8ec23adcb3be3,0xb2dc855f13d7ce3c,0xd6f307ce73d98392,0x5b8b3ade4bce4b9e,0xd6e1c2fd67ee4b2c,0xfb3d967ee7b5bace,0xfe73dadfcf3ab7b3,0xf73d967d9ef32dd4,0xe05bc976dee2c25c,0x1bcce58dbcf6c59b,0x2cdfa6eddb979f84,0xc49c02c48b105b5c,0x2305b5c513810b0,0x1d622c272de06adb,0x685cbc7c26093836,0xe5e5cb48f7385ccf,0x972c5bc167385c67,0x6df4ac67961719db,0x753edd97ab2ccf99,0xd32f463ed7a17938,0x5f4010ed89692c23,0x61c467ba5b12c25b,0x1ac032c6b685e14f,0xc26093842e043800,0x8c1b83ac01b60eb,0x1b54bbfc09bc127]:=by decide +kernel
theorem a48:Q 768 [0x10ed90e15,0xc9708712e1a8043b,0x9ff9378a3a18fd40,0xe09380012e439404,0xb9ae4b889c971138,0x9700739f023ad1b,0x50c3e581c26f1270,0x3c3070b370a6e12,0xc6b16c4b4dd558cf,0x4dc6b4dc46f5fdc0,0x46d9185c08cc74b5,0x103fd81c2624e14e,0xe0583815747d0e10,0xffea218b6e6fe875,0x4b881c68c2ff84c4,0x9d0e283115c387ff,0x39afad1db0bbe071,0x3d0c1c0a8228d6e6,0x7e2896515c9f2c81,0xdb30f3e13049c016,0xa71c271dc2716050,0x45801ab030b8018e,0xe09e1f7da670384c,0x49c056d4ee0605ad,0x6b02356d752c3138,0xdb5ac06d889d6b0,0xeb56f60709824e09,0x710e2009721ca10e,0x210ee63e28887bf2,0x96076970b7e13127,0x12e21c5e3809708,0x728438821c48772f,0xf0509bd0b3e581c1,0x27087bf0bc710c55,0xb16b119616b11960,0xe5be47591c1d5a85,0x7fec0e3449c2d4e0,0xb16422d32d30b53,0x80594116972eee0b,0x39c5cc3cf8b15caf,0xc08b4ba85b9f1d2f,0x41169712e742d4e0,0x5850a0e22f4bd0b5,0x381614116972eee0,0xb39c5cf5c5811a65,0xa6729f118bac1169,0x712e74879f13d7ce,0x3ce73ee60f9ec99c,0x92dc2ce5e6b792e5,0x35b8727f167ee4bc,0xf67b167ed6fe7cfb,0x9ed6eb6ff3ab72cf,0xdcf79ecf7996e9e7,0xb996fa21dfc0b538,0xb5875f172b7163bd,0xe85a600b2820bbb8,0x85bf16738b9827f,0xb4cb15c97c085a8,0x5b5f1d2c1169719e,0x750e7e2e1c7c0e86,0xff436f9667d2cb78,0x2ef7b9e197d0bfe6,0x7d2d4e3d9fb91f96,0x672cce5b9da9fcce,0xbe7eb67e5edef46b,0xf363f339667855fd]:=by decide +kernel
theorem a49:Q 784 [0x20032e,0x4b12c0465c89c4b0,0x313892c4b0184f25,0x884ebdfe189c1963,0x5b42e0709824e02c,0xe70ce2de02385c58,0xb795e9c76db94ecb,0xc17b7c77ea9c63ed,0x717ed30be8004b90,0xe512e06f25c4ce01,0x2e2a20ea7e872885,0xebf2b50efe597bf8,0x4c49c0021d2e21ba,0xc98e010e970ea7e2,0x1cbcfe2b50ebea5e,0xbe13049c5b2e000b,0x283582c738b90b8b,0x12c2e98e97a02c07,0x39c5cc15f85e962b,0xa8f8116472eeea17,0x97c45e97a0ead1c4,0xb9d12ebbc09761c9,0x719b8012e0412e08,0x4bb0e0414b88bf69,0x7123e1312712ebbc,0x25c4388012e43942,0x1c4970e9be872885,0xe3f297113ed2e1cf,0xc2624e09710e2009,0x721ca10e210ee9fe,0x28888ff296076970,0xe3e1312721db0000,0x1d37c439777c2c43,0xfb561bfc26093866,0xe0a810a358a8a5dd,0x2fc512ca311be2cc,0x42fb661b7c260938,0x88bf0444f82c0716,0xb10fe2e6217c002c,0xa0a5cbbb8591622f,0x4bd15d27c08b4b97,0x4bbea176fc45e97a,0xead1c4b9d0012e4,0x3944bb5c04b88710,0x4b892e24b8877b5f,0x1442ecf95a581cb8,0x6bf09893809729e2,0x5c43884bb5c21c55,0xd1f12e0872843892,0xe87747f052c0e137,0x977bc1270012e439,0x44bb5c25d0eda880,0x4b8871087745f144,0x2e7f95a869f2c0e1,0x31279441f8314382,0x31391968eb00e87e,0xb9be47591b50cff,0x670384c1270876c1,0xe4b90e4b8883f50,0x10ffe21dd07d72fd,0x40e28eb0cbe13127]:=by decide +kernel
theorem a50:Q 800 [0x25b043b621db19,0x2e436c0225fc21e4,0x767f043c8589df6a,0x988f84c1270cfe70,0x19c4b164bfce277c,0x67919d31d33e8670,0x14e5e7b0b8966702,0x712580e3a070e6e,0xcbe2744b338cf245,0x8cfe531d33dce6f2,0x9c8cfa101e24b86b,0x5900101e2c84512,0xd72871a89bf130ff,0x98938962362367b,0x9b3dd3712c312fe6,0xc439b14dc4087911,0xb3ddd8fc02b80f26,0xf133ed30df0384c4,0x9c016ac7792dbfb8,0xb0ae116006ac0c2,0xe006da4699c0e131,0x270af0571de47708,0x15c64b1001b6063b,0xbb0f8018eed748d3,0xbf0384c49c4b09d,0xcbfb8c8ef23b8087,0x1b8c880018dc00db,0x48a3984f81c2624e,0x12c403c203c64078,0xc912fe064191987f,0xf51ab89d7fd8c7e7,0x2ea3b64c1fc2624e,0x4b8378b09706f33,0x9636f3db166cc5fe,0x9bb76e5ffe131270,0x25dae09710e3825c,0x2b897000325c33b,0x8284de581c9824e0,0x4b90e504b8a8804,0xb9d77d0e51145b56,0xc5a257cad2cbf7c0,0x989380003aef8087,0x6c1bac86f062b54b,0xefc09824e000b283,0x5816039642f402d5,0xd6fc08bacb6ba811,0x7a738b9c67449f8e,0x97a0ea8dc4b9d0ca,0xe0db003acf823ac0,0x313832c1d606db38,0x1c09824e44af8b58,0xb8e0651ac14b5438,0xa590f7e51d5fc4b2,0x291893f6897cf8d2,0x624e03ac0c578b8e,0x31382bae600eabe,0x628f181c693127]:=by decide +kernel
theorem a51:Q 816 [0x1337,0x690e6e90c4e90c5,0xc969cc642897f883,0xf4864b9cdde7c63b,0xf2c964e7167edccc,0x57c260939cedb873,0xb6e73a9673e7167f,0x2671d0beab65b5c0,0x73aae523d5c672ea,0x1bdce140e5cc73e8,0x1c573d5dddfd4547,0x55b73aef298e7c53,0x5d33d56dcf4714f3,0xd012e360e3809705,0x704b8019dc00cee5,0x9bcb0384c49c6dc,0x16738cea70bb6ed7,0x1b72c0e581d0a7e4,0x70385e0e7cdbaee1,0x1ddbfc76dba9c470,0xbbb4cbd495f77a47,0x8bf6985f4010ed89,0x692c2356233dd2d8,0x9601b63580658d6d,0xbc57f84c1270089,0x2e4b12c08c58189c,0x4962580eb92c4278,0xb1f0c4e0cb1ada17,0x8adf09824e36e0b3,0x9c675385db72de36,0xe581cb03a2bfc8e0,0x70bc56fb6e11ddb7,0xc76dbb5c470bbb4c,0xbd493f77a478bf69,0x85f44b8cf0012e43,0x95b12ebbc978c4e4,0xb889c04b8076bf02,0x3ad1b5157e581c26,0xf1275601c70ee0b8,0x573866ab800db006,0xd861700c6a2a7e0e,0x7049c0ce0706776,0x8398e33ca6174c33,0x8124679d12c04658,0xf3b5819dc4e8960,0x3ae536d31d03d1ae,0x4674e75559dcbc71,0x55cdc4312d6b5ab6,0xa58b6b5889d6b16b,0x5ac23ad6b8d8e231,0x3ad62775ad1b514f,0xfd81c2624f5b8f57,0x92df0ee173b85d58,0xc7acee5602769e02,0x76c52fc51f9af038,0x24e33ca0f8cfdc1d,0x8f370b99c2fa6793,0x8ec2dd4e070be81d,0xdb1dda7c2df7b53a,0xdfb0bf6c6feb74d4,0x7a7de8c7dee8e176,0xdc2fa00b4dd4ee9b,0x8078ce0b05100f19,0xc14092e15c2e015d,0x88fc9bc50fb4ce03,0xbe13127005a6eb27,0xfe9b8b02880788b0,0xa06b0ae1700c6be2,0xb8d33989f84c49c2,0xc571d37014116006,0xacb6b8185c00db2e,0x27fd23532fe13127]:=by decide +kernel
theorem a52:Q 832 [0x1ce052,0x3d5ccf0e0738a39f,0x31cec395c728e733,0xd51bb9ca78aba963,0x229ae857d51b807c,0xc62fabddcf1a3e29,0xe7a738148f5733d5,0xc381cee395701ce7,0xcc73b0e571ca39cc,0xf546ee729e2aea58,0xc8a6ba15f546e01e,0x8c7f97b977714f3d,0x12e0425d8725c6,0x6e012ec38425d870,0x20ad467f9664fe13,0x127025c1bcb01e4b,0xaef25db4bcdd2e36,0xf3db2c579b322fa6,0xe194f992f84de24e,0xcdc10c12c3214b,0x8297cc146847cad4,0x66fc991f84c12700,0xb091697119fe02d,0x5717319be00b55d2,0x17a5e8557022d2e5,0xce4fa8117a0ead1c,0x4b9d2c0e059ce89b,0xf33e96d716071607,0xaba2f41df96072f4,0xe2eaef0be599cb3,0x3e968cbf65e73990,0x7cce997a92fe6cbe,0x67dabc5cce9c64fe,0x82899b82cdca6394,0x6b05ac252cb98a87,0x25a8c7f1321f0982,0x4e59b82cdc5c70ca,0x3582c814b2e62a1d,0x218c5f6898ff84c1,0x27073b5ce76dd588,0xeacc74dc77bd1ce0,0xae72c6475530539c,0x8d58aade07c07aad,0x8069ae81eae86275,0xd120737072770cb9,0x7b81189d19735818,0x4e837e06270cb96c,0x6270cb0c278c3f0,0x6270eb0db698ef81,0xc26093808c3f06f0,0x9c7709c77029be72,0x379ba8b9c00cee03,0x1dddffc003147738,0x1da278c1f1272410,0x1189c2313a32c77d,0xf046592d45ffe607,0x9824e025dae04b8,0xdb0025c8c00970c,0x4e036d5b113ad618,0x9d6b113ad60da581,0xda5c5ef931271263,0x80e4ee197203c08c,0x4e8c4f258184eef7,0xe032e44e03138313,0x86270c4ed319f03b,0x477c5df824e08b9f,0x4b8378b6b8ae6f58,0x9cb7961e0fc004ed,0xdb81c8b7f8b5f127]:=by decide +kernel
theorem a53:Q 848 [0xab815cea595ce2,0xcf0f570a0750ba96,0x52cae55db038b57e,0x3c70fa96e3a8a8d6,0xa37ab94f573ab9ca,0xe733ef8d6a3710b8,0xdb7c93fe2bd5c2ea,0x71acaf1bbe05c24c,0xc2f267666793385c,0x481ccc2f2580eccb,0x1e740e92bbc4fb3,0xbc9667b3d85fce6,0x617967ffce59eff3,0xbcea37fc6dbe49d,0xf15f51bbe5705cdb,0x816738676ddae6dc,0x2c0e7381c2e6dc5b,0xc5d5deefc19db753,0xedce733bf85d32f5,0x267cdafc2fb578b8,0x5d30be8016aab8ce,0x1ac002e22fcb217a,0x16e38117596d750,0x22f4e75738ce2178,0xd7f8d5f14b971b7e,0xea8dc4b97607448,0xf82e179ce678399c,0xa76b96a72c0e581c,0xb0391d17960741ff,0xadc0e5aee11e478e,0xf4b5391c76997a77,0xa5c5fb4d6fa013b8,0x496203c08d584c71,0x258b603ae4b1ae0e,0xff7e0658d6d5bc6c,0xf84c1272c0e891f0,0x5c2f39ccf0733e96,0xd72d4e581cb03960,0x723a2f2c0e8d9f5b,0x81c23c8f1de96d72,0x38ed32f4ef4b8bf6,0x9adf422bc115e2e3,0x8183584b02972821,0x52e14b0c8590a1c1,0x8d7f68998f8d2624,0xe1783c5af1c5b0e2,0xd8ce01673a852e22,0xc51720de208719c4,0x388a678d5f699ccb,0xfc684c2ab2b6b570,0x6d8286e0463756c0,0xc57818dc0db0c377,0xf9f156372b48e65b,0xe348f1a7e130bfb8,0x59ce1b85b105fdc,0x5b0e2c4b13fdc58a,0x1b808c670231a470,0x38d0980971b071c0,0x4b82b825c00cee00,0x677284de581c2624,0xe160702cac58ce13,0x9c7d00b282972eee,0x58464b8a27022c2,0x719e0313884fa0ea,0xb683ce80971b071c,0x4b82b825c00cee0,0x677284de581c262,0x4e012e6c9716b27f,0xe012e439412e2a21,0xef700c93e2b84de,0x5995f84c49c2c0e0,0x2ce71633992fc4b0,0xba63a5e80165052e,0x2c072c8592e2bc3,0xf8116d9633d4323f,0x88bd2f41d56c4b9d]:=by decide +kernel
theorem a54:Q 864 [0x2cdc166e2e3865,0x1ac0054b8e62a4b1,0x463afda267fe1304,0x9c6701125c962581,0x12599e4ce2599cb7,0x819dc92e4b12c1a2,0xfc32c6417ccf203e,0x1cdc196337685ccf,0x7c260938114066ea,0x1516c2f3fe0a3592,0xa35832d4589fc56c,0x99df813049c905f0,0xc4fe52cb594b0305,0x4b8a87152e2237c2,0x9e77c15056463a7d,0xa2673ed1903f2624,0xe2407c5ab49f8b99,0xb8b19c0b11ffea05,0x2e163f7c1165979b,0xf00a92afe4cf1cfe,0xd3399bf91f7f1f3e,0x24e59b82cdca5a87,0x3706002a5c732a4b,0x146397da266be130,0x49c15b73b5d4eeaa,0xcee036c5ad6b5ad6,0xb08db52d6b52c313,0x80db5ac44eb5889d,0x6b113ad6189d5bd8,0x1dbdc7bf93127026,0x38892e44e25808c5,0xc89c4b13c58f8189,0xc489c4b01d6189c1,0x89c6b685cccfdab7,0x8f5f049c17378f3f,0x3bcdcee272e27fc5,0x667ac4e58799f004,0xa9f13b4d2fc0e478,0xfc77f89380ada9dc,0xc0b5ad6046adaea,0x5862701b6b580613,0xb5d6b0d5ab7b0384,0xc12736e059ce19cb,0x7edc17113e7385cd,0xbeedc5d5de57dce1,0x9cb7edd979ce689f,0xba65ea53f9b9f85,0xf6af470ba617d000,0x2ca0d602c0702e22,0xfcb217a016af2fe0,0x45d65b5d4096174c,0x74e71738ce8edf1d,0x2f41d51b8973a55c,0x573ab9d4b16787a,0xb8443f94b50ba965,0x72afaf72b8e5abf1,0xde57d4b151d51bd5,0xca795ceae75739a1,0x7c535d252f8afa17,0xd57b885caf1d7eaf,0x7abc5c532be81709,0x1999f30bc99e4ce1,0x71310be332c2fb7c,0xc2f2585f6f3a1749,0x5de4fc661792f3d9,0xec2f463e672d07f9,0x85e63a7c2f1cff9a,0x73a4a3f15c2e8e5f,0x2be95d8f982e9e7b,0x982fa6dc0b39c338,0xb782c0e7385cdb8b,0x78babc71f86739cd,0x3e175397774a1f3,0x6ff0bedeae53c2ea,0x70bf9c000b282970,0xb01c2c072c85e81,0x62bc7f8116472eee,0x738b9c67167ff502,0x585d4e0ea8dc4b9d]:=by decide +kernel
theorem a55:R 880 5 (p [0x4b810097,0x32d82c12f2d806d,0x94b2b4b349f02624,0xe004b8100970212f,0x25b7213e2c0e6e11,0x6030de515ed2cd1f,0xda131270012e4394,0x4baef151004b9e,0x87d0e51145b56c5a,0x41fcad2cd17c0989,0x3920fe189fd5c714,0xb0ca3582a5ca8715,0x2e447f947a3f12c8,0xa463b7da2687e349,0x893800876c00f43e,0x876c43b60dd6437,0x8315aa683e04c127])=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe:∀ i t,p11u2d3 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27)))))) (A (A (A (A (s a28) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41))))) (A (A (A (s a42) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48)))) (A (A (s a49) (A (s a50) (s a51))) (A (A (s a52) (s a53)) (A (s a54) (s a55)))))))
end Cp11u2d3
namespace Cp11u2d2
def R:=l0 B p11u2d2 p11u2d3 885 11
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p11u2d2 i n:=d4 Cp11u2d3.safe ok
theorem a0:Q 0 [0x53,0xfcf78a6f8a5f8a4f,0x8a3f8a2f8a1ffaf0,0x38a0f89ff89eff2f,0xf5f33fd787afccff,0x5f33fd7b9efccf03,0xb9ffccf067f85ff8,0x47f846ffaf09df84,0xe7c0e0fbe0dfe013,0xffd781c057fd7b95,0xfbc0fb9ffeb9ffe8,0x1cb0384dfc0b21e5,0xeddce4733f667d2e,0xee590f2c0e581cb0,0x39643c072c8780ee,0x76b960749febcb03,0x9621fc772bf073f4,0xbbbb9c1cf4cbd73e,0x4fabe4f3398f39f3,0x3c4d7c4cfccfa63f,0x4ba9e43dcdfc39fa,0x5d1cce9a4fd2c0e1,0x31f2f6e5a9c16e72,0x3867d2d4e5887897,0xf97b701cb21e581c,0xb0396070bccf2c0e,0x1799e581ee7896f9,0x7b70b98f2c8785c6,0x3d32c43f4b10fb9e,0x23be0cfa5a9dce0e,0x7a65e873f4ba385d,0x30bed5c0e12bf094,0xfd5e47849ff8e471,0x25fe3891fd5f6e12,0x1f15fa4751f576f1,0xf45e23ff576f1f01,0xdcbfc0ee5fe07e3b,0x5eae07e3ccf6bbb5,0xfd5c8780ff3fd7d5,0xc0fc772bfb9e23bf,0x57dbb78f8af72dfb,0x9e1c7e2bf5cb7f6a,0xea3dbc7dd5ffe7d5,0xf8f93dcbfc87822f,0xce7a6e5ffa04dff9,0xe2bf78f4715e63fe,0x788df8afd31fbc77,0xb5f99ee97e2bd3f9,0xfade3e07119f117f,0x115f113f111f10ff,0x10df10bf109f107f,0x105f103fd91e203e,0x1ffe0fdf03b95f87,0xdfb78f81dcafc3e7,0xdbc7c0e1efe1ebed,0xe3e070ddf0c9f72b,0xf0f3f0bdf089f07b,0xf4c1b7f412fc127c,0x77dcb7f5cafe8e0,0xf1f72dfd72bf0eff,0x72df4c027f4b0383,0xb7cbdb96a705b9c3,0xafc33e96a72c43c3,0xa7cbdb80e590f2c0,0xe581cb0385e679cf,0x385e6799c0e590f,0x2c87dcf21e1cfe1c,0xbe5edc2e31e99621,0xfa2ee7871f9278c7,0x85f4b53b9c39f93c,0xce997a1cfd2e8e17,0x4c2fae7038387c39,0xeae47abe4f7386ff,0x80f5b80fd23bef73,0xe4f7381dce077381,0xeaede3ee703d5e67,0x80ee721e03dcff5e,0xe7039cff3c377dcf,0x57c9ee721e03dce0,0x3f5cefbdcbfdbc7d,0xff7c07a4f01e9b9f,0x4e7a4f01fae7a380,0xf31e93c36fc07e98,0xfdabd1e67d1c07a7,0x73f5ce0706cf80d7,0xf73a9eafdd5c8e03,0xfb01fa0d5f73cef7,0x381dcfb70d3fcdee,0x721e039cf039cf03,0xd5c347dce0749e19,0xfe73c0ee721e19be,0x197ee7db8e7d5c32,0x7dce1cfd73b79f83,0x1fc037e73d331e9b,0x9f76fae5fede3eff,0xbe041f9cf4ce7e87,0x3f6af4739e9a4fd0,0xb81c18be0ce03c30,0xfc0b98f060f85f7b,0x5385cc785c0e6703,0x99c0e03dc6fcce07,0x3b85ff85c0e1731e,0x385f6e03873c2f7,0xc05cc785c8785f42,0xea701e49e31e174c,0xcfa24f31e0bbf49f,0xa67a39dd33be85c6,0x3d30b8c7e9cf0385,0xcf85bf85af82cfc2,0xc7c2bfc2b7fb0abf,0x39fd854f853f852f,0xa4fec28fc287f7b0,0x9ff04ef9cf03826f,0xc267c25fce790f01,0xce781ce784af80e9,0x3c24fce781d27848,0xf847f846f9cf039c,0xf21e73c878117e11,0x3e73d279cfc9e93f,0x4e7d6f087f085f39,0xe037e93d331e99cf,0x3fea4f39e107e9,0x3c63d2781e7d339f,0xa08fe08be73d27e9,0xcfa3a4f4d278017f,0x4ce07040f83383ff,0x80fec2eb70ba7da9,0xc2e63ccfb73398f3,0x381cce63c073381c,0x7b8df99c0f73c1f,0x7cce073390f01c39,0xe0f7e127a6675385,0xcc799f6e03c03cfa,0x4f21e63e37893d33,0x390f0b98f39e0efe,0x174ee7801f85cc7d,0xcf075f31e0e7e581,0xc0e3e17b72d4e2dc,0xe4733f667d2eee59,0xf2c0e590f01cb03,0x9643c0773e4f2c0e,0x93c1bfcb039643cb,0x21e397f836f839fa,0x5d4f73e4f2f6e93e,0x679cf007f73839e4,0x3cc7c6f0e7e97473,0x3c9d27edcf03835f,0x834f833ff673c197,0xc18fc187c17fc177,0xd2798f05bf059f05,0x7fd11e0abe053f39,0xe0739e0739e07028,0xf9cf03fcff5f73c0,0xe93cc7b88f827f9c,0xfdb80e0137c12fc1,0x27ce7a4f39e93cc7,0x9cf21e93f4e7d6f1,0xcf023f822fa4f31e,0x73c87821fe6f49e9,0x9cfdf9eebbeefbe9,0x3f4e7d1fe7a7f3f5,0x27e98fd49e083e63,0xc0ffce781c0f7c0e,0xfc0e7fb39e037f03,0x5fefce067e063e05,0xffd816fef6057e02,0x9f39e0739e0739e0,0x739ee37e04fe04be,0x73c8780e93c08fce,0x781d27faf39e070e,0x790f021f01ff39fb,0x7f9e03be73d279cf,0x49fa73dc8fce790f,0x39e037e93ce7a4f3,0x9e93d339fa93d331,0xe99cfd71bfdf9eeb,0xbeefbe93f4e7d1d2,0x7a693f4ce0700cf8,0x3380fec2eb70bef6,0xc3c2e02fe67db99c,0xc799c0e670399c0e,0x2bcc7c2f73df3381,0xee780af99c0e6721,0xe03873dcb7c07893,0xf4ce43c2e63ccfb7,0x1e127a667d0b98f,0x3390f24f15ede3e6,0x3dcdfc2e9dcfd0b9,0x8fb9e027e1703804,0x7c1749eb700ff00d,0xf3bb86f85fce770b,0x9df42fe70bccf0b8,0x1d2781d2781ceee7,0xfe93c0e7799ee7fe,0x17e7773ff0bedc0,0x724ff9e013e173b9,0x8f0b90f3b85cefa1,0x731f73d27dcf31e9,0x3c01fcee93c017ee,0x7801fa4fdf9e003f,0x3771bff9e93ee7ec,0xddc6fcef33cc7e6f]:=by decide +kernel
theorem a1:Q 16 [0xf1f8f0f,0x8effedc3bbe07db8,0x1c76fc767f6e071d,0x7f1d5fdb81e57e81,0xdb71d1f1c5f1c3f1,0xabf0cafcafddbe6f,0x137f131f12bf117f,0xdb83b7e57edc387c,0x367c317c2dfc207c,0x1c7f41a7c0efc067,0xf07caf011fd036e2,0xce70cedb96f0307e,0x36e039b71d3f2c0e,0x581c2e8bcb0385c5,0x3fdb71757129f067,0x6dd4fb765e590f2c,0x87848fdcf93c2e63,0xcce63c2fb2bf4b2d,0xfb7b1e7382d7cce9,0x97a0cfe073e67d2e,0x8e174c2fa581c3a3,0xe16a721ee7ab99c6,0x9ffb33e97772c879,0x6072c0e581cb21e0,0x39621e39fee76b96,0x749e29be581c2c8,0x797b7e388af839fa,0x5dddcf570e7a65eb,0x9f27d5f2799cc79c,0xf6f1f1cdf1cbf33e,0x98fd2ea7edec7873,0xf4ba399d349fa581,0xc8781cb03a9c0e5e,0xdcb53b9c727cb539,0x9c71fe0e157e674c,0xc7a65ea9f4b03871,0x7c2d4e43dce353e6,0x78399f4317e17ff2,0xc0e581cb173f01dc,0xe2dfe581d6e297e5,0x81c127f113f2cce5,0x99f4b6bb9fb33f61,0x53e6703ffa65e832,0xff667d2e8e674d6f,0xae703870fc39eaef,0x87f00fe193f01fa1,0x89f73a2f7381dce0,0x77381f8ed77381ea,0xf33c070e0f8dff8d,0xef8aff8a4fb9c0e7,0x3f1c447c123fabed,0xc07b9c07eb9d4795,0x7c9ee721e0a7f01e,0x9b9f418fc0cfc07e,0xf1e8e03cc78ddf8d,0xcf80f00bfeb9c6df,0xc87b9bf80f4c03ff,0x48e36bfb7cdf581d,0x4e07238d9fedf37d,0x6a72390fad4e363e,0x35fe35bfe7ef4c7e,0xd74753d1dce070d5,0xf9ce1a9fabbe1fc0,0x3f8647c07e861fdc,0xf3bc8e072381c8e0,0x723a2f2381c577c5,0x1fdce07024be21fe,0x21be4701e1d7fde9,0x1dd788e187e14bfd,0xa647d061f031fef4,0x8f1701e9806fe895,0xe069fcce01e1731e,0xeb7e17d0bedc2ebb,0xc2e073381cce073b,0x8b5f99c0e77145f0,0xb81c2e63c070bede,0x578d2f8ce2bc41fc,0x5cc785f6e17d0ba,0x9c03c2e93c2e63cc,0xe347f2bc687c2e99,0x9f417fc0bfc2e63c,0x578cff85f66f470b,0xa677d0be98fd3bb8,0x6fccf74bfec677cc,0x78cdf99c0ea703f7,0xb733a9fb21e0abf1,0x99f197f83f9c2e99,0x8f4ccfbe7dec0e19,0x5f19fb838c9f8c8f,0x85cc7badf85f430b,0xe17df3381fb03f60,0x70b8b4ff6070b8a1,0xff643c070487c417,0xfb0bf617def4eb7e,0xc2fd851fadd3ef41,0x77fb5bef7470ba66,0x3d30be85c0ebbc0e,0x95e0ce01e05f6ebb,0xddffd2bc2e073381,0xcce076ef3381cee2,0x7be170385f6f2bc6,0x3fc6715e207e02fa,0x175385e5785f6e01,0xe0a1f0ba667d0b98,0xf3390f057f02df0b,0xe99e8e17017f15e3,0x1be174cefa1731e7,0x799ea703ea9f4cbe,0xee9b5f547eb5e8fb,0x74e17ea9c0e5bec7,0x8b7ddc62fc627c61,0xff6e30be2ee073ef,0xf3a9c0ebba8f101f,0x53edd4efbc357d4e,0x13fe0abe057e183f,0x6dc0fb7181f0bffa,0x2f9de17df95ea710,0xf45e23fe0c7bc0fe,0xdec790f0390f03a2,0xf76bf9de0731ee7b,0xe63c0fb7b1e07c9f,0x3bc13be63c87829f,0x814f98f21e99e581,0xc2f7e0590f2c5e7d,0xce4733f667d2eee5,0x90f2c0e590f01dcf,0x93cb03a4f159f2c0,0xe1643cb21ee5fe1f,0xfe0e7e977773839e,0x998f4cbd73ccf39f,0x93cce63ce78bbf97,0xa43f439fa5d1cce9,0xa4fd2c8796a72c0e,0x175f058b9fb9c8e6,0x7eccfa5ddcb21e5e,0xddcf93cb21e93c5c,0x7cb21e674cc7a659,0xf2c0e590f01dcf9,0x3cb03a4f157f2c0e,0x397f87ef839fa5d4,0xf738095f39e997a4,0x3f439fa5d1cce9a4,0xfd22f0b7fb5d17b5,0xc0e8bc5b7c5afc5a,0x7f77b0f6bccf6b87,0xdfa2f6bbb5fa2f03,0xbaf99f0bc0d1f6f1,0xf03e4f03824fdc6f,0xf27828f811fc2f73,0xdfc9f4771bf04ff7,0x4df03e4fa381ce7f,0xe167f2d4e581c2cb,0xe0b39ccfd99f4b7d,0xe58878b1f97b72c8,0x79643d27ccf2c879,0x9f4c7e9643cb0396,0x72c0f5721ede3ee,0x6fe93ded7cb038ba,0xbb78f849fa5d4f73,0x839e997a1cfdabd1,0xc87d1cce9a4fd0bc,0xcf0b0f82e93d6e2b,0xfe2bbe770b9dcc78,0x5c56fcefa17f385e,0x6785e678567d278a,0xbf9ddcffd27bdaf8,0x5f6f33f37927fcf0,0xf7f0b9dc2e7731e1,0x721e77d0b98fb9e9,0x3cee93c247cee63d,0x278aafccf153fb9e,0x9a4fdf9e93cee63d,0x278a8fdcfd9bd1ce,0xe998f4cefa774cfd]:=by decide +kernel
theorem a2:Q 32 [0xbb0962278c1cdc6,0xe02c712c2cfd891d,0x8fa7050719eee313,0x88d8e35896ec2376,0x1dfa78cc78d8f1b1,0xda05fe070980938b,0xd716eb37146ea591,0x9447148ead816711,0xeeea584788eb523a,0x88f77511dae3d96e,0x3daf75c5d46ebd84,0x6ada73c0a7c09824,0xe02d6211f5ad6b23,0xa23a91d5b02cf5a,0x91d447bbad61f7f1,0x1d6a4708c476ba88,0xfa71ed48e3dad71a,0xb69cf03813049d48,0xeb5841fe16b54bad,0x641bf18948ea4751,0x1c82fd447bb8f6a4,0x71ed48e288ea4752,0x3816711eeea470fa,0xf8b391d48e2ce47b,0x388ed104f9cf0384,0xc1270158eb5ad6b3,0x7230288ea715ec54,0x8e288e3ffea47523,0xa91e31388c8ea475,0x23a91c23ed48e3da,0xd7188ed39e04fe13,0x1270e723d6476bb,0x9c81fd8f3763d608,0xfd91fcfd91eee11e,0xee4753b1c7cfc8fd,0x88ed723902ff647e,0xc8fdf9c8eb3fbf39,0x1f4e63b5c6fc097c,0x26093802c713391f,0x6337900f63de623c,0x8177f71ee313a3ec,0x48e47d8f647d891c,0x8cc79ec6b6a4f023,0xf098093acdd6b080,0xfc152ea5e722a375,0xad48eb5a91d447d3,0xa88f77cc8ec7d3a9,0x1c1447bbaf659c8f,0xd8a23ddd4bcc4796,0x7ed48ebd96723ace,0x238d39e0709824e2,0x1f2b6bd633c0270,0x3ffe47bb88fd91fb,0x11daf5e9c01df03c,0x9da76810f81c980,0x9387f7dae33dae33,0xdf70cf1771ef81f7,0x711769e2ee0bf170,0x3d7fa7680ff81c98,0x24ec71fbf04ff713,0xb4f07e7c4e7707df,0xc7d7c4e3e7e773de,0x273b89c4789c4789,0xe2ec759e00ef35fa,0x709da03be0726024,0xe1f1f2b6bf9f57d6,0x33d5f5c4fdd676a7,0xeeee23876d3ecfad,0x4e0ef59e0077e9eb,0x680df81c69312705,0xad6b146eb5918523,0xa91c523ab616711d,0x6796e288f1751bc6,0xc71188f17511f4e2,0xef4e5ba88ed7523c,0x647ad191e375da73,0xc0e04c127238f7f8,0x56eb89fb9b811c2d,0xc11f4eecd782df4e,0x3bd38ebbe0709824,0xe1edf0037ee6e020,0xf011d171ebf00077,0xe9daefbe0709824e,0x7a7db72c87b6f57,0x1e7f6dc2e3cbedb8,0x5f657e9b7cde0b39,0xc33b6e5bf6f63c6d,0xc2f7e58baf9c37cb,0x165f0b8b0fb6e2ea,0xe233e0cedb96f39c,0x173e674cbd06bf03,0xdf33e97470ba617d]:=by decide +kernel
theorem a3:Q 48 [0x51be28bfeb8cfa,0xc4f5cdd8e27ee6e5,0x13e287f23c8f0476,0x3adfb11f4f5e9fb3,0x5f5e9fb35f5b4e07,0x7acfeebd398e6be2,0xe63c5f4fb3da09be,0x709824ec7285f05,0x7e281f139dc13e9,0xcee4ffe09f7c8fcb,0xc471388fef4e4751,0xf5e9ebd381df03fb,0xd3d717d3b82f89cd,0x7e9c2759fde9eb8b,0xb412fc0e4c049c9e,0xfc9e7c9dfc9d7c9c,0xfc9c7c9bfc9b7c4d,0x7e4d3e4cfe4cbe4c,0x7e4c3f03c97fcd79,0x2efb4e24df239f35,0xfa722ff40f25bf35,0xfa7259f6824f81c9,0x824e257f23eb88fe,0x5e189d189c8c7786,0x278fb0c957c129fd,0x9d6e128f9671de24,0xffb3f76723c75c75,0x91877926fa363c6b,0x78fb8eb8eb8d6e8f,0xaf198f1f71877914,0xfc61ded047f038d2,0x6093925f924ff5c4,0x8fe48be276389c90,0xfd8e2763cdc907cb,0x723ff23df63adc8e,0xfd8eb763acf5b80e,0xf59f03c8e7c1df17,0xefd38779af63a9d,0x8eb3da08be071a04,0xc12ed711bfa5ca7b,0x646be376cbac23dd,0xc8f771bddc8f7720,0xfec478b8dd4e378b,0x8dd4e378b81df171,0xbc5ebd391f4e378b,0x8de2f5e9c453e23b,0x48781c09893adc8c,0xfcac4f589d8e27ed,0x4f37231f011d8eb7,0xef4e475395b4e45f,0xe077a9eb8b81deb3,0xd8ed3b410fc0e130,0x49c16f116f94f5df,0xb722bf17729f77f3,0xa9c8bb82fc5f4e45,0xf4e453e59edcde07,0x9893aab05acbbba,0xb8e440a4756c2cea,0xc8eaac4781e11dae,0xa23c8f772b776ad9,0x1cf7811dae23847a,0x302384623b4e781c,0x9bc1275227feb91,0x2fad6a475ad488fd,0x8e443ea5d6d7cd8e,0xb58f6b5aab054ba9,0x79c88083fd5cea97,0x151101f8a97201f1,0xfdf52f31fbf512a5,0xd47c7c545731eff1,0xedf21ff21df00f7c,0xefc26f049c59bd6,0x2ab2e3912f5d4471,0xdf8ae756c5442ab,0x6ba971b1d1808ead,0xaeaad4f1b1cb708f,0x51bd7175ad6b08d5,0xb40e7c0e04c12714,0x56b5977757186ec1,0x447511f4ea4756c5,0x9c008ed711e313a3,0x2391823b5c23e9d,0xdc6b776aebc5e356,0xd39e0702609388e2,0x88e59b96d78cc715,0x60ac756c475219f1,0x510aadaeb5ad623c,0x62711d6b5823846c,0x78d8e2c711e356d0,0x37f0384c049d7712,0xebbb63714f2e6f0b,0xc25d774b90bfb1db,0x6384bb5d771bfdd5,0x8bbb5c37563729e3,0x78b97b7af4e63b40,0xd7c0e13049c67187,0x198f370e6f5c6662,0xdf8cc76e30e3ef3,0x215f8f3231b89fef,0x18de313a363c7591,0x8de3eb91f71d6466,0x3c6c78eb6819f81c,0x26024eeb84f22723,0xacf09cc709c36d8f,0x1793bd633c313b1c,0x84fc271206db1ca7,0xc9dc39b98f211cde,0x46e04613fde5b0c2,0x71f9f01b722700c2,0x7147031f0384c127]:=by decide +kernel
theorem a4:Q 64 [0x59bd6163,0x9156dd6563eaac47,0x166f858e44b52c55,0x6517e232d4b023d6,0x23bb2dc50753a8de,0xb8b88fae25a8deb2,0xdf1ab6833f81c098,0x24e0a27acb188f46,0xadb0a23a88fa7167,0x76a002393bf88c23,0x88d8eed46f594f04,0x7771baeb3ced4eae,0xb965fc6ada73c0e0,0x4c12752c9f09d5a9,0x584e1de13907539c,0x7237f0513d60341d,0x5ee054be2341d456,0x1393af81a0eac061,0x3921fa0ea1391af8,0x6ac26f065f0384c1,0x270166f5c618ab6e,0xb2aff05ad44752c7,0xf8f31ad70e2ab283,0xf2d62391d6a372d6,0x8e8d8e35a8deb29,0xf198eee331cd7898,0xea7531e2ed063f03,0x84c049dd709d44f5,0xe9d4ac2731c27016,0x6e63c889d5ee0118,0x9d4378a13940f80c,0x4ead80c4e227509d,0x7786138a3830f81c,0x26093b32311e8c1c,0xdeb8cc79bb1cab7c,0xb3b1d6763e658be,0xc72c3f8c2f996461,0xde4dfe23ee3ae30b,0xc6588c77c7dc61de,0x583f185e30efdbc6,0x63c7dc66395ffc66,0x3a9e331cadfda0bf,0xe07098093baf275c,0x2731c2731c274807,0x21cdcc733c80f002,0x9df8ccf258184e4d,0xbe0313c960313862,0x70c2722bf0c271a0,0xbbe0709824eeba94,0xafab52b71d5a6e63,0xa6e52bdf562ab531,0xe466fde9c0a1c8cd,0xc523e2b8e4d7e039,0xbab6039b8cdd5b9b,0x918f869bb1caefda,0xb7e0709824e2bd4,0xe573ed76d4ef76bb,0x6d77b91bfb7177bf,0xde6e56fe03c678af,0x2b5f2b3f6cac7dee,0xdbddb2aff7bcdcab,0x7c07b6f7151fb603,0xe6e537e0a27c9ffc,0x9a7db9b8d8957c90,0x7d372abf2a9f682c,0xf81c2624e2d65573,0x702356da88e0b3bb,0x511d4e047287f118,0x47765b9da9d7ba,0xe2e235b8823a9e35,0x6d39e0a7e04c1270,0x155f1c2356d8a238,0x59cb50011c99fc46,0x11c46c71047bb823,0xbb8d8e3bd679da9c,0x23dde356d39e0702,0x6093acdd44e153f8,0x152f96cf18962a3f,0x5ad48ea23e9d48f6,0x763d9d6e2ed4ea23,0xddc511c2ce5a91c5,0x11c997c59cb5238b,0x3adc947c8efc4b51,0x1eef6711da2a1f39,0xe0709824e02d6557,0x372356d8288e59eb,0x55bd653c04fbe047,0x23ad7b008e8d8e35,0xa8deb29f198eee33,0x1cd7898ea7531e2e,0xd39e0a3e13012799,0xbcd614ffa738f39c,0xe4a77f32c537f35c,0x91ecf5cadf3ae56e,0x59d6fde7dc9659d,0x6e23c97fc59cb92c,0x93fecfdd9c8eb75,0x3e6238db9e070982,0x4e02eb1386753965,0x33ea7297f0585b95,0xe9c76a72d4e077ac,0xfed4e5c5d4ecbddb,0x4c7827f84c12755b,0x8a57c293f02e7225,0x8a47d6b523ad6a47,0x5ad48f9b1e56eb58,0x5ad6763c891fb538,0xa2392ef8b396bd8b,0x3adc4b511d4f988e,0xd147f9cf0384c127]:=by decide +kernel
theorem a5:Q 80 [0x16b23dd,0xd5aab557c711b629,0x1d48ea2396723a80,0x8e317f231bc6375,0x23a3238d676a471a,0xfb5388f1b1d5a73c,0xe342624ea475ac3,0x93f152ee79deb5a9,0x1d6b18c546ea4752,0x3a88e723ea23ddc7,0xb523891fb38ff523,0x8a239c6fa91d4472,0xce47291d48ea4752,0x38c57cb3f76741ea,0x471ed48e247eeceb,0x7568e2fce781c693,0x12723d6713e47387,0xf385f383f1c0f9bf,0xfd66fbe6f7e6f3fd,0xd66efe0dd7cd67cd,0xcfc8fd91cba7fb53,0x9b8f81b7f9b6f91f,0xb23f6a70673e627e,0x47ec8f772fdf128f,0x91df91da6d7e6d3e,0x12be071a24e03870,0x1ef3c60e1b3f91f6,0x26cbe8eb07b1ec3d,0xd9c479ec3d8f60c4,0x7d1f635a323c6471,0xbb0f1ee7b0bf9c6b,0xef4e173fc7d891fb,0x363f92de363a376b,0x3c6b6a4f093f1a4c,0x1275e3ad60adb9ca,0x7ad65ac63151ba88,0xe6c3ea47511cd7fd,0x447bbad6a23974f8,0x91fb35df5238a475,0xeca47b388e2472b6,0xad81aaf03ec35baf,0x60c8e2ec35ba8a39,0xcf038d2624e03d70,0x1fcbc44e11391bba,0xe7b1adf83d8f61ee,0x4247ec7b1ec8c77a,0x3ec48f3d8d71b1c7,0xb47dc877cf6247ec,0xd67e31de2479ec48,0xed49e11fe349824e,0x47357f355f1a9f9a,0x8fd6471a7f9a6f89,0xfb34bf349f047bb8,0x8ea7ec8e030bf077,0xc5c0ef35fda9c8e6,0x8ffdacf238123e11,0xbe349893af1d6b0d,0x17c54bb9e77ad65a,0xc63151bad6a47511,0xf4ea23ddd447bba9,0x1ece3bd48e288f77,0x5eca472ce47ed7b5,0x2c184f96741f675b,0xaf62a47123f76724,0xff51a73c0e349893,0x8d0fc683f189e31b,0x88f3de189d189d18,0x9e3838667fe8c4e3,0x3dfb3aaf19dfd9d6,0xe19cf967eece478c,0x77ace1df178c3be2,0xf18ef8c77c61df18,0xef8c3bd67c61df17,0x8d6f1877c5e30efd,0x3a3ebc7dc61de66f,0xf198f1877acf47dc,0x63beb8bb422fc0e3,0x49824e66be667e66,0x3e53ccbfdc17c65b,0xe657e329f327f139,0x92f991f990f8ef13,0x98ff98ef98df98cf,0xa8f317f315f313f3,0x11f55e61fe61be30,0xbf309f1de5f7f172,0xf5f1deb3c77c5c60,0xfe171f860be3bd67,0xe9c77c0f24df239f,0x77981fb4227c0ed,0x260938c07c8fae23,0xf978627462723838,0x627462705fff675b,0x85fbf6723acfdd9c,0x8f18ef59c6f18dc8,0xc3bcbefd18ef8eb4,0x6b78c3bd4e8c3bcd,0x7c7dc61de453f198,0xf1b1e3ae30ef59f1,0xd6d087f038d26093,0xf5cbe7c1bb6376c6,0xe53db2f7f6389c10,0x7b0f20ff3adeeec7,0x83d172f5f0de2e3,0x75381de8b8de2e37,0x45d9781ded7af4ec,0x7d3b4217c0e13049,0xc16b5ad46eb751eb,0x5af5d6b1189c523a,0x91d48ea47523a91c,0xb391ca23979fad6a,0x3751ba91d48f18ef,0x23ed4478ba88fa71,0x23f6b3d6b8c3be2e,0xa478dd8baf1add5a,0x73c0e13693127178,0xfc1eb83d65dffd72,0xedfafae27eeb2ebf,0x2e9f0b9fc8fd9af,0x238b97c0b8fc1dfa,0x723c5c8a7d9791fb,0x35e5c3e1de35e1de,0x6bc8ed083f0384da,0x24eaac0a465a8af0,0xb396a596ea475ad,0x44eabe07ad6ab708,0xf9ed6ee1fe2ed4eb,0xdadcb7fc55bb1c9e,0xfc465a960497f196,0xa975b96f8c476dcf,0x38137824ea5bbf5,0x96dfad6b5a89d4b6,0x7eb2d7f513e65abe,0xc72d3f5ac4bed4ea,0x295f2deaac0b9c89,0x62b5f2bdf2b3f02a,0x7f2e7253fe25a8a4,0xfcb7828df285f279,0xf51512d4b2895fc9,0x27c4b54b919f96fc,0xc7bfc7b7cb47cb3f,0xc06bf069f09bc127]:=by decide +kernel
theorem a6:Q 96 [0xbc,0x7ad6b23ddd78e5e3,0x8862ad8ef7d4471f,0x6f8eafd52e5383f1,0x51355f2d6a58341f,0x231baab6baabd384,0x757a7183c63bdda8,0xdeb8bc6375ad1c1c,0x45c7d75685af81c1,0xa4c49c4753ebf11c,0xaf8f5b5c475e3d70,0xbdd87d776add653c,0x1dbfaa5c4753e9fa,0xcf9fca703e2a26a7,0xe5ad6b5ac470663e,0x46378faeb584757a,0x7183c63bdda8deb8,0xba3eb88b123fc6d0,0xb3f038d09bc49d77,0x4b9f2faee6baeed9,0xef6b947b653ca7e3,0xfddae4baee973e3f,0x6b9f0f92f876fae4,0xbb5d7706e53d58bb,0x9aee67e3729e378b,0x97b7aca7e9dc2fc3,0x756ebb42c7c0e04d,0xe24e73d5ced7dcf3,0xbc7bfe7bbe47739b,0xff80f7380f351f73,0x91eee47bb82388f3,0x2ff23f64751e23f9,0x791fce23a9fb5bf6,0x477dfdadcbb7fb29,0xc48be23c2bfc0e34,0x26f1277ded71edf9,0xecfdde77bcf29fcb,0xe778bb9ef705fbba,0x9cbb9ebf9479879e,0xaf9ef51ea761fcbe,0x47856f81c09bc49e,0xb3d3f0cf69c33c4f,0x170cf1e8f8e38af3,0xb89cee2b37df83d6,0x27ac196f8009c685,0x5f81c2624e0b591e,0xee15886ed5b148ea,0x472847511f4e59c8,0xea00238cafc8c6f1,0x8dc4747d71acee31,0xdeed46f5c5e363ab,0x4e781c684c49c389,0xf38e33f4ee67e771,0x39dcbbfc4e33cd78,0x79fe71cf7c2f3b8a,0xf3b89ceef3c0e5fc,0xd9feb139a7fd60ca,0x7c13fdc121f89c26,0xf0a9f038d127011b,0xf6a3c457845786ab,0xeb91e383a5f1c384,0xdefe319ec4f37e4d,0x37c23711b8327f47,0x71ad1d718de3ebc,0xc1c6e53c6b83e9d1,0xf5e5dd707d3c98f1,0xb1d1bb57176853f8,0x1c693049c32384e1,0x89c8e797e1386271,0xde793e19deb19e1d,0x619deb2eff0c4e3b,0xcf1fc271e2f86570,0xdbeb94f0cee0cee1,0xaafac32b9dff83a3,0xf8c3786f3e462746,0xd86d8184e64be062,0x70db0c4e0c4e184e,0x189c31470a5f038d,0x2624e373c3f36fbb,0x7f78bb85f9bfbc5d,0xb13acf0f07c6fee5,0x3c6de7f1ceffc0e5,0x7c37377fac6e031f,0xf013975f8d0a3f03,0x8d0983bdf2d63bbf,0x51bb9df7ad65ac46,0x37511d48ebd948e5,0x9c8e511eeea5833d,0xf23ed44753a88f77,0x5ad4473b9f1ee31d,0xe3daa0fae2f18dd7,0xb46471171add5a73,0xc277c1a4c49c14ed,0xfeae76beb5ad63b3,0xf2d6318a8dc511ee,0xe511cdb7cb391d48,0xea47523a91d6b063,0xbe59d07d9cbffd48,0xeb5a88e6b3e3da91,0xc48fd9d8fad62a47,0x1176723ff569cf09,0x9f1a73cebfc98939,0x1ceb7ceafeb23a9c,0xea7ce9fc8f59d2f9,0xd1ff758239b7f9c6,0xff647ec8f7723a9c,0x8ea70cefcc6fc8fd,0x88ed7239d0f9c8f9,0xb9ff7e7239afefce,0x47d3f647ec4a7e47,0x26fc25fc39ff39d,0xf26f1275e3d7a75a,0xc39bf152ee79deb5,0x96b18c546ea23e9d,0x48f67238efd3a91c,0x511eee5239672397,0xb5ec18cf96741f67,0x5baf62a471176723,0xdf51a73c0e349893,0xa5d17b5f67d6d70e,0x67c25ce5fc1bcbac,0xe57fb5df67f6a75b,0xdde2ecbfbbb8239d,0xddc20f51e7641fd9,0x1cb71a43c0e13127]:=by decide +kernel
theorem a7:Q 112 [0x1bdd7b7,0xf71bb6376c375647,0x7dedddc083fb11f4,0xe4735e0de2e077a2,0xe172f88ed0cdf038,0x13127212fbaf5de4,0x23f29ff76fff421f,0x17729f7759f7722e,0xe0bf17539af45d4e,0x5e7e59ed0cbf0384,0xc49cc394f6fee376,0xc37fb8ddbac4f875,0x1ed9ef083fe20f63,0xa0faf4fd759e3745,0xc0b8fc77e9c63b43,0x27c0e13049c672b1,0x3d6270ba0ea713a0,0xef808e1776a7eeee,0x57a7aced4f5a9eb3,0xb59e5c3fda9eb8be,0x9d97bbd3f7a7ae2e,0xd0c7f0384c127011,0xbf67bc6b1ac6b230,0x91c5b1ec48e059c,0x478b88dc44735eec,0x8fae048fde9e3768,0xc8f2c7569cf038d0,0x989392e00ddb41c1,0x2e16eedaeadae000,0xefd38ffbe0709824,0xe106fc05ad62c170,0x6779c2dae0161200,0xb243382cb78a81fe,0x42d422c2338e1c2,0xe833ed0b862f84c1,0x2775c2751396a752,0xb09cc709c44ef3ab,0x6276b80a47ac646b,0x57b80462751b8a13,0xa06f80d5b6061381,0x89d5b1470c3f0384,0xc12735cb1ae58d70,0xcf6e2e776b8d7867,0x82cd73bb6f72cd79,0x62b6eb3396102fc0,0x1391784e137860f8,0x1c2624e9008fb933,0xc617933816719e30,0xbcf617413f231388,0xfb92e30bcf6461df,0x1f721de82fe47dcf,0x7185e7b8c2ef3c60,0xba0afb4ee17fe130,0x12700ce044972ecb,0x6712c7bceb12c0b,0x38cf3d8961027c59,0xcb12e4247ed991e7,0xb1238d0b81c26093,0x805bc25c1bc582de,0x476b91eefdc5c8f7,0x7ed057c5bc23b5c4,0x1fda09f841e80fe1,0x7d847bb88ed208fe,0xdc0e13127ad03fc1,0x37c4e7704fa713a,0x5f808e409f13e9c,0x8e80fe03bd67e9fb,0x35e13e9eb8b827d3,0xd717685ef81c9809,0x3b0e0ddb1bb5db6b,0x86eac08f776c7bdb,0xec11d17705f1ba9c,0x6f1703bdae378b8d,0xe2e11e2f5e9c8fa7,0xaf4e47685df81c26,0x93a811eb23ddd59,0x78e21a36c523a91c,0xa472ce472ab04753,0xa88f23d5588f23dd,0x86abddab6473de08,0xe0cd7c8fb8fae23a,0x38388b125fc6d39e,0x70693127202fa01,0xfa00fad63fff3fdf,0x3fbf52eb6bad6a5d,0x6713e7f3e7efeb58,0x9faff67e7eb5aab1,0x52e7d7e7cbe3d1f2,0x9e7f8f17c4783e0e,0xb7d52e737e733e53,0x87f393f385f15135,0x7f1a2faa5d4b0d0f,0xcccfd45437980f97,0xcfa8f8f8a978f88b,0x257f249f53f1f3ef,0xf02e7c2dfc693127]:=by decide +kernel
theorem a8:Q 128 [0x6b9635cb1,0xae45edc5ceff72cd,0x79633c166b9dcebc,0xee2c25db4b89cb08,0x7be002709bc37fc0,0xe1312723aeed7110,0xfc25c1bcbafb8bf6,0xa723b5c8f77ee2fd,0xddfbf3f77708ed72,0x3f7e776107a8f1d8,0x11da441f21e07098,0x938dd0ffc09fee27,0x6c4f1721ef84e020,0xf8b88f51e2720f45,0xc378b83bf4e13c5c,0x4f1704fa713c0f68,0x6ef81c9809390efc,0x2b6bd633d8e2763d,0x7f7023b0f23ddfb2,0x3f6b3c11daf5a9d8,0xf03c1ded7adaf5e9,0xc3bf4fda9c3be2f5,0xe9d8e6beb686df81,0xc2609381bdd7810e,0x7c0ded751b8b721b,0xc6eebc5b1ec000de,0x21c1006f10bfd0e0,0xa13f8425f06f2b0e,0x4ce23e3e87c3a5c,0x2f1f2b9d0dfdae70,0xd9f02624e09735c6,0xed94f29f8e4baee4,0x35f25c6edf5c976b,0xaee0dca7ab0bb8dc,0xa78de2e53d7a70dc,0x56d0d7f038131275,0xdcd76daea765e6b8,0x9d0cfcee33c09736,0xe3806e27ac6fee00,0xbbfc271475381c26,0x24e1ba83736ad8dd,0xaea776dae1b6378b,0x82b056c6ed753b83,0x7060b5ad65ac2336,0x847ead95b0db0189,0xd6b0cd96b284dfd8,0x1c0989388eac4756,0x358de2e25d633c47,0x57358de2eac078e2,0x77030ab04b1ac118,0xdc55a10f89606270,0x2271ac309c184e5d,0x7e91bd81c0989380,0xde21c100dea729,0x1e41bc247037bef0,0x6f2b0e07b1ed46e,0xa3761c1bc6b123a1,0xdd948e56b9c34fc0,0x2624e9745f5b5c09,0x706f2eb6d7770bf2,0x3a9fb431f23ddc08,0x3fb238d9ef6c476c,0x174f88e28e43c0e1,0x31270506e520f56d,0x18291d5b511c59c4,0x1f770020f2311d48,0xe20f291c41e11d48,0xe569cf03804c49d5,0xb56c42ff152eb596,0xb21c51bab6a23c5d,0x447bba1c83e2ead8,0xf6a471447bba91d4,0x470b388f77523948,0xe8741e8717b523a1,0xdd948e5690b7ce78,0x1c0989380c3918dc,0x41f2da3061c4388f,0x1c98729e0107fc10,0x7a311e7b010785cf,0xe8c478c8edab868f,0x813049c07ae22702,0x3ac45783d8f61671,0x1c5dacf2dc8d8e26,0xb11bc8b790ef5389,0x1fb42bf8cb74647e,0xcd7cd6247ed0a7c8,0xeb123b527867f813,0x49c5b1ac427f052,0xe35887046e23716c,0x4478b888f7751ba9,0x1e46e2d8223a9c48,0xe16711c447bb8962,0x1d0781ec7b43bb15,0x23a469cf03813127]:=by decide +kernel
theorem a9:Q 144 [0x1,0x32fc6ed8dfeeda64,0xf898fe376eb4c5f2,0x52fa51f8244f820f,0xacc5fc6f171bc5c6,0xf171ba61fd7a74c1,0xf4bff133f8fbfd68,0xcfed0fff0384c127,0x41ef3c6ff725efa5,0xdfa0f4b9f4b7f4b5,0xf1ba59fa58fa57fa,0x56fa55fa0f8ba0f3,0xde83e2e471f4a9f4,0xa7f41ea3c94be947,0xe090fe083d1bfc62,0xbe627e265f1f5f23,0xa32fb5287d27fc3f,0x7c0e4c1273dc36f3,0xdb7dde79b139dc41,0xea3fee41ff713841,0xff41f171bc5c3718,0x8f89f7c27fba2f5e,0x9c4f03c276b95f87,0xdf9301273dc36f3d,0xbfb9b7dde7fdd277,0xeb3b820f1ef13820,0xf45c6f17fbb82f8c,0x3fc4c7e09da713b4,0xf81eecfed72bf0f9,0xf26024f8779e3779,0xec3a4df9267dee37,0x497f7be1eae92be4,0x93f238fa0f8badcf,0x788f81eb751e20ff,0xb9078f788f041e47,0x30df130f823da491,0xf6f1f0393049d8e9,0x1fe091be273b89ce,0xe27d39dd22fd227d,0x21fc4e7713847a8f,0x81e0185f8efd38ef,0x485f81e907e2781e,0x13e9c4f03c13e9c4,0xf03c0f7f0f5f26f0,0x127c3bcf1b94f61d,0x207c8ffef7c3a3ef,0xbdf0f5747bf479f4,0x1f175ba8f7ba8f8b,0xb82fadcf7bde2eb7,0x51e041e23d47c0f0,0x83d027cc27c4bfe0,0x8ff38d6f1f039304,0x9c8efe3729edfdc6,0xeda3af86ff71bb75,0x89c8e7e471f11bfc,0x20f1de41f171bc5e,0xbd38c1fc77c5c374,0x5c305f1dfa7077b4,0x3cfc0e13049d8e8d,0xbe09fee2769e235f,0x89cee234fa33fa32,0xf89d18fc47a8f139,0xdc4e23c4e23fce27,0x8b8c1fc0303f1df0,0x3e2e4b3e2781e274,0xf25bf09d03da1e3,0xe0726024e1187c59,0xae117fc09791b8b1,0x9c0012e04012e08b,0x97922bfa28f8b10,0xe89be1162286f296,0x8bbed2c3b7da1312,0x741cd8b63745bf36,0x6b8b65a9c41b9b75,0xc2704dbdc10edab0,0x8af11b8046d83736,0x8abe03736897e0c2,0x70189d228e1d7e07,0x684c49c2d4e459f0,0x97eb8af05a9c471d,0xa9cb5396a723b5c8,0xf17efcfdc5fbf396,0xa7107a24f8ec23be,0xf11da43c3a7d2709,0x893915fc1bb6376b,0xb68abe3729eda29f,0xd627041f775bddc6,0xfe75bddd8eb706e8,0xb92cf8dd4e3745dc,0x17c6ea7af4e1bc5c,0x6f171bc5c6f170ef,0x59f5e9d8ed7af4ec,0x7d3b439fc0e13049,0xc8a3e35c67baf44f,0xf35e33c5dfcf77f3,0xa9c8b92cfb4eecbe,0x45da770bf69da1cb,0xe07098939137c6e5,0x3dbfb8ddb1bb6897,0xe376eb139127d6e7,0xbc083d8eb71bc5c6,0xf171ba2e4b3e378b,0x8077acfaf4e63a9d,0x8ed0e3f03b49824e,0x111fc01bf31b8b72,0x1bc6f17037b5e56e,0x1bc08761c4b4806,0xf2406f443f906f08,0x7fe8761c4b521f0e,0x9751332c50efdce8,0x8bed73870f84c127]:=by decide +kernel
theorem a10:Q 160 [0x43b71b6293f9497d,0xe37148fc871ba1c,0x37a1d2eb1a1c83e2,0xe8741ed9ef438dd0,0xeda1c83e2e8720fb,0xbd9d8e875ba1d07a,0x1d07a1c83c43f687,0x2396741e8741e872,0xf523a1d07887ed0,0xe41f770ce7ece47b,0x3a976723b4a43ee5,0xfe0709824e9745f5,0xb5c51ff09706f2eb,0xed7770bfed4e476b,0x91eeeb78bf777efc,0xfdddfb5dc20ff3bb,0x83d478ec08ed28e,0xf90f0384c49ca37e,0x3729edfdc6ed86ff,0x71bb7589ca33eb73,0xde041ec720f8b8de,0x2f5e9c6f1706f170,0x3bf4e31da23be070,0x9824e0976bb6d725,0xd45fc375611eee47,0xbb88f77edbec4745,0xdc2fc6ea71ba2e1b,0xc5c0ef8b8de2e5a9,0xc8fa71bc5c19bf88,0xed21e0702624e515,0xf0adaf58cf6389d8,0xf5fdc08ec3c8f77e,0xc8fd91d4e56d3ecf,0xad4ec781e47ec6bd,0x5b5ebd381df1763e,0x9e2fb3ebd3b1cd7c,0x5eb688df81c26093,0xe1c53c6ed8ddb5de,0x376eb9b8107b1d6e,0x3dedc5cf7b82f8f7,0xb6bbcf7b9df8f7b6,0xa3ebd3adcd7f2f76,0x7f03719af89efc63,0xb5bc7c0e137824ea,0x27ea23f87fbbdfef,0x87fbbdd43ffeea1b,0xf8779ea17ea13f87,0x29f8714f27dfbdf0,0xe9dbef7c3a71fd5d,0x347d32fd2f7d2efd,0xef877b926fd23fc9,0x3e87ff877ba3bfa,0x7f999f942f93cf8,0xfdfd5d1b7d41fd41,0x7c119f117f26f049,0xcf76df736f3cdb4e,0x77107fddeea3feee,0xbe10789dee06e32,0xbf138f78a7b85fb6,0x3de53da763b4f503,0xf501f13bf827688a,0xf81c26093b69ffe7,0x7fbb7173bfddb8b9,0xdfee274fdf3b996f,0x93efdb7ddb3ba75f,0xb6f7139dc973e96f,0xedb1db499f23ff82,0x3af8653e275f04e1,0x37889f81c9824e7b,0x8dbcffbb6fbd6771,0xba5af9b45dee9f3e,0xdbdc4ef70dd171bc,0x5c37193f8a0fc27f,0xba2ed389e0784ed1,0x11f039301271ba8f,0x7dd177dc9efe7769,0xec387779ff73dc4e,0x1706ef3c2e53c371,0x3e1dbfbb7f70140f,0x87e7c2714710ff03,0x93049d3d7de7fdde,0x7a79fa78fa77faef,0x4edf275fbcfe9ee1,0xbe99fe98fe967ef3,0xd25fd237d1f7df74,0xdf325f70df46bf1,0x4710df03931a7b86,0xde7b6f3fef59dc6e,0x963e37f77ba2ef74,0xe9ffba73f89dee06,0xe8b8de2ff7705f19,0x1f89cfc13b4e2769,0xf03dd9fda217e072,0x6024e29e79efbbdc,0xfb85fa7fdd397c33,0xc2ed3d874e3f3ddf,0x70bf4f6de7fdcee1,0x76d2bfc7be1cef87,0xd8c87c4e3e1dc68,0x84f81c9824eabb4e,0x9dc37eb1df97a66,0xfd695be71eae27ab,0x89f4f574e1f19e9b,0xfe00efd3d69bbe33,0xd36fc4dfe13b4f17,0x19e9b3e09da78bb4,0x41fc0e4c049e6e9a,0xfe1729e278b8cb7c,0xee9abf174d3f0bb4,0xf13c5c2ed3e6e9a3,0xe1dc2e99fe770b9d,0xf97a66fa62fa55f9,0xdc2e495f3ba3dfa3,0xcf8063fe26df04e8,0xd3e34417c0e4c127]:=by decide +kernel
theorem a11:Q 176 [0x25ca7804baee25da,0xe7b92e3d80025c64,0xa004baa2f8a8825c,0xf7144506f90de2d4,0xcea83ea7fe52d51f,0xda589bf84c12723a,0xeed71517c25c1bcb,0xafb8bf6a723b5c8f,0x77ee2fdddfbf3f77,0x7eeee23b5c8e7610,0x7a8f1d811da543f2,0x1e07098939507cad,0xaf58cf570713f6d3,0xfdced4fdddc473b3,0x5fda9eb6bd6a7077,0xacf77a7ae2f5b5eb,0xd3ade2f5e9c83e9e,0xb8badcd7d717689a,0xf81c69312729ffba,0xffb94ffb94ffbb7f,0xfe0f14f7d4e53df7,0xf9d4f1706bdd9fc8,0xb9af8b8d7b44cfc0,0xe342614efc59ae14,0xe7c09791b8b19c00,0x12e04012e08b9533,0xf05825e546fc0829,0x6a6fed2c4c7c0989,0x385a9ca6be12e1bc,0x6e0b5388f771da9c,0xb5396a723b5c8f17,0xefcfdc5cb5396a71,0x7a8cf8ec08ed21e,0x25fe04c49ca67e0d,0xdb0dfee3729edfde,0xb138083fceb7bbb1,0xc83e2e1bc5c6ea71,0xba2ee0be375381df,0x171bc5c6f17077e9,0xcc753b1f4ed12df0,0x384c12730e53d871,0x4f438dd873dd87cf,0xe3729f25b6d7cd8,0xe01870870df9e1e4,0xbc396f59187149fc,0x4399e52f8751ffcd,0x873dca37f25e1d57,0x226f887c3a1d2e34,0x3f146fb32f3515fa,0xba98fb6ae257e130,0x49d871bb6376d778,0xddb2de53eb9b8de2,0xf8752ff292f8ddb1,0xb94fc3b1f0e3de37,0x8b8dfee3775f1770,0xbf1bfdc6e5be2ecb,0xebd3f5d6781b8d07,0xc517e31da253e070,0x9824e1b861bb6378,0xb86776fee1b861bb,0x6378b86776daeac2,0x710e6cee0dc19dc3,0x36970336c7148fc8,0xdb8eb236c36c336a,0x270db036c336a2fe,0xc4ea2706587584d,0xe24fe0709824e373,0x6fbbcf6b9b13a96f,0x9dc0debbdefd3db3,0xbb67bdee2701edae,0xf1bf4f0371386f6f,0xeedfdc4ee1be44bf,0x9c51c497c0e131,0xa30ebbc6edb0e7be,0xb9b8dca781bc6ec3,0xc5f0ea57e53d4a7d,0x8f8706ff7075e2e3,0x76b94f65f5c1c63a,0x9d8f0bf4fb3da247,0xe0709824e016f65e,0x2de29e976b8a7bdf,0xeedb9633c05bc4b8,0xa7bdc584b83799cb,0x1b79ed963633ff4d,0xc6edc0e1312775c2,0x79138de2f2176fee,0x6384e189c6f1709c,0x3138de2f2589c679,0x33790b81c80f0e6f,0x258627ae66f21708,0xccf35a3ec313c89e,0x4270c4f227031387,0x58313862706270c2,0x7fb8d121f0384c12,0x730f176de78ddb0d,0xd778dca7b75cdc08,0x3d7763adc7bc6f17,0x1ef1bbaf8b8f78de,0xef1770bfaf4eb759,0xe06e33df143f8c76,0xb78f88ff84c12710,0xe0dc8c376e30de30,0xddb468741e1b6872,0xf10fda1c8eb3808,0x3e2e20f8b883c470,0x83d18083e2e20fb,0xb88f18ef11e311e3,0x23b5cbfc0e04c127]:=by decide +kernel
theorem a12:Q 192 [0xce63889cc,0x74dc170670194dc1,0x7499c2ea70248b03,0x3b89338960697e19,0x9c5637cceaebe066,0x719b85d6afda1714,0x1f09824e5a9cb2de,0x596f2daf376bad4f,0xac2fcdd69fc07aaa,0xf99d697cb19e5a9c,0x2cb47f3701eb43e6,0x759ff0b597f591f3,0x380f3397772df372,0xe6e917e599cb9b8a,0xf1adf9a4fa6eb3be,0xb37e0adf89ff84de,0x24e00f62b33f31c8,0xc96597f05dc848e5,0x83d8f6489f1672c6,0xb16723c96247ed5e,0xfe42e3dc85c48fda,0xcafc961753891fb5,0x7df2ce5891da93c5,0x67c09824e2ec4e2c,0x9f8183cc72325964,0x7c7b1ee56e3dc85c,0x48fdddc1772123f6,0x121fc59cb1238b39,0x1fb53c96247ecdd7,0xcb3962476963fd27,0x8abf84c127017627,0x1762708fb2c6f83d,0x8f63d8f72111c7b1,0xec7b1ee31de23ec4,0x8f2b71ee42e247ec,0xec7e56e3dc85c48f,0xd9a3fc877f9c8fb1,0x23b52789dfb527ac,0x5f93049c8eb13eb0,0xff591daf5ac2f91d,0x60fcb03eaffe27ee,0xb0afbe47bb95efc8,0xe6ebfd91fb11e2e4,0x75391d6791d4e485,0xf03be2e42bf20af8,0xefd3f6b3c853e417,0xf1acf877b4557c0e,0x2bcfabbf93127067,0xec4ec71385cce17f,0x399d5d7c762dca70,0x77c0f0b7f3f6a703,0x47f077f9fb59ed99,0xe273e2b9fab8f824,0xea756ff56df85ead,0x7ead3eacfeacbeac,0x7eac3e539d0f9baf,0xf9dc3ffcea759ea7,0x59e907ea7f3a9cab,0xfeabbe6b3e59ed15,0x3f038ab7eab3e24e,0x557f75c8f5b1daf5,0xaaafb1c4ec7ac08e,0xc3c8f7763f9c8fd8,0x23c5e07b82f91d4e,0xc781e077b5c857e0,0x3bfce47d3b1f4e47,0x68a8f81c2609385b,0xdccfc2de25f0e599,0xd4fb705bc12e0de2,0xdae12e733f8712f8,0x7481f0b0de84fe67,0x345f29ff203fdb81,0xc684c49c4bb5c009,0x71916bd8012ebb89,0x7bb9ee0025eee59c,0x8e5812e7b80b3f73,0xd8b53391d54fd98d,0x2c0e04c49c4ba2f2,0x5c5bc025c1bd5bb5,0x60012e4395b004b9,0xcbfc6d8097235611,0xffc08eb464de34b0,0x384c49cc394f0c38,0x21c37e1d3d800df9,0xa5c6ed70c3c5c0df,0x77010e037aa8fccd,0xd8e13dd206f12c38,0x91e4599ce2591d53,0xfc6b9c0e13049c2a,0x6f8378b780378b78,0x972471ae552fc4b0,0x37821c37e1d46b0,0x1be36c1bd8706f02,0x363d6461bf0e8fbe,0x11a8e35ce070989,0x385a9c58b785a9c0,0x588eae56e058cf02,0xc282ec16b58d7227,0x1ac08cb33a9c23df,0xa3163704b51b8a77,0xe46e0dec0e131271,0xb94fbbbb0f86ebb8,0x971bb6a93e4baee0,0xddae4706fdd606e7,0x2bfd80dcb06fda3c,0xf88e370690f03813]:=by decide +kernel
theorem a13:Q 208 [0x12ed76d779,0x2ebb3e1bf7584753,0x91eee47bb883fb11,0xe2e375386ea71bc5,0xc0ef8b8de2e5a9c8,0xfa7ee2e0d8fc4769,0xf0381312725d778,0x9722f06ffba17d5c,0xd74bae9f9ae45e6b,0x9178a7bdcf796a7a,0xbc8f0979ba5e6e97,0x1b79e02bdc74dc68,0xb3f81c2624e16f65,0xe6bb635c4e5d7f5d,0x5f35c097362c0371,0x381bfdc004e28ea7,0x384c49c2e9f8976,0xb8975de04bca5f0e,0xbbc971ec12ebbc01,0x2e042e6f812e2670,0x9796f0e212ec381,0x52d747c51cb165f,0x9893897bb8976b8,0x4b9b562d589719e,0x9721ca172fc097,0x11380978cd846c70,0x23aca4de28e581c2,0x624e173fc01ed711,0xd588eac47569b800,0x78141acb156b93e2,0x5ad635a6e3584759,0x9c447230b8118dd2,0xd147ec0e131272e6,0xfbaf5de5cbf29ff7,0x6fff5c9f17729f77,0x59f7722ee0bf1753,0x9af45d4e6c3e59ed,0x163f0384c49c19fb,0x13b1c4e1729e670b,0xa9cceb8fe3b638b7,0x5385fcfda9c1df03,0xc2dd4fda9c0d77c7,0x7a9fb5c5ff3ae1f9,0x8eb3d8fa7ed67b66,0x781c2609385c1f19,0xc7b19f3638ce0b81,0x9c084962581593f2,0x4b33a9c39a47f892,0xc4b244d5fe4b1589,0xf33ab7f99962aafe,0x175bff685c587c26,0x93819c212589601,0x9c248b2363892c4b,0x1ec7b96396f22de4,0xb0ba9c4b33adef81,0xaafc658ac3f99d5b,0x7c8cb1ebb42e29fe,0x4c1270113f721c8,0x5d19633701ec5dad,0xdfc848e583d8f718,0x9c4658d62323c962,0x47ed60fe56f1ade4,0x2e2ebadcfc98ea71,0x75d6dfc8cb123b52,0x78a6f813049dd84e,0xec270ef09cb709e4,0xb0ba9c4ee27585f0,0x113f601965a3f030,0x72356062701962d8,0xc2734ff92c42758,0x1f032c6b09bd6e29,0x7e13049c241cdd8e,0x675ccdc4c6cc2e5b,0x5f99bb1c8c4e8d8f,0x3d91d7237235bcf6,0x1a6fc75cabffb1d5,0x9fc8eb8d8f185e7b,0x8cc753c98eb67e0a,0xff8a4f84de024eeb,0x84f227efce1398e1,0x3862763ad8f84e18,0x9c2ea793b89d557c,0x481cdcc790eb901e,0x275a1f02363d6061,0x3a46f80eb96c0627,0xc4e184eacbe0627,0xc4ea382bbe28fe1,0x37824e1217933338,0x5e30bc99c2eb3fe0,0x59c678c2f3d85d6b,0xfc8c4e230bcf7185,0xe4b11f7185e43bd6,0xb7e30bc877ab1fc6,0xc746178d8f185e58,0xf182ea78c175a5f6,0x9dc517c26024e00c,0xeed0731c67009267,0xbc99c4b0232ccea,0x7033b893389603ae,0x4ce3599d587c0cce,0x358d0b8a1f84c127]:=by decide +kernel
theorem a14:Q 224 [0x4b,0xddc4bb5c4bb5c097,0x6f562d5897bb801,0x2e439425c5b25c44,0xe025d1791825c973,0xe460deb58b5aca13,0x797f7cb0384c49eb,0x9df77761f25d17dd,0xc4b86f4b97c737df,0x4ba8fbb8627f25c3,0x7b0ff97c7561beb8,0x38e5fd586fae0e52,0x3f4b7facb152fd61,0x37b03fafdf8b9f81,0xc1270001bd0e83d2,0xea2037a1c6e2dcf6,0x378b891dbbbcb1c0,0xde21fb14b86f625,0xf904b5f21c37891d,0x421fb12386fbba89,0xbdf8837d4b123b4b,0xf3ee70384c1278c6,0xe47bb86dd6d720f0,0xde31b91eee1b9078,0x6f1b11f875a1dee1,0x9dc621f061ff43a0,0xf4b985fe36e31bc6,0xdc6378c4f186f230,0xdc08c374b3f006f3,0xe8c51cbefe470384,0xc49c2cd78005946b,0x2d58e2e42e2c4b7,0x9c48e5ddc0b0b38b,0x239777095be2ce2c,0x8ea0f622c8e5b0ef,0xd9c25aa0f697d7cc,0xe0709824eb591d86,0xfd4badae23ab11d5,0x88ebc7acdf7e341e,0xad559630cf85e398,0x5fc6b2d6b52c44eb,0x5889d46f59caf8aa,0xc46370957e04637a,0xcddfd18d2f9ff607,0x98938bb138c2be0,0x60f31c8cbbac7b1e,0xe56e3d891fbbb82e,0xc59c8f3d891c254f,0x8b39624716723f6a,0x792c48fd9baf9672,0xc48ed302fa4f0384,0xc127067ec4ec7138,0x5c4e175389d84fc7,0x6b7ec2fdddc2fe7e,0xeee129fc0ef53f6a,0x7038ff371f1dea71,0xc8faaef9b9f83bd4,0xfdb08fb45c7c0e13,0x49c183fc25d837c,0x378dcbac20fec107,0xf6107a52f847ec30,0x5f88ed2f7f90f038,0x4c49c15a2f25d178,0x6eac20fec083d28f,0xd586e11fb0238038,0x131272c8796a7182,0x7c16c0fee72399fb,0x33e97772c879643d,0xcf93cb21e93d817c,0xb21e1621ee72d278,0xb4c87a6397fa50f8,0x39fa5d4f73836bf3,0x9fa43f439fa5d1cc,0xe9a4fd21ec07ec03,0xebffea721ebfbebf,0x7ebf3ebefebebebe,0x7e63f54ebe3e10f5,0xeff0390fc9e58ff1,0xf4e978a43e93fe4,0x3cc790f31fa43d97,0xe4f42df31e717e6d,0x3e43f57b7ca87c82,0x7cc7e90fa398f4d7,0xaff400de0dcdcb61,0x78b89ddb5deac718,0x3801bc0cda5c1806,0xf8cd846d836c5b00,0xdb136bb3e1b3f819,0x63584dee716ff098,0x24e017a7c5bdb6ba,0x5d778a7bdfee675e,0x7f2c6780b78a7a5c,0x53dee672d76fc25c,0x1bcce58dbcf2cce3,0x6365f4df6ebcbedd,0xb8b6f84c49c2b8e1,0x6b533c89eb051667,0x5a99c2ebc7e571cb,0x5a96475af62d6bd9,0x1d6abc3e175dff23,0xad58e2179638d6f3,0xa98ebbbed3b8b5f8,0x4c049c019dda0e19,0x9c6fe719e4ce178b,0x8966719e100d2271,0x2fb5dbf913d611d6,0x679760677499c4b0,0x9138d60eb03338ab,0xfb8d0b8b4f84c127]:=by decide +kernel
theorem a15:Q 240 [0x327f8b78a79,0x6d714f7bfddb72da,0xe02de25db2ef1612,0xe0de672c6de7859b,0x1ddfa6e376e303e1,0x3127025c5bc25c5b,0xc4bb5c370560012e,0x3025c08db2812ec,0x9be2d86d8b5ac075,0x9426f2c5ffc09893,0x80b16f058b785b5c,0x4756eb800594102c,0x2311c0e6e09ceb58,0xce22719c5c7fb80c,0x6e91bd8bef813127,0x12ebbb5c25d937c3,0x756475391eee11e2,0xe20fec478b8dd4fd,0xc5c6f172d4e47bb8,0xde2e1bc5c077c5c3,0xb9f11da43c0e04c4,0x9c325f812e87649f,0x25c7b0004b90e504,0xbb07f8a8804ba1d3,0x2fc51141bd4378b3,0x21f94b647f6962f7,0xe04c49cd74b96f35,0xd2e35c8bcebd2ed7,0x2cd7d5c679ae25cd,0x74bb6f72eae12ec1,0xbe8bc379667d2e36,0x993ee38d9c7211f0,0x9bc5e7c0e1312720,0xf01bddc00dd771b6,0xb9917c3ac0439b7b,0x86d8dd4ae461b88c,0x6e98fe00606ea2,0x7320f831472381c0,0x989388e002b5dce3,0x8cf0c6eaca0ad6ae,0x2571562ab118dc15,0x9317c00db41d6b41,0xd5bafee0c6f60702,0x624e0a0dca41eada,0x30523ab6a23a1c8e,0x59c41f770020f461,0x78475239078a20f,0x8b88ea472b4e781c,0x2624e0a562abe38,0x8db148ea47511cb3,0x91d40047260f918d,0xc11e31ba91c8eb57,0x6a471afb53c6c756,0x9cf038d09893990f,0xcadaf58cf56641f8,0x3d7f70afbe475388,0xec17fd91fb595f11,0xd4f5a9c25ff83be2,0xf5b5ebd38ef8bd7a,0x7077e9c3bd67d6d1,0x77f038d2624e4bae,0xe12ea3eee0de59af,0xacd723aefb3cd722,0xf35c8ebbbb0f8a7b,0xdcf796a723c5e47b,0x82f8107f6471b79e,0x2bc474dc690f038,0x4c49c2decbcd745c,0xd713b1ff9ae04b83,0x78b00dc4e06ff700,0x713e13a9d8f7daa7,0x384c49c4bddc4bb,0x5c31df825eee4ba1,0xd8e7c971ec12f770,0x25c87289703792e,0x267004bb07f83792,0xe2b27e4b8874bdf1,0x441c3f94b637f698,0xfcb175f09893a5d,0x8d7eefb3c633f25d,0x8c7dae62ff316f92,0xe6b825d89fc37b10,0xf96c33e4b86f30af,0x8e67c527f4bbf4b9,0x6970de85fe59c9f9,0xc2f953f907fb15f8,0x1c609f601f09bc49,0xc0012e43944bbaf0,0x975dc9716f06f25c,0x4ce00314f8971510,0x87525f2812f7706f,0x43a0f16a4710707e,0x5697ffcb03813127]:=by decide +kernel
theorem a16:Q 256 [0x16a7c396,0x170cea7023e9c005,0xb94e23bb29ddddd4,0xfabc08f1a7f03813,0x49c016f09706f17,0x7705bc8ed723ddcc,0xfe723ddfb5a5f016,0xf23b5c8f772f1fa0,0xfbbf6b5fe2de20f4,0xe1f0b06f2c58be47,0x699e7f6e34be1312,0x705bdae33ca7aefd,0xbe0fd5e0cefe675f,0xbb9174dff34e8b9a,0xf161fe9dace7e070,0x9893825daf77d5ed,0x8cfadaea76c678dd,0xb57f711d7723aeed,0x730efaf0f91fb238,0x5ddaf5b5c9bbe077,0xc5c6f172cd7d7a71,0xbbaf1bbaf2cd7d7a,0x71df5b468fc0e04d,0xe24e0b7b5cf5fc67,0x94f5dfb719fabc5b,0xdaece3ebbfebbd6b,0x7cb79ae53d36fdaf,0xb76b9d79af160fe9,0xda343e0709bc49c6,0x1c6ed8ddaedfdc6e,0x53dbae6e083eeedd,0xdd8edb1f0e0dd177,0x5f1ba9c6e8ba6cf,0x81ded71bc5c056fe,0x3bf4e2bff63b467f,0xc0e13049c2dae0b1,0x1d5bae0058504580,0x8c6e5ddc1673aab6,0x6ff19c6b19c55729,0xe07370031ba46867,0x7fb66df098938b85,0xe5a9cccbe2c8f5f5,0xc5799cb0471dddd4,0xe5a9cb5391dae47d,0x3b35fb34ff717edc,0x3ffbf3977753bb0f,0x88eb74d7f1d91fb2,0x39e1f96ed0cdf98f,0x667f09893baf275c,0x2731c139627fba40,0x3901e1cde4078627,0xac2333a333cd62a4,0xf9184e9abe0c4f25,0x80eb0c4e1d60c4e0,0xeb0c4e1d634667c0,0xe13049faecbfe0dd,0xb1bb6ca7e3729edb,0x2cfb1c4e083fce41,0xf175bddd8eb706e8,0xba69f86f171ba9c0,0xef8b8de2e378b877,0xacf31f4f5e9d8fa7,0x68cbf81c26093866,0x5f1619e198fc5ad6,0x2e66e2c4b33b30f8,0x170bc05aa5d4f47e,0x597fc0b0a328f896,0x670ac33e06b2dae5,0x94d1f00a9e0fa4ce,0xcbbe34ce32be1312,0x711c01598eac51c7,0x19156155aab19e23,0xec1586770036d079,0x15e83ab75fdc18de,0xc0e04c49dd74dd07,0x4dcc70af31d3700c,0x80f9bcf6c7021a44,0xe65bf4f606774cdc,0x4b09138d60f8e066,0x71ac68c9f81c2609,0x38659f00f0cf12c4,0xb101e5b2bf8969b8,0x7c80f9bb2af8961,0x5e01e2d807a6f99d,0xe407b6ca7e01e165,0x1f0af19ce407cde5,0x8e27095d85fe4646,0xb0ae03c2e99fe00e,0xffc5751c68c8f81c,0x2624e0b29cbac0ba,0xcb0b86735e1337c0,0x1de6bc31daeb7e0,0x709824e02de4b8dd,0xb160b792e376cce0,0x5bd93fc1b94f1b8b,0x6e53c6e2c371def,0xbaeddb8c1f813127]:=by decide +kernel
theorem a17:Q 272 [0x9722f,0x12ed70d47e12e6b9,0x2e876c97113825da,0xe04b83792e2d4f47,0xc025c872812ec4fe,0x2a24b8874fbf1441,0xe7f94b6a1f09bcb1,0xc5f0989398729e00,0xde7bb0f2c70c3821,0xc6f874806fcd206f,0x901bcf7481bd230e,0x2975166738b47fb9,0xda7fdae71c3f0982,0x4e0c3810e1bf0e93,0xe53c01bcf761e58,0xe00379ee30fe7901,0xbcf7481bd230e297,0x5166738b48fb4d3b,0xee71bff09824e974,0x5e972de976b825c1,0xbcb65bf4bb4dfbaf,0x699f4ba9d2ed74bd,0xdf0e53d2f77697ff,0x3a5eee4ba2f25d89,0x7f0e53cb6be551f2,0x5f0e9f3e972d2e0d,0xe59e6f963f90af8d,0x2bed27e383e37be1,0x378938023719b873,0x763c85c02c719bc6,0x33d8b48fc89608dc,0x46f189d1b1c6b465,0x88dc60e46eeb475c,0x6378d8f1b1d198ea,0x768ddf81c26024e6,0x8ff0adaf58cf63cd,0xd8eb3eb023acf23d,0xdfb23f654ff08ed7,0xad4ec781e0ef6bd6,0xd7af4e077c5d8f17,0xaf4ec735f5b46e7c,0xe13049c0ded706f,0x16f0ddd70ddd712c,0xde0870de975108,0xc1be4037cb718dd8,0x706f513880f030dd,0x3d7c0031470daf91,0xda37c2624e3753be,0xe8bbee2768bf3bc2,0xf01bdb3bb6bbdae2,0x701e01b89c378dbe,0xe9cbe00271471b3f,0x384c49c16f33df9,0x4ffbedd95fc5dfce,0x7bfcea722ee0bf17,0x29d17539e5f967b7,0x3781c2624eeb84f2,0x27ebb45f84e63827,0x3b89c6789039b98f,0x203c313cbdc08c4e,0x8c4f21bc0c274f3f,0x189e5b0189c3138,0x613b44f831386270,0xdb1471b1f0384c12,0x733fff5c4ec713b1,0xc4ec79bb2afb1f6f,0x37659febcdd917d8,0x8fd8f372d8faa5fb,0x1d4ed0ff770a5be9,0xefe9e3e077a9faea,0x703c7f1dea7342fb,0x41fb40f8427e3bf4,0xec78bb46bfc0e130,0x49c2bc7713bb7f71,0xdc271dc4b1dc4ee5,0xc2f1dc271de4ee27,0x19e042b80f9bc880,0x18ee9dfe001828e,0x35be070989381bcb,0x7896fb81bd778b68,0x76c1be437b6bbc5b,0x91380de2de0378b7,0x89729706f967ff12,0xc01bd8743c8df0ea,0x2ca3e0c43e43c837,0x8870df874edf1510,0xe3c5f4b9d9f7c51d,0xce357e131270ee8b,0xc777dcd8ee6f3363,0x76cf78ee138ee1a5,0xc770ceedb3df8ee1,0x9dcd71dc271dc21c,0x36376d73061ff003,0x1dd3afc00cee0c9b,0xc51c6a7c0e131270,0x37aef1bb6f79b80f,0x6e2e06f6c6e4701e,0x41f370de367bc05,0x5e9b8a3be1f81c26,0x344bb5c4bb1e6e12,0xe3729ed8df0ec7c3,0x837fb837ac0dcac3,0x1d47807f0384c127]:=by decide +kernel
theorem a18:Q 288 [0x6cbf6dcb6c9f6d,0xeaed8fedb85db17c,0x36e0b39c3396fdbd,0x8f05b15f9ce1736f,0xbb7d1757507f0676,0xdcb7eddea7ce71f8,0xf85d32f4b47c87fc,0x2fb57a385d30beed,0xc0f9736ed73ed43e,0xd3fecfbf2bd977f6,0xecbf2edbb23fb1bf,0x81dc37d747d6fff6,0xe07dbe81d51fd4df,0xd4c7d417f6e45df9,0x5fbb765ed87ef97e,0x88be86fe833e7dff,0x2bd36c1fd2cff21d,0xf95fad7ff4795e9b,0x5efe80b7825c1bc5,0x864ff16f4bb5c5bf,0xe53c5bccfe702de,0x25d8a7c1bdd799c5,0xbc97c3a97f858379,0x67dbe59be437ed35,0xdfedc74fc2624e25,0xca7812e7b92e2c70,0x25c58716a004bb1,0xaf8a8804b9ee288a,0xdf21bc5a99dac7d,0xabfca5b5cfb4b1d1,0xf02624e47bba5cb7,0x91dae635f0976b83,0x7975f777ed4e476b,0x91eefd94feeefdf9,0xfbbbf777eeee476b,0x91eefd94fee2e5bb,0xfeeee20f51e3b023,0xb4d6fe43c73fc262,0x4e25c35c6ed94f58,0x107f64705dc6ff75,0x60dd5f7171bc5ca7,0xaca7e9dc2fd5b487,0x81c0989398d7c6ba,0x2f761f29ff785e33,0xc5dca79ad7eee45d,0xc17da722e34ed6b3,0xf0384c49c16b23dd,0xc2b191afb53ab629,0x1d48e511d447d396,0x723a99c00478d8e8,0xeb2dc11e31b88e47,0x5a8dddcc1c5d7d38,0x23c6ed39e071a131,0x270671ef37f76bd6,0x67010794f33bef29,0xee17e17020f8b8de,0x2e1769e0dd8e373a,0xfa733c2f6b78f81c,0x6813358f95b5d87e,0xafac67ab19f0715f,0x7d3a9ebfb847539,0x1eee23f647ed6e7c,0xaa7e476bd6a70a07,0xe1dfa7ae2f5b5ebd,0x3f5e2f5e9c83e9eb,0x8bf5d67d71768e6f,0x81c693127357fbaf,0xfb94f3d5ffb94ffb,0xbb0fb7ffe0f7de7b,0xdab7daafca7bef61,0xefbc45d67a80f917,0x59f17d39af68e5f8,0x1c684c975dcd745e,0x2b0dd5823aefdb7d,0x88e6baee6baeeec3,0xfdc5db3de5391e47,0x8374fff561b82c9f,0x23b48781c09bc49c,0x354f92e6c7709c12,0xed712e363b8b1dc0,0x4b82b825c00cee00,0x67704ed4fe137960,0x70989380378ddb3d,0xe3729eda2fac4e02,0xf8bb77763841f17,0xde2e375381df171,0xbc5c6ed701dea763,0xe9da393e0709824e,0x1a97c9709c77012,0xe6ceed9ef1c7012e,0xae0970033b8019d,0xcaa384de581c2624,0xe0b29cbac4e338cf,0xbedcb19e0b63961,0x7ede72eee13f7c0e,0xf14e077e9cd785ca,0x76b9af733f31de7a,0xe2ed1c7f0384c127]:=by decide +kernel
theorem a19:R 304 9 (p [0x25db97,0xc5bf0e53c5bccedb,0xbe05bc25c1bc584b,0xb19f83799c5bc97c,0x3a87f86f160de5a0,0x2f96ef913feddb2f,0xdbb71e3f09893800,0xb792e376c5802de4,0xb8ddb3392e53ca73,0xe3729e2dedb917fd,0x2ed72e2e3729e378,0xbb6e5a9c37201fba,0xeddb8f0f81312705,0xbcd47e53d77edd98,0xfc5bd92fd8efca7a,0xef5c1f2de6e9f29e,0xa1beebf6edcfe88f,0xeebd06fd007cb6fc,0x897c1e9f1dff09bc,0x49c372f825dae876,0xe1f25c5b6fc00097,0x21ca0318f825d8d7,0xc544025d0ea27e28,0x8a0dea1bc59b8fca,0x5b64fb4b1ddf0262,0x4e09735eb35d1786,0xeac11c5dc8ebbecf,0xedbec8e0bb8dd447,0xd586e11fb8b8de2e,0x53d7a711da43c0e0,0x4c49cc394f61d0ed,0xc3e61cbc396fcd8e,0x187021c37e78792d,0x6418bfc874be6679,0x4be6c3e727b90f87,0x7ba87fc96a21c37e,0x61be4378fe7c5b3e,0xccbcdb7feaed8fed,0xab8edf84c1271871,0xbb6376d778dca7b6,0x5bd8f3761d927d8e,0x7c6f875de37f3e1d,0x74fd8f8706ff70dc,0xa7fdd437c6ea7ac1,0xbbaf1bc5c6f171fb,0xf8b5fcc753b1f4e0,0xf3f8ecf84de09386,0xddf19c5b6fc67cd8,0xe19cb33b5c338112,0x5c96258162df1259,0x9d4f26712cce5bc3,0x9a85f892c4b244fd,0x7e4b16d9f33b6bf8,0xb57d9962dabe176c,0x5f685c75fc260938,0x33b1c4ec71385cce,0xcc3e17db99d997c7,0x617ec2fdddf6e17f,0x3f777675f733f0a1,0x3e077a9fb5381f9f,0x8ef539b4fdb47db3,0xfc5a7e1dea7edb37,0xc1e5f1d5f09bc127])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d2 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19))))))
end Cp11u2d2
namespace Cp11u2d1
def R:=l0 B p11u2d1 p11u2d2 313 9
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p11u2d1 i n:=d4 Cp11u2d2.safe ok
theorem a0:Q 0 [0x74f51fe73,0x8fe7bca79efb0fca,0x7b8bee1fb83e2a1f,0xa67ec5faffe6798f,0x3de63cf7a77e63cf,0x7da7e63d97c8f31f,0x4cfa0bf33fc7d43e,0xdffe4f2e7c87f14f,0xe67907f51fe17ede,0xb7c25f09824ebbdb,0xdfbbb77e6e7dd7ae,0xf36fe53cf7d0feda,0xfbafb17fc7b67ebb,0xec7d4fa3fd77a17f,0x6afb63ebbef1f153,0xe99fb17ebffb57ca,0x9e53f7df75e43eb5,0xfa87dd790f2dfd6a,0xf8a3847e07098939,0x8f6bfdadff3b57ed,0x4fb4fed2fb47ed0f,0xb6f8decffb3be31e,0xcdfb33f33ed5f31f,0x63f37b6f31edbd35,0xf31edbcc7b6fcde6,0x3e37903f3b7cb5f2,0xcfdb7c6f65fd95f6,0x4fd91f041fb6f63f,0xc087c1ff09bc1272,0xdf5dfa9d978c6f8b,0x7b17ec4fb0fec2fe,0xdd83f607c87b2f21,0xf63ea7d1ff53cc1f,0xa67edffa9f78f8a9,0xe63ea798fb1f9bea,0x790fa67d33f087d4,0x3e80f9d7e58f90be,0x28f8db87c0e13127,0x2ffe5ddaf77a3fda,0xf5df9ef8ba9f4e2a,0x7ddf57d4f5f7cf79,0x4f6df53eeed5e7bf,0x83fbba9eeedbd47a,0xb79eff1ea3fc7a9e,0x37d6fb7fd7bf5e7c,0xdbda0ef81c260939,0x77f53b2f53ecf2ee,0xd77df1753e9cbaf9,0xfb1e2a798fa9e63,0xc87cf7eb9fa9d97a,0x9e37a9e37dddabe7,0xbf56fca727bf15bd,0xa0df81c09893971f,0x51eb7fc5e8df2dbe,0x7be2eb5f9ef5a7ca,0x7acff23d65f51eb1,0xf94fdf7d61f57fcf,0x794f3df69fd33eae,0xfb6fa67cf7f07f3d,0xfab7ea3d97dbfedb,0xf15f9efd23f6dea3,0xcf7f8f9efd59fade,0x57f87ff36fcdedbd,0x57f6833e0709824e,0xaafaa7ea8fa9fea6,0xfa97ea4fa8fea2fa,0x87ea0fa7fe9efa77,0xfbefa73e9bfa6be9,0x9fa37e7dff07e98f,0x9cfe56f8fbe3df89,0x7f8afa5fed05fc0e,0x4c12725bea765ea7,0xd9e5ddaefbd2bf53,0xe9c94f90fb1e2a79,0x8fad7cc790fbbd1f,0xea78df3dfc6f49fd,0x25f53b2f27bf48fd,0x4fe746f4f7eadfe3,0xd5bda0af81da1312,0x7243e3ef75ea3e2e,0xa3fc7baf47fd879a,0xf150fd33f50fa8ff,0x1f50fa3bedbea1f3,0xef6de8dfbef51fe3,0xdf7c6f61e9efedff,0x3d7d87e8f36f61f1,0xbdb7a33ed04fc0e1,0x3049c8bfbef8bbef,0x457e2e89f911f51f,0x1761e87fbeff5e86,0xfd8f217e84fa0fe8,0x2fbaf40fd01f7dfe,0x3cfff3f7df7b2f4f,0x7ea3cfbf7dec3e7b,0xfade7cf9efe24fcf,0x7f6ff9ebe29fca5f,0xade23fb411f03813,0x1271e7e29cd7b0f3,0xc7fce6bfcf1bcd79,0xdfe087e4f21e76f9,0xd7fe78de43ce9f2b,0x79cfe3cf1bd4f1bd,0x5bf47a37b47f9e37,0xd6f397da07f81c26,0x939c7e70f9bfe37,0x7cdbf367cd7f1abe,0x69fe9cd1f33fccdf,0xd1fa732fcc9facfc,0xc7f317cc3f307cbf,0xf2f7cbbf2e7cb7f2,0xd7cb3f2c7eb7d1ff,0x5be37857f95bf5bf,0x47d6ff1e55f953f5,0xbc49f14fe52fe8f4,0x6f1e7c77faded037,0xc0e349893947e50f,0x93ffa7277c9bf267,0xc97f257c93f6df1b,0xc91f23fc8df117e4,0x4f90ff6af885f6de,0x41f903f63c0ffe3e,0xf8f7f5bdb7d6f6df,0x9beb7c6f56fd1e3c,0xf8efedbe37d6f1d7,0xc73f1c7db788be21,0xfb407f0384c1271b,0xfc6df1afc34f867f,0x197f4f76f8c7e30f,0x8bffa7177ed5f16f,0xc59f15fc55facfef,0x1f14fed5f6de28fa,0xb7b6fa3fc4ff137e,0xb7b2f6de25fd57ed,0xbd5be8ffade24fb6,0xf11ff47d6f6de22f,0x887ed017c0e13049,0xee1f03883e1ff87b,0xf9bc3bf0e7c37f0d,0x7c33f0c7c2ffdcde,0x16f82bfb87c14f82,0x7f03f5be12f847e0,0x7087c1ffb87c0e0e,0xf837e0cf82ff70f8,0x15fd5ff6e1fea7c1,0x3f047c0ff037c0bf,0x4c09f00fe02f807f,0xbebfd1f57f4c01fd]:=by decide +kernel
theorem a1:R 16 12 (p [0xb7,0x9979776ba8f75ea7,0x85e2a798f75e63c4,0x3d97b5ec7ddf57b5,0xf67de3fd3ff9ec3f,0x75f62fa9e3790fd9,0xfaaff4febba8f557,0xc539f7a9ce3f28fc,0x6ff6dc3e07026f12,0x74e3f37fcdbe5bd9,0x7cd7f34f9e7f99fe,0x65f377f31fcc3e5b,0xd9796f32f16f967e,0x3ff8f7e27fdbc17e,0x2defbfbcbef1ff4f,0x6e7daff31bebffae,0xfeb8faa7e5bf6e96,0xfa43e8bf9e7e70f9,0x43e36fcbff2ef820,0xf87fe13789385beb,0xbf65f776ba8f75ea,0x785e807c5bd9796f,0x96feeef0fa8f75ed,0x6f96f5dd47adfe53,0xaef47fdde8ff2d3e,0xfbfc7a9e37a9e379,0xf7a9cdff27fc6bf6,0x87be0702624e967e,0xee6becfd5e7bca7a,0x9e1ff827c54fbbea,0xfa9f2bfcabf29f9e,0xf29ed5fb17e5de8f,0xfbbb2f3dea8fddd4,0xf777dea3d4e69f9e,0xff1ea3fc7a9e37ca,0x3f27fc9bf25f93be,0x34fb43bf03813127,0x493f23fbcfed765e,0x33f67baf917e43f4,0x4fcd7c83e33cd5f4,0x7fed719ed7d9fabd,0xd7c4be6bc67bfbe8,0xbceffbbbee3fb6fe,0xd4fb13e2dbea7fb5,0xcd7b5dd7a23e6bc6,0x8f937fa709bc39f0,0x384c49d1efa8f29e,0x7bdd794f88fe21f6,0x1f03fa8f29efbddb,0xf3de53cf7d87f1df,0xc73ed3fb0fe7de7b,0xd4df169f51ecbd87,0xbef28f3dfe3df7d1,0xfe33fc99f18fd87c,0x6f8dfe35f686fe07,0x9824f19fd8ffbb7,0x7f178c7ec7c5fff7,0x65f17a3ffee89fc5,0xbf15fc53f76fa27f,0x75ebbd12f94f88fe,0x21fa1fe05f75ebbd,0xf3f767ca79ef697d,0x85f0b5fa97ea4fc5,0xe87f4afd173c7ccd,0xf25fc61f1470d7c0,0xe131271b753c3fe6,0xbd87d0ff54feabf0,0x1fb6ea775fdc3fa1,0xfda3fdbf9e37ede1,0xdfb47e1bf29e47a8,0x7e3cf1bd4ecbcc3f,0xcfa3fcf1bd4f0cfd,0xa3f0bf92be2fff9e,0x37c8f857da19f81c,0x26093c27f08f8cf6,0x5fa765e33f67e9e8,0xff1abf07fc1be33e,0xedf417f0bd04f8cf,0x81fe05faa7f55f80,0xfdfbf91ef8fbabee,0xfb6bed0fb07ec0f,0x8b2fa83fa735fa72,0x1fe6bc65f927fa71,0xa18f81c2624e201f,0x16f65e5bdfff3fbe,0xa3dd7eddfbf21eb1,0xea9e63dd798f21ea,0x3c87a8f58fc21ea3,0xf57d4f7e7cc7da7e,0xfbfc7edf3790f8df,0x50fbef21e64f91be,0x2efb6e1f0afc0989,0x39f7f2eed7bbeaf6,0xbbebefbdf3f53be3,0xe54f73fdcdfa87cc,0xdfd4f2efabeef1bd,0x61f4ffeeea7bbbef,0x427d4e5ffbef3dff,0xe3d4f1bdedf7afc8,0xbf16fda14f81c098,0x93d4f7a7eeef3fd4,0xf797de3f787eee77,0xfdddf76fdd9f75fd,0xd5fa9fe3ea7d8fa8,0x7edff217ee9fba3e,0x307ca9ee7fb9bf50,0xf999f0affa7bf53c,0x87d4fa87d07f21e5,0xef977e44f8b3ed72,0xfdc9f09fc0e13127])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d1 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (A (s a0) (s a1))
end Cp11u2d1
namespace Cp11u2d0
def R:=l0 B p11u2d0 p11u2d1 28 8
abbrev Q i w:=R i 16 (p w)=true
theorem s {i n v:Nat} (ok:R i n v=true):h4 p11u2d0 i n:=d4 Cp11u2d1.safe ok
theorem a0:R 0 1 (p [0xdfc6be33f8cf8c7c,0x5fe2df15f8a7c4fe,0x25fccf88fc43e1ff,0xef86fc33e17f0af,0x84fc23f6ffb8f83f,0xc1be0bf04f81fc0b,0xe03f6807c0e13127])=true:=by decide +kernel
theorem safe:∀ i t,p11u2d0 i=some t->¬c2 full b4 t:=by
 apply d3
 exact (s a0)
end Cp11u2d0
theorem close11u2:¬c2 full b4 (b7.s0 11 2):=Cp11u2d0.safe 0 _ (by decide +kernel)
end w2
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14:Circuit:=⟨[⟨.or,[4,5]⟩,⟨.or,[1,5]⟩,⟨.and,[1,3]⟩,⟨.and,[0,7]⟩,⟨.or,[5,9]⟩,⟨.or,[0,2]⟩,⟨.not,[10]⟩,⟨.or,[2,9]⟩,⟨.and,[11,12]⟩,⟨.or,[8,14]⟩,⟨.and,[6,15]⟩,⟨.or,[4,13]⟩,⟨.not,[17]⟩,⟨.or,[16,18]⟩],19⟩
theorem upper14:HasCircuitSize 6 (fun x:Fin 6->Bool=>(14699974609364715271 : ℕ).testBit (tableIndex x)) 14 :=
 ⟨witness14,by simp [witness14,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_127685__k14
open PEqualNP.Outside.V_meta_127685__k14 in
theorem PEqualNP.Outside.V_meta_127685__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699974609364715271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699974609364715271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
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

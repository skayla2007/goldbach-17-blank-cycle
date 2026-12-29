import GoldbachBlankLoop

/- The time of first recurrence, with and without the absolute head coordinate.
   An equality of configurations relative to the head also suffices. -/
namespace GoldbachBounce.Blank
open GoldbachBounce.Blank.State

-- The final C0 step writes the rightmost mark of the gap.
def beforeBoundary (n : Nat) : Config :=
  ⟨C,[false,true,true,false,false,false],false::ones (n-2) [false]⟩

theorem failingStep (p q : Nat) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (bad : ¬ Available p q) :
    Goes (pair p q) (beforeBoundary (p+q)) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    by_cases three : p = 3
    · subst p
      have prim : IsPrime 3 := by
        exact ⟨by omega,fun d lo hi => by rw [show d=2 by omega]; decide⟩
      have no : ¬ IsPrime q := fun h => bad ⟨3,q,prim,h,rfl,by omega⟩
      have start : Goes (pair 3 q)
          ⟨D,false::ones 3 [false,false,false],false::ones q [false]⟩ := by
        rcases check 1 0 3 rfl (by decide) [false,false] (ones q [false]) with h | h
        · exact h.2
        · exact False.elim (h.1 prim)
      obtain ⟨i,rfl⟩ : ∃ i,q=i+3 := ⟨q-3,by omega⟩
      rcases check i 1 (i+3) rfl (by omega) (ones 3 [false,false,false]) [] with h | h
      · exact (no h.1).elim
      apply (start.trans ((rightEntry 3 i).trans (h.2.trans (homeRight 3 (i+3+1))))).trans
      unfold beforeBoundary
      rw [show 3+(i+3)-2=i+3+1 by omega]
      exact ⟨5,rfl⟩
    rcases testPair p q hp hq with ⟨a,b,_⟩ | ⟨_,v,lo,ne,lt,step,path⟩
    · exact (bad ⟨p,q,a,b,rfl,by omega⟩).elim
    have g := ih v lt (p+q-v) (by rcases step with h | h <;> omega) (by omega)
      (by rintro ⟨i,j,hi,hj,e,le⟩; exact bad ⟨i,j,hi,hj,by omega,by omega⟩)
    rw [show v+(p+q-v)=p+q by omega] at g
    exact path.trans g

theorem reachBefore (n : Nat) (fst : First n) : Goes seed (beforeBoundary n) := by
  obtain ⟨ge,ev,bad,small⟩ := fst
  have ne : n ≠ 4 := fun eq => bad (eq ▸ four)
  let i := (n-6)/2
  have eq : n = 6+2*i := by unfold i; omega
  have a := reach i (fun j lt => small _ (by omega) (by omega) (by omega))
  rw [← eq] at a
  have b := failingStep (n-3) 3 (by omega) (by omega) (by
    rintro ⟨p,q,h,g,e,_⟩
    exact bad ⟨p,q,h,g,by omega⟩)
  rw [show n-3+3=n by omega] at b
  exact a.trans b

namespace Loop
open GoldbachBounce.IntegerTape (symbol Machine)

def view (c : Config) := (c.state, fun i : Int => c.cell (c.head+i))

theorem nextView (c d : Config) (e : view c = view d) : view (step c) = view (step d) := by
  have u := congrArg Prod.fst e
  have v := congrArg Prod.snd e
  change c.state = d.state at u
  change (fun i => c.cell (c.head+i)) = fun i => d.cell (d.head+i) at v
  have same (i : Int) : c.cell (c.head+i) = d.cell (d.head+i) := congrFun v i
  have atHead : c.cell c.head = d.cell d.head := by simpa using same 0
  unfold step view
  rw [u,atHead]
  generalize rule _ _ = a
  obtain ⟨w,r,s⟩ := a
  refine Prod.ext rfl ?_
  funext i
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · split <;> split
    · rfl
    · omega
    · omega
    · simpa only [Int.sub_eq_add_neg,Int.add_assoc] using same (-1+i)
  · split <;> split
    · rfl
    · omega
    · omega
    · simpa only [Int.add_assoc] using same (1+i)

theorem later {i j : Nat} (e : view (run seed i) = view (run seed j)) (k : Nat) :
    view (run seed (i+k)) = view (run seed (j+k)) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc j k,run_add _ (i+k) 1,run_add _ (j+k) 1]
    exact nextView _ _ ih

theorem viewBound {a p : Nat} (pos : 0 < p) (loop : view (run seed a) = view (run seed (a+p)))
    (t : Nat) : ∃ k < a+p, view (run seed t) = view (run seed k) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t < a+p
    · exact ⟨t,lt,rfl⟩
    obtain ⟨k,small,eq⟩ := ih (t-p) (by omega)
    have e := later loop (t-(a+p))
    rw [show a+(t-(a+p))=t-p by omega,show a+p+(t-(a+p))=t by omega] at e
    exact ⟨k,small,e.symm.trans eq⟩

theorem distant (k : Nat) (g : Checked k) :
    ∃ t, ∀ i, view (run seed t) = view (run seed i) → k < i := by
  obtain ⟨t,path⟩ := reach k g
  have h := Physical.liftRun t Blank.seed 0
  rw [Physical.blank,path] at h
  rcases h with ⟨d,j,e,p⟩ | ⟨bad,_⟩
  · cases Option.some.inj e
    have traj := lift _ _ _ p
    change run seed t = _ at traj
    refine ⟨t,?_⟩
    intro i eq
    let z := 6+2*k-3-1
    let off : Int := Int.negSucc z
    have bits := congrFun (congrArg Prod.snd eq) off
    rw [traj] at bits
    change symbol (zeros z [true,true,false,false,false]) _ (j+off-j) =
      (run seed i).cell ((run seed i).head+off) at bits
    rw [show j+off-j=off by omega] at bits
    apply Decidable.byContradiction
    intro no
    have hzero := bounds i ((run seed i).head+off) (by
      change (run seed i).head + (-((z : Int)+1)) < _
      unfold z
      omega)
    exact Bool.noConfusion ((leftMark z).symm.trans (bits.trans hzero))
  · contradiction

theorem firstOfView {a p : Nat} (pos : 0 < p)
    (loop : view (run seed a) = view (run seed (a+p))) : ∃ n, First n := by
  rcases checked_or_first (a+p) with good | bad
  · obtain ⟨t,h⟩ := distant (a+p) good
    obtain ⟨i,lt,e⟩ := viewBound pos loop t
    exact (Nat.lt_asymm lt (h i e)).elim
  · exact bad

def End (n t : Nat) : Prop :=
  (run seed t).state = .C ∧
  (run seed (t+1)).state = .B ∧
  Signal (run seed (t+2)) ∧
  run seed (t+3) = run seed (t+1) ∧
  ∃ m, Physical.run Physical.seed (t+2) = some m ∧
    Physical.Reports n m ∧ run seed (t+2) = project m

theorem reachEnd (n : Nat) (f : First n) : ∃ t, End n t := by
  have ne : n ≠ 4 := fun eq => f.2.2.1 (eq ▸ four)
  have big : 6 ≤ n := by have := f.1; have := f.2.1; omega
  obtain ⟨t,path⟩ := reachBefore n f
  have p := Physical.liftRun t Blank.seed 0
  rw [Physical.blank,path] at p
  rcases p with ⟨d,j,e,u⟩ | ⟨bad,_⟩
  · cases Option.some.inj e
    have a := lift _ _ _ u
    change run seed t = _ at a
    have b : Blank.run Blank.seed (t+1) = some (pair 1 (n-1)) := by
      rw [Blank.run_add,path,show n-1=n-2+1 by omega]
      rfl
    have c := Physical.liftRun (t+1) Blank.seed 0
    rw [Physical.blank,b] at c
    rcases c with ⟨_,i,e,v⟩ | ⟨bad,_⟩
    · cases Option.some.inj e
      have vb := lift _ _ _ v
      change run seed (t+1) = _ at vb
      let m := Physical.embed (i-1) (terminal n)
      have k : Physical.step (Physical.embed i (pair 1 (n-1))) = some m := by
        have z : (Physical.embed i (pair 1 (n-1))).cell i = false := by
          change symbol _ _ (i-i) = false
          rw [Int.sub_self]
          rfl
        change Option.map _ (Physical.rule .B ((Physical.embed i _).cell i)) = _
        rw [z]
        exact congrArg some (Physical.left [true,true,false,false,false] (false::ones (n-1) [false])
          .B .E false i)
      have w : Physical.run Physical.seed (t+2) = some m := by
        rw [show t+2=t+1+1 by omega,Physical.run_add,v]
        change Physical.run _ 1 = _
        rw [Physical.run,k]; rfl
      have g := lift _ _ _ w
      change run seed (t+2) = _ at g
      have r : Physical.Reports n m := Physical.reads _ _ big
      refine ⟨t,by rw [a]; rfl,by rw [vb]; rfl,by rw [g]; exact reportSignal m n r,
        ?_,m,w,r,g⟩
      rw [show t+3=t+2+1 by omega,run_add,g,vb]
      change step (project m) = _
      have h0 : (project (Physical.embed i (pair 1 (n-1)))).cell i = false := by
        change symbol _ _ (i-i) = false
        rw [Int.sub_self]
        rfl
      have h1 : (project (Physical.embed i (pair 1 (n-1)))).cell (i-1) = true := by
        change symbol _ _ (i-1-i) = true
        rw [show i-1-i= -1 by omega]
        rfl
      rw [← simulation _ _ k]
      have back (c : Config) (e : c.state = .B) (g : c.cell c.head = false)
          (f : c.cell (c.head-1) = true) : step (step c) = c := by
        obtain ⟨s,i,b⟩ := c
        obtain rfl := e
        change b i = false at g
        change b (i-1) = true at f
        have d : step ⟨.B,i,b⟩ = ⟨.M,i-1,b⟩ := by
          simp only [step,g,rule,Bool.false_eq_true,ite_false,Config.mk.injEq,true_and]
          funext j
          split
          · subst j; exact g.symm
          · rfl
        rw [d]
        simp only [step,f,rule,ite_true,Int.sub_add_cancel,Config.mk.injEq,true_and]
        funext j
        split
        · subst j; exact f.symm
        · rfl
      exact back _ rfl h0 h1
    · contradiction
  · contradiction

theorem End.alternates {n t : Nat} (g : End n t) (j : Nat) :
    run seed (t+1+2*j) = run seed (t+1) ∧ run seed (t+2+2*j) = run seed (t+2) := by
  have h : run seed (t+1+2*j) = run seed (t+1) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show t+1+2*(j+1)=t+1+2*j+2 by omega,run_add,ih,← run_add]
      exact g.2.2.2.1
  refine ⟨h,?_⟩
  rw [show t+2+2*j=t+1+2*j+1 by omega,run_add,h,← run_add]

theorem End.after {n t : Nat} (g : End n t) (u : Nat) (lt : t < u) :
    run seed u = run seed (t+1) ∨ run seed u = run seed (t+2) := by
  let i := (u-(t+1))/2
  have h := g.alternates i
  have eq : u=t+1+2*i ∨ u=t+2+2*i := by unfold i; omega
  rcases eq with eq | eq
  · exact Or.inl (eq.symm ▸ h.1)
  · exact Or.inr (eq.symm ▸ h.2)

theorem End.laterState {n t : Nat} (g : End n t) (u : Nat) (lt : t < u) :
    (run seed u).state ≠ .C := by
  rcases g.after u lt with h | h
  · rw [h,g.2.1]; decide
  · rw [h,g.2.2.1.1]; decide

theorem End.first {n t : Nat} (g : End n t) (a p : Nat) (pos : 0 < p)
    (loop : view (run seed a) = view (run seed (a+p))) : t < a := by
  apply Decidable.byContradiction
  intro bad
  have h := later loop (t-a)
  rw [show a+(t-a)=t by omega,show a+p+(t-a)=t+p by omega] at h
  have e : (run seed t).state = (run seed (t+p)).state := congrArg Prod.fst h
  exact g.laterState _ (by omega) (e.symm.trans g.1)

theorem End.repeat {n t : Nat} (g : End n t) (a p : Nat) (pos : 0 < p) :
    view (run seed a) = view (run seed (a+p)) ↔ t < a ∧ p%2 = 0 := by
  constructor
  · intro loop
    have lt := g.first _ _ pos loop
    refine ⟨lt,?_⟩
    have h : (run seed a).state = (run seed (a+p)).state := congrArg Prod.fst loop
    apply Decidable.byContradiction
    intro odd
    let i := (a-(t+1))/2
    have z : a=t+1+2*i ∨ a=t+2+2*i := by unfold i; omega
    rcases z with z | z
    · rw [show a+p=t+2+2*(i+p/2) by omega,z,(g.alternates i).1,
           (g.alternates (i+p/2)).2,g.2.1,g.2.2.1.1] at h
      contradiction
    · rw [show a+p=t+1+2*(i+p/2+1) by omega,z,(g.alternates i).2,
           (g.alternates (i+p/2+1)).1,g.2.1,g.2.2.1.1] at h
      contradiction
  · rintro ⟨lt,even⟩
    have h := (g.alternates (p/2)).1
    rw [show 2*(p/2)=p by omega] at h
    have eq := later (congrArg view h.symm) (a-(t+1))
    rwa [show t+1+(a-(t+1))=a by omega,show t+1+p+(a-(t+1))=a+p by omega] at eq

theorem End.absolute {n t : Nat} (g : End n t) (a p : Nat) (pos : 0 < p) :
    run seed a = run seed (a+p) ↔ t < a ∧ p%2 = 0 := by
  constructor
  · exact fun h => (g.repeat a p pos).mp (congrArg view h)
  · rintro ⟨lt,even⟩
    have h := (g.alternates (p/2)).1
    rw [show 2*(p/2)=p by omega] at h
    have eq := congrArg (fun c => run c (a-(t+1))) h.symm
    rwa [← run_add,← run_add,show t+1+(a-(t+1))=a by omega,
      show t+1+p+(a-(t+1))=a+p by omega] at eq

theorem End.time {t n : Nat} (g : End n t) : Goldbach18.StopsAt (t+2) := by
  obtain ⟨m,h,r,_⟩ := g.2.2.2.2
  exact ⟨m,h,r.1⟩

theorem onlyStop {t s : Nat} (h : Goldbach18.StopsAt t) (g : Goldbach18.StopsAt s) : t = s := by
  obtain ⟨m,y,z⟩ := h
  obtain ⟨d,u,v⟩ := g
  exact Nat.le_antisymm (Physical.last u y v) (Physical.last y u z)

theorem endOfStop {s : Nat} (stop : Goldbach18.StopsAt s) :
    ∃ n t, First n ∧ End n t ∧ s=t+2 := by
  have h := Goldbach18.halt_event.mp ⟨s,stop⟩
  obtain ⟨n,f⟩ := firstOfHalt h
  obtain ⟨t,g⟩ := reachEnd n f
  exact ⟨n,t,f,g,onlyStop stop g.time⟩

-- Dropping the absolute coordinate can never introduce a spurious repeat.
theorem sameRepeat {a p : Nat} (pos : 0 < p) :
    view (run seed a) = view (run seed (a+p)) ↔ run seed a = run seed (a+p) := by
  constructor
  · intro h
    obtain ⟨n,f⟩ := firstOfView pos h
    obtain ⟨t,g⟩ := reachEnd n f
    exact (g.absolute _ _ pos).mpr ((g.repeat _ _ pos).mp h)
  · exact congrArg view

theorem whenRepeat {a p : Nat} (pos : 0 < p) :
    run seed a = run seed (a+p) ↔ p%2 = 0 ∧ ∃ s, Goldbach18.StopsAt s ∧ s ≤ a+1 := by
  constructor
  · intro h
    obtain ⟨n,f⟩ := firstByRepeat pos h
    obtain ⟨t,g⟩ := reachEnd n f
    have ⟨lt,ev⟩ := (g.absolute _ _ pos).mp h
    exact ⟨ev,t+2,g.time,by omega⟩
  · rintro ⟨ev,s,h,le⟩
    obtain ⟨_,t,_,g,e⟩ := endOfStop h
    exact (g.absolute _ _ pos).mpr ⟨by omega,ev⟩

def FirstRepeat (s : Nat) : Prop :=
  (∃ a, a < s ∧ run seed a = run seed s) ∧
  ∀ a b, a < b → b < s → run seed a ≠ run seed b

theorem End.earliest {n t : Nat} (g : End n t) : FirstRepeat (t+3) := by
  refine ⟨⟨t+1,by omega,g.2.2.2.1.symm⟩,?_⟩
  intro a b lt le h
  have h' : run seed a = run seed (a+(b-a)) := by rwa [show a+(b-a)=b by omega]
  have ⟨_,_⟩ := (g.absolute a (b-a) (by omega)).mp h'
  omega

theorem earliest (s : Nat) : FirstRepeat (s+1) ↔ Goldbach18.StopsAt s := by
  constructor
  · intro h
    obtain ⟨a,lt,eq⟩ := h.1
    have h' : run seed a = run seed (a+(s+1-a)) := by rwa [show a+(s+1-a)=s+1 by omega]
    obtain ⟨n,f⟩ := firstByRepeat (by omega) h'
    obtain ⟨t,g⟩ := reachEnd n f
    have ⟨_,_⟩ := (g.absolute a (s+1-a) (by omega)).mp h'
    have hs : s=t+2 := by
      by_cases big : t+3 < s+1
      · exact (h.2 (t+1) (t+3) (by omega) big g.2.2.2.1.symm).elim
      omega
    rw [hs]
    exact g.time
  · intro stop
    obtain ⟨_,t,_,g,rfl⟩ := endOfStop stop
    exact g.earliest

def Reports (n : Nat) (c : Config) : Prop :=
  c.state = .M ∧ 6 ≤ n ∧
  ∀ z : Int, c.cell (c.head+z) = true ↔ z = -1 ∨ z = 0 ∨ (2 ≤ z ∧ z ≤ n)

theorem End.read {n t : Nat} (g : End n t) :
    Reports n (run seed (t+2)) := by
  obtain ⟨m,_,r,e⟩ := g.2.2.2.2
  exact ⟨g.2.2.1.1, r.2.1, by rw [e]; exact r.2.2⟩

theorem End.readAt {n t : Nat} (g : End n t) (s : Nat)
    (sig : Signal (run seed s)) : run seed s = run seed (t+2) := by
  have h : run seed s = run seed (s+2) := by rw [run_add,cycle _ sig]
  have lt := ((g.absolute s 2 (by decide)).mp h).1
  rcases g.after _ lt with e | e
  · have k := sig.1
    rw [e,g.2.1] at k
    contradiction
  · exact e

theorem reports_iff (n : Nat) : (∃ s, Reports n (run seed s)) ↔ First n := by
  constructor
  · rintro ⟨s,r⟩
    have sig : Signal (run seed s) := by
      refine ⟨r.1,?_,?_⟩
      · simpa using (r.2.2 0).mpr (Or.inr (Or.inl rfl))
      · simpa using r.2.2 1
    obtain ⟨k,f⟩ := firstOfHalt (Goldbach18.halt_event.mp (signal_iff.mp ⟨s,sig⟩))
    obtain ⟨t,g⟩ := reachEnd k f
    rw [g.readAt s sig] at r
    obtain ⟨m,ht,h,e⟩ := g.2.2.2.2
    exact (Physical.reports_iff n).mp ⟨_,m,ht,h.1,r.2.1,by rw [e] at r; exact r.2.2⟩
  · intro f
    obtain ⟨t,g⟩ := reachEnd n f
    exact ⟨_,g.read⟩

theorem End.notBefore {t n : Nat} (g : End n t) (s : Nat)
    (sig : Signal (run seed s)) : t+2 ≤ s := by
  have h : run seed s = run seed (s+2) := by rw [run_add,cycle _ sig]
  have lt := ((g.absolute s 2 (by decide)).mp h).1
  apply Nat.le_of_not_gt
  intro bad
  have eq : (run seed (t+1)).state = .M := (show s=t+1 by omega) ▸ sig.1
  rw [g.2.1] at eq
  contradiction

theorem firstSignal (s : Nat) : (Signal (run seed s) ∧
    ∀ u, u < s → ¬ Signal (run seed u)) ↔ Goldbach18.StopsAt s := by
  constructor
  · rintro ⟨sig,least⟩
    obtain ⟨n,f⟩ := firstOfHalt (Goldbach18.halt_event.mp (signal_iff.mp ⟨s,sig⟩))
    obtain ⟨t,g⟩ := reachEnd n f
    have le : s ≤ t+2 := Nat.le_of_not_gt (fun lt => least (t+2) lt g.2.2.1)
    have ge : t+2 ≤ s := g.notBefore s sig
    rw [Nat.le_antisymm le ge]
    exact g.time
  · intro stop
    obtain ⟨_,t,_,g,rfl⟩ := endOfStop stop
    exact ⟨g.2.2.1, fun u lt sig => Nat.not_le_of_gt lt (g.notBefore u sig)⟩

end Loop
end GoldbachBounce.Blank

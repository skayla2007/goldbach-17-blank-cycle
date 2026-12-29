import GoldbachBlankFirst

/- What can one learn from the motion alone? Alternating four times
   traps this table on exactly two cells, on any two-sided input. -/
namespace GoldbachBounce.Blank.Loop
namespace Motion
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def reads (c : Config) := c.cell c.head
def cmd (c : Config) := rule c.state (reads c)
def right (c : Config) := (cmd c).2.1
def write (c : Config) := (cmd c).1
def neighbor (c : Config) := c.cell (if right c then c.head+1 else c.head-1)
def Four (c : Config) :=
  right c ≠ right (step c) ∧
  right (step c) ≠ right (step (step c)) ∧
  right (step (step c)) ≠ right (step (step (step c)))

def window (c : Config) := (c.state,reads c,neighbor c)

def pairStep (w : State × Bool × Bool) : State × Bool × Bool :=
  let u := rule w.1 w.2.1
  (u.2.2,w.2.2,u.1)
def toward (w : State × Bool × Bool) := (rule w.1 w.2.1).2.1
abbrev pairFour (w : State × Bool × Bool) :=
  toward w ≠ toward (pairStep w) ∧
  toward (pairStep w) ≠ toward (pairStep (pairStep w)) ∧
  toward (pairStep (pairStep w)) ≠ toward (pairStep (pairStep (pairStep w)))

theorem moves (c : Config) :
    (step c).head = if right c then c.head+1 else c.head-1 := rfl

theorem entered (c : Config) : reads (step c) = neighbor c := by
  change (if (step c).head=c.head then _ else c.cell (step c).head) = _
  rw [moves]
  unfold neighbor
  split <;> rw [ite_eq_right (by omega)]

theorem localStep {c : Config} (diff : right c ≠ right (step c)) :
    window (step c) = pairStep (window c) := by
  have atOld : (if right (step c) then (step c).head+1 else (step c).head-1) = c.head := by
    rw [moves]
    cases a : right c <;> cases b : right (step c) <;> simp_all
  have e : neighbor (step c) = write c := by
    unfold neighbor
    rw [atOld]
    change (if c.head=c.head then write c else _) = _
    simp
  rw [window,entered,e]
  rfl

theorem pairs (w : State × Bool × Bool) (a : pairFour w) :
    w = (.B,false,true) ∨ w = (.M,true,false) := by
  obtain ⟨s,x,y⟩ := w
  cases s <;> cases x <;> cases y <;>
    first | exact Or.inl rfl | exact Or.inr rfl |
      exact False.elim ((by decide : ¬ pairFour _) a)

theorem trapped {c : Config} (a : Four c) : run c 2 = c := by
  have last : toward (pairStep (pairStep (pairStep (window c)))) =
      right (step (step (step c))) := by
    rw [← localStep a.1,← localStep a.2.1,← localStep a.2.2]
    rfl
  have f : pairFour (window c) := by
    unfold pairFour
    rw [last,← localStep a.1,← localStep a.2.1]
    exact a
  rcases pairs _ f with h|h
  · obtain ⟨s,i,b⟩ := c
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    obtain ⟨r,g⟩ := Prod.mk.inj h
    change b i = false at r
    change b (if (rule .B (b i)).2.1 then i+1 else i-1) = true at g
    rw [r] at g
    change b (i-1) = true at g
    have m : step ⟨.B,i,b⟩ = ⟨.M,i-1,b⟩ := by
      simp only [step,r,rule,Bool.false_eq_true,ite_false,Config.mk.injEq,true_and]
      funext j
      split
      · subst j; exact r.symm
      · rfl
    have d : step ⟨.M,i-1,b⟩ = ⟨.B,i,b⟩ := by
      simp only [step,g,rule,ite_true,Int.sub_add_cancel,Config.mk.injEq,true_and]
      funext j
      split
      · subst j; exact g.symm
      · rfl
    exact (congrArg step m).trans d
  · obtain ⟨s,i,b⟩ := c
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    obtain ⟨r,g⟩ := Prod.mk.inj h
    change b i = true at r
    change b (if (rule .M (b i)).2.1 then i+1 else i-1) = false at g
    rw [r] at g
    exact cycle _ ⟨rfl,r,g⟩

theorem four_iff (c : Config) : Four c ↔ run c 2 = c := by
  refine ⟨trapped,fun h => ?_⟩
  change step (step c) = c at h
  have d : right c ≠ right (step c) := by
    have x := congrArg Config.head h
    rw [moves,moves] at x
    intro eq
    rw [← eq] at x
    split at x <;> omega
  unfold Four
  rw [h]
  exact ⟨d,Ne.symm d,d⟩

theorem atTime (t : Nat) :
    Four (run seed t) ↔ ∃ s, Goldbach18.StopsAt s ∧ s ≤ t+1 := by
  rw [four_iff,← run_add,eq_comm,whenRepeat (by decide)]
  simp

theorem detects :
    (∃ t, Four (run seed t)) ↔ ∃ n : Nat, 4 ≤ n ∧ n%2=0 ∧ ¬ HasPair n := by
  rw [← counterexample_iff, repeats_iff,← two_iff]
  exact exists_congr (fun t => by rw [four_iff,← run_add,eq_comm])

theorem first (t : Nat) :
    (Four (run seed t) ∧ ∀ u < t, ¬ Four (run seed u)) ↔ Goldbach18.StopsAt (t+1) := by
  constructor
  · rintro ⟨a,least⟩
    obtain ⟨s,h,le⟩ := (atTime t).mp a
    obtain ⟨_,_,_,_,eq⟩ := endOfStop h
    have ge : t+1 ≤ s := Nat.le_of_not_gt (fun hi =>
      least (s-1) (by omega) ((atTime _).mpr ⟨s,h,by omega⟩))
    exact Nat.le_antisymm le ge ▸ h
  · intro h
    refine ⟨(atTime _).mpr ⟨_,h,Nat.le_refl _⟩,?_⟩
    intro u lt e
    obtain ⟨s,v,le⟩ := (atTime _).mp e
    have := onlyStop v h
    omega

#print axioms four_iff
#print axioms detects
#print axioms first

end Motion
end GoldbachBounce.Blank.Loop

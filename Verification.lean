import GoldbachBlankAlarm
import GoldbachLoopRelative

/-! Public statements for the *total* 17-state table.
A repeat equates the entire integer tapes, head positions and states.
The 18-state machine is a reference in the proof only. -/

namespace GoldbachBounce.Blank.Loop

theorem explicit_repeat :
    (∃ a b : Nat, a < b ∧ run seed a = run seed b) ↔
    ∃ n : Nat, 4 ≤ n ∧ n%2 = 0 ∧
      ¬ ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p+q = n := by
  refine Iff.trans ?_ counterexample_iff
  constructor
  · rintro ⟨a,b,lt,e⟩
    exact ⟨a,b-a,by omega,by rwa [show a+(b-a)=b by omega]⟩
  · rintro ⟨a,p,pos,e⟩
    exact ⟨a,a+p,by omega,e⟩

theorem goldbach_iff_no_repeat :
    (∀ n : Nat, 4 ≤ n → n%2 = 0 →
      ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p+q = n) ↔ ¬ Repeats := by
  rw [repeats_iff, Goldbach18.strong_goldbach_iff]

theorem relative_repeat :
    (∃ a p : Nat, 0 < p ∧ view (run seed a) = view (run seed (a+p))) ↔
    ∃ n : Nat, 4 ≤ n ∧ n%2 = 0 ∧ ¬ HasPair n := by
  rw [← counterexample_iff]
  constructor
  · rintro ⟨a,p,pos,e⟩
    exact ⟨a,p,pos,(sameRepeat pos).mp e⟩
  · rintro ⟨a,p,pos,e⟩
    exact ⟨a,p,pos,congrArg view e⟩

theorem two_step_iff :
    TwoCycle ↔ ∃ n : Nat, 4 ≤ n ∧ n%2 = 0 ∧ ¬ HasPair n :=
  two_iff.trans Goldbach18.halts_iff_counterexample

theorem every_signal {s : Nat} (sig : Signal (run seed s)) :
    ∃ n : Nat, First n ∧ Reports n (run seed s) := by
  obtain ⟨n,f⟩ := firstOfHalt (Goldbach18.halt_event.mp (signal_iff.mp ⟨s,sig⟩))
  obtain ⟨t,g⟩ := reachEnd n f
  exact ⟨n,f,by rw [g.readAt s sig]; exact g.read⟩

theorem boot17 :
    run seed 58 = project (Physical.embed 4 (pair 3 3)) :=
  lift _ _ _ Goldbach18.initial_checkpoint

private def source : State → GoldbachBounce.State
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .F => .F
  | .G => .G
  | .H => .H
  | .I => .I
  | .J => .J
  | .K => .K
  | .L => .L
  | .M => .M
  | .N => .N
  | .O => .O
  | .P => .P
  | .Q => .Q
  | .R => .R

theorem all_used (s : State) (b : Bool) :
    ∃ t < 1025, (run seed t).state = s ∧
      (run seed t).cell (run seed t).head = b := by
  have ne : source s ≠ .E := by cases s <;> decide
  have k : merge (source s) = s := by cases s <;> rfl
  have defined : Physical.rule (source s) b ≠ none :=
    fun e => ne ((Goldbach18.sole_halt _ _).mp e).1
  obtain ⟨t,lt,m,h,st,bit⟩ := Goldbach18.all_used (source s) b defined
  have e : run seed t = project m := lift _ _ _ h
  refine ⟨t,lt,?_⟩
  rw [e]
  exact ⟨(congrArg merge st).trans k,bit⟩

-- The odd diagnostic sum 11 is never an even Goldbach counterexample.
def diagnostic := project (Physical.embed 9 (pair 8 3))

set_option maxRecDepth 16384 in
theorem diagnostic_signal : Signal (run diagnostic 942) := by
  have h : Blank.run (pair 8 3) 942 =
      some ⟨.E,[true,false,false,false],true::false::ones 10 [false]⟩ := by
    rw [show 942 = 941+1 by rfl, Blank.run_add, Goldbach18.diagnostic.1]
    rfl
  have path := Physical.liftRun 942 (pair 8 3) 9
  rw [h] at path
  rcases path with ⟨_,j,eq,p⟩ | ⟨bad,_⟩
  · cases Option.some.inj eq
    unfold diagnostic
    rw [lift _ _ _ p]
    refine ⟨rfl,?_,?_⟩
    · change IntegerTape.symbol _ _ (j-j) = true
      rw [Int.sub_self]
      rfl
    · change IntegerTape.symbol _ _ (j+1-j) = false
      rw [show j+1-j=1 by omega]
      rfl
  · contradiction

theorem diagnostic_repeat : run diagnostic 942 = run diagnostic 944 := by
  rw [show 944=942+2 by rfl, run_add, cycle _ diagnostic_signal]

#print axioms state_count
#print axioms all_used
#print axioms boot17
#print axioms diagnostic_repeat
#print axioms explicit_repeat
#print axioms goldbach_iff_no_repeat
#print axioms relative_repeat
#print axioms two_step_iff
#print axioms whenRepeat
#print axioms earliest
#print axioms firstSignal
#print axioms every_signal
#print axioms reports_iff

end GoldbachBounce.Blank.Loop

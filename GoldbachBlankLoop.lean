import GoldbachBlank

/- Merge the two states whose 0-steps both execute 0LG.
   This changes the behavior only when the original machine would stop.
   The resulting 17-state table has no missing instruction. -/
namespace GoldbachBounce.Blank.Loop
open GoldbachBounce.IntegerTape (Machine read symbol)

inductive State
  | A | B | C | D | F | G | H | I | J | K | L | M | N | O | P | Q | R
  deriving DecidableEq, Repr

def labels : List State := [.A,.B,.C,.D,.F,.G,.H,.I,.J,.K,.L,.M,.N,.O,.P,.Q,.R]

theorem state_count : labels.length = 17 ∧ labels.Nodup ∧ ∀ s : State, s ∈ labels := by
  refine ⟨rfl,by decide +kernel,?_⟩
  intro s
  cases s <;> decide +kernel

structure Config where
  state : State
  head : Int
  cell : Int → Bool

-- (write, move right?, next state)
def rule : State → Bool → Bool × Bool × State
  | .A, false => (true, true, .K)
  | .A, true => (true, true, .A)
  | .B, false => (false, false, .M)
  | .B, true => (false, true, .B)
  | .C, false => (true, false, .B)
  | .C, true => (false, true, .C)
  | .D, false => (true, true, .O)
  | .D, true => (true, false, .O)
  | .F, false => (true, false, .M)
  | .F, true => (false, true, .F)
  | .G, false => (true, false, .G)
  | .G, true => (false, false, .H)
  | .H, false => (true, false, .H)
  | .H, true => (true, false, .I)
  | .I, false => (false, true, .A)
  | .I, true => (true, true, .L)
  | .J, false => (false, true, .J)
  | .J, true => (true, true, .R)
  | .K, false => (false, true, .D)
  | .K, true => (true, true, .N)
  | .L, false => (true, true, .F)
  | .L, true => (false, true, .L)
  | .M, false => (false, false, .G)
  | .M, true => (true, true, .B)
  | .N, false => (false, true, .B)
  | .N, true => (false, true, .N)
  | .O, false => (true, false, .Q)
  | .O, true => (true, true, .M)
  | .P, false => (false, false, .J)
  | .P, true => (true, false, .P)
  | .Q, false => (false, false, .P)
  | .Q, true => (true, false, .Q)
  | .R, false => (true, false, .P)
  | .R, true => (true, true, .C)

def step (c : Config) : Config :=
  let (w, right, s) := rule c.state (c.cell c.head)
  ⟨s, if right then c.head+1 else c.head-1, fun i => if i = c.head then w else c.cell i⟩

def run (c : Config) : Nat → Config
  | 0 => c
  | n+1 => run (step c) n

def seed : Config := ⟨.A,0,fun _ => false⟩
def Repeats := ∃ t p : Nat, 0 < p ∧ run seed t = run seed (t+p)
def TwoCycle := ∃ t : Nat, run seed t = run seed (t+2)
def Signal (m : Config) := m.state = .M ∧ m.cell m.head = true ∧ m.cell (m.head+1) = false

def merge : GoldbachBounce.State → State
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .E => .M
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

def project (m : Machine) : Config := ⟨merge m.state,m.head,m.cell⟩

theorem run_add (c : Config) (a b : Nat) : run c (a+b) = run (run c a) b := by
  induction a generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih (step c)

theorem simulation (c d : Machine) (h : Physical.step c = some d) :
    step (project c) = project d := by
  obtain ⟨s,i,b⟩ := c
  simp only [Physical.step] at h
  cases e : b i <;> cases s <;>
    simp only [e,Physical.rule,Option.map] at h <;>
    first | contradiction | cases Option.some.inj h; simp only [step,project,e]; rfl

theorem lift (t : Nat) (c d : Machine) (h : Physical.run c t = some d) :
    run (project c) t = project d := by
  induction t generalizing c with
  | zero => cases Option.some.inj h; rfl
  | succ t ih =>
    rw [Physical.run] at h
    cases e : Physical.step c with
    | none => rw [e] at h; contradiction
    | some m =>
      rw [e] at h
      rw [run,simulation _ _ e]
      exact ih m h

theorem reportSignal (m : Machine) (n : Nat) (h : Physical.Reports n m) :
    Signal (project m) := by
  refine ⟨?_,h.1.2,?_⟩
  · change merge m.state = _
    rw [h.1.1]
    rfl
  · change m.cell (m.head+1) = false
    have e := h.2.2 1
    simpa using e

theorem atSignal (n : Nat) (f : First n) : ∃ t, Signal (run seed t) := by
  obtain ⟨t,m,h,r⟩ := Physical.reachReport n f
  refine ⟨t,?_⟩
  change Signal (run (project Physical.seed) t)
  rw [lift _ _ _ h]
  exact reportSignal m n r

theorem cycle (x : Config) (hx : Signal x) : run x 2 = x := by
  obtain ⟨s,i,b⟩ := x
  obtain ⟨rfl,e,g⟩ := hx
  change b i = true at e
  change b (i+1) = false at g
  have a : step ⟨.M,i,b⟩ = ⟨.B,i+1,b⟩ := by
    simp only [step,e,rule,ite_true,Config.mk.injEq,true_and]
    funext j
    split
    · subst j; exact e.symm
    · rfl
  have d : step ⟨.B,i+1,b⟩ = ⟨.M,i,b⟩ := by
    simp only [step,g,rule,Bool.false_eq_true,ite_false,Int.add_sub_cancel,Config.mk.injEq,true_and]
    funext j
    split
    · subst j; exact g.symm
    · rfl
  exact (congrArg step a).trans d

theorem firstCycle (n : Nat) (f : First n) : TwoCycle := by
  obtain ⟨t,h⟩ := atSignal n f
  refine ⟨t,?_⟩
  rw [run_add,cycle _ h]

theorem loopBound {a p : Nat} (pos : 0 < p) (loop : run seed a = run seed (a+p))
    (t : Nat) : ∃ k < a+p, run seed t = run seed k := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t < a+p
    · exact ⟨t,lt,rfl⟩
    obtain ⟨k,small,eq⟩ := ih (t-p) (by omega)
    refine ⟨k,small,?_⟩
    rw [← eq]
    have h := congrArg (fun x => run x (t-(a+p))) loop
    rw [← run_add,← run_add, show a+(t-(a+p))=t-p by omega,
      show a+p+(t-(a+p))=t by omega] at h
    exact h.symm

-- A cell more than k positions to the left of the current head
-- cannot have been visited, even if the head never changed direction.
theorem bounds (k : Nat) :
    ∀ i : Int, i < (run seed k).head - k → (run seed k).cell i = false := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    rw [run_add]
    change ∀ i : Int, i < (step (run seed k)).head - ↑(k+1 : Nat) →
      (step (run seed k)).cell i = false
    have le : (step (run seed k)).head ≤ (run seed k).head+1 := by
      unfold step
      dsimp only
      split
      · exact Int.le_refl _
      · exact Int.le_trans (Int.sub_le_self _ (by decide)) (Int.le_add_one (Int.le_refl _))
    intro i small
    have a : i < (run seed k).head - k := by omega
    have b : i < (run seed k).head := by omega
    change (if i = (run seed k).head then _ else (run seed k).cell i) = false
    rw [ite_eq_right (Int.ne_of_lt b)]
    exact ih _ a

theorem leftMark (i : Nat) : read (zeros i [true,true,false,false,false]) i = true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show zeros (i+1) [true,true,false,false,false] = false :: zeros i [true,true,false,false,false] by simp [zeros, List.replicate_succ]]
    exact ih

theorem far (k : Nat) (g : Checked k) :
    ∃ t, ∀ i, run seed t = run seed i → k < i := by
  obtain ⟨t,path⟩ := reach k g
  have h := Physical.liftRun t Blank.seed 0
  rw [Physical.blank,path] at h
  rcases h with ⟨d,j,e,p⟩ | ⟨bad,_⟩
  · cases Option.some.inj e
    have traj := lift _ _ _ p
    refine ⟨t,?_⟩
    intro i eq
    change run seed t = _ at traj
    rw [eq] at traj
    have b := bounds i
    rw [traj] at b
    change ∀ x : Int, x < j - i → _ at b
    let z := 6+2*k-3-1
    let x := j - (z : Int) - 1
    apply Decidable.byContradiction
    intro no
    have hzero := b x (by unfold x z; omega)
    change symbol (zeros z [true,true,false,false,false]) _ (x-j) = false at hzero
    have off : x-j = Int.negSucc z := by
      change x-j = -((z : Int)+1)
      unfold x
      omega
    rw [off] at hzero
    exact Bool.noConfusion ((leftMark z).symm.trans hzero)
  · contradiction

theorem firstByRepeat {a p : Nat} (pos : 0 < p)
    (loop : run seed a = run seed (a+p)) : ∃ n, First n := by
  rcases checked_or_first (a+p) with good | bad
  · obtain ⟨t,h⟩ := far (a+p) good
    obtain ⟨i,lt,e⟩ := loopBound pos loop t
    exact (Nat.lt_asymm lt (h i e)).elim
  · exact bad

theorem repeated : Repeats ↔ ∃ n, First n := by
  constructor
  · rintro ⟨a,p,pos,h⟩
    exact firstByRepeat pos h
  · rintro ⟨n,f⟩
    obtain ⟨t,path⟩ := firstCycle n f
    exact ⟨t,2,by decide,path⟩

theorem repeats_iff : Repeats ↔ Goldbach18.Halts := by
  rw [repeated, Goldbach18.halt_event]
  constructor
  · rintro ⟨n,f⟩
    obtain ⟨t,m,h,r⟩ := Physical.reachReport n f
    exact (exists_congr Physical.same_halt).mp (Physical.stop_iff_halts.mp ⟨t,m,h,r.1⟩)
  · exact firstOfHalt

theorem two_iff : TwoCycle ↔ Goldbach18.Halts := by
  rw [← repeats_iff]
  constructor
  · rintro ⟨t,h⟩; exact ⟨t,2,by decide,h⟩
  · intro h
    obtain ⟨n,f⟩ := repeated.mp h
    exact firstCycle n f

theorem signal_iff : (∃ t, Signal (run seed t)) ↔ Goldbach18.Halts := by
  constructor
  · rintro ⟨t,h⟩
    apply two_iff.mp
    exact ⟨t,by rw [run_add,cycle _ h]⟩
  · intro h
    obtain ⟨n,f⟩ := firstOfHalt (Goldbach18.halt_event.mp h)
    exact atSignal n f

theorem counterexample_iff :
    Repeats ↔ ∃ n : Nat, 4 ≤ n ∧ n%2 = 0 ∧ ¬ HasPair n :=
  repeats_iff.trans Goldbach18.halts_iff_counterexample

theorem never_repeats_iff : (¬ Repeats) ↔ Goldbach := by
  rw [repeats_iff, Goldbach18.halt_event, Blank.nonhalting_iff]

end GoldbachBounce.Blank.Loop

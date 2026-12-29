import GoldbachBlankMotion

/- Direction-only observers. The observer never changes a transition.
   A transition can raise an alarm, including on the very first step. -/
namespace GoldbachBounce.Blank.Loop
namespace Motion
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def directions : Config → Nat → List Bool
  | _, 0 => []
  | c, n+1 => right c :: directions (step c) n

def sample : List Bool := "RRRLLLLLRRRLLLRRRRRRLLLLLRRRRRRLLLRRRRRLLLLLLRLLLLRRRRRRRLLLLLLRRRRRLLLLRRRLRRLLLLLRRRRRRRRRLLLLRRRLRRLLLLLRRRRRRLLLLLLLRL".toList.map (· == 'R')

theorem actual : directions seed 122 = sample := by decide +kernel

def triple (c : Config) := (right c,right (step c),right (step (step c)))

def triples (w : List Bool) : List (Bool × Bool × Bool) :=
  match w with
  | x::y::z::rest => (x,y,z)::triples (y::z::rest)
  | _ => []

theorem allTriples : ∀ x y z, (x,y,z) ∈ triples (sample.take 77) := by decide +kernel

theorem tripleAt {c : Config} {n : Nat} {x y z : Bool}
    (h : (x,y,z) ∈ triples (directions c n)) :
    ∃ t, t+3 ≤ n ∧ triple (run c t) = (x,y,z) := by
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    match n with
    | 0 | 1 => contradiction
    | k+2 =>
      rw [directions,directions,directions,triples,List.mem_cons] at h
      rcases h with e|m
      · exact ⟨0,by omega,e.symm⟩
      obtain ⟨t,l,d⟩ := ih (c:=step c) m
      exact ⟨t+1,by omega,d⟩

theorem take (c : Config) (n m : Nat) (le : n ≤ m) :
    (directions c m).take n = directions c n := by
  induction n generalizing c m with
  | zero => simp [directions]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => rw [directions,directions,List.take_succ_cons,ih _ _ (by omega)]

theorem occurs (x y z : Bool) : ∃ t, t+3 ≤ 77 ∧ triple (run seed t) = (x,y,z) := by
  have h := allTriples x y z
  rw [← actual,take _ _ _ (by decide)] at h
  exact tripleAt h

-- A monitor restricted to the most recent three moves cannot
-- recognize the cycle locally on this run. The startup already
-- contains all eight possible triples, before the cycle is possible.
theorem noCycle : ∀ t : Fin 122, ¬ Four (run seed t.val) := by
  have no : ¬ Four (run seed 122) := by unfold Four; decide +kernel
  intro i h
  obtain ⟨s,k,f⟩ := (atTime _).mp h
  exact no ((atTime _).mpr ⟨s,k,by omega⟩)

theorem insufficient (p : Bool × Bool × Bool → Prop)
    (sound : ∀ t, p (triple (run seed t)) → Four (run seed t)) :
    ∀ v, ¬ p v := by
  rintro ⟨x,y,z⟩ h
  obtain ⟨t,le,g⟩ := occurs x y z
  exact noCycle ⟨t,by omega⟩ (sound t (by rwa [g]))

-- A finite observer is a deterministic transition table plus
-- alarm labels on its edges. Counting excludes the alarm itself.
variable {α : Type}
abbrev Machine (α : Type) := α → Bool → α
abbrev Bell (α : Type) := α → Bool → Bool

def follow (m : Machine α) (q : α) : List Bool → α
  | [] => q
  | b::w => follow m (m q b) w

def quiet (m : Machine α) (f : Bell α) (q : α) : List Bool → Bool
  | [] => true
  | b::w => !f q b && quiet m f (m q b) w

theorem quietAppend (m : Machine α) (f : Bell α) (q : α) (u v : List Bool) :
    quiet m f q (u++v) = (quiet m f q u && quiet m f (follow m q u) v) := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,quiet,follow,ih,Bool.and_assoc]

theorem more (c : Config) (n k : Nat) : directions c (n+k) =
    directions c n ++ directions (run c n) k := by
  induction n generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,directions,directions,run,ih,List.cons_append]

def transition (i : Fin 4) (b : Bool) : Fin 4 :=
  if b then if i=1 ∨ i=3 then 2 else 0
       else if i=2 then 3 else 1
def alarm (i : Fin 4) (b : Bool) := decide (i=3) && b

def pattern : List Bool := [false,true,false,true]
def past : Fin 4 → List Bool
  | 0 => [] | 1 => [false] | 2 => [false,true] | 3 => [false,true,false]

-- Direct specification as a sliding test.
def free : List Bool → Bool
  | false::true::false::true::_ => false
  | _::w => free w
  | [] => true

theorem slide (b : Bool) (w : List Bool) :
    free (b::w) = ((!((b::w).take 4 == pattern)) && free w) := by
  cases b
  all_goals
    match w with
    | [] => rfl
    | [x] => cases x <;> rfl
    | [x,y] => cases x <;> cases y <;> rfl
    | u::v::z::_ => cases u <;> cases v <;> cases z <;> rfl

theorem equiv4 (i : Fin 4) (w : List Bool) :
    quiet transition alarm i w = free (past i ++ w) := by
  induction w generalizing i with
  | nil =>
    match i with
    | 0 | 1 | 2 | 3 => rfl
  | cons b w ih =>
    rw [quiet,ih]
    match i, b with
    | 0, false | 0, true | 1, false | 1, true | 2, false | 2, true |
      3, false | 3, true => rfl


theorem freeAt (c : Config) (n : Nat) :
    free (directions c n) = false ↔
      ∃ t, t+4 ≤ n ∧ directions (run c t) 4 = pattern := by
  induction n generalizing c with
  | zero =>
    simp only [directions,free]
    exact ⟨by intro a; contradiction,fun ⟨_,h,_⟩ => by omega⟩
  | succ n ih =>
    rw [directions,slide,Bool.and_eq_false_iff,Bool.not_eq_false',beq_iff_eq,ih]
    constructor
    · rintro (h|⟨u,le,p⟩)
      · have len : 4 ≤ n+1 := by
          have eq := congrArg List.length h
          rw [← directions] at eq
          have length (c : Config) (n : Nat) : (directions c n).length = n := by
            induction n generalizing c with
            | zero => rfl
            | succ n ih => rw [directions,List.length_cons,ih]
          rw [List.length_take,length] at eq
          change min 4 (n+1) = 4 at eq
          omega
        rw [← directions,take _ _ _ len] at h
        exact ⟨0,len,h⟩
      · exact ⟨u+1,by omega,p⟩
    · rintro ⟨t,le,p⟩
      cases t with
      | zero =>
        left
        rw [← directions,take _ _ _ le]
        exact p
      | succ u => exact Or.inr ⟨u,by omega,p⟩

theorem obs (c : Config) :
    directions c 4 = pattern ↔ Four c ∧ right c = false := by
  simp only [directions,pattern,Four,List.cons.injEq,and_true]
  generalize right c = a
  generalize right (step c) = b
  generalize right (step (step c)) = d
  generalize right (step (step (step c))) = e
  cases a <;> cases b <;> cases d <;> cases e <;> decide

theorem trips (n : Nat) : quiet transition alarm 0 (directions seed n) = false ↔
    ∃ s, Goldbach18.StopsAt s ∧ s+3 ≤ n := by
  rw [equiv4]
  change free (directions seed n) = false ↔ _
  rw [freeAt]
  constructor
  · rintro ⟨t,le,pattern⟩
    obtain ⟨s,h,k⟩ := (atTime t).mp ((obs _).mp pattern).1
    exact ⟨s,h,by omega⟩
  · rintro ⟨s,h,le⟩
    obtain ⟨j,t,_,g,rfl⟩ := endOfStop h
    refine ⟨t+1,by omega,(obs _).mpr
      ⟨(atTime _).mpr ⟨t+2,h,Nat.le_refl _⟩,?_⟩⟩
    have w : step (run seed (t+1)) = run seed (t+2) := (run_add _ (t+1) 1).symm
    have signal := g.2.2.1.1
    rw [← w] at signal
    change (rule _ _).2.2 = _ at signal
    unfold right cmd reads
    rw [g.2.1] at signal ⊢
    generalize (run seed (t+1)).cell (run seed (t+1)).head = b at *
    cases b
    · rfl
    · contradiction

#print axioms occurs
#print axioms insufficient
#print axioms trips

end Motion
end GoldbachBounce.Blank.Loop

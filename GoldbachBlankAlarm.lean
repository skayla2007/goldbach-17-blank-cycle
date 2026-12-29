import GoldbachBlankMinimal

/- The delay, observation hypothesis and positive test are explicit.
   Unconditionally require silence during the true opening and activation
   on a possible continuation. No assumption about counterexamples. -/
namespace GoldbachBounce.Blank.Loop
namespace Motion
variable {k : Nat}

def padM (le : k ≤ 3) (m : Machine (Fin k)) : Machine Q := fun i b =>
  if h : i.val < k then (m ⟨i.val,h⟩ b).castLE le else i
def padB (k : Nat) (f : Bell (Fin k)) : Bell Q := fun i b =>
  if h : i.val < k then f ⟨i.val,h⟩ b else false

theorem unchanged (le : k ≤ 3) (m : Machine (Fin k)) (f : Bell (Fin k)) (q : Fin k)
    (w : List Bool) :
    quiet (padM le m) (padB k f) (q.castLE le) w = quiet m f q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [quiet,quiet]
    have a : padM le m (q.castLE le) b = (m q b).castLE le := by
      simp [padM, Fin.castLE, q.isLt]
    have c : padB k f (q.castLE le) b = f q b := by simp [padB,Fin.castLE,q.isLt]
    rw [a,c,ih]

theorem lockedSmall (le : k ≤ 3) (m : Machine (Fin k)) (f : Bell (Fin k)) (q : Fin k)
    (safe : quiet m f q (directions seed 122) = true) (w : List Bool) :
    quiet m f q (directions seed 122 ++ w) = true := by
  rw [← unchanged le] at safe ⊢
  exact locked _ _ _ safe w

def Useful (k : Nat) :=
  ∃ (m : Machine (Fin k)) (f : Bell (Fin k)) (q : Fin k),
    quiet m f q (directions seed 122) = true ∧
      ∃ w, quiet m f q (directions seed 122 ++ w) = false

theorem quiet122 : quiet transition alarm 0 (directions seed 122) = true := by
  rw [actual]; decide +kernel

theorem fromAny (i : Fin 4) : quiet transition alarm i pattern = false := by
  match i with
  | 0 | 1 | 2 | 3 => rfl

theorem upper : Useful 4 := by
  refine ⟨transition,alarm,0,quiet122,pattern,?_⟩
  rw [quietAppend,fromAny,Bool.and_false]

theorem lower (ok : Useful k) : 4 ≤ k := by
  by_cases le : 4 ≤ k
  · exact le
  obtain ⟨m,f,q,s,w,h⟩ := ok
  rw [lockedSmall (by omega) m f q s w] at h
  contradiction

theorem minimum : Useful 4 ∧ ∀ n, Useful n → 4 ≤ n := ⟨upper,fun _ => lower⟩

theorem actualAlarm :
    (∃ n, quiet transition alarm 0 (directions seed n) = false) ↔
      ∃ n : Nat, 4 ≤ n ∧ n % 2 = 0 ∧ ¬ HasPair n := by
  rw [← counterexample_iff,repeats_iff]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨s,k,_⟩ := (trips _).mp h
    exact ⟨s,k⟩
  · rintro ⟨s,h⟩
    exact ⟨s+3,(trips _).mpr ⟨s,h,Nat.le_refl _⟩⟩

#print axioms minimum
#print axioms sharp
#print axioms actualAlarm

end Motion
end GoldbachBounce.Blank.Loop

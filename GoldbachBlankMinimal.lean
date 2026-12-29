import GoldbachBlankObserver

/- A deterministic observer with three control states that gives no
   alarm in the first 122 moves cannot give an alarm on any continuation,
   even one that is not produced by the machine. -/
namespace GoldbachBounce.Blank.Loop
namespace Motion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

abbrev Q := Fin 3
def slot (i : Q) (b : Bool) := 2*i.val + b.toNat

def inspect (m : Machine Q) (i : Q) (h : Nat) : List Bool → Q × Nat
  | [] => (i,h)
  | b :: w => inspect m (m i b) (h ||| 2^slot i b) w

def silent (f : Bell Q) (h : Nat) : Prop :=
  ∀ i b, h.testBit (slot i b) = true → f i b = false

theorem silentStep {f : Bell Q} {h : Nat} {i : Q} {b : Bool}
    (p : silent f h) (g : f i b = false) : silent f (h ||| 2^slot i b) := by
  intro q c a
  rw [Nat.testBit_or,Nat.testBit_two_pow] at a
  rw [Bool.or_eq_true] at a
  rcases a with r|e
  · exact p q c r
  · have unique : ∀ u v : Q, ∀ a b : Bool, slot u a = slot v b → u=v ∧ a=b := by decide
    have eq : slot i b = slot q c := by simpa [eq_comm] using e
    obtain ⟨rfl,rfl⟩ := unique _ _ _ _ eq
    exact g

theorem inspectOK (m : Machine Q) (f : Bell Q) (q : Q) (h : Nat) (w : List Bool)
    (good : quiet m f q w = true) (prev : silent f h) :
    (inspect m q h w).1 = follow m q w ∧ silent f (inspect m q h w).2 := by
  induction w generalizing q h with
  | nil => exact ⟨rfl,prev⟩
  | cons b w ih =>
    rw [inspect, follow]
    simp only [quiet,Bool.and_eq_true,Bool.not_eq_true'] at good
    exact ih _ _ good.2 (silentStep prev good.1)

def closed (m : Machine Q) (l : List Q) (h : Nat) :=
  l.all (fun s => h.testBit (slot s false) && h.testBit (slot s true) &&
    m s false ∈ l && m s true ∈ l)
def enough (m : Machine Q) (i : Q) (h : Nat) :=
  closed m [0,1,2] h || closed m [i] h || closed m [i,m i false] h ||
    closed m [i,m i true] h

theorem closedQuiet (m : Machine Q) (f : Bell Q) (q : Q) (l : List Q) (h : Nat)
    (past : silent f h) (ok : closed m l h = true) (mem : q ∈ l) (w : List Bool) :
    quiet m f q w = true := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    have c := List.all_eq_true.mp ok q mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at c
    rw [quiet]
    cases b
    · rw [past _ _ c.1.1.1,ih _ c.1.2]; rfl
    · rw [past _ _ c.1.1.2,ih _ c.2]; rfl

theorem after (m : Machine Q) (f : Bell Q) (q : Q) (h : Nat)
    (past : silent f h) (ok : enough m q h = true) (w : List Bool) :
    quiet m f q w = true := by
  simp only [enough,Bool.or_eq_true] at ok
  rcases ok with ((all|one)|two)|three
  · have h : ∀ v : Q, v ∈ [0,1,2] := by decide
    exact closedQuiet m f q _ _ past all (h q) w
  · exact closedQuiet m f q _ _ past one (by simp) w
  · exact closedQuiet m f q _ _ past two (by simp) w
  · exact closedQuiet m f q _ _ past three (by simp) w

def certified (m : Machine Q) (q : Q) :=
  let p := inspect m q 0 sample
  enough m p.1 p.2

def table (a b c d e f : Q) : Machine Q := fun i j =>
  match i.val with
  | 0 => if j then b else a
  | 1 => if j then d else c
  | _ => if j then f else e

theorem tabulated (m : Machine Q) :
    m = table (m 0 false) (m 0 true) (m 1 false) (m 1 true) (m 2 false) (m 2 true) := by
  funext i j
  match i,j with
  | 0,false | 0,true | 1,false | 1,true | 2,false | 2,true => rfl

def for3 (f : Q → Bool) := f 0 && f 1 && f 2
theorem each {f : Q → Bool} (pass : for3 f = true) (q : Q) : f q = true := by
  simp only [for3,Bool.and_eq_true] at pass
  match q with
  | 0 => exact pass.1.1
  | 1 => exact pass.1.2
  | 2 => exact pass.2

def test (a b : Q) := for3 fun c => for3 fun d => for3 fun e => for3 fun f =>
  for3 fun q => certified (table a b c d e f) q

private theorem test00 : test 0 0 = true := by decide +kernel
private theorem test01 : test 0 1 = true := by decide +kernel
private theorem test02 : test 0 2 = true := by decide +kernel
private theorem test10 : test 1 0 = true := by decide +kernel
private theorem test11 : test 1 1 = true := by decide +kernel
private theorem test12 : test 1 2 = true := by decide +kernel
private theorem test20 : test 2 0 = true := by decide +kernel
private theorem test21 : test 2 1 = true := by decide +kernel
private theorem test22 : test 2 2 = true := by decide +kernel

theorem certified_all (m : Machine Q) (q : Q) : certified m q = true := by
  have h (a b : Q) : test a b = true := by
    match a,b with
    | 0,0 => exact test00
    | 0,1 => exact test01
    | 0,2 => exact test02
    | 1,0 => exact test10
    | 1,1 => exact test11
    | 1,2 => exact test12
    | 2,0 => exact test20
    | 2,1 => exact test21
    | 2,2 => exact test22
  rw [tabulated m]
  exact each (each (each (each (each (h _ _) _) _) _) _) q

theorem locked (m : Machine Q) (f : Bell Q) (q : Q)
    (safe : quiet m f q (directions seed 122) = true) :
    ∀ w : List Bool, quiet m f q (directions seed 122 ++ w) = true := by
  intro w
  rw [actual] at safe ⊢
  obtain ⟨same,visited⟩ := inspectOK m f q 0 sample safe (by
    intro i b h
    simp at h)
  rw [quietAppend,safe,← same]
  exact after m f _ _ visited (certified_all m q) w

theorem sharp :
    ∃ (m : Machine Q) (f : Bell Q) (q : Q),
      quiet m f q (directions seed 121) = true ∧ quiet m f q (directions seed 122) = false := by
  refine ⟨table 0 1 2 1 1 0,fun i b => i == 0 && !b,0,?_⟩
  rw [← take seed 121 122 (by decide),actual]
  decide +kernel


end Motion
end GoldbachBounce.Blank.Loop

import GoldbachBlankFirst

/- A second presentation with consecutive state indices and a head-relative tape.
   The step returns another configuration unconditionally. -/
namespace GoldbachBounce.Blank.Loop.Relative

abbrev Cfg := Fin 17 × (Int → Bool)
abbrev Move := Bool × Bool × Fin 17
abbrev Row := Move × Move
abbrev Program := Fin 17 → Row

def step (m : Program) (c : Cfg) : Cfg :=
  let row := m c.1
  let (w,r,s) := if c.2 0 then row.2 else row.1
  let d : Int := if r then 1 else -1
  (s, fun i => if i+d = 0 then w else c.2 (i+d))

def run (m : Program) (c : Cfg) : Nat → Cfg
  | 0 => c
  | n+1 => step m (run m c n)

def blank : Cfg := (0,fun _ => false)
def code : State → Fin 17
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3
  | .F => 4
  | .G => 5
  | .H => 6
  | .I => 7
  | .J => 8
  | .K => 9
  | .L => 10
  | .M => 11
  | .N => 12
  | .O => 13
  | .P => 14
  | .Q => 15
  | .R => 16

def table (i : Fin 17) : Row :=
  match i.val with
  | 0 => ((true, true, 9), (true, true, 0))
  | 1 => ((false, false, 11), (false, true, 1))
  | 2 => ((true, false, 1), (false, true, 2))
  | 3 => ((true, true, 13), (true, false, 13))
  | 4 => ((true, false, 11), (false, true, 4))
  | 5 => ((true, false, 5), (false, false, 6))
  | 6 => ((true, false, 6), (true, false, 7))
  | 7 => ((false, true, 0), (true, true, 10))
  | 8 => ((false, true, 8), (true, true, 16))
  | 9 => ((false, true, 3), (true, true, 12))
  | 10 => ((true, true, 4), (false, true, 10))
  | 11 => ((false, false, 5), (true, true, 1))
  | 12 => ((false, true, 1), (false, true, 12))
  | 13 => ((true, false, 15), (true, true, 11))
  | 14 => ((false, false, 8), (true, false, 14))
  | 15 => ((false, false, 14), (true, false, 15))
  | _ => ((true, false, 14), (true, true, 2))

def encode (a : Bool × Bool × State) : Move := (a.1,a.2.1,code a.2.2)
def relative (c : Config) : Cfg := (code c.state, fun i => c.cell (c.head+i))

theorem cells (s : State) (b : Bool) :
    (if b then (table (code s)).2 else (table (code s)).1) = encode (rule s b) := by
  cases s <;> cases b <;> rfl

theorem injective {s t : State} (e : code s = code t) : s = t := by
  have h : ∀ s ∈ labels, ∀ t ∈ labels, code s = code t → s = t := by decide +kernel
  exact h _ (state_count.2.2 s) _ (state_count.2.2 t) e

theorem cancel (x y : Int) : x+y = x ↔ y = 0 :=
  ⟨fun e => Int.add_left_cancel (e.trans (Int.add_zero x).symm),
   fun e => by rw [e, Int.add_zero]⟩

theorem relative_step (c : Config) :
    step table (relative c) = relative (Loop.step c) := by
  unfold step relative Loop.step
  dsimp only
  simp only [Int.add_zero, cells]
  generalize rule _ _ = a
  obtain ⟨w,r,s⟩ := a
  cases r <;> simp only [encode,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq,true_and] <;>
    funext i
  · simp only [Int.sub_eq_add_neg,Int.add_assoc,Int.add_comm (-1) i,cancel]
  · simp only [Int.add_assoc,Int.add_comm 1 i,cancel]

theorem relative_run (c : Config) (t : Nat) :
    run table (relative c) t = relative (Loop.run c t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, relative_step, run_add]; rfl

theorem same (a p : Nat) (pos : 0 < p) :
    run table blank a = run table blank (a+p) ↔
      Loop.run seed a = Loop.run seed (a+p) := by
  change run table (relative seed) a = run table (relative seed) (a+p) ↔ _
  rw [relative_run,relative_run]
  refine ⟨fun e => (sameRepeat pos).mp ?_,congrArg relative⟩
  have tapes := congrArg Prod.snd e
  exact Prod.ext (injective (congrArg Prod.fst e)) tapes

theorem counterexample_iff :
    (∃ a p : Nat, 0 < p ∧ run table blank a = run table blank (a+p)) ↔
    ∃ n : Nat, 4 ≤ n ∧ n%2 = 0 ∧ ¬ HasPair n := by
  rw [← Loop.counterexample_iff]
  constructor
  · rintro ⟨a,p,pos,e⟩
    exact ⟨a,p,pos,(same a p pos).mp e⟩
  · rintro ⟨a,p,pos,e⟩
    exact ⟨a,p,pos,(same a p pos).mpr e⟩

#print axioms cells
#print axioms relative_run
#print axioms same
#print axioms counterexample_iff

end GoldbachBounce.Blank.Loop.Relative

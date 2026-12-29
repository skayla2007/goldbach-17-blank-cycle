import Std

/-! An 18-state, two-symbol, blank-tape machine for strong Goldbach.
A full run uses one head on a two-way infinite tape. E reading 1 is the
only undefined instruction. The final section states the equivalence using
the integer tape and all even natural numbers at least four.

The reusable list, arithmetic and integer-tape lemmas below are extracted
from GoldbachBounce.lean. Its transition table and cycle theorem are absent.
See README.md for provenance and commands to check this file independently. -/

namespace GoldbachBounce

inductive State
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P | Q | R
  deriving Repr, DecidableEq
abbrev Tape := List Bool

theorem rep_add (k m : Nat) (b : Bool) :
    List.replicate (k+m) b = List.replicate k b ++ List.replicate m b := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    exact congrArg (List.cons b) ih

def ones (k : Nat) (r : Tape) := List.replicate k true ++ r
def zeros (k : Nat) (r : Tape) := List.replicate k false ++ r
theorem join (a b : Nat) (r : Tape) :
    ones a (ones b r) = ones (a+b) r := by simp only [ones, rep_add, List.append_assoc]
theorem one (k : Nat) (r : Tape) :
    ones (k+1) r = true :: ones k r := by simp [ones, List.replicate_succ]
theorem zeroEnd (k : Nat) (r : Tape) :
    zeros k (false :: r) = zeros (k+1) r := by simp [zeros, rep_add]

theorem divides (e t : Nat) : e+1 ∣ e+t+2 ↔ t%(e+1) = e := by
  rw [Nat.dvd_iff_mod_eq_zero, show e+t+2 = e+1+(t+1) by omega,
    Nat.add_mod_left, ← Nat.mod_add_mod t (e+1) 1]
  have h := Nat.mod_lt t (show 0 < e+1 by omega)
  by_cases edge : t%(e+1) = e
  · rw [edge, Nat.mod_self]; exact iff_of_true rfl rfl
  rw [Nat.mod_eq_of_lt (show t%(e+1)+1 < e+1 by omega)]
  exact iff_of_false (Nat.succ_ne_zero _) edge

def IsPrime (n : Nat) := 2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → ¬ d ∣ n
def HasPair (n : Nat) := ∃ a b, IsPrime a ∧ IsPrime b ∧ a+b = n
def Goldbach := ∀ k : Nat, HasPair (2*k+4)

end GoldbachBounce

namespace GoldbachBounce.IntegerTape
open GoldbachBounce (State Tape)

inductive Direction where
  | left | right

structure Action where
  write : Bool
  move : Direction
  nextState : State

structure Machine where
  state : State
  head : Int
  cell : Int → Bool

def move (a : Action) (h : Int) : Int :=
  match a.move with
  | .left => h-1
  | .right => h+1

def perform (m : Machine) (a : Action) : Machine :=
  ⟨a.nextState, move a m.head, fun i => if i = m.head then a.write else m.cell i⟩

-- Convert the two finite lists, with implicit zero padding, to one tape.
def read (l : Tape) : Nat → Bool
  | 0 => l.headD false
  | n+1 => read l.tail n

@[simp] theorem read_nil (n : Nat) : read [] n = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def symbol (l r : Tape) : Int → Bool
  | .ofNat n => read r n
  | .negSucc n => read l n

theorem left_cells (l r : Tape) (w : Bool) (z : Int) :
    symbol l.tail (l.headD false :: w :: r.tail) (z+1) =
      if z = 0 then w else symbol l r z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rfl
  | negSucc n =>
    rw [ite_eq_right (by omega)]
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.negSucc (n+1)+1 = Int.negSucc n by omega]
      rfl

theorem right_cells (l r : Tape) (w : Bool) (z : Int) :
    symbol (w :: l) r.tail (z-1) =
      if z = 0 then w else symbol l r z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by
        change (n : Int) + 1 - 1 = (n : Int)
        omega]
      rfl
  | negSucc n =>
    rw [ite_eq_right (by omega), show Int.negSucc n - 1 = Int.negSucc (n+1) by omega]
    rfl

end GoldbachBounce.IntegerTape

/- An ordinary 18-state binary machine. A, reading an all-zero tape.
   E on 1 is the only undefined instruction. -/
namespace GoldbachBounce.Blank
inductive State
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P | Q | R
  deriving Repr, DecidableEq
open GoldbachBounce.Blank.State
structure Config where
  state : State
  left : Tape   -- nearest neighbour first
  right : Tape  -- starts at the head, both lists are padded by zeros
  deriving Repr, DecidableEq

-- Explicit end padding is immaterial to the infinite tape.
def leftRest : Tape → Tape
  | [] => [false,false]
  | _::xs => xs

def step (c : Config) : Option Config :=
  let tail := match c.right with | [] => [false] | _::z => z
  let goL := fun w s => some (Config.mk s (leftRest c.left)
    (c.left.headD false :: w :: tail))
  let goR := fun w s => some (Config.mk s (w :: c.left) c.right.tail)
  match c.state, c.right.headD false with
  | A, false => goR true K  | A, true => goR true A
  | B, false => goL false E  | B, true => goR false B
  | C, false => goL true B  | C, true => goR false C
  | D, false => goR true O  | D, true => goL true O
  | E, false => goL false G  | E, true => none
  | F, false => goL true M  | F, true => goR false F
  | G, false => goL true G  | G, true => goL false H
  | H, false => goL true H  | H, true => goL true I
  | I, false => goR false A  | I, true => goR true L
  | J, false => goR false J  | J, true => goR true R
  | K, false => goR false D  | K, true => goR true N
  | L, false => goR true F  | L, true => goR false L
  | M, false => goL false G  | M, true => goR true B
  | N, false => goR false B  | N, true => goR false N
  | O, false => goL true Q  | O, true => goR true M
  | P, false => goL false J  | P, true => goL true P
  | Q, false => goL false P  | Q, true => goL true Q
  | R, false => goL true P  | R, true => goR true C

def run (c : Config) : Nat → Option Config
  | 0 => some c
  | n+1 => (step c).bind (fun d => run d n)

def Goes (x y : Config) := ∃ t, run x t = some y

theorem run_add (c : Config) (a b : Nat) :
    run c (a+b) = (run c a).bind (fun d => run d b) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add, run, run]
    cases step c with
    | none => rfl
    | some d => exact ih d

theorem chain {x y z : Config} {m n t : Nat}
    (h : run x m = some y) (g : run y n = some z) (time : m+n = t) :
    run x t = some z := by
  rw [← time, run_add, h]
  exact g

theorem Goes.trans {x y z : Config} (h : Goes x y) (g : Goes y z) : Goes x z := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := g
  exact ⟨_,chain ht hu rfl⟩

def lookL (s : State) (l r : Tape) : Config := ⟨s,leftRest l,l.headD false :: r⟩

theorem sweepR {s : State} {a b : Bool}
    (h : ∀ l r, step ⟨s,l,a::r⟩ = some ⟨s,b::l,r⟩)
    (k : Nat) (l r : Tape) :
    run ⟨s,l,List.replicate k a ++ r⟩ k = some ⟨s,List.replicate k b ++ l,r⟩ := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, run, h]
    simpa [rep_add] using ih (b::l)

theorem sweepL {s : State} {a b : Bool}
    (h : ∀ l r, step ⟨s,l,a::r⟩ = some (lookL s l (b::r)))
    (k : Nat) (l r : Tape) :
    run (lookL s (List.replicate k a ++ l) r) k =
      some (lookL s l (List.replicate k b ++ r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, run]
    change (step ⟨s,_,a::r⟩).bind _ = _
    rw [h]
    simpa [rep_add,leftRest] using ih (b::r)

def pair (p q : Nat) : Config :=
  ⟨B,zeros (p-1) [true,true,false,false,false],false::ones q [false]⟩

def seed : Config := ⟨A,[],[]⟩
def Halts (c : Config) := ∃ n, run c n = none
theorem boot : run seed 58 = some (pair 3 3) := by decide +kernel

-- Test n=e+t+2 for divisibility by d=e+1. The first pass has t=0.
def trial (e t : Nat) (l r : Tape) : Config :=
  ⟨B,zeros (e+1) (ones (t+2) (false::l)),false::r⟩

-- The moving mark divides a+b+1 cells. One pass consumes t cells on the left.
def pass (a b s t : Nat) (l r : Tape) : Config :=
  lookL I (ones t (false::l)) (ones s (false::ones b (false::ones a (false::r))))

theorem startPass (e t : Nat) (l r : Tape) :
    Goes (trial e t l r) (pass 0 e 1 t l r) := by
  have h := sweepL (s:=G) (a:=false) (b:=true) (fun _ _ => rfl)
    e (ones (t+2) (false::l)) (false::false::r)
  exact ⟨_,chain (m:=2) (by rfl) (chain h (n:=2) (by rfl) rfl) rfl⟩

theorem backToI (a b s t : Nat) (l r : Tape) :
    Goes ⟨M,zeros b (true :: zeros s (ones (t+1) (false::l))),
          false :: ones a (false::r)⟩ (pass a b (s+1) t l r) := by
  have g := sweepL (s:=G) (a:=false) (b:=true) (fun _ _ => rfl)
    b (true::zeros s (ones (t+1) (false::l))) (false::ones a (false::r))
  have h := sweepL (s:=H) (a:=false) (b:=true) (fun _ _ => rfl)
    s (ones (t+1) (false::l)) (false::ones b (false::ones a (false::r)))
  exact ⟨_,chain (m:=1) (by rfl) (chain g (chain (m:=1) (by rfl)
    (chain h (n:=1) (by rfl) rfl) rfl) rfl) rfl⟩

theorem shiftMark (a b s t : Nat) (l r : Tape) :
    Goes (pass a (b+1) s (t+1) l r) (pass (a+1) b (s+1) t l r) := by
  have u := sweepR (s:=L) (a:=true) (b:=false) (fun _ _ => rfl)
    s (ones (t+1) (false::l)) (false::ones (b+1) (false::ones a (false::r)))
  have v := sweepR (s:=F) (a:=true) (b:=false) (fun _ _ => rfl)
    (b+1) (true::zeros s (ones (t+1) (false::l))) (false::ones a (false::r))
  apply Goes.trans _ (backToI (a+1) b s t l r)
  exact ⟨_,chain (m:=1) (by rfl) (chain u (chain (m:=1) (by rfl)
    (chain v (n:=1) (by rfl) rfl) rfl) rfl) rfl⟩

theorem wrapMark (a s t : Nat) (l r : Tape) :
    Goes (pass a 0 s (t+1) l r) (pass 0 a (s+1) t l r) := by
  have u := sweepR (s:=L) (a:=true) (b:=false) (fun _ _ => rfl)
    s (ones (t+1) (false::l)) (false::false::ones a (false::r))
  have v := sweepR (s:=B) (a:=true) (b:=false) (fun _ _ => rfl)
    a (false::true::zeros s (ones (t+1) (false::l))) (false::r)
  change run _ a = some ⟨B,zeros a (false::true::zeros s (ones (t+1) (false::l))),_⟩ at v
  rw [zeroEnd] at v
  have next : Goes ⟨E,zeros a (true :: zeros s (ones (t+1) (false::l))),
      false :: ones 0 (false::r)⟩ (pass 0 a (s+1) t l r) := by
    obtain ⟨n,h⟩ := backToI 0 a s t l r
    cases n with
    | zero => have no := congrArg (Option.map Config.state) h; change some M = some I at no; contradiction
    | succ k => exact ⟨k+1,h⟩
  apply Goes.trans _ next
  exact ⟨_,chain (m:=1) (by rfl) (chain u (chain (m:=4) (by rfl)
    (chain v (n:=1) (by rfl) rfl) rfl) rfl) rfl⟩

theorem manyPass (e i t : Nat) (l r : Tape) :
    Goes (pass 0 e 1 (t+i) l r)
      (pass (i%(e+1)) (e-i%(e+1)) (i+1) t l r) := by
  induction i generalizing t with
  | zero => simp [Goes]; exact ⟨0,rfl⟩
  | succ i ih =>
    rw [show t+(i+1) = (t+1)+i by omega]
    apply (ih (t+1)).trans
    have hi := Nat.mod_lt i (show 0 < e+1 by omega)
    rw [← Nat.mod_add_mod i (e+1) 1]
    by_cases edge : i%(e+1) = e
    · rw [edge, Nat.sub_self, Nat.mod_self, Nat.sub_zero]
      exact wrapMark _ _ _ _ _
    rw [Nat.mod_eq_of_lt (show i%(e+1)+1 < e+1 by omega),
      show e-i%(e+1) = e-(i%(e+1)+1)+1 by omega]
    exact shiftMark _ _ _ _ _ _

theorem finishPass (e t : Nat) (l r : Tape) :
    Goes (trial e t l r) (pass (t%(e+1)) (e-t%(e+1)) (t+1) 0 l r) := by
  have h := manyPass e t 0 l r
  rw [Nat.zero_add] at h
  exact (startPass e t l r).trans h

theorem exitPass (a s : Nat) (l r : Tape) :
    Goes (pass a 0 s 0 l r) ⟨D, false :: ones (s+1) (false::l), ones a (false::r)⟩ := by
  have h := sweepR (s:=A) (a:=true) (b:=true) (fun _ _ => rfl)
    s (false::l) (false::false::ones a (false::r))
  exact ⟨_,chain (m:=1) (by rfl) (chain h (n:=2) (by rfl) rfl) rfl⟩

theorem nextTrial (a b s : Nat) (l r : Tape) :
    Goes (pass a (b+1) s 0 l r) (trial (a+b) s l r) := by
  have h := sweepR (s:=A) (a:=true) (b:=true) (fun _ _ => rfl)
    s (false::l) (false::ones (b+1) (false::ones a (false::r)))
  have g := sweepR (s:=N) (a:=true) (b:=false) (fun _ _ => rfl)
    b (ones (s+2) (false::l)) (false::ones a (false::r))
  have f := sweepR (s:=B) (a:=true) (b:=false) (fun _ _ => rfl)
    a (zeros (b+1) (ones (s+2) (false::l))) (false::r)
  change run _ a = some ⟨B,zeros a (zeros (b+1) (ones (s+2) (false::l))),_⟩ at f
  have combine (x y : Nat) (v : Tape) : zeros x (zeros y v) = zeros (x+y) v := by
    simp only [zeros, rep_add, List.append_assoc]
  rw [combine] at f
  exact ⟨_,chain (m:=1) (by rfl) (chain h (chain (m:=2) (by rfl)
    (chain g (chain (m:=1) (by rfl) f rfl) rfl) rfl) rfl) rfl⟩

-- D sees a zero precisely when the only remaining divisor was 1.
theorem trials (e t n : Nat) (eq : e+t+2 = n)
    (tested : ∀ d, e+1 < d → d < n → ¬ d ∣ n) (l r : Tape) :
    ∃ u a, u+a = n ∧ (a=0 ↔ IsPrime n) ∧
      Goes (trial e t l r) ⟨D,false::ones u (false::l),ones a (false::r)⟩ := by
  induction e generalizing t with
  | zero =>
    have h := finishPass 0 t l r
    rw [show t%(0+1) = 0 from Nat.mod_one t] at h
    exact ⟨t+2,0,by omega,iff_of_true rfl ⟨by omega,fun d ge lt => tested d (by omega) lt⟩,
      h.trans (exitPass 0 (t+1) l r)⟩
  | succ e ih =>
    have h := finishPass (e+1) t l r
    by_cases edge : t%(e+1+1) = e+1
    · rw [edge, Nat.sub_self] at h
      have no : ¬ IsPrime n := by
        intro hp
        apply hp.2 (e+1+1) (by omega) (by omega)
        rw [← eq]
        exact (divides _ _).mpr edge
      exact ⟨t+2,e+1,by omega,iff_of_false (by omega) no,h.trans (exitPass _ _ _ _)⟩
    have next : ∀ d, e+1 < d → d < n → ¬ d ∣ n := by
      intro d gt lt
      by_cases hd : d = e+1+1
      · rw [hd, ← eq, divides]; exact edge
      exact tested d (by omega) lt
    have rem := Nat.mod_lt t (show 0 < e+1+1 by omega)
    have move := nextTrial (t%(e+1+1)) (e-t%(e+1+1)) (t+1) l r
    rw [show t%(e+1+1)+(e-t%(e+1+1)) = e by omega] at move
    rw [show e+1-t%(e+1+1) = (e-t%(e+1+1))+1 by omega] at h
    obtain ⟨u,a,sz,p,g⟩ := ih (t+1) (by omega) next
    exact ⟨u,a,sz,p,h.trans (move.trans g)⟩

-- When a divisor was found, D1 O0 fill the hole, Q rewinds
-- across the tested block and leaves P at the preceding cell.
theorem rewind (u a : Nat) (l r : Tape) :
    Goes ⟨D,false::ones u (false::l),ones (a+1) r⟩
      (lookL P l (false :: ones (u+1+(a+1)) r)) := by
  have g := sweepL (s:=Q) (a:=true) (b:=true) (fun _ _ => rfl)
    u (false::l) (true::ones (a+1) r)
  rw [show u+1+(a+1)=u+(a+2) by omega, ← join u (a+2) r]
  exact ⟨_,chain (m:=2) (by rfl) (chain g (n:=1) (by rfl) rfl) rfl⟩

def Result (c : Config) (n : Nat) (l r : Tape) :=
    (IsPrime n ∧ Goes c ⟨D,false::ones n (false::l),false::r⟩) ∨
    (¬ IsPrime n ∧ Goes c (lookL P l (false::ones (n+1) (false::r))))

theorem check (e t n : Nat) (eq : e+t+2 = n) (ht : t ≤ 1) (l r : Tape) :
    Result (trial e t l r) n l r := by
  have skipped : ∀ d, e+1 < d → d < n → ¬ d ∣ n := by
    intro d gt lt hd
    have h : d ∣ n-d := Nat.dvd_sub hd (Nat.dvd_refl d)
    have := Nat.le_of_dvd (by omega) h
    omega
  obtain ⟨u,a,sz,prime,path⟩ := trials e t n eq skipped l r
  cases a with
  | zero =>
    rw [show u=n by omega] at path
    exact Or.inl ⟨prime.mp rfl,path⟩
  | succ a =>
    have g := rewind u a l (false::r)
    rw [show u+1+(a+1)=n+1 by omega] at g
    exact Or.inr ⟨fun hp => Nat.succ_ne_zero _ (prime.mpr hp),path.trans g⟩

-- The first zero is a separator. The second zero is the guard for P.
def home (p q : Nat) : Config :=
  ⟨J,[false],false :: false :: ones p (false::ones q [false])⟩

theorem advance (p q : Nat) (hp : 1 ≤ p) :
    Goes (home (p+2) q) (pair p (q+1)) := by
  obtain ⟨i,rfl⟩ : ∃ i, p=i+1 := ⟨p-1,by omega⟩
  have h := sweepR (s:=C) (a:=true) (b:=false) (fun _ _ => rfl)
    (i+1) [true,true,false,false,false] (false::ones q [false])
  exact ⟨_,chain (m:=4) (by rfl) (chain h (n:=1) (by rfl) rfl) rfl⟩

theorem leftBad (p q : Nat) (hp : 2 ≤ p) :
    Goes (lookL P [false,false] (false::ones (p+1) (false::ones q [false])))
      (pair (p-1) (q+1)) := by
  have h := advance (p-1) q (by omega)
  rw [show p-1+2=p+1 by omega] at h
  exact Goes.trans (y:=home (p+1) q) ⟨2,rfl⟩ h

-- D0 O1 M1 keep three marks, so the first right trial uses d=q-2.
theorem rightEntry (p e : Nat) :
    Goes ⟨D,false::ones p [false,false,false],false::ones (e+3) [false]⟩
        (trial e 1 (ones p [false,false,false]) []) := by
  have g := sweepR (s:=B) (a:=true) (b:=false) (fun _ _ => rfl)
    (e+1) (true::true::true::false::ones p [false,false,false]) [false]
  exact ⟨_,chain (m:=3) (by rfl) g rfl⟩

theorem homeRight (p q : Nat) :
    Goes (lookL P (ones p [false,false,false]) (false::ones q [false]))
         (home p q) := by
  have g := sweepL (s:=P) (a:=true) (b:=true) (fun _ _ => rfl)
    p [false,false,false] (false::ones q [false])
  exact ⟨_,chain g (n:=1) (by rfl) rfl⟩

theorem rightBad (p q : Nat) (hp : 3 ≤ p) :
    Goes (lookL P (ones p [false,false,false]) (false::ones (q+1) [false]))
         (pair (p-2) (q+2)) := by
  have h := advance (p-2) (q+1) (by omega)
  rw [show p-2+2=p by omega] at h
  exact (homeRight p (q+1)).trans h

-- Both prime. P scans the right block. J1 R0 fills the middle zero.
-- P now scans the left block and returns to the same rewind routine.
theorem reset (p q : Nat) (hp : 2 ≤ p) :
    Goes ⟨D,false::ones q (false::ones p [false,false,false]),[false]⟩
         (pair (p+q-1) 3) := by
  have g := sweepL (s:=P) (a:=true) (b:=true) (fun _ _ => rfl)
    q (false::ones p [false,false,false]) [false,true,true,false]
  have f := sweepL (s:=P) (a:=true) (b:=true) (fun _ _ => rfl)
    p [false,false,false] (true::ones q [false,true,true,false])
  have ret : Goes (lookL P [false,false,false]
      (ones p (true::ones q [false,true,true,false]))) (pair (p+q-1) 3) := by
    have a := advance (p+q-1) 2 (by omega)
    rw [show p+q-1+2=p+(q+1) by omega] at a
    change Goes _ (pair (p+q-1) (2+1))
    have y : Goes (lookL P [false,false,false]
        (ones (p+(q+1)) [false,true,true,false])) (home (p+(q+1)) 2) := ⟨1,rfl⟩
    rw [← join p (q+1)] at y
    exact y.trans a
  obtain ⟨i,rfl⟩ : ∃ i, p=i+1 := ⟨p-1,by omega⟩
  exact Goes.trans (y:=_) ⟨_,chain (m:=4) (by rfl) (chain g
    (chain (m:=3) (by rfl) f rfl) rfl) rfl⟩ ret


theorem boundary (q : Nat) : run (pair 1 q) 2 = none := by rfl

-- At p=2 the trial would be outside the intended domain. Reachable
-- stages always begin with p odd >=3, and return to odd p or p>=3.
theorem testPair (p q : Nat) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (IsPrime p ∧ IsPrime q ∧ Goes (pair p q) (pair (p+q-1) 3)) ∨
    (¬ (IsPrime p ∧ IsPrime q) ∧
      ∃ a, 1 ≤ a ∧ a ≠ 2 ∧ a < p ∧ (a+1=p ∨ (IsPrime p ∧ a+2=p)) ∧
        Goes (pair p q) (pair a (p+q-a))) := by
  have left : Result (pair p q) p [false,false] (ones q [false]) := by
    obtain ⟨i,rfl⟩ : ∃ i, p=i+2 := ⟨p-2,by omega⟩
    exact check i 0 (i+2) rfl (by omega) _ _
  have right : Result ⟨D,false::ones p [false,false,false],false::ones q [false]⟩
      q (ones p [false,false,false]) [] := by
    obtain ⟨j,rfl⟩ : ∃ j, q=j+3 := ⟨q-3,by omega⟩
    have start := rightEntry p j
    rcases check j 1 (j+3) rfl (by omega) (ones p [false,false,false]) [] with h | h
    · exact Or.inl ⟨h.1,start.trans h.2⟩
    · exact Or.inr ⟨h.1,start.trans h.2⟩
  rcases left with ⟨l,path⟩ | ⟨no,path⟩
  · rcases right with ⟨r,endR⟩ | ⟨no,endR⟩
    · exact Or.inl ⟨l,r,path.trans (endR.trans (reset p q (by omega)))⟩
    · have ne : p ≠ 4 := by
        intro eq
        exact l.2 2 (by omega) (by omega) (by rw [eq]; decide)
      refine Or.inr ⟨fun yes => no yes.2,p-2,by omega,by omega,by omega,
        Or.inr ⟨l,by omega⟩,?_⟩
      rw [show p+q-(p-2)=q+2 by omega]
      exact path.trans (endR.trans (rightBad p q hp))
  · have ne : p ≠ 3 := by
      rintro rfl
      exact no ⟨by omega,fun d h h' => by rw [show d=2 by omega]; decide⟩
    refine Or.inr ⟨fun yes => no yes.1,p-1,by omega,by omega,by omega,Or.inl (by omega),?_⟩
    rw [show p+q-(p-1)=q+1 by omega]
    exact path.trans (leftBad p q (by omega))

def Available (p q : Nat) :=
  ∃ a b, IsPrime a ∧ IsPrime b ∧ a+b = p+q ∧ a ≤ p

theorem oddPrime (a : Nat) (h : IsPrime a) (ha : 3 ≤ a) : a%2 = 1 := by
  apply Decidable.byContradiction
  intro hh
  exact h.2 2 (by omega) (by omega) ((Nat.dvd_iff_mod_eq_zero).mpr (by omega))

theorem search (p q : Nat) (hp : 1 ≤ p) (ne : p ≠ 2) (hq : 3 ≤ q)
    (even : (p+q)%2 = 0) :
    (Available p q ∧ Goes (pair p q) (pair (p+q-1) 3)) ∨
    (¬ Available p q ∧ Halts (pair p q)) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    by_cases last : p = 1
    · subst p
      refine Or.inr ⟨?_,2,boundary q⟩
      rintro ⟨a,b,⟨ha,_⟩,_,_,le⟩
      omega
    rcases testPair p q (by omega) hq with ⟨l,r,g⟩ | ⟨no,a,ha,n2,lt,d,g⟩
    · exact Or.inl ⟨⟨_,_,l,r,rfl,Nat.le_refl _⟩,g⟩
    rcases ih a lt (p+q-a) ha n2 (by omega) (by omega) with h | h
    · obtain ⟨⟨u,v,hu,hv,e,le⟩,path⟩ := h
      rw [show a+(p+q-a)=p+q by omega] at path
      exact Or.inl ⟨⟨u,v,hu,hv,by omega,by omega⟩, g.trans path⟩
    · obtain ⟨na,k,hk⟩ := h
      obtain ⟨j,hj⟩ := g
      refine Or.inr ⟨?_, j+k, by rw [run_add, hj]; exact hk⟩
      rintro ⟨u,v,hu,hv,e,le⟩
      have diff : u ≠ p := by
        intro he
        have he' : v = q := by omega
        exact no ⟨he ▸ hu, he' ▸ hv⟩
      apply na
      refine ⟨u,v,hu,hv,by omega,?_⟩
      rcases d with d | ⟨prime,d⟩
      · omega
      -- When p is odd we can skip p-1. If p=3 the other summand
      -- would also be even and greater than two.
      apply Decidable.byContradiction
      intro gt
      have ho := oddPrime _ prime (by omega)
      have vo := oddPrime v hv (by omega)
      omega

def stage (n : Nat) := pair (n-3) 3

theorem stageStep (n : Nat) (big : 6 ≤ n) (evenSum : n%2 = 0) :
    (HasPair n ∧ ∃ t, 0 < t ∧ run (stage n) t = some (stage (n+2))) ∨
    (¬ HasPair n ∧ Halts (stage n)) := by
  unfold stage
  rw [show n+2-3=n-1 by omega]
  rcases search (n-3) 3 (by omega) (by omega) (by omega) (by omega) with h | h
  · obtain ⟨⟨a,b,ha,hb,e,_⟩,t,ht⟩ := h
    rw [show n-3+3 = n by omega] at ht
    refine Or.inl ⟨⟨a,b,ha,hb,by omega⟩,t,?_,ht⟩
    cases t with
    | zero =>
      have len := congrArg (fun c => c.map (fun d => d.left.length)) ht
      simp [pair,run,zeros] at len
      omega
    | succ => omega
  · refine Or.inr ⟨?_, h.2⟩
    rintro ⟨a,b,ha,hb,e⟩
    by_cases le : a ≤ n-3
    · exact h.1 ⟨a,b,ha,hb,by omega,le⟩
    · exact h.1 ⟨b,a,hb,ha,by omega,by omega⟩


theorem preserve {c d : Config} {t : Nat} (path : run c t = some d) :
    Halts c ↔ Halts d := by
  constructor
  · rintro ⟨n,hn⟩
    have le : t ≤ n := by
      by_cases lt : t ≤ n
      · exact lt
      rw [show t = n+(t-n) by omega, run_add, hn] at path
      contradiction
    rw [show n = t+(n-t) by omega, run_add, path] at hn
    exact ⟨n-t, hn⟩
  · rintro ⟨n,hn⟩
    refine ⟨t+n, ?_⟩
    rw [run_add, path]
    exact hn


theorem lane (n : Nat) (big : 6 ≤ n) (evenSum : n%2 = 0) :
    Halts (stage n) ↔ ∃ k, ¬ HasPair (n+2*k) := by
  constructor
  · rintro ⟨t,halt⟩
    induction t using Nat.strongRecOn generalizing n with
    | ind t ih =>
      rcases stageStep n big evenSum with ⟨_,s,pos,path⟩ | ⟨bad,_⟩
      · have le : s ≤ t := by
          by_cases h : s ≤ t
          · exact h
          rw [show s = t+(s-t) by omega, run_add, halt] at path
          contradiction
        rw [show t = s+(t-s) by omega, run_add, path] at halt
        obtain ⟨j,bad⟩ := ih (t-s) (by omega) (n+2) (by omega) (by omega) halt
        refine ⟨j+1,?_⟩
        rw [show n+2*(j+1) = n+2+2*j by omega]
        exact bad
      · exact ⟨0,bad⟩
  · rintro ⟨k,bad⟩
    induction k generalizing n with
    | zero =>
      rcases stageStep n big evenSum with good | no
      · exact False.elim (bad good.1)
      · exact no.2
    | succ k ih =>
      rcases stageStep n big evenSum with ⟨_,s,_,path⟩ | ⟨_,done⟩
      · apply (preserve path).mpr
        apply ih (n+2) (by omega) (by omega)
        rw [show n+2+2*k = n+2*(k+1) by omega]
        exact bad
      · exact done

theorem halts_iff : Halts seed ↔ ¬ Goldbach := by
  rw [preserve boot]
  change Halts (stage 6) ↔ _
  rw [lane 6 (by omega) (by omega)]
  constructor
  · rintro ⟨k,no⟩ good
    apply no
    rw [show 6+2*k=2*(k+1)+4 by omega]
    exact good (k+1)
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro k
    cases k with
    | zero =>
      have two : IsPrime 2 := ⟨by omega,fun _ _ _ => by omega⟩
      exact ⟨2,2,two,two,rfl⟩
    | succ k =>
      rw [show 2*(k+1)+4=6+2*k by omega]
      exact Classical.byContradiction (fun h => no ⟨k,h⟩)

theorem nonhalting_iff : (¬ Halts seed) ↔ Goldbach := by
  rw [halts_iff, Classical.not_not]

end GoldbachBounce.Blank

/- On a two-way infinite tape the state labels are exactly A through R.
   We independently list the 36 entries and verify every instruction. -/
namespace GoldbachBounce.Blank.Physical
open GoldbachBounce.IntegerTape (Action Machine perform move symbol left_cells right_cells)
abbrev Label := GoldbachBounce.State
def project : Blank.State → Label
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .E => .E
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

def rule : Label → Bool → Option Action
  | .A, false => some ⟨true, .right, .K⟩
  | .A, true => some ⟨true, .right, .A⟩
  | .B, false => some ⟨false, .left, .E⟩
  | .B, true => some ⟨false, .right, .B⟩
  | .C, false => some ⟨true, .left, .B⟩
  | .C, true => some ⟨false, .right, .C⟩
  | .D, false => some ⟨true, .right, .O⟩
  | .D, true => some ⟨true, .left, .O⟩
  | .E, false => some ⟨false, .left, .G⟩
  | .E, true => none
  | .F, false => some ⟨true, .left, .M⟩
  | .F, true => some ⟨false, .right, .F⟩
  | .G, false => some ⟨true, .left, .G⟩
  | .G, true => some ⟨false, .left, .H⟩
  | .H, false => some ⟨true, .left, .H⟩
  | .H, true => some ⟨true, .left, .I⟩
  | .I, false => some ⟨false, .right, .A⟩
  | .I, true => some ⟨true, .right, .L⟩
  | .J, false => some ⟨false, .right, .J⟩
  | .J, true => some ⟨true, .right, .R⟩
  | .K, false => some ⟨false, .right, .D⟩
  | .K, true => some ⟨true, .right, .N⟩
  | .L, false => some ⟨true, .right, .F⟩
  | .L, true => some ⟨false, .right, .L⟩
  | .M, false => some ⟨false, .left, .G⟩
  | .M, true => some ⟨true, .right, .B⟩
  | .N, false => some ⟨false, .right, .B⟩
  | .N, true => some ⟨false, .right, .N⟩
  | .O, false => some ⟨true, .left, .Q⟩
  | .O, true => some ⟨true, .right, .M⟩
  | .P, false => some ⟨false, .left, .J⟩
  | .P, true => some ⟨true, .left, .P⟩
  | .Q, false => some ⟨false, .left, .P⟩
  | .Q, true => some ⟨true, .left, .Q⟩
  | .R, false => some ⟨true, .left, .P⟩
  | .R, true => some ⟨true, .right, .C⟩

def step (m : Machine) : Option Machine :=
  (rule m.state (m.cell m.head)).map (perform m)
def run (m : Machine) : Nat → Option Machine
  | 0 => some m
  | t+1 => (step m).bind (fun d => run d t)
def seed : Machine := ⟨.A,0,fun _ => false⟩

def embed (h : Int) (c : Blank.Config) : Machine :=
  ⟨project c.state,h,fun i => symbol c.left c.right (i-h)⟩

def rest : Tape → Tape
  | [] => [false]
  | _::t => t

theorem padded (l r : Tape) (w : Bool) (z : Int) :
    symbol (leftRest l) (l.headD false :: w :: rest r) (z+1) =
      if z = 0 then w else symbol l r z := by
  rw [← left_cells l r w]
  generalize z+1 = x
  cases x with
  | negSucc n =>
    cases l with
    | cons => rfl
    | nil => match n with | 0 => rfl | 1 => rfl | _+2 => rfl
  | ofNat n =>
    cases r with
    | cons => rfl
    | nil =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | n+2 => cases n <;> rfl

theorem left (l r : Tape) (s t : Blank.State) (w : Bool) (h : Int) :
    perform (embed h ⟨s,l,r⟩) ⟨w,.left,project t⟩ =
      embed (h-1) ⟨t,leftRest l,l.headD false :: w :: rest r⟩ := by
  simp only [perform,embed,move,Machine.mk.injEq,true_and]
  funext i
  rw [show i-(h-1) = i-h+1 by omega,padded]
  simp only [Int.sub_eq_zero]
  rfl
theorem right (l r : Tape) (s t : Blank.State) (w : Bool) (h : Int) :
    perform (embed h ⟨s,l,r⟩) ⟨w,.right,project t⟩ =
      embed (h+1) ⟨t,w :: l,r.tail⟩ := by
  simp only [perform,embed,move,Machine.mk.injEq,true_and]
  funext i
  rw [show i-(h+1) = i-h-1 by omega,right_cells]
  simp only [Int.sub_eq_zero]
  rfl

theorem simulation (h : Int) (c : Blank.Config) :
    (∃ d j, Blank.step c = some d ∧ step (embed h c) = some (embed j d)) ∨
    (Blank.step c = none ∧ step (embed h c) = none) := by
  obtain ⟨s,l,r⟩ := c
  rw [step]
  have head : (embed h ⟨s,l,r⟩).cell (embed h ⟨s,l,r⟩).head = r.headD false := by
    change symbol l r (h-h) = _
    rw [Int.sub_self]
    rfl
  rw [head]
  unfold Blank.step
  dsimp only
  cases s <;> cases r.headD false
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .A .K true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .A .A true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .B .E false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .B .B false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .C .B true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .C .C false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .D .O true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .D .O true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .E .G false h)⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .F .M true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .F .F false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .G .G true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .G .H false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .H .H true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .H .I true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .I .A false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .I .L true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .J .J false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .J .R true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .K .D false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .K .N true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .L .F true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .L .L false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .M .G false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .M .B true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .N .B false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .N .N false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .O .Q true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .O .M true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .P .J false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .P .P true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .Q .P false h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .Q .Q true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (left l r .R .P true h)⟩
  · exact Or.inl ⟨_,_,rfl,congrArg some (right l r .R .C true h)⟩

theorem liftRun (t : Nat) (c : Blank.Config) (h : Int) :
    (∃ d j, Blank.run c t = some d ∧ run (embed h c) t = some (embed j d)) ∨
    (Blank.run c t = none ∧ run (embed h c) t = none) := by
  induction t generalizing c h with
  | zero => exact Or.inl ⟨_,_,rfl,rfl⟩
  | succ t ih =>
    rcases simulation h c with ⟨x,y,e,z⟩ | ⟨e,z⟩
    · rw [run,Blank.run,z,e]
      exact ih x y
    · rw [run,Blank.run,z,e]
      exact Or.inr ⟨rfl,rfl⟩

theorem blank : embed 0 Blank.seed = seed := by
  simp only [embed,Blank.seed,seed,Machine.mk.injEq]
  refine ⟨rfl,True.intro,?_⟩
  funext i
  rw [Int.sub_zero]
  cases i <;> simp [symbol]

theorem same_halt (t : Nat) : run seed t = none ↔ Blank.run Blank.seed t = none := by
  have e := liftRun t Blank.seed 0
  rw [blank] at e
  rcases e with ⟨d,j,c,p⟩ | ⟨c,p⟩ <;> simp [c,p]

def Halts := ∃ t, run seed t = none

theorem halts_iff : Halts ↔ ¬ Goldbach := by
  rw [← Blank.halts_iff]
  exact exists_congr same_halt

theorem nonhalting_iff : (¬ Halts) ↔ Goldbach := by
  rw [halts_iff, Classical.not_not]

-- Equivalent definition using only the unique stop entry.
def Stop (m : Machine) := m.state = .E ∧ m.cell m.head = true

theorem stop (m : Machine) : step m = none ↔ Stop m := by
  unfold Stop step
  cases m.state <;> cases m.cell m.head <;> simp [rule]

theorem run_add (c : Machine) (a b : Nat) :
    run c (a+b) = (run c a).bind (fun d => run d b) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add,run,run]
    cases step c with
    | none => rfl
    | some d => exact ih d

theorem stop_iff_halts : (∃ t m, run seed t = some m ∧ Stop m) ↔ Halts := by
  constructor
  · rintro ⟨t,m,ht,st⟩
    refine ⟨t+1,?_⟩
    rw [run_add,ht]
    change run m 1 = none
    rw [run,(stop m).mpr st]
    rfl
  · rintro ⟨t,ht⟩
    induction t with
    | zero => contradiction
    | succ t ih =>
      rw [run_add] at ht
      cases g : run seed t with
      | none => exact ih g
      | some m =>
        rw [g] at ht
        refine ⟨t,m,g,(stop m).mp ?_⟩
        change run m 1 = none at ht
        rw [run] at ht
        cases e : step m with
        | none => rfl
        | some d => rw [e] at ht; contradiction

theorem stop_iff : (∃ t m, run seed t = some m ∧ Stop m) ↔ ¬ Goldbach :=
  stop_iff_halts.trans halts_iff

end GoldbachBounce.Blank.Physical

/- The first missing sum is recoverable from the actual E1 stop configuration.
   Every stage also gives a lower bound on the range of a nonhalting run. -/
namespace GoldbachBounce.Blank

def terminal (n : Nat) : Config :=
  ⟨.E,[true,false,false,false],true::false::ones (n-1) [false]⟩

theorem finiteFailure (p q : Nat) (hp : 1 ≤ p) (ne : p ≠ 2) (hq : 3 ≤ q)
    (even : (p+q)%2 = 0) (bad : ¬ Available p q) :
    Goes (pair p q) (terminal (p+q)) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    by_cases last : p=1
    · subst p
      unfold terminal
      rw [show 1+q-1=q by omega]
      exact ⟨1,rfl⟩
    rcases testPair p q (by omega) hq with ⟨l,r,_⟩ | ⟨_,a,ha,n2,lt,_,path⟩
    · exact False.elim (bad ⟨p,q,l,r,rfl,by omega⟩)
    have b : ¬ Available a (p+q-a) := by
      rintro ⟨u,v,hu,hv,h,le⟩
      exact bad ⟨u,v,hu,hv,by omega,by omega⟩
    have next := ih a lt (p+q-a) ha n2 (by omega) (by omega) b
    rw [show a+(p+q-a)=p+q by omega] at next
    exact path.trans next

def Checked (k : Nat) := ∀ i : Nat, i < k → HasPair (6+2*i)
def First (n : Nat) :=
  4 ≤ n ∧ n%2 = 0 ∧ ¬ HasPair n ∧
  ∀ m : Nat, 4 ≤ m → m%2 = 0 → m < n → HasPair m

theorem two : IsPrime 2 := ⟨by omega,fun _ _ _ => by omega⟩
theorem four : HasPair 4 := ⟨2,2,two,two,rfl⟩

theorem reach (k : Nat) (good : Checked k) :
    Goes seed (stage (6+2*k)) := by
  induction k with
  | zero => exact ⟨58,boot⟩
  | succ k ih =>
    have path := ih (fun i lt => good i (by omega))
    rcases stageStep (6+2*k) (by omega) (by omega) with ⟨_,t,_,h⟩ | ⟨b,_⟩
    · rw [show 6+2*(k+1)=6+2*k+2 by omega]
      exact path.trans ⟨t,h⟩
    · exact False.elim (b (good k (by omega)))

theorem toTerminal (n : Nat) (h : First n) : Goes seed (terminal n) := by
  rcases h with ⟨ge,even,no,sm⟩
  have ne : n ≠ 4 := fun he => no (he ▸ four)
  let k := (n-6)/2
  have eq : n = 6+2*k := by unfold k; omega
  have a := reach k (by intro i lt; exact sm _ (by omega) (by omega) (by omega))
  rw [← eq] at a
  have b : ¬ Available (n-3) 3 := by
    rintro ⟨p,q,l,r,e,_⟩
    exact no ⟨p,q,l,r,by omega⟩
  have g := finiteFailure (n-3) 3 (by omega) (by omega) (by omega) (by omega) b
  rw [show n-3+3=n by omega] at g
  exact a.trans g

-- Finite strong induction yields the first failed stage from a concrete
-- counterexample. Each earlier stage supplies a solution or a failure.
theorem checked_or_first (k : Nat) : Checked k ∨ ∃ n, First n := by
  induction k with
  | zero => exact Or.inl fun _ lt => False.elim (Nat.not_lt_zero _ lt)
  | succ k ih =>
    rcases ih with good | bad
    · rcases stageStep (6+2*k) (by omega) (by omega) with ⟨pair,path⟩ | ⟨fail,path⟩
      · clear path
        refine Or.inl ?_
        intro i h
        by_cases eq : i=k
        · rwa [eq]
        exact good i (by omega)
      · clear path
        refine Or.inr ⟨6+2*k,by omega,by omega,fail,?_⟩
        intro m ge ev lt
        by_cases eq : m=4
        · subst m; exact four
        have h := good ((m-6)/2) (by omega)
        rwa [show 6+2*((m-6)/2)=m by omega] at h
    · exact Or.inr bad

theorem firstOfHalt (halt : Halts seed) : ∃ n, First n := by
  have e := (preserve boot).mp halt
  obtain ⟨k,bad⟩ := (lane 6 (by decide) (by decide)).mp e
  rcases checked_or_first (k+1) with checked | first
  · exact (bad (checked k (by omega))).elim
  · exact first

namespace Physical
open GoldbachBounce.IntegerTape (Machine symbol read)

-- Use a direct test of the support, with no reference to a simulator's padding.
def Reports (n : Nat) (m : Machine) :=
  Stop m ∧ 6 ≤ n ∧
  ∀ z : Int, m.cell (m.head+z) = true ↔ z = -1 ∨ z = 0 ∨ (2 ≤ z ∧ z ≤ n)

theorem atOnes (n i : Nat) :
    read (ones n [false]) i = true ↔ i < n := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [ones,IntegerTape.read]
    | succ i =>
      change read [] i = true ↔ _
      simp
  | succ n ih =>
    rw [one]
    cases i with
    | zero => simp [IntegerTape.read]
    | succ i => exact (ih i).trans Nat.succ_lt_succ_iff.symm

theorem reads (h : Int) (n : Nat) (ge : 6 ≤ n) : Reports n (embed h (terminal n)) := by
  refine ⟨⟨rfl,?_⟩,ge,?_⟩
  · change symbol _ _ (h-h) = true
    rw [Int.sub_self]
    rfl
  · intro z
    change symbol _ _ (h+z-h) = true ↔ _
    rw [show h+z-h=z by omega]
    match z with
    | .negSucc 0 => simp [symbol,IntegerTape.read,terminal]
    | .negSucc 1 => simp [symbol,IntegerTape.read,terminal]
    | .negSucc 2 => simp [symbol,IntegerTape.read,terminal]
    | .negSucc 3 => simp [symbol,IntegerTape.read,terminal]
    | .negSucc (i+4) =>
      change read [] i = true ↔ _
      rw [GoldbachBounce.IntegerTape.read_nil]
      simp only [Bool.false_eq_true]
      apply iff_of_false id
      intro hz
      rcases hz with h|h|⟨h,_⟩
      · cases h
      · contradiction
      · have hh := Int.negSucc_lt_zero (i+4)
        exact (Int.not_lt_of_ge (Int.le_trans (show (0:Int) ≤ 2 by decide) h)) hh
    | .ofNat 0 => simp [symbol,IntegerTape.read,terminal]
    | .ofNat 1 => simp [symbol,IntegerTape.read,terminal]
    | .ofNat (i+2) =>
      change read (ones (n-1) [false]) i = true ↔ _
      rw [atOnes]
      change i < n-1 ↔ ((i+2 : Nat) : Int) = -1 ∨ ((i+2 : Nat) : Int) = 0 ∨ (2 ≤ ((i+2 : Nat) : Int) ∧ ((i+2 : Nat) : Int) ≤ n)
      exact ⟨fun h => .inr (.inr ⟨by omega,by omega⟩),
        fun h => by rcases h with h|h|⟨_,h⟩ <;> omega⟩

theorem reachReport (n : Nat) (h : First n) :
    ∃ t m, run seed t = some m ∧ Reports n m := by
  obtain ⟨t,e⟩ := toTerminal n h
  have a := liftRun t Blank.seed 0
  rw [blank] at a
  rcases a with ⟨d,j,eq,path⟩ | ⟨eq,_⟩
  · rw [e] at eq
    cases Option.some.inj eq
    have ne : n ≠ 4 := fun he => h.2.2.1 (he ▸ four)
    exact ⟨t,_,path,reads j n (by have := h.1; have := h.2.1; omega)⟩
  · rw [e] at eq; contradiction

theorem last {m m' : Machine} {t u : Nat}
    (h : run seed t = some m) (k : run seed u = some m') (s : Stop m) : u ≤ t := by
  by_cases le : u ≤ t
  · exact le
  rw [show u=t+(u-t-1+1) by omega,run_add,h] at k
  change run m (u-t-1+1) = some m' at k
  rw [run,(stop m).mpr s] at k
  contradiction

theorem reports_iff (n : Nat) :
    (∃ t m, run seed t = some m ∧ Reports n m) ↔ First n := by
  refine ⟨?_,reachReport n⟩
  rintro ⟨t,m,h,r⟩
  have halted := stop_iff_halts.mp ⟨t,m,h,r.1⟩
  obtain ⟨k,f⟩ := firstOfHalt ((exists_congr same_halt).mp halted)
  obtain ⟨u,x,g,e⟩ := reachReport k f
  have a := last h g r.1
  have b := last g h e.1
  rw [show u=t by omega,h] at g
  cases Option.some.inj g
  have ne : n = k := by
    have h₁ := r.2.2 n
    have h₂ := e.2.2 n
    have h₃ := r.2.2 k
    have h₄ := e.2.2 k
    have a₁ := r.2.1
    have a₂ := e.2.1
    have b₁ := h₂.mp (h₁.mpr (Or.inr (Or.inr ⟨by omega,by omega⟩)))
    have b₂ := h₃.mp (h₄.mpr (Or.inr (Or.inr ⟨by omega,by omega⟩)))
    omega
  exact ne.symm ▸ f

theorem cannot_stop_on_zero (m : Machine) (z : m.cell m.head = false) :
    step m ≠ none := by
  intro h
  have h₁ := ((stop m).mp h).2
  rw [z] at h₁
  contradiction

end Physical
end GoldbachBounce.Blank

/-! Direct statements for auditors. The start configuration, alphabet,
halt event and quantification over even natural numbers are explicit. -/
namespace Goldbach18
open GoldbachBounce
open GoldbachBounce.IntegerTape (Machine)
open GoldbachBounce.Blank.Physical (rule run)

def initial : Machine := ⟨.A, 0, fun _ => false⟩

def StopsAt (t : Nat) : Prop :=
  ∃ m, run initial t = some m ∧ m.state = .E ∧ m.cell m.head = true

def Halts : Prop := ∃ t, StopsAt t

def labels : List State := [.A,.B,.C,.D,.E,.F,.G,.H,.I,.J,.K,.L,.M,.N,.O,.P,.Q,.R]

theorem state_count : labels.length = 18 ∧ labels.Nodup ∧ ∀ s : State, s ∈ labels := by
  refine ⟨rfl,by decide +kernel,?_⟩
  intro s
  cases s <;> decide +kernel

theorem sole_halt (s : State) (b : Bool) : rule s b = none ↔ s = .E ∧ b = true := by
  cases s <;> cases b <;> simp [rule]

-- This implication avoids extracting a witness from the negation of
-- a universal claim. Use finite progress through stages in both directions.
theorem halt_event : Halts ↔ Blank.Halts Blank.seed := by
  change (∃ t m, run Blank.Physical.seed t = some m ∧ Blank.Physical.Stop m) ↔ _
  rw [Blank.Physical.stop_iff_halts]
  exact exists_congr Blank.Physical.same_halt

open GoldbachBounce.Blank (four)

theorem halts_iff_counterexample :
    Halts ↔ ∃ n : Nat, 4 ≤ n ∧ n % 2 = 0 ∧
      ¬ ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p+q = n := by
  rw [halt_event,Blank.preserve Blank.boot]
  change Blank.Halts (Blank.stage 6) ↔ _
  rw [Blank.lane 6 (by decide) (by decide)]
  constructor
  · rintro ⟨k,bad⟩
    exact ⟨6+2*k,by omega,by omega,bad⟩
  · rintro ⟨n,ge,ev,bad⟩
    by_cases eq : n=4
    · subst n
      exact (bad four).elim
    refine ⟨(n-6)/2,?_⟩
    rw [show 6+2*((n-6)/2)=n by omega]
    exact bad

theorem strong_goldbach_iff :
    (∀ n : Nat, 4 ≤ n → n % 2 = 0 →
      ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p+q = n) ↔ ¬ Halts := by
  rw [halts_iff_counterexample]
  constructor
  · rintro good ⟨n,ge,ev,bad⟩
    exact bad (good n ge ev)
  · intro no n ge ev
    by_cases eq : n=4
    · subst n
      exact four
    rcases Blank.stageStep n (by omega) ev with good | failure
    · exact good.1
    · exact (no ⟨n,ge,ev,failure.1⟩).elim

theorem initial_position :
    (run initial 58).map (fun m => (m.state,m.head)) = some (.B,4) := by
  decide +kernel

theorem initial_checkpoint : run initial 58 = some (Blank.Physical.embed 4 (Blank.pair 3 3)) := by
  have reach := Blank.Physical.liftRun 58 Blank.seed 0
  rw [Blank.Physical.blank,Blank.boot] at reach
  rcases reach with ⟨d,j,e,path⟩ | ⟨e,_⟩
  · cases Option.some.inj e
    have h := initial_position
    change run initial 58 = some _ at path
    rw [path] at h
    have a : j = 4 := congrArg Prod.snd (Option.some.inj h)
    rwa [a] at path
  · contradiction

-- Check use of every defined entry on the real blank run.
def keys (c : Blank.Config) : Nat → List (State × Bool)
  | 0 => []
  | t+1 => (Blank.Physical.project c.state, c.right.headD false) ::
      ((Blank.step c).map (fun d => keys d t)).getD []

theorem key_seen (c : Blank.Config) (n : Nat) (s : State) (b : Bool)
    (mem : (s,b) ∈ keys c n) :
    ∃ t < n, ∃ d, Blank.run c t = some d ∧
      Blank.Physical.project d.state = s ∧ d.right.headD false = b := by
  induction n generalizing c with
  | zero => simp [keys] at mem
  | succ n ih =>
    rw [keys,List.mem_cons] at mem
    rcases mem with eq | tail
    · exact ⟨0,by omega,c,rfl,(Prod.mk.inj eq).1.symm,(Prod.mk.inj eq).2.symm⟩
    cases e : Blank.step c with
    | none => simp [e] at tail
    | some u =>
      rw [e] at tail
      obtain ⟨t,lt,d,path,hit⟩ := ih u tail
      exact ⟨t+1,by omega,d,by rw [Blank.run,e]; exact path,hit⟩

set_option maxRecDepth 16384 in
private theorem coverage (s : State) (b : Bool) (defined : rule s b ≠ none) :
    (s,b) ∈ keys Blank.seed 1025 := by
  cases s <;> cases b <;> first | exact (defined rfl).elim | decide +kernel

set_option maxRecDepth 16384 in
theorem last_new : (.D,true) ∉ keys Blank.seed 1024 := by decide +kernel

theorem all_used (s : State) (b : Bool) (defined : rule s b ≠ none) :
    ∃ t < 1025, ∃ m, run initial t = some m ∧ m.state = s ∧ m.cell m.head = b := by
  obtain ⟨t,lt,d,path,st,bit⟩ := key_seen _ _ _ _ (coverage s b defined)
  have reach := Blank.Physical.liftRun t Blank.seed 0
  rw [Blank.Physical.blank,path] at reach
  rcases reach with ⟨x,j,e,p⟩ | ⟨e,_⟩
  · cases Option.some.inj e
    refine ⟨t,lt,_,p,st,?_⟩
    change IntegerTape.symbol d.left d.right (j-j) = b
    rw [Int.sub_self]
    exact bit
  · contradiction

-- A separate diagnostic on the odd input 8+3. No such input is
-- supplied on the blank run. The halt configuration exists at 942.
set_option maxRecDepth 16384 in
theorem diagnostic :
    Blank.run (Blank.pair 8 3) 941 = some (Blank.pair 1 10) ∧
    (∃ m, run (Blank.Physical.embed 9 (Blank.pair 8 3)) 942 = some m ∧
      m.state = .E ∧ m.cell m.head = true) := by
  have h : Blank.run (Blank.pair 8 3) 941 = some (Blank.pair 1 10) := by decide +kernel
  have r := Blank.Physical.liftRun 942 (Blank.pair 8 3) 9
  have e : Blank.run (Blank.pair 8 3) 942 =
      some ⟨.E,[true,false,false,false],true::false::ones 10 [false]⟩ := by
    rw [show 942 = 941+1 by rfl,Blank.run_add,h]
    rfl
  rw [e] at r
  rcases r with ⟨d,j,z,p⟩ | ⟨z,_⟩
  · cases Option.some.inj z
    refine ⟨h,_,p,rfl,?_⟩
    change IntegerTape.symbol _ _ (j-j) = true
    rw [Int.sub_self]
    rfl
  · contradiction

open GoldbachBounce.Blank.Physical (Reports)

-- Every actual stop carries a certificate of the least missing even sum.
-- Use uniqueness of the last existing configuration rather than guessing a bound.
theorem each_halt_reports {m : Machine} {t : Nat}
    (reached : run initial t = some m) (halt : m.state = .E ∧ m.cell m.head = true) :
    ∃ n, Blank.First n ∧ Reports n m := by
  have event : Halts := ⟨t,m,reached,halt⟩
  obtain ⟨n,f⟩ := Blank.firstOfHalt (halt_event.mp event)
  obtain ⟨u,v,path,out⟩ := Blank.Physical.reachReport n f
  have a := Blank.Physical.last reached path halt
  have b := Blank.Physical.last path reached out.1
  change run initial u = some v at path
  rw [show u = t by omega,reached] at path
  cases Option.some.inj path
  exact ⟨n,f,out⟩

-- A permutation of the state names cannot produce a halt on symbol 0.
theorem no_zero_stop (s : State) : rule s false ≠ none := by
  intro h
  exact Bool.false_ne_true ((sole_halt s false).mp h).2

#print axioms each_halt_reports
#print axioms no_zero_stop
#print axioms diagnostic
#print axioms all_used
#print axioms last_new
#print axioms state_count
#print axioms sole_halt
#print axioms initial_checkpoint
#print axioms Blank.boot
#print axioms Blank.testPair
#print axioms Blank.stageStep
#print axioms Blank.Physical.simulation
#print axioms Blank.Physical.same_halt
#print axioms Blank.Physical.cannot_stop_on_zero
#print axioms Blank.Physical.reports_iff
#print axioms Blank.Physical.stop_iff
#print axioms halts_iff_counterexample
#print axioms strong_goldbach_iff
end Goldbach18

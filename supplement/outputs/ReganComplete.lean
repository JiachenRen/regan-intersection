import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find

/-! The cofinality theorem for collapsing oracles.

Standalone Lean 4.12.0 with mathlib. The instruction semantics are in raw,
body and levels. All the main conclusions are gathered in paper below.
A program may have a clock as small as one. The caller is always charged
for queries through the outer cut, even if a subprogram reuses a word.
The last section checks a separate path bound by oracle decision trees.
See the accompanying manuscript for the encoding conventions.
-/
namespace Cofinal
set_option autoImplicit false
set_option maxHeartbeats 1600000
inductive W where
  | u (n : Nat)
  | p (l r : W)
deriving DecidableEq
open W
def sz : W → Nat
  | u n => n+2
  | p x y => sz x + sz y
theorem two (x : W) : 2 ≤ sz x := by
  induction x <;> simp only [sz] <;> omega
def num : W → Nat | u n => n | _ => 0
def l : W → W | p a _ => a | _ => u 0
def r : W → W | p _ b => b | _ => u 0
theorem small (x : W) : sz (l x) ≤ sz x ∧ sz (r x) ≤ sz x ∧ num x + 2 ≤ sz x := by
  cases x with
  | u n => simp [l,r,num,sz]
  | p a b => have := two a; simp [l,r,num,sz]; omega

def enc : W → Nat
  | u n => 2*n
  | p x y => 2*Nat.pair (enc x) (enc y)+1
def readW : Nat → Nat → W
  | 0, _ => u 0
  | k+1, j =>
    if j%2 = 0 then u (j/2)
    else p (readW k (Nat.unpair (j/2)).1) (readW k (Nat.unpair (j/2)).2)
def word (i : Nat) := readW (i+1) i
theorem decode (x : W) : word (enc x) = x := by
  suffices ∀ k, enc x < k → readW k (enc x) = x from this _ (Nat.lt_succ_self _)
  induction x with
  | u n =>
    intro k h
    cases k with
    | zero => omega
    | succ k => simp only [readW,enc,show 2*n%2 = 0 by omega,if_true,show 2*n/2=n by omega]
  | p x y hx hy =>
    intro k h
    cases k with
    | zero => omega
    | succ k =>
      have a := Nat.left_le_pair (enc x) (enc y)
      have b := Nat.right_le_pair (enc x) (enc y)
      simp only [enc] at h
      generalize he : Nat.pair (enc x) (enc y) = j at a b h
      rw [enc, he, readW, if_neg (by omega), show (2*j+1)/2=j by omega, ← he,Nat.unpair_pair]
      exact congrArg₂ p (hx k (by omega)) (hy k (by omega))

abbrev Lang := W → Bool
abbrev Class := Lang → Prop
def nilO : Lang := fun _ => false
def cut (n : Nat) (A : Lang) : Lang := fun y => if sz y ≤ n then A y else false

-- A unary scale gives polynomial time. For a pair, multiply a log power
-- by the clock index. The argument can itself be raised to that index.
def root (q m : Nat) := Nat.find (show ∃ k, m ≤ k^(q+1) from
  ⟨m,Nat.le_self_pow (by omega) _⟩)
theorem root_ge (q m : Nat) : m ≤ root q m ^ (q+1) := by
  unfold root
  exact Nat.find_spec (p := fun k => m ≤ k^(q+1)) _
def factor (s : W) (n : Nat) := match s with
  | p (u a) (u b) => 2 ^ root b ((Nat.log 2 n + 1)^a)
  | _ => 1
def cost (s : W) (k n : Nat) := n^k * factor s (n^k)^k
abbrev poly := u 0
@[simp] theorem pcost (k n : Nat) : cost poly k n = n^k := by simp [cost,poly,factor]


theorem factor_pos (s : W) (n : Nat) : 0 < factor s n := by
  unfold factor; split
  · exact Nat.pow_pos (by decide)
  · decide
theorem factor_mono (s : W) {n m : Nat} (le : n ≤ m) : factor s n ≤ factor s m := by
  unfold factor; split
  · apply Nat.pow_le_pow_right (by decide)
    unfold root
    apply Nat.find_min'
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right le)) _) (root_ge _ _)
  · exact Nat.le_refl _
theorem cmono (s : W) (k : Nat) {n m : Nat} (le : n ≤ m) : cost s k n ≤ cost s k m := by
  have h := Nat.pow_le_pow_left le k
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (factor_mono s h) k)
theorem major (s : W) (k n : Nat) : n^k ≤ cost s k n :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (factor_pos s _))
abbrev VM := Nat → Bool → W → Lang → Lang
-- Explicitly clocked nondeterminism. A program is a finite table. The three
-- registers are read as a stack pair (left, right) and a program counter.
def fetch : Nat → W → W
  | 0, t => l t
  | j+1, t => fetch j (r t)
def raw (nd : Bool) (e : W) (A : Lang) : Nat → Nat → W → W → Bool
  | 0, _, _, _ => false
  | t+1, pc, a, b =>
    let op := fetch pc e
    let j := num (l (r op))
    let k := num (r (r op))
    let next := raw nd e A t
    match num (l op) with
    | 0 => false
    | 1 => true
    | 2 => next j b a
    | 3 => next j (p (u k) a) b
    | 4 => next j (r a) (p (l a) b)
    | 5 => next j (l a) (p (r a) b)
    | 6 => next j (p (l b) a) (r b)
    | 7 => next (if l a = u 0 then j else k) a b
    | 8 => next (if A a then j else k) a b
    | 9 => next j a b || (nd && next k a b)
    | 10 => next (if a = u 0 then j else k) a b
    | 11 => next j (u (num a - 1)) b
    | 12 => next j (u (num a + 1)) b
    | 13 => next j (p a (l b)) (r b)
    | 14 => next j (r a) b
    | _ => next (if a = p (l a) (r a) then j else k) a b

def pkt (e x : W) (t : Nat) := p (p e x) (u t)
def pad (a : Nat) (z : W) := p z (u ((num (r z)+2)^a))
def time (z : W) := num (r z)
def valid (a : Nat) (w : W) := w = pad a (l w) ∧ time (l w) < sz w
instance (a : Nat) (w : W) : Decidable (valid a w) := by unfold valid; infer_instance
def K0 (V : VM) (A : Lang) (z : W) :=
  V (time z) true (l (l z)) A (r (l z))
def jump (V : VM) (a : Nat) (A : Lang) (w : W) :=
  if a = 0 then K0 V A w else if valid a w then K0 V A (l w) else false
def nest (V : VM) (a : Nat) : Nat → Lang
  | 0 => nilO
  | d+1 => jump V a (nest V a d)
def col (V : VM) (a : Nat) (w : W) := nest V a (sz w) w
-- A descriptor gives a clock scale, exponent, program, padding, and depth.
-- The second form runs an arbitrary unrelativized recognizer on the index,
-- argument and guessed answer. The last argument is its clock.
def entry (d : W) (i : Nat) := if l d = u 0 then p (p poly (p (u 0) (l (word i)))) (r (word i)) else p (r d) (word i)
def mode (d : W) := l d = u 1
instance (d : W) : Decidable (mode d) := by unfold mode; infer_instance
def task (d : W) (i : Nat) (x : W) (j : Nat) :=
  let w := entry d i
  if mode d then j else cost (l (l w)) (num (l (r w))) (sz x)
def rank (d : W) (i : Nat) (x : W) :=
  let o := r (l (entry d i))
  if num (l o) = 0 then num (r o) else task d i x 0
def report (V : VM) (d : W) (i : Nat) (x : W) (j : Nat) (v : Bool) :=
  let w := entry d i
  if mode d then V j false (r d) nilO (p (u i) (p x (u v.toNat)))
  else decide (V (task d i x j) false (r (r w))
    (nest V (num (l (r (l w)))) (rank d i x)) x = v)


-- Exhaustive evaluations use no outside oracle. Bound all sizes and clocks
-- first. The search is deliberately very slow as a function of witness size.
def mass (d : W) (i : Nat) (x : W) (j : Nat) :=
  sz d + i + sz (entry d i) + sz x + j + task d i x j + rank d i x
def toll (m : Nat) := m + 2^(2^(m+2))
def found (V : VM) (d : W) (i b n : Nat) : Prop :=
  ∃ h ≤ n, ∃ j ≤ n, let x := word h
    b ≤ sz x ∧ sz x ≤ n ∧ toll (mass d i x j) ≤ n ∧
    report V d i x j (!(col V (i+2) x)) = true
instance (V : VM) (d : W) (i b n : Nat) : Decidable (found V d i b n) := by
  unfold found
  infer_instance
def stage (V : VM) (d : W) : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let a := stage V d n
    if found V d a.1 a.2 n then (a.1+1,n+1) else a

-- A finite literal table for exceptions.
def lookup (x : W) : W → Bool
  | u _ => false
  | p y t => decide (x = y) || lookup x t

def child (e : W) (a : Nat) (x : W) := pkt e (p (p e (u a)) x) (sz x ^ 4)
def reply (V : VM) (S : W) (k : Nat) (A : Lang) (e : W) (a : Nat) (x : W) :=
  if a ≤ sz x ∧ sz e ≤ a then
    V (sz (child e a x)^k) false S A (child e a x)
  else false
def wrap (S : W) (k : Nat) := p (u 7) (p S (u k))
def interval (t k : Nat) := (t+2)^(8*(k+1))
def outer (V : VM) (g : Nat) (A : Lang) (S : W) (k a : Nat) (x : W) :=
  let e := wrap S k
  if sz (child e a x)^k < g ∧ sz (child e a x) < g then
    reply V S k A e a x
  else false
def joinRun (V : VM) (g : Nat) (nd : Bool) (A : Lang) (x e : W) (i : Nat)
    (z : W) (s : W) (j : Nat) :=
  let t := sz x ^ i
  let b := cost s j t
  if (t+1)*(b+1) < g then V t nd e (fun y => V (cost s j (sz y)) false z A y) x
  else false
def body (V : VM) (g : Nat) (nd : Bool) (c : W) (A : Lang) (x : W) :=
  match c with
  | p (u 1) _ => A x
  | p (u 2) (p e (u i)) =>
      if sz x ^ i < g then V (sz x ^ i) false e A x else false
  | p (u 3) (p (p e (u i)) (p z (p s (u j)))) => joinRun V g nd A x e i z s j
  | p (u 4) _ => if nd && decide (time x < g) then K0 V A x else false
  | p (u 5) (p (p e (u i)) (p z (u j))) =>
      let q := pkt e x (sz x ^ i)
      if sz q < g ∧ sz q ^ j < g then V (sz q ^ j) false z A q else false
  | p (u 6) (u a) => A (pad a x)
  | p (u 7) (p S (u k)) =>
      let e := l (l x)
      let a := num (r (l x))
      let w := r x
      let t := time (l w)
      if nd ∧ valid a w ∧ (t+1)*(interval t k+1) < g then
        K0 V (reply V S k A e a) (l w)
      else false
  | p (u 8) (p (p S (u k)) d) =>
      match d with
      | u a => outer V g A S k a x
      | p (u 0) (u a) =>
          if a ≤ num (l x) then outer V g A S k (num (l x)) (r x) else false
      | p _ h =>
          if sz x < g then outer V g A S k ((stage V h (sz x)).1+2) x else false
  | p (u 9) (p (p e (p s (u j))) (p (u b) t)) =>
      if sz x < b then lookup x t else
        if cost s j (sz x) < g then V (cost s j (sz x)) nd e A x else false
  | p (u 10) (p z (u j)) =>
      if sz x ^ j < g then V (sz x ^ j) nd z nilO x else false
  | _ => raw nd c A g 0 x (u 0)
def levels : Nat → VM
  | 0 => fun _ _ _ _ _ => false
  | n+1 => fun g nd c A x =>
      if g = n then body (levels n) n nd c (cut n A) x
      else levels n g nd c A x
def run : VM := fun g nd c A x => body (levels g) g nd c (cut g A) x
theorem lower {t g : Nat} (h : t < g) : levels g t = run t := by
  induction g with
  | zero => omega
  | succ g ih =>
    funext nd c A x
    by_cases e : t = g
    · subst t; simp only [levels, if_pos rfl]; rfl
    simp only [levels, if_neg e, ih (by omega)]
def K := K0 run
def F := col run
def J := nest run 0
def Time (s : W) (A : Lang) (nd : Bool) : Class :=
  fun L => ∃ e k, ∀ x, run (cost s k (sz x)) nd e A x = L x
def P (A : Lang) := Time poly A false
def NP (A : Lang) := Time poly A true
def Coll (A : Lang) := P A = NP A
def H : Class := fun L => ∀ A, Coll A → P A L
def PH : Class := fun L => ∃ i, P (J i) L
def FinitePH := ∃ i, PH = P (J i)
def Lists (d : W) (E : Nat → Lang) := ∀ i x v, (∃ j, report run d i x j v = true) ↔ E i x = v
def Listed (C : Class) := ∃ d E, Lists d E ∧ ∀ L, C L ↔ ∃ i, E i = L
def Rec (A : Lang) := ∃ d i E, Lists d E ∧ E i = A
def Complete (C : Class) := ∃ B, C B ∧ ∀ L, C L → P B L
def Least := ∃ A, Coll A ∧ H A
def Stable := ∃ a, ∀ b ≥ a, P (F (b+2)) = P (F (a+2))


theorem ptime (A : Lang) (d : Bool) (L : Lang) :
    Time poly A d L ↔ ∃ e k, ∀ x, run (sz x ^ k) d e A x = L x := by simp [Time]
theorem local_run {t : Nat} {A B : Lang} (nd : Bool) (c x : W)
    (h : ∀ y, sz y ≤ t → A y = B y) :
    run t nd c A x = run t nd c B x := by
  have e : cut t A = cut t B := by
    funext y; unfold cut; split
    · exact h _ (by assumption)
    · rfl
  unfold run; rw [e]
theorem trim {g t : Nat} (lt : t < g) (d : Bool) (e : W) (A : Lang) (x : W) :
    levels g t d e (cut g A) x = run t d e A x := by
  rw [lower lt]
  exact local_run _ _ _ fun _ h => if_pos (by omega)

theorem nextPow {n : Nat} (h : 2 ≤ n) (k : Nat) : n^k < n^(k+1) := by
  rw [Nat.pow_succ]
  have a : 0 < n^k := Nat.pow_pos (by omega)
  have b := Nat.mul_le_mul_left (n^k) h
  omega
theorem nextCost (s : W) (k n : Nat) (h : 2 ≤ n) : cost s k n < cost s (k+1) n := by
  unfold cost
  have t := nextPow h k
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right t (Nat.pow_pos (factor_pos _ _)))
    (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left (factor_mono s t.le) _)
      (Nat.pow_le_pow_right (factor_pos _ _) (Nat.le_succ _))))
theorem firstPow {n : Nat} (h : 2 ≤ n) (k : Nat) : n^k+1 ≤ n^(k+1) := nextPow h k
theorem grow {n a b : Nat} (h : 2 ≤ n) (g : a ≤ b) : n^a ≤ n^b :=
  Nat.pow_le_pow_right (by omega) g
theorem prodgt (a b : Nat) : a < (a+1)*(b+1) ∧ b < (a+1)*(b+1) :=
  ⟨Nat.le_mul_of_pos_right _ (by omega),Nat.le_mul_of_pos_left _ (by omega)⟩
theorem joinCost (s : W) (i j n : Nat) (hn : 2 ≤ n) :
    (n^i+1)*(cost s j (n^i)+1) < cost s (i+2+i*j+j+1) n := by
  refine Nat.lt_of_le_of_lt ?_ (nextCost _ _ _ hn)
  have h : 0 < cost s j (n^i) := Nat.lt_of_lt_of_le
    (Nat.pow_pos (Nat.pow_pos (by omega))) (major _ _ _)
  have b : cost s j (n^i)+1 ≤ n * cost s j (n^i) := by
    have hh := Nat.mul_le_mul_right (cost s j (n^i)) hn
    omega
  apply Nat.le_trans (Nat.mul_le_mul (firstPow hn i) b)
  rw [← Nat.mul_assoc,← Nat.pow_succ]
  unfold cost
  rw [← Nat.pow_mul,← Nat.mul_assoc,← Nat.pow_add]
  exact Nat.mul_le_mul (grow hn (by omega)) (Nat.le_trans
    (Nat.pow_le_pow_left (factor_mono s (grow hn (show i*j ≤ i+2+i*j+j by omega))) _)
    (Nat.pow_le_pow_right (factor_pos _ _) (by omega)))

theorem inline {A B L : Lang} {s : W} {nd : Bool} (h : Time s A false B)
    (f : Time poly B nd L) : Time s A nd L := by
  obtain ⟨z,j,hz⟩ := h
  obtain ⟨e,i,he⟩ := (ptime _ _ _).mp f
  refine ⟨p (u 3) (p (p e (u i)) (p z (p s (u j)))),i+2+i*j+j+1,fun x => ?_⟩
  have b := joinCost s i j _ (two x)
  obtain ⟨f1,f2⟩ := prodgt (sz x ^ i) (cost s j (sz x ^ i))
  rw [← he]
  conv => lhs; unfold run; simp only [body,joinRun,if_pos b]
  rw [lower (Nat.lt_trans f1 b)]
  apply local_run
  intro y hy
  have hy' := Nat.lt_of_le_of_lt (cmono s j hy) (Nat.lt_trans f2 b)
  exact (trim hy' _ _ _ _).trans (hz y)

theorem trans {A B L : Lang} (h : P A B) (f : P B L) : P A L := inline h f
theorem reflP (A : Lang) : P A A := by
  apply (ptime ..).mpr
  exact ⟨p (u 1) (u 0),1,fun x => by simp [run,body,cut]⟩
theorem det {A L : Lang} (h : P A L) : NP A L := by
  obtain ⟨e,i,he⟩ := (ptime ..).mp h
  apply (ptime ..).mpr
  refine ⟨p (u 2) (p e (u i)),i+1,fun x => ?_⟩
  have h := nextPow (two x) i
  unfold run; simp only [body,if_pos h]; rw [trim h,he]
theorem universal (A : Lang) : NP A (K A) := by
  apply (ptime ..).mpr
  refine ⟨p (u 4) (u 0),1,fun x => ?_⟩
  have h : time x < sz x := by unfold time; have := small x; have := small (r x); omega
  simp only [Nat.pow_one,run,body,decide_eq_true h,Bool.and_self,if_true,K,K0,trim h]
theorem pktSize (e : W) : ∃ m, ∀ x : W, ∀ i : Nat, sz (pkt e x (sz x^i)) ≤ sz x^(m+i) := by
  have big (a n : Nat) (hn : 2 ≤ n) : a < n^a := by
    induction a with
    | zero => simp
    | succ a ih => exact Nat.lt_of_le_of_lt ih (nextPow hn a)
  refine ⟨sz e + 4,fun x i => ?_⟩
  have hn := two x
  have h1 := big (sz e) _ hn
  have h2 := Nat.le_trans (Nat.le_self_pow (show 1 ≠ 0 by decide) (sz x))
    (grow hn (show 1 ≤ sz e + i by have := two e; omega))
  have h3 := grow hn (show sz e ≤ sz e+i by omega)
  have h4 := grow hn (show i ≤ sz e+i by omega)
  have h5 := Nat.mul_le_mul_left (sz x^(sz e+i)) (Nat.pow_le_pow_left hn 4)
  rw [← Nat.pow_add,show sz e+i+4=sz e+4+i by omega] at h5
  simp only [pkt,sz]
  omega
theorem completeK {A L : Lang} (h : P A (K A)) (f : NP A L) : P A L := by
  obtain ⟨z,j,hz⟩ := (ptime ..).mp h
  obtain ⟨e,i,he⟩ := (ptime ..).mp f
  obtain ⟨m,hm⟩ := pktSize e
  apply (ptime ..).mpr
  refine ⟨p (u 5) (p (p e (u i)) (p z (u j))),(m+i)*(j+1)+1,fun x => ?_⟩
  have a := Nat.pow_le_pow_left (hm x i) j
  rw [← Nat.pow_mul] at a
  have b := nextPow (two x) ((m+i)*(j+1))
  rw [Nat.mul_succ] at b
  have h₁ := Nat.lt_of_le_of_lt ((hm x i).trans (grow (two x) (Nat.le_add_left _ _))) b
  have h₂ := Nat.lt_of_le_of_lt (a.trans (grow (two x) (Nat.le_add_right _ _))) b
  rw [Nat.mul_succ]
  unfold run; simp only [body,if_pos (And.intro h₁ h₂)]; rw [trim h₂,hz]
  exact he x

theorem collapse (A : Lang) : Coll A ↔ P A (K A) := by
  constructor
  · intro h; rw [show P A = NP A from h]; exact universal _
  · exact fun h => funext fun L => propext ⟨det,completeK h⟩

/-! The padded fixed point and code-passing simulation -/

theorem nesting (a : Nat) (ha : 1 ≤ a) (x : W) (d : Nat) (hd : sz x ≤ d) :
    nest run a d x = jump run a (F a) x := by
  induction d using Nat.strongRecOn generalizing x with
  | ind d ih =>
    cases d with
    | zero => have := two x; omega
    | succ d =>
      rw [nest]
      unfold jump
      rw [if_neg (by omega : a ≠ 0),if_neg (by omega : a ≠ 0)]
      split
      · rename_i h
        have ht := h.2
        apply local_run
        intro y hy
        exact (ih d (by omega) y (by omega)).trans (ih (sz y) (by omega) y (Nat.le_refl _)).symm
      · rfl
theorem fixedF {a : Nat} (h : 1 ≤ a) (x : W) : F a x = jump run a (F a) x :=
  nesting a h x _ (Nat.le_refl _)
theorem low (a : Nat) : a < 2^a := by
  induction a with
  | zero => simp
  | succ a ih => exact Nat.lt_of_le_of_lt ih (nextPow (by decide) a)
theorem validBounds {a : Nat} {w : W} (h : valid a w) :
    (time (l w)+2)^a ≤ sz w ∧ a ≤ sz w := by
  have e := congrArg sz h.1
  simp only [pad,sz] at e
  have t := Nat.pow_le_pow_left (show 2 ≤ num (r (l w))+2 by omega) a
  have := low a
  unfold time; omega
theorem shortF {a : Nat} {w : W} (lt : sz w < a) : F a w = false := by
  rw [fixedF (by omega),jump,if_neg (by omega : a ≠ 0),if_neg]
  exact fun h => Nat.not_le_of_lt lt (validBounds h).2
theorem padded {a : Nat} (ha : 1 ≤ a) (z : W) : F a (pad a z) = K (F a) z := by
  have ok : valid a (pad a z) := by
    have t := (small z).2.1
    have s := (small (r z)).2.2
    exact ⟨rfl,by simp only [pad,l,sz,time]; omega⟩
  rw [fixedF ha,jump,if_neg (by omega : a ≠ 0),if_pos ok]
  rfl
theorem Fcoll {a : Nat} (ha : 1 ≤ a) : Coll (F a) := by
  apply (collapse _).mpr
  apply (ptime ..).mpr
  refine ⟨p (u 6) (u a),a+2,fun x => ?_⟩
  have hn := two x
  have h := (small x).2.1
  have j := (small (r x)).2.2
  have v := Nat.pow_le_pow_left (show num (r x)+2 ≤ sz x by omega) a
  have w := Nat.le_self_pow (show a ≠ 0 by omega) (sz x)
  have u := Nat.mul_le_mul_left (sz x^a) (Nat.pow_le_pow_left hn 2)
  rw [← Nat.pow_add] at u
  have fit : sz (pad a x) ≤ sz x^(a+2) := by simp only [sz,pad]; omega
  change cut (sz x^(a+2)) (F a) (pad a x) = _
  rw [cut,if_pos fit,padded ha]

theorem childSize {e x : W} {a : Nat} (h : a ≤ sz x) (g : sz e ≤ a) :
    sz (child e a x) ≤ sz x ^ 8 := by
  have hn := two x
  have b := Nat.le_self_pow (by decide : 4 ≠ 0) (sz x)
  have d := Nat.mul_le_mul_left (sz x^4) (Nat.pow_le_pow_left hn 4)
  rw [← Nat.pow_add,show 4+4=8 by decide] at d
  simp only [child,pkt,sz]; omega
def threshold (S : W) (k : Nat) := sz (wrap S k) + 8*(k+1) + 2
theorem intervalFit {S : W} {k a : Nat} {w : W} (hr : threshold S k ≤ a)
    (v : valid a w) :
    (time (l w)+1)*(interval (time (l w)) k + 1) < sz w ^ 4 := by
  have t := v.2
  have b := (validBounds v).1
  unfold threshold at hr
  have m : interval (time (l w)) k ≤ sz w :=
    Nat.le_trans (grow (by omega) (by omega : 8*(k+1) ≤ a)) b
  have h := two w
  have c := firstPow h 1
  rw [Nat.pow_one,show 1+1=2 by decide] at c
  have e := Nat.mul_le_mul (show time (l w)+1 ≤ sz w by omega) (by omega : interval (time (l w)) k+1 ≤ sz w^2)
  rw [← Nat.pow_succ'] at e
  exact Nat.lt_of_le_of_lt e (nextPow h 3)
theorem replyFit {e x : W} {a t k : Nat} (g : sz e ≤ a) (h : a ≤ sz x) (b : sz x ≤ t) :
    sz (child e a x)^k ≤ interval t k := by
  have p := Nat.pow_le_pow_left (childSize h g) k
  rw [← Nat.pow_mul] at p
  exact p.trans ((Nat.pow_le_pow_left (by omega : sz x ≤ t+2) _).trans (grow (by omega)
    (by rw [Nat.mul_succ]; omega)))


def Solver (A : Lang) (S : W) (k : Nat) := ∀ z, run (sz z ^ k) false S A z = K A z
theorem simulation {S : W} {k a : Nat} {A : Lang} (sol : Solver A S k)
    (hr : threshold S k ≤ a) (w : W) :
    reply run S k A (wrap S k) a w = F a w := by
  have he : sz (wrap S k) ≤ a := by unfold threshold at hr; omega
  have ha : 1 ≤ a := by unfold threshold at hr; omega
  suffices ∀ n, ∀ x, sz x = n → reply run S k A (wrap S k) a x = F a x from this _ _ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hn
    subst n
    by_cases sh : sz x < a
    · rw [shortF sh,reply,if_neg (by omega)]
    rw [reply,if_pos (And.intro (Nat.le_of_not_gt sh) he),sol,fixedF ha,jump,
        if_neg (by omega : a ≠ 0)]
    change run (sz x^4) true (wrap S k) A (p (p (wrap S k) (u a)) x) = _
    conv => lhs; unfold run; simp only [wrap,body,l,r,num,true_and]
    by_cases v : valid a x
    · have b := intervalFit hr v
      rw [if_pos ⟨v,b⟩,if_pos v]
      obtain ⟨h1,h2⟩ := prodgt (time (l x)) (interval (time (l x)) k)
      change K0 (levels (sz x^4)) (reply (levels (sz x^4)) S k (cut (sz x^4) A) (wrap S k) a) (l x) = _
      unfold K0
      rw [lower (h1.trans b)]
      apply local_run
      intro y hy
      rw [← ih (sz y) (Nat.lt_of_le_of_lt hy v.2) y rfl]
      by_cases s : a ≤ sz y
      · have fit := Nat.lt_of_le_of_lt (replyFit (k := k) he s hy) (h2.trans b)
        unfold reply
        rw [if_pos ⟨s,he⟩,if_pos ⟨s,he⟩,trim fit]
      · simp only [reply,s,false_and,if_false]
    · rw [if_neg (fun h => v h.1),if_neg v]
def budget (k n : Nat) := n^(8*(k+1)+1)
theorem outerSim {A : Lang} {S x : W} {a k n : Nat} (sol : Solver A S k)
    (hr : threshold S k ≤ a) (hn : sz x ≤ n) :
    outer (levels (budget k n)) (budget k n) (cut (budget k n) A) S k a x = F a x := by
  by_cases sh : sz x < a
  · rw [shortF sh]; simp [outer,reply,Nat.not_le_of_lt sh]
  have he : sz (wrap S k) ≤ a := by unfold threshold at hr; omega
  have m := two x
  have t := (childSize (Nat.le_of_not_gt sh) he).trans (Nat.pow_le_pow_left hn 8)
  have g := nextPow (by omega : 2 ≤ n) (8*(k+1))
  have b := Nat.pow_le_pow_left t k
  rw [← Nat.pow_mul] at b
  have sm := Nat.lt_of_le_of_lt (t.trans (grow (by omega) (by omega : 8 ≤ 8*(k+1)))) g
  have bg := Nat.lt_of_le_of_lt (b.trans (grow (by omega) (by omega : 8*k ≤ 8*(k+1)))) g
  rw [← simulation sol hr x,outer,if_pos ⟨bg,sm⟩]
  simp only [reply,if_pos (And.intro (Nat.le_of_not_gt sh) he)]
  exact trim bg _ _ _ _
def top (S : W) (k : Nat) (d : W) := p (u 8) (p (p S (u k)) d)
def tailSet (m : Nat) : Lang := fun w =>
  if m ≤ num (l w) then F (num (l w)) (r w) else false

theorem uniform {A : Lang} (h : Coll A) :
    ∃ m, P A (tailSet m) ∧ ∀ a ≥ m, P A (F a) := by
  obtain ⟨S,k,sol⟩ := (ptime ..).mp ((collapse _).mp h)
  refine ⟨threshold S k,?_,fun a ha => ?_⟩
  · apply (ptime ..).mpr
    refine ⟨top S k (p (u 0) (u (threshold S k))),8*(k+1)+1,fun x => ?_⟩
    unfold run top tailSet
    simp only [body]
    split
    · rename_i t; exact outerSim sol t (small x).2.1
    · rfl
  · apply (ptime ..).mpr
    exact ⟨top S k (u a),8*(k+1)+1,fun x => outerSim sol ha (Nat.le_refl _)⟩

theorem intersection (L : Lang) : H L ↔ ∀ i, P (F (i+2)) L := by
  constructor
  · exact fun h i => h _ (Fcoll (by omega))
  · intro h A ha
    obtain ⟨m,_,hm⟩ := uniform ha
    exact trans (hm (m+2) (by omega)) (h m)
#print axioms uniform
#print axioms intersection

/-! Finite changes and explicit presentations -/
def table (A : Lang) : List W → W
  | [] => u 0
  | x::t => if A x then p x (table A t) else table A t
theorem table_spec (A : Lang) (t : List W) (x : W) :
    lookup x (table A t) = true ↔ x ∈ t ∧ A x = true := by
  induction t with
  | nil => simp [lookup,table]
  | cons y t ih =>
    by_cases e : x = y
    · subst y; cases h : A x <;> simp [h,table,lookup,ih]
    · cases h : A y <;> simp [h,table,lookup,ih,e]
def allW : Nat → List W
  | 0 => []
  | n+1 => (List.range (n+1)).map u ++ (allW n).bind (fun x => (allW n).map (p x))
theorem covers (n : Nat) (x : W) (h : sz x < n) : x ∈ allW n := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [allW,List.mem_append]
    cases x with
    | u j => exact Or.inl (List.mem_map.mpr ⟨j,List.mem_range.mpr (by unfold sz at h; omega),rfl⟩)
    | p a b =>
      have := two a; have := two b; unfold sz at h
      exact Or.inr (List.mem_bind.mpr ⟨a,ih a (by omega),
        List.mem_map.mpr ⟨b,ih b (by omega),rfl⟩⟩)

def Closed (C : Class) := ∀ A B, C A → ∀ n, (∀ x, n ≤ sz x → A x = B x) → C B
theorem patch (s : W) (A : Lang) (nd : Bool) : Closed (Time s A nd) := by
  rintro L B ⟨e,j,h⟩ n eq
  refine ⟨p (u 9) (p (p e (p s (u j))) (p (u n) (table B (allW n)))),j+1,fun x => ?_⟩
  have c := nextCost s j _ (two x)
  unfold run; simp only [body]
  split
  · rename_i b
    have t := (table_spec B (allW n) x).trans (and_iff_right (covers n x b))
    exact Bool.eq_iff_iff.mpr t
  · rename_i b
    rw [trim c,h,eq x (by omega)]

def driver (s : W) (a : Nat) := p (u 2) (p s (p (u a) (u 0)))
def base (a : Nat) := if a = 0 then nilO else F a
def sequence (s : W) (a : Nat) (i : Nat) : Lang := fun x =>
  run (cost s (num (l (word i))) (sz x)) false (r (word i)) (base a) x
theorem seqReport (s : W) (a i : Nat) (x : W) (j : Nat) (v : Bool) :
    report run (driver s a) i x j v = true ↔ sequence s a i x = v := by
  let t := cost s (num (l (word i))) (sz x)
  have md : ¬mode (driver s a) := by simp [mode,driver,l]
  let dep := if a = 0 then 0 else t
  unfold report; simp only [if_neg md,decide_eq_true_eq]
  change run (task (driver s a) i x j) false (r (word i)) (nest run a (rank (driver s a) i x)) x = v ↔ _
  have tm (k) : task (driver s a) i x k = t := by
    unfold task; simp only [if_neg md]; rfl
  have dp : rank (driver s a) i x = dep := by
    change (if a = 0 then 0 else task (driver s a) i x 0) = dep
    rw [tm]
  rw [tm,dp]
  have eq : run t false (r (word i)) (nest run a dep) x = sequence s a i x := by
    apply local_run
    intro y hy
    change nest run a (if a = 0 then 0 else t) y = (if a = 0 then nilO else F a) y
    by_cases h : a = 0
    · simp only [if_pos h,nest]
    rw [if_neg h,if_neg h]
    exact (nesting a (by omega) y t hy).trans (fixedF (by omega) y).symm
  rw [eq]

theorem listTime (s : W) (a : Nat) : Listed (Time s (base a) false) := by
  refine ⟨driver s a,sequence s a,fun i x v => ?_,fun L => ?_⟩
  · simp only [seqReport,exists_const]
  constructor
  · rintro ⟨e,k,he⟩
    refine ⟨enc (p (u k) e),funext fun x => ?_⟩
    unfold sequence; rw [decode]; exact he x
  · rintro ⟨i,rfl⟩
    exact ⟨r (word i),num (l (word i)),fun _ => rfl⟩
theorem listedCone {a : Nat} (ha : 1 ≤ a) : Listed (P (F a)) := by
  have h := listTime poly a
  rw [base,if_neg (by omega : a ≠ 0)] at h
  exact h
theorem recursive_of_list {C : Class} {A : Lang} (h : Listed C) (f : C A) : Rec A := by
  obtain ⟨d,E,g,t⟩ := h
  obtain ⟨i,i'⟩ := (t _).mp f
  exact ⟨d,i,E,g,i'⟩
theorem recursiveF {a : Nat} (ha : 1 ≤ a) : Rec (F a) :=
  recursive_of_list (listedCone ha) (reflP _)
theorem recursive_intersection (L : Lang) :
    H L ↔ ∀ A, Rec A → Coll A → P A L :=
  ⟨fun h A _ ha => h A ha,fun h => (intersection L).mpr fun _ =>
    h _ (recursiveF (by omega)) (Fcoll (by omega))⟩

def enumPH (i : Nat) : Lang := fun x =>
  run (sz x ^ num (l (r (word i)))) false (r (r (word i))) (J (num (l (word i)))) x
theorem listedPH : Listed PH := by
  refine ⟨u 0,enumPH,fun i x v => ?_,fun L => ?_⟩
  · have rj (j) : report run (u 0) i x j v = true ↔ enumPH i x = v := by
      have md : ¬ mode (u 0) := by simp [mode,l]
      unfold report; simp only [if_neg md,decide_eq_true_eq]
      have tm : task (u 0) i x j = sz x ^ num (l (r (word i))) := by
        unfold task; simp only [if_neg md]; exact pcost _ _
      rw [tm]; rfl
    simp only [rj,exists_const]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨e,k,he⟩ := (ptime ..).mp h
    refine ⟨enc (p (u a) (p (u k) e)),funext fun x => ?_⟩
    unfold enumPH; rw [decode]; exact he x
  · rintro ⟨i,rfl⟩
    exact ⟨num (l (word i)),(ptime ..).mpr ⟨r (r (word i)),num (l (r (word i))),fun _ => rfl⟩⟩
#print axioms recursive_intersection
#print axioms listedPH

/-! Replay, progress and diagonal capture -/
theorem replayNest (g a d : Nat) (x : W) (h : sz x < g) :
    nest (levels g) a d x = nest run a d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    have z (w : W) (hw : sz w < g) :
        K0 (levels g) (nest (levels g) a d) w = K0 run (nest run a d) w := by
      have t : time w < g := by unfold time; have := small w; have := small (r w); omega
      unfold K0; rw [lower t]
      exact local_run _ _ _ fun y hy => ih y (by omega)
    rw [nest,nest,jump,jump]
    split
    · exact z x h
    · split
      · exact z _ (Nat.lt_of_le_of_lt (small x).1 h)
      · rfl
theorem replayReport {d x : W} {i j g : Nat} (v : Bool) (h : mass d i x j < g) :
    report (levels g) d i x j v = report run d i x j v := by
  unfold mass at h
  unfold report
  dsimp only
  split
  · rw [lower (by omega : j < g)]
  · have t : task d i x j < g := by omega
    rw [lower t]
    congr 1
    apply propext
    apply iff_of_eq
    exact congrArg (fun b => b = v) (local_run _ _ _ fun y hy => replayNest _ _ _ y (by omega))
theorem replayFound {g n : Nat} (h : n < g) (d : W) (i b : Nat) :
    found (levels g) d i b n ↔ found run d i b n := by
  have eq (x : W) (j : Nat) (hx : sz x ≤ n) (hh : toll (mass d i x j) ≤ n) :
      report (levels g) d i x j (!(col (levels g) (i+2) x)) =
      report run d i x j (!(col run (i+2) x)) := by
    unfold toll at hh
    unfold col
    have lt := Nat.lt_of_le_of_lt ((Nat.le_add_right _ _).trans hh) h
    rw [replayReport _ lt,replayNest _ _ _ _ (Nat.lt_of_le_of_lt hx h)]
  constructor <;> rintro ⟨u,hu,j,hj,hb,hx,hh,t⟩ <;>
    refine ⟨u,hu,j,hj,hb,hx,hh,?_⟩
  · exact (eq _ _ hx hh).symm.trans t
  · exact (eq _ _ hx hh).trans t
theorem replay {g n : Nat} (d : W) (h : n ≤ g) :
    stage (levels g) d n = stage run d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stage,ih (by omega),replayFound (by omega : n < g)]

def index (d : W) (n : Nat) := (stage run d n).1
def splice (d : W) : Lang := fun x => F (index d (sz x) + 2) x
def Diverges (d : W) := ∀ i, ∃ n, ∀ m ≥ n, i ≤ index d m

theorem inCore {d : W} (growth : Diverges d) : H (splice d) := by
  intro A h
  obtain ⟨S,k,sol⟩ := (ptime ..).mp ((collapse _).mp h)
  obtain ⟨b,hb⟩ := growth (threshold S k)
  let e := top S k (p (u 1) d)
  let L : Lang := fun x => run (budget k (sz x)) false e A x
  apply patch poly A false L _ ((ptime ..).mpr ⟨e,8*(k+1)+1,fun _ => rfl⟩) b
  intro x hx
  have hr : threshold S k ≤ index d (sz x) + 2 := by have := hb _ hx; omega
  have big : sz x < budget k (sz x) := by
    have h := two x
    exact Nat.lt_of_le_of_lt (Nat.le_self_pow (by omega : 8*(k+1) ≠ 0) _) (nextPow h _)
  change (if sz x < budget k (sz x) then outer (levels (budget k (sz x)))
    (budget k (sz x)) (cut (budget k (sz x)) A) S k
      ((stage (levels (budget k (sz x))) d (sz x)).1+2) x else false) = _
  rw [if_pos big,replay d big.le]
  exact outerSim sol hr (Nat.le_refl _)
theorem sound {d : W} {E : Nat → Lang} (h : Lists d E) {i b n : Nat}
    (t : found run d i b n) : ∃ x, b ≤ sz x ∧ sz x ≤ n ∧ F (i+2) x ≠ E i x := by
  obtain ⟨u,_,j,_,lo,hi,_,e⟩ := t
  refine ⟨word u,lo,hi,?_⟩
  have a := (h _ _ _).mp ⟨j,e⟩
  change F (i+2) (word u) ≠ E i (word u)
  rw [a]
  unfold F; cases col run (i+2) (word u) <;> decide
theorem live {d : W} {E : Nat → Lang} (h : Lists d E) (i b : Nat)
    (diff : ∃ x, b ≤ sz x ∧ F (i+2) x ≠ E i x) :
    ∃ m, ∀ n ≥ m, found run d i b n := by
  obtain ⟨x,lo,bad⟩ := diff
  have z : E i x = !(col run (i+2) x) := by
    change E i x = !(F (i+2) x)
    cases t : F (i+2) x <;> cases u : E i x <;> simp_all only [ne_eq,not_true_eq_false,Bool.not_true,Bool.not_false]
  obtain ⟨j,hj⟩ := (h i x _).mpr z
  refine ⟨enc x + j + sz x + toll (mass d i x j),fun n hn => ⟨enc x,by omega,j,by omega,?_⟩⟩
  simp only [decode]
  exact ⟨lo,by omega,by omega,hj⟩

theorem step (d : W) (n) : (stage run d n).1 ≤ (stage run d (n+1)).1 := by
  simp only [stage]
  split <;> simp

theorem mono (d : W) {a b} (h : a ≤ b) : (stage run d a).1 ≤ (stage run d b).1 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (step d _)

theorem block (d : W) (n k) (lo : (stage run d n).2 ≤ k) (hi : k ≤ n) :
    (stage run d k).1 = (stage run d n).1 := by
  induction n with
  | zero => obtain rfl : k = 0 := by omega
            rfl
  | succ n ih =>
    by_cases e : k = n+1
    · rw [e]
    simp only [stage] at lo ⊢
    split at lo
    · simp at lo; omega
    · rename_i h
      rw [if_neg h]
      exact ih lo (by omega)


theorem progress {d : W} {E : Nat → Lang} (ls : Lists d E) (diff : ∀ i N, ∃ x, N ≤ sz x ∧ F (i+2) x ≠ E i x)
    (i : Nat) : ∃ n, (stage run d n).1 = i := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨t,ht⟩ := live ls i (stage run d n).2 (diff i _)
    apply Classical.byContradiction
    intro no
    have stays (m : Nat) (hm : n ≤ m) : stage run d m = stage run d n := by
      induction hm with
      | refl => rfl
      | @step m _ ih =>
        simp only [stage, ih, hn]
        split
        · rename_i h
          exact False.elim (no ⟨m+1, by simp only [stage, ih, hn, h, if_true]⟩)
        · rfl
    have eq := stays (n+t+1) (by omega)
    rw [stage, stays (n+t) (by omega)] at eq
    simp [hn,ht (n+t) (by omega)] at eq
    have hh := congrArg Prod.fst eq
    simp [hn] at hh

theorem diagonal {d : W} {E : Nat → Lang} (ls : Lists d E) (diff : ∀ i N, ∃ x, N ≤ sz x ∧ F (i+2) x ≠ E i x)
    (i : Nat) : splice d ≠ E i := by
  obtain ⟨n,h⟩ := progress ls diff (i+1)
  have exitAt (m : Nat) (hm : (stage run d m).1 = i+1) :
      ∃ k, (stage run d k).1 = i ∧ found run d i (stage run d k).2 k := by
    induction m with
    | zero => simp [stage] at hm
    | succ m ih =>
      simp only [stage] at hm
      split at hm
      · rename_i e
        simp at hm
        exact ⟨m,hm,hm ▸ e⟩
      · exact ih hm
  obtain ⟨k,hk,hit⟩ := exitAt n h
  obtain ⟨x,lo,hi,bad⟩ := sound ls hit
  intro eq
  apply bad
  have hh := congrFun eq x
  unfold splice index at hh
  rwa [block d k _ lo hi,hk] at hh

theorem capture {C : Class} (pres : Listed C) (closed : Closed C)
    (sub : ∀ L, H L → C L) : ∃ i, C (F (i+2)) := by
  obtain ⟨d,E,ls,h⟩ := pres
  apply Classical.byContradiction
  intro no
  have diff (i n : Nat) : ∃ x, n ≤ sz x ∧ F (i+2) x ≠ E i x := by
    apply Classical.byContradiction
    intro t
    apply no
    exact ⟨i,closed (E i) _ ((h _).mpr ⟨i,rfl⟩) n (fun x hx =>
      Classical.byContradiction fun ne => t ⟨x,hx,Ne.symm ne⟩)⟩
  have grow : Diverges d := by
    intro i
    obtain ⟨n,hn⟩ := progress ls diff i
    exact ⟨n,fun m hm => hn ▸ mono d hm⟩
  obtain ⟨i,hi⟩ := (h _).mp (sub _ (inCore grow))
  exact diagonal ls diff i hi.symm
#print axioms capture

/-! The polynomial hierarchy and the least degree -/
theorem jumpInside {B : Lang} (h : H B) : H (K B) := by
  intro A colA
  rw [show P A = NP A from colA]
  exact inline (h A colA) (universal B)
theorem hierarchy (d : Nat) : H (J d) := by
  induction d with
  | zero =>
    intro A _
    apply (ptime ..).mpr
    exact ⟨u 0,0,fun x => rfl⟩
  | succ d h => exact jumpInside h
theorem ph_in {L : Lang} (h : PH L) : H L := by
  obtain ⟨i,hi⟩ := h
  exact fun A t => trans (hierarchy i A t) hi
theorem phClosed : Closed PH := by
  rintro A B ⟨i,h⟩ n g
  exact ⟨i,patch poly (J i) false A B h n g⟩
theorem coreClosed : Closed H :=
  fun A B h n g C colC => patch poly C false A B (h C colC) n g

theorem columnPH : H = PH ↔ ∃ i, PH (F (i+2)) := by
  constructor
  · exact fun h => capture listedPH phClosed (by rw [h]; exact fun _ f => f)
  · rintro ⟨i,a,f⟩
    exact funext fun L => propext ⟨fun t => ⟨a,trans f ((intersection L).mp t i)⟩,ph_in⟩
theorem finiteCollapse : H = PH ↔ FinitePH := by
  constructor
  · intro h
    obtain ⟨i,a,t⟩ := columnPH.mp h
    exact ⟨a,funext fun L => propext
      ⟨fun g => trans t ((intersection L).mp (ph_in g) i),fun f => ⟨a,f⟩⟩⟩
  · rintro ⟨a,e⟩
    have z : PH (K (J a)) := ⟨a+1,reflP _⟩
    rw [e] at z
    exact funext fun L => propext ⟨fun h => ⟨a,h _ ((collapse _).mpr z)⟩,ph_in⟩

theorem principal {A : Lang} (h : Coll A) (t : H A) : H = P A :=
  funext fun _ => propext ⟨fun g => g A h,fun g B b => trans (t B b) g⟩
theorem leastColumn : Least ↔ ∃ i, H (F (i+2)) := by
  constructor
  · rintro ⟨A,h,t⟩
    obtain ⟨m,_,hm⟩ := uniform h
    exact ⟨m,fun B b => trans (t B b) (hm (m+2) (by omega))⟩
  · rintro ⟨i,f⟩
    exact ⟨F (i+2),Fcoll (by omega),f⟩
theorem leastStable : Least ↔ Stable := by
  constructor
  · rintro ⟨A,h,t⟩
    obtain ⟨m,_,hm⟩ := uniform h
    have eq (b) (g : m ≤ b) : H = P (F (b+2)) :=
      principal (Fcoll (by omega)) (fun B colB => trans (t B colB) (hm _ (by omega)))
    exact ⟨m,fun b hb => (eq b hb).symm.trans (eq m (Nat.le_refl _))⟩
  · rintro ⟨m,t⟩
    refine ⟨F (m+2),Fcoll (by omega),fun A colA => ?_⟩
    obtain ⟨k,_,hk⟩ := uniform colA
    apply trans (hk (k+m+2) (by omega))
    rw [t (k+m) (by omega)]
    exact reflP _
theorem leastListed : Least ↔ Listed H := by
  constructor
  · intro t
    obtain ⟨i,g⟩ := leastColumn.mp t
    rw [principal (Fcoll (by omega)) g]
    exact listedCone (by omega)
  · exact fun t => leastColumn.mpr (capture t coreClosed (fun _ h => h))
theorem leastComplete : Least ↔ Complete H := by
  constructor
  · rintro ⟨A,h,t⟩; exact ⟨A,t,fun _ f => f A h⟩
  · rintro ⟨A,t,f⟩; exact ⟨A,(collapse A).mpr (f _ (jumpInside t)),t⟩
def Minimal (A : Lang) := Coll A ∧ ∀ B, Coll B → P A B → P B A
theorem minimalLeast (A : Lang) : Minimal A ↔ Coll A ∧ H A := by
  constructor
  · rintro ⟨h,f⟩
    refine ⟨h,fun B b => ?_⟩
    obtain ⟨m,_,hm⟩ := uniform h
    obtain ⟨n,_,hn⟩ := uniform b
    exact trans (hn (m+n+2) (by omega)) (f _ (Fcoll (by omega)) (hm _ (by omega)))
  · exact fun t => ⟨t.1,fun B b _ => t.2 B b⟩
theorem leastRecursive : Least ↔ ∃ A, Rec A ∧ Coll A ∧ ∀ B, Rec B → Coll B → P B A := by
  constructor
  · intro t
    obtain ⟨i,g⟩ := leastColumn.mp t
    exact ⟨F (i+2),recursiveF (by omega),Fcoll (by omega),(recursive_intersection _).mp g⟩
  · rintro ⟨A,_,h,p⟩; exact ⟨A,h,(recursive_intersection A).mpr p⟩

def Q (s : W) := Time s nilO false
theorem test (s : W) :
    (∀ L, H L → Q s L) ↔ ∃ i, Q s (F (i+2)) := by
  constructor
  · exact capture (listTime s 0) (patch s nilO false)
  · rintro ⟨i,h⟩ L t
    exact inline h ((intersection _).mp t i)
#print axioms finiteCollapse
#print axioms leastStable
#print axioms leastColumn
#print axioms leastComplete
#print axioms leastListed
#print axioms leastRecursive
#print axioms minimalLeast
#print axioms test
/-! The rational price and globally affordable suppliers -/


def bits (n : Nat) := Nat.log 2 n + 1
def scale (a b : Nat) := p (u (a+1)) (u b)
def price (a b t : Nat) := 2 ^ root a (bits t ^ (b+1))
theorem root_le {q m k : Nat} (h : m ≤ k^(q+1)) : root q m ≤ k := by
  unfold root; exact Nat.find_min' _ h
theorem priceBound {a b k n t : Nat} (hn : 2 ≤ n) (h : price a b t ≤ n^k) :
    t ≤ cost (scale a b) (k+1) n := by
  have g := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  have j : root a (bits t ^ (b+1)) ≤ bits (n^(k+1)) :=
    (g.trans (Nat.log_mono_right (nextPow hn k).le)).trans (Nat.le_succ _)
  have e := (root_ge _ _).trans (Nat.pow_le_pow_left j (a+1))
  have u := e.trans (root_ge b _)
  have v := (Nat.pow_le_pow_iff_left (by omega : b+1 ≠ 0)).mp u
  have w : t ≤ factor (scale a b) (n^(k+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le.trans
      (Nat.pow_le_pow_right (by decide) v)
  exact (w.trans (Nat.le_self_pow (by omega : k+1 ≠ 0) _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
theorem root_upper (q m : Nat) (h : 1 ≤ m) : (root q m)^(q+1) ≤ 2^(q+1)*m := by
  let w := root q m
  by_cases z : w ≤ 1
  · exact (Nat.pow_le_pow_left z _).trans (by rw [Nat.one_pow]; exact Nat.mul_pos (Nat.pow_pos (by decide)) h)
  have v : (w-1)^(q+1) ≤ m := by
    by_contra bad
    have t : w ≤ w-1 := root_le (by omega)
    omega
  have r := Nat.pow_le_pow_left (show w ≤ 2*(w-1) by omega) (q+1)
  rw [Nat.mul_pow] at r
  exact r.trans (Nat.mul_le_mul_left _ v)
theorem priceCost (a b k n : Nat) (hab : b ≤ a) (hn : 2 ≤ n) :
    price a b (cost (scale a b) k n) ≤ n ^ ((k+1)*((k+1)*2)) := by
  let m := bits (n^k)
  let z := root b (m^(a+1))
  have hm : 0 < m := Nat.succ_pos _
  have zz : m ≤ z := (Nat.pow_le_pow_iff_left (by omega : b+1 ≠ 0)).mp
    ((Nat.pow_le_pow_right hm (by omega : b+1 ≤ a+1)).trans (root_ge _ _))
  let t := cost (scale a b) k n
  have hp : 0 < t := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (major _ _ _)
  have bt : bits t ≤ (k+1)*z := by
    have small : n^k < 2^z := Nat.lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
      (Nat.pow_le_pow_right (by decide) zz)
    have p : t < 2^((k+1)*z) := by
      rw [Nat.mul_comm (k+1),Nat.pow_mul,Nat.pow_succ']
      exact Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (Nat.pow_pos (by decide)))
    have l := Nat.pow_log_le_self 2 hp.ne'
    by_contra f
    unfold bits at f
    exact Nat.not_le_of_lt p ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      (k+1)*z ≤ Nat.log 2 t)).trans l)
  have u : bits t ^ (b+1) ≤ (((k+1)*2)*m)^(a+1) := by
    apply Nat.le_trans (Nat.pow_le_pow_left bt _)
    rw [Nat.mul_pow,Nat.mul_pow ((k+1)*2)]
    have v := root_upper b (m^(a+1)) (Nat.pow_pos hm)
    apply Nat.le_trans (Nat.mul_le_mul_left _ v)
    rw [← Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have bm : 2^m ≤ n^(k+1) := by
    change 2^(Nat.log 2 (n^k) + 1) ≤ _
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (Nat.pow_pos (by omega)).ne') hn
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (root_le u))
  rw [Nat.mul_comm _ m,Nat.pow_mul,Nat.pow_mul n]
  exact Nat.pow_le_pow_left bm _


-- A supplier's declared deadline is valid on every larger fuel as well.
-- The fee uses that deadline, including any idle time.
structure Supplier where
  code : W
  language : Lang
  deadline : W → Nat
  finishes : ∀ x g, deadline x ≤ g → run g false code nilO x = language x
def Global (a b : Nat) (D : Supplier) :=
  ∃ k, ∀ x, price a b (D.deadline x) ≤ sz x ^ k
def Priced (a b : Nat) (D : Supplier) (nd : Bool) : Class := fun L =>
  ∃ e i j, ∀ x, run (sz x ^ i) nd e D.language x = L x ∧
    ∀ y, sz y ≤ sz x ^ i → sz x ^ i * (price a b (D.deadline y) + 1) ≤ sz x ^ j
theorem noLoss {a b : Nat} {D : Supplier} (h : Global a b D) (nd : Bool) :
    Priced a b D nd = Time poly D.language nd := by
  funext L; apply propext
  rw [ptime]
  constructor
  · rintro ⟨e,i,_,g⟩; exact ⟨e,i,fun x => (g x).1⟩
  obtain ⟨k,hk⟩ := h
  rintro ⟨e,i,g⟩
  refine ⟨e,i,i+(i*k+1),fun x => ⟨g x,fun y hy => ?_⟩⟩
  have t := (hk y).trans (Nat.pow_le_pow_left hy k)
  rw [← Nat.pow_mul] at t
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_of_le_of_lt t (nextPow (two x) _))
theorem affordable {a b : Nat} (h : b ≤ a) (A : Lang) :
    Q (scale a b) A ↔ ∃ D, Global a b D ∧ D.language = A := by
  constructor
  · rintro ⟨e,k,t⟩
    let s := scale a b
    let z := p (u 9) (p (p e (p s (u k))) (p (u 0) (u 0)))
    have ok (x : W) (g : Nat) (hg : cost s (k+1) (sz x) ≤ g) :
        run g false z nilO x = A x := by
      have lt := Nat.lt_of_lt_of_le (nextCost s k _ (two x)) hg
      simp only [z,run,body,Nat.not_lt_zero,if_false,if_pos lt]
      exact (trim lt _ _ _ _).trans (t x)
    exact ⟨⟨z,A,fun x => cost s (k+1) (sz x),ok⟩,
      ⟨(k+1+1)*((k+1+1)*2),fun x => priceCost a b (k+1) _ h (two x)⟩,rfl⟩
  · rintro ⟨D,⟨k,hk⟩,rfl⟩
    exact ⟨D.code,k+1,fun x => D.finishes x _ (priceBound (two x) (hk x))⟩
def Agreement (a b : Nat) := ∃ D, Global a b D ∧ Priced a b D false = Priced a b D true
theorem globalCriterion (a b : Nat) (h : b < a) :
    Agreement a b ↔ ∀ L, H L → Q (scale a b) L := by
  constructor
  · rintro ⟨D,p,eq⟩ L t
    rw [noLoss p,noLoss p] at eq
    exact inline ((affordable h.le _).mpr ⟨D,p,rfl⟩) (t D.language eq)
  · intro t
    obtain ⟨i,hi⟩ := (test _).mp t
    obtain ⟨D,p,e⟩ := (affordable h.le _).mp hi
    refine ⟨D,p,?_⟩
    rw [noLoss p,noLoss p,e]
    exact Fcoll (by omega)
theorem globalColumn (a b : Nat) (h : b < a) :
    Agreement a b ↔ ∃ i, Q (scale a b) (F (i+2)) :=
  (globalCriterion a b h).trans (test _)

#print axioms noLoss
#print axioms affordable
#print axioms globalCriterion
#print axioms globalColumn
/-! Adaptive path bounds -/
/- Query accounting. Each path pays for all adaptive queries and binary choices,
including the queries and choices of nested simulations. -/
inductive Tree : Bool → Nat → (Lang → Bool) → Prop where
  | done (d n c) : Tree d n (fun _ => c)
  | ask {d n} (w : W) (f : Bool → Lang → Bool) (h : ∀ v, Tree d n (f v)) :
      Tree d (n+1) (fun A => f (A w) A)
  | guess {n} {f g : Lang → Bool} (hf : Tree true n f) (hg : Tree true n g) :
      Tree true (n+1) (fun A => f A || g A)

theorem larger {d n m f} (t : Tree d n f) (le : n ≤ m) : Tree d m f := by
  induction t generalizing m with
  | done => exact .done ..
  | ask w f _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .ask w f fun v => ih v (by omega)
  | guess _ _ ih jh =>
    cases m with
    | zero => omega
    | succ m => exact .guess (ih (by omega)) (jh (by omega))

theorem bindDet {n f} (t : Tree false n f) {d m} (g : Bool → Lang → Bool)
    (h : ∀ v, Tree d m (g v)) : Tree d (m+n) (fun A => g (f A) A) := by
  generalize eq : false = b at t
  induction t with
  | done _ _ c => simpa using larger (h c) (Nat.le_add_right m _)
  | ask w f _ ih => exact .ask w (fun v A => g (f v A) A) (fun v => ih v eq)
  | guess => contradiction

theorem substitute {d n f} (t : Tree d n f) (U : Lang → Lang) {b : Nat}
    (h : ∀ y, Tree false b (fun A => U A y)) :
    Tree d (n*(b+1)) (fun A => f (U A)) := by
  induction t with
  | done => exact .done ..
  | @ask d n w f _ ih =>
    rw [Nat.succ_mul]
    exact larger (bindDet (h w) (fun v A => f v (U A)) ih) (by omega)
  | @guess n f g _ _ ih jh =>
    rw [Nat.succ_mul]
    exact larger (.guess ih jh) (by omega)
theorem clipping {d n f} (t : Tree d n f) (m : Nat) : Tree d n (fun A => f (cut m A)) := by
  induction t with
  | done => exact .done ..
  | ask w f _ ih =>
    by_cases h : sz w ≤ m
    · simp only [cut,if_pos h] at ih ⊢
      exact .ask w (fun v A => f v (cut m A)) ih
    · have e : ∀ A, cut m A w = false := fun _ => if_neg h
      simp only [e]; exact larger (ih false) (Nat.le_succ _)
  | guess _ _ ih jh => exact .guess ih jh

theorem rawTree (d : Bool) (e : W) (t j : Nat) (x y : W) :
    Tree d t (fun A => raw d e A t j x y) := by
  induction t generalizing j x y with
  | zero => exact .done ..
  | succ t ih =>
    simp only [raw]
    generalize fetch j e = op
    generalize num (l op) = i
    match i with
    | 0 => exact .done ..
    | 1 => exact .done ..
    | 2 | 3 | 4 | 5 | 6 | 7 | 10 | 11 | 12 | 13 | 14 =>
      exact larger (ih _ _ _) (Nat.le_succ _)
    | 8 => exact .ask x (fun v A => raw d e A t (if v then num (l (r op)) else num (r (r op))) x y) (fun v => ih _ _ _)
    | 9 =>
      cases d
      · simp only [Bool.false_and,Bool.or_false]; exact larger (ih _ _ _) (Nat.le_succ _)
      · simp only [Bool.true_and]; exact .guess (ih _ _ _) (ih _ _ _)
    | _+15 => exact larger (ih _ _ _) (Nat.le_succ _)


def Smaller (g : Nat) := ∀ t < g, ∀ d e x, Tree d t (fun A => levels g t d e A x)
theorem joinTree {g : Nat} (sm : Smaller g) (d : Bool) (x e : W) (i : Nat)
    (z : W) (s : W) (j : Nat) :
    Tree d g (fun A => joinRun (levels g) g d A x e i z s j) := by
  let t := sz x ^ i
  let b := cost s j t
  by_cases h : (t+1)*(b+1) < g
  · have ht := (prodgt t b).1.trans h
    have hb := (prodgt t b).2.trans h
    let U := fun (A : Lang) (y : W) => levels g (cost s j (sz y)) false z A y
    have hc (y : W) : Tree false b (fun A => cut t (U A) y) := by
      by_cases f : sz y ≤ t
      · simp only [cut,if_pos f,U]
        have v := cmono s j f
        exact larger (sm _ (Nat.lt_of_le_of_lt v hb) _ _ _) v
      · simp only [cut,if_neg f]; exact .done ..
    have eq (A : Lang) : joinRun (levels g) g d A x e i z s j =
        levels g t d e (cut t (U A)) x := by
      simp only [joinRun,if_pos h]
      change levels g t d e (U A) x = _
      rw [lower ht]
      exact local_run _ _ _ fun y hy => (if_pos hy).symm
    simp only [eq]
    exact larger (substitute (sm _ ht d e x) (fun A => cut t (U A)) hc)
      ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans h.le)
  · simp only [joinRun,if_neg h]; exact .done ..
theorem detTree {g t d} (sm : Smaller g) (lt : t < g) (e x : W) :
    Tree d g (fun A => levels g t false e A x) := by
  have z := bindDet (sm t lt false e x) (d := d) (m := 0) (fun v _ => v) (fun _ => .done ..)
  exact larger z (by omega)
theorem topTree {g d} (sm : Smaller g) (S : W) (k a : Nat) (x : W) :
    Tree d g (fun A => outer (levels g) g A S k a x) := by
  simp only [outer,reply]
  split
  · rename_i h
    split
    · exact detTree sm h.1 _ _
    · exact .done ..
  · exact .done ..

theorem wrapTree {g : Nat} (sm : Smaller g) (x e S : W) (a k : Nat)
    (h : (time x + 1)*(interval (time x) k+1) < g) :
    Tree true g (fun A => K0 (levels g) (reply (levels g) S k A e a) x) := by
  let b := interval (time x) k
  have ht := (prodgt (time x) b).1.trans h
  have hb := (prodgt (time x) b).2.trans h
  let U := fun A => reply (levels g) S k A e a
  have hc (y : W) : Tree false b (fun A => cut (time x) (U A) y) := by
    simp only [cut,U,reply]
    split
    · rename_i t
      split
      · rename_i v
        have c := replyFit (k := k) v.2 v.1 t
        exact larger (sm _ (Nat.lt_of_le_of_lt c hb) _ _ _) c
      · exact .done ..
    · exact .done ..
  have eq (A : Lang) : K0 (levels g) (U A) x = K0 (levels g) (cut (time x) (U A)) x := by
    unfold K0; rw [lower ht]
    exact local_run _ _ _ fun y hy => (if_pos hy).symm
  change Tree _ _ (fun A => K0 (levels g) (U A) x)
  simp only [eq]
  exact larger (substitute (sm _ ht true (l (l x)) (r (l x))) (fun A => cut (time x) (U A)) hc)
    ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans h.le)
theorem payAsk {d g} (h : 0 < g) (y : W) : Tree d g (fun A => A y) :=
  larger (.ask y (fun v _ => v) (n := 0) (fun _ => .done ..)) h

theorem metered (g : Nat) (d : Bool) (e x : W) : Tree d g (fun A => run g d e A x) := by
  induction g using Nat.strongRecOn generalizing d e x with
  | ind g ih =>
    have sm : Smaller g := by
      intro t lt d e x
      rw [lower lt]
      exact ih _ lt _ _ _
    unfold run
    by_cases hg : 0 < g
    case neg =>
      have z (A : Lang) : cut g A = nilO := by
        funext y; exact if_neg (by have := two y; omega)
      simp only [z]; exact .done ..
    refine clipping (f := fun A => body (levels g) g d e A x) ?_ g
    simp only [body]
    split
    · exact payAsk hg _
    · split
      · rename_i h; exact detTree sm h _ _
      · exact .done ..
    · exact joinTree sm _ _ _ _ _ _ _
    · split
      · rename_i h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨rfl,ht⟩ := h
        exact larger (sm _ ht _ _ _) ht.le
      · exact .done ..
    · split
      · rename_i h; exact detTree sm h.2 _ _
      · exact .done ..
    · exact payAsk hg _
    · split
      · rename_i h; obtain ⟨rfl,_,ht⟩ := h
        exact wrapTree sm _ _ _ _ _ ht
      · exact .done ..
    · split
      · exact topTree sm _ _ _ _
      · split
        · exact topTree sm _ _ _ _
        · exact .done ..
      · split
        · exact topTree sm _ _ _ _
        · exact .done ..
    · split
      · exact .done ..
      · split
        · rename_i h; exact larger (sm _ h _ _ _) h.le
        · exact .done ..
    · exact .done ..
    · exact rawTree _ _ _ _ _ _
#print axioms metered



/-! Numerical path envelope for exhaustive replay.
A stack has at most m+1 levels. At each level one computation may
enumerate 2^m paths with m calls per path. The extra factor of m+1
also pays for the parent. One replay tries at most (g+1)^3 pairs
of witnesses across the g ticks and two stacks per pair. -/
def visits (m : Nat) := ((m+1)*2^m)^(m+2)
theorem quad (m : Nat) : (m+1)*(m+2) ≤ 2^(m+2) := by
  cases m with
  | zero => decide
  | succ m =>
    induction m with
    | zero => decide
    | succ m ih =>
      have h := Nat.mul_le_mul_left (m+1+2) (by omega : m+1+3 ≤ (m+1+1)*2)
      rw [← Nat.mul_assoc,Nat.mul_comm (m+1+2) (m+1+1)] at h
      exact h.trans ((Nat.mul_le_mul_right 2 ih).trans (by rw [← Nat.pow_succ]))
theorem visit_bound (m : Nat) : visits m ≤ toll m ^ 2 := by
  have h : m+1 ≤ 2^m := low m
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^m) h) (m+2))
  rw [← Nat.pow_add,← Nat.pow_mul]
  apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.le_add_left (2^(2^(m+2))) m) 2)
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have q := quad m
  rw [Nat.add_mul]
  have f := Nat.mul_le_mul_right (m+2) (Nat.le_succ m)
  exact (Nat.add_le_add (f.trans q) (f.trans q)).trans (by rw [Nat.mul_two])
theorem tollSquare (m : Nat) : (m+1)^2 ≤ toll m := by
  have h := (Nat.mul_le_mul_left (m+1) (Nat.le_succ (m+1))).trans (quad m)
  rw [Nat.pow_two]
  exact h.trans ((low _).le.trans (Nat.le_add_left _ _))

def replayTree (g m child : Nat) :=
  2*(g+1)*(1+(g+1)^3*(2*visits m*child))
theorem payReplay {g m child : Nat} (pos : 0 < g) (eligible : toll m ≤ g)
    (h : child ≤ (m+1)^18) : replayTree g m child ≤ (g+1)^18 := by
  let n := g+1
  have hn : 2 ≤ n := by change 2 ≤ g+1; omega
  have v := (visit_bound m).trans (Nat.pow_le_pow_left (eligible.trans (Nat.le_succ g)) 2)
  have e := Nat.pow_le_pow_left ((tollSquare m).trans (eligible.trans (Nat.le_succ g))) 9
  rw [← Nat.pow_mul,show 2*9 = 18 by decide] at e
  have t : 2*visits m*child ≤ n^12 := by
    have t := Nat.mul_le_mul (Nat.mul_le_mul hn v) (h.trans e)
    change 2*visits m*child ≤ n*n^2*n^9 at t
    rw [← Nat.pow_succ',← Nat.pow_add] at t
    exact t
  have u : n^3*(2*visits m*child) ≤ n^15 := by
    have u := Nat.mul_le_mul_left (n^3) t
    rw [← Nat.pow_add] at u
    exact u
  have w : 1+n^3*(2*visits m*child) ≤ n^16 := by
    rw [Nat.add_comm]
    exact Nat.lt_of_le_of_lt u (nextPow hn 15)
  have z := Nat.mul_le_mul (Nat.mul_le_mul_right n hn) w
  rw [← Nat.pow_two,← Nat.pow_add] at z
  exact z

-- The table contains all smaller budgets. The fold takes the maximum
-- over eligible masses. At zero there is no replay.
def replayCosts : Nat → Nat → Nat
  | 0 => fun _ => 1
  | g+1 => fun t =>
    let prev := replayCosts g
    if t = g+1 then
      (List.range (g+1)).foldr (fun m z =>
        if toll m ≤ g+1 then max (replayTree (g+1) m (prev m)) z else z)
        (2*(g+2))
    else prev t
theorem totalReplay (g : Nat) : ∀ t, replayCosts g t ≤ (t+1)^18 := by
  induction g with
  | zero =>
    intro t
    exact Nat.pow_pos (by omega)
  | succ g ih =>
    intro t
    rw [replayCosts]
    dsimp only
    split
    · rename_i e; subst t
      generalize List.range (g+1) = xs
      induction xs with
      | nil =>
        have h := Nat.mul_le_mul_right (g+2) (by omega : 2 ≤ g+2)
        rw [← Nat.pow_two] at h
        exact h.trans (grow (by omega) (by decide : 2 ≤ 18))
      | cons m xs hx =>
        rw [List.foldr_cons]
        split
        · rename_i h
          exact max_le (payReplay (by omega) h (ih m)) hx
        · exact hx
    · exact ih t

theorem replayPaid {g m : Nat} (h : toll m ≤ g) :
    replayTree g m (replayCosts (g-1) m) ≤ replayCosts g g := by
  have lt : m < g := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
    (Nat.pow_pos (by decide : 0 < 2))) h
  cases g with
  | zero => omega
  | succ g =>
    have hm := List.mem_range.mpr lt
    conv => rhs; rw [replayCosts]; dsimp only; rw [if_pos rfl]
    generalize List.range (g+1) = xs at hm ⊢
    induction xs with
    | nil => simp at hm
    | cons a xs ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hm with ha | ha
      · subst a
        rw [if_pos h]
        exact le_max_left _ _
      · split
        · exact (ih ha).trans (le_max_right _ _)
        · exact ih ha

theorem paidSearch {g n i b : Nat} {d : W} {V : VM} (hn : n ≤ g)
    (h : found V d i b n) :
    ∃ x j, report V d i x j (!(col V (i+2) x)) = true ∧
      let m := mass d i x j
      replayTree g m (replayCosts (g-1) m) ≤ (g+1)^18 := by
  obtain ⟨z,_,j,_,_,_,p,v⟩ := h
  exact ⟨word z,j,v,(replayPaid (p.trans hn)).trans (totalReplay g g)⟩
#print axioms totalReplay
#print axioms paidSearch

theorem paper :
    (∀ g t, replayCosts g t ≤ (t+1)^18) ∧
    (∀ g m, toll m ≤ g → replayTree g m (replayCosts (g-1) m) ≤ replayCosts g g) ∧
    (∀ g d e x, Tree d g (fun A => run g d e A x)) ∧
    (∀ i, Rec (F (i+2)) ∧ Coll (F (i+2))) ∧
    (∀ A, Coll A → ∃ m, P A (tailSet m) ∧ ∀ a ≥ m, P A (F a)) ∧
    (∀ L, H L ↔ ∀ i, P (F (i+2)) L) ∧
    (∀ L, H L ↔ ∀ A, Rec A → Coll A → P A L) ∧
    (∀ C, Listed C → Closed C → (∀ L, H L → C L) → ∃ i, C (F (i+2))) ∧
    (H = PH ↔ ∃ i, PH (F (i+2))) ∧
    (H = PH ↔ FinitePH) ∧
    (Least ↔ ∃ i, H (F (i+2))) ∧
    (Least ↔ Stable) ∧ (Least ↔ Listed H) ∧ (Least ↔ Complete H) ∧
    (∀ A, Minimal A ↔ Coll A ∧ H A) ∧
    (Least ↔ ∃ A, Rec A ∧ Coll A ∧ ∀ B, Rec B → Coll B → P B A) ∧
    (∀ a b, b < a → (Agreement a b ↔ ∀ L, H L → Q (scale a b) L) ∧
      (Agreement a b ↔ ∃ i, Q (scale a b) (F (i+2)))) :=
  ⟨totalReplay,fun _ _ => replayPaid,metered,fun i => ⟨recursiveF (by omega),Fcoll (by omega)⟩,fun _ => uniform,
    intersection,recursive_intersection,fun _ => capture,columnPH,finiteCollapse,
    leastColumn,leastStable,leastListed,leastComplete,minimalLeast,leastRecursive,
    fun a b h => ⟨globalCriterion a b h,globalColumn a b h⟩⟩
#print axioms paper
end Cofinal

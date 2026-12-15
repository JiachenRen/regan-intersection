import TapeRoot

/-! When both exponents are inputs, even a power of a logarithm may be
too long to write in unary. Use a fixed width of low digits, with a unary
carry. Every digit pass is a bounded iteration on actual work tapes. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem halves : Realizes (fun _ x => u (num x / 2)) := by
  have t := ((incr.comp right).mul (constant (u 2))).lessEq left
  apply threshold t (fun n => n/2) (by intro n; exact Nat.div_le_self n 2)
  intro _ n m
  change decide ((m+1)*2 ≤ n) = true ↔ m < n/2
  rw [decide_eq_true_eq]; omega
theorem parity : Realizes (fun _ x => u (num x % 2)) := by
  have t := minusNum.comp ((halves.mul (constant (u 2))).pair ident)
  convert t using 1
  funext _ x
  change u (num x%2) = u (num x-num x/2*2)
  congr 1; omega

def safeStep (F : W → W) (w : W) : W :=
  if decide (sz (F (r w)) ≤ num (l w)) then p (l w) (F (r w)) else w
def boundedIter (F : W → W) (b k : Nat) (x : W) :=
  r (times (safeStep F) k (p (u b) x))

theorem times_end (f : W → W) (k : Nat) (x : W) :
    times f (k+1) x = f (times f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ _ ih => exact ih (f x)

theorem safe_size (F : W → W) (k : Nat) (w : W) :
    sz (times (safeStep F) k w) ≤ sz w + num (l w) + 2 := by
  suffices ∀ b x, sz (times (safeStep F) k (p b x)) ≤ sz b + max (sz x) (num b) by
    cases w with
    | p a b =>
      have h := this a b
      simp only [sz,l]; omega
    | u n =>
      clear this
      have h : times (safeStep F) k (u n) = u n := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [times_end,ih,safeStep,if_neg (by rw [decide_eq_true_eq]; change ¬sz _ ≤ 0; have := two (F (r (u n))); omega)]
      rw [h]; omega
  intro b x
  induction k generalizing x with
  | zero => simp [times,sz]
  | succ k ih =>
    rw [times,safeStep]
    simp only [l,r,decide_eq_true_eq]; split
    · rename_i h
      have e := ih (F x); omega
    · exact ih x

theorem boundedIter_ok {F : W → W} (h : Realizes (fun _ x => F x)) {b k x : Fn}
    (hb : Realizes b) (hk : Realizes k) (hx : Realizes x) :
    Realizes (fun A w => boundedIter F (num (b A w)) (num (k A w)) (x A w)) := by
  have c : Realizes (fun _ w => safeStep F w) :=
    Realizes.cond ((sizeFn.comp (h.comp right)).lessEq left) (left.pair (h.comp right)) ident
  have init := (numbered.comp hk).pair ((numbered.comp hb).pair hx)
  obtain ⟨j,hj⟩ := init.size_bound
  let state := fun A w i => times (safeStep F) i (p (u (num (b A w))) (x A w))
  have v := repeat_ok (N:=fun A w => num (k A w)) (s:=state)
    init c (j+j+1)
    (by intros; rfl)
    (by intros; exact (times_end ..).symm)
    (by
      intro A w i _
      have u' := hj A w
      have e := safe_size F i (p (u (num (b A w))) (x A w))
      change num (k A w)+2+(num (b A w)+2+sz (x A w)) ≤ sz w^j at u'
      change sz (state A w i) ≤ num (b A w)+2+sz (x A w)+num (b A w)+2 at e
      change num (k A w)-i+2+sz (state A w i) ≤ _
      exact (show _ ≤ sz w^j+sz w^j by omega).trans (sum_pow (two w) (Nat.le_refl _) (Nat.le_refl _)))
  exact right.comp v

theorem bounded_succ {F : W → W} {b k : Nat} {x : W} (h : sz (F x) ≤ b) :
    boundedIter F b (k+1) x = boundedIter F b k (F x) := by
  unfold boundedIter; rw [times,safeStep]; simp only [l,r, num, decide_eq_true_eq, if_pos h]


def digits : Nat → Nat → W
  | 0,_ => u 0
  | k+1,n => p (u (n%2)) (digits k (n/2))
def revBits : Nat → Nat → W → W
  | 0,_,x => x
  | k+1,n,x => revBits k (n/2) (p (u (n%2)) x)

theorem digits_sz (k n : Nat) : sz (digits k n) ≤ 3*k+2 := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    change n%2+2+sz (digits k (n/2)) ≤ _
    have := ih (n/2); omega
theorem revBits_sz (k n : Nat) (x : W) : sz (revBits k n x) ≤ 3*k+sz x := by
  induction k generalizing n x with
  | zero => simp [revBits]
  | succ k ih =>
    rw [revBits]
    have e := ih (n/2) (p (u (n%2)) x)
    simp only [sz] at e; omega

def joinDigits : Nat → Nat → W → W
  | 0,_,x => x
  | k+1,n,x => p (u (n%2)) (joinDigits k (n/2) x)
theorem joined (k n : Nat) : joinDigits k n (u 0) = digits k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [joinDigits, digits,ih]

def flipStep (w : W) := p (r (l w)) (p (l (l w)) (r w))
def flipN (k : Nat) (x : W) := r (times flipStep k (p x (u 0)))
theorem flipped (k n : Nat) (x y : W) :
    times flipStep k (p (revBits k n x) y) =
      p x (joinDigits k n y) := by
  induction k generalizing n x y with
  | zero => rfl
  | succ k ih => rw [times_end,revBits,ih]; rfl

theorem flipN_ok {k x : Fn} (hk : Realizes k) (hx : Realizes x) :
    Realizes (fun A w => flipN (num (k A w)) (x A w)) := by
  have hf : Realizes (fun _ w => flipStep w) :=
    (right.comp left).pair ((left.comp left).pair right)
  have hi := (numbered.comp hk).pair (hx.pair (constant (u 0)))
  obtain ⟨j,hj⟩ := hi.size_bound
  have h := repeat_ok (N:=fun A w => num (k A w))
    (s:=fun A w i => times flipStep i (p (x A w) (u 0))) hi hf (6+j)
    (by intros; rfl) (by intros; exact (times_end ..).symm)
    (by
      intro A w i hi'
      change i ≤ num (k A w) at hi'
      have aux (i : Nat) (a b : W) :
          sz (times flipStep i (p a b)) ≤ sz a + sz b + 4*i := by
        induction i generalizing a b with
        | zero => simp [times,sz]
        | succ i ih =>
          have h := ih (r a) (p (l a) b)
          change sz (times flipStep i (p (r a) (p (l a) b))) ≤ _
          have h1 : sz (r a)+sz (l a) ≤ sz a+4 := by cases a <;> simp [r,l,sz]; omega
          simp only [sz] at h; omega
      have e := aux i (x A w) (u 0)
      have v := hj A w
      change num (k A w)+2+(sz (x A w)+2) ≤ sz w^j at v
      change num (k A w)-i+2+sz (times flipStep i (p (x A w) (u 0))) ≤ _
      simp only [sz] at e
      apply Nat.le_trans _ (prod_pow (const_pow (two w) 6) (Nat.le_refl (sz w^j))); omega)
  exact right.comp h


def digitState (m c : Nat) (x y : W) := p (p (u m) (u c)) (p x y)
def mulStep (w : W) :=
  let a := num (l (l w))
  let v := num (r (l w))+num (l (l (r w))) * a
  digitState a (v/2) (r (l (r w))) (p (u (v%2)) (r (r w)))
theorem mulStep_ok : Realizes (fun _ w => mulStep w) := by
  have m := left.comp left
  have f := left.comp right
  have v := (right.comp left).add ((left.comp f).mul m)
  exact ((numbered.comp m).pair (halves.comp v)).pair
    ((right.comp f).pair ((parity.comp v).pair (right.comp right)))

theorem mul_pass (b k m c n : Nat) (y : W) (hc : c ≤ m)
    (hb : 2*m+3*k+sz y+6 ≤ b) :
    r (r (boundedIter mulStep b k (digitState m c (digits k n) y))) =
      revBits k (c+n*m) y := by
  induction k generalizing c n y with
  | zero => rfl
  | succ k ih =>
    let v := c + n%2*m
    have cv : v/2 ≤ m := by
      have e : n%2*m ≤ 1*m := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.one_mul] at e; dsimp only [v]; omega
    let z := p (u (v%2)) y
    have t : 2*m+3*k+sz z+6 ≤ b := by simp only [z,sz]; omega
    have h : mulStep (digitState m c (digits (k+1) n) y) =
        digitState m (v/2) (digits k (n/2)) z := rfl
    have en : c+n*m = v+2*(n/2*m) := by
      dsimp only [v]
      rw [← Nat.mul_assoc 2, Nat.add_assoc,← Nat.add_mul, Nat.mod_add_div]
    rw [bounded_succ, h, ih _ _ _ cv t, revBits]
    · have e : (c+n*m)%2 = v%2 := by omega
      have eq : (c+n*m)/2 = v/2+n/2*m := by omega
      rw [eq,e]
    · rw [h]; simp only [digitState,sz]; have := digits_sz k (n/2); omega

def mulDigits (k m : Nat) (x : W) :=
  flipN k (r (r (boundedIter mulStep (2*m+3*k+8) k (digitState m 0 x (u 0)))))
theorem mulDigits_spec (k m n : Nat) : mulDigits k m (digits k n) = digits k (n*m) := by
  unfold mulDigits flipN
  rw [mul_pass _ _ _ _ _ _ (Nat.zero_le _) (by simp [sz]),Nat.zero_add,flipped,joined]
  rfl
theorem mulDigits_ok {k m x : Fn} (hk : Realizes k) (hm : Realizes m) (hx : Realizes x) :
    Realizes (fun A w => mulDigits (num (k A w)) (num (m A w)) (x A w)) := by
  have a := (((constant (u 2)).mul hm).add ((constant (u 3)).mul hk)).add (constant (u 8))
  have i := ((numbered.comp hm).pair (constant (u 0))).pair (hx.pair (constant (u 0)))
  exact flipN_ok hk (right.comp (right.comp (boundedIter_ok mulStep_ok a hk i)))

theorem zeros_ok : Realizes (fun _ w => digits (num w) 0) := by
  have ini := numbered.pair (constant (u 0))
  apply repeat_ok (N:=fun _ x => num x) (s:=fun _ _ i => digits i 0) ini
    ((constant (u 0)).pair ident) 12
  · intros; rfl
  · intros; rfl
  intro _ w i h
  have := digits_sz i 0; have := small w
  change i ≤ num w at h
  change num w-i+2+sz (digits i 0) ≤ _
  apply linear_pow (two w) 4 6
  omega

def powering (w : W) (i : Nat) :=
  let k := num (l w)
  let m := num (l (r w))
  p (p (u (k+1)) (u m)) (digits (k+1) (m^i))
theorem digit_power : Realizes (fun _ w => digits (num (l w)+1)
    (num (l (r w))^num (r (r w)))) := by
  have n := numbered.comp (right.comp right)
  have m := numbered.comp (left.comp right)
  have v := (constant (u 1)).pair (zeros_ok.comp left)
  have ini := n.pair (((incr.comp left).pair m).pair v)
  have step := left.pair (mulDigits_ok (left.comp left) (right.comp left) right)
  have h := repeat_ok (N:=fun _ x => num (r (r x))) (s:=fun _ x => powering x)
    ini step 25
    (by intro _ x; simp only [powering,Nat.pow_zero]; rfl)
    (by
      intro _ x i _
      dsimp only [powering,l,r,num]
      rw [mulDigits_spec,Nat.pow_succ])
    (by
      intro _ w i _
      have := digits_sz (num (l w)+1) (num (l (r w))^i)
      have := small w; have := small (l w); have := small (r w)
      have := small (l (r w)); have := small (r (r w))
      change num (r (r w))-i+2+(num (l w)+1+2+(num (l (r w))+2)+
        sz (digits (num (l w)+1) (num (l (r w))^i))) ≤ _
      apply linear_pow (two w) 8 15
      omega)
  exact right.comp h


def compareStep (w : W) :=
  let a := l (l (r w))
  let b := l (r (r w))
  p (if decide (num a=num b) then l w else u (decide (num a<num b)).toNat)
    (p (r (l (r w))) (r (r (r w))))
theorem compareStep_ok : Realizes (fun _ x => compareStep x) := by
  have x := left.comp right
  have y := right.comp right
  have a := left.comp x
  have b := left.comp y
  exact (Realizes.cond (a.equalNum b) left (a.lt b).bit).pair ((right.comp x).pair (right.comp y))

def flag (n m : Nat) (f : Bool) := if decide (n=m) then f else decide (n<m)
theorem flag_down (n m : Nat) (f : Bool) : flag (n/2) (m/2) (flag (n%2) (m%2) f) =
    flag n m f := by
  simp only [flag,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega | (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega)

def aligned (k n m : Nat) (f : Bool) :=
  p (u f.toNat) (p (digits k n) (digits k m))
theorem compared (b k n m : Nat) (f : Bool) (hb : 6*k+7 ≤ b)
    (hn : n < 2^k) (hm : m < 2^k) :
    l (boundedIter compareStep b k (aligned k n m f)) = u (flag n m f).toNat := by
  induction k generalizing n m f with
  | zero =>
    have en : n=0 := by simp at hn; exact hn
    have em : m=0 := by simp at hm; exact hm
    subst n; subst m; rfl
  | succ k ih =>
    have e : compareStep (aligned (k+1) n m f) =
        aligned k (n/2) (m/2) (flag (n%2) (m%2) f) := by
      simp only [compareStep,aligned,digits,r,l,num,flag]
      split <;> rfl
    rw [Nat.pow_succ] at hm hn
    rw [bounded_succ,e,ih _ _ _ (by omega) (by omega) (by omega),flag_down]
    rw [e]
    have a := digits_sz k (n/2); have c := digits_sz k (m/2)
    unfold aligned
    cases flag (n%2) (m%2) f <;> simp [sz,Bool.toNat] <;> omega

theorem pow_fits {n k b : Nat} (a : n ≤ b) (c : k ≤ b) : n^k < 2^(b^2+1) := by
  have h : n^k ≤ (2^b)^k := Nat.pow_le_pow_left (a.trans (low b).le) _
  rw [← Nat.pow_mul] at h
  apply Nat.lt_of_le_of_lt h
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ c))
theorem pow_compare (a b c d : Fn) (ha : Realizes a) (hb : Realizes b)
    (hc : Realizes c) (hd : Realizes d) :
    Decides (fun A x => decide (num (a A x)^num (b A x) < num (c A x)^num (d A x))) := by
  let s := fun A x => num (a A x)+num (b A x)+(num (c A x)+num (d A x))
  have len := ((ha.add hb).add (hc.add hd)).pow 2
  have k := incr.comp len
  have B := ((constant (u 6)).mul k).add (constant (u 7))
  have h1 := digit_power.comp (len.pair (ha.pair hb))
  have h2 := digit_power.comp (len.pair (hc.pair hd))
  have t := boundedIter_ok compareStep_ok B k ((constant (u 0)).pair (h1.pair h2))
  have e := (left.comp t).numIs 1
  convert e using 1
  funext A x
  change decide (num (a A x)^num (b A x) < num (c A x)^num (d A x)) =
    decide (num (l (boundedIter compareStep (6*(s A x^2+1)+7) (s A x^2+1)
      (aligned (s A x^2+1) (num (a A x)^num (b A x)) (num (c A x)^num (d A x)) false))) = 1)
  rw [compared _ _ _ _ _ (Nat.le_refl _) (pow_fits (by dsimp only [s]; omega) (by dsimp only [s]; omega))
    (pow_fits (by dsimp only [s]; omega) (by dsimp only [s]; omega))]
  generalize num (a A x)^num (b A x) = z
  generalize num (c A x)^num (d A x) = t'
  change decide (z<t') = decide ((flag z t' false).toNat=1)
  simp only [flag,decide_eq_true_eq]
  split
  · rename_i h; rw [h]; simp
  · cases decide (z<t') <;> rfl
#print axioms pow_compare
end Cofinal.Tape.TM

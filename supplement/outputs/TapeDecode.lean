import TapeRuntimeCost

/-! Decode arbitrary indices using a polynomial table on the work tapes.
The implicit fuel of readW does not authorize a full binary expansion. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem sqrt_ok : Realizes (fun _ x => u (Nat.sqrt (num x))) := by
  have h := ((incr.comp right).pow 2).lessEq left
  apply threshold h Nat.sqrt Nat.sqrt_le_self
  intro _ n m
  change decide ((m+1)^2 ≤ n) = true ↔ m < Nat.sqrt n
  rw [decide_eq_true_eq,← Nat.le_sqrt']; rfl

theorem sub_ok {f g : Fn} (a : Realizes f) (b : Realizes g) :
    Realizes (fun A x => u (num (f A x)-num (g A x))) := minusNum.comp (b.pair a)
theorem unpair_ok : Realizes (fun _ x =>
    p (u (Nat.unpair (num x)).1) (u (Nat.unpair (num x)).2)) := by
  have h := sub_ok ident (sqrt_ok.mul sqrt_ok)
  have e := Realizes.cond (h.lt sqrt_ok) (h.pair sqrt_ok) (sqrt_ok.pair (sub_ok h sqrt_ok))
  convert e using 1
  funext _ x
  generalize num x = n
  dsimp only [Nat.unpair,num]
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem encode_read (k i : Nat) (h : i < k) : enc (readW k i) = i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [readW]; split
    · rw [enc]; omega
    · have l := Nat.unpair_left_le (i/2)
      have r := Nat.unpair_right_le (i/2)
      rw [enc,ih _ (by omega),ih _ (by omega),Nat.pair_unpair]
      omega

theorem word_eq (i : Nat) : word i = if i%2=0 then u (i/2) else
    p (word (Nat.unpair (i/2)).1) (word (Nat.unpair (i/2)).2) := by
  conv => lhs; unfold word; rw [readW]
  split
  · rfl
  · have eq (n : Nat) (h : n ≤ i/2) : readW i n = word n := by
      have e := encode_read i n (by omega)
      exact (decode (readW i n)).symm.trans (congrArg word e)
    rw [eq _ (Nat.unpair_left_le _),eq _ (Nat.unpair_right_le _)]

theorem word_size (i : Nat) : sz (word i) ≤ 2*i+2 := by
  suffices ∀ w, sz w ≤ 2*enc w+2 by
    have h := this (word i)
    unfold word at h ⊢
    rw [encode_read _ _ (Nat.lt_succ_self i)] at h
    exact h
  intro w
  induction w with
  | u n => simp only [enc,sz]; omega
  | p a b ha hb =>
    have := Nat.left_le_pair (enc a) (enc b); have := Nat.right_le_pair (enc a) (enc b)
    simp only [enc,sz]; omega

def history : Nat → W
  | 0 => u 0
  | i+1 => p (word i) (history i)
theorem history_size (i : Nat) : sz (history i) ≤ i*i+i+2 := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [history,sz,Nat.succ_mul,Nat.mul_succ]
    have := word_size i; omega
theorem history_lookup (i j : Nat) (h : j < i) :
    fetch (i-(j+1)) (history i) = word j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : j=i
    · subst j; rw [Nat.sub_self]; rfl
    · rw [show i+1-(j+1)=(i-(j+1))+1 by omega,fetch]
      exact ih (by omega)

def extendWord (i : Nat) (xs : W) : W :=
  let q := Nat.unpair (i/2)
  if i%2=0 then u (i/2) else
    p (fetch (i-(q.1+1)) xs) (fetch (i-(q.2+1)) xs)
theorem extend_history (i : Nat) : extendWord i (history i) = word i := by
  unfold extendWord
  conv => rhs; rw [word_eq]
  dsimp only
  split
  · rfl
  · have := Nat.unpair_left_le (i/2); have := Nat.unpair_right_le (i/2)
    rw [history_lookup _ _ (by omega),history_lookup _ _ (by omega)]

theorem extend_ok : Realizes (fun _ x => extendWord (num (l x)) (r x)) := by
  have d := halves.comp left
  have q := unpair_ok.comp d
  have a := sub_ok left (incr.comp (left.comp q))
  have b := sub_ok left (incr.comp (right.comp q))
  have f := (fetch_ok.comp (a.pair right)).pair (fetch_ok.comp (b.pair right))
  have h := Realizes.cond (numZero.on (parity.comp left)) d f
  convert h using 1
  funext _ x
  unfold extendWord
  simp only [l,r,num,decide_eq_true_eq]
theorem word_ok : Realizes (fun _ x => word (num x)) := by
  have init := numbered.pair (constant (p (u 0) (u 0)))
  have step := (incr.comp left).pair (extend_ok.pair right)
  have h := repeat_ok (N:=fun _ x => num x) (s:=fun _ _ i => p (u i) (history i))
    init step 10
    (by intros; rfl)
    (by intro _ x i _; change p (u (i+1)) (p (extendWord i (history i)) (history i)) = _
        rw [extend_history]; rfl)
    (by
      intro _ w i hi
      change i ≤ num w at hi
      have := small w; have := history_size i
      have e := Nat.mul_le_mul (by omega : i ≤ sz w) (by omega : i ≤ sz w)
      have f := Nat.mul_le_mul_right (sz w) (two w)
      have t : 8*(sz w*sz w) ≤ sz w^10 :=
        prod_pow (const_pow (two w) 8) (by rw [Nat.pow_two])
      change num w-i+2+(i+2+sz (history i)) ≤ _
      omega)
  have t := extend_ok.comp h
  convert t using 1
  funext _ x; exact (extend_history _).symm

#print axioms word_ok
end Cofinal.Tape.TM

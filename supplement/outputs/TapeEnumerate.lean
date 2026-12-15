import TapeAccess

/-! Compact enumeration for bounded truth tables. The index enc used
by the paper need not be singly exponential in tree size. Postfix
base-four instructions provide the additional bound needed here. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 2000000

def emitNat : Nat → Nat → Nat
  | 0,t => 4*t+1
  | n+1,t => emitNat n (4*t+2)
def emitWord : W → Nat → Nat
  | u n,t => emitNat n t
  | p x y,t => emitWord x (emitWord y (4*t+3))

theorem emit_bound (x : W) (t : Nat) : 4*(emitWord x t+1) ≤ 4^sz x*(t+1) := by
  induction x generalizing t with
  | u n =>
    change 4*(emitNat n t+1) ≤ 4^(n+2)*(t+1)
    induction n generalizing t with
    | zero => rw [emitNat]; omega
    | succ n ih =>
      rw [emitNat]
      apply (ih _).trans
      rw [show n+1+2=n+2+1 from rfl,Nat.pow_succ 4 (n+2),Nat.mul_assoc _ 4 (t+1)]
      exact Nat.mul_le_mul_left _ (by omega : 4*t+2+1 ≤ 4*(t+1))
  | p x y hx hy =>
    rw [emitWord,sz,Nat.pow_add,Nat.mul_assoc]
    apply (hx _).trans
    apply Nat.mul_le_mul_left
    have h := hy (4*t+3)
    rw [show 4*t+3+1=4*(t+1) by omega,Nat.mul_left_comm] at h
    omega

def delta (i : Nat) (s : W) :=
  if decide (i=1) then p (u 0) s else
  if decide (i=2) then p (u (num (l s)+1)) (r s) else
  if decide (i=3) then p (p (l (r s)) (l s)) (r (r s)) else s
def readStep (w : W) := p (u (num (l w)/4)) (delta (num (l w)%4) (r w))
theorem readStep_ok : Realizes (fun _ x => readStep x) := by
  have h : Realizes (fun _ x => u (num (l x)/4)) := by
    convert halves.comp (halves.comp left) using 1
    funext _ x
    change u (num (l x)/4) = u (num (l x)/2/2)
    rw [Nat.div_div_eq_div_mul]
  have q : Realizes (fun _ x => u (num (l x)%4)) := by
    convert sub_ok left (h.mul (constant (u 4))) using 1
    funext _ x
    change u (num (l x)%4) = u (num (l x)-num (l x)/4*4)
    congr 1;omega
  have a := left.comp right
  have b := right.comp right
  exact h.pair <| Realizes.cond (q.numIs 1) ((constant (u 0)).pair right) <|
    Realizes.cond (q.numIs 2) ((incr.comp a).pair b) <|
    Realizes.cond (q.numIs 3) (((left.comp b).pair a).pair (right.comp b)) right

theorem read_growth (n t : Nat) (s : W) :
    sz (times readStep n (p (u t) s)) ≤ t+2+sz s+4*n := by
  induction n generalizing t s with
  | zero => simp [times,sz]
  | succ n ih =>
    have h : sz (delta (t%4) s) ≤ sz s+4 := by
      have a := split_size s; have b := split_size (r s); have c := small (l s)
      unfold delta
      split_ifs <;> (try simp only [sz]) <;> omega
    apply (ih (t/4) (delta (t%4) s)).trans
    omega

def unpack (t : Nat) (s : W) := r (times readStep t (p (u t) s))
def key (t : Nat) := l (unpack t (u 0))
theorem key_ok : Realizes (fun _ w => key (num w)) := by
  have init := numbered.pair (numbered.pair (constant (u 0)))
  have v := repeat_ok (N:=fun _ w => num w)
    (s:=fun _ w i => times readStep i (p (u (num w)) (u 0))) init readStep_ok 14
    (by intros; rfl)
    (by intros; exact (times_end ..).symm)
    (by
      intro _ w i hi
      change i ≤ num w at hi
      have := small w
      have h := read_growth i (num w) (u 0)
      simp only [sz] at h
      change num w-i+2+sz (times readStep i (p (u (num w)) (u 0))) ≤ _
      apply linear_pow (two w) 6 6;omega)
  exact left.comp (right.comp v)
theorem key_size (t : Nat) : sz (key t) ≤ 5*t+4 := by
  have h := read_growth t t (u 0); simp only [sz] at h
  exact ((small _).1.trans (small _).2.1).trans (by omega)

theorem unpack_time (i n : Nat) (s : W) (a : i ≤ n) :
    r (times readStep n (p (u i) s)) = unpack i s := by
  suffices ∀ t, r (times readStep (i+t) (p (u i) s)) =
      r (times readStep i (p (u i) s)) by
    simpa only [Nat.add_sub_of_le a,unpack] using this (n-i)
  clear a
  induction i using Nat.strongRecOn generalizing s with
  | ind i ih =>
    intro t
    cases i with
    | zero =>
      simp only [Nat.zero_add]
      clear ih
      induction t with
      | zero => rfl
      | succ t ht =>
        conv => lhs; rw [times]
        rw [show readStep (p (u 0) s) = p (u 0) s by simp [readStep,delta,l,r,num]]
        exact ht
    | succ i =>
      rw [Nat.succ_add,times]
      let y := delta ((i+1)%4) s
      let j := (i+1)/4
      have h1 := ih j (by dsimp only [j];omega) y
      have h2 := ih j (by dsimp only [j];omega) y
      change r (times readStep (i+t) (p (u j) y)) = r (times readStep i (p (u j) y))
      have he : j ≤ i := by dsimp only [j];omega
      have a1 := h1 (i+t-j)
      have a2 := h2 (i-j)
      rw [Nat.add_sub_of_le (by omega : j ≤ i+t)] at a1
      rw [Nat.add_sub_of_le he] at a2
      exact a1.trans a2.symm

theorem unpack_digit (t d : Nat) (hd : 0 < d) (bd : d < 4) (s : W) :
    unpack (4*t+d) s = unpack t (delta d s) := by
  have h : 4*t+d=(4*t+d-1)+1 := by omega
  conv => lhs; unfold unpack; arg 1; arg 2; rw [h]
  rw [times]
  change r (times readStep (4*t+d-1) (p (u ((4*t+d)/4)) (delta ((4*t+d)%4) s))) = _
  rw [show (4*t+d)/4=t by omega,show (4*t+d)%4=d by omega,unpack_time _ _ _ (by omega)]
theorem unpack_word (x : W) (t : Nat) (s : W) :
    unpack (emitWord x t) s = unpack t (p x s) := by
  induction x generalizing t s with
  | u n =>
    rw [emitWord]
    induction n generalizing t with
    | zero => exact unpack_digit t 1 (by decide) (by decide) s
    | succ n ih =>
      rw [emitNat,ih]
      exact unpack_digit t 2 (by decide) (by decide) _
  | p x y hx hy =>
    rw [emitWord,hx,hy]
    exact unpack_digit t 3 (by decide) (by decide) _
theorem key_cover (x : W) : ∃ i < 4^sz x, key i = x := by
  refine ⟨emitWord x 0,?_,?_⟩
  · have h := emit_bound x 0; rw [Nat.mul_one] at h; omega
  · unfold key; rw [unpack_word];rfl
#print axioms key_cover
end Cofinal.Tape.TM.StackVM

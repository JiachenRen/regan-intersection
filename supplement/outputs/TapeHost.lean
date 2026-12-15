import TapeResume

/-! The two kinds of oracle frame store the previous environment and
the enclosing deadline. The evaluator passes a query to a deterministic
supplier if the frame is present. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

def linkJoin (o : W) (g : Nat) (z s : W) (j : Nat) :=
  p (p o (u g)) (p (u 0) (p z (p s (u j))))
def linkReply (o : W) (g : Nat) (S : W) (k : Nat) (e : W) (a : Nat) :=
  p (p o (u g)) (p (p S (u k)) (p e (u a)))
def serveOne (A : Lang) (o y K : W) :=
  let prev := l (l o)
  let g := num (r (l o))
  let tag := l (r o)
  let data := r (r o)
  if paired nilO o then
    if paired nilO tag then
      let e := l data
      let a := num (r data)
      let q := child e a y
      if decide (a ≤ sz y) && decide (sz e ≤ a) then
        enter false prev (min g (sz q ^ num (r tag))) (l tag) q K
      else ret K false
    else
      enter false prev (min g (cost (l (r data)) (num (r (r data))) (sz y))) (l data) y K
  else
    ret K (decide (num o = 0) && A (p (u 0) y))

theorem serveOne_ok {o y K : Fn} (ho : Realizes o) (hy : Realizes y) (hK : Realizes K) :
    Realizes (fun A w => serveOne A (o A w) (y A w) (K A w)) := by
  have v := left.comp (left.comp ho)
  have g := right.comp (left.comp ho)
  have t := left.comp (right.comp ho)
  have f := right.comp (right.comp ho)
  have e := left.comp f
  have a := right.comp f
  have q := variable_child e a hy
  have u' := (a.lessEq (sizeFn.comp hy)).conj ((sizeFn.comp e).lessEq a)
  have rep := enter_ok (constDec false) v ((sizeFn.comp q).capPow g (right.comp t)) (left.comp t) q hK
  have c := g.capCost (sizeFn.comp hy) (left.comp a) (right.comp a)
  have j := enter_ok (constDec false) v c e hy hK
  have b := (ho.numIs 0).conj (queryQ.on ((constant (u 0)).pair hy))
  exact Realizes.cond (paired_ok.on ho)
    (Realizes.cond (paired_ok.on t) (Realizes.cond u' rep (ret_ok hK (constDec false))) j)
    (ret_ok hK b)

def serves (w : World) := ∀ i o y K, w.F i w.A (ask o y K) = serveOne w.A o y K

variable {w : World} {g t D : Nat} {o : W} {A : Lang}
theorem ask_size {y k : W} (ho : sz o ≤ (w.N+1)*envUnit w.N)
    (hy : sz y ≤ w.N) (hr : Room w k (t+1)) : sz (ask o y k) ≤ w.B := by
  apply hr.here
  simp only [ask,sz,allowance]; omega
theorem bare_host (hs : serves w) (hg : g ≤ w.N) (v : Bool) :
    Host w g (5*(w.N+1)) (u v.toNat) (fun y => !v && w.A (p (u 0) y)) := by
  have ho : sz (u v.toNat) ≤ (w.N+1-g)*envUnit w.N := by
    have h := Nat.le_mul_of_pos_left (envUnit w.N) (by omega : 0 < w.N+1-g)
    have e := bit_bound v
    unfold envUnit at *; omega
  refine ⟨ho,Nat.le_refl _,?_⟩
  intro y K hy hr
  have a : Room w K (0+1) := hr.less (by omega)
  have b := ask_size (o:=u v.toNat) (ho.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))) (hy.trans hg) a
  apply Returns.extend (t:=0+1) _ (by omega)
  unfold ask
  apply sameStep b _ immediate
  intro i
  rw [show p (u 1) (p (p (u v.toNat) y) K) = ask (u v.toNat) y K from rfl,hs]
  cases v <;> rfl

theorem normalized {m : Bool} {e x K : W} (ih : ∀ a, a < g → Works w a)
    (h : Host w g D o A) (ht : t < g) (he : sz e ≤ w.N) (hx : sz x ≤ w.N)
    (hr : Room w K (charge t D)) :
    Returns w K m (charge t D) (enter m o t e x K) (levels g t (w.d && m) e (cut g A) x) := by
  rw [trim ht]; exact ih t ht _ _ _ _ _ _ _ (h.shrink ht.le) he hx hr

theorem supplier_join (hs : serves w) (ih : ∀ a, a < g → Works w a)
    (h : Host w g D o A) (hg : g ≤ w.N) {z s : W} {j : Nat}
    (hz : sz z ≤ w.N) (hv : sz s ≤ w.N) (hj : j ≤ w.N)
    (ht : t < g) (hb : cost s j t < g) :
    Host w t (deep (cost s j t) D) (linkJoin o g z s j)
      (fun y => levels g (cost s j (sz y)) false z (cut g A) y) := by
  have width := h.grow (z:=linkJoin o g z s j) ht hg
    (by simp only [linkJoin,envUnit,sz]; omega)
  refine ⟨width,h.large.trans (deep_ge ..),?_⟩
  intro y K hy hr
  have le := cmono s j hy
  have lt := le.trans_lt hb
  have fine := hr.less (charge_mono le (Nat.le_refl D) |>.trans (Nat.le_succ _))
  have reply := normalized (m:=false) ih h lt hz (hy.trans (ht.le.trans hg)) fine
  rw [Bool.and_false] at reply
  have u' := ask_size (o:=linkJoin o g z s j)
    (width.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))) (hy.trans (ht.le.trans hg)) hr
  apply sameStep u' _ (reply.extend (charge_mono le (Nat.le_refl _)))
  intro i
  change w.F i w.A (ask (linkJoin o g z s j) y K) = _
  rw [hs]
  have e1 : paired nilO (linkJoin o g z s j) = true := decide_eq_true rfl
  simp only [serveOne,e1,if_true]
  change enter false o (min g (cost s j (sz y))) z y K = _
  rw [min_eq_right lt.le]

theorem supplier_reply (hs : serves w) (ih : ∀ a, a < g → Works w a)
    (h : Host w g D o A) (hg : g ≤ w.N) {S e : W} {a k : Nat}
    (hS : sz S ≤ w.N) (he : sz e ≤ w.N) (ha : a ≤ w.N) (hk : k ≤ w.N)
    (ht : t < g) (hb : interval t k < g) :
    Host w t (deep (interval t k) D) (linkReply o g S k e a)
      (reply (levels g) S k (cut g A) e a) := by
  have width := h.grow (z:=linkReply o g S k e a) ht hg
    (by simp only [linkReply,envUnit,sz]; omega)
  refine ⟨width,h.large.trans (deep_ge ..),?_⟩
  intro y K hy hr
  have u' := ask_size (o:=linkReply o g S k e a)
    (width.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))) (hy.trans (ht.le.trans hg)) hr
  have eq (i) : w.F i w.A (ask (linkReply o g S k e a) y K) =
      if a ≤ sz y ∧ sz e ≤ a then enter false o (min g (sz (child e a y)^k)) S (child e a y) K
      else ret K false := by
    rw [hs]
    have e1 : paired nilO (linkReply o g S k e a) = true := decide_eq_true rfl
    have e2 : paired nilO (p S (u k)) = true := decide_eq_true rfl
    simp only [serveOne,e1,if_true]
    change (if paired nilO (p S (u k)) then
      (if decide (a ≤ sz y) && decide (sz e ≤ a) then
        enter false o (min g (sz (child e a y)^k)) S (child e a y) K else ret K false) else _) = _
    simp only [e2,if_true,Bool.and_eq_true,decide_eq_true_eq]
  unfold reply
  split
  · rename_i c
    have le := replyFit (k:=k) c.2 c.1 hy
    have lt := le.trans_lt hb
    have size : sz (child e a y) ≤ w.N :=
      (childSize c.1 c.2).trans ((Nat.pow_le_pow_left (by omega : sz y ≤ t+2) _).trans
        ((grow (by omega : 2 ≤ t+2) (by omega : 8 ≤ 8*(k+1))).trans (hb.le.trans hg)))
    have fine := hr.less ((charge_mono le (Nat.le_refl D)).trans (Nat.le_succ _))
    have ans := normalized (m:=false) ih h lt hS size fine
    rw [Bool.and_false] at ans
    apply sameStep u' _ (ans.extend (charge_mono le (Nat.le_refl _)))
    intro i; change w.F i w.A (ask (linkReply o g S k e a) y K) = _; rw [eq,if_pos c,min_eq_right lt.le]
  · rename_i c
    apply sameStep u' _ immediate
    intro i; change w.F i w.A (ask (linkReply o g S k e a) y K) = _; rw [eq,if_neg c]

#print axioms supplier_join
#print axioms supplier_reply
end Cofinal.Tape.TM.StackVM

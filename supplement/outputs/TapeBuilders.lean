import TapeLiterals

/-! Unbounded mathematical expressions describe each successor. The
implementations saturate every run-time power before materializing it. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def goTo (m : Bool) (o : W) (g t : Nat) (e x K : W) :=
  if t < g then enter m o t e x K else ret K false
def gated (o : W) (g : Nat) (x K : W) :=
  if sz x ≤ g then ask o x K else ret K false
def doJoin (m : Bool) (o : W) (g : Nat) (x e : W) (i : Nat) (z s : W) (j : Nat) (K : W) :=
  let t := sz x^i
  if (t+1)*(cost s j t+1)<g then enter m (linkJoin o g z s j) t e x K else ret K false
def doCall (b : Bool) (o : W) (g : Nat) (x K : W) :=
  if b && decide (time x < g) then enter true o (time x) (l (l x)) (r (l x)) K else ret K false
def doPacket (o : W) (g : Nat) (x e : W) (i : Nat) (z : W) (j : Nat) (K : W) :=
  let q := pkt e x (sz x^i)
  if sz q < g ∧ sz q^j < g then enter false o (sz q^j) z q K else ret K false
def doReply (b : Bool) (o : W) (g : Nat) (x S : W) (k : Nat) (K : W) :=
  let e := l (l x)
  let a := num (r (l x))
  let w := r x
  let t := time (l w)
  if b ∧ valid a w ∧ (t+1)*(interval t k+1)<g then
    enter true (linkReply o g S k e a) t (l (l (l w))) (r (l (l w))) K
  else ret K false
def doOuter (o : W) (g : Nat) (S : W) (k a : Nat) (x K : W) :=
  let e := wrap S k
  let q := child e a x
  if sz q^k < g ∧ sz q < g then
    if a ≤ sz x ∧ sz e ≤ a then enter false o (sz q^k) S q K else ret K false
  else ret K false
def doIndex (B : Lang) (o : W) (g : Nat) (S : W) (k : Nat) (d x K : W) :=
  if paired nilO d then
    if decide (l d = u 0) && !(paired nilO (r d)) then
      if decide (num (r d) ≤ num (l x)) then doOuter o g S k (num (l x)) (r x) K else ret K false
    else if decide (sz x<g) then doOuter o g S k (selector B (r d) (sz x)) x K else ret K false
  else doOuter o g S k (num d) x K

variable {g o x e i z s j K S k a d : Fn} {m : Condition}

theorem goTo_ok (hm : Decides m) (ho : Realizes o) (hg : Realizes g)
    {t : Lang → W → Nat} (ht : Realizes (fun B w => u (min (num (g B w)) (t B w))))
    (he : Realizes e) (hx : Realizes x) (hK : Realizes K) :
    Realizes (fun B w => goTo (m B w) (o B w) (num (g B w)) (t B w) (e B w) (x B w) (K B w)) := by
  have v := Realizes.cond (ht.lt hg) (enter_ok hm ho ht he hx hK) (ret_ok hK (constDec false))
  convert v using 1
  funext B w
  generalize num (g B w) = G
  generalize t B w = T
  change goTo _ _ G T _ _ _ = if decide (min G T < G) then enter _ _ (min G T) _ _ _ else _
  by_cases b : T < G
  · rw [min_eq_right b.le]; simp only [goTo,b,decide_eq_true_eq,if_true]
  · rw [min_eq_left (by omega : G ≤ T)]; simp [goTo,b]

theorem gated_ok (ho : Realizes o) (hg : Realizes g) (hx : Realizes x) (hK : Realizes K) :
    Realizes (fun B w => gated (o B w) (num (g B w)) (x B w) (K B w)) := by
  have h := Realizes.cond ((sizeFn.comp hx).lessEq hg) (ask_ok ho hx hK) (ret_ok hK (constDec false))
  convert h using 1; funext B w
  unfold gated; simp only [decide_eq_true_eq]; rfl

theorem padGate_ok (ho : Realizes o) (hg : Realizes g) (hx : Realizes x) (ha : Realizes a)
    (hK : Realizes K) :
    Realizes (fun B w => gated (o B w) (num (g B w)) (pad (num (a B w)) (x B w)) (K B w)) := by
  have t := ((right.comp hx).add (constant (u 2))).capPow hg ha
  have v := gated_ok ho hg (hx.pair t) hK
  convert v using 1
  funext B w
  let G := num (g B w)
  let T := (num (r (x B w))+2)^num (a B w)
  change gated _ G (p _ (u T)) _ = gated _ G (p _ (u (min G T))) _
  by_cases b : T ≤ G
  · rw [min_eq_right b]
  · rw [min_eq_left (by omega : G ≤ T)]
    unfold gated; simp only [sz]; rw [if_neg (by omega),if_neg (by omega)]

theorem doJoin_ok (hm : Decides m) (ho : Realizes o) (hg : Realizes g)
    (hx : Realizes x) (he : Realizes e) (hi : Realizes i) (hz : Realizes z)
    (hs : Realizes s) (hj : Realizes j) (hK : Realizes K) :
    Realizes (fun B w => doJoin (m B w) (o B w) (num (g B w)) (x B w) (e B w) (num (i B w))
      (z B w) (s B w) (num (j B w)) (K B w)) := by
  have t := (sizeFn.comp hx).capPow hg hi
  have b := hg.capCost t hs hj
  have env := (ho.pair (numbered.comp hg)).pair
    ((constant (u 0)).pair (hz.pair (hs.pair (numbered.comp hj))))
  have test := ((incr.comp t).mul (incr.comp b)).lt hg
  have v := Realizes.cond test (enter_ok hm env t he hx hK) (ret_ok hK (constDec false))
  convert v using 1
  funext B w
  let G := num (g B w)
  let T := sz (x B w)^num (i B w)
  let J := num (j B w)
  let out := fun n => enter (m B w) (linkJoin (o B w) G (z B w) (s B w) J) n (e B w) (x B w) (K B w)
  change (if (T+1)*(cost (s B w) J T+1)<G then out T else ret (K B w) false) =
    (if decide ((min G T+1)*(min G (cost (s B w) J (min G T))+1)<G) then out (min G T) else ret (K B w) false)
  simp only [decide_eq_true_eq,product_cut]
  by_cases h : T ≤ G
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega : G ≤ T)]
    have := (prodgt T (cost (s B w) J T)).1
    have := (prodgt G (cost (s B w) J G)).1
    rw [if_neg (by omega),if_neg (by omega)]

theorem doCall_ok (hm : Decides m) (ho : Realizes o) (hg : Realizes g)
    (hx : Realizes x) (hK : Realizes K) :
    Realizes (fun B w => doCall (m B w) (o B w) (num (g B w)) (x B w) (K B w)) :=
  Realizes.cond (hm.conj ((right.comp hx).lt hg))
    (enter_ok (constDec true) ho (right.comp hx) (left.comp (left.comp hx)) (right.comp (left.comp hx)) hK)
    (ret_ok hK (constDec false))

theorem doPacket_ok (ho : Realizes o) (hg : Realizes g)
    (hx : Realizes x) (he : Realizes e) (hi : Realizes i) (hz : Realizes z)
    (hj : Realizes j) (hK : Realizes K) :
    Realizes (fun B w => doPacket (o B w) (num (g B w)) (x B w) (e B w) (num (i B w))
      (z B w) (num (j B w)) (K B w)) := by
  have t := (sizeFn.comp hx).capPow hg hi
  have q := (he.pair hx).pair t
  have a := goTo_ok (constDec false) ho hg ((sizeFn.comp q).capPow hg hj) hz q hK
  have v := Realizes.cond ((sizeFn.comp q).lt hg) a (ret_ok hK (constDec false))
  convert v using 1
  funext B w
  let G := num (g B w)
  let T := sz (x B w)^num (i B w)
  let Q := fun t => pkt (e B w) (x B w) t
  let J := num (j B w)
  change (if sz (Q T)<G ∧ sz (Q T)^J<G then enter false (o B w) (sz (Q T)^J) (z B w) (Q T) (K B w)
    else ret (K B w) false) = if decide (sz (Q (min G T))<G) then goTo false (o B w) G
      (sz (Q (min G T))^J) (z B w) (Q (min G T)) (K B w) else ret (K B w) false
  simp only [decide_eq_true_eq]
  by_cases h : T ≤ G
  · rw [min_eq_right h]; simp only [goTo,ite_and]
  · rw [min_eq_left (by omega : G ≤ T)]
    have a : ¬sz (Q T)<G := by simp only [Q,pkt,sz]; omega
    have b : ¬sz (Q G)<G := by simp only [Q,pkt,sz]; omega
    simp [a,b]


theorem doReply_ok (hm : Decides m) (ho : Realizes o) (hg : Realizes g)
    (hx : Realizes x) (hs : Realizes S) (hk : Realizes k) (hK : Realizes K) :
    Realizes (fun B w => doReply (m B w) (o B w) (num (g B w)) (x B w)
      (S B w) (num (k B w)) (K B w)) := by
  have e := left.comp (left.comp hx)
  have a := right.comp (left.comp hx)
  have q := left.comp (right.comp hx)
  have t := right.comp q
  have b := (t.add (constant (u 2))).capPow hg ((constant (u 8)).mul (incr.comp hk))
  have test₀ := ((incr.comp t).mul (incr.comp b)).lt hg
  have test := hm.conj ((valid_ok a (right.comp hx)).conj test₀)
  have env := (ho.pair (numbered.comp hg)).pair ((hs.pair (numbered.comp hk)).pair (e.pair (numbered.comp a)))
  have next := enter_ok (constDec true) env t (left.comp (left.comp q)) (right.comp (left.comp q)) hK
  have h := Realizes.cond test next (ret_ok hK (constDec false))
  convert h using 1
  funext B w
  let G := num (g B w)
  let X := x B w
  let t' := time (l (r X))
  let k' := num (k B w)
  let a' := num (r (l X))
  let val := enter true (linkReply (o B w) G (S B w) k' (l (l X)) a')
    t' (l (l (l (r X)))) (r (l (l (r X)))) (K B w)
  change (if m B w ∧ valid a' (r X) ∧ (t'+1)*(interval t' k'+1)<G then val else ret (K B w) false) =
    if m B w && (decide (valid a' (r X)) && decide ((t'+1)*(min G (interval t' k')+1)<G))
    then val else ret (K B w) false
  simp only [Bool.and_eq_true,decide_eq_true_eq,product_cut]

theorem doOuter_ok (ho : Realizes o) (hg : Realizes g) (hs : Realizes S)
    (hk : Realizes k) (ha : Realizes a) (hx : Realizes x) (hK : Realizes K) :
    Realizes (fun B w => doOuter (o B w) (num (g B w)) (S B w)
      (num (k B w)) (num (a B w)) (x B w) (K B w)) := by
  have e := (constant (u 7)).pair (hs.pair (numbered.comp hk))
  have q := variable_child e ha hx
  have t := (sizeFn.comp q).capPow hg hk
  have pay := (t.lt hg).conj ((sizeFn.comp q).lt hg)
  have test := (ha.lessEq (sizeFn.comp hx)).conj ((sizeFn.comp e).lessEq ha)
  have no := ret_ok hK (constDec false)
  have h := Realizes.cond pay (Realizes.cond test (enter_ok (constDec false) ho t hs q hK) no) no
  convert h using 1
  funext B w
  let G := num (g B w)
  let a' := num (a B w)
  let E := wrap (S B w) (num (k B w))
  let Q := child E a' (x B w)
  let T := sz Q ^ num (k B w)
  let yes := fun t => if a' ≤ sz (x B w) ∧ sz E ≤ a' then
    enter false (o B w) t (S B w) Q (K B w) else ret (K B w) false
  change (if T<G ∧ sz Q<G then yes T else ret (K B w) false) =
    if decide (min G T<G) && decide (sz Q<G) then
      (if decide (a' ≤ sz (x B w)) && decide (sz E ≤ a') then
        enter false (o B w) (min G T) (S B w) Q (K B w) else ret (K B w) false) else ret (K B w) false
  simp only [Bool.and_eq_true,decide_eq_true_eq,min_lt_iff,lt_self_iff_false,false_or]
  split
  · rename_i h; rw [min_eq_right h.1.le]
  · rfl

theorem same_fn {f g : Fn} (hf : Realizes f) (h : ∀ A w, f A w = g A w) : Realizes g := by
  have he : f = g := funext fun A => funext (h A)
  rw [← he]; exact hf

theorem doIndex_ok (ho : Realizes o) (hg : Realizes g) (hs : Realizes S)
    (hk : Realizes k) (hd : Realizes d) (hx : Realizes x) (hK : Realizes K) :
    Realizes (fun B w => doIndex B (o B w) (num (g B w)) (S B w)
      (num (k B w)) (d B w) (x B w) (K B w)) := by
  have no := ret_ok hK (constDec false)
  have a := left.comp hx
  have v := select_fn (right.comp hd) (sizeFn.comp hx)
  have u' := (zeroQ.on (left.comp hd)).conj (paired_ok.on (right.comp hd)).neg
  unfold doIndex
  have f := Realizes.cond (paired_ok.on hd)
    (Realizes.cond u' (Realizes.cond ((right.comp hd).lessEq a)
      (doOuter_ok ho hg hs hk a (right.comp hx) hK) no)
      (Realizes.cond ((sizeFn.comp hx).lt hg) (doOuter_ok ho hg hs hk v hx hK) no))
    (doOuter_ok ho hg hs hk hd hx hK)
  refine same_fn f ?_
  intro A w
  simp only [show ∀ n, num (u n) = n from fun _ => rfl]
  rfl
end Cofinal.Tape.TM.StackVM

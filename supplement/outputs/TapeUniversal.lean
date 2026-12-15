import TapeController

/-! A single conventional machine interprets an input table (including
out-of-table jumps) at the exact unary clock in its input. The program
text is a run-time value. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def record (e : W) (G t pc : Nat) (a b : W) :=
  p (p e (u G)) (p (p (u t) (u pc)) (p a b))

def dispatch (bit : Bool) (A : Lang) (e : W) (G t : Nat) (a b : W) (j k op : Nat) : W :=
  let next := record e G t
  if decide (op=0) then u 0 else
  if decide (op=1) then u 1 else
  if decide (op=2) then next j b a else
  if decide (op=3) then next j (p (u k) a) b else
  if decide (op=4) then next j (r a) (p (l a) b) else
  if decide (op=5) then next j (l a) (p (r a) b) else
  if decide (op=6) then next j (p (l b) a) (r b) else
  if decide (op=7) then
    if decide (l a = u 0) then next j a b else next k a b
  else if decide (op=8) then
    if cut G A a then next j a b else next k a b
  else if decide (op=9) then
    if bit then next k a b else next j a b
  else if decide (op=10) then
    if decide (a = u 0) then next j a b else next k a b
  else if decide (op=11) then next j (u (num a - 1)) b else
  if decide (op=12) then next j (u (num a + 1)) b else
  if decide (op=13) then next j (p a (l b)) (r b) else
  if decide (op=14) then next j (r a) b else
  if decide (a = p (l a) (r a)) then next j a b else next k a b

variable {e g t a b j k op : Fn}
theorem record_ok (he : Realizes e) (hg : Realizes g) (ht : Realizes t)
    (hj : Realizes j) (ha : Realizes a) (hb : Realizes b) :
    Realizes (fun A x => record (e A x) (num (g A x)) (num (t A x)) (num (j A x))
      (a A x) (b A x)) :=
  (he.pair (numbered.comp hg)).pair
    (((numbered.comp ht).pair (numbered.comp hj)).pair (ha.pair hb))
theorem dispatch_ok {B : Lang → W → Lang} (q : Decides (fun A x => B A x (a A x))) (bit : Bool) (he : Realizes e) (hg : Realizes g) (ht : Realizes t)
    (ha : Realizes a) (hb : Realizes b) (hj : Realizes j) (hk : Realizes k)
    (ho : Realizes op) :
    Realizes (fun A x => dispatch bit (B A x) (e A x) (num (g A x)) (num (t A x)) (a A x)
      (b A x) (num (j A x)) (num (k A x)) (num (op A x))) := by
  have guarded : Decides (fun A x => cut (num (g A x)) (B A x) (a A x)) := by
    have h := ((sizeFn.comp ha).lessEq hg).conj q
    convert h using 1
    funext A x
    change (if sz (a A x) ≤ num (g A x) then B A x (a A x) else false) =
      (decide (sz (a A x) ≤ num (g A x)) && B A x (a A x))
    split <;> rename_i e1 <;> simp [e1]
  have nj := record_ok he hg ht hj ha hb
  have nk := record_ok he hg ht hk ha hb
  have bitOK : Decides (fun _ _ => bit) :=
    ⟨leave bit.toNat,1,fun A s => (jump A _ _).weaken (by rw [Nat.pow_one]; have := vol_two s; omega)⟩
  have la := left.comp ha
  have lb := left.comp hb
  have ra := right.comp ha
  have rb := right.comp hb
  have t0 := Realizes.cond (ho.numIs 0) (constant (u 0)) <|
    Realizes.cond (ho.numIs 1) (constant (u 1)) <|
    Realizes.cond (ho.numIs 2) (record_ok he hg ht hj hb ha) <|
    Realizes.cond (ho.numIs 3) (record_ok he hg ht hj ((numbered.comp hk).pair ha) hb) <|
    Realizes.cond (ho.numIs 4) (record_ok he hg ht hj ra (la.pair hb)) <|
    Realizes.cond (ho.numIs 5) (record_ok he hg ht hj la (ra.pair hb)) <|
    Realizes.cond (ho.numIs 6) (record_ok he hg ht hj (lb.pair ha) rb) <|
    Realizes.cond (ho.numIs 7) (Realizes.cond (zeroQ.on la) nj nk) <|
    Realizes.cond (ho.numIs 8) (Realizes.cond guarded nj nk) <|
    Realizes.cond (ho.numIs 9) (Realizes.cond bitOK nk nj) <|
    Realizes.cond (ho.numIs 10) (Realizes.cond (zeroQ.on ha) nj nk) <|
    Realizes.cond (ho.numIs 11) (record_ok he hg ht hj (decr.comp ha) hb) <|
    Realizes.cond (ho.numIs 12) (record_ok he hg ht hj (incr.comp ha) hb) <|
    Realizes.cond (ho.numIs 13) (record_ok he hg ht hj (ha.pair lb) rb) <|
    Realizes.cond (ho.numIs 14) (record_ok he hg ht hj ra hb) <|
    Realizes.cond (pairQ.on ha) nj nk
  exact t0

def universalStep (bit : Bool) : Fn := fun A w =>
  let e := l (l w)
  let g := num (r (l w))
  let t := num (l (l (r w)))
  let pc := num (r (l (r w)))
  let z := fetch pc e
  if decide (t=0) then u 0 else dispatch bit A e g (t-1) (l (r (r w))) (r (r (r w)))
    (num (l (r z))) (num (r (r z))) (num (l z))

theorem locatedStep {B : Lang → W → Lang} {w : Fn}
    (q : Decides (fun A x => B A x (l (r (r (w A x)))))) (ini : Realizes w) (bit : Bool) :
    Realizes (fun A x => universalStep bit (B A x) (w A x)) := by
  have he := left.comp (left.comp ini)
  have hg := right.comp (left.comp ini)
  have ht := left.comp (left.comp (right.comp ini))
  have hp := right.comp (left.comp (right.comp ini))
  have hf := fetch_ok.comp (hp.pair he)
  have hw := right.comp (right.comp ini)
  have t0 := Realizes.cond (ht.numIs 0) (constant (u 0)) <|
    dispatch_ok (B:=B) (a:=fun A x => l (r (r (w A x)))) q bit he hg (decr.comp ht) (left.comp hw) (right.comp hw)
      (left.comp (right.comp hf)) (right.comp (right.comp hf)) (left.comp hf)
  exact t0


theorem suppliedStep {B : Lang → Lang} (q : Decides B) (bit : Bool) :
    Realizes (fun A x => universalStep bit (B A) x) :=
  locatedStep (B:=fun A _ => B A) (w:=fun _ x => x) (q.on (left.comp (right.comp right))) ident bit

theorem universalStep_ok (bit : Bool) : Realizes (universalStep bit) := suppliedStep queryQ bit

def outcome (bit : Bool) (A : Lang) (N : Nat → W → W → Bool)
    (a b : W) (j k op : Nat) : Bool :=
  if op=9 then N (if bit then k else j) a b else one false A N a b j k op

theorem merge (d : Bool) (A : Lang) (N : Nat → W → W → Bool)
    (a b : W) (j k op : Nat) :
    (outcome false A N a b j k op || (d && outcome true A N a b j k op)) =
      one d A N a b j k op := by
  have absorb (b : Bool) : (b || (d && b))=b := by cases b <;> simp
  match op with
  | 9 => rfl
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 14 | _+15 =>
    exact absorb _

theorem dispatch_path (A : Lang) (d : Bool) (e : W) (G t B n : Nat)
    (N : Nat → W → W → Bool) (a b : W) (j k op : Nat) (hj : j ≤ sz e) (hk : k ≤ sz e)
    (ih : ∀ (i : Nat) (x y : W), i ≤ sz e → sz x+sz y ≤ sz a+sz b+sz e+2 →
      Path universalStep A d B n (record e G t i x y) (N i x y)) (bit : Bool) :
    Path universalStep A d B n (dispatch bit A e G t a b j k op)
      (outcome bit (cut G A) N a b j k op) := by
  have h1 := split_size a; have h2 := split_size b; have h3 := small a
  have y := ih j a b hj (by omega)
  have z := ih k a b hk (by omega)
  match op with
  | 0 => exact .done n false
  | 1 => exact .done n true
  | 2 => exact ih j b a hj (by omega)
  | 3 => exact ih j (p (u k) a) b hj (by simp only [sz];omega)
  | 4 => exact ih j (r a) (p (l a) b) hj (by simp only [sz];omega)
  | 5 => exact ih j (l a) (p (r a) b) hj (by simp only [sz];omega)
  | 6 => exact ih j (p (l b) a) (r b) hj (by simp only [sz];omega)
  | 7 =>
    by_cases h : l a=u 0
    · simpa [dispatch,outcome,one,h] using y
    · simpa [dispatch,outcome,one,h] using z
  | 8 =>
    cases h : cut G A a with
    | true => simpa [dispatch,outcome,one,h] using y
    | false => simpa [dispatch,outcome,one,h] using z
  | 9 => cases bit; exact y; exact z
  | 10 =>
    by_cases h : a=u 0
    · simpa [dispatch,outcome,one,h] using y
    · simpa [dispatch,outcome,one,h] using z
  | 11 => exact ih j (u (num a-1)) b hj (by simp only [sz];omega)
  | 12 => exact ih j (u (num a+1)) b hj (by simp only [sz];omega)
  | 13 => exact ih j (p a (l b)) (r b) hj (by simp only [sz];omega)
  | 14 => exact ih j (r a) b hj (by omega)
  | m+15 =>
    have e1 : (a=p (l a) (r a)) ∨ ¬(a=p (l a) (r a)) := Classical.em _
    change Path universalStep A d B n
      (if decide (a=p (l a) (r a)) then record e G t j a b else record e G t k a b)
      (N (if a=p (l a) (r a) then j else k) a b)
    rcases e1 with h|h
    · rw [if_pos (decide_eq_true h),if_pos h]; exact y
    · rw [if_neg (by simp only [decide_eq_true_eq,h,not_false_eq_true]),if_neg h]; exact z

def footprint (e : W) (G t : Nat) (a b : W) :=
  sz a+sz b+(sz e+2)*t + (2*sz e+2*G+6)
theorem universal_path (A : Lang) (d : Bool) (e : W) (G t pc : Nat)
    (a b : W) (B n : Nat) (hp : pc ≤ sz e) (ht : t ≤ G)
    (hs : footprint e G t a b ≤ B) (hn : t < n) :
    Path universalStep A d B n (record e G t pc a b) (raw d e (cut G A) t pc a b) := by
  induction t generalizing pc a b n with
  | zero =>
    have hv : sz (record e G 0 pc a b) ≤ B := by
      simp only [record,sz] ; unfold footprint at hs; omega
    cases n with
    | zero => omega
    | succ n =>
      have h0 := Path.fork (F:=universalStep) (A:=A) (d:=d) (v:=false) (w:=false) hv (.done n false) (.done n false)
      rw [Bool.and_false] at h0; exact h0
  | succ t ih =>
    unfold footprint at hs
    rw [Nat.mul_succ] at hs
    have hv : sz (record e G (t+1) pc a b) ≤ B := by simp only [record,sz]; omega
    cases n with
    | zero => omega
    | succ n =>
      have hh := fetch_le e pc
      have h1 := small (fetch pc e)
      have h2 := small (r (fetch pc e))
      have h3 := small (l (r (fetch pc e)))
      have h4 := small (r (r (fetch pc e)))
      have sub (i : Nat) (x y : W) (hi : i ≤ sz e)
          (hb : sz x+sz y ≤ sz a+sz b+sz e+2) :=
        ih i x y n hi (by omega) (by unfold footprint;omega) (by omega)
      have h := dispatch_path A d e G t B n (raw d e (cut G A) t) a b
        (num (l (r (fetch pc e)))) (num (r (r (fetch pc e)))) (num (l (fetch pc e)))
        (by omega) (by omega) sub
      rw [raw_succ,← merge]
      exact Path.fork hv (h false) (h true)


def initial : Fn := fun _ w =>
  record (l (l w)) (time w) (time w) 0 (r (l w)) (u 0)
def boundedTable (A : Lang) (d : Bool) (w : W) :=
  raw d (l (l w)) (cut (time w) A) (time w) 0 (r (l w)) (u 0)
theorem initial_ok : Realizes initial := by
  have q := record_ok (left.comp left) right right (constant (u 0)) (right.comp left) (constant (u 0))
  exact q
theorem packet_footprint (w : W) :
    footprint (l (l w)) (time w) (time w) (r (l w)) (u 0) ≤ sz w^12 ∧ time w < sz w^12 := by
  have hw := two w
  have h1 := small w; have h2 := small (l w); have h3 := small (r w)
  have h4 : (sz (l (l w))+2)*time w ≤ (sz w+2)*sz w := by
    unfold time; exact Nat.mul_le_mul (by omega) (by omega)
  have h5 : sz w ≤ sz w*sz w := Nat.le_mul_of_pos_right _ (by omega)
  have hi := prod_pow (const_pow hw 10) (show sz w*sz w ≤ sz w^2 by rw [Nat.pow_two])
  have h6 := Nat.mul_le_mul_right (sz w) hw
  change 10*(sz w * sz w) ≤ sz w^12 at hi
  rw [Nat.add_mul (sz w) 2] at h4
  unfold footprint time; unfold time at h4
  simp only [sz]; constructor <;> omega
theorem packet_path (A : Lang) (d : Bool) (w : W) :
    Path universalStep A d (sz w^12) (sz w^12) (initial A w) (boundedTable A d w) :=
  universal_path A d _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.le_refl _)
    (packet_footprint w).1 (packet_footprint w).2
theorem universal_table :
    ∃ (M : Machine 8) (k : Nat), ∀ A d w,
      eval M A d (sz w^k) (start 8 w) = some (boundedTable A d w) :=
  controller initial_ok universalStep_ok 12 packet_path
theorem universal_vm_table :
    ∃ (M : Machine 8) (k : Nat), ∀ A d a b e x t,
      eval M A d (sz (pkt (p (p a b) e) x t)^k) (start 8 (pkt (p (p a b) e) x t)) =
        some (run t d (p (p a b) e) A x) := by
  obtain ⟨M,k,h⟩ := universal_table
  exact ⟨M,k,fun A d a b e x t => h A d (pkt (p (p a b) e) x t)⟩
#print axioms universal_table
#print axioms universal_vm_table
end Cofinal.Tape.TM

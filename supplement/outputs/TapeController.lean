import TapeLoops

/-! A finite tape controller for an iterative, oracle-dependent transition
function with an explicit cost and space certificate. Pair states continue,
unary 0 and 1 halt. A choice precedes each transition. -/
namespace Cofinal.Tape.TM
open W Letter
set_option autoImplicit false
set_option maxHeartbeats 1400000

inductive Path (F : Bool → Fn) (A : Lang) (d : Bool) (B : Nat) : Nat → W → Bool → Prop where
  | done (t : Nat) (v : Bool) : Path F A d B t (u v.toNat) v
  | fork {t a b v w} : sz (p a b) ≤ B →
      Path F A d B t (F false A (p a b)) v →
      Path F A d B t (F true A (p a b)) w →
      Path F A d B (t+1) (p a b) (v || (d && w))

def linkAt (c v : Code) (j : Nat) :=
  link c v (fun i pc f => if i=j then pc else f i)
def twins (c v : Code) :=
  linkAt (linkAt (choose 0 1) (go c 2) 0) (go v 2) 1
def spin (c v : Code) :=
  adjust (link (linkAt (linkAt (peek 0) (stop false) 1) (stop true) 2) (twins c v)
    (fun _ pc _ => pc)) (fun pc _ _ => pc)
def point (x : W) := regs x (u 0) 0 0

variable {M : Machine 8} {pc : Nat} {f : Nat → Nat} {c v : Code}
theorem spin_done (h : At M pc f (spin c v)) (A : Lang) (d b : Bool) (w : Store 8)
    (V : Represents (point (u b.toNat)).data w) (g : Nat) (G : 5 ≤ g) :
    eval M A d g (config pc (point (u b.toNat)).data w) = some b := by
  have head := (At.under h).prev
  obtain ⟨k,z,hk,_,e⟩ := peek_ok A (point (u b.toNat)).data 0 M pc _ head.prev.prev d w V g
    (by omega)
  cases b with
  | false => exact e.trans (halt head.prev.next A d _ z k (by omega))
  | true => exact e.trans (halt head.next A d _ z k (by omega))

theorem twins_ok (h : At M pc f (twins c v)) (A : Lang) (d : Bool)
    (s : Bank) (v1 v2 : Bool) (w : Store 8) (g : Nat)
    (l : eval M A d g (config (pc+(choose (n:=8) 0 1).len) s.data w) = some v1)
    (r : eval M A d g (config (pc+(linkAt (choose 0 1) (go c 2) 0).len) s.data w) = some v2) :
    eval M A d (g+1) (config pc s.data w) = some (v1 || (d && v2)) := by
  rw [eval,show (config pc s.data w).pc=pc from rfl,firstSlot (At.prev (At.prev h))]
  simp only [config,linkAt,choose] at l r
  simp only [tick,config,if_pos rfl,Nat.one_ne_zero,if_false,if_true,l,r]
  cases d <;> simp [l,r]

def unitCost (B i j : Nat) := 8+4*((B+2)^i+(B+2)^j)
theorem path_ok {F : Bool → Fn} (i j : Nat) (A : Lang) (d : Bool) (B : Nat)
    (hc : ∀ x, Step A c (point x) 0 (point (F false A x)) ((sz x+2)^i))
    (hv : ∀ x, Step A v (point x) 0 (point (F true A x)) ((sz x+2)^j))
    (h : At M pc f (spin c v))
    {t : Nat} {x : W} {b : Bool} (r : Path F A d B t x b)
    (w : Store 8) (V : Represents (point x).data w) (g : Nat)
    (G : unitCost B i j*(t+1) ≤ g) :
    eval M A d g (config pc (point x).data w) = some b := by
  have h5 : 5 ≤ unitCost B i j := by unfold unitCost; omega
  induction r generalizing w g with
  | done t b =>
    exact spin_done h A d b w V g (h5.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans G))
  | @fork t a b u1 u2 limit _ _ ih1 ih2 =>
    rw [Nat.mul_succ] at G
    let s := point (p a b)
    have head := (At.under h).prev
    have body := (At.under h).next
    obtain ⟨g',w',hg',hw',e⟩ := peek_ok A s.data 0 M pc _ head.prev.prev d w V g (by omega)
    cases g' with
    | zero => omega
    | succ k =>
      have a1 := Nat.pow_le_pow_left (Nat.add_le_add_right limit 2) i
      have a2 := Nat.pow_le_pow_left (Nat.add_le_add_right limit 2) j
      have rem : unitCost B i j*(t+1)+4*((sz (p a b)+2)^i+(sz (p a b)+2)^j) ≤ k := by
        generalize unitCost B i j*(t+1) = u' at G ⊢
        unfold unitCost at G; omega
      obtain ⟨m1,z1,hm1,hz1,e1⟩ := hc (p a b) M _ _ (At.under body.prev.next)
        d w' hw' k (by omega)
      obtain ⟨m2,z2,hm2,hz2,e2⟩ := hv (p a b) M _ _ (At.under body.next)
        d w' hw' k (by omega)
      exact e.trans (twins_ok body A d s u1 u2 w' k
        (e1.trans (ih1 z1 hz1 m1 (by omega))) (e2.trans (ih2 z2 hz2 m2 (by omega))))

def load : Code := setUp ;;ₘ clear 7 ;;ₘ pop 5
theorem load_ok (A : Lang) (x : W) :
    Step A load (init x) 0 (point x) (8*sz x+10) := by
  have h := clear_ok A (counting x 1 0) 7 (xs:=marks (sz x)) rfl
  rw [marks_len] at h
  have u' := del A ((counting x 1 0).put 7 []) 5 (x:=zero) (xs:=[]) rfl
  exact ((setUp_ok A x).andThen (h.andThen u')).weaken (by omega)

def store (c : Code) : Machine 8 := (List.range c.len).map (c.emit 0 (fun _ => 0))
theorem stored (c : Code) : At (store c) 0 (fun _ => 0) c := by
  intro i h; unfold instr store; simp only [Nat.zero_add,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_range] using h),List.getElem_range]
  rfl

theorem controller_on {Q : Lang → W → Prop} {F : Bool → Fn} {I : Fn} {L : Lang → Bool → Lang}
    (start_ok : Realizes I) (next_ok : ∀ b, Realizes (F b)) (k : Nat)
    (paths : ∀ A d x, Q A x → Path F A d (sz x^k) (sz x^k) (I A x) (L A d x)) :
    ∃ (M : Machine 8) (m : Nat), ∀ A d x, Q A x →
      eval M A d (sz x^m) (start 8 x) = some (L A d x) := by
  obtain ⟨s,l,hs⟩ := start_ok
  obtain ⟨c,i,hc⟩ := next_ok false
  obtain ⟨v,j,hv⟩ := next_ok true
  let a := k+2+1
  let b := a*i+a*j+1
  let p := 8+(4+b)+1
  let q := p+(k+1+1)
  let r := 4+((8+1+10+1)+(3*l)+1)
  refine ⟨store (load ;;ₘ s ;;ₘ spin c v),r+q+1,fun A d x hq => ?_⟩
  have n := two x
  have base : sz x^k+2 ≤ sz x^a := sum_pow n (Nat.le_refl _) (const_pow n 2)
  have pos : sz x^k+1 ≤ sz x^(k+1+1) := sum_pow n (Nat.le_refl _) (const_pow n 1)
  have us : (sz x^k+2)^i+(sz x^k+2)^j ≤ sz x^b :=
    sum_pow n (iter_pow base) (iter_pow base)
  have uk : unitCost (sz x^k) i j ≤ sz x^p :=
    sum_pow n (const_pow n 8) (prod_pow (const_pow n 4) us)
  have size : sz x+2 ≤ sz x^3 := sum_pow n (by rw [Nat.pow_one]) (by rw [Nat.pow_one]; exact n)
  have loadBound : 4*((8*sz x+10)+(sz x+2)^l) ≤ sz x^r :=
    prod_pow (const_pow n 4) (sum_pow n (linear_pow n 8 10 (Nat.le_refl _)) (iter_pow size))
  have totalBound := sum_pow n loadBound (show unitCost (sz x^k) i j*(sz x^k+1) ≤ sz x^q
    from prod_pow uk pos)
  have h := stored (load ;;ₘ s ;;ₘ spin c v)
  obtain ⟨g,w,hg,hw,e⟩ := load_ok A x _ 0 _ h.prev d _ (blank_ok x)
    (sz x^(r+q+1)) (by omega)
  have st : Step A s (point x) 0 (point (I A x)) ((sz x+2)^l) := (hs A (x,u 0)).1
  obtain ⟨m,z,hm,hz,eq⟩ := st _ _ _ h.next.prev d w hw g (by omega)
  exact e.trans (eq.trans (path_ok i j A d (sz x^k) (fun x => (hc A (x,u 0)).1)
    (fun x => (hv A (x,u 0)).1) h.next.next (paths A d x hq) z hz m (by omega)))

theorem controller {F : Bool → Fn} {I : Fn} {L : Lang → Bool → Lang}
    (start_ok : Realizes I) (next_ok : ∀ b, Realizes (F b)) (k : Nat)
    (paths : ∀ A d x, Path F A d (sz x^k) (sz x^k) (I A x) (L A d x)) :
    ∃ (M : Machine 8) (m : Nat), ∀ A d x,
      eval M A d (sz x^m) (start 8 x) = some (L A d x) := by
  obtain ⟨M,j,e⟩ := controller_on (Q:=fun _ _ => True) (L:=L) start_ok next_ok k (fun A d x _ => paths A d x)
  exact ⟨M,j,fun A d x => e A d x trivial⟩
end Cofinal.Tape.TM

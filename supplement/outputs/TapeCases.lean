import TapeAction

/-! Clock induction for the unbounded instruction set. Every activated
child is strictly smaller, including replacements of the oracle. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

structure Ready (w : World) (g D : Nat) (A : Lang) (o x K : W) : Prop where
  driver : w.F = advance
  enough : Enough w.A g
  ih : ∀ t, t < g → Works w t
  host : Host w g D o A
  clock : g ≤ w.N
  input : sz x ≤ w.N
  room : Room w K (charge g D)

def rem (g D : Nat) := charge g D - 1
theorem rem_add (g D : Nat) : rem g D+1 = charge g D := by
  unfold rem charge; rw [Nat.succ_mul]; omega
def Correct (w : World) (m : Bool) (o : W) (g D : Nat) (A : Lang) (x K c : W)
    (tag : Nat) :=
  sz c ≤ w.N → classify c=tag →
    Returns w K m (charge g D) (enter m o g c x K) (run g (w.d && m) c A x)
variable {w : World} {m : Bool} {g D t tag : Nat} {A : Lang} {o x K c z : W} {b : Bool}
theorem Ready.space (h : Ready w g D A o x K) (m : Bool) (he : sz c ≤ w.N) :
    sz (enter m o g c x K) ≤ w.B := by
  have r := h.room
  rw [← rem_add] at r
  apply r.here
  have := h.host.width; have := bit_bound m; have := h.clock; have := h.input
  change 2+(sz (u m.toNat)+sz o+(sz c+sz x+(g+2))+sz K) ≤ _
  unfold allowance;omega

theorem Ready.exactCase (h : Ready w g D A o x K) (hc : sz c ≤ w.N) (ht : classify c=tag)
    (s : ∀ i, act w.A i m o g c x K tag = z)
    (q : Returns w K m (rem g D) z b) :
    Returns w K m (charge g D) (enter m o g c x K) b := by
  rw [← rem_add]
  apply sameStep (h.space m hc) _ q
  intro i
  change w.F i w.A (enter m o g c x K) = _
  rw [h.driver,advance_enter,ht,s]

theorem Ready.ndCase (h : Ready w g D A o x K) (hc : sz c ≤ w.N) (ht : classify c=tag)
    (s : ∀ i, act w.A i m o g c x K tag = if m && i then z else ret K false)
    (q : Returns w K true (rem g D) z b) :
    Returns w K m (charge g D) (enter m o g c x K) ((w.d && m) && b) := by
  let f := fun i => i && b
  have step : ∀ i, Returns w K m (rem g D) (w.F i w.A (enter m o g c x K)) (f (m && i)) := by
    intro i
    rw [h.driver,advance_enter,ht,s]
    cases m <;> cases i
    · exact immediate
    · exact immediate
    · exact immediate
    · exact q
  have a := branchStep (f:=f) (h.space m hc) step
  simp only [f,Bool.false_and,Bool.true_and,Bool.false_or,rem_add] at a
  exact a
theorem Ready.call (h : Ready w g D A o x K) (lt : t < g)
    (he : sz c ≤ w.N) (hy : sz z ≤ w.N) :
    Returns w K m (rem g D) (enter m o t c z K) (levels g t (w.d && m) c (cut g A) z) := by
  have a := charge_lt (D:=D) lt
  exact (normalized h.ih h.host lt he hy (h.room.less (by omega))).extend (by unfold rem;omega)
theorem Ready.det (h : Ready w g D A o x K) (lt : t < g)
    (he : sz c ≤ w.N) (hy : sz z ≤ w.N) :
    Returns w K m (rem g D) (enter false o t c z K) (levels g t false c (cut g A) z) := by
  have a := h.call (m:=false) lt he hy
  rw [Bool.and_false] at a; exact a.hide
theorem Ready.gate (h : Ready w g D A o x K) (y : W) :
    Returns w K m (rem g D) (gated o g y K) (cut g A y) := by
  unfold gated cut; split
  · rename_i a
    have p : D ≤ rem g D := by unfold rem charge; rw [Nat.succ_mul]; omega
    exact ((h.host.query y K a (h.room.less (by unfold rem at p;omega))).extend p).hide
  · exact immediate

theorem Ready.outer (h : Ready w g D A o x K) {S : W} (hs : sz S ≤ w.N)
    (k a : Nat) (y : W) :
    Returns w K m (rem g D) (doOuter o g S k a y K) (Cofinal.outer (levels g) g (cut g A) S k a y) := by
  simp only [doOuter,Cofinal.outer,reply]
  split
  · rename_i g1
    split
    · exact h.det g1.1 hs (g1.2.le.trans h.clock)
    · exact immediate
  · exact immediate

theorem Ready.tag8 (h : Ready w g D A o x K) (m : Bool) (S : W) (k : Nat) (d : W) :
    Correct w m o g D A x K (p (u 8) (p (p S (u k)) d)) 8 := by
  intro hc ht
  have hs : sz S ≤ w.N := by simp only [sz] at hc;omega
  apply h.exactCase hc ht (z:=doIndex w.A o g S k d x K) (fun _ => rfl)
  match d with
  | u a => exact h.outer hs k a x
  | p (u 0) (u a) =>
    simp [doIndex,paired,l,r,num,run,body]
    split <;> rename_i hc' <;> simp [hc']
    · exact h.outer hs k _ _
    · exact immediate
  | p (u (_+1)) _ | p (p _ _) _ | p (u 0) (p _ _) =>
    simp [doIndex,paired,l,r,run,body]
    split <;> rename_i lt <;> simp [lt]
    · rw [select_levels w.A _ lt.le (h.enough.down lt.le)]
      exact h.outer hs k _ _
    · exact immediate


theorem Ready.tag3 (h : Ready w g D A o x K) (m : Bool) (e : W) (i : Nat) (z s : W) (j : Nat) :
    Correct w m o g D A x K (p (u 3) (p (p e (u i)) (p z (p s (u j))))) 3 := by
  intro hc ht
  apply h.exactCase hc ht (z:=doJoin m o g x e i z s j K) (fun _ => rfl)
  change Returns _ _ _ _ _ (joinRun (levels g) g (w.d && m) (cut g A) x e i z s j)
  simp only [doJoin,joinRun]
  split
  · rename_i lt
    let t := sz x^i
    let b := cost s j t
    have t0 := (prodgt t b).1.trans lt
    have b0 := (prodgt t b).2.trans lt
    have big : 5*(t+1) ≤ D := (Nat.mul_le_mul_left 5 (Nat.succ_le_succ
      (t0.le.trans h.clock))).trans h.host.large
    have room : charge t (deep b D) ≤ rem g D := by
      have hh : charge t (deep b D)+1 ≤ charge g D := charge_join lt big
      unfold rem; omega
    simp only [sz] at hc
    have supplier := supplier_join (advance_serves h.driver) h.ih h.host h.clock
      (z:=z) (s:=s) (j:=j) (by omega) (by omega) (by omega) t0 b0
    rw [lower t0]
    exact (h.ih t t0 m _ _ _ e x K supplier (by omega) h.input
      (h.room.less (room.trans (Nat.sub_le ..)))).extend room
  · exact immediate

theorem Ready.tag4 (h : Ready w g D A o x K) (m : Bool) (e : W) :
    Correct w m o g D A x K (p (u 4) e) 4 := by
  intro hc ht
  let a := l (l x)
  let b := r (l x)
  let v := if time x < g then levels g (time x) (w.d && true) a (cut g A) b else false
  have eq : run g (w.d && m) (p (u 4) e) A x = ((w.d && m) && v) := by
    dsimp only [v,a,b]
    cases w.d <;> cases m <;> simp [run,body,K0]
  rw [eq]
  apply h.ndCase hc ht (z:=doCall true o g x K)
  · intro i; cases m <;> cases i <;> rfl
  · have u' := small x; have := small (l x); have := h.input
    simp only [doCall,Bool.true_and,decide_eq_true_eq,v]
    split
    · rename_i t
      exact h.call t (by omega) (by omega)
    · exact immediate

theorem Ready.tag7 (h : Ready w g D A o x K) (m : Bool) (S : W) (k : Nat) :
    Correct w m o g D A x K (p (u 7) (p S (u k))) 7 := by
  intro hc ht
  let e := l (l x)
  let a := num (r (l x))
  let y := r x
  let t := time (l y)
  let b := interval t k
  let Q := reply (levels g) S k (cut g A) e a
  let v := if valid a y ∧ (t+1)*(b+1)<g then
    levels g t (w.d && true) (l (l (l y))) Q (r (l (l y))) else false
  have eq : run g (w.d && m) (p (u 7) (p S (u k))) A x = ((w.d && m) && v) := by
    dsimp only [v,t,b,Q,e,a,y]
    cases w.d <;> cases m <;> simp [run,body,K0]
  rw [eq]
  apply h.ndCase hc ht (z:=doReply true o g x S k K)
  · intro i
    change doReply (m && i) o g x S k K = _
    cases m <;> cases i <;> simp [doReply]
  · dsimp only [v]
    change Returns w K true (rem g D)
      (if true = true ∧ valid a y ∧ (t+1)*(b+1)<g then
        enter true (linkReply o g S k e a) t (l (l (l y))) (r (l (l y))) K else ret K false) _
    simp only [true_and]
    split
    · rename_i lt
      have t0 := (prodgt t b).1.trans lt.2
      have b0 := (prodgt t b).2.trans lt.2
      have big : 5*(t+1) ≤ D := (Nat.mul_le_mul_left 5 (Nat.succ_le_succ
        (t0.le.trans h.clock))).trans h.host.large
      have room : charge t (deep b D) ≤ rem g D := by
        have := charge_join lt.2 big; unfold rem; omega
      simp only [sz] at hc
      have u1 := small x; have u2 := small (l x); have u3 := small (r (l x))
      have u4 := small y; have u5 := small (l y); have u6 := small (l (l y))
      have u7 : sz y ≤ w.N := u1.2.1.trans h.input
      have := h.input
      have supplier := supplier_reply (advance_serves h.driver) h.ih h.host h.clock
        (S:=S) (e:=e) (a:=a) (k:=k) (by omega) (by dsimp only [e];omega)
        (by dsimp only [a];omega) (by omega) t0 b0
      rw [lower t0]
      exact (h.ih t t0 true _ _ _ _ _ K supplier (by omega) (by omega)
        (h.room.less (room.trans (Nat.sub_le ..)))).extend room
    · exact immediate


theorem Ready.all (h : Ready w g D A o x K) (m : Bool) (c : W) :
    Correct w m o g D A x K c (classify c) := by
  apply byShape (Correct w m o g D A x K) c
  · intro a hc ht
    exact h.exactCase hc ht (fun _ => rfl) (h.gate x)
  · intro e i hc ht
    apply h.exactCase hc ht (z:=goTo false o g (sz x^i) e x K) (fun _ => rfl)
    simp only [goTo,run,body]
    split
    · rename_i t; exact h.det t (by simp only [sz] at hc;omega) h.input
    · exact immediate
  · exact h.tag3 m
  · exact h.tag4 m
  · intro e i z j hc ht
    apply h.exactCase hc ht (z:=doPacket o g x e i z j K) (fun _ => rfl)
    simp only [doPacket,run,body]
    split
    · rename_i t
      exact h.det t.2 (by simp only [sz] at hc;omega) (t.1.le.trans h.clock)
    · exact immediate
  · intro a hc ht
    exact h.exactCase hc ht (fun _ => rfl) (h.gate (pad a x))
  · exact h.tag7 m
  · exact h.tag8 m
  · intro e s j b t hc ht
    apply h.exactCase hc ht
      (z:=if decide (sz x < b) then ret K (lookup x t) else goTo m o g (cost s j (sz x)) e x K)
      (fun _ => rfl)
    simp only [goTo,decide_eq_true_eq,run,body]
    split
    · exact immediate
    split
    · rename_i t'
      exact h.call t' (by simp only [sz] at hc;omega) h.input
    · exact immediate
  · intro z j hc ht
    apply h.exactCase hc ht (z:=goTo m (u 1) g (sz x^j) z x K) (fun _ => rfl)
    simp only [goTo,run,body]
    split
    · rename_i lt
      have e : Host w (sz x^j) (5*(w.N+1)) (u 1) nilO :=
        bare_host (advance_serves h.driver) (lt.le.trans h.clock) true
      have cost : charge (sz x^j) (5*(w.N+1)) ≤ rem g D := by
        have := charge_mono (Nat.le_refl (sz x^j)) h.host.large
        have := charge_lt (D:=D) lt
        unfold rem; omega
      rw [lower lt]
      exact (h.ih _ lt m _ _ _ z x K e (by simp only [sz] at hc;omega) h.input
        (h.room.less (cost.trans (Nat.sub_le ..)))).extend cost
    · exact immediate
  · intro e fallback' hc ht
    rw [fallback_eq _ fallback']
    apply h.exactCase hc ht (z:=adapt m o g K (initial nilO (pkt e x g))) (fun _ => rfl)
    have r := table_path (m:=m) (advance_resumed h.driver) h.host h.clock e x hc h.input h.room
    apply r.extend
    have v := Nat.mul_le_mul_left (g+1) (by omega : D+1+1 ≤ D+4)
    rw [Nat.mul_add _ (D+1),Nat.mul_one] at v
    unfold rem charge; omega

theorem full_driver (w : World) (hf : w.F=advance)
    (g : Nat) (h : g ≤ w.N) (he : Enough w.A g) : Works w g := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    intro m o D A c x K ho hc hx hr
    have a : Ready w g D A o x K := ⟨hf,he,fun t l => ih t l (l.le.trans h) (he.down l.le),ho,h,hx,hr⟩
    exact a.all m c hc rfl

#print axioms full_driver
end Cofinal.Tape.TM.StackVM

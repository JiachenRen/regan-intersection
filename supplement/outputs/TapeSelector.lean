import TapeEligibility

/-! The search controller. Direct oracle queries are tagged zero. The
other port supplies reports. Its required domain is proved locally,
including every nested dynamic choice of the current index. -/
namespace Cofinal.Tape.TM
open W
set_option autoImplicit false
set_option maxHeartbeats 2000000

def someBelow (Q : Condition) (A : Lang) (x : W) (n : Nat) : Bool :=
  decide (∃ i < n, Q A (p x (u i)) = true)
theorem some_next (Q : Condition) (A : Lang) (x : W) (n : Nat) :
    someBelow Q A x (n+1) = (someBelow Q A x n || Q A (p x (u n))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [someBelow,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,h,t⟩
    by_cases e : i=n
    · exact Or.inr (e ▸ t)
    · exact Or.inl ⟨i,by omega,t⟩
  · rintro (⟨i,h,t⟩|t)
    · exact ⟨i,by omega,t⟩
    · exact ⟨n,Nat.lt_succ_self _,t⟩

theorem bit_bound (q : Bool) : sz (u q.toNat) ≤ 3 := by cases q <;> decide
theorem search_ok {Q : Condition} {N : Fn} (hQ : Decides Q) (hN : Realizes N) :
    Decides (fun A x => someBelow Q A x (num (N A x)+1)) := by
  have ini := (incr.comp hN).pair (ident.pair (constant (p (u 0) (u 0))))
  have i := left.comp right
  have bit := (right.comp right).numIs 1
  have test := hQ.on (left.pair i)
  have step := left.pair ((incr.comp i).pair (bit.disj test).bit)
  let s := fun A x i => p x (p (u i) (u (someBelow Q A x i).toNat))
  obtain ⟨j,hj⟩ := ini.size_bound
  have r1 := repeat_ok (N:=fun A x => num (N A x)+1) (s:=s)
    ini step (3+j)
    (by intro A x; have e : someBelow Q A x 0 = false := by simp [someBelow]
        simp only [s,e]; rfl)
    (by
      intro A x k _
      change p x (p (u (k+1)) (u (decide ((someBelow Q A x k).toNat=1) ||
        Q A (p x (u k))).toNat)) = _
      dsimp only [s]; rw [some_next]
      cases someBelow Q A x k <;> rfl)
    (by
      intro A x k hk
      have e := bit_bound (someBelow Q A x k)
      have t := hj A x
      change num (N A x)+1+2+(sz x+(2+2)) ≤ sz x^j at t
      change k ≤ num (N A x)+1 at hk
      change num (N A x)+1-k+2+(sz x+(k+2+sz (u (someBelow Q A x k).toNat))) ≤ _
      apply Nat.le_trans _ (prod_pow (const_pow (two x) 3) (Nat.le_refl (sz x^j))); omega)
  have t := (right.comp (right.comp r1)).numIs 1
  convert t using 1
  funext A w
  change someBelow Q A w (num (N A w)+1) = decide ((someBelow Q A w (num (N A w)+1)).toNat=1)
  cases someBelow Q A w (num (N A w)+1) <;> rfl

def reportKey (d : W) (i : Nat) (x : W) (j : Nat) := p (p d (u i)) (p x (u j))
def reportBit (d : W) (i : Nat) (x : W) (j : Nat) :=
  report run d i x j (!(col run (i+2) x))
def reportPort (B : Lang) (d : W) (i : Nat) (x : W) (j : Nat) :=
  B (p (u 1) (reportKey d i x j))
def Enough (B : Lang) (n : Nat) : Prop :=
  ∀ d i x j, toll (mass d i x j) ≤ n → reportPort B d i x j = reportBit d i x j
theorem Enough.down {B : Lang} {n m : Nat} (h : Enough B n) (le : m ≤ n) : Enough B m :=
  fun d i x j t => h d i x j (t.trans le)
def candidate (B : Lang) (d : W) (i b n h j : Nat) :=
  eligible d i b n h j && reportPort B d i (word h) j
def candidateFn : Condition := fun B w =>
  let c := l (l w)
  candidate B (l (l c)) (num (l (r c))) (num (r (r c))) (num (r (l c))) (num (r (l w))) (num (r w))
theorem candidate_ok : Decides candidateFn := by
  have c := left.comp left
  have d := left.comp (left.comp c)
  have i := left.comp (right.comp c)
  have b := right.comp (right.comp c)
  have n := right.comp (left.comp c)
  have h := right.comp left
  have q := (d.pair (numbered.comp i)).pair ((word_ok.comp h).pair (numbered.comp right))
  exact (eligibility d i b n h right).conj (queryQ.on ((constant (u 1)).pair q))

def checkFn : Condition := fun A w =>
  someBelow (fun A v => someBelow candidateFn A v (num (r (l (l v)))+1)) A w (num (r (l w))+1)
theorem checkFn_ok : Decides checkFn :=
  search_ok (search_ok candidate_ok (right.comp (left.comp left))) (right.comp left)

def stageCode (d : W) (n : Nat) (v : Nat × Nat) :=
  p (p d (u n)) (p (u v.1) (u v.2))
theorem check_spec (B : Lang) (d : W) (n i b : Nat) (ok : Enough B n) :
    checkFn B (stageCode d n (i,b)) = true ↔ found run d i b n := by
  simp only [checkFn,stageCode,someBelow,decide_eq_true_eq,l,r,num,candidateFn,candidate,
    Bool.and_eq_true,eligible,Nat.lt_succ_iff,found]
  apply exists_congr; intro h
  apply and_congr_right; intro _
  apply exists_congr; intro j
  apply and_congr_right; intro _
  constructor
  · rintro ⟨⟨⟨hb,hs⟩,ht⟩,he⟩
    exact ⟨hb,hs,ht,(ok _ _ _ _ ht).symm.trans he⟩
  · rintro ⟨hb,hs,ht,he⟩
    exact ⟨⟨⟨hb,hs⟩,ht⟩,(ok _ _ _ _ ht).trans he⟩


def staged (B : Lang) (d : W) : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let v := staged B d n
    if checkFn B (stageCode d n v) then (v.1+1,n+1) else v

theorem staged_small (B : Lang) (d : W) (n : Nat) :
    (staged B d n).1 ≤ n ∧ (staged B d n).2 ≤ n := by
  induction n with
  | zero => simp [staged]
  | succ n ih =>
    rw [staged]; split <;> omega

theorem staged_eq (B : Lang) (d : W) (n : Nat) (ok : Enough B n) :
    staged B d n = stage run d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := ok.down (Nat.le_succ n)
    rw [staged,stage]
    rw [ih a]
    have t : checkFn B (stageCode d n (stage run d n)) = true ↔
        found run d (stage run d n).1 (stage run d n).2 n := check_spec B d n _ _ a
    simp only [t]

theorem staged_fn : Realizes (fun B x => stageCode (l x) (num (r x))
    (staged B (l x) (num (r x)))) := by
  have init := (numbered.comp right).pair
    ((left.pair (constant (u 0))).pair (constant (p (u 0) (u 0))))
  have n := incr.comp (right.comp left)
  have i := incr.comp (left.comp right)
  have step := ((left.comp left).pair n).pair (Realizes.cond checkFn_ok (i.pair n) right)
  apply repeat_ok (N:=fun _ w => num (r w))
    (s:=fun B w t => stageCode (l w) t (staged B (l w) t)) init step 16
  · intros; rfl
  · intro B w t _
    rw [staged]
    split <;> rfl
  · intro B w t ht
    have h := staged_small B (l w) t
    have := small w; have := small (r w)
    change t ≤ num (r w) at ht
    change num (r w)-t+2+(sz (l w)+(t+2)+((staged B (l w) t).1+2+
      ((staged B (l w) t).2+2))) ≤ _
    apply linear_pow (two w) 5 9
    omega

def selector (B : Lang) (d : W) (n : Nat) := (staged B d n).1+2
theorem select_fn {d n : Fn} (hd : Realizes d) (hn : Realizes n) :
    Realizes (fun B x => u (selector B (d B x) (num (n B x)))) :=
  incr.comp (incr.comp (left.comp (right.comp (staged_fn.comp (hd.pair hn)))))

theorem select_levels (B : Lang) (d : W) {n g : Nat} (h : n ≤ g) (ok : Enough B n) :
    selector B d n = (stage (levels g) d n).1+2 := by
  rw [selector,staged_eq B d n ok,replay _ h]
def separated (A R : Lang) : Lang := fun w => if l w = u 0 then A (r w) else R (r w)
def answers : Lang := fun w => reportBit (l (l w)) (num (r (l w))) (l (r w)) (num (r (r w)))
theorem full_enough (A : Lang) (n : Nat) : Enough (separated A answers) n :=
  fun _ _ _ _ _ => rfl

#print axioms staged_fn
#print axioms select_levels
end Cofinal.Tape.TM

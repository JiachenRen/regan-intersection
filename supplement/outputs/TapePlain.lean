import TapeFrames

/-! The inverse adapter. A malformed simulated query still clears the
physical query tape. The reply from that ask is ignored. -/
namespace Cofinal.Tape.Port
open Letter W
set_option autoImplicit false
set_option maxHeartbeats 1800000

inductive Pending where
  | fresh | start (a : Letter) | last | after (a : Letter) | endMark
  deriving DecidableEq
instance : Small Pending where
  all := [.fresh,.start zero,.start inc,.start node,.last,
    .after zero,.after inc,.after node,.endMark]
  mem x := by cases x <;> first | rfl | (rename_i a; cases a <;> simp) | simp

def unwrap : Adapter Pending Stage where
  startI := .fresh
  startQ := .start
  input
    | .fresh => .take fun | none => .last | some a => .start a
    | .start a => .done (some node) (.after a)
    | .last => .done (some zero) .endMark
    | .after zero => .done (some zero) .fresh
    | .after inc => .done (some inc) (.after zero)
    | .after node => .done (some inc) (.after inc)
    | .endMark => .done none .endMark
  send q a := .done (parseStep q a).2 (parseStep q a).1
  ask q := .ask (decide (q = .ready))

def present (i : Pending) (xs : Str) : Str :=
  match i with
  | .fresh => spell (pack xs)
  | .start a => spell (pack (a::xs))
  | .last => [zero]
  | .after a => spell (u (label a)) ++ spell (pack xs)
  | .endMark => []

theorem present_ok {x : Str} {i : Pending} {y : Str} (e : x = present i y) :
    ∃ j z t, Reads unwrap i y x.head? j z t ∧ t ≤ 6 ∧ x.tail = present j z := by
  subst x
  cases i with
  | fresh =>
    cases y with
    | nil => exact ⟨_,_,_,.take rfl (.done rfl),by decide,rfl⟩
    | cons a ys => exact ⟨_,_,_,.take rfl (.done rfl),by decide,rfl⟩
  | start a | last | endMark => exact ⟨_,_,_,.done rfl,by decide,rfl⟩
  | after a => cases a <;> exact ⟨_,_,_,.done rfl,by decide,rfl⟩

def unwrap_ok (B : StringLang) : Correct unwrap (answer (liftOracle B)) B (spell ∘ pack) where
  ins x i y := x = present i y
  outs x q y := status x = (q,y)
  beginInput _ := rfl
  beginQuery := rfl
  read := present_ok
  write {x q y} h a := by
    refine ⟨(parseStep q a).1,add y (parseStep q a).2,1,.done (b:=(parseStep q a).2) rfl,by decide,?_⟩
    dsimp only at h ⊢
    rw [status_snoc,h]; rfl
  reply {x q y} h := by
    rw [answer_lift,framed,h]
    exact ⟨1,.ask (valid:=decide (q = .ready)) rfl,by decide⟩

theorem retraction (L : StringLang) :
    encodeLang (liftLanguage L) ∘ (spell ∘ pack) = L := by
  funext xs
  change encodeLang _ (spell (pack xs)) = _
  rw [encoded,liftLanguage,unpack]

theorem oracle_retraction (B : StringLang) (xs : Str) :
    liftOracle B (pack xs.reverse) = B xs := by
  rw [liftOracle,pack_query,List.reverse_reverse,framed,status_frame]; rfl

theorem lift_bound (a k : Nat) (xs : Str) :
    6*(a*((spell (pack xs)).length+1)^k) ≤ (6*a*4^k)*(xs.length+1)^k := by
  rw [spell_length,Nat.mul_assoc (6*a),← Nat.mul_pow, Nat.mul_assoc 6]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (linear xs) k))

variable {n : Nat}

theorem from_strings (M : Machine n) (a k : Nat) :
    ∃ (e : W), ∀ (B L : StringLang) d, DecidesStrings M B d a k L →
      ∀ x, run (sz x^expand (n+1) (6*a+k)) d e (liftOracle B) x = liftLanguage L x := by
  obtain ⟨N,f,h⟩ := link wrap M
  refine ⟨image N,?_⟩
  intro B L d dec x
  have cost (s : Str) : 6*(a*((project s).length+1)^k) ≤ 6*a*(s.length+1)^k := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (short s)) _))
  have ok := decides h d (wrap_ok B) dec cost
  have u := (strings_iff_eval ..).mp ok (spell x)
  exact compile_uniform N (6*a+k) (liftOracle B) d x _
    (eval_later N (liftOracle B) d _ u (tapeBound_le (6*a) k x))

theorem to_strings (e : W) (k : Nat) :
    ∃ (M : Machine 9) (j : Nat), ∀ (B : StringLang) d,
      DecidesStrings M B d (6*128*4^j) j
        (fun xs => run (sz (pack xs)^k) d e (liftOracle B) (pack xs)) := by
  obtain ⟨N,j,v⟩ := string_simulation e k
  obtain ⟨M,f,h⟩ := link unwrap N
  refine ⟨M,j,?_⟩
  intro B d
  have ok := decides h d (unwrap_ok B) (v (liftOracle B) d) (lift_bound 128 j)
  simpa only [Function.comp_def,encoded] using ok

theorem raw_classes (B L : StringLang) (d : Bool) :
    StringTime B d L ↔ Time poly (liftOracle B) d (liftLanguage L) := by
  constructor
  · rintro ⟨n,M,a,k,ok⟩
    obtain ⟨e,h⟩ := from_strings M a k
    exact (ptime ..).mpr ⟨e,_,h B L d ok⟩
  · intro h
    obtain ⟨e,k,u⟩ := (ptime ..).mp h
    obtain ⟨M,j,v⟩ := to_strings e k
    refine ⟨9,M,6*128*4^j,j,?_⟩
    simpa only [u,liftLanguage,unpack] using v B d

theorem raw_uniform (F : StringLang → Bool → StringLang) :
    (∃ n, ∃ (M : Machine n) (a k : Nat), ∀ B d, DecidesStrings M B d a k (F B d)) ↔
    ∃ e k, ∀ B d x, run (sz x^k) d e (liftOracle B) x = liftLanguage (F B d) x := by
  constructor
  · rintro ⟨n,M,a,k,h⟩
    obtain ⟨e,u⟩ := from_strings M a k
    exact ⟨e,expand (n+1) (6*a+k),fun B d => u B _ d (h B d)⟩
  · rintro ⟨e,k,u⟩
    obtain ⟨M,j,v⟩ := to_strings e k
    refine ⟨9,M,6*128*4^j,j,?_⟩
    intro B d
    simpa only [u,liftLanguage,unpack] using v B d

#print axioms from_strings
#print axioms to_strings
#print axioms raw_classes
#print axioms raw_uniform

end Cofinal.Tape.Port

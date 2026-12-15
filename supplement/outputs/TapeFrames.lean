import TapePorts

/-! Strings represented as lists of unary labels. Input and query use
opposite list orders because the oracle spelling is postfix. -/
namespace Cofinal.Tape.Port
open Letter W
set_option autoImplicit false
set_option maxHeartbeats 1800000

def label : Letter → Nat | zero => 0 | inc => 1 | node => 2
def pack : Str → W
  | [] => u 0
  | a::xs => p (u (label a)) (pack xs)

def block : Letter → Str
  | zero => [zero,node]
  | inc => [zero,inc,node]
  | node => [zero,inc,inc,node]
def chunks : Str → Str
  | [] => []
  | x::xs => block x ++ chunks xs
def frame (xs : Str) : Str := zero :: chunks xs
theorem chunks_append (xs ys : Str) : chunks (xs++ys) = chunks xs ++ chunks ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change block x ++ chunks (xs++ys) = (block x ++ chunks xs) ++ chunks ys
    rw [ih,List.append_assoc]
theorem frame_snoc (xs : Str) (a : Letter) : frame (xs++[a]) = frame xs ++ block a := by
  simp [frame,chunks_append,chunks]
theorem pack_query (xs : Str) : writeQuery (pack xs) = frame xs.reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [pack,writeQuery,ih,List.reverse_cons,frame_snoc,List.append_assoc]
    cases a <;> rfl

-- Outside the image of pack this is a total, length-nonincreasing projection.
def project : Str → Str
  | node::zero::xs => zero :: project xs
  | node::inc::zero::xs => inc :: project xs
  | node::inc::inc::zero::xs => node :: project xs
  | _ => []

theorem unpack (s : Str) : project (spell (pack s)) = s := by
  induction s with
  | nil => rfl
  | cons a xs ih =>
    change project (node :: (spell (u (label a)) ++ spell (pack xs))) = a :: xs
    cases a <;> simp [label,spell,List.replicate_succ,project,ih]

theorem short (s : Str) : (project s).length ≤ s.length := by
  induction s using project.induct with
  | case1 xs ih | case2 xs ih | case3 xs ih =>
    simp only [project,List.length_cons]; omega
  | case4 xs a b c =>
    rw [project.eq_4 xs a b c]; exact Nat.zero_le _

theorem linear (s : Str) : sz (pack s) ≤ 4*(s.length+1) := by
  induction s with
  | nil => decide
  | cons a xs ih =>
    cases a <;> simp only [pack,sz,label,List.length_cons] <;> omega

inductive Dec where
  | fresh | openTag | one | two | stop | first | second | third
  deriving DecidableEq
instance : Small Dec where
  all := [.fresh,.openTag,.one,.two,.stop,.first,.second,.third]
  mem x := by cases x <;> simp

inductive Enc where
  | start | ready | tag | one | two
  deriving DecidableEq
instance : Small Enc where
  all := [.start,.ready,.tag,.one,.two]
  mem x := by cases x <;> simp

-- Ordinary machine over a framed device. Input removes a complete block.
-- A query has one leading zero, even if the simulated query is empty.
def wrap : Adapter Dec Enc where
  startI := .fresh
  startQ := .start
  input
    | .fresh => .take fun | some node => .openTag | _ => .stop
    | .openTag => .take fun | some zero => .first | some inc => .one | _ => .stop
    | .one => .take fun | some zero => .second | some inc => .two | _ => .stop
    | .two => .take fun | some zero => .third | _ => .stop
    | .stop => .done none .stop
    | .first => .done (some zero) .fresh
    | .second => .done (some inc) .fresh
    | .third => .done (some node) .fresh
  send q a := match q with
    | .start => .more zero .ready
    | .ready => .more zero .tag
    | .tag => match a with
      | zero => .done (some node) .ready
      | inc | node => .more inc .one
    | .one => match a with
      | node => .more inc .two
      | _ => .done (some node) .ready
    | .two => .done (some node) .ready
  ask
    | .start => .more zero .ready
    | _ => .ask true

inductive Decoded : Str → Dec → Str → Prop
  | next (xs) : Decoded (project xs) .fresh xs
  | stop (xs) : Decoded [] .stop xs

theorem decode_ok {xs i ys} (h : Decoded xs i ys) :
    ∃ j z t, Reads wrap i ys xs.head? j z t ∧ t ≤ 6 ∧ Decoded xs.tail j z := by
  cases h with
  | stop xs => exact ⟨_,_,_,.done rfl,by decide,.stop _⟩
  | next =>
    match ys with
    | [] | zero::_ | inc::_ => exact ⟨_,_,_,.take rfl (.done rfl),by decide,.stop _⟩
    | [node] | node::node::_ => exact ⟨_,_,_,.take rfl (.take rfl (.done rfl)),by decide,.stop _⟩
    | node::zero::_ => exact ⟨_,_,_,.take rfl (.take rfl (.done rfl)),by decide,.next _⟩
    | [node,inc] | node::inc::node::_ =>
      exact ⟨_,_,_,.take rfl (.take rfl (.take rfl (.done rfl))),by decide,.stop _⟩
    | node::inc::zero::_ =>
      exact ⟨_,_,_,.take rfl (.take rfl (.take rfl (.done rfl))),by decide,.next _⟩
    | [node,inc,inc] | node::inc::inc::node::_ | node::inc::inc::inc::_ =>
      exact ⟨_,_,_,.take rfl (.take rfl (.take rfl (.take rfl (.done rfl)))),by decide,.stop _⟩
    | node::inc::inc::zero::_ =>
      exact ⟨_,_,_,.take rfl (.take rfl (.take rfl (.take rfl (.done rfl)))),by decide,.next _⟩

inductive Buffered : Str → Enc → Str → Prop
  | empty : Buffered [] .start []
  | ready (xs) : Buffered xs .ready (frame xs)

theorem block_ok (a : Letter) (xs : Str) :
    ∃ k, Writes wrap a .ready xs .ready (xs ++ block a) k ∧ k ≤ 4 := by
  cases a with
  | zero =>
    have w : Writes wrap zero .ready xs .ready ((xs++[zero])++[node]) 2 :=
      .more rfl (.done (b:=some node) rfl)
    exact ⟨2,by simpa [block] using w,by decide⟩
  | inc =>
    have w : Writes wrap inc .ready xs .ready (((xs++[zero])++[inc])++[node]) 3 :=
      .more rfl (.more rfl (.done (b:=some node) rfl))
    exact ⟨3,by simpa [block] using w,by decide⟩
  | node =>
    have w : Writes wrap node .ready xs .ready ((((xs++[zero])++[inc])++[inc])++[node]) 4 :=
      .more rfl (.more rfl (.more rfl (.done (b:=some node) rfl)))
    exact ⟨4,by simpa [block] using w,by decide⟩

theorem buffered_ok {x q y} (h : Buffered x q y) (a : Letter) :
    ∃ r z t, Writes wrap a q y r z t ∧ t ≤ 6 ∧ Buffered (x++[a]) r z := by
  obtain ⟨k,w,l⟩ := block_ok a (frame x)
  rw [← frame_snoc] at w
  cases h with
  | empty => exact ⟨_,_,_,.more rfl w,by omega,.ready _⟩
  | ready => exact ⟨_,_,_,w,by omega,.ready _⟩

-- A streaming inverse of the query frame. Bad prefixes never recover.
inductive Stage where
  | start | ready | tag | one | two | bad
  deriving DecidableEq
instance : Small Stage where
  all := [.start,.ready,.tag,.one,.two,.bad]
  mem x := by cases x <;> simp

def parseStep : Stage → Letter → Stage × Option Letter
  | .start,zero => (.ready,none)
  | .ready,zero => (.tag,none)
  | .tag,node => (.ready,some zero)
  | .tag,inc => (.one,none)
  | .one,node => (.ready,some inc)
  | .one,inc => (.two,none)
  | .two,node => (.ready,some node)
  | _,_ => (.bad,none)

def feed (s : Stage × Str) (a : Letter) :=
  let b := parseStep s.1 a
  (b.1,add s.2 b.2)
def status (xs : Str) := xs.foldl feed (.start,[])
def framed (B : StringLang) (xs : Str) := decide ((status xs).1 = .ready) && B (status xs).2
def liftOracle (B : StringLang) : Lang := fun x => framed B (writeQuery x)
def liftLanguage (L : StringLang) : Lang := fun x => L (project (spell x))

theorem status_snoc (xs : Str) (a : Letter) :
    status (xs++[a]) = feed (status xs) a := by simp [status,List.foldl_append]

theorem snoc_ind {P : Str → Prop} (xs : Str) (nil : P [])
    (snoc : ∀ xs a, P xs → P (xs++[a])) : P xs := by
  suffices ∀ ys : Str, P ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons a ys ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem status_frame (xs : Str) : status (frame xs) = (.ready,xs) := by
  induction xs using snoc_ind with
  | nil => rfl
  | snoc xs a ih =>
    rw [frame_snoc]
    unfold status at ih ⊢
    rw [List.foldl_append,ih]
    cases a <;> rfl

def pending : Stage → Str → Str
  | .start,_ => []
  | .ready,xs => frame xs
  | .tag,xs => frame xs ++ [zero]
  | .one,xs => frame xs ++ [zero,inc]
  | .two,xs => frame xs ++ [zero,inc,inc]
  | .bad,_ => []

def PrefixOK (x : Str) (s : Stage × Str) :=
  (s.1 = .start → s.2 = []) ∧ (s.1 ≠ .bad → x = pending s.1 s.2)
theorem feed_ok (x : Str) (s : Stage × Str) (a : Letter) (h : PrefixOK x s) :
    PrefixOK (x++[a]) (feed s a) := by
  obtain ⟨q,y⟩ := s
  cases q <;> cases a <;>
    simp [PrefixOK,feed,parseStep,add,pending,frame_snoc,block] at h ⊢ <;>
    simp_all [frame,chunks]

theorem status_ok (xs : Str) : PrefixOK xs (status xs) := by
  induction xs using snoc_ind with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | snoc xs a ih =>
    rw [status_snoc]; exact feed_ok _ _ _ ih

theorem answer_lift (B : StringLang) (xs : Str) :
    answer (liftOracle B) xs = framed B xs := by
  by_cases ok : (status xs).1 = .ready
  · have v := (status_ok xs).2 (by rw [ok]; decide)
    rw [ok,pending] at v
    have w : xs = writeQuery (pack (status xs).2.reverse) := by
      rw [pack_query,List.reverse_reverse]; exact v
    conv => lhs; rw [w,canonical_answer,liftOracle,← w]
  · have ne : framed B xs = false := by simp [framed,ok]
    rw [ne]; apply Bool.eq_false_iff.mpr; intro h
    obtain ⟨x,rfl,p⟩ := (oracle_semantics ..).mp h
    exact Bool.noConfusion (p.symm.trans ne)

theorem reply_ok (B : StringLang) (xs : Str) :
    answer (liftOracle B) (frame xs) = B xs := by
  rw [answer_lift,framed,status_frame]; rfl

def wrap_ok (B : StringLang) : Correct wrap B (answer (liftOracle B)) project where
  ins := Decoded
  outs := Buffered
  beginInput := Decoded.next
  beginQuery := .empty
  read := decode_ok
  write := buffered_ok
  reply {x q y} h := by
    rw [← reply_ok B x]
    have r : Asks wrap (answer (liftOracle B)) .ready (frame x)
        (answer (liftOracle B) (frame x)) 1 := by
      simpa using (Asks.ask (D:=wrap) (B:=answer (liftOracle B)) (q:=.ready)
        (x:=frame x) (valid:=true) rfl)
    cases h with
    | empty => exact ⟨2,.more rfl r,by decide⟩
    | ready => exact ⟨1,r,by decide⟩
#print axioms answer_lift

end Cofinal.Tape.Port

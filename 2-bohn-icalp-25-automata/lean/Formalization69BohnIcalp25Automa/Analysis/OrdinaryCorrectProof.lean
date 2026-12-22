import Formalization69BohnIcalp25Automa.Model.Prelude
import Formalization69BohnIcalp25Automa.Model.Operations
import Formalization69BohnIcalp25Automa.Model.Program
import Formalization69BohnIcalp25Automa.Model.Prior
import Formalization69BohnIcalp25Automa.Meta.ModelClosure
import Formalization69BohnIcalp25Automa.Interface.Encoding
import Formalization69BohnIcalp25Automa.Interface.Pseudocode
import Formalization69BohnIcalp25Automa.Interface.ProgramModel

/-!
# Ordinary saturation

The corrected shift test compares raw bits only on loops, including one-letter
periods. After successful shifts, rotating returning blocks transports final
bits between positive representatives with identical prepared endpoints.
The argument uses no minimality assumption on the progress tables.
-/

namespace Formalization69BohnIcalp25Automa.Analysis.OrdinaryCheck

open Interface.Pseudocode
variable {α V : Type}

/-- INTERNAL: Finite copies in the same form as the failure payload. -/
def W (x : List α) (j : ℕ) := (List.replicate j x).flatten

/-- INTERNAL: Expose the leading copy for rotation. -/
theorem front (x : List α) (j : ℕ) : W x (j+1) = x ++ W x j := by
  rw [W, List.replicate_succ, List.flatten_cons]; rfl

/-- INTERNAL: Expose the final copy for orbit evaluation. -/
theorem back (x : List α) (j : ℕ) : W x (j+1) = W x j ++ x := by
  simp [W, List.replicate_succ']

/-- INTERNAL: Choose a common prefix length for two periodic tails. -/
theorem width (x : List α) (j : ℕ) : (W x j).length = j * x.length := by
  induction j with
  | zero => rw [Nat.zero_mul]; rfl
  | succ j ih => rw [back, List.length_append, ih, Nat.succ_mul]

/-- INTERNAL: Reachability refers to the original leading table. -/
def Reach (F : FDFA α) (q : Fin F.n) := ∃ u, F.T.eval u = q

/-- INTERNAL: Expose the original progress final bit. -/
def A (F : FDFA α) (q : Fin F.n) (x : List α) := F.final q ((F.D q).eval x)

/-- PAPER: appendix/saturation.tex:50 -/
def Sh (F : FDFA α) := ∀ q, Reach F q → ∀ a w,
  F.T.evalFrom q (a :: w) = q → A F q (a :: w) = A F (F.T.step q a) (w ++ [a])

/-- PAPER: appendix/saturation.tex:51
Compare each positive exponent with the first. -/
def Pw (F : FDFA α) (q : Fin F.n) := ∀ x : List α, x ≠ [] →
  F.T.evalFrom q x = q → ∀ j : ℕ, 0 < j → A F q x = A F q (W x j)

/-- INTERNAL: Unroll the corecursive stream once around its period.
TEXLINE: appendix/saturation.tex:62 -/
theorem unroll (w : List α) (hw : w ≠ []) :
    Stream'.cycle w hw = w ++ₛ Stream'.cycle w hw := by
  have step {β : Type} (f : β → α) (g : β → β) (a : β) :
      Stream'.corec f g a = Stream'.cons (f a) (Stream'.corec f g (g a)) := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change f (Stream'.iterate g a (n + 1)) = f (Stream'.iterate g (g a) n)
      congr 1
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg g ih
  obtain _ | ⟨a, l⟩ := w
  · contradiction
  have loop (v : List α) (b : α) :
      Stream'.corec Stream'.cycleF Stream'.cycleG (b, v, a, l) =
        (b :: v) ++ₛ Stream'.cycle (a :: l) (by simp) := by
    induction v generalizing b with
    | nil => rw [step]; rfl
    | cons c v ih =>
      rw [step]
      exact congrArg (Stream'.cons b) (ih c)
  exact loop l a


/-- INTERNAL: Associate a finite concatenation with the infinite tail. -/
theorem join (x y : List α) (s : Stream' α) :
    (x ++ y) ++ₛ s = x ++ₛ (y ++ₛ s) := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (Stream'.cons a) ih

/-- INTERNAL: Cancel prefixes of the same length. -/
theorem strip {x y : List α} {s t : Stream' α}
    (h : x ++ₛ s = y ++ₛ t) (hl : x.length = y.length) : x = y ∧ s = t := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [Stream'.appendStream']
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      have he : a = b := congrArg Stream'.head h
      have ht : x ++ₛ s = y ++ₛ t := congrArg Stream'.tail h
      obtain ⟨rfl, rfl⟩ := ih ht (Nat.succ.inj hl)
      exact ⟨by rw [he], rfl⟩

/-- INTERNAL: A periodic tail begins with any number of copies. -/
theorem extend {x : List α} {s : Stream' α}
    (h : s = x ++ₛ s) (n : ℕ) : s = W x n ++ₛ s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [front, join]
    exact h.trans (congrArg (Stream'.appendStream' x) ih)

/-- INTERNAL: A nonempty period determines its infinite tail uniquely. -/
theorem unique {x : List α} (hx : x ≠ []) {s : Stream' α}
    (h : s = x ++ₛ s) : Stream'.cycle x hx = s := by
  have agree (u : List α) (a b : Stream' α) (i : ℕ) (hi : i < u.length) :
      (u ++ₛ a) i = (u ++ₛ b) i := by
    induction u generalizing i with
    | nil => simp at hi
    | cons c v ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)
  funext n
  have hg : n < (W x (n + 1)).length := by
    rw [width]
    exact Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr hx)
  exact (congrFun (extend (unroll x hx) (n + 1)) n).trans
    ((agree _ _ _ n hg).trans (congrFun (extend h (n + 1)) n).symm)

/-- PAPER: appendix/saturation.tex:14 -/
theorem shift_loop (F : FDFA α) (q : Fin F.n) (a : α) (w : List α)
    (h : F.T.evalFrom q (a :: w) = q) :
    F.T.evalFrom (F.T.step q a) (w ++ [a]) = F.T.step q a := by
  rw [DFA.evalFrom_append_singleton, ← DFA.evalFrom_cons, h]

/-- INTERNAL: Shift a stream cut forward by one symbol. -/
theorem shift_tail (a : α) (w : List α) (s : Stream' α) (h : s = (a :: w) ++ₛ s) :
    w ++ₛ s = (w ++ [a]) ++ₛ (w ++ₛ s) := by
  rw [join]
  exact congrArg (Stream'.appendStream' w) h

/-- PAPER: appendix/saturation.tex:13 -/
theorem power_loop (F : FDFA α) (q : Fin F.n) (x : List α)
    (h : F.T.evalFrom q x = q) (j : ℕ) : F.T.evalFrom q (W x j) = q := by
  induction j with
  | zero => rfl
  | succ j ih => rw [front, DFA.evalFrom_of_append, h, ih]

/-- INTERNAL: Saturation compares raw final bits at the actual leading endpoints. -/
theorem compare_bits (F : FDFA α) (hs : Sat F .ordinary)
    (u v x y : List α) (hx : x ≠ []) (hy : y ≠ [])
    (hl : F.T.evalFrom (F.T.eval u) x = F.T.eval u)
    (hr : F.T.evalFrom (F.T.eval v) y = F.T.eval v)
    (he : u ++ₛ Stream'.cycle x hx = v ++ₛ Stream'.cycle y hy) :
    A F (F.T.eval u) x = A F (F.T.eval v) y :=
  Bool.eq_iff_iff.mpr (hs (u, ⟨x,hx⟩) (v, ⟨y,hy⟩) (.inr hl) (.inr hr) he)


/-- INTERNAL: Align the shorter prefix by forward shifts, keeping a loop at every cut.
TEXLINE: appendix/saturation.tex:64-77 -/
theorem align (F : FDFA α) (hs : Sh F) (hp : ∀ q, Reach F q → Pw F q)
    (u v x y : List α) (s t : Stream' α) (hx : x ≠ []) (hy : y ≠ [])
    (hl : F.T.evalFrom (F.T.eval u) x = F.T.eval u)
    (hr : F.T.evalFrom (F.T.eval v) y = F.T.eval v)
    (hsx : s = x ++ₛ s) (hty : t = y ++ₛ t)
    (he : u ++ₛ s = v ++ₛ t) (n : ℕ) (hn : u.length + n = v.length) :
    A F (F.T.eval u) x = A F (F.T.eval v) y := by
  induction n generalizing u x s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := strip he hn
    have hw := (strip ((extend hsx y.length).symm.trans (extend hty x.length))
      (by rw [width, width, Nat.mul_comm])).1
    have h := hp _ ⟨u, rfl⟩
    rw [h x hx hl _ (List.length_pos_iff.mpr hy),
        h y hy hr _ (List.length_pos_iff.mpr hx), hw]
  | succ n ih =>
    obtain _ | ⟨a,w⟩ := x
    · contradiction
    refine (hs _ ⟨u, rfl⟩ a w hl).trans ?_
    rw [← DFA.eval_append_singleton]
    apply ih (u ++ [a]) (w ++ [a]) (w ++ₛ s) (by simp)
    · rw [DFA.eval_append_singleton]
      exact shift_loop F _ a w hl
    · exact shift_tail a w s hsx
    · rw [join]
      exact (congrArg (Stream'.appendStream' u) hsx).symm.trans he
    · simp only [List.length_append, List.length_singleton]
      omega


/-- PAPER: appendix/saturation.tex:53-78
Ordinary saturation, with eligibility carried explicitly through the alignment. -/
theorem ordinary_sat_iff_shift_power (F : FDFA α) :
    Sat F .ordinary ↔ Sh F ∧ ∀ q, Reach F q → Pw F q := by
  constructor
  · intro hs
    constructor
    · rintro _ ⟨u,rfl⟩ a w hl
      rw [← DFA.eval_append_singleton]
      apply compare_bits F hs u (u ++ [a]) _ _ (by simp) (by simp) hl
      · rw [DFA.eval_append_singleton]
        exact shift_loop F _ a w hl
      · have h := unroll (a :: w) (by simp)
        rw [join, unique (by simp) (shift_tail a w _ h)]
        exact congrArg (Stream'.appendStream' u) h
    · rintro _ ⟨u,rfl⟩ x hx hl j hj
      have hne : W x j ≠ [] := by
        rw [← List.length_pos_iff, width]
        exact Nat.mul_pos hj (List.length_pos_iff.mpr hx)
      apply compare_bits F hs u u _ _ hx hne hl (power_loop F _ _ hl j)
      rw [unique hne (extend (unroll x hx) j)]
  · rintro ⟨hs,hp⟩ ⟨u,x,hx⟩ ⟨v,y,hy⟩ hl hr he
    have hl' : F.T.evalFrom (F.T.eval u) x = F.T.eval u := hl.resolve_left (by decide)
    have hr' : F.T.evalFrom (F.T.eval v) y = F.T.eval v := hr.resolve_left (by decide)
    refine (Bool.eq_iff_iff (a := A F (F.T.eval u) x) (b := A F (F.T.eval v) y)).mp ?_
    rcases le_total u.length v.length with h | h
    · exact align F hs hp u v x y _ _ hx hy hl' hr' (unroll x hx) (unroll y hy)
        he (v.length - u.length) (by omega)
    · exact (align F hs hp v u y x _ _ hy hx hr' hl' (unroll y hy) (unroll x hx)
        he.symm (u.length - v.length) (by omega)).symm


/-- INTERNAL: Rotate any prefix of a returning word by successive valid shifts.
TEXLINE: appendix/saturation.tex:117-126 -/
theorem rotate (F : FDFA α) (hs : Sh F) (q : Fin F.n) (hq : Reach F q)
    (x y : List α) (h : F.T.evalFrom q (x ++ y) = q) :
    A F q (x ++ y) = A F (F.T.evalFrom q x) (y ++ x) := by
  induction x generalizing q y with
  | nil => rw [List.nil_append, List.append_nil, DFA.evalFrom_nil]
  | cons a x ih =>
    have hr : Reach F (F.T.step q a) := by
      obtain ⟨u,rfl⟩ := hq
      exact ⟨u ++ [a], F.T.eval_append_singleton u a⟩
    have hl := shift_loop F q a (x ++ y) h
    rw [List.append_assoc] at hl
    rw [List.cons_append, hs q hq a (x ++ y) h, List.append_assoc, ih _ hr _ hl,
      DFA.evalFrom_cons, List.append_assoc, List.singleton_append]

/-- INTERNAL: Reading a word in a product computes both endpoints. -/
theorem product_run {S T : Type} (d : DFA α S) (e : DFA α T)
    (p : S) (q : T) (w : List α) :
    (d.inter e).evalFrom (p,q) w = (d.evalFrom p w, e.evalFrom q w) := by
  induction w generalizing p q with
  | nil => rfl
  | cons a w ih => exact ih (d.step p a) (e.step q a)

/-- INTERNAL: Refinement retains both the raw progress state and the leading return.
TEXLINE: sections/preliminaries.tex:54-55 -/
theorem prepared_run (F : FDFA α) (q : Fin F.n) (w : List α) :
    (prepared F q).eval w = ((F.D q).eval w, F.T.evalFrom q w) :=
  product_run (F.D q) { F.T with start := q, accept := Set.univ } (F.initial q) q w

/-- INTERNAL: The ordinary substitution needs only equality of powered final bits.
TEXLINE: appendix/saturation.tex:110-136 -/
theorem ordinary_power_substitution (F : FDFA α) (hs : Sh F) (q : Fin F.n)
    (hq : Reach F q) (x y : List α) (hl : F.T.evalFrom q x = q)
    (he : (prepared F q).eval x = (prepared F q).eval y) (j : ℕ) :
    A F q (W x j) = A F q (W y j) := by
  rw [prepared_run, prepared_run, Prod.mk.injEq] at he
  have hy := he.2.symm.trans hl
  have mixed (i k : ℕ) : A F q (W x i ++ W y k) = A F q (W y (i+k)) := by
    induction i generalizing k with
    | zero => rw [Nat.zero_add]; rfl
    | succ i ih =>
      let z := W x i ++ W y k
      have hold : F.T.evalFrom q (y ++ z) = q := by
        unfold z
        rw [DFA.evalFrom_of_append, hy, DFA.evalFrom_of_append,
          power_loop F _ _ hl, power_loop F _ _ hy]
      have swap : A F q (x ++ z) = A F q (y ++ z) := by
        have h := he.1
        unfold A
        unfold DFA.eval at h ⊢
        rw [DFA.evalFrom_of_append _ _ x z, DFA.evalFrom_of_append _ _ y z, h]
      rw [front, List.append_assoc, swap, rotate F hs q hq y z hold, hy]
      unfold z
      rw [List.append_assoc, ← back, ih, Nat.succ_add, Nat.add_succ]
  simpa [show W y 0 = [] from rfl] using mixed j 0


/-- INTERNAL: Exhaustion is equivalent to the property, and hits always reject. -/
def TestSpec (h : Option (Result α)) (p : Prop) := (h = none ↔ p) ∧ h ≠ some .yes

/-- INTERNAL: Compose first-failure tests over a list. -/
theorem find_spec (xs : List V) (f : V → Option (Result α)) (p : V → Prop)
    (h : ∀ x ∈ xs, TestSpec (f x) (p x)) :
    TestSpec (xs.findSome? f) (∀ x ∈ xs, p x) := by
  constructor
  · rw [List.findSome?_eq_none_iff]
    exact ⟨fun he x hx => (h x hx).1.mp (he x hx), fun he x hx => (h x hx).1.mpr (he x hx)⟩
  · intro he
    obtain ⟨l,x,r,rfl,hx,_⟩ := List.findSome?_eq_some_iff.mp he
    exact (h x (by simp)).2 hx

/-- INTERNAL: Change the specification without changing an observed hit. -/
theorem TestSpec.congr {h : Option (Result α)} {p q : Prop} (hs : TestSpec h p)
    (he : p ↔ q) : TestSpec h q := ⟨hs.1.trans he, hs.2⟩

/-- INTERNAL: An actual path, restricting the initial word only in positive mode. -/
def Path (root : V) (step : V → α → V) (pos : Bool) (v : V) (w : List α) :=
  w.foldl step root = v ∧ (pos = true → w ≠ [])

section SearchProof
variable [DecidableEq V] {root : V} {step : V → α → V} {pos : Bool}
  {good : V → Prop} {obs : V → List α → Option (Result α)}

/-- INTERNAL: A stopped search has witnessed a violation at a reachable vertex. -/
def Stopped (root : V) (step : V → α → V) (pos : Bool) (good : V → Prop)
    (s : Search α V) :=
  s.hit ≠ none ∧ s.hit ≠ some .yes ∧ ¬ ∀ v w, Path root step pos v w → good v

/-- INTERNAL: Each pop consumes one discovered key. Only queued vertices and
the current expansion may still have undiscovered successors. -/
structure Ready (root : V) (step : V → α → V) (pos : Bool) (good : V → Prop)
    (n : ℕ) (pending : V → Prop) (s : Search α V) : Prop where
  clear : s.hit = none
  valid : ∀ e ∈ s.seen, Path root step pos e.1 e.2 ∧ good e.1
  queued : ∀ e ∈ s.queue, Path root step pos e.1 e.2
  count : n + s.queue.length ≤ s.visited.card
  closed : ∀ v ∈ s.visited, pending v ∨ v ∈ s.queue.map Prod.fst ∨ ∀ a, step v a ∈ s.visited

/-- INTERNAL: One discovery either stops or preserves paths and credits one new key. -/
theorem discover_ready
    (ho : ∀ v w, Path root step pos v w → TestSpec (obs v w) (good v))
    {n : ℕ} {pending : V → Prop} {s : Search α V}
    (hs : Ready root step pos good n pending s) (v : V) (w : List α)
    (hw : Path root step pos v w) :
    let t := discover obs s v w
    Stopped root step pos good t ∨
      Ready root step pos good n pending t ∧ s.visited ⊆ t.visited ∧ v ∈ t.visited := by
  unfold discover
  by_cases h : v ∈ s.visited
  · rw [if_pos h]
    exact .inr ⟨hs, fun _ hv => hv, h⟩
  rw [if_neg h]
  have ht := ho v w hw
  cases he : obs v w with
  | some r =>
    exact .inl ⟨by simp, fun eq => ht.2 (he.trans eq),
      fun hall => (show some r ≠ none by simp) (he.symm.trans (ht.1.mpr (hall v w hw)))⟩
  | none =>
    let t : Search α V := ⟨(v,w) :: s.seen, s.queue ++ [(v,w)], none⟩
    have keys : t.visited = insert v s.visited := by simp [t, Search.visited]
    have sub : s.visited ⊆ t.visited := by rw [keys]; exact Finset.subset_insert _ _
    have hv : v ∈ t.visited := by rw [keys]; simp
    refine .inr ⟨?_, sub, hv⟩
    change Ready root step pos good n pending t
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro e hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨hw, ht.1.mp he⟩
      · exact hs.valid e hm
    · intro e hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hs.queued e hm
      · obtain rfl := List.mem_singleton.mp hm
        exact hw
    · rw [keys, Finset.card_insert_of_notMem h]
      simp only [t, List.length_append, List.length_singleton, ← Nat.add_assoc]
      exact Nat.succ_le_succ hs.count
    · intro z hz
      rw [keys, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact .inr (.inl (by simp [t]))
      rcases hs.closed z hz with hp | hq | hc
      · exact .inl hp
      · exact .inr (.inl (by simp [t, hq]))
      · exact .inr (.inr fun a => sub (hc a))


omit [DecidableEq V] in
/-- INTERNAL: Once an observer returns a hit, scans keep the current record. -/
theorem stopped_scan {I : Type} {s : Search α V} (h : s.hit ≠ none)
    (f : Search α V → I → Option (Search α V)) (xs : List I)
    (hf : ∀ i, s.hit ≠ none → f s i = none) : scan f xs s = s := by
  cases xs with
  | nil => rfl
  | cons i xs => rw [scan, hf i h]

/-- INTERNAL: Scanning an adjacency list covers each successor unless a test fails. -/
theorem expand_ready
    (ho : ∀ v w, Path root step pos v w → TestSpec (obs v w) (good v))
    {n : ℕ} {pending : V → Prop} {s : Search α V}
    (hs : Ready root step pos good n pending s) (e : V × List α)
    (he : e.2.foldl step root = e.1) (letters : List α) :
    let t := expand letters step obs s e
    Stopped root step pos good t ∨
      Ready root step pos good n pending t ∧ s.visited ⊆ t.visited ∧
        ∀ a ∈ letters, step e.1 a ∈ t.visited := by
  induction letters generalizing s with
  | nil => exact .inr ⟨hs, fun _ hv => hv, by simp⟩
  | cons a l ih =>
    have hp : Path root step pos (step e.1 a) (e.2 ++ [a]) :=
      ⟨by rw [List.foldl_append, he]; rfl, by simp⟩
    let t := discover obs s (step e.1 a) (e.2 ++ [a])
    have eq : expand (a :: l) step obs s e = expand l step obs t e := by
      simp only [expand, scan, hs.clear, t]
    rw [eq]
    rcases discover_ready ho hs _ _ hp with h | ⟨ht,sub,hv⟩
    · have stop : expand l step obs t e = t := by
        apply stopped_scan h.1
        intro i hi
        cases hhit : t.hit with
        | none => exact (hi hhit).elim
        | some r => rfl
      rw [stop]
      exact .inl h
    rcases ih ht with h | ⟨hu,sub',hc⟩
    · exact .inl h
    refine .inr ⟨hu, fun _ hz => sub' (sub hz), ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact sub' hv
    · exact hc b hb


/-- INTERNAL: Popping one entry consumes one unit of fuel and closes its outgoing edges. -/
theorem pop_ready
    (ho : ∀ v w, Path root step pos v w → TestSpec (obs v w) (good v))
    {n : ℕ} {s : Search α V} (hs : Ready root step pos good n (fun _ => False) s)
    (letters : List α) (hall : ∀ a, a ∈ letters)
    {e : V × List α} {tail : List (V × List α)} (hq : s.queue = e :: tail) :
    let t := expand letters step obs {s with queue := tail} e
    Stopped root step pos good t ∨
      Ready root step pos good (n+1) (fun _ => False) t ∧ s.visited ⊆ t.visited := by
  have he := hs.queued e (by rw [hq]; simp)
  have mid : Ready root step pos good (n+1) (· = e.1) {s with queue := tail} := by
    refine ⟨hs.clear, hs.valid, ?_, ?_, ?_⟩
    · exact fun z hz => hs.queued z (by rw [hq]; exact List.mem_cons_of_mem _ hz)
    · have hc := hs.count
      rw [hq, List.length_cons] at hc
      change n + 1 + tail.length ≤ s.visited.card
      omega
    · intro v hv
      rcases hs.closed v hv with h | h | h
      · contradiction
      · rw [hq, List.map_cons, List.mem_cons] at h
        exact h.imp_right Or.inl
      · exact .inr (.inr h)
  rcases expand_ready ho mid e he.1 letters with h | ⟨ht,sub,hc⟩
  · exact .inl h
  refine .inr ⟨⟨ht.clear, ht.valid, ht.queued, ht.count, ?_⟩, sub⟩
  intro v hv
  rcases ht.closed v hv with rfl | h
  · exact .inr (.inr fun a => hc a (hall a))
  · exact .inr h

/-- INTERNAL: After enough pop attempts the queue is empty or a real violation stopped the scan. -/
theorem drain [Fintype V]
    (ho : ∀ v w, Path root step pos v w → TestSpec (obs v w) (good v))
    (letters : List α) (hall : ∀ a, a ∈ letters)
    {I : Type} (xs : List I) (s : Search α V) (n : ℕ)
    (hb : Fintype.card V ≤ n + xs.length)
    (hs : Stopped root step pos good s ∨ Ready root step pos good n (fun _ => False) s) :
    let t := scan (fun r _ =>
      match r.hit, r.queue with
      | none, e :: tail => some (expand letters step obs {r with queue := tail} e)
      | _, _ => none) xs s
    Stopped root step pos good t ∨
      (∃ k, Ready root step pos good k (fun _ => False) t) ∧
        s.visited ⊆ t.visited ∧ t.queue = [] := by
  induction xs generalizing n s with
  | nil =>
    rcases hs with h | h
    · exact .inl h
    refine .inr ⟨⟨n,h⟩, fun _ hv => hv, ?_⟩
    change s.queue = []
    have hc := h.count
    have hl := Finset.card_le_univ s.visited
    rw [List.length_nil] at hb
    exact List.length_eq_zero_iff.mp (by omega)
  | cons i xs ih =>
    rcases hs with h | h
    · cases hh : s.hit with
      | none => exact (h.1 hh).elim
      | some r => simp only [scan, hh]; exact .inl h
    cases hq : s.queue with
    | nil =>
      simp only [scan, h.clear, hq]
      exact .inr ⟨⟨n,h⟩, fun _ hv => hv, trivial⟩
    | cons e tail =>
      simp only [scan, h.clear, hq]
      have hb' : Fintype.card V ≤ n+1 + xs.length := by rw [List.length_cons] at hb; omega
      have pop := pop_ready ho h letters hall hq
      simp only [h.clear] at pop
      rcases pop with ht | ⟨ht,sub⟩
      · rcases ih _ _ hb' (.inl ht) with hu | ⟨⟨k,hu⟩,sub',_⟩
        · exact .inl hu
        · have empty : (expand letters step obs {s with queue := tail, hit := none} e).hit ≠ none := ht.1
          have stop : ∀ (t : Search α V), t.hit ≠ none →
              (scan (fun r (_ : I) =>
                match r.hit, r.queue with
                | none, z :: rest => some (expand letters step obs {r with queue := rest} z)
                | _, _ => none) xs t).hit ≠ none := by
            intro t hn
            rw [stopped_scan hn _ xs (by
              intro j hj
              cases he : t.hit with
              | none => exact (hj he).elim
              | some r => rfl)]
            exact hn
          exact (stop _ empty hu.clear).elim
      · rcases ih _ _ hb' (.inr ht) with hu | ⟨hu,sub',hq'⟩
        · exact .inl hu
        · exact .inr ⟨hu, fun _ hv => sub' (sub hv), hq'⟩


/-- INTERNAL: The finite search checks every reachable key. On exhaustion the
stored labels are paths and include a label for each such key. The positive
seed covers all first edges without premarking the root.
TEXLINE: appendix/saturation.tex:87-103,155-157 -/
theorem explore_test_spec [Fintype V] (letters : List α) (step : V → α → V)
    (obs : V → List α → Option (Result α)) (root : V) (bound : ℕ) (pos : Bool)
    (good : V → Prop) (hall : ∀ a, a ∈ letters) (hb : Fintype.card V ≤ bound)
    (ho : ∀ v w, Path root step pos v w → TestSpec (obs v w) (good v)) :
    let t := explore letters step obs root bound pos
    TestSpec t.hit (∀ v w, Path root step pos v w → good v) ∧
      (t.hit = none → (∀ e ∈ t.seen, Path root step pos e.1 e.2) ∧
        ∀ v w, Path root step pos v w → ∃ z, (v,z) ∈ t.seen) := by
  let empty : Search α V := ⟨[],[],none⟩
  let seed := if pos then expand letters step obs empty (root,[])
              else discover obs empty root []
  let t := explore letters step obs root bound pos
  have init : Ready root step pos good 0 (fun _ => False) empty := by
    constructor <;> simp [empty, Search.visited]
  have base : Stopped root step pos good seed ∨
      Ready root step pos good 0 (fun _ => False) seed ∧
        (if pos then ∀ a, step root a ∈ seed.visited else root ∈ seed.visited) := by
    unfold seed
    cases pos with
    | false =>
      rcases discover_ready ho init root [] ⟨rfl, by simp⟩ with h | ⟨h,_,hv⟩
      · exact .inl h
      · exact .inr ⟨h,hv⟩
    | true =>
      rcases expand_ready ho init (root,[]) rfl letters with h | ⟨h,_,hv⟩
      · exact .inl h
      · exact .inr ⟨h,fun a => hv a (hall a)⟩
  have done : Stopped root step pos good t ∨
      (∃ k, Ready root step pos good k (fun _ => False) t) ∧ t.queue = [] ∧
        (if pos then ∀ a, step root a ∈ t.visited else root ∈ t.visited) := by
    rcases base with h | ⟨h,hb0⟩
    · have ht : t = seed := by
        apply stopped_scan h.1
        intro i hi
        cases hh : seed.hit with
        | none => exact (hi hh).elim
        | some r => rfl
      rw [ht]
      exact .inl h
    rcases drain ho letters hall (List.finRange bound) seed 0 (by simpa using hb)
        (.inr h) with ht | ⟨ht,sub,hq⟩
    · exact .inl ht
    refine .inr ⟨ht,hq,?_⟩
    split at hb0 <;> rename_i hp
    · simp only [hp, ↓reduceIte]
      exact fun a => sub (hb0 a)
    · simp only [hp]
      exact sub hb0
  rcases done with h | ⟨⟨k,h⟩,hq,hb0⟩
  · exact ⟨⟨iff_of_false h.1 h.2.2,h.2.1⟩,fun he => (h.1 he).elim⟩
  have next (v) (hv : v ∈ t.visited) (a) : step v a ∈ t.visited := by
    rcases h.closed v hv with hf | hm | hc
    · contradiction
    · simp [hq] at hm
    · exact hc a
  have follow (v) (hv : v ∈ t.visited) (w : List α) : w.foldl step v ∈ t.visited := by
    induction w generalizing v with
    | nil => exact hv
    | cons a w ih => exact ih _ (next v hv a)
  have cover (v w) (hw : Path root step pos v w) : ∃ z, (v,z) ∈ t.seen := by
    have hv : v ∈ t.visited := by
      rw [← hw.1]
      split at hb0
      · cases w with
        | nil => exact (hw.2 (by assumption) rfl).elim
        | cons a w => exact follow _ (hb0 a) w
      · exact follow _ hb0 w
    simp only [Search.visited, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨⟨z,w'⟩,hz,rfl⟩ := hv
    exact ⟨w',hz⟩
  refine ⟨⟨⟨fun _ v w hw => ?_, fun _ => h.clear⟩, ?_⟩, fun _ =>
    ⟨fun e he => (h.valid e he).1, cover⟩⟩
  · obtain ⟨z,hz⟩ := cover v w hw
    exact (h.valid _ hz).2
  · exact fun he => (show (none : Option (Result α)) ≠ some .yes by simp) (h.clear.symm.trans he)

end SearchProof


/-- INTERNAL: With no observations the search always exhausts, yielding valid paths
and representative coverage. -/
theorem paths_spec [DecidableEq V] [Fintype V] (letters : List α)
    (hall : ∀ a, a ∈ letters) (d : DFA α V) (bound : ℕ)
    (hb : Fintype.card V ≤ bound) (pos : Bool) :
    let paths := (explore letters d.step (fun _ _ => none) d.start bound pos).seen
    (∀ e ∈ paths, Path d.start d.step pos e.1 e.2) ∧
      ∀ w : List α, (pos = true → w ≠ []) → ∃ z, (d.eval w,z) ∈ paths := by
  have ht := explore_test_spec letters d.step (fun _ _ => none) d.start bound pos
    (fun _ => True) hall hb (by simp [TestSpec])
  obtain ⟨hv,hc⟩ := ht.2 (ht.1.1.mpr fun _ _ _ => trivial)
  exact ⟨hv, fun w hw => hc (d.eval w) w ⟨rfl,hw⟩⟩

/-- INTERNAL: Transfer first-failure tests from access entries to reachable states. -/
theorem access_spec (F : FDFA α) (letters : List α) (hall : ∀ a, a ∈ letters)
    (f : Fin F.n × List α → Option (Result α)) (p : Fin F.n → Prop)
    (h : ∀ q u, F.T.eval u = q → TestSpec (f (q,u)) (p q)) :
    TestSpec ((access F letters).findSome? f) (∀ q, Reach F q → p q) := by
  obtain ⟨hv,hc⟩ := paths_spec letters hall F.T F.n (by simp) false
  refine (find_spec (access F letters) f (fun e => p e.1)
    (fun e he => h _ _ (hv e he).1)).congr ?_
  constructor
  · rintro hs _ ⟨u,rfl⟩
    obtain ⟨z,hz⟩ := hc u (by simp)
    exact hs _ hz
  · exact fun hs e he => hs e.1 ⟨e.2,(hv e he).1⟩

/-- INTERNAL: Positive periods give a rejecting result in either orientation. -/
theorem failure_spec (b : Bool) (u x v y : List α) (hx : x ≠ []) (hy : y ≠ []) :
    TestSpec (failure b u x v y) False := by
  cases x <;> cases y <;> cases b <;> simp_all [TestSpec, Interface.Pseudocode.failure]

/-- INTERNAL: Branch on joint eligibility before comparing the two raw bits.
TEXLINE: appendix/saturation.tex:92-99 -/
theorem guard_spec {n : ℕ} (q t q' t' : Fin n) (l r : Bool) (u : List α)
    (a : α) (w : List α) :
    TestSpec (if guardedShift (eligible .ordinary q t) (eligible .ordinary q' t') l r
      then shiftFailure l u a w else none) (t = q → t' = q' → l = r) := by
  have hf := failure_spec l u (a :: w) (u ++ [a]) (w ++ [a]) (by simp) (by simp)
  change TestSpec (shiftFailure l u a w) False at hf
  by_cases h : t = q
  · subst t
    by_cases h' : t' = q'
    · subst t'
      cases l <;> cases r <;> simp [guardedShift, eligible, TestSpec] at hf ⊢ <;> exact hf
    · simp [guardedShift, eligible, Ne.symm h', h', TestSpec]
  · simp [guardedShift, eligible, Ne.symm h, h, TestSpec]


/-- INTERNAL: Each refined table has one state per progress and leading pair. -/
theorem prepared_card (F : FDFA α) (q : Fin F.n) :
    Fintype.card (Fin (F.size q) × Fin F.n) = preparedSize F q := by
  simp [Fintype.card_prod, preparedSize, Nat.mul_comm]

/-- INTERNAL: Read the suffix jointly after the left derivative. Apply the right
derivative only at observation time. The root represents the empty suffix.
TEXLINE: appendix/saturation.tex:87-103 -/
theorem shiftAt_spec (F : FDFA α) (letters : List α) (hall : ∀ a, a ∈ letters)
    (q : Fin F.n) (u : List α) (a : α) :
    TestSpec (shiftAt F .ordinary letters (q,u) a)
      (∀ w, F.T.evalFrom q (a :: w) = q →
        A F q (a :: w) = A F (F.T.step q a) (w ++ [a])) := by
  let q' := F.T.step q a
  let d := prepared F q
  let e := prepared F q'
  let root := (leftDerivative F q a, e.start)
  let joint := d.inter e
  let good := fun z : (Fin (F.size q) × Fin F.n) × (Fin (F.size q') × Fin F.n) =>
    z.1.2 = q → (rightDerivative F q' a z.2).2 = q' →
      F.final q z.1.1 = F.final q' (rightDerivative F q' a z.2).1
  have search := explore_test_spec letters joint.step (shiftTest F .ordinary u q q' a)
    root (preparedSize F q * preparedSize F q') false good hall
    (by rw [Fintype.card_prod, prepared_card, prepared_card])
    (fun z w _ => guard_spec q z.1.2 q' (rightDerivative F q' a z.2).2
      (F.final q z.1.1) (F.final q' (rightDerivative F q' a z.2).1) u a w)
  have read (w : List α) : good (w.foldl joint.step root) ↔
      (F.T.evalFrom q (a :: w) = q → A F q (a :: w) = A F q' (w ++ [a])) := by
    have prod : w.foldl joint.step root = (d.eval (a :: w), e.eval w) :=
      product_run d e (leftDerivative F q a) e.start w
    rw [prod]
    change ( (d.eval (a :: w)).2 = q → (e.step (e.eval w) a).2 = q' →
      F.final q (d.eval (a :: w)).1 = F.final q' (e.step (e.eval w) a).1) ↔ _
    rw [← DFA.eval_append_singleton]
    unfold d e
    rw [prepared_run, prepared_run]
    exact ⟨fun h hl => h hl (shift_loop F q a w hl), fun h hl _ => h hl⟩
  refine search.1.congr ?_
  constructor
  · exact fun h w => (read w).mp (h _ w ⟨rfl,by simp⟩)
  · rintro h _ w ⟨rfl,_⟩
    exact (read w).mpr (h w)

/-- INTERNAL: The corrected shift phase exhausts exactly under ordinary shift stability.
TEXLINE: appendix/saturation.tex:80-104 -/
theorem ordinary_shifts_spec (F : FDFA α) (letters : List α) (hall : ∀ a, a ∈ letters) :
    TestSpec (shifts F .ordinary letters (access F letters)) (Sh F) := by
  unfold shifts Sh
  apply access_spec F letters hall
  intro q u _
  refine (find_spec letters _ _ (fun a _ => shiftAt_spec F letters hall q u a)).congr ?_
  exact ⟨fun h a => h a (hall a), fun h a _ => h a⟩


/-- PAPER: appendix/saturation.tex:159-162
Start the pigeonhole argument at position one so the reduced exponent is positive. -/
theorem positive_cutoff [Fintype V] (p : ℕ → V)
    (step : ∀ i j, p i = p j → p (i+1) = p (j+1)) (K : ℕ)
    (hk : Fintype.card V = K) (j : ℕ) (hj : 0 < j) :
    ∃ i, 0 < i ∧ i ≤ K ∧ p i = p j := by
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (K+1) => p (i.val+1)) (by simp [hk])
  have collision : ∃ i k, 0 < i ∧ i < k ∧ k ≤ K+1 ∧ p i = p k := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a.val+1, b.val+1, by omega, by omega, by omega, he⟩
    · exact ⟨b.val+1, a.val+1, by omega, by omega, by omega, he.symm⟩
  obtain ⟨i,k,hi,hik,hk',heq⟩ := collision
  have repeatEq (m : ℕ) : p (i+m) = p (k+m) := by
    induction m with
    | zero => exact heq
    | succ m ih => exact step _ _ ih
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j ≤ K
    · exact ⟨j,hj,h,rfl⟩
    obtain ⟨r,hr,hr',he'⟩ := ih (i+(j-k)) (by omega) (by omega)
    refine ⟨r,hr,hr',he'.trans ?_⟩
    simpa only [Nat.add_sub_of_le (show k ≤ j by omega)] using repeatEq (j-k)

/-- INTERNAL: One whole copy advances a prepared power endpoint. -/
theorem copy_step (F : FDFA α) (q : Fin F.n) (x : List α) (i : ℕ) :
    (prepared F q).evalFrom ((prepared F q).eval (W x i)) x =
      (prepared F q).eval (W x (i+1)) := by
  rw [back]
  unfold DFA.eval
  rw [DFA.evalFrom_of_append]


/-- INTERNAL: Exponent zero initializes the scan. Thereafter each iteration
reads a complete copy and compares with the first positive observation.
TEXLINE: appendix/saturation.tex:178-184 -/
theorem orbit_scan (F : FDFA α) (q : Fin F.n) (u x : List α) (hx : x ≠ [])
    (bound : ℕ) :
    TestSpec (orbit F q u x bound)
      (∀ j, 0 < j → j ≤ bound → A F q x = A F q (W x j)) := by
  let d := prepared F q
  let p := fun i => d.eval (W x i)
  let b := A F q x
  let f := fun (acc : (Fin (F.size q) × Fin F.n) × Option Bool × Option (Result α))
      (i : Fin bound) =>
    match acc.2.2 with
    | some _ => none
    | none =>
      let r := d.evalFrom acc.1 x
      let bit := F.final q r.1
      match acc.2.1 with
      | none => some (r, some bit, none)
      | some first =>
        let hit := if bit = first then none else powerFailure first u x (i.val + 1)
        some (r, some first, hit)
  have read (i : ℕ) : d.evalFrom (p i) x = p (i+1) := copy_step F q x i
  have bit (i : ℕ) : F.final q (p i).1 = A F q (W x i) := by
    unfold p d
    rw [prepared_run]; rfl
  have one : W x 1 = x := by simp [W]
  have rest (xs : List (Fin bound)) (i : ℕ) :
      TestSpec (scan f xs (p i, some b, none)).2.2
        (∀ j, i < j → j ≤ i + xs.length → b = A F q (W x j)) := by
    induction xs generalizing i with
    | nil =>
      simp only [scan, List.length_nil, Nat.add_zero, TestSpec]
      exact ⟨⟨fun _ j hj hj' => by omega,fun _ => trivial⟩, by simp⟩
    | cons a xs ih =>
      have step : f (p i, some b, none) a =
          some (p (i+1), some b, if A F q (W x (i+1)) = b then none
            else powerFailure b u x (a.val+1)) := by
        simp only [f, read, bit]
      rw [scan, step, List.length_cons]
      by_cases he : A F q (W x (i+1)) = b
      · simp only [he, ↓reduceIte]
        refine (ih (i+1)).congr ?_
        constructor
        · intro h j hj hj'
          by_cases hj0 : j = i+1
          · exact hj0.symm ▸ he.symm
          · exact h j (by omega) (by omega)
        · exact fun h j hj hj' => h j (by omega) (by omega)
      · have hit := failure_spec b u x u (W x (a.val+1)) hx
          (by rw [front]; simp [hx])
        change TestSpec (powerFailure b u x (a.val+1)) False at hit
        have hn : powerFailure b u x (a.val+1) ≠ none := fun h => hit.1.mp h
        have stop : (scan f xs (p (i+1), some b, powerFailure b u x (a.val+1))).2.2 =
            powerFailure b u x (a.val+1) := by
          cases hh : powerFailure b u x (a.val+1) with
          | none => contradiction
          | some r => cases xs <;> rfl
        simp only [he, ↓reduceIte, stop]
        exact hit.congr (iff_of_false id (fun h => he (h (i+1) (by omega) (by omega)).symm))
  change TestSpec (scan f (List.finRange bound) (d.start,none,none)).2.2 _
  have len := List.length_finRange (n := bound)
  generalize List.finRange bound = xs at len ⊢
  cases xs with
  | nil =>
    rw [List.length_nil] at len
    exact ⟨⟨fun _ j hj hj' => by omega, fun _ => rfl⟩,by simp [scan]⟩
  | cons a xs =>
    rw [List.length_cons] at len
    have start : f (d.start,none,none) a = some (p 1, some b, none) := by
      have h : d.evalFrom d.start x = p 1 := by unfold p; rw [one]; rfl
      simp only [f,h,bit,one,b]
    rw [scan, start]
    refine (rest xs 1).congr ?_
    constructor
    · intro h j hj hj'
      by_cases hj1 : j = 1
      · rw [hj1,one]
      · exact h j (by omega) (by omega)
    · exact fun h j hj hj' => h j (by omega) (by omega)


/-- INTERNAL: Agreement throughout the finite scan covers the entire positive orbit.
TEXLINE: appendix/saturation.tex:159-162 -/
theorem orbit_spec (F : FDFA α) (q : Fin F.n) (u x : List α) (hx : x ≠ []) :
    TestSpec (orbit F q u x (preparedSize F q))
      (∀ j, 0 < j → A F q x = A F q (W x j)) := by
  refine (orbit_scan F q u x hx _).congr ⟨?_,fun h j hj _ => h j hj⟩
  intro h j hj
  let p := fun i => (prepared F q).eval (W x i)
  have step (i k : ℕ) (he : p i = p k) : p (i+1) = p (k+1) := by
    unfold p at *
    rw [← copy_step, ← copy_step, he]
  obtain ⟨i,hi,hk,he⟩ := positive_cutoff p step _ (prepared_card F q) j hj
  unfold p at he
  rw [prepared_run, prepared_run, Prod.mk.injEq] at he
  exact (h i hi hk).trans (congrArg (F.final q) he.1)

/-- INTERNAL: A successful scan transfers from each positive representative to
all loops with the same prepared endpoint, using the preceding shift test.
TEXLINE: appendix/saturation.tex:144-157 -/
theorem ordinary_powersAt_spec (F : FDFA α) (letters : List α)
    (hall : ∀ a, a ∈ letters) (hs : Sh F) (q : Fin F.n) (u : List α)
    (hu : F.T.eval u = q) :
    TestSpec (powersAt F .ordinary letters (q,u)) (Pw F q) := by
  let d := prepared F q
  let paths := (explore letters d.step (fun _ _ => none) d.start (preparedSize F q) true).seen
  obtain ⟨hv,hc⟩ := paths_spec letters hall d _ (prepared_card F q).le true
  let check := fun e : (Fin (F.size q) × Fin F.n) × List α =>
    if eligible .ordinary q e.1.2 then orbit F q u e.2 (preparedSize F q) else none
  let pass := fun e : (Fin (F.size q) × Fin F.n) × List α =>
    e.1.2 = q → ∀ j, 0 < j → A F q e.2 = A F q (W e.2 j)
  have each (e) (he : e ∈ paths) : TestSpec (check e) (pass e) := by
    have hne := (hv e he).2 rfl
    by_cases ht : e.1.2 = q
    · simpa [check, pass, eligible, ht] using orbit_spec F q u e.2 hne
    · simp [check, pass, eligible, ht, Ne.symm ht, TestSpec]
  refine (find_spec paths check pass each).congr ?_
  constructor
  · intro h x hx hl j hj
    obtain ⟨y,hy⟩ := hc x (fun _ => hx)
    have he : (prepared F q).eval x = (prepared F q).eval y := (hv _ hy).1.symm
    have hl' : (d.eval x).2 = q := by unfold d; rw [prepared_run]; exact hl
    have hxy : A F q x = A F q y := by
      rw [prepared_run, prepared_run, Prod.mk.injEq] at he
      exact congrArg (F.final q) he.1
    exact hxy.trans ((h _ hy hl' j hj).trans
      (ordinary_power_substitution F hs q ⟨u,hu⟩ x y hl he j).symm)
  · intro hp e he hl
    have hv' := hv e he
    have eq : (prepared F q).eval e.2 = e.1 := hv'.1
    rw [prepared_run] at eq
    exact hp e.2 (hv'.2 rfl) ((congrArg Prod.snd eq).trans hl)

end Formalization69BohnIcalp25Automa.Analysis.OrdinaryCheck

open Formalization69BohnIcalp25Automa.Analysis.OrdinaryCheck
open Formalization69BohnIcalp25Automa.Interface.Pseudocode

/-- PAPER: sections/saturation.tex:14-18
Ordinary correctness of the representative decision with the joint shift guard. -/
theorem Formalization69BohnIcalp25Automa.Analysis.ordinary_correct_proof (hprior : Prior) {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α) : (Program.decision F .ordinary none).val = true ↔ Sat F .ordinary := by
  change (Program.Run F .ordinary).val.answer = true ↔ Sat F .ordinary
  rw [run_val_eq_pseudocode, ordinary_sat_iff_shift_power]
  let letters := Finset.univ.sort (α := α)
  have hall : ∀ a, a ∈ letters := fun a => (Finset.mem_sort _).mpr (Finset.mem_univ a)
  let entries := access F letters
  have sh := ordinary_shifts_spec F letters hall
  change (powerPhase F .ordinary letters entries (shifts F .ordinary letters entries)).answer =
    true ↔ _
  cases he : shifts F .ordinary letters entries with
  | some r =>
    have hn : ¬ Sh F := fun h => (show some r ≠ none by simp) (he.symm.trans (sh.1.mpr h))
    cases r with
    | yes => exact (sh.2 he).elim
    | no r t => simp [powerPhase, hn]
  | none =>
    have hs := sh.1.mp he
    have hp := access_spec F letters hall (powersAt F .ordinary letters) (Pw F)
      (ordinary_powersAt_spec F letters hall hs)
    simp only [powerPhase, hs, true_and, ← hp.1]
    unfold entries
    cases hh : (access F letters).findSome? (powersAt F .ordinary letters) with
    | none => simp [exhaustion]
    | some r =>
      cases r with
      | yes => exact (hp.2 hh).elim
      | no r t => simp [exhaustion]

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · Combined both ordinary search specifications with the semantic equivalence via `run_val_eq_pseudocode`.
* r1 · proved · Reduced positive orbit positions and transferred representative observations by rotating returning blocks.
* r1 · attempted · The projected final bit lacked an inferred pair type. Splitting the prepared equality first fixed it.
* r1 · attempted · Simplifying the queue scan changed the stored hit. Normalizing the pop invariant as well matched the continuation.
* r1 · attempted · An unrestricted append rewrite selected the nested suffix. Specifying each block and its suffix isolated the substitution.
* r1 · attempted · The stream initialization module lacked a compiled object. Generalized the finite prefix arguments from the binary gap proof using the imported stream definitions.
-/

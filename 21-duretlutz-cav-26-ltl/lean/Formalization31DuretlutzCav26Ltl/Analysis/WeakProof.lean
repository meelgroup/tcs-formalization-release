import Formalization31DuretlutzCav26Ltl.Model.Prior
import Formalization31DuretlutzCav26Ltl.Model.Program
import Formalization31DuretlutzCav26Ltl.Meta.ModelClosure
import Formalization31DuretlutzCav26Ltl.Analysis.RepresentativesProof
import Formalization31DuretlutzCav26Ltl.Analysis.LanguageProof
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice

/-!
# Ordered roots and uniform acceptance on reachable components

A reachable state is the supplied input or a representative of a finite key.
Strictly increasing tests let us realize each stored leaf by an assignment.
This accounts for every node and terminal in the MTDBA of main.tex:445-452.

For item 5 in main.tex:630-644 we use the loop from main.tex:1218-1230.
A repeated walk through two distinct states visits each arbitrarily late.
The wildcard argument counts the atom positions that can still affect the
truth function, so it remains valid after replacement of the syntax.

To justify the step from Boolean closure to this selector's actual labels,
compare the runs for the input and its negation. Complementing every key
preserves the search order, exchanges DNF and CNF, and negates every known
status. A mixed loop would therefore accept the same word in both runs,
contradicting language correctness applied to both obligations. This uses
the specific deterministic choice in Program beyond main.tex:609-623.
-/

namespace Formalization31DuretlutzCav26Ltl.Analysis

open Program
universe u v
variable {P : Type u} {T : Type v} [LinearOrder P]

/-- INTERNAL: Terminal replacement leaves the ordered tests unchanged.
TEXLINE: main.tex:426-468 -/
theorem weakMap (f : T → T) {a : P → Prop} {t : MTBDD P T} (h : t.ordered a) :
    (mapLeaves f t).ordered a := by
  induction t generalizing a with
  | leaf => trivial
  | test p l r il ir => exact ⟨h.1, il h.2.1, ir h.2.2⟩

/-- INTERNAL: Merging tests preserves order, including when the next variables tie.
TEXLINE: main.tex:426-468 -/
theorem weakApply (f : T → T → T) {a : P → Prop} {t s : MTBDD P T}
    (ht : t.ordered a) (hs : s.ordered a) : (applyLeaves f t s).ordered a := by
  induction t generalizing a s with
  | leaf x => exact weakMap (f x) hs
  | test p l r il ir =>
    rw [applyLeaves]
    induction s generalizing a with
    | leaf y => exact ⟨ht.1, il ht.2.1 trivial, ir ht.2.2 trivial⟩
    | test q x y ix iy =>
      rw [mergeAt]
      split
      · next hp =>
        have h : (MTBDD.test q x y).ordered (p < ·) := ⟨hp, hs.2⟩
        exact ⟨ht.1, il ht.2.1 h, ir ht.2.2 h⟩
      · next hp =>
        split
        · next hq =>
          have h : (MTBDD.test p l r).ordered (q < ·) := ⟨hq, ht.2⟩
          exact ⟨hs.1, ix h hs.2.1, iy h hs.2.2⟩
        · next hq =>
          have e := le_antisymm (le_of_not_gt hq) (le_of_not_gt hp)
          subst q
          exact ⟨ht.1, il ht.2.1 hs.2.1, ir ht.2.2 hs.2.2⟩

/-- INTERNAL: A path in an ordered diagram is realizable while preserving all
earlier bits. In particular every stored terminal is an actual successor.
TEXLINE: main.tex:454-458 -/
theorem weakLeaf {a : P → Prop} {t : MTBDD P T} {x : T} (ht : t.ordered a)
    (hx : MTBDD.leaf x ∈ t.subtrees) (v : Letter P)
    (ha : ∀ p q, a p → p < q → a q) :
    ∃ w, t.eval w = x ∧ ∀ p, ¬ a p → w p = v p := by
  induction t generalizing a v with
  | leaf y =>
    have e : x = y := MTBDD.leaf.inj (Set.mem_singleton_iff.mp hx)
    exact ⟨v, e.symm, fun _ _ => rfl⟩
  | test p l r il ir =>
    have keep (b : Bool) (w : Letter P)
        (h : ∀ q, ¬ p < q → w q = Function.update v p b q) :
        w p = b ∧ ∀ q, ¬ a q → w q = v q := by
      refine ⟨(h p (lt_irrefl p)).trans (Function.update_self ..), ?_⟩
      intro q hq
      exact (h q (fun hp => hq (ha p q ht.1 hp))).trans
        (Function.update_of_ne (show q ≠ p from fun he => hq (he.symm ▸ ht.1)) _ _)
    simp only [MTBDD.subtrees, Set.mem_insert_iff, Set.mem_union, reduceCtorEq, false_or] at hx
    rcases hx with hl | hr
    · obtain ⟨w, hw, he⟩ := il ht.2.1 hl (Function.update v p false) (fun _ _ => lt_trans)
      obtain ⟨hp, hk⟩ := keep false w he
      exact ⟨w, by rw [MTBDD.eval, hp]; exact hw, hk⟩
    · obtain ⟨w, hw, he⟩ := ir ht.2.2 hr (Function.update v p true) (fun _ _ => lt_trans)
      obtain ⟨hp, hk⟩ := keep true w he
      exact ⟨w, by rw [MTBDD.eval, hp]; exact hw, hk⟩

omit [LinearOrder P] in
/-- INTERNAL: A selected successor comes from a syntactic leaf of the raw root.
TEXLINE: main.tex:609-615 -/
theorem weakMappedLeaf (f : T → T) (t : MTBDD P T) (w : Letter P) :
    ∃ x, MTBDD.leaf x ∈ t.subtrees ∧ (mapLeaves f t).eval w = f x := by
  induction t with
  | leaf x => exact ⟨x, Set.mem_singleton _, rfl⟩
  | test p l r il ir =>
    rw [mapLeaves, MTBDD.eval, MTBDD.subtrees]
    split
    · obtain ⟨x, hx, he⟩ := ir
      exact ⟨x, Set.mem_insert_of_mem _ (Or.inr hx), he⟩
    · obtain ⟨x, hx, he⟩ := il
      exact ⟨x, Set.mem_insert_of_mem _ (Or.inl hx), he⟩

omit [LinearOrder P] in
/-- INTERNAL: Read a finite graph path as a sequence of assignments.
TEXLINE: main.tex:401-416 -/
theorem weakPath {D : Automaton P} {q r : Formula P}
    (h : Relation.ReflTransGen D.edge q r) :
    ∃ l, D.asDFA.evalFrom q l = r := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ edge ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨v, hv⟩ := edge
    exact ⟨l ++ [v], by rw [DFA.evalFrom_append_singleton, hl]; exact hv⟩

open Stream'

omit [LinearOrder P] in
/-- INTERNAL: Repeating a closed walk after a reachable prefix visits both
endpoints arbitrarily late, even if the component has exits.
TEXLINE: main.tex:412-416,1218-1230 -/
theorem weakRecur {D : Automaton P} {q r : Formula P} (hq : q ∈ D.Q)
    (h : SameSCC D q r) (hne : q ≠ r) :
    ∃ w : Word P, ∀ N : ℕ, ∃ n ≥ N, ∃ m ≥ N,
      D.asDFA.eval (w.take n) = q ∧ D.asDFA.eval (w.take m) = r := by
  obtain ⟨u, hu⟩ := weakPath hq
  obtain ⟨x, hx⟩ := weakPath h.1
  obtain ⟨y, hy⟩ := weakPath h.2
  have pos : x ++ y ≠ [] := by
    intro he
    rw [(List.append_eq_nil_iff.mp he).1, DFA.evalFrom_nil] at hx
    exact hne hx
  let w := cycle (x ++ y) pos
  have hw : w = (x ++ y) ++ₛ w := cycle_eq _ pos
  have shift (n : ℕ) :
      D.asDFA.evalFrom q (w.take ((x ++ y).length + n)) = D.asDFA.evalFrom q (w.take n) := by
    conv => lhs; rw [hw, ← append_take, DFA.evalFrom_of_append, DFA.evalFrom_of_append, hx, hy]
  have start : D.asDFA.evalFrom q (w.take x.length) = r := by
    rw [hw, append_append_stream, take_append_of_le_length _ _ _ le_rfl, List.take_length, hx]
  refine ⟨u ++ₛ w, fun N => ?_⟩
  suffices ∃ n ≥ N, ∃ m ≥ N,
      D.asDFA.evalFrom q (w.take n) = q ∧ D.asDFA.evalFrom q (w.take m) = r by
    obtain ⟨n, hn, m, hm, eq, er⟩ := this
    refine ⟨u.length + n, by omega, u.length + m, by omega, ?_⟩
    unfold DFA.eval
    rw [← append_take, ← append_take, DFA.evalFrom_of_append,
      DFA.evalFrom_of_append, show D.asDFA.evalFrom D.asDFA.start u = q from hu]
    exact ⟨eq, er⟩
  induction N with
  | zero => exact ⟨0, le_rfl, x.length, Nat.zero_le _, rfl, start⟩
  | succ N ih =>
    obtain ⟨n, hn, m, hm, eq, er⟩ := ih
    have := List.length_pos_of_ne_nil pos
    exact ⟨(x ++ y).length + n, by omega, (x ++ y).length + m, by omega,
      (shift n).trans eq, (shift m).trans er⟩

variable [Fintype P]

/-- PAPER: main.tex:426-452,523-549,609-623
Every transition root respects the order on propositions. -/
theorem weakRoot (ι q : Formula P) : ((translation ι).root q).ordered (fun _ => True) := by
  apply weakMap
  induction q with
  | ff | tt | next => trivial
  | atom => exact ⟨trivial, trivial, trivial⟩
  | neg _ ih => exact weakMap _ ih
  | bin _ _ _ il ir => exact weakApply _ il ir
  | eventually _ ih | always _ ih =>
    rw [rawTr]
    exact weakApply _ ih trivial
  | «until» _ _ il ir | weakUntil _ _ il ir | strongRelease _ _ il ir | release _ _ il ir =>
    rw [rawTr]
    exact weakApply _ ir (weakApply _ il trivial)

/-- INTERNAL: The unmodified input and the finite image of the key space
cover all reachable obligations, even when the start is not canonical.
TEXLINE: main.tex:519-526,609-623 -/
theorem weakCarrier (hp : Prior) {ι : Formula P} (hi : IsO ι) :
    (translation ι).Q.Finite ∧ ∀ q ∈ (translation ι).Q, IsO q := by
  classical
  let S := insert ι (Set.range (represent (s := support ι)))
  have mem (q : Formula P) (hq : q ∈ (translation ι).Q) : q ∈ S ∧ IsO q := by
    change Relation.ReflTransGen (translation ι).edge ι q at hq
    cases hq with
    | refl => exact ⟨Set.mem_insert _ _, hi⟩
    | @tail p _ h e =>
      obtain ⟨w, hw⟩ := e
      obtain ⟨x, hx, he⟩ := weakMappedLeaf (select ι) (rawTr p) w
      rw [← hw, show ((translation ι).root p).eval w = select ι x from he]
      exact ⟨Set.mem_insert_of_mem _ ⟨key (support ι) x, rfl⟩,
        (representativesProof hp P ι hi x ⟨p, h, hx⟩).2.1⟩
  have hs : S.Finite := (Set.finite_range _).insert _
  exact ⟨hs.subset (fun q hq => (mem q hq).1), fun q hq => (mem q hq).2⟩

section Dual

variable {s : List (Coordinate P)}

/-- INTERNAL: Complement the truth table, keeping its coordinate space. -/
def weakFlip (k : Key s) : Key s := fun ρ => !(k ρ)

/-- INTERNAL: Only the endpoint of a search path changes under complementation. -/
def weakMirror (p : Key s × List (Letter P)) := (weakFlip p.1, p.2)

omit [Fintype P] in
/-- INTERNAL: Complementation preserves comparisons even on a subset of rows. -/
theorem weakSame (k t : Key s) : sameKey (weakFlip k) (weakFlip t) = sameKey k t := by
  apply List.all_congr rfl
  intro ρ
  simp only [weakFlip]
  cases k ρ <;> cases t ρ <;> rfl

omit [Fintype P] in
/-- INTERNAL: The first path to each fresh key remains first under complementation. -/
theorem weakFresh (ks : List (Key s)) (ps : List (Key s × List (Letter P))) :
    freshPaths (ks.map weakFlip) (ps.map weakMirror) = (freshPaths ks ps).map weakMirror := by
  let step := fun (a : List (Key s) × List (Key s × List (Letter P))) p =>
    if a.1.any (sameKey p.1) then a else (p.1 :: a.1, p :: a.2)
  let flip := fun (a : List (Key s) × List (Key s × List (Letter P))) =>
    (a.1.map weakFlip, a.2.map weakMirror)
  have h (a p) : step (flip a) (weakMirror p) = flip (step a p) := by
    have eq : sameKey (weakFlip p.1) ∘ weakFlip = sameKey p.1 :=
      funext fun t => weakSame _ t
    simp only [step, flip, weakMirror, List.any_map, eq]
    split <;> rfl
  change ((ps.map weakMirror).foldl step (flip (ks, []))).2.reverse =
    (ps.foldl step (ks, [])).2.reverse.map weakMirror
  rw [List.foldl_map, List.foldl_hom flip (g₁ := step) h, List.map_reverse]

omit [Fintype P] in
/-- INTERNAL: The two searches keep the same words, including ties and failed searches.
Each letter acts by precomposition and hence commutes with complement. -/
theorem weakSearch (vs : List (Letter P)) (k : Key s) (n : ℕ) (ks : List (Key s))
    (ps : List (Key s × List (Letter P))) :
    searchReturn vs (weakFlip k) n (ks.map weakFlip) (ps.map weakMirror) =
      searchReturn vs k n ks ps := by
  induction n generalizing ks ps with
  | zero => rfl
  | succ n ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      let more := fun (p : Key s × List (Letter P)) =>
        vs.map fun v => (progress p.1 v, p.2 ++ [v])
      let paths := (p :: ps).flatMap more
      have hpaths : ((p :: ps).map weakMirror).flatMap more = paths.map weakMirror := by
        unfold paths
        rw [List.flatMap_map, List.map_flatMap]
        apply List.flatMap_congr
        intro a _
        unfold more
        rw [List.map_map]
        rfl
      have hfind : (paths.map weakMirror).find? (fun p => sameKey (weakFlip k) p.1) =
          (paths.find? (fun p => sameKey k p.1)).map weakMirror := by
        rw [List.find?_map]
        simp only [Function.comp_def, weakMirror, weakSame]
      rw [List.map_cons, searchReturn, searchReturn]
      all_goals try exact List.cons_ne_nil _ _
      dsimp only
      rw [← List.map_cons, hpaths, hfind, weakFresh]
      cases paths.find? (fun p => sameKey k p.1) with
      | some p => rfl
      | none =>
        have hi := ih ((freshPaths ks paths).map Prod.fst ++ ks) (freshPaths ks paths)
        rw [List.map_append, List.map_map] at hi
        simp only [Option.map_none, List.map_map]
        exact hi

/-- INTERNAL: A complemented key uses the same return stream, so its read-off
has the opposite polarity. -/
theorem weakRead (k : Key s) : readOff (weakFlip k) = !(readOff k) := by
  have e : returnWord (weakFlip k) = returnWord k := by
    unfold returnWord
    exact weakSearch _ k _ [k] [(k, [])]
  unfold readOff
  rw [e]
  rfl

/-- INTERNAL: Complementary rows exchange the folded constants and negate
known labels. Wildcards remain wildcards.
TEXLINE: main.tex:551-594 -/
def weakStatus (x y : Formula P) : Prop :=
  label y = (label x).map Bool.not ∧ (y = .tt ↔ x = .ff) ∧ (y = .ff ↔ x = .tt)

omit [Fintype P] in
/-- INTERNAL: De Morgan duality survives the two constant folds. -/
theorem weakAnd {x y a b : Formula P} (h : weakStatus x y) (g : weakStatus a b) :
    weakStatus (foldBin .conj x a) (foldBin .disj y b) := by
  have hc : foldBin .conj x a =
      if x = .ff ∨ a = .ff then .ff else if x = .tt then a else if a = .tt then x
      else .bin .conj x a := by
    unfold foldBin
    split <;> simp_all
  have hd : foldBin .disj y b =
      if y = .tt ∨ b = .tt then .tt else if y = .ff then b else if b = .ff then y
      else .bin .disj y b := by
    unfold foldBin
    split <;> simp_all
  rw [hc, hd]
  simp only [h.2.1, g.2.1, h.2.2, g.2.2]
  split
  · simp [weakStatus, label]
  split
  · exact g
  split
  · exact h
  simp only [weakStatus, label, h.1, g.1, reduceCtorEq, iff_self, and_true]
  cases label x with
  | none => cases label a <;> rfl
  | some v =>
    cases label a with
    | none => rfl
    | some w => cases v <;> cases w <;> rfl

omit [Fintype P] [LinearOrder P] in
/-- INTERNAL: Negating a known bit twice recovers it, and fixes the wildcard. -/
theorem weakSymm {x y : Formula P} (h : weakStatus x y) : weakStatus y x := by
  refine ⟨?_, h.2.2.symm, h.2.1.symm⟩
  rw [h.1]
  cases label x <;> simp

omit [Fintype P] in
/-- INTERNAL: Pair matching rows with excluded rows, or combine those rows
with exchanged outer connectives. -/
theorem weakFold {A : Type u} (xs : List A) (d : Bool) (f g : A → Formula P)
    (h : ∀ t, weakStatus (f t) (g t)) :
    weakStatus
      (xs.foldr (fun t z => foldBin (if d then .conj else .disj) (f t) z)
        (if d then .tt else .ff))
      (xs.foldr (fun t z => foldBin (if !d then .conj else .disj) (g t) z)
        (if !d then .tt else .ff)) := by
  induction xs with
  | nil => cases d <;> simp [weakStatus, label]
  | cons t xs ih =>
    cases d
    · exact weakSymm (weakAnd (weakSymm (h t)) (weakSymm ih))
    · exact weakAnd (h t) ih

omit [Fintype P] in
/-- INTERNAL: Each literal's polarity is reversed when swapping DNF with CNF. -/
theorem weakRow (d : Bool) (xs : List {c // c ∈ s}) (ρ : {c // c ∈ s} → Bool) :
    weakStatus (rowFormula d xs ρ) (rowFormula (!d) xs ρ) := by
  unfold rowFormula
  apply weakFold
  intro t
  have neg (x : Formula P) : weakStatus x (foldNeg x) := by
    cases x <;> simp [weakStatus, foldNeg, label]
  cases d <;> cases ρ t <;> first | exact neg _ | exact weakSymm (neg _)

/-- INTERNAL: The two representations filter exactly the same coordinates
and rows. Their syntax therefore has complementary status.
TEXLINE: main.tex:551-585,609-623 -/
theorem weakRep (k : Key s) : weakStatus (represent k) (represent (weakFlip k)) := by
  have he : essential (weakFlip k) = essential k := by
    funext c
    apply List.any_congr rfl
    intro ρ
    unfold weakFlip
    cases k (Function.update ρ c false) <;> cases k (Function.update ρ c true) <;> rfl
  have hf : (fun ρ => weakFlip k ρ == !readOff k) = (fun ρ => k ρ == readOff k) := by
    funext ρ
    unfold weakFlip
    cases k ρ <;> cases readOff k <;> rfl
  unfold represent
  simp only [he, weakRead, hf]
  split
  · unfold weakFlip
    cases k (fun _ => false) <;> simp [weakStatus, label]
  · generalize readOff k = d
    cases d
    · exact weakFold _ true _ _ (weakRow false (s.attach.filter (essential k)))
    · exact weakFold _ false _ _ (weakRow true (s.attach.filter (essential k)))

omit [Fintype P] in
/-- PAPER: main.tex:461-468
Pointwise evaluation for both operations, on a single assignment. -/
theorem weakPoint (v : Letter P) :
    (∀ (f : T → T) (t : MTBDD P T), (mapLeaves f t).eval v = f (t.eval v)) ∧
    (∀ (f : T → T → T) (t r : MTBDD P T),
      (applyLeaves f t r).eval v = f (t.eval v) (r.eval v)) := by
  have unary (f : T → T) (t : MTBDD P T) : (mapLeaves f t).eval v = f (t.eval v) := by
    induction t with
    | leaf => rfl
    | test p l r il ir =>
      rw [mapLeaves, MTBDD.eval, MTBDD.eval]
      split <;> assumption
  refine ⟨unary, ?_⟩
  intro f t r
  induction t generalizing r with
  | leaf x => exact unary (f x) r
  | test p a b ia ib =>
    rw [applyLeaves, MTBDD.eval]
    induction r with
    | leaf x =>
      rw [mergeAt, MTBDD.eval, MTBDD.eval]
      split
      · exact ib (.leaf x)
      · exact ia (.leaf x)
    | test q l r il ir =>
      rw [mergeAt, MTBDD.eval]
      split
      · rw [MTBDD.eval, ia, ib, MTBDD.eval]
        split <;> rfl
      split
      · rw [MTBDD.eval, il, ir]
        split <;> rfl
      · have : p = q := le_antisymm (le_of_not_gt ‹¬ q < p›) (le_of_not_gt ‹¬ p < q›)
        subst q
        rw [MTBDD.eval, ia, ib]
        split <;> rfl

/-- INTERNAL: Pull an arbitrary valuation back along one letter. The delay-zero
coordinates use the structural transition of their base.
TEXLINE: main.tex:531-549,617-619 -/
def weakSubst (v : Letter P) (ρ : Coordinate P → Bool) : Coordinate P → Bool
  | (b, 0) => propValue ((rawTr b).eval v) 0 ρ
  | (b, d+1) => ρ (b, d)

/-- INTERNAL: One step installs canonical syntax while pulling back its entire
truth function. This also applies to the unmodified start.
TEXLINE: main.tex:609-623 -/
theorem weakStep (hp : Prior) {ι q : Formula P} (hi : IsO ι) (hq : q ∈ (translation ι).Q)
    (v : Letter P) :
    let t := (translation ι).asDFA.step q v
    t ∈ (translation ι).Q ∧ t = select ι t ∧
    ∀ ρ, propValue t 0 ρ = propValue q 0 (weakSubst v ρ) := by
  refine ⟨Relation.ReflTransGen.tail hq ⟨v, rfl⟩, ?_⟩
  obtain ⟨m, a⟩ := weakPoint (T := Formula P) v
  have leaf (t : MTBDD P (Formula P)) : MTBDD.leaf (t.eval v) ∈ t.subtrees := by
    obtain ⟨x, hx, he⟩ := weakMappedLeaf id t v
    rw [m] at he
    exact (show t.eval v = x from he).symm ▸ hx
  have eq := (representativesProof hp P ι hi _ ⟨q, hq, leaf (rawTr q)⟩).2.2.1
  change (mapLeaves (select ι) (rawTr q)).eval v = _ ∧ _
  simp only [Automaton.asDFA, translation, translateWith, tr, m]
  constructor
  · unfold Program.select key at *
    rw [eq]
  intro ρ
  rw [congrFun eq]
  have shift (b : Formula P) (d : ℕ) :
      propValue b (d+1) (weakSubst v ρ) = propValue b d ρ := by
    induction b generalizing d <;> simp_all only [propValue, weakSubst]
  have neg (x : Formula P) : propValue (foldNeg x) 0 ρ = !propValue x 0 ρ := by
    cases x <;> rfl
  have bin (op : BoolOp) (x y : Formula P) :
      propValue (foldBin op x y) 0 ρ = boolean op (propValue x 0 ρ) (propValue y 0 ρ) := by
    unfold foldBin
    split <;> simp [propValue, boolean, neg]
  clear eq hq
  induction q with
  | neg x ih => rw [rawTr, m, neg, ih, propValue]
  | bin op x y ix iy => rw [rawTr, a, bin, ix, iy, propValue]
  | next x => exact (shift x 0).symm
  | _ => rfl

/-- INTERNAL: The actual runs for the input and its negation see complementary
truth functions and their provisional labels negate one another.
TEXLINE: main.tex:519-526,551-585 -/
theorem weakPairs (hp : Prior) {ι : Formula P} (hi : IsO ι) (w : Word P) (n : ℕ) :
    let D := translation ι
    let E := translation (.neg ι)
    let q := D.asDFA.eval (w.take n)
    let r := E.asDFA.eval (w.take n)
    q ∈ D.Q ∧ r ∈ E.Q ∧ (∀ ρ, propValue r 0 ρ = !(propValue q 0 ρ)) ∧
      label r = (label q).map Bool.not := by
  dsimp only
  induction n with
  | zero => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, fun _ => rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hq, hr, val, _⟩ := ih
    obtain ⟨hq', eq, vq⟩ := weakStep hp hi hq (w.get n)
    obtain ⟨hr', er, vr⟩ := weakStep hp (.neg hi) hr (w.get n)
    rw [take_succ', DFA.eval_append_singleton, DFA.eval_append_singleton]
    have step := fun ρ => (vr ρ).trans ((val _).trans (congrArg Bool.not (vq ρ).symm))
    refine ⟨hq', hr', step, ?_⟩
    let q := (translation ι).asDFA.step ((translation ι).asDFA.eval (w.take n)) (w.get n)
    let r := (translation (.neg ι)).asDFA.step
      ((translation (.neg ι)).asDFA.eval (w.take n)) (w.get n)
    have hk : key (support ι) r = weakFlip (key (support ι) q) :=
      funext fun ρ => step (extend ρ)
    change label r = (label q).map Bool.not
    rw [show r = represent (key (support ι) r) from er,
      show q = represent (key (support ι) q) from eq, hk]
    exact (weakRep _).1

/-- INTERNAL: An observation determined by the first k atom positions ignores
all temporal coordinates. The bound concerns the function, so representative
replacement cannot invalidate it.
TEXLINE: main.tex:1153-1161 -/
def weakBound (q : Formula P) (k : ℕ) : Prop :=
  ∀ ρ τ : Coordinate P → Bool, (∀ (p : P) (d : ℕ), d < k → ρ (.atom p, d) = τ (.atom p, d)) →
    propValue q 0 ρ = propValue q 0 τ

omit [Fintype P] [LinearOrder P] in
/-- PAPER: main.tex:584-587,1153-1161
The wildcard depends only on a bounded number of letters. The total X count
bounds the nesting depth mentioned in the paper. -/
theorem weakWild {q : Formula P} (h : label q = none) : weakBound q (nextCount q + 1) := by
  intro ρ τ e
  have aux (x : Formula P) (hx : label x = none) (d : ℕ) (hd : d + nextCount x ≤ nextCount q) :
      propValue x d ρ = propValue x d τ := by
    induction x generalizing d with
    | atom p => exact e p d (by omega)
    | next x ih =>
      rw [nextCount] at hd
      exact ih hx (d+1) (by omega)
    | neg x ih =>
      have hn : label x = none := by
        rw [label] at hx
        cases he : label x <;> simp_all
      exact congrArg Bool.not (ih hn d hd)
    | bin op x y ix iy =>
      have hb : ∀ (o : BoolOp) (s t : Status), combineStatus o s t = none →
          s = none ∧ t = none := by
        intro o s t
        cases o <;> cases s <;> cases t <;> simp [combineStatus]
      obtain ⟨hl, hr⟩ := hb op (label x) (label y) hx
      rw [nextCount] at hd
      exact congrArg₂ (boolean op) (ix hl d (by omega)) (iy hr d (by omega))
    | _ => simp [label] at hx
  exact aux q h 0 (by omega)

/-- INTERNAL: Reading one letter shortens the remaining atom horizon.
TEXLINE: main.tex:1153-1161 -/
theorem weakReduce (hp : Prior) {ι q : Formula P} (hi : IsO ι) (hq : q ∈ (translation ι).Q)
    (v : Letter P) {k : ℕ} (hk : weakBound q k) :
    weakBound ((translation ι).asDFA.step q v) (k-1) := by
  intro ρ τ e
  have step := (weakStep hp hi hq v).2.2
  rw [step, step]
  apply hk
  intro p d hd
  cases d with
  | zero =>
    simp only [weakSubst, rawTr, MTBDD.eval]
    split <;> rfl
  | succ d => exact e p d (by omega)

/-- INTERNAL: A zero horizon makes the whole table constant, so no coordinate
is essential and the representative is one of the two Boolean terminals.
TEXLINE: main.tex:609-623,1153-1161 -/
theorem weakZero {ι q : Formula P} (hq : q = select ι q) (h : weakBound q 0) :
    label q ≠ none := by
  let b := propValue q 0 (fun _ => false)
  have he : key (support ι) q = fun _ => b :=
    funext fun ρ => h (extend ρ) _ (by simp)
  unfold Program.select at hq
  rw [he] at hq
  rw [hq]
  cases b <;> simp [represent, essential, label]

/-- PAPER: main.tex:630-644,1153-1161
A state visited arbitrarily late has definite status. -/
theorem weakKnown (hp : Prior) {ι q : Formula P} (hi : IsO ι) (w : Word P)
    (visits : ∀ N : ℕ, ∃ n ≥ N, (translation ι).asDFA.eval (w.take n) = q) :
    label q ≠ none := by
  intro hw
  let run := fun n => (translation ι).asDFA.eval (w.take n)
  obtain ⟨n, _, hn⟩ := visits 0
  let k := nextCount q + 1
  have bound (i : ℕ) : weakBound (run (n+i)) (k-i) := by
    induction i with
    | zero =>
      change weakBound (run n) k
      rw [show run n = q from hn]
      exact weakWild hw
    | succ i ih =>
      change weakBound ((translation ι).asDFA.eval (w.take (n+i+1))) _
      rw [take_succ', DFA.eval_append_singleton, show k-i.succ = k-i-1 by omega]
      exact weakReduce hp hi (weakPairs hp hi w (n+i)).1 _ ih
  obtain ⟨m, hm, he⟩ := visits (n+k+1)
  have hz := bound (m-n)
  rw [show n + (m-n) = m by omega, show k-(m-n) = 0 by omega, show run m = q from he] at hz
  apply weakZero (ι := ι) _ hz hw
  rw [show m = m-1+1 by omega, take_succ', DFA.eval_append_singleton] at he
  rw [← he]
  exact (weakStep hp hi (weakPairs hp hi w (m-1)).1 _).2.1

end Dual

end Formalization31DuretlutzCav26Ltl.Analysis

/-- PAPER: main.tex:658-665
Proof-side owner for `Formalization31DuretlutzCav26Ltl.formalization31duretlutzcav26ltl_weak`; its statement is fixed by the proof charter. -/
theorem Formalization31DuretlutzCav26Ltl.Analysis.weakProof (hprior : Prior)
    (P : Type u) [Fintype P] [LinearOrder P] (ι : Formula P) (hι : IsO ι) :
    IsMTDWA (Program.translation ι) := by
  constructor
  · obtain ⟨hfin, ho⟩ := weakCarrier hprior hι
    refine ⟨inferInstance, hfin, Relation.ReflTransGen.refl, ?_, ?_, ?_⟩
    · have sub (t : MTBDD P (Formula P)) : t.subtrees.Finite := by
        induction t with
        | leaf => exact Set.finite_singleton _
        | test _ _ _ il ir => exact (il.union ir).insert _
      apply (hfin.biUnion (t := fun q => ((Program.translation ι).root q).subtrees)
        (fun _ _ => sub _)).subset
      rintro t ⟨q, hq, ht⟩
      exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, ht⟩⟩
    · rintro r ⟨q, hq, hr⟩
      obtain ⟨v, hv, _⟩ := weakLeaf (weakRoot ι q) hr (fun _ => false) (by simp)
      exact Relation.ReflTransGen.tail hq ⟨v, hv⟩
    · intro q hq
      refine ⟨ho q hq, weakRoot ι q, ?_⟩
      intro v
      exact ⟨_, ⟨Relation.ReflTransGen.tail hq ⟨v, rfl⟩, rfl⟩, fun _ h => h.2.symm⟩
  · intro q hq r hr h
    by_cases e : q = r
    · rw [e]
    obtain ⟨w, hw⟩ := weakRecur hq h e
    suffices ∀ q r : Formula P,
        (∀ N : ℕ, ∃ n ≥ N, ∃ m ≥ N, (Program.translation ι).asDFA.eval (w.take n) = q ∧
          (Program.translation ι).asDFA.eval (w.take m) = r) →
        (Program.translation ι).acc q = true → (Program.translation ι).acc r = true by
      apply Bool.eq_iff_iff.mpr
      refine ⟨this q r hw, this r q ?_⟩
      intro N
      obtain ⟨n, hn, m, hm, eq, er⟩ := hw N
      exact ⟨m, hm, n, hn, er, eq⟩
    intro a b visit ha
    have accepts : w ∈ autLang (Program.translation ι) := by
      intro N
      obtain ⟨n, hn, _, _, eq, _⟩ := visit N
      exact ⟨n, hn, by rw [eq]; exact ha⟩
    rw [← languageProof hprior P ι hι] at accepts
    have rejects : w ∉ autLang (Program.translation (.neg ι)) := by
      rw [← languageProof hprior P _ (.neg hι)]
      exact fun hneg => hneg accepts
    have definite : Program.label b ≠ none := by
      apply weakKnown hprior hι w
      intro N
      obtain ⟨_, _, m, hm, _, er⟩ := visit N
      exact ⟨m, hm, er⟩
    change Program.finalLabel b = true
    unfold Program.finalLabel
    cases hb : Program.label b with
    | none => exact (definite hb).elim
    | some bit =>
      cases bit with
      | true => rfl
      | false =>
        exfalso
        apply rejects
        intro N
        obtain ⟨_, _, m, hm, _, er⟩ := visit N
        refine ⟨m, hm, ?_⟩
        have dual := (weakPairs hprior hι w m).2.2.2
        rw [er, hb] at dual
        change Program.finalLabel _ = true
        unfold Program.finalLabel
        rw [dual]
        rfl

/-! ### Run record

* Proved SCC uniformity by applying language correctness to the input and its negation.
* The leaf case of binary evaluation needed both evaluation equations before splitting.
* Inference for the outer fold left the polarity unresolved until each case supplied it explicitly.
* Simplifying the return search side goals also reduced the main goal, so only nonemptiness is discharged there.
* Symmetry of a negated equality required Ne.symm after the case split.

* The installed LanguageProof object lacked LanguageRun.settlesL, so the direct last step failed.
  `obtain ⟨k, hk⟩ := LanguageRun.settlesL hprior hι w`
  `obtain ⟨n, hn, m, hm, eq, er⟩ := hw k`
  `rw [← eq, ← er]`
  `exact Bool.eq_iff_iff.mpr ((hk n hn).trans (hk m hm).symm)`
* Rewriting DFA.eval twice failed because the first rewrite handled both endpoints.
* The branch assignment proof needed an explicit inequality type before transporting membership.
-/

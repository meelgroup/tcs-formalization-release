import Formalization69BohnIcalp25Automa.Model.Prelude
import Formalization69BohnIcalp25Automa.Model.Operations
import Formalization69BohnIcalp25Automa.Model.Program
import Formalization69BohnIcalp25Automa.Model.Prior
import Formalization69BohnIcalp25Automa.Meta.ModelClosure
import Formalization69BohnIcalp25Automa.Interface.Encoding
import Formalization69BohnIcalp25Automa.Interface.Pseudocode
import Formalization69BohnIcalp25Automa.Interface.ProgramModel

/-!
# Polynomial work of the two decision branches

The bounds count unit-rate operations on the actual charged computation.
They do not require a semantic completeness property of the representative test.
-/

namespace Formalization69BohnIcalp25Automa.Analysis.TimeCost

open Arlib.Computation Arlib.Computation.Charged Program Model.Operations
open Model.Operations renaming Task → WorkM

variable {α β V : Type}

/-- INTERNAL: A single monomial majorizes the budget on positive input sizes. -/
def Poly (f : ℕ → ℕ) : Prop := ∃ C d : ℕ, ∀ n, 0 < n → f n ≤ C * n ^ d

/-- INTERNAL: Fixed overhead has degree zero. -/
theorem Poly.const (c : ℕ) : Poly (fun _ => c) :=
  ⟨c, 0, fun _ _ => by simp⟩

/-- INTERNAL: The input size has degree one. -/
theorem Poly.input : Poly (fun n => n) :=
  ⟨1, 1, fun _ _ => by simp⟩

/-- INTERNAL: Combine costs of consecutive phases. -/
theorem Poly.add {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun n => f n + g n) := by
  obtain ⟨a, i, ha⟩ := hf
  obtain ⟨b, j, hb⟩ := hg
  refine ⟨a+b, i+j, fun n hn => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((ha n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_add_right i j))))
    ((hb n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_add_left j i))))

/-- INTERNAL: Multiply an iteration bound by a per-iteration budget. -/
theorem Poly.mul {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun n => f n * g n) := by
  obtain ⟨a, i, ha⟩ := hf
  obtain ⟨b, j, hb⟩ := hg
  refine ⟨a*b, i+j, fun n hn => ?_⟩
  rw [Nat.pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul (ha n hn) (hb n hn)

/-- INTERNAL: A budget bounds additive list growth and pays for linear scans
of a list up to the resulting size bound. -/
def Grow (xs : List α) (p : WorkM (List α)) (b : ℕ) : Prop :=
  p.val.length ≤ xs.length + b ∧ steps rate p ≤ b * (xs.length + b + 1)

/-- INTERNAL: A larger budget preserves both estimates. -/
theorem Grow.mono {xs : List α} {p : WorkM (List α)} {b c : ℕ}
    (hp : Grow xs p b) (h : b ≤ c) : Grow xs p c :=
  ⟨hp.1.trans (by omega), hp.2.trans (Nat.mul_le_mul h (by omega))⟩

/-- INTERNAL: The intermediate list fits in the sum of the two growth budgets. -/
theorem Grow.bind {xs : List α} {p : WorkM (List α)} {g : List α → WorkM (List α)}
    {b c : ℕ} (hp : Grow xs p b) (hg : Grow p.val (g p.val) c) :
    Grow xs (p >>= g) (b + c) := by
  have h := hp.1
  unfold Grow
  rw [val_bind, steps_bind, Nat.add_mul]
  exact ⟨hg.1.trans (by omega), Nat.add_le_add
    (hp.2.trans (Nat.mul_le_mul_left _ (by omega)))
    (hg.2.trans (Nat.mul_le_mul_left _ (by omega)))⟩

/-- INTERNAL: Pay for a prefix of the computation without changing the input list. -/
theorem Grow.pre {xs : List α} {p : WorkM β} {g : β → WorkM (List α)}
    {b c : ℕ} (hp : steps rate p ≤ b) (hg : Grow xs (g p.val) c) :
    Grow xs (p >>= g) (b + c) := by
  unfold Grow
  rw [val_bind, steps_bind, Nat.add_mul]
  exact ⟨hg.1.trans (by omega), Nat.add_le_add
    (hp.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    (hg.2.trans (Nat.mul_le_mul_left _ (by omega)))⟩

/-- INTERNAL: The fold adds at most one growth budget per iteration. -/
theorem Grow.fold {f : List α → β → WorkM (List α)} {b : ℕ}
    (l : List β) (xs : List α) (hf : ∀ ys a, Grow ys (f ys a) b) :
    Grow xs (foldl f l xs) (l.length * b) := by
  induction l generalizing xs with
  | nil => simp [Grow, steps]
  | cons a l ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Grow.bind (g := foldl f l) (hf xs a) (ih _)

/-- INTERNAL: Each of the six operation classes has unit price. -/
@[simp] theorem unit_rate (o : Work) : rate.cost o = 1 := rfl

/-- INTERNAL: Uniform syntax has polynomial additive growth for any polynomial
bound on its fixed counter, independently of the current list length.
TEXLINE: sections/saturation.tex:14-18 -/
theorem uniform_growth_steps {p : Transform} (hp : Uniform p) {K : ℕ → ℕ} (hk : Poly K) :
    ∃ P, Poly P ∧ ∀ n k, k ≤ K n → ∀ xs, Grow xs (p k xs) (P n) := by
  induction hp with
  | seq _ _ ihf ihg =>
    obtain ⟨f, hf, h⟩ := ihf
    obtain ⟨g, hg, j⟩ := ihg
    exact ⟨_, hf.add hg, fun n k hn xs => Grow.bind (h n k hn xs) (j n k hn _)⟩
  | branch _ _ ihf ihg =>
    obtain ⟨f, hf, h⟩ := ihf
    obtain ⟨g, hg, j⟩ := ihg
    refine ⟨_, (Poly.const 1).add ((Poly.const 1).add (hf.add hg)), ?_⟩
    intro n k hn xs
    apply Grow.pre (by simp [front])
    apply Grow.pre (by simp [same, test])
    split
    · exact (h n k hn xs).mono (Nat.le_add_right _ _)
    · exact (j n k hn xs).mono (Nat.le_add_left _ _)
  | loop _ ih =>
    obtain ⟨f, hf, h⟩ := ih
    refine ⟨_, hk.mul ((Poly.const 1).add hf), ?_⟩
    intro n k hn xs
    unfold repeatFor
    refine Grow.mono (Grow.fold _ _ ?_) (Nat.mul_le_mul (by simpa using hn) le_rfl)
    intro ys i
    apply Grow.pre (by simp [visit])
    exact h n k hn ys
  | _ =>
    refine ⟨_, Poly.const 4, ?_⟩
    intro n k hn xs
    simp [Grow, push, front, rest, predecessor, successor, enqueue]
    all_goals omega

/-- INTERNAL: An append scans the old spine and writes one element. -/
theorem Grow.enqueueOne (xs : List α) (x : α) : Grow xs (enqueue xs x) 1 := by
  simp [Grow, enqueue]

/-- INTERNAL: Bound a row fold by a common upper bound on the row length. -/
theorem Grow.fold_le {f : List α → β → WorkM (List α)} {b n : ℕ}
    {l : List β} {xs : List α} (hl : l.length ≤ n) (hf : ∀ ys a, Grow ys (f ys a) b) :
    Grow xs (foldl f l xs) (n * b) :=
  (Grow.fold l xs hf).mono (Nat.mul_le_mul_right _ hl)

/-- INTERNAL: Each progress dimension is bounded by the original maximum. -/
theorem size_le (F : FDFA α) (q : Fin F.n) : F.size q ≤ F.k :=
  Finset.le_sup (f := F.size) (Finset.mem_univ q)

/-- INTERNAL: Enumeration supplies exactly one entry for each alphabet symbol. -/
theorem letters_length (α : Type) [Fintype α] [LinearOrder α] :
    (alphabet α).val.length = Fintype.card α := by
  simp [alphabet]

/-- INTERNAL: Serialization budget with n bounding each of the three input
dimensions. The inner rows contain one flag and one transition per letter. -/
def tableBudget (n : ℕ) : ℕ :=
  let transitions := n * (1 + (1 + 1))
  let progress := n * (1 + (1 + (1 + transitions)))
  let rows := n * (1 + (transitions + (1 + (1 + (1 + (1 + ((n+1) + progress)))))))
  (n+1)*(n+1) + ((n+1) + (1 + ((n+1) + (1 + (1 + (1 + (1 + rows)))))))

/-- INTERNAL: Charge the enumerations, all table lookups and the successive
appends to the growing serialized table. -/
theorem table_growth [Fintype α] [LinearOrder α] (F : FDFA α) (n : ℕ)
    (hn : F.n ≤ n) (hk : F.k ≤ n) (hs : Fintype.card α ≤ n) :
    Grow [] (table F) (tableBudget n) := by
  have hl := (letters_length α).le.trans hs
  unfold table tableBudget
  apply Grow.pre
  · simp [alphabet]
    exact Nat.mul_le_mul (by omega) (by omega)
  apply Grow.pre (by simpa [indices] using hn)
  apply Grow.pre (by simp [dimension])
  apply Grow.pre (by simpa [count] using hl)
  apply Grow.pre (by simp [start])
  apply Grow.bind (by simp [Grow, push])
  apply Grow.bind (Grow.enqueueOne _ _)
  apply Grow.bind (Grow.enqueueOne _ _)
  apply Grow.fold_le (by simpa [indices] using hn)
  intro xs q
  have hq := (size_le F q).trans hk
  apply Grow.pre (by simp [visit])
  apply Grow.bind
  · apply Grow.fold_le hl
    intro row a
    apply Grow.pre (by simp [visit])
    apply Grow.pre (by simp [transition])
    exact Grow.enqueueOne _ _
  apply Grow.pre (by simp [dimension])
  apply Grow.pre (by simp [start])
  apply Grow.bind (Grow.enqueueOne _ _)
  apply Grow.bind (Grow.enqueueOne _ _)
  apply Grow.pre (by simpa [indices] using hq)
  apply Grow.fold_le (by simpa [indices] using hq)
  intro rows p
  apply Grow.pre (by simp [visit])
  apply Grow.pre (by simp [finalBit])
  apply Grow.bind (Grow.enqueueOne _ _)
  apply Grow.fold_le hl
  intro row a
  apply Grow.pre (by simp [visit])
  apply Grow.pre (by simp [transition])
  exact Grow.enqueueOne _ _

/-- INTERNAL: The table and the selected transform are both charged on the
same run, with the table's actual length as the loop counter. -/
theorem decision_some_steps (p : {p : Transform // Uniform p}) (m : Mode) :
    ∃ C d : ℕ, ∀ {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α),
      steps rate (decision F m (some p)) ≤ C * (F.n + F.k + Fintype.card α + 1)^d := by
  have ht : Poly tableBudget := by
    unfold tableBudget
    repeat' first | apply Poly.add | apply Poly.mul | exact Poly.input | apply Poly.const
  obtain ⟨P, hp, hb⟩ := uniform_growth_steps p.property ht
  have h := (Poly.const 1).add ((ht.mul (ht.add (Poly.const 1))).add
    ((ht.add (Poly.const 1)).add ((hp.mul ((ht.add hp).add (Poly.const 1))).add (Poly.const 3))))
  obtain ⟨C, d, hcd⟩ := h
  refine ⟨C, d, ?_⟩
  intro α _ _ _ F
  let n := F.n + F.k + Fintype.card α + 1
  have hg := table_growth F n (by unfold n; omega) (by unfold n; omega) (by unfold n; omega)
  have hl : (table F).val.length ≤ tableBudget n := by simpa using hg.1
  have hc : steps rate (table F) ≤ tableBudget n * (tableBudget n + 1) := by simpa using hg.2
  have ht' := (hb n _ hl (table F).val).2
  apply le_trans _ (hcd n (Nat.succ_pos _))
  simp only [decision, inspect, count, front, same, test, steps_bind, steps_op, steps_opMany,
    unit_rate, one_mul, val_op, val_opMany]
  exact Nat.add_le_add le_rfl (Nat.add_le_add hc (Nat.add_le_add (Nat.add_le_add_right hl 1)
    (Nat.add_le_add (ht'.trans (Nat.mul_le_mul_left _ (by omega))) le_rfl)))

/-- INTERNAL: Charge a stopping fold only on inputs in the list and reachable
accumulators. One iteration can raise the size bound by at most d.
TEXLINE: appendix/saturation.tex:87-103 -/
theorem scan_budget {f : β → V → WorkM (Option β)} {xs : List V} {s : β}
    (I : ℕ → β → Prop) (mono : ∀ {i j b}, i ≤ j → I i b → I j b)
    {t d cap c : ℕ} (hs : I t s) (room : t + xs.length * d ≤ cap)
    (body : ∀ i b x, x ∈ xs → I i b → i+d ≤ cap →
      steps rate (f b x) ≤ c ∧ ∀ z, (f b x).val = some z → I (i+d) z) :
    steps rate (foldlWhile f xs s) ≤ xs.length * c ∧ I cap (foldlWhile f xs s).val := by
  induction xs generalizing t s with
  | nil =>
    simpa [steps] using mono (j := cap) (by simpa using room) hs
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul] at room
    obtain ⟨hc, hi⟩ := body t s x (by simp) hs (by omega)
    rw [List.length_cons, Nat.succ_mul, foldlWhile]
    cases hv : (f s x).val with
    | none =>
      unfold Charged.val at hv
      rw [hv]
      exact ⟨hc.trans (Nat.le_add_left _ _), mono (by omega) hs⟩
    | some b =>
      obtain ⟨hr, hb⟩ := ih (hi b hv) (by omega)
        (fun i a y hy => body i a y (List.mem_cons_of_mem _ hy))
      unfold Charged.val at hv
      rw [hv]
      refine ⟨?_, hb⟩
      change CostVec.steps rate ((f s x).cost + (foldlWhile f xs b).cost) ≤ _
      rw [CostVec.steps_add, Nat.add_comm (xs.length * c)]
      exact Nat.add_le_add hc hr

/-- INTERNAL: A terminal hit may cost a final visit and inspection. -/
theorem firstFailure_budget {xs : List V} {check : V → WorkM (Hit α)} {c : ℕ}
    (h : ∀ x ∈ xs, steps rate (check x) ≤ c) :
    steps rate (firstFailure xs check) ≤ xs.length * (2+c) := by
  unfold firstFailure
  refine (scan_budget (fun _ _ => True) (fun _ _ => trivial)
    (t := 0) (d := 0) (cap := 0) trivial (by simp) ?_).1
  intro i b x hx _ _
  refine ⟨?_, fun _ _ => trivial⟩
  have := h x hx
  cases b <;> simp [visit, inspect]
  all_goals omega

/-- INTERNAL: Bound both list lengths and every retained path, including
the path that may be taken from the queue at the next expansion. -/
def SearchSize (i : ℕ) (s : Search α V) : Prop :=
  s.seen.length ≤ i ∧ s.queue.length ≤ i ∧
    (∀ e ∈ s.seen, e.2.length ≤ i) ∧ ∀ e ∈ s.queue, e.2.length ≤ i

/-- INTERNAL: Increasing the cap preserves every component of the search bound. -/
theorem SearchSize.mono {i j : ℕ} {s : Search α V} (h : i ≤ j) (hs : SearchSize i s) :
    SearchSize j s :=
  ⟨hs.1.trans h, hs.2.1.trans h, fun e he => (hs.2.2.1 e he).trans h,
    fun e he => (hs.2.2.2 e he).trans h⟩

/-- INTERNAL: A discovery scans the visited list, and can append at most
one entry to each list. An observation may stop the search before enqueueing.
TEXLINE: appendix/saturation.tex:87-103 -/
theorem discover_budget [DecidableEq V] {obs : V → List α → WorkM (Hit α)}
    {s : Search α V} {i H O : ℕ} (v : V) (w : List α)
    (hs : SearchSize i s) (hi : i+1 ≤ H) (hw : w.length ≤ i+1)
    (ho : steps rate (obs v w) ≤ O) :
    steps rate (discover obs s v w) ≤ 4*H + O + 4 ∧
      SearchSize (i+1) (discover obs s v w).val := by
  unfold discover
  generalize he : foldlWhile _ _ _ = known
  have hc : steps rate known ≤ s.seen.length * 3 := by
    rw [← he]
    apply steps_foldlWhile_le
    intro b e
    cases b <;> simp [visit, same, test]
  have hl := hs.1
  have hq := hs.2.1
  have hm := SearchSize.mono (Nat.le_succ i) hs
  simp only [steps_bind, val_bind, test, steps_op, unit_rate, val_op]
  cases known.val with
  | true => simp only [ite_true, steps_pure, val_pure]; exact ⟨by omega, hm⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, push, inspect, steps_bind, val_bind,
      steps_op, val_op, unit_rate]
    simp [SearchSize] at hm
    cases (obs v w).val <;>
      simp [enqueue, SearchSize, List.mem_append] <;> grind

/-- INTERNAL: An expansion pays for one transition, path extension and
possible discovery per letter. The search size increases by at most the
alphabet length, even if every edge leads to a fresh vertex.
TEXLINE: appendix/saturation.tex:87-103 -/
theorem expand_budget [DecidableEq V] {letters : List α} {step : V → α → WorkM V}
    {obs : V → List α → WorkM (Hit α)} {s : Search α V} {i H O : ℕ}
    (e : Entry α V) (hs : SearchSize i s) (he : e.2.length ≤ i)
    (room : i + letters.length ≤ H) (ht : ∀ v a, steps rate (step v a) ≤ 4)
    (ho : ∀ v w, w.length ≤ H → steps rate (obs v w) ≤ O) :
    steps rate (expand letters step obs s e) ≤ letters.length * (5*H + O + 11) ∧
      SearchSize (i+letters.length) (expand letters step obs s e).val := by
  unfold expand
  suffices h : _ ∧ i ≤ i+letters.length ∧ _ from ⟨h.1, h.2.2⟩
  refine scan_budget (fun j b => i ≤ j ∧ SearchSize j b)
    (fun h hj => ⟨hj.1.trans h, SearchSize.mono h hj.2⟩)
    (d := 1) (t := i) ⟨le_rfl, hs⟩ (by simp) ?_
  intro j b a _ hb hj
  have hij := hb.1
  simp only [visit, inspect, steps_bind, val_bind, val_op, steps_op, unit_rate]
  cases b.hit with
  | some => simp
  | none =>
    have hw : (e.2 ++ [a]).length ≤ j+1 := by simp; omega
    have hj' : j+1 ≤ H := hj.trans room
    have hd := discover_budget (step e.1 a).val _ hb.2 hj' hw (ho _ _ (hw.trans hj'))
    have hc := hd.1
    have ha := ht e.1 a
    simp only [Model.Operations.join, steps_bind, val_bind, steps_opMany, unit_rate,
      one_mul, val_opMany, steps_pure, val_pure]
    refine ⟨by omega, ?_⟩
    intro z hz
    cases hz
    exact ⟨by omega, hd.2⟩

/-- INTERNAL: Allow M+1 initial entries and at most M expansions of M letters. -/
def searchCap (M : ℕ) := M+1 + M*M

/-- INTERNAL: Include both initialization variants and the fuel enumeration. -/
def searchCost (M O : ℕ) :=
  let edge := 5 * searchCap M + O + 11
  (M+1)*edge + M + 2 + M*(3 + M*edge)

/-- INTERNAL: Bound the reachable FIFO, seen list, paths and total steps for
either seeding policy, including an observation at the root when applicable.
TEXLINE: appendix/saturation.tex:87-103,155-157 -/
theorem explore_budget [DecidableEq V] {letters : List α} {step : V → α → WorkM V}
    {obs : V → List α → WorkM (Hit α)} {M O bound : ℕ} (root : V) (pos : Bool)
    (hl : letters.length ≤ M) (hb : bound ≤ M) (ht : ∀ v a, steps rate (step v a) ≤ 4)
    (ho : ∀ v w, w.length ≤ searchCap M → steps rate (obs v w) ≤ O) :
    steps rate (explore letters step obs root bound pos) ≤ searchCost M O ∧
      SearchSize (searchCap M) (explore letters step obs root bound pos).val := by
  let H := searchCap M
  let edge := 5*H + O + 11
  have hM : M+1 ≤ H := Nat.le_add_right _ _
  have hempty : SearchSize 0 (⟨[], [], none⟩ : Search α V) := by simp [SearchSize]
  have distribute (x y : WorkM (Search α V)) (g : Search α V → WorkM (Search α V)) :
      (if pos then x >>= g else y >>= g) = ((if pos then x else y) >>= g) := by
    cases pos <;> rfl
  simp only [explore, test, steps_bind, val_bind, steps_op, unit_rate, val_op]
  erw [distribute]
  simp only [steps_bind, val_bind, indices, steps_opMany, val_opMany, unit_rate, one_mul]
  generalize he : (if pos then expand letters step obs ⟨[], [], none⟩ (root, [])
    else discover obs ⟨[], [], none⟩ root []) = seed
  have hseed : steps rate seed ≤ (M+1)*edge ∧ SearchSize (M+1) seed.val := by
    rw [← he]
    cases pos with
    | true =>
      have h := expand_budget (letters := letters) (root, []) hempty (by simp) (by omega) ht ho
      exact ⟨h.1.trans (Nat.mul_le_mul_right edge (by omega)), SearchSize.mono (by omega) h.2⟩
    | false =>
      have h := discover_budget (H := H) root [] hempty (by omega) (by simp) (ho root [] (by simp))
      rw [Nat.succ_mul]
      exact ⟨h.1.trans (by unfold edge H; omega), SearchSize.mono (by omega) h.2⟩
  generalize hf : foldlWhile _ _ _ = out
  have hloop : steps rate out ≤ (List.finRange bound).length * (3 + M*edge) ∧
      SearchSize H out.val := by
    rw [← hf]
    refine scan_budget SearchSize SearchSize.mono (d := M) hseed.2 ?_ ?_
    · rw [List.length_finRange]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
    intro i s _ _ hs hi
    simp only [visit, inspect, steps_bind, val_bind, steps_op, val_op, unit_rate]
    cases s.hit with
    | some => simp; omega
    | none =>
      simp only [pop, steps_bind, val_bind, steps_op, unit_rate, val_op]
      cases hq : s.queue with
      | nil => simp
      | cons e tail =>
        have hlen := hs.2.1
        have hpaths := hs.2.2.2
        rw [hq] at hlen hpaths
        have htail : SearchSize i {s with queue := tail, hit := none} :=
          ⟨hs.1, Nat.le_of_succ_le hlen, hs.2.2.1,
            fun y hy => hpaths y (List.mem_cons_of_mem _ hy)⟩
        have h := expand_budget e htail (hpaths e (by simp))
          ((Nat.add_le_add_left hl i).trans hi) ht ho
        have hc := h.1.trans (Nat.mul_le_mul_right edge hl)
        simp only [steps_bind, steps_pure, val_bind, val_pure]
        refine ⟨by omega, ?_⟩
        intro z hz
        cases hz
        exact SearchSize.mono (Nat.add_le_add_left hl i) h.2
  have hc := hloop.1
  rw [List.length_finRange] at hc
  have hbound := hc.trans (Nat.mul_le_mul_right _ hb)
  have hinit := hseed.1
  change 1 + (_ + (bound+1 + _)) ≤ (M+1)*edge + M + 2 + M*(3 + M*edge) ∧ _
  exact ⟨by omega, hloop.2⟩

/-- INTERNAL: Include both positivity checks, orientation and four output copies.
TEXLINE: appendix/learning.tex:19-21 -/
theorem failure_budget (b : Bool) (u x v y : List α) :
    steps rate (failure b u x v y) ≤ u.length + x.length + v.length + y.length + 7 := by
  cases x <;> cases y <;> cases b <;> simp [Program.failure, positive, copyOut, test] <;> omega

/-- INTERNAL: A mode test and at most one comparison of leading states. -/
theorem eligible_budget {n : ℕ} (m : Mode) (q t : Fin n) :
    steps rate (eligible m q t) ≤ 2 := by
  cases m <;> simp [eligible, same, test]

/-- INTERNAL: The lazy product performs two transition lookups. -/
@[simp] theorem preparedStep_steps (F : FDFA α) (q : Fin F.n) (z : Prepared F q) (a : α) :
    steps rate (preparedStep F q z a) = 2 := by
  simp [preparedStep, transition]

/-- INTERNAL: The joint observation also pays for constructing the two
shifted pairs when their bits disagree.
TEXLINE: appendix/saturation.tex:87-103,174-177 -/
theorem shiftTest_budget (F : FDFA α) (m : Mode) {u : List α} (q q' : Fin F.n)
    (a : α) (z : Prepared F q × Prepared F q') (w : List α) {H : ℕ}
    (hu : u.length ≤ H) (hw : w.length ≤ H) :
    steps rate (shiftTest F m u q q' a z w) ≤ 6*H + 24 := by
  simp only [shiftTest, steps_bind, preparedStep_steps, same, test, finalBit,
    steps_op, unit_rate]
  have he := eligible_budget m q z.1.2
  have he' := eligible_budget m q' (preparedStep F q' z.2 a).val.2
  split
  · simp only [push, Model.Operations.join, steps_bind, steps_op, steps_opMany,
      unit_rate, one_mul, val_op, val_opMany]
    have hc := failure_budget (F.final q z.1.1) u (a :: w) (u ++ [a]) (w ++ [a])
    simp only [List.length_cons, List.length_append, List.length_nil] at hc
    omega
  · rw [steps_pure]
    omega

/-- INTERNAL: Count initialization of the paired run and the search on
the product of the two prepared state spaces.
TEXLINE: appendix/saturation.tex:87-103 -/
theorem shiftAt_budget (F : FDFA α) (m : Mode) {letters : List α}
    (e : Entry α (Fin F.n)) (a : α) {M : ℕ} (hl : letters.length ≤ M)
    (hb : ∀ q q', F.n * F.size q * (F.n * F.size q') ≤ M)
    (he : e.2.length ≤ searchCap M) :
    steps rate (shiftAt F m letters e a) ≤ 12 + searchCost M (6*searchCap M + 24) := by
  simp only [shiftAt, preparedStart, preparedSize, transition, start, dimension, product,
    steps_bind, steps_pure, steps_op, unit_rate, val_bind, val_op, val_pure, preparedStep_steps,
    Nat.add_zero, ← Nat.add_assoc]
  apply Nat.add_le_add (le_refl 12)
  refine (explore_budget _ _ hl (hb _ _) ?_ ?_).1
  · intro v b
    simp
  · intro z w hw
    exact shiftTest_budget F m _ _ a z w he hw

/-- INTERNAL: A prepared transition and a visit for every scanned symbol. -/
theorem readCopy_steps (F : FDFA α) (q : Fin F.n) (x : List α) (p : Prepared F q) :
    steps rate (readCopy F q x p) ≤ x.length * 3 := by
  apply steps_foldl_le
  intro v a
  simp [visit]

/-- INTERNAL: Materializing j copies prepends a fixed block on each visit.
TEXLINE: appendix/saturation.tex:178-185 -/
theorem repeatCopy_budget (x : List α) (j : ℕ) :
    let y := repeatFor (fun _ w => do visit; Model.Operations.join x w) j []
    steps rate y ≤ j * (x.length + 2) ∧ y.val.length = j * x.length := by
  constructor
  · apply steps_repeatFor_le
    intro i w
    simp [visit, Model.Operations.join]
    omega
  · have h (l : List ℕ) (w : List α) :
        (foldl (fun w _ => do visit; Model.Operations.join x w) l w).val.length =
          l.length * x.length + w.length := by
      induction l generalizing w with
      | nil => simp
      | cons i l ih =>
        rw [val_foldl_cons, ih, List.length_cons, Nat.succ_mul]
        simp [visit, Model.Operations.join, Nat.add_assoc]
    simpa [repeatFor] using h (List.range j) []

/-- INTERNAL: Allow for materialization even on the last possible mismatch. -/
def orbitCost (M : ℕ) :=
  let H := searchCap M
  M + 2 + M * (6*H + M*(H+2) + M*H + 14)

/-- INTERNAL: Fuel restricts every observed positive exponent, independently
of the accumulator. Include the work of emitting a conflict.
TEXLINE: appendix/saturation.tex:178-185 -/
theorem orbit_budget (F : FDFA α) (q : Fin F.n) {u x : List α} {bound M : ℕ}
    (hu : u.length ≤ searchCap M) (hx : x.length ≤ searchCap M) (hb : bound ≤ M) :
    steps rate (orbit F q u x bound) ≤ orbitCost M := by
  simp only [orbit, preparedStart, start, indices, steps_bind, steps_pure, steps_op,
    steps_opMany, unit_rate, one_mul, val_opMany, Nat.add_zero, ← Nat.add_assoc]
  unfold orbitCost
  apply Nat.add_le_add (by omega)
  refine le_trans (steps_foldlWhile_le rate ?_ _ _) (Nat.mul_le_mul_right _ (by simpa using hb))
  intro acc i
  have hc := readCopy_steps F q x acc.1
  simp only [visit, inspect, steps_bind, steps_op, unit_rate, val_op]
  cases acc.2.2 with
  | some => simp
  | none =>
    simp only [finalBit, steps_bind, steps_op, unit_rate, val_op]
    cases acc.2.1 with
    | none => simp; omega
    | some first =>
      simp only [same, test, steps_bind, steps_op, unit_rate]
      split
      · rw [steps_pure]
        omega
      · simp only [successor, steps_bind, steps_op, unit_rate, val_op, steps_pure]
        have hi : i.val + 1 ≤ M := i.isLt.trans_le hb
        have hy := repeatCopy_budget x (i.val+1)
        generalize hr : repeatFor _ _ _ = y
        have hwork : steps rate y ≤ M * (searchCap M + 2) := by
          rw [← hr]
          exact hy.1.trans (Nat.mul_le_mul hi (Nat.add_le_add_right hx 2))
        have hlen : y.val.length ≤ M * searchCap M := by
          rw [← hr]
          exact hy.2.le.trans (Nat.mul_le_mul hi hx)
        have hout := failure_budget first u x u y.val
        omega

/-- INTERNAL: Cost of exploring one prepared automaton and scanning its names. -/
def powerCost (M : ℕ) :=
  3 + (1 + (searchCost M 0 + searchCap M * (2 + (2 + orbitCost M))))

/-- INTERNAL: Pay for positive exploration, the eligibility filter and at most
one orbit per discovered entry.
TEXLINE: appendix/saturation.tex:155-162,181-185 -/
theorem powersAt_budget (F : FDFA α) (m : Mode) {letters : List α}
    (e : Entry α (Fin F.n)) {M : ℕ} (hl : letters.length ≤ M)
    (hb : ∀ q, F.n * F.size q ≤ M) (he : e.2.length ≤ searchCap M) :
    steps rate (powersAt F m letters e) ≤ powerCost M := by
  have hsize : (preparedSize F e.1).val ≤ M := hb e.1
  have h := explore_budget (step := preparedStep F e.1) (obs := fun _ _ => pure none)
    (O := 0) (preparedStart F e.1).val true hl hsize (by simp) (by simp)
  simp only [powersAt, steps_bind, powerCost]
  apply Nat.add_le_add (by simp [preparedSize, product, dimension])
  apply Nat.add_le_add (by simp [preparedStart, start])
  apply Nat.add_le_add h.1
  refine le_trans (firstFailure_budget ?_) (Nat.mul_le_mul_right _ h.2.1)
  intro entry hentry
  rw [steps_bind]
  apply Nat.add_le_add (eligible_budget _ _ _)
  split
  · exact orbit_budget F e.1 he (h.2.2.2.1 entry hentry) hsize
  · simp

/-- INTERNAL: Add the access, shift and power budgets. Charging both phases
is safe even on a run that exits at the first mismatch. -/
def runCost (M : ℕ) :=
  let H := searchCap M
  let shifts := H * (2 + M * (2 + (12 + searchCost M (6*H + 24))))
  let powers := H * (2 + powerCost M)
  (M+1)*(M+1) + (1 + (1 + (searchCost M 0 + (shifts + (1 + (powers + 1))))))

/-- INTERNAL: The actual two-phase execution is bounded uniformly in the mode.
Here M covers the alphabet and all three exploration fuel limits.
TEXLINE: appendix/saturation.tex:165-186 -/
theorem run_budget [Fintype α] [LinearOrder α] (F : FDFA α) (m : Mode) {M : ℕ}
    (hn : F.n ≤ M) (hs : Fintype.card α ≤ M) (hp : ∀ q, F.n * F.size q ≤ M)
    (hj : ∀ q q', F.n * F.size q * (F.n * F.size q') ≤ M) :
    steps rate (Run F m) ≤ runCost M := by
  have hl := (letters_length α).le.trans hs
  have h := explore_budget (step := transition F.step) (obs := fun _ _ => pure none)
    (O := 0) F.start false hl hn (by simp [transition]) (by simp)
  simp only [Run, steps_bind, runCost]
  apply Nat.add_le_add
  · simp [alphabet]
    exact Nat.mul_le_mul (by omega) (by omega)
  apply Nat.add_le_add (by simp [start])
  apply Nat.add_le_add (by simp [dimension])
  apply Nat.add_le_add h.1
  apply Nat.add_le_add
  · refine le_trans (firstFailure_budget ?_) (Nat.mul_le_mul_right _ h.2.1)
    intro e he
    refine le_trans (firstFailure_budget ?_) (Nat.mul_le_mul_right _ hl)
    intro a _
    exact shiftAt_budget F m e a hl hj (h.2.2.2.1 e he)
  apply Nat.add_le_add (by simp [inspect])
  split
  · simp
  · simp only [steps_bind]
    apply Nat.add_le_add
    · refine le_trans (firstFailure_budget ?_) (Nat.mul_le_mul_right _ h.2.1)
      intro e he
      exact powersAt_budget F m e hl hp (h.2.2.2.1 e he)
    simp only [inspect, steps_op, unit_rate]
    split <;> simp

/-- INTERNAL: A common bound for both modes, including the wrapper around Run.
A prepared state consists of one progress and one leading state, and a joint
state is a pair of prepared states.
TEXLINE: appendix/saturation.tex:97-103,165-186 -/
theorem decision_none_steps (m : Mode) :
    ∃ C d : ℕ, ∀ {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α),
      steps rate (decision F m none) ≤ C * (F.n + F.k + Fintype.card α + 1)^d := by
  let fuel := fun n : ℕ => n + n*n + (n*n)*(n*n)
  have hf : Poly fuel := by
    unfold fuel
    repeat' first | apply Poly.add | apply Poly.mul | exact Poly.input
  have runPoly (g : ℕ → ℕ) (hg : Poly g) : Poly (fun n => runCost (g n)) := by
    unfold runCost powerCost orbitCost searchCost searchCap
    repeat' first | apply Poly.add | apply Poly.mul | exact hg | apply Poly.const
  have hr := runPoly fuel hf
  obtain ⟨C, d, h⟩ := (Poly.const 1).add (hr.add (Poly.const 1))
  refine ⟨C, d, ?_⟩
  intro α _ _ _ F
  let n := F.n + F.k + Fintype.card α + 1
  have hn : F.n ≤ n := by unfold n; omega
  have hk : F.k ≤ n := by unfold n; omega
  have hs : Fintype.card α ≤ n := by unfold n; omega
  have hp (q : Fin F.n) : F.n * F.size q ≤ n*n :=
    Nat.mul_le_mul hn ((size_le F q).trans hk)
  have hm : n ≤ fuel n := by unfold fuel; omega
  have hr' := run_budget F m (hn.trans hm) (hs.trans hm)
    (fun q => (hp q).trans (by unfold fuel; omega))
    (fun q q' => (Nat.mul_le_mul (hp q) (hp q')).trans (Nat.le_add_left _ _))
  apply le_trans _ (h n (Nat.succ_pos _))
  simp only [decision, inspect, test, steps_bind, steps_op, val_op, unit_rate]
  exact Nat.add_le_add le_rfl (Nat.add_le_add hr' le_rfl)

end Formalization69BohnIcalp25Automa.Analysis.TimeCost

/-- INTERNAL: The work bound for `Formalization69BohnIcalp25Automa.full_time` covers
every fixed choice, including the optional table transform.
TEXLINE: sections/saturation.tex:14-18 -/
theorem Formalization69BohnIcalp25Automa.Analysis.full_time_proof : ∀ (hprior : Formalization69BohnIcalp25Automa.Prior)
  (choice :
    Option.{0}
      (@Subtype.{1} Formalization69BohnIcalp25Automa.Model.Operations.Transform
        fun (p : Formalization69BohnIcalp25Automa.Model.Operations.Transform) =>
        Formalization69BohnIcalp25Automa.Model.Operations.Uniform p)),
  @Exists.{1} Nat fun (C : Nat) =>
    @Exists.{1} Nat fun (d : Nat) =>
      ∀ {α : Type} [inst : Fintype.{0} α] [Nonempty.{1} α] [inst_2 : LinearOrder.{0} α]
        (F : Formalization69BohnIcalp25Automa.FDFA α),
        @LE.le.{0} Nat instLENat
          (@Arlib.Computation.Charged.steps.{0} Formalization69BohnIcalp25Automa.Model.Operations.Work Unit Bool
            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))
            Formalization69BohnIcalp25Automa.Model.Operations.rate
            (@Formalization69BohnIcalp25Automa.Program.decision α inst inst_2 F
              Formalization69BohnIcalp25Automa.Mode.full choice))
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) C
            (@HPow.hPow.{0, 0, 0} Nat Nat Nat
              (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid)))
              (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                    (@Formalization69BohnIcalp25Automa.FDFA.n α F) (@Formalization69BohnIcalp25Automa.FDFA.k α F))
                  (@Fintype.card.{0} α inst))
                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
              d)) := by
  intro _ choice
  cases choice with
  | none => exact Formalization69BohnIcalp25Automa.Analysis.TimeCost.decision_none_steps .full
  | some p => exact Formalization69BohnIcalp25Automa.Analysis.TimeCost.decision_some_steps p .full

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* Proved both charged time bounds using polynomial closure before substituting the fuel expression.
* Direct normalization at the concrete fuel bound exceeded Lean's heartbeat limit.
* The two exploration seeds required factoring the shared continuation through the conditional.
-/

import Formalization69BohnIcalp25Automa.Model.Prelude
import Formalization69BohnIcalp25Automa.Model.Operations
import Formalization69BohnIcalp25Automa.Model.Program
import Formalization69BohnIcalp25Automa.Model.Prior
import Formalization69BohnIcalp25Automa.Meta.ModelClosure
import Formalization69BohnIcalp25Automa.Interface.Encoding
import Formalization69BohnIcalp25Automa.Interface.Pseudocode
import Formalization69BohnIcalp25Automa.Interface.ProgramModel

import Formalization69BohnIcalp25Automa.Analysis.OrdinaryCorrectProof
import Formalization69BohnIcalp25Automa.Analysis.FullTimeProof

/-!
# Conflicts returned by the representative search

We follow the guarded shift search and the positive power scan. The length
estimates count symbols in each actual output, with no completeness assumption
about which failures the search detects.
-/

namespace Formalization69BohnIcalp25Automa.Analysis.PayloadCheck

open Interface.Pseudocode OrdinaryCheck
variable {α V : Type}

/-- INTERNAL: Keep the label of each observed hit as well as the path bounds
for the discovery list and the queue. -/
def Valid (root : V) (step : V → α → V) (pos : Bool)
    (obs : V → List α → Option (Result α)) (d : ℕ) (s : Search α V) : Prop :=
  (∀ e ∈ s.seen, Path root step pos e.1 e.2 ∧ e.2.length ≤ d) ∧
  (∀ e ∈ s.queue, Path root step pos e.1 e.2 ∧ e.2.length ≤ d) ∧
  (∀ z, s.hit = some z → ∃ v w, Path root step pos v w ∧ w.length ≤ d ∧ obs v w = some z)

section Exploration

variable {root : V} {step : V → α → V} {pos : Bool}
  {obs : V → List α → Option (Result α)} {d : ℕ} {s : Search α V}

/-- INTERNAL: A larger depth budget preserves all previously discovered paths. -/
theorem Valid.mono (hs : Valid root step pos obs d s) {b : ℕ} (h : d ≤ b) :
    Valid root step pos obs b s := by
  refine ⟨fun e he => ⟨(hs.1 e he).1, (hs.1 e he).2.trans h⟩,
    fun e he => ⟨(hs.2.1 e he).1, (hs.2.1 e he).2.trans h⟩, ?_⟩
  intro z hz
  obtain ⟨v, w, hp, hw, ho⟩ := hs.2.2 z hz
  exact ⟨v, w, hp, hw.trans h, ho⟩

variable [DecidableEq V]

/-- INTERNAL: The observer receives the same word that labels a new vertex. -/
theorem Valid.discover (hs : Valid root step pos obs d s) {v : V} {w : List α}
    (hp : Path root step pos v w) (hw : w.length ≤ d) :
    Valid root step pos obs d (Interface.Pseudocode.discover obs s v w) := by
  unfold Interface.Pseudocode.discover
  split
  · exact hs
  have seen : ∀ e ∈ (v,w) :: s.seen, Path root step pos e.1 e.2 ∧ e.2.length ≤ d := by
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨hp, hw⟩
    · exact hs.1 e h
  cases ho : obs v w with
  | some z =>
    refine ⟨seen, hs.2.1, fun z' hz => ⟨v, w, hp, hw, ho.trans hz⟩⟩
  | none =>
    refine ⟨seen, ?_, by simp⟩
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hs.2.1 e h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨hp, hw⟩

/-- INTERNAL: All siblings extend the popped path by one letter, regardless of
how many letters are scanned. -/
theorem Valid.expand (hs : Valid root step pos obs d s) (e : V × List α)
    (he : e.2.foldl step root = e.1) (hd : e.2.length < d) (letters : List α) :
    Valid root step pos obs d (Interface.Pseudocode.expand letters step obs s e) := by
  induction letters generalizing s with
  | nil => exact hs
  | cons a l ih =>
    cases hh : s.hit with
    | some z => simpa only [Interface.Pseudocode.expand, scan, hh] using hs
    | none =>
      simp only [Interface.Pseudocode.expand, scan, hh]
      apply ih
      apply hs.discover
      · exact ⟨by rw [List.foldl_append, he]; rfl, by simp⟩
      · rw [List.length_append, List.length_singleton]
        exact hd

/-- INTERNAL: The seed consumes at most one edge, and each queue iteration
adds at most one more. This applies even when the root itself triggers a hit.
TEXLINE: appendix/saturation.tex:87-103 -/
theorem explore_path_sound (letters : List α) (step : V → α → V)
    (obs : V → List α → Option (Result α)) (root : V) (b : ℕ) (pos : Bool) :
    Valid root step pos obs (b + 1) (explore letters step obs root b pos) := by
  let f := fun (s : Search α V) (_ : Fin b) =>
    match s.hit, s.queue with
    | none, e :: tail => some (expand letters step obs {s with queue := tail} e)
    | _, _ => none
  have loop (xs : List (Fin b)) (s : Search α V) (d : ℕ)
      (hs : Valid root step pos obs d s) (hd : d + xs.length ≤ b + 1) :
      Valid root step pos obs (b + 1) (scan f xs s) := by
    induction xs generalizing s d with
    | nil => exact hs.mono hd
    | cons i xs ih =>
      rw [List.length_cons] at hd
      have done := hs.mono (show d ≤ b + 1 by omega)
      cases hh : s.hit with
      | some z => simpa only [scan, f, hh] using done
      | none =>
        cases hq : s.queue with
        | nil => simpa only [scan, f, hh, hq] using done
        | cons e tail =>
          have he := hs.2.1 e (by rw [hq]; exact List.mem_cons_self)
          have rest : Valid root step pos obs d {s with queue := tail} := by
            refine ⟨hs.1, fun y hy => hs.2.1 y ?_, hs.2.2⟩
            rw [hq]
            exact List.mem_cons_of_mem _ hy
          rw [scan, show f s i = some (expand letters step obs {s with queue := tail} e)
            from by simp only [f, hh, hq]]
          exact ih _ (d + 1) ((rest.mono (Nat.le_succ d)).expand e he.1.1
            (Nat.lt_succ_of_le he.2) letters) (by omega)
  apply loop (List.finRange b) _ 1 _ (by rw [List.length_finRange]; omega)
  have empty : Valid root step pos obs 1 ⟨[], [], none⟩ := by simp [Valid]
  cases pos with
  | false =>
    exact empty.discover (v := root) (w := []) ⟨rfl, by simp⟩ (by simp)
  | true =>
    exact empty.expand (root, []) rfl (by simp) letters

end Exploration

/-- INTERNAL: Orient two eligible presentations by the raw left bit and
identify both words in the actual return value.
TEXLINE: appendix/learning.tex:19-21 -/
theorem failure_payload (F : FDFA α) (m : Mode) (u x v y : List α)
    (hx : x ≠ []) (hy : y ≠ []) {M : ℕ} {r t : Rep α}
    (hl : m = .full ∨ F.T.evalFrom (F.T.eval u) x = F.T.eval u)
    (hr : m = .full ∨ F.T.evalFrom (F.T.eval v) y = F.T.eval v)
    (he : u ++ₛ Stream'.cycle x hx = v ++ₛ Stream'.cycle y hy)
    (hd : A F (F.T.eval u) x ≠ A F (F.T.eval v) y)
    (hlen : u.length + x.length ≤ M) (hlen' : v.length + y.length ≤ M)
    (hit : Interface.Pseudocode.failure (A F (F.T.eval u) x) u x v y = some (.no r t)) :
    Conflict F m r t ∧ pairLen r ≤ M ∧ pairLen t ≤ M := by
  obtain _ | ⟨a, w⟩ := x
  · contradiction
  obtain _ | ⟨b, z⟩ := y
  · contradiction
  cases hleft : A F (F.T.eval u) (a :: w) <;>
    cases hright : A F (F.T.eval v) (b :: z) <;>
    rw [hleft, hright] at hd
  · contradiction
  · rw [hleft] at hit
    cases hit
    exact ⟨⟨hr, hl, he.symm, hright, fun h => Bool.false_ne_true (hleft.symm.trans h)⟩,
      hlen', hlen⟩
  · rw [hleft] at hit
    cases hit
    exact ⟨⟨hl, hr, he, hleft, fun h => Bool.false_ne_true (hright.symm.trans h)⟩,
      hlen, hlen'⟩
  · contradiction

/-- INTERNAL: The product budget covers a joint search or the product of a
positive path length with its exponent, including the extra seed edge.
TEXLINE: appendix/saturation.tex:177-179 -/
theorem prepared_bound (F : FDFA α) (q q' : Fin F.n) :
    (preparedSize F q + 1) * (preparedSize F q' + 1) ≤ (F.n + F.k + 1)^6 ∧
    F.n + 1 ≤ (F.n + F.k + 1)^6 := by
  let N := F.n + F.k + 1
  have hN : 0 < N := Nat.succ_pos _
  have each (v : Fin F.n) : preparedSize F v + 1 ≤ N^3 := by
    have hk := TimeCost.size_le F v
    calc
      preparedSize F v + 1 ≤ (F.n + 1) * (F.size v + 1) := by
        rw [preparedSize, Nat.succ_mul, Nat.mul_succ]
        omega
      _ ≤ N * N := Nat.mul_le_mul (by unfold N; omega) (by unfold N; omega)
      _ = N^2 := (pow_two N).symm
      _ ≤ N^3 := Nat.pow_le_pow_right hN (by decide)
  constructor
  · exact (Nat.mul_le_mul (each q) (each q')).trans_eq (Nat.pow_add N 3 3).symm
  · have h : N^1 ≤ N^6 := Nat.pow_le_pow_right hN (by decide)
    rw [pow_one] at h
    exact Nat.le_trans (by unfold N; omega : F.n + 1 ≤ N) h

/-- INTERNAL: Keep the successful entry when projecting a first-hit scan. -/
theorem find_hit {xs : List V} {f : V → Option (Result α)} {z : Result α}
    (h : xs.findSome? f = some z) : ∃ e ∈ xs, f e = some z := by
  obtain ⟨l, e, r, rfl, he, _⟩ := List.findSome?_eq_some_iff.mp h
  exact ⟨e, by simp, he⟩

/-- INTERNAL: The leading access search gives a short prefix at its recorded state. -/
theorem access_path (F : FDFA α) (letters : List α) {q : Fin F.n} {u : List α}
    (hu : (q,u) ∈ access F letters) : F.T.eval u = q ∧ u.length ≤ F.n + 1 := by
  have h := (explore_path_sound letters F.T.step (fun _ _ => none) F.T.start F.n false).1
    (q,u) hu
  exact ⟨h.1.1, h.2⟩

/-- INTERNAL: Interpret a successful eligibility test in the original mode. -/
theorem eligible_spec {n : ℕ} {m : Mode} {q p : Fin n} (h : eligible m q p = true) :
    m = .full ∨ p = q := by
  cases m with
  | full => exact Or.inl rfl
  | ordinary =>
    right
    exact (of_decide_eq_true h : q = p).symm

/-- INTERNAL: Extract a Boolean guard before rewriting dependent observations. -/
theorem guarded_hit {b : Bool} {p : Option (Result α)} {z : Result α}
    (h : (if b then p else none) = some z) : b = true ∧ p = some z := by
  split at h
  · exact ⟨by assumption, h⟩
  · contradiction

/-- INTERNAL: Recover the observed suffix and evaluate both derivatives, including
the initial vertex for a one-letter period. The joint guard gives both returns
when the mode requires them.
TEXLINE: appendix/saturation.tex:87-103 -/
theorem shifts_payload (F : FDFA α) (m : Mode) (letters : List α) (r t : Rep α)
    (hit : shifts F m letters (access F letters) = some (.no r t)) :
    Conflict F m r t ∧ pairLen r ≤ 5 * (F.n + F.k + 1)^6 ∧
      pairLen t ≤ 5 * (F.n + F.k + 1)^6 := by
  obtain ⟨⟨q,u⟩, hu, ha⟩ := find_hit hit
  obtain ⟨a, _, hat⟩ := find_hit ha
  obtain ⟨hq, hlen⟩ := access_path F letters hu
  let q' := F.T.step q a
  let d := prepared F q
  let e := prepared F q'
  let root := (leftDerivative F q a, e.start)
  obtain ⟨z, w, hp, hw, htest⟩ :=
    (explore_path_sound letters (d.inter e).step (shiftTest F m u q q' a) root
      (preparedSize F q * preparedSize F q') false).2.2 (.no r t) hat
  have hz : z = (d.eval (a :: w), e.eval w) :=
    hp.1.symm.trans (product_run d e (leftDerivative F q a) e.start w)
  rw [hz] at htest
  simp only [shiftTest, rightDerivative, d, e] at htest
  obtain ⟨hg, hf⟩ := guarded_hit htest
  rw [← DFA.eval_append_singleton, prepared_run, prepared_run] at hg
  rw [prepared_run] at hf
  have guard : ∀ a b l r : Bool, guardedShift a b l r = true →
      a = true ∧ b = true ∧ l ≠ r := by decide
  obtain ⟨hl, hr, hd⟩ := guard _ _ _ _ hg
  have hq' : F.T.eval (u ++ [a]) = q' := by rw [DFA.eval_append_singleton, hq]
  obtain ⟨hprod, hn⟩ := prepared_bound F q q'
  rw [Nat.succ_mul, Nat.mul_succ] at hprod
  refine failure_payload F m u (a :: w) (u ++ [a]) (w ++ [a]) (by simp) (by simp)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hq]
    exact eligible_spec hl
  · rw [hq']
    exact eligible_spec hr
  · have h := unroll (a :: w) (by simp)
    rw [join, unique (by simp) (shift_tail a w _ h)]
    exact congrArg (Stream'.appendStream' u) h
  · rw [hq, hq']
    exact hd
  · rw [List.length_cons]
    omega
  · rw [List.length_append, List.length_append, List.length_singleton]
    omega
  · rw [hq]
    exact hf

/-- INTERNAL: Recover the exponent that produced the returned hit. The remaining
indices start at the number of copies read, so the stored exponent and the
endpoint used for the comparison always refer to the same word.
TEXLINE: appendix/saturation.tex:178-184 -/
theorem orbit_hit (F : FDFA α) (q : Fin F.n) (u x : List α) (bound : ℕ)
    (z : Result α) (hit : orbit F q u x bound = some z) :
    ∃ j, 0 < j ∧ j ≤ bound ∧ A F q x ≠ A F q (W x j) ∧
      powerFailure (A F q x) u x j = some z := by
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
        let out := if bit = first then none else powerFailure first u x (i.val + 1)
        some (r, some first, out)
  have read (i : ℕ) : d.evalFrom (p i) x = p (i+1) := copy_step F q x i
  have bit (i : ℕ) : F.final q (p i).1 = A F q (W x i) := by
    unfold p d
    rw [prepared_run]
    rfl
  have loop (xs : List (Fin bound)) (i : ℕ) (first : Option Bool)
      (indices : ∀ k (hk : k < xs.length), (xs[k]'hk).val = i + k)
      (base : first = some b ∨ (first = none ∧ i = 0))
      (out : (scan f xs (p i, first, none)).2.2 = some z) :
      ∃ j, 0 < j ∧ j ≤ bound ∧ b ≠ A F q (W x j) ∧ powerFailure b u x j = some z := by
    induction xs generalizing i first with
    | nil => contradiction
    | cons a xs ih =>
      have ha : a.val = i := indices 0 (by simp)
      have tail : ∀ k (hk : k < xs.length), (xs[k]'hk).val = i + 1 + k := by
        intro k hk
        have hk' := indices (k+1) (by simpa using hk)
        rw [List.getElem_cons_succ] at hk'
        exact hk'.trans (by omega)
      have step : f (p i, first, none) a =
          some (p (i+1), some b, if A F q (W x (i+1)) = b then none
            else powerFailure b u x (i+1)) := by
        rcases base with rfl | ⟨rfl, rfl⟩
        · simp only [f, read, bit, ha]
        · have one : W x 1 = x := by simp [W]
          simp only [f, read, bit, one, b, ↓reduceIte]
      rw [scan, step] at out
      by_cases he : A F q (W x (i+1)) = b
      · rw [if_pos he] at out
        exact ih _ _ tail (.inl rfl) out
      rw [if_neg he] at out
      cases hh : powerFailure b u x (i+1) with
      | none =>
        rw [hh] at out
        exact ih _ _ tail (.inl rfl) out
      | some result =>
        rw [hh] at out
        have stop : some result = some z := by cases xs <;> exact out
        exact ⟨i+1, Nat.succ_pos _, by rw [← ha]; exact a.isLt, Ne.symm he, hh.trans stop⟩
  apply loop (List.finRange bound) 0 none _ (.inr ⟨rfl, rfl⟩) hit
  intro k hk
  rw [List.getElem_finRange, Nat.zero_add]
  rfl

/-- INTERNAL: A selected positive path and its actual mismatching power
give eligible presentations of a common stream. Only ordinary mode needs
the return to the leading state.
TEXLINE: appendix/saturation.tex:175-185 -/
theorem powersAt_payload (F : FDFA α) (m : Mode) (letters : List α)
    (entry : Fin F.n × List α) (r t : Rep α) (hu : entry ∈ access F letters)
    (hit : powersAt F m letters entry = some (.no r t)) :
    Conflict F m r t ∧ pairLen r ≤ 5 * (F.n + F.k + 1)^6 ∧
      pairLen t ≤ 5 * (F.n + F.k + 1)^6 := by
  obtain ⟨q,u⟩ := entry
  obtain ⟨hq, hlen⟩ := access_path F letters hu
  obtain ⟨⟨v,x⟩, hv, htest⟩ := find_hit hit
  obtain ⟨helig, horbit⟩ := guarded_hit htest
  obtain ⟨hp, hsize⟩ := (explore_path_sound letters (prepared F q).step
    (fun _ _ => none) (prepared F q).start (preparedSize F q) true).1 (v,x) hv
  have hx : x ≠ [] := hp.2 rfl
  have hxlen : x.length ≤ preparedSize F q + 1 := hsize
  have heval : (prepared F q).eval x = v := hp.1
  change eligible m q v.2 = true at helig
  rw [← heval, prepared_run] at helig
  have hl : m = .full ∨ F.T.evalFrom q x = q := eligible_spec helig
  obtain ⟨j, hj, hjb, hdiff, hfail⟩ :=
    orbit_hit F q u x (preparedSize F q) (.no r t) horbit
  have hy : W x j ≠ [] := by
    rw [← List.length_pos_iff, width]
    exact Nat.mul_pos hj (List.length_pos_iff.mpr hx)
  obtain ⟨hprod, hn⟩ := prepared_bound F q q
  have hylen := (Nat.mul_le_mul (hjb.trans (Nat.le_succ _)) hxlen).trans hprod
  refine failure_payload F m u x u (W x j) hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hq]
    exact hl
  · rw [hq]
    exact hl.imp_right fun h => power_loop F q x h j
  · rw [unique hy (extend (unroll x hx) j)]
  · rw [hq]
    exact hdiff
  · have hxle := Nat.le_mul_of_pos_left x.length hj
    omega
  · rw [width]
    omega
  · rw [hq]
    exact hfail

end Formalization69BohnIcalp25Automa.Analysis.PayloadCheck

open Formalization69BohnIcalp25Automa.Interface.Pseudocode
open Formalization69BohnIcalp25Automa.Analysis.PayloadCheck

/-- INTERNAL: Both negative branches return an accepted and a rejected presentation
of the same stream, each with polynomially many symbols.
TEXLINE: appendix/saturation.tex:174-179 -/
theorem Formalization69BohnIcalp25Automa.Analysis.representative_payload_proof (hprior : Prior) : ∃ B e : ℕ, ∀ {α : Type} [Fintype α] [Nonempty α] [LinearOrder α] (F : FDFA α) (m : Mode) (r t : Rep α), (Program.Run F m).val = .no r t → Conflict F m r t ∧ pairLen r ≤ B * (F.n + F.k + 1)^e ∧ pairLen t ≤ B * (F.n + F.k + 1)^e := by
  refine ⟨5, 6, ?_⟩
  intro α _ _ _ F m r t h
  rw [run_val_eq_pseudocode F m] at h
  let letters := Finset.univ.sort (α := α)
  let entries := access F letters
  change powerPhase F m letters entries (shifts F m letters entries) = .no r t at h
  cases hs : shifts F m letters entries with
  | some z =>
    rw [hs] at h
    change z = .no r t at h
    subst z
    exact shifts_payload F m letters r t hs
  | none =>
    rw [hs] at h
    change (entries.findSome? (powersAt F m letters)).getD .yes = .no r t at h
    cases hp : entries.findSome? (powersAt F m letters) with
    | none => rw [hp] at h; contradiction
    | some z =>
      rw [hp] at h
      change z = .no r t at h
      subst z
      obtain ⟨e, he, hit⟩ := find_hit hp
      exact powersAt_payload F m letters e r t he hit

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* Proved the two output bounds and the conflict for the exact result of either search.
* Rewriting and splitting the derivative conditional after simplification failed on its decision instance. Extracted the guard first.
* The queue update needed an explicit step equality to preserve the record's original hit field.
* The successor length bound required exposing the appended singleton length before applying the strict depth inequality.
-/

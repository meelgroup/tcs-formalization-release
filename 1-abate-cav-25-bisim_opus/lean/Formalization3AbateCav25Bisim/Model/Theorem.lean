import Formalization3AbateCav25Bisim.Model.Program
import Formalization3AbateCav25Bisim.Model.Prior
import Formalization3AbateCav25Bisim.Meta.ModelClosure
import Formalization3AbateCav25Bisim.Analysis.StutterBisimProof
import Formalization3AbateCav25Bisim.Analysis.QuotientPreservationProof

/-!
# Theorem experiment:quotient

Paper (target.tex:324-326): *For a bounded-branching labelled transition system,
successful verification of the label-preserving classifier and ranking templates
yields a stutter-insensitive bisimulation. The finite quotient constructed by the
paper's extraction queries preserves satisfaction of every CTL\* formula without
next.*

## Correspondence ledger

* "bounded-branching labelled transition system" → `M : LTS S Pi k` (σ-presentation,
  text/ndbl.tex:26-30). No `0 < k` hypothesis is included. For `k = 0` the concrete
  relation is empty, and both sides of (B) have no infinite paths from initial
  states or classes, so the statement stays meaningful. Omitting `0 < k` makes the
  theorem more general than the paper's.
* "label-preserving classifier template" → `hLP`, stated for `θhat` only. The paper's
  template-wide hypothesis `∀ θ s t, f θ s = f θ t → L s = L t` implies it by
  specialisation, so this statement implies the paper's. *Statement decision.*
* "ranking template" → `r : H → S → S → ℕ`, with values in `ℕ` (text/ndbl.tex:72).
* the finite class set → `[Fintype C]`. `[DecidableEq C]` is needed by the program's
  `if c = d` case split (eq:transition versus eq:selfloop).
* "successful verification" → `Program.run O M f r θhat ηhat = some Q`. The piecewise
  verifier eqn:cert2 answered UNSAT, and `Q` is the quotient the extraction queries
  then built. The single-ranking verifier eqn:cert is the constant family
  `ηhat = fun _ => η₀`.
* SMT answers → `O : SatOracle S` with `hO : O.Exact`. Exactness determines every
  answer, so this is the same as reading the queries as exact Prop-valued
  satisfiability. *Idealization of the solver; see Prelude.*
* (A) "yields a stutter-insensitive bisimulation" → `experiment_quotient_bisim`:
  `IsStutterBisim M (fun s t => f θhat s = f θhat t)`, which is the partition `~_f`
  induced by the accepted classifier.
* (B) "the finite quotient … preserves satisfaction of every CTL\* formula without
  next" → `experiment_quotient_preserves`: for every `φ : StateF Pi`, the concrete
  system satisfies `φ` at all initial states iff `Q` satisfies `φ` at all initial
  classes. `Q` is read as the labelled relation `c → d ↔ (c, d) ∈ Q.edges` with
  labels `{p | Q.label c p = true}` and initial region `{c | c ∈ Q.initial}`.
  Preservation is system-level (text/prelims.tex:60-61). A state-wise version is
  false or meaningless on classes of `C` that contain no concrete state, so it
  belongs on the proof side, restricted to the range of `f θhat`.
* `experiment_quotient` is the conjunction (A) ∧ (B), assembled from the two parts.

The paper proves neither part. Part (A) rests on Corollary col:boundednamjoshi and the
cited Theorem thm:namjoshi (Namjoshi 1997). Part (B) rests on the cited Theorem
thm:divsens (Browne-Clarke-Grumberg 1988), applied to the quotient on `C`, which is
not literally `S/~`. Per the author's instruction these are proof obligations for
`Analysis/`, not entries of `Prior`. `Prior` stays empty.
-/

set_option autoImplicit false

namespace Formalization3AbateCav25Bisim

/-- **Part (A).** If the piecewise verifier accepts `(θhat, ηhat)` and extraction returns
`Q`, then the partition induced by the classifier `f θhat` is a stutter-insensitive
bisimulation (Definition def:stuttBisim). -/
theorem experiment_quotient_bisim (hprior : Prior)
    {S Pi Θ H C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}
    (M : LTS S Pi k) (f : Θ → S → C) (r : H → S → S → ℕ) (θhat : Θ) (ηhat : C → H)
    (hLP : ∀ s t : S, f θhat s = f θhat t → M.label s = M.label t)
    (O : SatOracle S) (hO : O.Exact)
    (Q : FiniteQuotient C Pi) (hrun : Program.run O M f r θhat ηhat = some Q) :
    IsStutterBisim M (fun s t => f θhat s = f θhat t) := by
    exact Formalization3AbateCav25Bisim.Analysis.experiment_quotient_bisim_proof hprior (S := S) (Pi := Pi) (Θ := Θ) (H := H) (C := C) (k := k) M f r θhat ηhat hLP O hO Q hrun

/-- **Part (B).** If the piecewise verifier accepts `(θhat, ηhat)` and extraction returns
the finite quotient `Q` on `C`, then for every CTL\* state formula without next, the
concrete system satisfies it iff `Q` does. -/
theorem experiment_quotient_preserves (hprior : Prior)
    {S Pi Θ H C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}
    (M : LTS S Pi k) (f : Θ → S → C) (r : H → S → S → ℕ) (θhat : Θ) (ηhat : C → H)
    (hLP : ∀ s t : S, f θhat s = f θhat t → M.label s = M.label t)
    (O : SatOracle S) (hO : O.Exact)
    (Q : FiniteQuotient C Pi) (hrun : Program.run O M f r θhat ηhat = some Q) :
    ∀ φ : StateF Pi,
      (SysSat M.trans M.label M.init φ ↔
        SysSat (fun c d : C => (c, d) ∈ Q.edges) (fun c : C => {p : Pi | Q.label c p = true})
          (fun c : C => c ∈ Q.initial) φ) := by
    exact Formalization3AbateCav25Bisim.Analysis.experiment_quotient_preserves_proof hprior (S := S) (Pi := Pi) (Θ := Θ) (H := H) (C := C) (k := k) M f r θhat ηhat hLP O hO Q hrun

/-- **Theorem experiment:quotient** (target.tex:324-326). For a bounded-branching
labelled transition system, a label-preserving classifier and a ranking template,
successful (piecewise) verification of `(θhat, ηhat)` yields (A) that the induced
partition is a stutter-insensitive bisimulation, and (B) that the finite quotient
built by the extraction queries satisfies exactly the same CTL\*-without-next
state formulae as the concrete system. -/
theorem experiment_quotient (hprior : Prior)
    {S Pi Θ H C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}
    (M : LTS S Pi k) (f : Θ → S → C) (r : H → S → S → ℕ) (θhat : Θ) (ηhat : C → H)
    (hLP : ∀ s t : S, f θhat s = f θhat t → M.label s = M.label t)
    (O : SatOracle S) (hO : O.Exact)
    (Q : FiniteQuotient C Pi) (hrun : Program.run O M f r θhat ηhat = some Q) :
    IsStutterBisim M (fun s t => f θhat s = f θhat t) ∧
      ∀ φ : StateF Pi,
        (SysSat M.trans M.label M.init φ ↔
          SysSat (fun c d : C => (c, d) ∈ Q.edges) (fun c : C => {p : Pi | Q.label c p = true})
            (fun c : C => c ∈ Q.initial) φ) :=
  ⟨experiment_quotient_bisim hprior M f r θhat ηhat hLP O hO Q hrun,
    experiment_quotient_preserves hprior M f r θhat ηhat hLP O hO Q hrun⟩

end Formalization3AbateCav25Bisim

#modelClosureOfType Formalization3AbateCav25Bisim.experiment_quotient
#print axioms Formalization3AbateCav25Bisim.experiment_quotient

#surplusIn Formalization3AbateCav25Bisim.Model from Formalization3AbateCav25Bisim.experiment_quotient

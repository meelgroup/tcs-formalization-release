import Formalization4CariEsa26Nfa.Analysis.CfUnambiguous

namespace Formalization4CariEsa26Nfa.Analysis

/-- The connected components of the common-future graph restricted to S
partition S. A singleton with no common-future edge still reaches itself.
This supplies the oracle hypothesis of the language preservation theorem. -/
theorem cfOracle_partition {α σ : Type*} (M : NFA α σ) (S : Set σ) :
    IsPartitionOf S (cfOracle M S) := by
  let E : σ → σ → Prop := fun x y => x ∈ S ∧ y ∈ S ∧ commonFuture M x y
  have reversePath : ∀ {x y}, Relation.ReflTransGen E x y → Relation.ReflTransGen E y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ step ih =>
      exact .head ⟨step.2.1, step.1, commonFuture_symm M _ _ step.2.2⟩ ih
  refine ⟨?_, fun _ hB => relOracle_subset (commonFuture M) hB, ?_⟩
  · rintro _ ⟨q, _, rfl⟩
    exact ⟨q, Relation.ReflTransGen.refl⟩
  · intro q hq
    refine ⟨{p | Relation.ReflTransGen E q p}, ⟨⟨q, hq, rfl⟩, .refl⟩, ?_⟩
    rintro _ ⟨⟨r, _, rfl⟩, hrq⟩
    change Relation.ReflTransGen E r q at hrq
    ext p
    change Relation.ReflTransGen E r p ↔ Relation.ReflTransGen E q p
    exact ⟨fun hrp => (reversePath hrq).trans hrp, fun hqp => hrq.trans hqp⟩

end Formalization4CariEsa26Nfa.Analysis

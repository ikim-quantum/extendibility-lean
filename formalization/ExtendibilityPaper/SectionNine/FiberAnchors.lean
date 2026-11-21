import ExtendibilityPaper.Quantum.ProductStateExtendible
import ExtendibilityPaper.Quantum.TensorProductExtendible
import ExtendibilityPaper.Quantum.GluedSource

/-! An immersed bridge need not have a global reference pullback.
Separate annuli still have a common coordinate representative on the
whole source whenever their occurrence regions are disjoint. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine
open scoped Kronecker
open FiniteSystem Matrix ImmersedConstraints TensorExtendible

private theorem tensor_left {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (α : QState A) (β : QState B) : (QChannel.traceRight A B).mapState (tensorState α β) = α := by
  apply QState.ext
  change partialTraceRight (α.val ⊗ₖ β.val) = α.val
  rw [partialTraceRight_kronecker',β.trace_one,one_smul]

private theorem tensor_right {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (α : QState A) (β : QState B) : (QChannel.traceLeft A B).mapState (tensorState α β) = β := by
  apply QState.ext
  change partialTraceLeft (α.val ⊗ₖ β.val) = β.val
  rw [partialTraceLeft_kronecker',α.trace_one,one_smul]

variable {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [∀ i, Nonempty (H i)]
variable {A B S : Finset Ω}

/-- Two arbitrary density matrices on disjoint occurrence factors extend
to a joint density on the whole host. -/
theorem extend_two_marginals (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (α : QState (Basis H A)) (β : QState (Basis H B)) :
    ∃ τ : QState (Basis H S), restrictState ha τ = α ∧ restrictState hb τ = β := by
  classical
  let η := tensorState α β
  let pair := (QChannel.reindex (unionSplit (H := H) hd).symm).mapState η
  have hη : (QChannel.reindex (unionSplit hd)).mapState pair = η := by
    apply QState.ext
    exact reindex_inverse_apply (unionSplit (H := H) hd) η.val
  have hl := (restrictState_union_left hd pair).trans ((congrArg _ hη).trans (tensor_left α β))
  have hr := (restrictState_union_right hd pair).trans ((congrArg _ hη).trans (tensor_right α β))
  let h := Finset.union_subset ha hb
  let δ := pureState (Classical.choice (inferInstance : Nonempty (Basis H (S \ (A ∪ B)))))
  let τ := (QChannel.reindex (split (H := H) h).symm).mapState (tensorState pair δ)
  have hp : restrictState h τ = pair := by
    change (QChannel.traceRight _ _).mapState ((QChannel.reindex (split h)).mapState τ) = pair
    have he : (QChannel.reindex (split h)).mapState τ = tensorState pair δ := by
      apply QState.ext
      exact reindex_inverse_apply (split (H := H) h) (tensorState pair δ).val
    rw [he,tensor_left]
  refine ⟨τ,?_,?_⟩
  · exact (restrictState_trans h Finset.subset_union_left τ).symm.trans
      ((congrArg (restrictState (H := H) Finset.subset_union_left) hp).trans hl)
  · exact (restrictState_trans h Finset.subset_union_right τ).symm.trans
      ((congrArg (restrictState (H := H) Finset.subset_union_right) hp).trans hr)

variable {E : Type*} [MetricSpace E] {G : AmbientSpinSystem E}
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]

/-- Realization of the two separately prescribed physical reference
densities in a common set of source coordinates. -/
theorem exists_separate_anchor (s : Source G P) {A₁ A₂ : Set P} (hd : Disjoint A₁ A₂)
    (α : s.RegionState A₁) (β : s.RegionState A₂) :
    ∃ τ : s.State, (s.readout A₁).mapState τ = α ∧ (s.readout A₂).mapState τ = β := by
  apply extend_two_marginals (H := s.localBasis) (s.regionSites_subset_all A₁) (s.regionSites_subset_all A₂) _ α β
  exact Finset.disjoint_left.mpr fun i hi hj =>
    Set.disjoint_left.mp hd ((s.mem_regionSites A₁ i).mp hi) ((s.mem_regionSites A₂ i).mp hj)

/-- An arbitrary joint density on an embedded union also has a representative
on all occurrence coordinates. -/
theorem exists_joint_anchor (s : Source G P) (V : Set P) (α : s.RegionState V) :
    ∃ τ : s.State, (s.readout V).mapState τ = α := by
  classical
  let δ := pureState (Classical.choice (inferInstance : Nonempty (s.RegionBasis ∅)))
  obtain ⟨τ,hτ,_⟩ := exists_separate_anchor s (A₁ := V) (A₂ := ∅) (by simp) α δ
  exact ⟨τ,hτ⟩

end ExtendibilityPaper.SectionNine

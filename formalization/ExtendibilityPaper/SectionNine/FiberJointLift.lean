import ExtendibilityPaper.SectionNine.FiberCollarLift
import ExtendibilityPaper.SectionNine.FiberSeparatedCollars

/-! Moving, physically separated original occurrences give joint closed embeddings
of their entire thin collars into the prescribed sheet of the host. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

variable {MH : Type*} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type*} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH] [CompactSpace MH] [T2Space MH]
variable {bH : SmoothBoundary d MH NH}

variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]

/-- A common positive width works for the joint readout throughout the
deformation. The two source lifts are continuous in time, agree with the
prescribed original occurrences, and together form a closed embedding both
in the bridge's completed source and in physical space. -/
theorem exists_joint_completed_occurrence (p₀ p₁ : P→Point b R) (q : P→Point bH R)
    (hp₀ : Continuous p₀) (hp₁ : Continuous p₁) (hq : Continuous q)
    (j₀ j₁ : C(P×M,MH))
    (hj₀ : ∀ t x, (q t).f.map (j₀ (t,x)) = (p₀ t).f.map x)
    (hj₁ : ∀ t x, (q t).f.map (j₁ (t,x)) = (p₁ t).f.map x)
    (hi₀ : ∀ t, Function.Injective (p₀ t).f.map)
    (hi₁ : ∀ t, Function.Injective (p₁ t).f.map)
    {gap a : ℝ} (hg : 0<gap) (hgap : ∀ t x y, gap ≤ dist ((p₀ t).f.map x) ((p₁ t).f.map y))
    (ha : 0<a) (haR : a<R) :
    ∃ ε : ℝ, 0<ε ∧ ε<a ∧ ∀ w, 0≤w → w≤ε →
      ∃ J₀ J₁ : C(P×Completion b w,Completion bH a),
        (∀ t, IsClosedEmbedding (Sum.elim (fun z => J₀ (t,z)) (fun z => J₁ (t,z)))) ∧
        (∀ t, IsClosedEmbedding (Sum.elim ((p₀ t).completedMap w) ((p₁ t).completedMap w))) ∧
        (∀ t z, (q t).completedMap a (J₀ (t,z)) = (p₀ t).completedMap w z) ∧
        (∀ t z, (q t).completedMap a (J₁ (t,z)) = (p₁ t).completedMap w z) ∧
        (∀ t x, J₀ (t,original b w x) = original bH a (j₀ (t,x))) ∧
        (∀ t x, J₁ (t,original b w x) = original bH a (j₁ (t,x))) ∧
        ∀ t x y, gap/2 ≤ dist ((p₀ t).completedMap w x) ((p₁ t).completedMap w y) := by
  obtain ⟨u,hu,hua,h₀⟩ := exists_family_completed_occurrence p₀ q hp₀ hq j₀ hj₀ hi₀ ha haR
  obtain ⟨v,hv,_,h₁⟩ := exists_family_completed_occurrence p₁ q hp₁ hq j₁ hj₁ hi₁ ha haR
  obtain ⟨c,hc,_,hsep⟩ := uniform_separated_completions p₀ p₁ hp₀ hp₁ (ha.trans haR) hg hi₀ hi₁ hgap
  refine ⟨min u (min v c), lt_min hu (lt_min hv hc), (min_le_left _ _).trans_lt hua,?_⟩
  intro w hw hε
  obtain ⟨J₀,hJ₀,_,phys₀,orig₀⟩ := h₀ w hw (hε.trans (min_le_left _ _))
  obtain ⟨J₁,hJ₁,_,phys₁,orig₁⟩ := h₁ w hw (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs (t : P) := hsep t w hw (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨⟨J₀,hJ₀⟩,⟨J₁,hJ₁⟩,?_,fun t => (hs t).1,phys₀,phys₁,orig₀,orig₁,fun t => (hs t).2⟩
  intro t
  have hphys : (q t).completedMap a ∘ Sum.elim (fun z => J₀ (t,z)) (fun z => J₁ (t,z)) =
      Sum.elim ((p₀ t).completedMap w) ((p₁ t).completedMap w) := by
    funext z
    cases z with
    | inl x => exact phys₀ t x
    | inr x => exact phys₁ t x
  apply ((hJ₀.comp (continuous_const.prodMk continuous_id)).sumElim
    (hJ₁.comp (continuous_const.prodMk continuous_id))).isClosedEmbedding
  exact Function.Injective.of_comp (f := (q t).completedMap a) (hphys ▸ (hs t).1.injective)

end ExtendibilityPaper.SectionNine.MovingAnnuli

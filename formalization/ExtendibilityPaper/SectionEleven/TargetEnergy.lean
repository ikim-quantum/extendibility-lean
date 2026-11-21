import ExtendibilityPaper.SectionEleven.SourceAnnulus

/-! Reading the energy of a local term from the positive target witness.
The ball testing the term may extend into the hole's witness collar. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace ExtendibilityPaper.SectionEleven
open FiniteSystem SectionTen ImmersedConstraints FiniteEmbeddedWitness Set Metric

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {ι : Type*}
variable (K : LocalHamiltonian H.siteBasis ι)
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {V W : Set P} (hVW : V ⊆ W) (hi : InjOn s.map W)
variable (hb : Bornology.IsBounded (s.map '' W))
variable {U : Set E} {R r : ℝ} (hr : r ≤ R) {σ θ : GlobalState H.siteBasis}

private theorem physical_ball_marginal (ψ : s.RegionState W)
    (hψ : IsConsistentOn s (BallDataOn.ofGlobalState (U := U) σ) W r hr ψ)
    (q : ReferenceQuery s U W R r) :
    restrictState (H := H.siteBasis) (H.regionSites_mono isBounded_ball hb (branch_ball_subset s q.branch q.patch_subset))
      ((toPhysical s hi hb).mapState ψ) = σ.state (H.regionSites (ball q.center r) isBounded_ball) := by
  have he : q.branch.toPhysical.mapState ((s.restriction q.patch_subset).mapState ψ) =
      (H.restriction isBounded_ball hb (branch_ball_subset s q.branch q.patch_subset)).mapState
        ((toPhysical s hi hb).mapState ψ) :=
    QState.ext (branch_readout s hi hb q.branch q.patch_subset ψ.val)
  exact he.symm.trans ((hψ.reference_equation s _ q).trans
    (σ.consistent (H.regionSites_mono isBounded_ball isBounded_ball (ball_subset_ball hr))))

/-- If a term outside the target hole lies in a tested ball, it annihilates
the output. Only the term's physical support must be visible. -/
theorem target_term_zero (hσ : ZeroOutside K ∅ σ)
    (hm : (fromPhysical s (hi.mono hVW) (hb.subset (image_mono hVW))).mapState
      (θ.state (H.regionSites (s.map '' V) (hb.subset (image_mono hVW)))) ∈
      informationConvexOn s (BallDataOn.ofGlobalState (U := U) σ) V W hVW r hr)
    (i : ι) (q : ReferenceQuery s U W R r)
    (hiV : K.support i ⊆ H.regionSites (s.map '' V) (hb.subset (image_mono hVW)))
    (hiq : K.support i ⊆ H.regionSites (ball q.center r) isBounded_ball) :
    K.Q i * (θ.state (K.support i)).val = (θ.state (K.support i)).val := by
  obtain ⟨ψ, hψ, hvis⟩ := hm
  let ζ := (toPhysical s hi hb).mapState ψ
  have hphys : restrictState (H := H.siteBasis) (H.regionSites_mono (hb.subset (image_mono hVW)) hb (image_mono hVW)) ζ =
      θ.state (H.regionSites (s.map '' V) (hb.subset (image_mono hVW))) := by
    change (H.restriction (hb.subset (image_mono hVW)) hb (image_mono hVW)).mapState ζ = _
    have he : (toPhysical s (hi.mono hVW) (hb.subset (image_mono hVW))).mapState
        ((s.restriction hVW).mapState ψ) =
      (H.restriction (hb.subset (image_mono hVW)) hb (image_mono hVW)).mapState ζ :=
      QState.ext (nested_readout s hi hb hVW (hb.subset (image_mono hVW)) ψ.val)
    rw [← he]
    change (s.restriction hVW).mapState ψ = _ at hvis
    rw [hvis]
    exact QState.ext (reindex_inverse_apply (basisEquiv s (hi.mono hVW) _) _)
  have hball := physical_ball_marginal s hi hb hr ψ hψ q
  have h₁ := congrArg (restrictState (H := H.siteBasis) hiV) hphys
  have h₂ := congrArg (restrictState (H := H.siteBasis) hiq) hball
  simp only [restrictState_trans, θ.consistent, σ.consistent] at h₁ h₂
  have he : θ.state (K.support i) = σ.state (K.support i) := h₁.symm.trans h₂
  rw [he]
  exact hσ i (by simp)

/-- An interaction crossing the outer boundary is tested against the *joint*
exterior and collar density. Interior interactions use the consistent target
witness, including branches extending into its moving collar. -/
theorem zeroOutside_of_target_readouts {X Y B C : Finset H.Site} {ρ : GlobalState H.siteBasis}
    (hσ : ZeroOutside K ∅ σ) (hρ : ZeroOutside K X ρ)
    (hXB : X ⊆ B) (hCX : Disjoint C X)
    (hcollar : ∀ D : Finset H.Site, Disjoint D B → θ.state (D ∪ C) = ρ.state (D ∪ C))
    (hm : (fromPhysical s (hi.mono hVW) (hb.subset (image_mono hVW))).mapState
      (θ.state (H.regionSites (s.map '' V) (hb.subset (image_mono hVW)))) ∈
      informationConvexOn s (BallDataOn.ofGlobalState (U := U) σ) V W hVW r hr)
    (hcover : ∀ i, Disjoint (K.support i) Y →
      ((K.support i ⊆ H.regionSites (s.map '' V) (hb.subset (image_mono hVW))) ∧
        ∃ q : ReferenceQuery s U W R r,
          K.support i ⊆ H.regionSites (ball q.center r) isBounded_ball) ∨
      K.support i ⊆ (K.support i \ B) ∪ C) :
    ZeroOutside K Y θ := by
  intro i hiY
  rcases hcover i hiY with ⟨hiV, q, hiq⟩ | houter
  · exact target_term_zero K s hVW hi hb hr hσ hm i q hiV hiq
  · have hd : Disjoint (K.support i \ B) B :=
      Finset.disjoint_left.mpr fun _ ha => (Finset.mem_sdiff.mp ha).2
    have hab := congrArg (restrictState (H := H.siteBasis) houter)
      (hcollar (K.support i \ B) hd)
    simp only [θ.consistent, ρ.consistent] at hab
    rw [hab]
    exact hρ i ((Finset.disjoint_union_left.mpr ⟨hd.mono_right hXB, hCX⟩).mono_left houter)

end ExtendibilityPaper.SectionEleven

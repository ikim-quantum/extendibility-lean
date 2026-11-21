import ExtendibilityPaper.SectionNine.BridgeGeometricCollarPropagation
import ExtendibilityPaper.Quantum.GeometricFiniteSource

/-! Proposition 9.5 on a prescribed smooth bridge deformation with its
two standard outer faces. Both sectors use the finite physical reference
and the actual Section 7 forward channel at the original control radius. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
universe u
open ExtendibilityPaper.Geometry BridgeFrame TameParameterSpace WorkingCollar
open TameStateFamily MicroRecipe MovingAnnuli
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R δ r micro : ℝ}

/-- The Section 7 channel for this path carries both endpoint sectors at the
original control radius. The joint sector uses the prescribed clearance. -/
def TransportsOuterSectors (p : unitInterval → Point b R)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (p z.1).f.map z.2))
    (ends : Bool → Set N) (δ : ℝ) (hr : 0<r) (hm : 0 < micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r) (sq : r≤(MainScales.constants d).macroscopic*(R/8))
    {U : Set (Ambient d)} (buf : ∀ t, (p t).HasDataBuffer U (8*r))
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r)) : Prop :=
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [(p 0).positive] : R/8≤R)
      (MainScales.constants d).macroscopic_pos.le)
    let src := fun t => workingSource H (p t) (8*r) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) (MainScales.constants_working_width_lt hr sr)
    let K := fun t i => occurrence (p t) (8*r) (ends i)
    let Φ := materialForward p (Point.continuous_of_jointly_smooth_immersion p hs) 0 1 readoutInterval U buf
      H hU σ hr hm hsmall sr (hσ.ofFiniteState R)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    ∃ (ei : ∀ t i, InjOn (src t).map (K t i)) (wi : ∀ t i, (src t).map '' K t i ⊆ U),
      MapsTo Φ.mapState (separateSector hU σ (p 0) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw hr ref ends (ei 0) (wi 0))
        (separateSector hU σ (p 1) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw hr ref ends (ei 1) (wi 1)) ∧
      ∀ _ : 16*r<δ, ∃ (ej : ∀ t, InjOn (src t).map (K t false ∪ K t true))
          (wj : ∀ t, (src t).map '' (K t false ∪ K t true) ⊆ U),
        MapsTo Φ.mapState (jointSector hU σ (p 0) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw hr ref ends (ej 0) (wj 0))
          (jointSector hU σ (p 1) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw hr ref ends (ej 1) (wj 1))

theorem standard_outer_transport
    (p : unitInterval → Point b R)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (p z.1).f.map z.2))
    (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (jo : ∀ i, IsOpen (range (j i))) (di : Disjoint (range (j false)) (range (j true)))
    (F : Bool → unitInterval → SmoothDiskEmbedding d)
    (ν : ∀ i t, (F i t).toImmersedRegion.UnitNormal)
    (tube : ∀ i t, InjOn (normalTube (F i t).toImmersedRegion (ν i t)) (univ ×ˢ Ioo (-R) R))
    (emb : ∀ i t, Injective ((p t).f.boundaryMap ∘ j i))
    (face : ∀ i t, range ((p t).f.boundaryMap ∘ j i)=frontier (F i t).image)
    (inward : ∀ i t x, ∀ᶠ s in 𝓝[>] (0:ℝ),
      (p t).f.boundaryMap (j i x)-s • (p t).normal.map (j i x)∈(F i t).image)
    (gap : ∀ t, ∀ x ∈ (F false t).image, ∀ y ∈ (F true t).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (sq : r≤(MainScales.constants d).macroscopic*(R/8))
    {U : Set (Ambient d)} (buf : ∀ t, (p t).HasDataBuffer U (8*r))
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r)) :
    TransportsOuterSectors p hs (fun i => range (j i)) δ hr hm hsmall sq buf H hU σ hσ := by
  let ends := fun i => range (j i)
  change TransportsOuterSectors p hs ends δ hr hm hsmall sq buf H hU σ hσ
  unfold TransportsOuterSectors
  intro sr src K Φ hw ref
  have hR := (p 0).positive
  have hQ : 0<R/8 := by linarith
  have hQR : R/8≤R := by linarith
  have ei (t : unitInterval) (i : Bool) : InjOn (src t).map (K t i) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    change (p t).completedMap (8*r) _=(p t).completedMap (8*r) _ at e
    rw [Point.completedMap_original,Point.completedMap_original] at e
    exact congrArg _ (embedded_halfCollar (p t) (F i t) (j i) (jo i) (face i t) (inward i t) (ν i t) (tube i t) (emb i t) hx hy e)
  have wi (t : unitInterval) (i : Bool) : (src t).map '' K t i ⊆ U :=
    (image_subset_range _ _).trans (buf t).range_subset
  obtain ⟨Γ,host,regs⟩ := readout_realizing_endpoint_registers p hs j sj rj jo di F ν tube emb face inward gap H (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw
  have hp := Point.continuous_of_jointly_smooth_immersion p hs
  refine ⟨ei,wi,propagate_separate p hp hQ hQR Γ host ends buf H hU σ hr hm hsmall sq sr
    (hσ.ofFiniteState _) (hσ.ofFiniteState _) regs ei wi,?_⟩
  intro far
  have inside (t : unitInterval) (i : Bool) {x} (hx : x∈K t i) : (src t).map x∈(F i t).image := by
    obtain ⟨z,hz,rfl⟩ := hx
    change (p t).completedMap (8*r) (original b (8*r) z)∈_
    rw [Point.completedMap_original]
    exact ((physical_image_halfCollar (p t) (F i t) (j i) (jo i) (face i t) (inward i t) (ν i t) (tube i t)).subset ⟨z,hz,rfl⟩).1
  have ej (t : unitInterval) : InjOn (src t).map (K t false ∪ K t true) := by
    apply (injOn_union (disjoint_occurrence (p t) (8*r) di)).mpr
    refine ⟨ei t false,ei t true,fun x hx y hy eq => ?_⟩
    have sep := gap t _ (inside t false hx) _ (inside t true hy)
    rw [eq,dist_self] at sep
    linarith
  have wj (t : unitInterval) : (src t).map '' (K t false ∪ K t true) ⊆ U :=
    (image_subset_range _ _).trans (buf t).range_subset
  exact ⟨ej,wj,propagate_joint p hp hQ hQR Γ host ends buf H hU σ hr hm hsmall sq sr
    (hσ.ofFiniteState _) (hσ.ofFiniteState _) far regs ej wj⟩

end ExtendibilityPaper.SectionNine.GeometricCollar

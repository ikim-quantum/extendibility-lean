import ExtendibilityPaper.SectionNine.BridgeInwardSectorTransferReadout
import ExtendibilityPaper.SectionNine.BridgeGeometricCollarPropagation

/-! Proposition 9.5 with the manuscript's one-sided tameness of the outer
fillings at the radius of the bridge. The exterior tubes of the fillings
have a separate radius `e` with `8r<e`. The original Section 7 channel at
the original control radius maps the separate sector into the separate
sector, and the joint sector into the joint sector at clearance above
`16r`. Both are on the half-collars of depth `R/2`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily MicroRecipe
open BridgeFrame MovingAnnuli TameSelectedTransportReadoutPath
universe u v w

section Propagation
variable {d : ℕ} [NeZero d] {M : Type v} {N : Type w}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R Q δ r micro : ℝ}
  (p : unitInterval → Point b R) (hp : Continuous p) (hQ : 0<Q) (hQR : Q≤R)
  (A : Bool → unitInterval → Point (RoundAnnulus.boundary d) Q) (cA : ∀ i, Continuous (A i))
  (m : Bool → C(unitInterval × RoundAnnulus.Source d,M))
  (hit : ∀ i t x, (p t).f.map (m i (t,x))=(A i t).f.map x)
  (comp : ∀ i t, Injective ((A i t).completedMap (8*r)))
  (ends : Bool → Set N) {U : Set (Ambient d)}
  (buf : ∀ t, (p t).HasDataBuffer U (8*r))
  (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
  (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
  (sq : r≤(MainScales.constants d).macroscopic*Q) (sr : r≤(MainScales.constants d).macroscopic*R)
local notation "widthR" => MainScales.constants_working_width_lt hr sr
local notation "refR" => MainScales.constants_reference_le_data hr sr
local notation "pos8" => (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr))
local notation "src" => (fun t => workingSource H (p t) (8*r) pos8 widthR)
local notation "K" => (fun t i => occurrence (p t) (8*r) (ends i))
local notation "cutAt" => (fun (t : unitInterval) (i : Bool) => original b (8*r) '' range (fun x => m i (t,x)))
variable (dq : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=Q) hU σ)
      (standardScheduledConfigurations d micro r))
    (dr : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
      (standardScheduledConfigurations d micro r))
local notation "Φ" => materialForward p hp 0 1 readoutInterval U buf H hU σ hr hm hsmall sr dr
local notation "Γq" => (fun t => (p t).restrictScale hQ hQR)
local notation "cq" => (Point.continuous_restrictScale hQ hQR).comp hp
local notation "bufq" => (fun t => restrictedBuffer (p t) hQ hQR (buf t))

include hQ hQR cA hit comp dq sq in
theorem propagate_separate_of_completion
    (dis : ∀ t ∈ ({0,1} : Set unitInterval),
      Disjoint (range (fun x => m false (t,x))) (range (fun x => m true (t,x))))
    (registers : ∀ t ∈ ({0,1} : Set unitInterval), ∀ i,
      cutAt t i ⊆ K t i ∧ (src t).regionSites (cutAt t i)=(src t).regionSites (K t i))
    (emb : ∀ t i, InjOn (src t).map (K t i)) (win : ∀ t i, (src t).map '' K t i⊆U) :
    MapsTo (Φ).mapState (separateSector hU σ (p 0) pos8 widthR hr refR ends (emb 0) (win 0))
      (separateSector hU σ (p 1) pos8 widthR hr refR ends (emb 1) (win 1)) := by
  obtain ⟨Y,hy,d₀,d₁,C,forward,_⟩ := material_separate_transport_of_completion
    A Γq cA cq m hit hr comp sq 0 1 readoutInterval (dis 0 (by simp)) (dis 1 (by simp))
    U bufq H hU σ micro hm hsmall dq
  have region (t : unitInterval) (i : Bool) : (Y i).visibleImage t=cutAt t i := by
    rw [visibleImage_material,(hy i).2]
  have endpoint (t : unitInterval) (ht : t∈({0,1}:Set unitInterval)) (dt) :=
    separate_readout_eq_sector p hQ hQR 0 t buf hU σ hr sq ends Y dt
      (fun i => (region t i).symm ▸ (registers t ht i).1)
      (fun i => (region t i).symm ▸ (registers t ht i).2) (emb t) (win t)
  intro ρ hρ
  have h := (endpoint 1 (by simp) d₁).subset (C.forward_mem ρ ((endpoint 0 (by simp) d₀).symm.subset hρ))
  rw [forward] at h
  exact (material_forward_scale p hp hQ hQR 0 1 readoutInterval U buf H hU σ hr hm hsmall sq sr dq dr ρ hρ.1).symm ▸ h

include hQ hQR cA hit comp dq sq in
theorem propagate_joint_of_completion
    (far : ∀ t x y, 16*r<dist ((A false t).f.map x) ((A true t).f.map y))
    (registers : ∀ t ∈ ({0,1} : Set unitInterval), ∀ i,
      cutAt t i ⊆ K t i ∧ (src t).regionSites (cutAt t i)=(src t).regionSites (K t i))
    (emb : ∀ t, InjOn (src t).map (K t false ∪ K t true))
    (win : ∀ t, (src t).map '' (K t false ∪ K t true) ⊆ U) :
    MapsTo (Φ).mapState (jointSector hU σ (p 0) pos8 widthR hr refR ends (emb 0) (win 0))
      (jointSector hU σ (p 1) pos8 widthR hr refR ends (emb 1) (win 1)) := by
  obtain ⟨Y,_,_,region,C,forward,_⟩ := separated_material_joint_transport_of_completion
    A Γq cA cq m hit hr comp far sq 0 1 readoutInterval U bufq H hU σ micro hm hsmall dq
  have image (t : unitInterval) : Y.visibleImage t=cutAt t false ∪ cutAt t true := by
    rw [region,Set.image_union]
  have endpoint (t : unitInterval) (ht : t∈({0,1}:Set unitInterval)) :=
    joint_readout_eq_sector p hQ hQR 0 t buf hU σ hr sq ends Y
      (by rw [image]; exact union_subset_union (registers t ht false).1 (registers t ht true).1)
      (by rw [image,(src t).regionSites_union,(src t).regionSites_union,(registers t ht false).2,(registers t ht true).2])
      (emb t) (win t)
  intro ρ hρ
  have h := (endpoint 1 (by simp)).subset (C.forward_mem ρ ((endpoint 0 (by simp)).symm.subset hρ))
  rw [forward] at h
  exact (material_forward_scale p hp hQ hQR 0 1 readoutInterval U buf H hU σ hr hm hsmall sq sr dq dr ρ hρ.1).symm ▸ h

end Propagation

section Transport
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R δ r micro e : ℝ}

/-- Proposition 9.5 on a prescribed deformation. At each time the two
fillings have the inward collar at `R` and a two-sided tube at `e`. -/
theorem inward_outer_transport
    (p : unitInterval → Point b R)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (p z.1).f.map z.2))
    (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (jo : ∀ i, IsOpen (range (j i))) (di : Disjoint (range (j false)) (range (j true)))
    (F : Bool → unitInterval → SmoothDiskEmbedding d)
    (ν : ∀ i t, (F i t).toImmersedRegion.UnitNormal)
    (col : ∀ i t, (F i t).toImmersedRegion.InnerNormalCollar (ν i t) R)
    (ext : ∀ i t, (F i t).IsTameBoundary e)
    (emb : ∀ i t, Injective ((p t).f.boundaryMap ∘ j i))
    (face : ∀ i t, range ((p t).f.boundaryMap ∘ j i)=frontier (F i t).image)
    (inward : ∀ i t x, ∀ᶠ s in 𝓝[>] (0:ℝ),
      (p t).f.boundaryMap (j i x)-s • (p t).normal.map (j i x)∈(F i t).image)
    (gap : ∀ t, ∀ x ∈ (F false t).image, ∀ y ∈ (F true t).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (sq : r≤(MainScales.constants d).macroscopic*(R/8)) (he : 8*r<e)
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
  have w8 : 8*r<R/8 := MainScales.constants_working_width_lt hr sq
  have ei (t : unitInterval) (i : Bool) : InjOn (src t).map (K t i) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    change (p t).completedMap (8*r) _=(p t).completedMap (8*r) _ at eq
    rw [Point.completedMap_original,Point.completedMap_original] at eq
    exact congrArg _ (embedded_halfCollar_of_inward (p t) (F i t) (j i) (jo i) (face i t) (inward i t)
      (col i t) (emb i t) hx hy eq)
  have wi (t : unitInterval) (i : Bool) : (src t).map '' K t i ⊆ U :=
    (image_subset_range _ _).trans (buf t).range_subset
  obtain ⟨A,m,cA,hit,comp,dis,far,regs⟩ := inward_readout_registers p hs j sj rj jo di F ν col ext emb face
    inward gap H (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) hw w8 he
  have hp := Point.continuous_of_jointly_smooth_immersion p hs
  refine ⟨ei,wi,propagate_separate_of_completion p hp hQ hQR A cA m hit comp ends buf H hU σ hr hm hsmall sq sr
    (hσ.ofFiniteState _) (hσ.ofFiniteState _) (fun t _ => dis t) regs ei wi,?_⟩
  intro clear
  have inside (t : unitInterval) (i : Bool) {x} (hx : x∈K t i) : (src t).map x∈(F i t).image := by
    obtain ⟨z,hz,rfl⟩ := hx
    change (p t).completedMap (8*r) (original b (8*r) z)∈_
    rw [Point.completedMap_original]
    exact ((physical_image_halfCollar_of_inward (p t) (F i t) (j i) (jo i) (face i t) (inward i t)
      (col i t)).subset ⟨z,hz,rfl⟩).1
  have ej (t : unitInterval) : InjOn (src t).map (K t false ∪ K t true) := by
    apply (injOn_union (disjoint_occurrence (p t) (8*r) di)).mpr
    refine ⟨ei t false,ei t true,fun x hx y hy eq => ?_⟩
    have sep := gap t _ (inside t false hx) _ (inside t true hy)
    rw [eq,dist_self] at sep
    linarith
  have wj (t : unitInterval) : (src t).map '' (K t false ∪ K t true) ⊆ U :=
    (image_subset_range _ _).trans (buf t).range_subset
  exact ⟨ej,wj,propagate_joint_of_completion p hp hQ hQR A cA m hit comp ends buf H hU σ hr hm hsmall sq sr
    (hσ.ofFiniteState _) (hσ.ofFiniteState _) (fun t x y => clear.trans_le (far t x y)) regs ej wj⟩

end Transport
end ExtendibilityPaper.SectionNine.GeometricCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GeometricCollar.propagate_separate_of_completion,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.propagate_joint_of_completion,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.inward_outer_transport] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

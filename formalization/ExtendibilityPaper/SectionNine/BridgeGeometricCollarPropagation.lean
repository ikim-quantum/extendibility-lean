import ExtendibilityPaper.SectionNine.BridgeTransportScaleVisible
import ExtendibilityPaper.SectionNine.BridgeTransportSectorIdentification
import ExtendibilityPaper.SectionNine.BridgeGeometricCollarEndpointPath

/-! Propagation of the prescribed geometric vacuum marginals by the
original Section 7 channel along the given bridge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
open Set Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily MicroRecipe
open BridgeFrame MovingAnnuli TameSelectedTransportReadoutPath
universe u v w
variable {d : ℕ} [NeZero d] {M : Type v} {N : Type w}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R Q δ r micro : ℝ}
  (p : unitInterval → Point b R) (hp : Continuous p) (hQ : 0<Q) (hQR : Q≤R)
  (Γ : C(unitInterval,TameReadout b Q δ))
  (host : ∀t, (Γ t).val.1=(p t).restrictScale hQ hQR)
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
local notation "cutAt" => (fun (t : unitInterval) (i : Bool) => original b (8*r) '' range ((Γ t).val.2.2 i))
variable (dq : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=Q) hU σ)
      (standardScheduledConfigurations d micro r))
    (dr : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
      (standardScheduledConfigurations d micro r))
local notation "Φ" => materialForward p hp 0 1 readoutInterval U buf H hU σ hr hm hsmall sr dr
local notation "Γq" => (fun t => (p t).restrictScale hQ hQR)
local notation "cq" => (Point.continuous_restrictScale hQ hQR).comp hp
local notation "bufq" => (fun t => restrictedBuffer (p t) hQ hQR (buf t))

include host dq sq in
theorem propagate_separate
    (registers : ∀ t ∈ ({0,1} : Set unitInterval), ∀ i,
      cutAt t i ⊆ K t i ∧ (src t).regionSites (cutAt t i)=(src t).regionSites (K t i))
    (emb : ∀ t i, InjOn (src t).map (K t i)) (win : ∀ t i, (src t).map '' K t i⊆U) :
    MapsTo (Φ).mapState (separateSector hU σ (p 0) pos8 widthR hr refR ends (emb 0) (win 0))
      (separateSector hU σ (p 1) pos8 widthR hr refR ends (emb 1) (win 1)) := by
  have hit (i : Bool) (t : unitInterval) (x : RoundAnnulus.Source d) :
      (Γq t).f.map (readoutOccurrence Γ i (t,x))=(readoutPoint Γ i t).f.map x := by
    exact (congrArg (fun z : Point b Q => z.f.map (readoutOccurrence Γ i (t,x))) (host t)).symm.trans
      ((Γ t).property.2.2.1 i x)
  obtain ⟨Y,hy,d₀,d₁,C,forward,_⟩ := material_separate_transport_at_scale
    (fun i t => readoutPoint Γ i t) Γq (fun i => (readoutPoint Γ i).continuous) cq (readoutOccurrence Γ) hit
    (fun i t => (Γ t).property.1 i) (fun i t => (Γ t).property.2.1 i) hr sq 0 1 readoutInterval
    (Γ 0).property.2.2.2.1 (Γ 1).property.2.2.2.1 U bufq H hU σ micro hm hsmall dq
  have region (t : unitInterval) (i : Bool) : (Y i).visibleImage t=cutAt t i := by
    rw [visibleImage_material,(hy i).2]; rfl
  have endpoint (t : unitInterval) (ht : t∈({0,1}:Set unitInterval)) (dt) :=
    separate_readout_eq_sector p hQ hQR 0 t buf hU σ hr sq ends Y dt
      (fun i => (region t i).symm ▸ (registers t ht i).1)
      (fun i => (region t i).symm ▸ (registers t ht i).2) (emb t) (win t)
  intro ρ hρ
  have h := (endpoint 1 (by simp) d₁).subset (C.forward_mem ρ ((endpoint 0 (by simp) d₀).symm.subset hρ))
  rw [forward] at h
  exact (material_forward_scale p hp hQ hQR 0 1 readoutInterval U buf H hU σ hr hm hsmall sq sr dq dr ρ hρ.1).symm ▸ h

include host dq sq in
theorem propagate_joint
    (gap : 16*r<δ)
    (registers : ∀ t ∈ ({0,1} : Set unitInterval), ∀ i,
      cutAt t i ⊆ K t i ∧ (src t).regionSites (cutAt t i)=(src t).regionSites (K t i))
    (emb : ∀ t, InjOn (src t).map (K t false ∪ K t true))
    (win : ∀ t, (src t).map '' (K t false ∪ K t true) ⊆ U) :
    MapsTo (Φ).mapState (jointSector hU σ (p 0) pos8 widthR hr refR ends (emb 0) (win 0))
      (jointSector hU σ (p 1) pos8 widthR hr refR ends (emb 1) (win 1)) := by
  have hit (i : Bool) (t : unitInterval) (x : RoundAnnulus.Source d) :
      (Γq t).f.map (readoutOccurrence Γ i (t,x))=(readoutPoint Γ i t).f.map x := by
    exact (congrArg (fun z : Point b Q => z.f.map (readoutOccurrence Γ i (t,x))) (host t)).symm.trans
      ((Γ t).property.2.2.1 i x)
  obtain ⟨Y,_,_,region,C,forward,_⟩ := separated_material_joint_transport_at_scale
    (fun i t => readoutPoint Γ i t) Γq (fun i => (readoutPoint Γ i).continuous) cq (readoutOccurrence Γ) hit
    (fun i t => (Γ t).property.1 i) (fun i t => (Γ t).property.2.1 i) hr
    (fun t x y => gap.trans_le ((Γ t).property.2.2.2.2 x y)) sq 0 1 readoutInterval
    U bufq H hU σ micro hm hsmall dq
  have image (t : unitInterval) : Y.visibleImage t=cutAt t false ∪ cutAt t true := by
    rw [region,Set.image_union]; rfl
  have endpoint (t : unitInterval) (ht : t∈({0,1}:Set unitInterval)) :=
    joint_readout_eq_sector p hQ hQR 0 t buf hU σ hr sq ends Y
      (by rw [image]; exact union_subset_union (registers t ht false).1 (registers t ht true).1)
      (by rw [image,(src t).regionSites_union,(src t).regionSites_union,(registers t ht false).2,(registers t ht true).2])
      (emb t) (win t)
  intro ρ hρ
  have h := (endpoint 1 (by simp)).subset (C.forward_mem ρ ((endpoint 0 (by simp)).symm.subset hρ))
  rw [forward] at h
  exact (material_forward_scale p hp hQ hQR 0 1 readoutInterval U buf H hU σ hr hm hsmall sq sr dq dr ρ hρ.1).symm ▸ h

end ExtendibilityPaper.SectionNine.GeometricCollar

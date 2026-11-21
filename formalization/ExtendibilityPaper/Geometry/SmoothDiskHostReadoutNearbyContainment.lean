import ExtendibilityPaper.Geometry.SmoothDiskHostReadoutNearby

/-! # Nearby host lifts retain the old readout occurrence

An actual independent readout comparison is constructed, and compact local
uniqueness identifies its embedded image with the host comparison. Thus the
readout occurrence containment is proved rather than supplied as a premise.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.HostReadoutNearby
open WorkingCollar TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {MH : Type*} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type*} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH]
variable [CompactSpace MH] [T2Space MH]
variable {bH : SmoothBoundary d MH NH} {RH : ℝ}
variable {MY : Type*} [TopologicalSpace MY] [ChartedSpace (EuclideanHalfSpace d) MY]
variable {NY : Type*} [TopologicalSpace NY] [ChartedSpace (Ambient (d-1)) NY]
variable [IsManifold (𝓡∂ d) ∞ MY] [IsManifold (𝓡 (d-1)) ∞ NY]
variable [CompactSpace MY] [T2Space MY]
variable {bY : SmoothBoundary d MY NY} {RY : ℝ}
variable {P : Type*} [TopologicalSpace P]

/-- The actual host image of the new selected readout core is an old native
readout occurrence. No independently chosen source occurrence is identified
merely because it has the same physical coordinate. -/
theorem exists_open_original_selected_readout_containment
    (pH : Point bH RH) (pY : Point bY RY)
    {r aH : ℝ} (hr : 0<r) (hrY : 8*r<RY) (haH : 0≤aH) (haHR : aH<RH)
    (qY : P→Point bY RY) (hqY : Continuous qY) (p₀ : P) (hbaseY : qY p₀=pY)
    (J : Completion bY (8*r)→Completion bH aH) (hJ : Continuous J)
    (hJphys : ∀z,pH.completedMap aH (J z)=pY.completedMap (8*r) z)
    (direct : P×MY→Completion bH aH) (hdirect : Continuous direct)
    (hdirectphys : ∀q x,pH.completedMap aH (direct (q,x))=(qY q).f.map x)
    (hdirectbase : ∀x,direct (p₀,x)=J (original bY (8*r) x)) :
    ∃V:Set P, IsOpen V ∧ p₀∈V ∧ ∀q∈V,∀K:Set NY,
      (∀n∈K,(qY q).f.map (bY.inclusion n)=pY.f.map (bY.inclusion n) ∧
        (qY q).normal.map n=pY.normal.map n) →
      (fun x=>direct (q,x)) '' selectedDeepOriginal (qY q).collar K (5*r) ⊆
        J '' (original bY (8*r) '' selectedDeepOriginal pY.collar K (3*r)) := by
  obtain ⟨U,hU,hpU,E,hE,_,hphys,hbase,hdeep⟩ :=
    pY.exists_open_completed_selected_reverse_deep r hr hrY
  let O : Set P := qY ⁻¹' U
  have hO : IsOpen O := hU.preimage hqY
  have hpO : p₀∈O := by change qY p₀∈U; rwa [hbaseY]
  let j : O→U := fun q=>⟨qY q.val,q.property⟩
  have hj : Continuous j := (hqY.comp continuous_subtype_val).subtype_mk _
  let D : O×Completion bY (4*r)→Completion bY (8*r) := fun qz=>E (j qz.1,qz.2)
  have hD : Continuous D := hE.comp ((hj.comp continuous_fst).prodMk continuous_snd)
  have hDb : ∀z,D (⟨p₀,hpO⟩,z)=inclusion (by linarith : 4*r≤8*r) z := by
    intro z
    change E (j ⟨p₀,hpO⟩,z)=_
    have he : j ⟨p₀,hpO⟩=⟨pY,hpU⟩ := Subtype.ext hbaseY
    rw [he,hbase]
  have he := eventually_original_lift_eq pH pY haH haHR (by linarith : 4*r≤8*r)
    (fun q:O=>qY q.val) ⟨p₀,hpO⟩ J hJ hJphys D hD
    (fun q z=>hphys (j q) z) hDb
    (fun qx:O×MY=>direct (qx.1.val,qx.2))
    (hdirect.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (fun q x=>hdirectphys q.val x) hdirectbase
  obtain ⟨B,hBsub,hBo,hpB⟩ := mem_nhds_iff.mp he
  refine ⟨Subtype.val '' B,hO.isOpenEmbedding_subtypeVal.isOpenMap _ hBo,
    ⟨⟨p₀,hpO⟩,hpB,rfl⟩,?_⟩
  rintro q ⟨qO,hqB,rfl⟩ K hK _ ⟨x,hx,rfl⟩
  have hi := hdeep (j qO) K hK ⟨original bY (4*r) x,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨D (qO,original bY (4*r) x),hi,?_⟩
  exact (hBsub hqB x).symm

end ExtendibilityPaper.Geometry.HostReadoutNearby

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.HostReadoutNearby.exists_open_original_selected_readout_containment do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in nearby readout containment"

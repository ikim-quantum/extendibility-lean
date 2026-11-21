import ExtendibilityPaper.SectionNine.BridgeReferenceInteriorPlacements
import ExtendibilityPaper.SectionNine.BridgeReferenceQuotient
import ExtendibilityPaper.Geometry.SmoothDiskCoordinates

/-! Removing smooth disks in the ends of the reference attachment removes
two disjoint smooth disks strictly inside the physical round ball. The
placement carries their open interiors and their labeled boundaries
exactly to the corresponding physical sets. -/
noncomputable section
open Set Function Metric Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ThreeDiskReference
variable {m : ℕ}
local notation "V" => Ambient (m+1)

theorem refEndPack_smooth_regular (i : Bool) {x : V} (hx : x∈ball (0:V) 1) :
    ContDiffAt ℝ ∞ (refEndPack m i) x ∧ RegularAt (refEndPack m i) x := by
  cases i
  · exact packEnd0_smooth_regular norm_refPole hx
  · exact packEnd1_smooth_regular norm_refPole hx

theorem refEndPack_mem_open (i : Bool) {x : V} (hx : x∈ball (0:V) 1) :
    refEndPack m i x ∈ ball (0:V) 1 := by
  let g := refEndPack m i
  have cs := refEndPack_smooth_regular i hx
  let L := ((fderiv ℝ g x).toLinearMap.linearEquivOfInjective cs.2.injective_fderiv rfl).toContinuousLinearEquiv
  have deriv : HasFDerivAt g L.toContinuousLinearMap x := cs.2.differentiableAt.hasFDerivAt
  let e := cs.1.toOpenPartialHomeomorph g deriv (by simp)
  have he : x∈e.source := cs.1.mem_toOpenPartialHomeomorph_source deriv (by simp)
  have op := e.isOpen_image_of_subset_source (e.open_source.inter (isOpen_ball (x := (0:V)) (ε := 1)))
    (inter_subset_left (s:=e.source) (t:=ball 0 1))
  have sub : e '' (e.source ∩ ball 0 1) ⊆ closedBall (0:V) 1 := by
    rintro _ ⟨v,hv,rfl⟩
    exact refEndPack_mem i (ball_subset_closedBall hv.2)
  have h := interior_maximal sub op (mem_image_of_mem e (show x∈e.source ∩ ball 0 1 from ⟨he,hx⟩))
  rwa [interior_closedBall _ one_ne_zero] at h

def placedHole (i : Bool) (D : SmoothDiskEmbedding (m+1)) (inside : D.image ⊆ ball 0 1) :
    SmoothDiskEmbedding (m+1) where
  map := ⟨refEndPack m i ∘ D.map,fun x =>
    ((refEndPack_smooth_regular i (inside ⟨x,rfl⟩)).1.contMDiffAt).comp x D.map.contMDiff.contMDiffAt⟩
  injective := fun x y h => D.injective (refEndPack_injOn i
    (ball_subset_closedBall (inside ⟨x,rfl⟩)) (ball_subset_closedBall (inside ⟨y,rfl⟩)) h)
  differential_injective x := by
    change Injective (mfderiv (𝓡∂ (m+1)) (𝓡 (m+1)) (refEndPack m i ∘ D.map) x)
    have cs := refEndPack_smooth_regular i (inside ⟨x,rfl⟩)
    rw [mfderiv_comp x (cs.1.contMDiffAt.mdifferentiableAt (by simp))
      (D.map.contMDiff.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    exact cs.2.injective_fderiv.comp (D.differential_injective x)

theorem placedHole_image (i : Bool) (D : SmoothDiskEmbedding (m+1)) (h : D.image⊆ball 0 1) :
    (placedHole i D h).image = refEndPack m i '' D.image :=
  range_comp _ D.map

theorem placedHole_frontier (i : Bool) (D : SmoothDiskEmbedding (m+1)) (h : D.image⊆ball 0 1) :
    frontier (placedHole i D h).image = refEndPack m i '' frontier D.image := by
  rw [←SmoothDiskEmbedding.boundaryMap_range_eq_frontier,←D.boundaryMap_range_eq_frontier]
  exact range_comp _ D.boundaryMap

theorem placedHole_interior (i : Bool) (D : SmoothDiskEmbedding (m+1)) (h : D.image⊆ball 0 1) :
    interior (placedHole i D h).image = refEndPack m i '' interior D.image := by
  rw [←self_sdiff_frontier (placedHole i D h).image,placedHole_frontier,placedHole_image,
    ←self_sdiff_frontier D.image]
  exact (((refEndPack_injOn i).mono (h.trans ball_subset_closedBall)).image_sdiff_subset
    D.isClosed_image.frontier_subset).symm

theorem placedHole_inside (i : Bool) (D : SmoothDiskEmbedding (m+1)) (h : D.image⊆ball 0 1) :
    (placedHole i D h).image ⊆ ball 0 1 := by
  rw [placedHole_image]
  rintro _ ⟨v,hv,rfl⟩
  exact refEndPack_mem_open i (h hv)

theorem placedHoles_disjoint (D : Bool → SmoothDiskEmbedding (m+1)) (h : ∀ i, (D i).image⊆ball 0 1) :
    Disjoint (placedHole false (D false) (h false)).image (placedHole true (D true) (h true)).image := by
  rw [placedHole_image,placedHole_image]
  apply disjoint_left.mpr
  rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,eq⟩
  exact packEnd0_ne_packEnd1 norm_refPole (ball_subset_closedBall (h false hv))
    (ball_subset_closedBall (h true hw)) eq.symm

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.placedHole,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.placedHole_interior,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.placedHoles_disjoint] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

import ExtendibilityPaper.Geometry.SmoothDiskSignedDistanceRegularity

/-!
# Smoothness of the actual boundary-source nearest foot

The source foot is taken from the proved unique normal coordinates. Local
stereographic normal charts show that it is smooth into the actual sphere
source, not just that its physical image is smooth. The arbitrary value
outside the tube plays no role in any regularity conclusion.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

/-- The actual nearest boundary source point on the normal tube. -/
def normalSourceFoot (z : Ambient d) : Boundary d := by
  classical
  exact if hz : z ∈ thickening R (range F.boundaryMap) then
    (F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨z,hz⟩).val.1
  else boundaryBasepoint d

theorem normalSourceFoot_eq_coordinate {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    F.normalSourceFoot normal hTube z =
      (F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨z,hz⟩).val.1 := by
  simp only [normalSourceFoot,dite_eq_left hz]

/-- The foot is the first component of the actual normal-tube homeomorphism. -/
theorem normalSourceFoot_eq_homeomorph (hR : 0 < R)
    (z : thickening R (range F.boundaryMap)) :
    F.normalSourceFoot normal hTube z.val =
      ((F.toImmersedRegion.normalTubeHomeomorph normal hTube hR).symm z).val.1 :=
  F.normalSourceFoot_eq_coordinate normal hTube z.property

@[simp] theorem normalSourceFoot_normalTube (x : Boundary d) (t : ℝ) (ht : |t| < R) :
    F.normalSourceFoot normal hTube (WorkingCollar.normalTube F.toImmersedRegion normal (x,t)) = x := by
  have hz : WorkingCollar.normalTube F.toImmersedRegion normal (x,t) ∈
      thickening R (range F.boundaryMap) :=
    mem_thickening_iff.mpr ⟨F.boundaryMap x,⟨x,rfl⟩,
      (F.toImmersedRegion.normalTube_dist normal x t).trans_lt ht⟩
  rw [F.normalSourceFoot_eq_coordinate normal hTube hz]
  have he := hTube (F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨_,hz⟩).property
    ⟨trivial,abs_lt.mp ht⟩
    (F.toImmersedRegion.normalTubeCoordinates_right normal hTube ⟨_,hz⟩)
  exact congrArg (fun p : Boundary d × ℝ => p.1) he

/-- The actual source foot has exactly the canonical metric nearest-point image. -/
theorem boundaryMap_normalSourceFoot_eq_nearest {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    F.boundaryMap (F.normalSourceFoot normal hTube z) =
      (NearestPoint.map F.isCompact_boundary R ⟨z,hz⟩).val := by
  rw [F.normalSourceFoot_eq_coordinate normal hTube hz]
  exact F.toImmersedRegion.normalTubeCoordinates_nearest normal hTube ⟨z,hz⟩

/-- Foot and signed height reconstruct every point of the full physical tube. -/
theorem normalSourceFoot_signedHeight_reconstruct {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    WorkingCollar.normalTube F.toImmersedRegion normal
      (F.normalSourceFoot normal hTube z,F.signedNormalHeight normal hTube z) = z := by
  rw [F.normalSourceFoot_eq_coordinate normal hTube hz,
    F.signedNormalHeight_eq_coordinate normal hTube hz]
  exact F.toImmersedRegion.normalTubeCoordinates_right normal hTube ⟨z,hz⟩

/-- Local equality with an actual sphere-valued inverse chart. -/
theorem normalSourceFoot_eq_chart (hc : F.toImmersedRegion.CurvatureBound normal R)
    (n : Ambient d) (hn : ‖n‖ = 1) {z : Ambient d}
    (hz : z ∈ (F.stereographicNormalChart normal n hn hc hTube).target) :
    F.normalSourceFoot normal hTube z = inverseStereoSphere n hn
      ((F.stereographicNormalChart normal n hn hc hTube).symm z).1 := by
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hp := e.map_target hz
  have he : e (e.symm z) = z := e.right_inv hz
  calc
    F.normalSourceFoot normal hTube z = F.normalSourceFoot normal hTube (e (e.symm z)) :=
      congrArg (F.normalSourceFoot normal hTube) he.symm
    _ = inverseStereoSphere n hn (e.symm z).1 :=
      F.normalSourceFoot_normalTube normal hTube _ _ (abs_lt.mpr hp.2)

/-- Smoothness into the actual boundary manifold throughout the entire tube. -/
theorem contMDiffAt_normalSourceFoot (hc : F.toImmersedRegion.CurvatureBound normal R)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    ContMDiffAt (𝓡 d) (𝓡 (d-1)) ∞ (F.normalSourceFoot normal hTube) z := by
  obtain ⟨n,hn,hzt⟩ := F.exists_signedNormal_chart normal hTube hc hz
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hC : ContDiffAt ℝ ∞ e.symm z :=
    (F.contDiffOn_stereographicNormalChart_symm normal n hn hc hTube z hzt).contDiffAt
      (e.open_target.mem_nhds hzt)
  have hlocal := (contMDiff_inverseStereoSphere n hn).contMDiffAt.comp z hC.fst.contMDiffAt
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hzt] with y hy
  exact F.normalSourceFoot_eq_chart normal hTube hc n hn hy

theorem contMDiffOn_normalSourceFoot (hc : F.toImmersedRegion.CurvatureBound normal R) :
    ContMDiffOn (𝓡 d) (𝓡 (d-1)) ∞ (F.normalSourceFoot normal hTube)
      (thickening R (range F.boundaryMap)) :=
  fun _ hz => (F.contMDiffAt_normalSourceFoot normal hTube hc hz).contMDiffWithinAt

/-- In particular, the physical metric nearest-point map is genuinely smooth. -/
theorem contDiffOn_boundaryMap_normalSourceFoot (hc : F.toImmersedRegion.CurvatureBound normal R) :
    ContDiffOn ℝ ∞ (F.boundaryMap ∘ F.normalSourceFoot normal hTube)
      (thickening R (range F.boundaryMap)) := by
  intro z hz
  exact ((F.boundaryMap.contMDiff.contMDiffAt.comp z
    (F.contMDiffAt_normalSourceFoot normal hTube hc hz)).contDiffAt).contDiffWithinAt

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalSourceFoot,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalSourceFoot_eq_coordinate,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalSourceFoot_eq_homeomorph,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalSourceFoot_normalTube,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.boundaryMap_normalSourceFoot_eq_nearest,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalSourceFoot_signedHeight_reconstruct,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalSourceFoot_eq_chart,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiffAt_normalSourceFoot,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiffOn_normalSourceFoot,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_boundaryMap_normalSourceFoot] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

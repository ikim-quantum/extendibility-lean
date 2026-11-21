import ExtendibilityPaper.Geometry.HalfLipschitzPair

/-!
# The embedded sphere of a half-Lipschitz pair

Continuity follows from the actual normalized deviation bounds on the closed
disks. Rim agreement then glues the two maps continuously on the compact unit
sphere, where the assumed injectivity gives a topological embedding.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair
variable {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R)

private theorem continuousOn_of_nearflat
    (f : Ambient n → Ambient (n+1))
    (hf : LipschitzOnWith (1/2) (normalizedSheetDeviation p.scale f p.horizontal)
      (closedBall (0:Ambient n) 1)) :
    ContinuousOn f (closedBall (0:Ambient n) 1) := by
  have hh : ContinuousOn (fun x : Ambient n => p.horizontal x) (closedBall 0 1) :=
    p.horizontal.continuous.continuousOn
  have hd : ContinuousOn (normalizedSheetDeviation p.scale f p.horizontal)
      (closedBall (0:Ambient n) 1) := hf.continuousOn
  have hc : ContinuousOn
      (fun x => p.scale • (p.horizontal x + normalizedSheetDeviation p.scale f p.horizontal x))
      (closedBall (0:Ambient n) 1) := by
    exact (hh.add hd).const_smul p.scale
  apply hc.congr
  intro x _
  simp [normalizedSheetDeviation,smul_smul,p.scale_pos.ne']

theorem continuousOn_lower : ContinuousOn p.lower (closedBall (0:Ambient n) 1) :=
  p.continuousOn_of_nearflat p.lower p.lower_nearflat

theorem continuousOn_upper : ContinuousOn p.upper (closedBall (0:Ambient n) 1) :=
  p.continuousOn_of_nearflat p.upper p.upper_nearflat

/-- The literal glued map from the unit sphere, including its equator. -/
def sphereMap : UnitSphere (Ambient n) → Ambient (n+1) :=
  gluedDiskSphereMap p.lower p.upper

theorem continuous_sphereMap : Continuous p.sphereMap :=
  continuous_gluedDiskSphereMap p.lower p.upper p.continuousOn_lower p.continuousOn_upper
    (fun _ hx => p.rim (mem_sphere_zero_iff_norm.mpr hx))

theorem isClosedEmbedding_sphereMap : Topology.IsClosedEmbedding p.sphereMap := by
  let : CompactSpace (UnitSphere (Ambient n)) :=
    isCompact_iff_compactSpace.mp (isCompact_unitSphere (E:=Ambient n))
  exact p.continuous_sphereMap.isClosedEmbedding p.sphere_injective

theorem isEmbedding_sphereMap : Topology.IsEmbedding p.sphereMap :=
  p.isClosedEmbedding_sphereMap.isEmbedding

/-- The sphere image is precisely the union of the two original closed sheets. -/
theorem range_sphereMap : range p.sphereMap=p.boundary := by
  apply Subset.antisymm
  · rintro z ⟨v,rfl⟩
    have hv : v.val.fst∈closedBall (0:Ambient n) 1 :=
      mem_closedBall_zero_iff.mpr (sphere_fst_norm_le v)
    change (if v.val.snd≤0 then p.lower v.val.fst else p.upper v.val.fst)∈
      p.lowerSheet ∪ p.upperSheet
    split
    · exact Or.inl ⟨v.val.fst,hv,rfl⟩
    · exact Or.inr ⟨v.val.fst,hv,rfl⟩
  · rintro z (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact ⟨lowerSpherePoint x (mem_closedBall_zero_iff.mp hx),
        gluedDiskSphereMap_lowerSpherePoint p.lower p.upper x _⟩
    · exact ⟨upperSpherePoint x (mem_closedBall_zero_iff.mp hx),
        gluedDiskSphereMap_upperSpherePoint p.lower p.upper
          (fun _ hx => p.rim (mem_sphere_zero_iff_norm.mpr hx)) x _⟩

theorem isCompact_lowerSheet : IsCompact p.lowerSheet :=
  (isCompact_closedBall (0:Ambient n) 1).image_of_continuousOn p.continuousOn_lower

theorem isCompact_upperSheet : IsCompact p.upperSheet :=
  (isCompact_closedBall (0:Ambient n) 1).image_of_continuousOn p.continuousOn_upper

theorem isCompact_boundary : IsCompact p.boundary :=
  p.isCompact_lowerSheet.union p.isCompact_upperSheet

end ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.continuousOn_lower,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.continuousOn_upper,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.sphereMap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.continuous_sphereMap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.isClosedEmbedding_sphereMap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.isEmbedding_sphereMap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.range_sphereMap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.isCompact_lowerSheet,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.isCompact_upperSheet,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.isCompact_boundary] do
    unless (←getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

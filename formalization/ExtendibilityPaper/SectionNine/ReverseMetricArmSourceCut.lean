import ExtendibilityPaper.SectionNine.ReverseArmSourceCutSource
import ExtendibilityPaper.SectionNine.ReverseArmHeightWallMetric
import ExtendibilityPaper.SectionNine.BridgeMarkedDiskAmbient

/-! The cut of the doubled source for holes bounded by metric cap tubes.
The lower bound on the hole extends strictly past the marked hemisphere.
This supplies the exterior germ used to enlarge each hole for the cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold InnerProductSpace ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.Geometry RoundBall MicroRecipe ReverseParallelCore ReverseCompletedArm
  ReverseArmHeightWall ReverseActualArmSource

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
  (ν : F.toImmersedRegion.UnitNormal) {R : ℝ}
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))
  (curv : F.toImmersedRegion.CurvatureBound ν R)
variable (n : Ambient d) (hn : ‖n‖ = 1) {a c₁ c₂ : ℝ}

include hn in
/-- An admissible metric hole is precisely the exterior of the core near
a cap extending past the equator. No coordinate estimates of the
stereographic cap are needed. -/
theorem capExterior_of_metricSandwich (hR : 0 < R) (ha : 0 < a) (haR : a ≤ R/4)
    (hc₁ : a < c₁) (G : SmoothDiskEmbedding d) (sand : MetricSandwich F n a c₁ c₂ G.image)
    (Ψ : Ambient d ≃ₘ[ℝ] Ambient d) (ballEq : Ψ '' closedBall 0 1 = F.image)
    (sphereEq : Ψ '' sphere 0 1 = range F.boundaryMap)
    (capEq : Ψ '' {u | ‖u‖ = 1 ∧ 0 ≤ ⟪n,u⟫_ℝ} = nearPatch F n)
    (absA : |-a| ≤ R/4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ CapExterior G
      (Ψ.trans (F.smoothOutwardDiffeomorph ν hR tube (-a) absA curv)) n ε := by
  let Θ := Ψ.trans (F.smoothOutwardDiffeomorph ν hR tube (-a) absA curv)
  let J := F.smoothInnerDisk ν hR tube ha haR curv
  have core : Θ '' closedBall 0 1 = J.image :=
    core_chart_image F ν tube curv hR ha haR absA Ψ ballEq
  have core' : Θ '' closedBall 0 1 = F.innerCore a :=
    core.trans (F.smoothInnerDisk_image ν hR tube ha haR curv)
  let U := interior F.image ∩ {x | infDist x (nearPatch F n) < c₁}
  have openU : IsOpen U := isOpen_interior.inter (isOpen_lt (continuous_infDist_pt _) continuous_const)
  have cover : ∀ u, ‖u‖ = 1 → 0 ≤ ⟪n,u⟫_ℝ → u ∈ Θ ⁻¹' U := by
    intro u hu hcap
    have raw : Ψ u ∈ nearPatch F n := capEq ▸ ⟨u,⟨hu,hcap⟩,rfl⟩
    obtain ⟨p,hp⟩ : Ψ u ∈ range F.boundaryMap :=
      sphereEq ▸ ⟨u,mem_sphere_zero_iff_norm.mpr hu,rfl⟩
    have image : Θ u = F.boundaryMap p - a • (F.outwardNormal ν hR tube).map p := by
      change F.smoothOutwardMotion ν hR tube (-a) absA (Ψ u) = _
      rw [← hp]
      exact F.smoothInnerDisk_boundaryMap ν hR tube ha haR curv p
    have capDist : dist (Θ u) (Ψ u) = a := by
      rw [image,← hp,dist_eq_norm]
      rw [show F.boundaryMap p - a • (F.outwardNormal ν hR tube).map p - F.boundaryMap p =
        -(a • (F.outwardNormal ν hR tube).map p) by abel]
      rw [norm_neg,norm_smul,(F.outwardNormal ν hR tube).norm_one,Real.norm_of_nonneg ha.le,mul_one]
    have deep : Θ u ∈ F.innerCore a :=
      core' ▸ ⟨u,mem_closedBall_zero_iff.mpr hu.le,rfl⟩
    rw [F.innerCore_eq_interior_sdiff ha] at deep
    exact ⟨deep.1,(infDist_le_dist_of_mem raw).trans_lt (capDist ▸ hc₁)⟩
  obtain ⟨ε,pos,small,hem⟩ := exists_cap_depth n (openU.preimage Θ.continuous) cover
  refine ⟨ε,pos,small,disjoint_ball_of_core G J Θ core ?_,U,openU,hem,?_⟩
  · rw [show J.image = F.innerCore a from F.smoothInnerDisk_image ν hR tube ha haR curv,
      F.innerCore_eq_interior_sdiff ha]
    apply disjoint_left.mpr
    intro x deep inHole
    exact deep.2 (interior_metric_subset_collar F n hn ν tube ha (by linarith) sand inHole)
  · rintro x ⟨⟨inside,near⟩,outside⟩
    rw [core',F.innerCore_eq_interior_sdiff ha] at outside
    have shell : x ∈ thickening a (range F.boundaryMap) := by
      by_contra far
      exact outside ⟨inside,far⟩
    change infDist x (nearPatch F n) < c₁ at near
    exact sand.inner ⟨thickening_subset_cthickening a _ shell,near.le⟩


open ReverseCompletedArmTameness
variable (i : Fin d)
local notation "e" => (EuclideanSpace.single i (1:ℝ) : Ambient d)

include tube curv in
/-- The cut on the actual doubled material for two holes satisfying the
metric wall estimates. The completed arms may use any parametrization
of the core. Both cuts use the same positive depth and rounding width. -/
theorem exists_metric_arm_sourceCut (hR : 0 < R) (ha : 0 < a) (haR : a ≤ R/4)
    {δ : ℝ} (hδ : 0 < δ) (hc₁ : a < c₁)
    {J Gu Gl : SmoothDiskEmbedding d} {q : Configuration (Ambient d)}
    (CA : CompletedArms F i a δ J q Gu Gl)
    (Su : MetricSandwich F e a c₁ c₂ Gu.image)
    (Sl : MetricSandwich F (-e) a c₁ c₂ Gl.image)
    {center : Ambient d} {L : ℝ} (hL : 0 < L) (big : closure q.support ⊆ ball center L) :
    ∃ (Θ : Ambient d ≃ₘ[ℝ] Ambient d) (c : ℝ) (I : Bool → SmoothDiskEmbedding d),
      0 < c ∧ c ≤ 1/16 ∧
      (∀ k, ∃ Ξ : Ambient d ≃ₘ[ℝ] Ambient d, I k = (cond k Gl Gu).postcompose Ξ) ∧
      SourceCut (armPair F i CA ha hδ CA.occupied.image hL big) (fun k => cond k Gl Gu) I Θ
        (fun k => cond k (cutBall (-e) (norm_neg_pole i) c c) (cutBall e (norm_pole i) c c)) ∧
      ∀ k, ∃ col, FaceCollar (I k) Θ
        (cond k (cutBall (-e) (norm_neg_pole i) c c) (cutBall e (norm_pole i) c c)) col := by
  obtain ⟨Ψ,ballEq,sphereEq,upper,lower⟩ := BridgeMarkedDiskAmbient.exists_marked_chart F i
  have hab : |-a| ≤ R/4 := by rwa [abs_neg,abs_of_pos ha]
  let Θ := Ψ.trans (F.smoothOutwardDiffeomorph ν hR tube (-a) hab curv)
  have core : Θ '' closedBall 0 1 = q.C := by
    rw [CA.core,F.configuration_C_eq_innerCore i ha,← F.smoothInnerDisk_image ν hR tube ha haR curv]
    exact core_chart_image F ν tube curv hR ha haR hab Ψ ballEq
  rw [← nearPatch_pole F i] at upper
  rw [← nearPatch_neg_pole F i] at lower
  obtain ⟨εu,posU,boundU,Xu⟩ := capExterior_of_metricSandwich F ν tube curv e (norm_pole i)
    hR ha haR hc₁ Gu Su Ψ ballEq sphereEq upper hab
  obtain ⟨εl,posL,_,Xl⟩ := capExterior_of_metricSandwich F ν tube curv (-e) (norm_neg_pole i)
    hR ha haR hc₁ Gl Sl Ψ ballEq sphereEq lower hab
  let ε := min εu εl
  have pos : 0 < ε := lt_min posU posL
  have bound : ε ≤ 1/2 := (min_le_left _ _).trans boundU
  let c := ε/8
  have cpos : 0 < c := by dsimp [c]; positivity
  have widths : c+c ≤ ε/4 := by dsimp [c]; linarith
  obtain ⟨Iu,Ξu,eu,Hu⟩ := exists_enlarged_hole Gu Θ e (norm_pole i) bound cpos cpos widths
    (Xu.mono (min_le_left _ _))
  obtain ⟨Il,Ξl,el,Hl⟩ := exists_enlarged_hole Gl Θ (-e) (norm_neg_pole i) bound cpos cpos widths
    (Xl.mono (min_le_right _ _))
  refine ⟨Θ,c,fun k => cond k Il Iu,cpos,by dsimp [c]; linarith,?_,?_,?_⟩
  · intro k
    cases k
    · exact ⟨Ξu,eu⟩
    · exact ⟨Ξl,el⟩
  · refine ⟨?_,core,fun _ hx => big (subset_closure (core_subset_support q hx)),?_,?_,?_,?_⟩
    · intro k
      cases k
      · exact (armPair_sheet_false F i CA ha hδ CA.occupied.image hL big).1
      · exact (armPair_sheet_true F i CA ha hδ CA.occupied.image hL big).1
    · intro k
      cases k
      · exact CA.upper_hole.trans big
      · exact CA.lower_hole.trans big
    · intro k
      cases k
      · exact Hu
      · exact Hl
    · intro k
      cases k <;> exact cutBall_subset_closedBall _ _ c c
    · exact cutBall_disjoint i cpos (by dsimp [c]; linarith) cpos
  · intro k
    cases k
    · exact exists_face_collar Gu Iu Θ e (norm_pole i) bound cpos cpos widths
        (Xu.mono (min_le_left _ _)) Hu
    · exact exists_face_collar Gl Il Θ (-e) (norm_neg_pole i) bound cpos cpos widths
        (Xl.mono (min_le_right _ _)) Hl

end ExtendibilityPaper.SectionNine.ReverseArmSourceCut

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.capExterior_of_metricSandwich,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_metric_arm_sourceCut] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_metric_arm_sourceCut

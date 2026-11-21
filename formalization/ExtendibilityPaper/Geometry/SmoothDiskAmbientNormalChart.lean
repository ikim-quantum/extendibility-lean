import ExtendibilityPaper.Geometry.SmoothDiskAdaptiveSmoothRadial

/-! # The actual normal chart in ambient Euclidean source coordinates

The fixed linear normal frame converts the max-product chart into an open
chart with source and target in the same ambient inner-product space.
Height remains the literal signed normal coordinate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

def ambientNormalChart : OpenPartialHomeomorph (Ambient d) (Ambient d) :=
  (normalFrame n hn).symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (F.stereographicNormalChart normal n hn hc hTube)

@[simp] theorem ambientNormalChart_apply (x : Ambient d) :
    F.ambientNormalChart normal n hn hc hTube x=
      F.stereographicNormalMap normal n hn ((normalFrame n hn).symm x) := rfl

@[simp] theorem ambientNormalChart_symm_apply (z : Ambient d) :
    (F.ambientNormalChart normal n hn hc hTube).symm z=
      normalFrame n hn ((F.stereographicNormalChart normal n hn hc hTube).symm z) := rfl

@[simp] theorem ambientNormalChart_source :
    (F.ambientNormalChart normal n hn hc hTube).source=
      {x | |((normalFrame n hn).symm x).2|<R} := by
  ext x
  simp only [ambientNormalChart,OpenPartialHomeomorph.trans_source]
  change (x∈univ ∧ (normalFrame n hn).symm x∈univ ×ˢ Ioo (-R) R) ↔ _
  simp only [mem_univ,mem_prod,mem_Ioo,true_and,mem_ofPred_eq,abs_lt]

@[simp] theorem ambientNormalChart_target :
    (F.ambientNormalChart normal n hn hc hTube).target=
      (F.stereographicNormalChart normal n hn hc hTube).target := by
  ext z
  simp only [ambientNormalChart,OpenPartialHomeomorph.trans_target]
  change (z∈(F.stereographicNormalChart normal n hn hc hTube).target ∧
    (F.stereographicNormalChart normal n hn hc hTube).symm z∈univ) ↔ _
  simp only [mem_univ,and_true]

theorem contDiff_ambientNormalChart :
    ContDiff ℝ ∞ (F.ambientNormalChart normal n hn hc hTube) :=
  (F.contDiff_stereographicNormalMap normal n hn).comp (normalFrame n hn).symm.contDiff

theorem contDiffOn_ambientNormalChart_symm :
    ContDiffOn ℝ ∞ (F.ambientNormalChart normal n hn hc hTube).symm
      (F.ambientNormalChart normal n hn hc hTube).target := by
  rw [ambientNormalChart_target]
  exact (normalFrame n hn).contDiff.comp_contDiffOn
    (F.contDiffOn_stereographicNormalChart_symm normal n hn hc hTube)

@[simp] theorem ambientNormalChart_zero :
    F.ambientNormalChart normal n hn hc hTube 0=F.stereographicBoundaryParam n hn 0 := by
  simp only [ambientNormalChart_apply,map_zero,stereographicNormalMap,Prod.fst_zero,
    Prod.snd_zero,zero_smul,add_zero]

theorem zero_mem_ambientNormalChart_source (hR : 0<R) :
    (0:Ambient d)∈(F.ambientNormalChart normal n hn hc hTube).source := by
  simpa only [ambientNormalChart_source,mem_ofPred_eq,map_zero,Prod.snd_zero,abs_zero] using hR

/-- The derivative at the actual source origin is an equivalence, obtained
by composing the proved normal-coordinate derivative with the fixed frame. -/
theorem bijective_fderiv_ambientNormalChart_zero (hR : 0<R) :
    Function.Bijective (fderiv ℝ (F.ambientNormalChart normal n hn hc hTube) 0) := by
  let p := (normalFrame n hn).symm (0:Ambient d)
  have hp : |p.2|<R := by simpa only [p,map_zero,Prod.snd_zero,abs_zero] using hR
  let D := F.stereographicNormalDerivativeEquiv normal n hn hc p hp
  have hd : HasFDerivAt (F.ambientNormalChart normal n hn hc hTube)
      (D.toContinuousLinearMap.comp (normalFrame n hn).symm.toContinuousLinearMap) 0 := by
    change HasFDerivAt (F.stereographicNormalMap normal n hn ∘ (normalFrame n hn).symm) _ _
    exact (F.hasFDerivAt_stereographicNormalMap normal n hn hc p hp).comp 0
      (normalFrame n hn).symm.hasFDerivAt
  rw [hd.fderiv]
  change Function.Bijective (D ∘ (normalFrame n hn).symm)
  exact D.bijective.comp (normalFrame n hn).symm.bijective

/-- Actual tube injectivity identifies height with boundary distance;
the smaller patch can only be farther away. -/
theorem ambientNormalChart_height_le_patch_distance {x : Ambient d}
    (hx : x∈(F.ambientNormalChart normal n hn hc hTube).source) :
    |((normalFrame n hn).symm x).2|≤ infDist
      (F.ambientNormalChart normal n hn hc hTube x)
      (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) := by
  have hxt : |((normalFrame n hn).symm x).2|<R := by
    simpa only [ambientNormalChart_source,mem_ofPred_eq] using hx
  let p := (normalFrame n hn).symm x
  have hdist := F.toImmersedRegion.normalTube_infDist normal hTube
    (inverseStereoSphere n hn p.1) p.2 hxt
  have hsub : F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1 ⊆
      range F.toImmersedRegion.boundaryMap := by
    rintro z ⟨v,_,rfl⟩
    exact ⟨inverseStereoSphere n hn v,rfl⟩
  have hne : (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1).Nonempty :=
    ⟨F.stereographicBoundaryParam n hn 0,0,by simp,rfl⟩
  rw [ambientNormalChart_apply,stereographicNormalMap_eq_normalTube,← hdist]
  exact infDist_le_infDist_of_subset hsub hne

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientNormalChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientNormalChart_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientNormalChart_symm_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientNormalChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientNormalChart_target,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_ambientNormalChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_ambientNormalChart_symm,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientNormalChart_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.zero_mem_ambientNormalChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.bijective_fderiv_ambientNormalChart_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientNormalChart_height_le_patch_distance] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration: {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

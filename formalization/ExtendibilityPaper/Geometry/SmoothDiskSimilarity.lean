import ExtendibilityPaper.Geometry.SmoothDiskAmbientDiffeomorph
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches
import ExtendibilityPaper.Geometry.ReachSimilarity

/-! # Physical similarities of smooth disks

The physical map is literally `x ↦ c + s • L (F x)`. The same source sphere
and marked hemispheres are retained. The unit normal and its derivative are
transported explicitly, so the tame radius scales by the physical factor.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry
variable {d : ℕ}

/-- The actual ambient positive similarity, with its smooth inverse. -/
def ambientSimilarity (c : Ambient d) (s : ℝ) (hs : 0 < s)
    (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞ where
  toFun x := c + s • L x
  invFun y := L.symm (s⁻¹ • (y-c))
  left_inv x := by simp [hs.ne']
  right_inv y := by simp [hs.ne']
  contMDiff_toFun := by
    change ContMDiff (𝓡 d) (𝓡 d) ∞ (fun x => c + s • L x)
    exact ((contDiff_const : ContDiff ℝ ∞ (fun _ : Ambient d => c)).add
      ((contDiff_const : ContDiff ℝ ∞ (fun _ : Ambient d => s)).smul
        L.toContinuousLinearEquiv.contDiff)).contMDiff
  contMDiff_invFun := by
    change ContMDiff (𝓡 d) (𝓡 d) ∞ (fun y => L.symm (s⁻¹ • (y-c)))
    exact (L.symm.toContinuousLinearEquiv.contDiff.comp
      ((contDiff_const : ContDiff ℝ ∞ (fun _ : Ambient d => s⁻¹)).smul
        (contDiff_id.sub contDiff_const))).contMDiff

@[simp] theorem ambientSimilarity_apply (c : Ambient d) (s : ℝ) (hs : 0 < s)
    (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) (x : Ambient d) :
    ambientSimilarity c s hs L x = c + s • L x := rfl

namespace SmoothDiskEmbedding
variable [NeZero d]
variable (F : SmoothDiskEmbedding d) (c : Ambient d) (s : ℝ) (hs : 0 < s)
  (L : Ambient d ≃ₗᵢ[ℝ] Ambient d)

/-- A translated, scaled and rotated actual smooth disk. -/
def similarity : SmoothDiskEmbedding d := F.postcompose (ambientSimilarity c s hs L)

@[simp] theorem similarity_map (x : RoundBall.Source d) :
    (F.similarity c s hs L).map x = c + s • L (F.map x) := rfl
@[simp] theorem similarity_boundaryMap (x : RoundBall.Boundary d) :
    (F.similarity c s hs L).boundaryMap x = c + s • L (F.boundaryMap x) := rfl
@[simp] theorem similarity_image :
    (F.similarity c s hs L).image = (fun x => c + s • L x) '' F.image :=
  F.postcompose_image _
@[simp] theorem similarity_boundary_range :
    range (F.similarity c s hs L).boundaryMap =
      (fun x => c + s • L x) '' range F.boundaryMap :=
  Set.range_comp (fun x => c + s • L x) F.boundaryMap
@[simp] theorem similarity_lowerPatch (i : Fin d) :
    (F.similarity c s hs L).lowerPatch i = (fun x => c + s • L x) '' F.lowerPatch i :=
  F.postcompose_lowerPatch _ i
@[simp] theorem similarity_upperPatch (i : Fin d) :
    (F.similarity c s hs L).upperPatch i = (fun x => c + s • L x) '' F.upperPatch i :=
  F.postcompose_upperPatch _ i
@[simp] theorem similarity_equator (i : Fin d) :
    (F.similarity c s hs L).equator i = (fun x => c + s • L x) '' F.equator i :=
  F.postcompose_equator _ i

theorem similarity_boundaryDerivative (n : RoundBall.Boundary d) :
    (F.similarity c s hs L).toImmersedRegion.boundaryDerivative n =
      s • L.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (F.toImmersedRegion.boundaryDerivative n) := by
  change mfderiv (𝓡 (d-1)) (𝓡 d) (fun n => c + s • L (F.boundaryMap n)) n = _
  have hcomp : mfderiv (𝓡 (d-1)) (𝓡 d) (fun n => L (F.boundaryMap n)) n =
      L.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (F.toImmersedRegion.boundaryDerivative n) :=
    (mfderiv_comp n L.toContinuousLinearEquiv.mdifferentiableAt
    (F.boundaryMap.contMDiff.mdifferentiableAt (by simp))).trans
      (by rw [ContinuousLinearEquiv.mfderiv_eq]; rfl)
  exact (RoundBall.mfderiv_affine d
    (show MDifferentiableAt (𝓡 (d-1)) (𝓡 d) (fun n => L (F.boundaryMap n)) n from
      L.toContinuousLinearEquiv.mdifferentiableAt.comp n
        (F.boundaryMap.contMDiff.mdifferentiableAt (by simp))) c s).trans
    (congrArg (fun A => s • A) hcomp)

/-- Unit normals are rotated but not dilated. -/
def similarityNormal (normal : F.toImmersedRegion.UnitNormal) :
    (F.similarity c s hs L).toImmersedRegion.UnitNormal where
  map := ⟨fun n => L (normal.map n),
    L.toContinuousLinearEquiv.contDiff.contMDiff.comp normal.map.contMDiff⟩
  norm_one n := (L.norm_map _).trans (normal.norm_one n)
  orthogonal n v := by
    rw [F.similarity_boundaryDerivative c s hs L]
    change inner ℝ (s • L (F.toImmersedRegion.boundaryDerivative n v))
      (L (normal.map n)) = 0
    rw [real_inner_smul_left,L.inner_map_map,normal.orthogonal,mul_zero]

@[simp] theorem similarityNormal_map (normal : F.toImmersedRegion.UnitNormal)
    (n : RoundBall.Boundary d) :
    (F.similarityNormal c s hs L normal).map n = L (normal.map n) := rfl

theorem similarityNormal_derivative (normal : F.toImmersedRegion.UnitNormal)
    (n : RoundBall.Boundary d) :
    (F.similarityNormal c s hs L normal).derivative n =
      L.toContinuousLinearEquiv.toContinuousLinearMap.comp (normal.derivative n) := by
  exact (mfderiv_comp n L.toContinuousLinearEquiv.mdifferentiableAt
    (normal.map.contMDiff.mdifferentiableAt (by simp))).trans
      (by rw [ContinuousLinearEquiv.mfderiv_eq])

theorem similarity_curvatureBound {normal : F.toImmersedRegion.UnitNormal} {R : ℝ}
    (h : F.toImmersedRegion.CurvatureBound normal R) :
    (F.similarity c s hs L).toImmersedRegion.CurvatureBound
      (F.similarityNormal c s hs L normal) (s*R) := by
  intro n v
  rw [F.similarityNormal_derivative c s hs L,F.similarity_boundaryDerivative c s hs L]
  change s*R*‖L (normal.derivative n v)‖ ≤
    ‖s • L (F.toImmersedRegion.boundaryDerivative n v)‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,L.norm_map,L.norm_map,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n v) hs.le

theorem similarity_normalTube (normal : F.toImmersedRegion.UnitNormal)
    (n : RoundBall.Boundary d) (t : ℝ) :
    WorkingCollar.normalTube (F.similarity c s hs L).toImmersedRegion
        (F.similarityNormal c s hs L normal) (n,s*t) =
      c + s • L (WorkingCollar.normalTube F.toImmersedRegion normal (n,t)) := by
  change c + s • L (F.boundaryMap n) + (s*t) • L (normal.map n) =
    c + s • L (F.boundaryMap n + t • normal.map n)
  simp only [map_add,map_smul,smul_add,smul_smul,add_assoc]

/-- Both the curvature bound and the actual normal-tube injection scale. -/
theorem IsTameBoundary.similarity {R : ℝ} (h : F.IsTameBoundary R) :
    (F.similarity c s hs L).IsTameBoundary (s*R) := by
  obtain ⟨hR,normal,hcurv,htube⟩ := h
  refine ⟨mul_pos hs hR,F.similarityNormal c s hs L normal,
    F.similarity_curvatureBound c s hs L hcurv,?_⟩
  rintro ⟨n,t⟩ ⟨_,ht⟩ ⟨m,u⟩ ⟨_,hu⟩ heq
  have ht' : t/s ∈ Ioo (-R) R := by
    constructor
    · apply (lt_div_iff₀ hs).mpr
      nlinarith [ht.1]
    · exact (div_lt_iff₀ hs).mpr (by nlinarith [ht.2])
  have hu' : u/s ∈ Ioo (-R) R := by
    constructor
    · apply (lt_div_iff₀ hs).mpr
      nlinarith [hu.1]
    · exact (div_lt_iff₀ hs).mpr (by nlinarith [hu.2])
  have heq' : WorkingCollar.normalTube F.toImmersedRegion normal (n,t/s) =
      WorkingCollar.normalTube F.toImmersedRegion normal (m,u/s) := by
    apply (ambientSimilarity c s hs L).injective
    change c + s • L _ = c + s • L _
    rw [← F.similarity_normalTube c s hs L normal,
      ← F.similarity_normalTube c s hs L normal]
    simpa only [mul_div_cancel₀ _ hs.ne'] using heq
  have hpair := htube ⟨mem_univ _,ht'⟩ ⟨mem_univ _,hu'⟩ heq'
  refine Prod.ext (show n=m from congrArg Prod.fst hpair) ?_
  exact (div_left_inj' hs.ne').mp (congrArg Prod.snd hpair)

/-- The marked equator has the same exact physical scaling of reach. -/
theorem similarity_equator_hasReach (i : Fin d) {R : ℝ}
    (h : HasReach (F.equator i) R) :
    HasReach ((F.similarity c s hs L).equator i) (s*R) := by
  rw [F.similarity_equator c s hs L i]
  exact h.similarity hs c L

/-- Both geometric hypotheses for hemisphere recovery scale together. -/
theorem similarity_tame_and_equator_reach (i : Fin d) {R : ℝ}
    (ht : F.IsTameBoundary R) (he : HasReach (F.equator i) R) :
    (F.similarity c s hs L).IsTameBoundary (s*R) ∧
      HasReach ((F.similarity c s hs L).equator i) (s*R) :=
  ⟨IsTameBoundary.similarity F c s hs L ht,F.similarity_equator_hasReach c s hs L i he⟩

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ambientSimilarity,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_boundary_range,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_lowerPatch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_upperPatch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_equator,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarityNormal,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_boundaryDerivative,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarityNormal_derivative,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_curvatureBound,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_normalTube,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.IsTameBoundary.similarity,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_equator_hasReach,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.similarity_tame_and_equator_reach] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

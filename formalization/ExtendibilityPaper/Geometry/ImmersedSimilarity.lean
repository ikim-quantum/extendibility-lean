import ExtendibilityPaper.Geometry.SmoothDiskSimilarity

/-! # Actual positive ambient similarities of immersed regions

The source manifold and its specified smooth boundary are retained exactly.
The ambient diffeomorphism proves injectivity of the transformed differential;
unit normals are rotated, curvature radii are scaled, and normal tubes have
literal matching physical coordinates.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.ImmersedRegion
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable (f : ImmersedRegion d M N) (c : Ambient d) (s : ℝ) (hs : 0<s)
    (L : Ambient d ≃ₗᵢ[ℝ] Ambient d)

/-- Postcompose with the actual positive ambient similarity, leaving the
same boundary inclusion and all source occurrences unchanged. -/
def similarity : ImmersedRegion d M N where
  boundary := f.boundary
  map := ⟨ambientSimilarity c s hs L ∘ f.map,
    (ambientSimilarity c s hs L).contMDiff.comp f.map.contMDiff⟩
  differential_injective x := by
    change Function.Injective (mfderiv (𝓡∂ d) (𝓡 d)
      (ambientSimilarity c s hs L ∘ f.map) x)
    rw [mfderiv_comp x ((ambientSimilarity c s hs L).mdifferentiable (by simp) (f.map x))
      (f.map.contMDiff.mdifferentiable (by simp) x)]
    exact ((ambientSimilarity c s hs L).mfderivToContinuousLinearEquiv (by simp)
      (f.map x)).injective.comp (f.differential_injective x)

@[simp] theorem similarity_boundary : (f.similarity c s hs L).boundary=f.boundary := rfl

@[simp] theorem similarity_map (x : M) :
    (f.similarity c s hs L).map x=c+s • L (f.map x) := rfl

@[simp] theorem similarity_boundaryMap (n : N) :
    (f.similarity c s hs L).boundaryMap n=c+s • L (f.boundaryMap n) := rfl

/-- The full physical tangent map, including the source boundary points. -/
theorem similarity_mfderiv (x : M) :
    mfderiv (𝓡∂ d) (𝓡 d) (f.similarity c s hs L).map x =
      s • L.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (mfderiv (𝓡∂ d) (𝓡 d) f.map x) := by
  change mfderiv (𝓡∂ d) (𝓡 d) (fun x => c+s • L (f.map x)) x=_
  have hcomp : mfderiv (𝓡∂ d) (𝓡 d) (fun x => L (f.map x)) x =
      L.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (mfderiv (𝓡∂ d) (𝓡 d) f.map x) :=
    (mfderiv_comp x L.toContinuousLinearEquiv.mdifferentiableAt
      (f.map.contMDiff.mdifferentiableAt (by simp))).trans
        (by rw [ContinuousLinearEquiv.mfderiv_eq])
  exact (RoundBall.mfderiv_affine d
    (L.toContinuousLinearEquiv.mdifferentiableAt.comp x
      (f.map.contMDiff.mdifferentiableAt (by simp))) c s).trans
        (congrArg (fun A => s • A) hcomp)

theorem similarity_boundaryDerivative (n : N) :
    (f.similarity c s hs L).boundaryDerivative n =
      s • L.toContinuousLinearEquiv.toContinuousLinearMap.comp (f.boundaryDerivative n) := by
  change mfderiv (𝓡 (d-1)) (𝓡 d) (fun n => c+s • L (f.boundaryMap n)) n=_
  have hcomp : mfderiv (𝓡 (d-1)) (𝓡 d) (fun n => L (f.boundaryMap n)) n =
      L.toContinuousLinearEquiv.toContinuousLinearMap.comp (f.boundaryDerivative n) :=
    (mfderiv_comp n L.toContinuousLinearEquiv.mdifferentiableAt
      (f.boundaryMap.contMDiff.mdifferentiableAt (by simp))).trans
        (by rw [ContinuousLinearEquiv.mfderiv_eq])
  exact (RoundBall.mfderiv_affine d
    (L.toContinuousLinearEquiv.mdifferentiableAt.comp n
      (f.boundaryMap.contMDiff.mdifferentiableAt (by simp))) c s).trans
        (congrArg (fun A => s • A) hcomp)

/-- The same physical unit normal is rotated, with its norm unchanged. -/
def similarityNormal (normal : f.UnitNormal) : (f.similarity c s hs L).UnitNormal where
  map := ⟨fun n => L (normal.map n),
    L.toContinuousLinearEquiv.contDiff.contMDiff.comp normal.map.contMDiff⟩
  norm_one n := (L.norm_map _).trans (normal.norm_one n)
  orthogonal n v := by
    rw [f.similarity_boundaryDerivative c s hs L]
    change inner ℝ (s • L (f.boundaryDerivative n v)) (L (normal.map n))=0
    rw [real_inner_smul_left,L.inner_map_map,normal.orthogonal,mul_zero]

@[simp] theorem similarityNormal_map (normal : f.UnitNormal) (n : N) :
    (f.similarityNormal c s hs L normal).map n=L (normal.map n) := rfl

theorem similarityNormal_derivative (normal : f.UnitNormal) (n : N) :
    (f.similarityNormal c s hs L normal).derivative n =
      L.toContinuousLinearEquiv.toContinuousLinearMap.comp (normal.derivative n) := by
  exact (mfderiv_comp n L.toContinuousLinearEquiv.mdifferentiableAt
    (normal.map.contMDiff.mdifferentiableAt (by simp))).trans
      (by rw [ContinuousLinearEquiv.mfderiv_eq])

/-- The curvature radius scales by exactly the positive physical scale. -/
theorem similarity_curvatureBound {normal : f.UnitNormal} {R : ℝ}
    (h : f.CurvatureBound normal R) :
    (f.similarity c s hs L).CurvatureBound (f.similarityNormal c s hs L normal) (s*R) := by
  intro n v
  rw [f.similarityNormal_derivative c s hs L,f.similarity_boundaryDerivative c s hs L]
  change s*R*‖L (normal.derivative n v)‖≤‖s • L (f.boundaryDerivative n v)‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,L.norm_map,L.norm_map,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n v) hs.le

/-- The actual normal tube has the same labels, with its signed depth scaled. -/
theorem similarity_normalTube (normal : f.UnitNormal) (n : N) (t : ℝ) :
    WorkingCollar.normalTube (f.similarity c s hs L) (f.similarityNormal c s hs L normal) (n,s*t) =
      c+s • L (WorkingCollar.normalTube f normal (n,t)) := by
  change c+s • L (f.boundaryMap n)+(s*t) • L (normal.map n)=
    c+s • L (f.boundaryMap n+t • normal.map n)
  simp only [map_add,map_smul,smul_add,smul_smul,add_assoc]

/-- Two-sided normal-strip injectivity scales without identifying source
points that merely have the same physical image. -/
theorem similarity_normalTube_injOn {normal : f.UnitNormal} {R : ℝ}
    (h : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R)) :
    InjOn (WorkingCollar.normalTube (f.similarity c s hs L) (f.similarityNormal c s hs L normal))
      (univ ×ˢ Ioo (-(s*R)) (s*R)) := by
  rintro ⟨n,t⟩ ⟨_,ht⟩ ⟨m,u⟩ ⟨_,hu⟩ heq
  have ht' : t/s∈Ioo (-R) R := by
    constructor
    · apply (lt_div_iff₀ hs).mpr
      nlinarith [ht.1]
    · exact (div_lt_iff₀ hs).mpr (by nlinarith [ht.2])
  have hu' : u/s∈Ioo (-R) R := by
    constructor
    · apply (lt_div_iff₀ hs).mpr
      nlinarith [hu.1]
    · exact (div_lt_iff₀ hs).mpr (by nlinarith [hu.2])
  have heq' : WorkingCollar.normalTube f normal (n,t/s)=WorkingCollar.normalTube f normal (m,u/s) := by
    apply (ambientSimilarity c s hs L).injective
    change c+s • L _=c+s • L _
    rw [← f.similarity_normalTube c s hs L normal,← f.similarity_normalTube c s hs L normal]
    simpa only [mul_div_cancel₀ _ hs.ne'] using heq
  have hp := h ⟨mem_univ _,ht'⟩ ⟨mem_univ _,hu'⟩ heq'
  refine Prod.ext (show n=m from congrArg Prod.fst hp) ?_
  exact (div_left_inj' hs.ne').mp (congrArg Prod.snd hp)

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.similarity,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_map,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_mfderiv,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_boundaryDerivative,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarityNormal,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarityNormal_derivative,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_curvatureBound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_normalTube,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_normalTube_injOn] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

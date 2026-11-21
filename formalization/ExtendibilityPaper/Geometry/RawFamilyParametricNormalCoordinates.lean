import ExtendibilityPaper.Geometry.RawFamilyLocalNormalLiftSmooth
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Joint continuity of the genuine source-coordinate differential of a raw
smooth immersion family. The parameter may itself be a manifold with corners;
only the source variable is differentiated. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

section PartialDerivative
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative in a fixed Euclidean source variable varies smoothly
with manifold parameters, within any set with unique derivatives. -/
theorem contMDiffWithinAt_partialFDerivWithin
    {G : P × E → F} {S : Set E} {p : P} {x : E}
    (hG : ContMDiffWithinAt (IP.prod 𝓘(ℝ,E)) 𝓘(ℝ,F) ∞ G (univ ×ˢ S) (p,x))
    (hS : UniqueDiffOn ℝ S) (hx : x ∈ S) :
    ContMDiffWithinAt (IP.prod 𝓘(ℝ,E)) 𝓘(ℝ,E →L[ℝ] F) ∞
      (fun q : P × E => fderivWithin ℝ (fun y => G (q.1,y)) S q.2)
      (univ ×ˢ S) (p,x) := by
  let J := IP.prod 𝓘(ℝ,E)
  let H : (P × E) → E → F := fun q y => G (q.1,y)
  have hk : ContMDiff (J.prod 𝓘(ℝ,E)) (IP.prod 𝓘(ℝ,E)) ∞
      (fun z : (P × E) × E => (z.1.1,z.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have hmaps : MapsTo (fun z : (P × E) × E => (z.1.1,z.2))
      ((univ ×ˢ S) ×ˢ S) (univ ×ˢ S) := by
    intro q hq
    exact ⟨mem_univ _,hq.2⟩
  have hh : ContMDiffWithinAt (J.prod 𝓘(ℝ,E)) 𝓘(ℝ,F) ∞
      (Function.uncurry H) ((univ ×ˢ S) ×ˢ S) ((p,x),x) :=
    hG.comp ((p,x),x) hk.contMDiffAt.contMDiffWithinAt hmaps
  have hd := hh.mfderivWithin (g := fun q : P × E => q.2)
    (contMDiffWithinAt_snd (I := IP) (J := 𝓘(ℝ,E)))
    (show (p,x) ∈ univ ×ˢ S from ⟨mem_univ _,hx⟩)
    (fun q hq => hq.2) (show (∞ : WithTop ℕ∞)+1 ≤ ∞ by simp) hS.uniqueMDiffOn
  have he : (inTangentCoordinates 𝓘(ℝ,E) 𝓘(ℝ,F)
      (fun q : P × E => q.2) (fun q => H q q.2)
      (fun q => mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,F) (H q) S q.2) (p,x)) =
      (fun q : P × E => fderivWithin ℝ (H q) S q.2) := by
    funext q
    rw [inTangentCoordinates_eq _ _ _ (by exact mem_univ _) (by exact mem_univ _)]
    rw [tangentBundleCore_coordChange_model_space,tangentBundleCore_coordChange_model_space]
    simp only [ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id]
    exact mfderivWithin_eq_fderivWithin
  rw [he] at hd
  exact hd

end PartialDerivative

namespace ImmersedRegion.InnerNormalCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- The actual source-only derivative, on the fixed literal half-space. -/
def normalCoordinateFamilyDerivative (u : f.InnerNormalCollar normal R)
    (g : P → ImmersedRegion d M N) (n : N) (q : P × (Ambient (d-1) × Ambient 1)) :
    (Ambient (d-1) × Ambient 1) →L[ℝ] Ambient d :=
  fderivWithin ℝ (u.normalCoordinateMap (g q.1) n)
    {y | 0 ≤ depthCovector d (y-normalCoordinateBoundary n n)} q.2

omit [IsManifold (𝓡 (d-1)) ∞ N] [IsManifold IP ∞ P] in
/-- Joint smoothness of the actual reference coordinates, without extending
the parameter or source immersion across its boundary. -/
theorem normalCoordinateMap_contMDiffWithinAt_joint
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (g q.1).map q.2)) (p : P) (n : N) :
    ContMDiffWithinAt (IP.prod 𝓘(ℝ,Ambient (d-1) × Ambient 1)) (𝓡 d) ∞
      (fun q : P × (Ambient (d-1) × Ambient 1) => u.normalCoordinateMap (g q.1) n q.2)
      (univ ×ˢ {y | 0 ≤ depthCovector d (y-normalCoordinateBoundary n n)})
      (p,normalCoordinateBoundary n n) := by
  let I := (𝓡 (d-1)).prod (𝓡∂ 1)
  let z : N × EuclideanHalfSpace 1 := (n,0)
  let e := extChartAt I z
  let x := normalCoordinateBoundary (d := d) n n
  have he : ContMDiffWithinAt 𝓘(ℝ,Ambient (d-1) × Ambient 1) I ∞ e.symm (range I) x :=
    contMDiffWithinAt_extChartAt_symm_range_self z
  have hu : ContMDiffAt I (𝓡∂ d) ∞ u.chart (e.symm x) := by
    have hx : e.symm x = z := e.left_inv (mem_extChartAt_source z)
    rw [hx]
    exact (u.smooth z (u.boundary_mem_source hR n)).contMDiffAt
      (u.chart.open_source.mem_nhds (u.boundary_mem_source hR n))
  have hc : ContMDiffWithinAt 𝓘(ℝ,Ambient (d-1) × Ambient 1) (𝓡∂ d) ∞
      (fun y => u.chart (e.symm y)) (range I) x :=
    hu.comp_contMDiffWithinAt x he
  have hs : ContMDiffWithinAt (IP.prod 𝓘(ℝ,Ambient (d-1) × Ambient 1)) (𝓡∂ d) ∞
      (fun q : P × (Ambient (d-1) × Ambient 1) => u.chart (e.symm q.2))
      (univ ×ˢ range I) (p,x) :=
    ContMDiffWithinAt.comp (f := fun q : P × (Ambient (d-1) × Ambient 1) => q.2)
      (g := fun y => u.chart (e.symm y)) (p,x) hc contMDiffWithinAt_snd
      (fun q hq => hq.2)
  have hh := hF.contMDiffAt.comp_contMDiffWithinAt (p,x)
    (contMDiffWithinAt_fst.prodMk hs)
  rw [normalCoordinate_range n] at hh
  exact hh

omit [IsManifold (𝓡 (d-1)) ∞ N] in
/-- The actual source differential is jointly smooth within the half-space,
and therefore in particular jointly continuous there. -/
theorem normalCoordinateFamilyDerivative_contMDiffWithinAt
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (g q.1).map q.2)) (p : P) (n : N) :
    ContMDiffWithinAt (IP.prod 𝓘(ℝ,Ambient (d-1) × Ambient 1))
      𝓘(ℝ,(Ambient (d-1) × Ambient 1) →L[ℝ] Ambient d) ∞
      (u.normalCoordinateFamilyDerivative g n)
      (univ ×ˢ {y | 0 ≤ depthCovector d (y-normalCoordinateBoundary n n)})
      (p,normalCoordinateBoundary n n) := by
  apply contMDiffWithinAt_partialFDerivWithin
    (u.normalCoordinateMap_contMDiffWithinAt_joint hR g hF p n)
  · rw [← normalCoordinate_range n]
    exact ((𝓡 (d-1)).prod (𝓡∂ 1)).uniqueDiffOn
  · simp only [mem_ofPred_eq,sub_self,map_zero,le_refl]

omit [IsManifold (𝓡 (d-1)) ∞ N] in
theorem normalCoordinateFamilyDerivative_continuousWithinAt
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (g q.1).map q.2)) (p : P) (n : N) :
    ContinuousWithinAt (u.normalCoordinateFamilyDerivative g n)
      (univ ×ˢ {y | 0 ≤ depthCovector d (y-normalCoordinateBoundary n n)})
      (p,normalCoordinateBoundary n n) :=
  (u.normalCoordinateFamilyDerivative_contMDiffWithinAt hR g hF p n).continuousWithinAt

omit [IsManifold (𝓡 (d-1)) ∞ N] [TopologicalSpace P] in
/-- The central derivative is exactly the previously constructed physical
reference differential, with no additional tangent coordinate change. -/
theorem normalCoordinateFamilyDerivative_center
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N) (p : P) (n : N) :
    u.normalCoordinateFamilyDerivative g n (p,normalCoordinateBoundary n n) =
      (u.referenceDifferentialEquiv hR (g p) n).toContinuousLinearMap := by
  apply (u.normalCoordinateMap_hasFDerivWithinAt_halfSpace hR (g p) n).fderivWithin
  rw [← normalCoordinate_range n]
  exact ((𝓡 (d-1)).prod (𝓡∂ 1)).uniqueDiffOn _
    ((extChartAt_target_subset_range _) ((extChartAt _ (n,(0:EuclideanHalfSpace 1))).map_source
      (mem_extChartAt_source _)))

/-- On one common source neighborhood, for every parameter, the displayed
operator is the actual derivative of that parameter's immersion. -/
theorem normalCoordinateFamilyDerivative_eventually_hasFDerivWithinAt
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N) (p : P) (n : N) :
    ∀ᶠ q : P × (Ambient (d-1) × Ambient 1) in
      𝓝[univ ×ˢ {y | 0 ≤ depthCovector d (y-normalCoordinateBoundary n n)}]
        (p,normalCoordinateBoundary n n),
      HasFDerivWithinAt (u.normalCoordinateMap (g q.1) n)
        (u.normalCoordinateFamilyDerivative g n q)
        {y | 0 ≤ depthCovector d (y-normalCoordinateBoundary n n)} q.2 := by
  let S := {y | 0 ≤ depthCovector d (y-normalCoordinateBoundary (d := d) n n)}
  have ht : Tendsto Prod.snd (𝓝[univ ×ˢ S] (p,normalCoordinateBoundary n n))
      (𝓝[S] normalCoordinateBoundary n n) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun q hq => hq.2)
  have hn := ht.eventually (u.normalCoordinateSource_mem_nhdsWithin_halfSpace hR n)
  filter_upwards [hn] with q hq
  have hc := (u.normalCoordinateMap_contDiffOn (g q.1) n q.2 hq).differentiableWithinAt (by simp)
  have hne := u.normalCoordinateSource_mem_nhdsWithin_at n hq
  rw [normalCoordinate_range n] at hne
  exact (hc.mono_of_mem_nhdsWithin hne).hasFDerivWithinAt

end ImmersedRegion.InnerNormalCollar
end ExtendibilityPaper.Geometry


open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.contMDiffWithinAt_partialFDerivWithin,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_contMDiffWithinAt_joint,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateFamilyDerivative_contMDiffWithinAt,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateFamilyDerivative_continuousWithinAt,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateFamilyDerivative_center,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateFamilyDerivative_eventually_hasFDerivWithinAt] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

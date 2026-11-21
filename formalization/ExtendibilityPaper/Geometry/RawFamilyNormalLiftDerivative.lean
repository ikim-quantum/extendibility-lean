import ExtendibilityPaper.Geometry.RawFamilyNormalCollarAssembly

/-! The actual derivative of the lifted normal rays in the reference collar
coordinates, including its invertibility and strictly positive inward depth. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar
variable {d:ℕ} [NeZero d]
variable {M:Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N:Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {f:ImmersedRegion d M N} {normal:f.UnitNormal} {R:ℝ}

private def rayLinear (n:Ambient d) : Ambient 1→L[ℝ]Ambient d :=
  (ContinuousLinearMap.toSpanSingleton ℝ n).comp (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0)

private theorem ray_hasMFDerivAt (g:ImmersedRegion d M N) (ν:g.UnitNormal) (x:N) :
    HasMFDerivAt (𝓡∂ 1) (𝓡 d)
      (fun t:EuclideanHalfSpace 1 => g.boundaryMap x-t.val 0 • ν.map x)
      0 (-rayLinear (ν.map x)) := by
  have hh := (rayLinear (ν.map x)).hasFDerivAt.hasMFDerivAt.comp
    (0:EuclideanHalfSpace 1) (𝓡∂ 1).hasMFDerivAt
  have hs := (hasMFDerivAt_const (I:=𝓡∂ 1) (I':=𝓡 d) (g.boundaryMap x) 0).sub hh
  have he : ((0:Ambient 1→L[ℝ]Ambient d) - (rayLinear (ν.map x)).comp
      (ContinuousLinearMap.id ℝ (Ambient 1))) = -rayLinear (ν.map x) := by ext v; simp
  change HasMFDerivAt (𝓡∂ 1) (𝓡 d)
    (fun t:EuclideanHalfSpace 1 => g.boundaryMap x-t.val 0 • ν.map x) 0
    ((0:Ambient 1→L[ℝ]Ambient d) - (rayLinear (ν.map x)).comp
      (ContinuousLinearMap.id ℝ (Ambient 1))) at hs
  rw [he] at hs
  exact hs

/-- The lift written as an actual transition into the reference collar. -/
def normalLiftTransition (u:f.InnerNormalCollar normal R) (L:N×ℝ→M) :
    N×EuclideanHalfSpace 1→N×EuclideanHalfSpace 1 :=
  u.chart.symm ∘ normalLiftForward L

variable (u:f.InnerNormalCollar normal R) (hR:0<R)
  (g:ImmersedRegion d M N) (hb:f.boundary=g.boundary)
  {ε:ℝ} (hε:0<ε) (L:N×ℝ→M)
  (hL:ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡∂ d) ∞ L (univ ×ˢ Ico 0 ε))
  (hLt:MapsTo L (univ ×ˢ Ico 0 ε) u.chart.target)
  (hzero:∀n,L (n,0)=g.boundary.inclusion n)

include hzero hb hR in
theorem normalLiftTransition_boundary (n:N) : u.normalLiftTransition L (n,0)=(n,0) := by
  change u.chart.symm (L (n,0))=(n,0)
  rw [hzero,←hb,u.symm_boundary hR]

include hL hLt in
theorem normalLiftTransition_contMDiffOn :
    ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (u.normalLiftTransition L) (normalLiftSource ε) := by
  exact u.smooth_symm.comp (normalLiftForward_contMDiffOn hL)
    (fun p hp => hLt ⟨mem_univ _,collarParameter_nonneg p,hp⟩)

include hε hL hLt in
theorem normalLiftTransition_mdifferentiableAt (n:N) :
    MDifferentiableAt ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
      (u.normalLiftTransition L) (n,0) :=
  ((u.normalLiftTransition_contMDiffOn L hL hLt) _ hε).mdifferentiableWithinAt (by simp)
    |>.mdifferentiableAt ((normalLiftSource_isOpen ε).mem_nhds hε)

include hε hL hzero in
theorem normalLiftForward_physical_mfderiv (ν:g.UnitNormal)
    (hphys:∀n,∀t∈Ico 0 ε,g.map (L (n,t))=g.boundaryMap n-t • ν.map n)
    (n:N) (v:Ambient (d-1)×Ambient 1) :
    mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
      (g.map ∘ normalLiftForward L) (n,0) v =
        g.boundaryDerivative n v.1-v.2 0 • ν.map n := by
  have hF := ((normalLiftForward_contMDiffOn hL) (n,0) hε).mdifferentiableWithinAt (by simp)
    |>.mdifferentiableAt ((normalLiftSource_isOpen ε).mem_nhds hε)
  have hd := (g.map.contMDiff.mdifferentiableAt (by simp)).comp (n,0) hF
  rw [mfderiv_prod_eq_add_apply hd]
  have hb0 : (fun z:N => (g.map ∘ normalLiftForward L) (z,0))=g.boundaryMap := by
    funext z
    change g.map (L (z,0))=g.boundaryMap z
    rw [hzero]
    rfl
  rw [hb0]
  have he : (fun t:EuclideanHalfSpace 1 => (g.map ∘ normalLiftForward L) (n,t)) =ᶠ[𝓝 0]
      (fun t => g.boundaryMap n-t.val 0 • ν.map n) := by
    have hs : {t:EuclideanHalfSpace 1 | t.val 0<ε} ∈ 𝓝 0 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hε
    filter_upwards [hs] with t ht
    exact hphys n (t.val 0) ⟨t.property,ht⟩
  rw [he.mfderiv_eq,(ray_hasMFDerivAt g ν n).mfderiv]
  simp only [neg_apply,rayLinear,ContinuousLinearMap.comp_apply]
  exact (sub_eq_add_neg _ _).symm

include hR hb hε hL hLt hzero in
theorem normalLiftTransition_physical_derivative (ν:g.UnitNormal)
    (hphys:∀n,∀t∈Ico 0 ε,g.map (L (n,t))=g.boundaryMap n-t • ν.map n)
    (n:N) (v:Ambient (d-1)×Ambient 1) :
    u.referenceDifferentialEquiv hR g n
      (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
        (u.normalLiftTransition L) (n,0) v) =
      g.boundaryDerivative n v.1-v.2 0 • ν.map n := by
  have hT := u.normalLiftTransition_mdifferentiableAt hε L hL hLt n
  have hP : MDifferentiableAt ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun p => g.map (u.chart p)) (u.normalLiftTransition L (n,0)) := by
    rw [u.normalLiftTransition_boundary hR g hb L hzero n]
    exact (g.map.contMDiff.mdifferentiableAt (by simp)).comp _ (u.mdifferentiableAt_boundary hR n)
  have he : ((fun p => g.map (u.chart p)) ∘ u.normalLiftTransition L) =ᶠ[𝓝 (n,0)]
      (g.map ∘ normalLiftForward L) := by
    filter_upwards [(normalLiftSource_isOpen ε).mem_nhds (show (n,(0:EuclideanHalfSpace 1))∈normalLiftSource ε from hε)] with p hp
    change g.map (u.chart (u.chart.symm (normalLiftForward L p)))=g.map (normalLiftForward L p)
    dsimp only [normalLiftForward]
    rw [u.chart.right_inv (hLt (x:=(p.1,collarParameter p)) ⟨mem_univ _,collarParameter_nonneg p,hp⟩)]
  have hc := mfderiv_comp (n,0) hP hT
  have hv := congrArg (fun D:(Ambient (d-1)×Ambient 1)→L[ℝ]Ambient d => D v)
    (he.mfderiv_eq (I:=(𝓡 (d-1)).prod (𝓡∂ 1)) (I':=𝓡 d))
  rw [hc] at hv
  change mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) (fun p => g.map (u.chart p))
    (u.normalLiftTransition L (n,0)) _ = _ at hv
  rw [u.normalLiftTransition_boundary hR g hb L hzero n] at hv
  rw [←u.referenceDifferentialEquiv_apply hR g n] at hv
  exact hv.trans (normalLiftForward_physical_mfderiv g hε L hL hzero ν hphys n v)

include hR hb hε hL hLt hzero in
theorem normalLiftTransition_mfderiv_injective (ν:g.UnitNormal)
    (hphys:∀n,∀t∈Ico 0 ε,g.map (L (n,t))=g.boundaryMap n-t • ν.map n) (n:N) :
    Function.Injective (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
      (u.normalLiftTransition L) (n,0)) := by
  intro v w he
  have hD : mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
      (u.normalLiftTransition L) (n,0) (v-w)=0 := by rw [map_sub,he,sub_self]
  have hB := u.normalLiftTransition_physical_derivative hR g hb hε L hL hLt hzero ν hphys n (v-w)
  rw [hD,map_zero] at hB
  have hin := congrArg (fun z:Ambient d => inner ℝ z (ν.map n)) hB
  simp only [inner_zero_left,inner_sub_left,real_inner_smul_left,ν.orthogonal,
    inner_self_eq_norm_sq_to_K,ν.norm_one] at hin
  have hs : (v-w).2 0=0 := by simpa using hin
  have hsvec : (v-w).2=0 := by
    ext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    exact hs
  have hvw : g.boundaryDerivative n (v-w).1=0 := by
    simpa only [hs,zero_smul,sub_zero] using hB.symm
  have ht : (v-w).1=0 := g.boundaryDerivative_injective n (hvw.trans (map_zero _).symm)
  exact sub_eq_zero.mp (Prod.ext ht hsvec)

variable [IsManifold (𝓡 (d-1)) ∞ N]
include hR hb hε hL hLt hzero in
theorem normalLiftTransition_inward_derivative
    (hphys:∀n,∀t∈Ico 0 ε,g.map (L (n,t))=
      g.boundaryMap n-t • (u.inducedNormal hR g hb).map n) (n:N) :
    mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
      (u.normalLiftTransition L) (n,0) (inwardVector d)=
        (u.referenceDifferentialEquiv hR g n).symm (-u.inducedNormalValue hR g n) := by
  apply (u.referenceDifferentialEquiv hR g n).injective
  rw [u.normalLiftTransition_physical_derivative hR g hb hε L hL hLt hzero
    (u.inducedNormal hR g hb) hphys n,ContinuousLinearEquiv.apply_symm_apply]
  simp [inwardVector]

include hR hb hε hL hLt hzero in
theorem normalLiftTransition_inward_depth_pos
    (hphys:∀n,∀t∈Ico 0 ε,g.map (L (n,t))=
      g.boundaryMap n-t • (u.inducedNormal hR g hb).map n) (n:N) :
    0<depthCovector d (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
      (u.normalLiftTransition L) (n,0) (inwardVector d)) := by
  rw [u.normalLiftTransition_inward_derivative hR g hb hε L hL hLt hzero hphys n]
  exact u.inducedNormalValue_inverse_depth_pos hR g n

/-- The transition in the same preferred source and target boundary chart. -/
def normalLiftCoordinateTransition (u:f.InnerNormalCollar normal R) (L:N×ℝ→M) (n:N)
    (y:Ambient (d-1)×Ambient 1) : Ambient (d-1)×Ambient 1 :=
  let e := extChartAt ((𝓡 (d-1)).prod (𝓡∂ 1)) (n,(0:EuclideanHalfSpace 1))
  e (u.normalLiftTransition L (e.symm y))

omit [IsManifold (𝓡 (d-1)) ∞ N] in
include hR hb hε hL hLt hzero in
theorem normalLiftCoordinateTransition_hasFDerivWithinAt (n:N) :
    HasFDerivWithinAt (u.normalLiftCoordinateTransition L n)
      (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
        (u.normalLiftTransition L) (n,0))
      {y | 0≤depthCovector d (y-normalCoordinateBoundary n n)}
      (normalCoordinateBoundary n n) := by
  have hd := u.normalLiftTransition_mdifferentiableAt hε L hL hLt n
  have hh := hd.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
  rw [←hd.mfderiv_abuse] at hh
  rw [writtenInExtChartAt,u.normalLiftTransition_boundary hR g hb L hzero n] at hh
  rw [←normalCoordinate_range n]
  exact hh

omit [IsManifold (𝓡 (d-1)) ∞ N] in
include hR hb hε hL hLt hzero in
theorem normalLiftCoordinateTransition_contDiffWithinAt (n:N) :
    ContDiffWithinAt ℝ ∞ (u.normalLiftCoordinateTransition L n)
      {y | 0≤depthCovector d (y-normalCoordinateBoundary n n)}
      (normalCoordinateBoundary n n) := by
  have hT := ((u.normalLiftTransition_contMDiffOn L hL hLt) (n,0) hε).contMDiffAt
    ((normalLiftSource_isOpen ε).mem_nhds hε)
  have hh := (contMDiffWithinAt_iff.mp (hT.contMDiffWithinAt (s:=univ))).2
  rw [u.normalLiftTransition_boundary hR g hb L hzero n] at hh
  rw [←normalCoordinate_range n]
  unfold normalLiftCoordinateTransition
  simpa only [preimage_univ,univ_inter,normalCoordinateBoundary,Function.comp_def] using hh

omit [IsManifold (𝓡 (d-1)) ∞ N] in
include hR hb hzero in
theorem normalLiftCoordinateTransition_fixed_boundary (n:N)
    {y:Ambient (d-1)×Ambient 1}
    (hy:y∈(extChartAt ((𝓡 (d-1)).prod (𝓡∂ 1)) (n,(0:EuclideanHalfSpace 1))).target)
    (hflat:depthCovector d (y-normalCoordinateBoundary n n)=0) :
    u.normalLiftCoordinateTransition L n y=y := by
  let e := extChartAt ((𝓡 (d-1)).prod (𝓡∂ 1)) (n,(0:EuclideanHalfSpace 1))
  have hflat' : y.2 0=0 := by
    change depthCovector d y=0
    simpa only [map_sub,normalCoordinateBoundary_depth,sub_zero] using hflat
  have hdepth : (e.symm y).2.val 0=0 := by
    have hh := congrArg (fun z:Ambient (d-1)×Ambient 1 => z.2 0) (e.right_inv hy)
    change (e.symm y).2.val 0=y.2 0 at hh
    exact hh.trans hflat'
  have hz : (e.symm y).2=0 := by
    apply Subtype.ext
    ext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    exact hdepth
  have hp : e.symm y=((e.symm y).1,(0:EuclideanHalfSpace 1)) := Prod.ext rfl hz
  change e (u.normalLiftTransition L (e.symm y))=y
  rw [hp,u.normalLiftTransition_boundary hR g hb L hzero]
  rw [←hp]
  exact e.right_inv hy

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftTransition_physical_derivative,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftTransition_mfderiv_injective,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftTransition_inward_depth_pos,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftCoordinateTransition_hasFDerivWithinAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftCoordinateTransition_contDiffWithinAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftCoordinateTransition_fixed_boundary] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

import ExtendibilityPaper.Geometry.RawFamilyLocalNormalLift
import ExtendibilityPaper.Geometry.SmoothWithinInverse
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Smoothness of actual continuous normal lifts

A continuous lift of a smooth map through a map with invertible differential
is smooth, including on genuine half-space domains. The physical image need
not have unique derivatives, and no extension across the boundary is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry

section Lift
variable {D E F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {L : D → E} {h : D → F} {s : Set E} {t : Set D}

omit [CompleteSpace E] in
theorem hasFDerivWithinAt_lift_of_continuous
    (hL : ContinuousOn L t) (hLs : MapsTo L t s)
    (hcomp : ∀ y ∈ t, f (L y) = h y) {y : D} (hy : y ∈ t)
    (A : E ≃L[ℝ] F) (hf : HasFDerivWithinAt f (A : E →L[ℝ] F) s (L y))
    {B : D →L[ℝ] F} (hh : HasFDerivWithinAt h B t y) :
    HasFDerivWithinAt L ((A.symm : F →L[ℝ] E).comp B) t y := by
  exact HasFDerivWithinAt.of_comp_of_leftInverse
    ((hL y hy).tendsto_nhdsWithin hLs) hf hh
    (Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz => hcomp z hz))
    A.symm_apply_apply hy

/-- Smoothness is derived from continuity and the literal lift equation.
Only the two source-coordinate domains require unique derivatives. -/
theorem contDiffOn_lift_of_continuous
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hf : ContDiffOn ℝ ∞ f s) (hh : ContDiffOn ℝ ∞ h t)
    (hL : ContinuousOn L t) (hLs : MapsTo L t s)
    (hcomp : ∀ y ∈ t, f (L y) = h y)
    (hinv : ∀ x ∈ s, ∃ A : E ≃L[ℝ] F,
      HasFDerivWithinAt f (A : E →L[ℝ] F) s x) :
    ContDiffOn ℝ ∞ L t := by
  let DL : D → D →L[ℝ] E := fun y =>
    (ContinuousLinearMap.inverse (fderivWithin ℝ f s (L y))).comp
      (fderivWithin ℝ h t y)
  have hDL : ∀ y ∈ t, HasFDerivWithinAt L (DL y) t y := by
    intro y hy
    obtain ⟨A, hA⟩ := hinv (L y) (hLs hy)
    have heq := hA.fderivWithin (hs (L y) (hLs hy))
    simpa only [DL, heq, ContinuousLinearMap.inverse_equiv] using
      hasFDerivWithinAt_lift_of_continuous hL hLs hcomp hy A hA
        ((hh.differentiableOn (by simp) y hy).hasFDerivWithinAt)
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hL
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ht).mpr
    refine ⟨by simp, DL, ?_, hDL⟩
    have hdf : ContDiffOn ℝ n (fderivWithin ℝ f s) s :=
      hf.fderivWithin hs (by simp)
    have hdh : ContDiffOn ℝ n (fderivWithin ℝ h t) t :=
      hh.fderivWithin ht (by simp)
    have hdfL := hdf.comp ih hLs
    intro y hy
    obtain ⟨A, hA⟩ := hinv (L y) (hLs hy)
    have heq := hA.fderivWithin (hs (L y) (hLs hy))
    have hInv : ContDiffAt ℝ n ContinuousLinearMap.inverse
        (fderivWithin ℝ f s (L y)) := by
      rw [heq]
      exact contDiffAt_map_inverse A
    exact (hInv.comp_contDiffWithinAt y (hdfL y hy)).clm_comp (hdh y hy)

end Lift
end ExtendibilityPaper.Geometry

namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
  [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
theorem normalCoordinateSource_mem_nhdsWithin_at
    (u : f.InnerNormalCollar normal R) (n : N)
    {q : Ambient (d - 1) × Ambient 1} (hq : q ∈ u.normalCoordinateSource n) :
    u.normalCoordinateSource n ∈ 𝓝[range ((𝓡 (d - 1)).prod (𝓡∂ 1))] q := by
  apply inter_mem (extChartAt_target_mem_nhdsWithin_of_mem hq.1)
  exact mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm'' hq.1).preimage_mem_nhds
    (u.chart.open_source.mem_nhds hq.2))

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
theorem normalCoordinateSource_uniqueDiffOn
    (u : f.InnerNormalCollar normal R) (n : N) :
    UniqueDiffOn ℝ (u.normalCoordinateSource n) := by
  intro q hq
  exact (((𝓡 (d - 1)).prod (𝓡∂ 1)).uniqueDiffOn q
    ((extChartAt_target_subset_range _) hq.1)).mono_nhds
      (nhdsWithin_le_of_mem (u.normalCoordinateSource_mem_nhdsWithin_at n hq))

theorem normalCoordinateMap_contDiffOn
    (u : f.InnerNormalCollar normal R) (g : ImmersedRegion d M N) (n : N) :
    ContDiffOn ℝ ∞ (u.normalCoordinateMap g n) (u.normalCoordinateSource n) := by
  have he := (contMDiffOn_extChartAt_symm
    (I := (𝓡 (d - 1)).prod (𝓡∂ 1)) (n := ∞) (n, (0 : EuclideanHalfSpace 1))).mono
      (inter_subset_left : u.normalCoordinateSource n ⊆ _)
  have hu := u.smooth.comp he (fun _ hq => hq.2)
  have hg := g.map.contMDiff.comp_contMDiffOn hu
  exact contMDiffOn_iff_contDiffOn.mp hg

/-- At every genuine preferred collar coordinate, the raw physical
differential is invertible. This uses the reference collar inverse and the
raw immersion differential, not a collar for that immersion. -/
theorem normalCoordinateMap_exists_derivative_equiv
    (u : f.InnerNormalCollar normal R) (g : ImmersedRegion d M N) (n : N)
    {q : Ambient (d - 1) × Ambient 1} (hq : q ∈ u.normalCoordinateSource n) :
    ∃ A : (Ambient (d - 1) × Ambient 1) ≃L[ℝ] Ambient d,
      HasFDerivWithinAt (u.normalCoordinateMap g n) (A : _ →L[ℝ] _)
        (u.normalCoordinateSource n) q := by
  let I := (𝓡 (d - 1)).prod (𝓡∂ 1)
  let e := extChartAt I (n, (0 : EuclideanHalfSpace 1))
  obtain ⟨de, hde⟩ := isInvertible_mfderivWithin_extChartAt_symm
    (I := I) hq.1
  have hu : u.chart.MDifferentiable I (𝓡∂ d) :=
    ⟨u.smooth.mdifferentiableOn (by simp), u.smooth_symm.mdifferentiableOn (by simp)⟩
  let du := hu.mfderiv hq.2
  let dg : Ambient d ≃L[ℝ] Ambient d :=
    (LinearEquiv.ofInjectiveEndo
      (mfderiv (𝓡∂ d) (𝓡 d) g.map (u.chart (e.symm q))).toLinearMap
      (g.differential_injective _)).toContinuousLinearEquiv
  refine ⟨(de.trans du).trans dg, ?_⟩
  have he := (mdifferentiableWithinAt_extChartAt_symm (I := I) hq.1).hasMFDerivWithinAt
  rw [← hde] at he
  have he' := he.mono (show u.normalCoordinateSource n ⊆ range I from
    fun y hy => (extChartAt_target_subset_range _) hy.1)
  have hd := (g.map.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt q
    ((hu.mdifferentiableAt hq.2).hasMFDerivAt.comp_hasMFDerivWithinAt q he')
  exact hd.hasFDerivWithinAt

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Any actual continuous preferred-coordinate lift of a smooth physical
map is smooth. In particular this applies to the constructed inward rays;
the required smoothness concerns the explicit physical rays only. -/
theorem contDiffOn_normalCoordinate_lift
    (u : f.InnerNormalCollar normal R) (g : ImmersedRegion d M N) (n : N)
    {T : Set D} (hT : UniqueDiffOn ℝ T)
    {L : D → Ambient (d - 1) × Ambient 1} {h : D → Ambient d}
    (hL : ContinuousOn L T) (hLs : MapsTo L T (u.normalCoordinateSource n))
    (hh : ContDiffOn ℝ ∞ h T)
    (hcomp : ∀ y ∈ T, u.normalCoordinateMap g n (L y) = h y) :
    ContDiffOn ℝ ∞ L T :=
  contDiffOn_lift_of_continuous (u.normalCoordinateSource_uniqueDiffOn n) hT
    (u.normalCoordinateMap_contDiffOn g n) hh hL hLs hcomp
    (fun _ hq => u.normalCoordinateMap_exists_derivative_equiv g n hq)

section ParameterManifold
variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

theorem contMDiffOn_normalCoordinate_lift
    (u : f.InnerNormalCollar normal R) (g : ImmersedRegion d M N) (n : N)
    {T : Set P} (hT : UniqueMDiffOn IP T)
    {L : P → Ambient (d - 1) × Ambient 1} {h : P → Ambient d}
    (hL : ContinuousOn L T) (hLs : MapsTo L T (u.normalCoordinateSource n))
    (hh : ContMDiffOn IP (𝓡 d) ∞ h T)
    (hcomp : ∀ y ∈ T, u.normalCoordinateMap g n (L y) = h y) :
    ContMDiffOn IP 𝓘(ℝ, Ambient (d - 1) × Ambient 1) ∞ L T := by
  intro p hp
  let e := extChartAt IP p
  let S := e.target ∩ e.symm ⁻¹' T
  have he : ContMDiffOn 𝓘(ℝ, EP) IP ∞ e.symm S :=
    (contMDiffOn_extChartAt_symm (I := IP) (n := ∞) p).mono inter_subset_left
  have hSm : MapsTo e.symm S T := fun _ hy => hy.2
  have hJ : ContinuousOn (L ∘ e.symm) S := hL.comp he.continuousOn hSm
  have hJs : MapsTo (L ∘ e.symm) S (u.normalCoordinateSource n) :=
    hLs.comp hSm
  have hsmooth := u.contDiffOn_normalCoordinate_lift g n
    (hT.uniqueDiffOn_target_inter p) hJ hJs
    ((hh.comp he hSm).contDiffOn) (fun y hy => hcomp _ hy.2)
  have hps : e p ∈ S := by
    refine ⟨mem_extChartAt_target p, ?_⟩
    simpa only [mem_preimage, e, extChartAt_to_inv] using hp
  rw [contMDiffWithinAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  apply (hsmooth (e p) hps).mono_of_mem_nhdsWithin
  apply inter_mem
  · exact nhdsWithin_mono _ inter_subset_right (extChartAt_target_mem_nhdsWithin p)
  · exact Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left

/-- Smoothness of a source-valued lift on a genuine preferred collar
coordinate neighborhood. All image restrictions are chart-domain conditions;
the only regularity assumed of the lift itself is continuity. -/
theorem contMDiffOn_source_lift
    (u : f.InnerNormalCollar normal R) (g : ImmersedRegion d M N) (n : N)
    {T : Set P} (hT : UniqueMDiffOn IP T) {L : P → M} {h : P → Ambient d}
    (hL : ContinuousOn L T) (hLt : MapsTo L T u.chart.target)
    (hLe : MapsTo (u.chart.symm ∘ L) T
      (extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (n, (0 : EuclideanHalfSpace 1))).source)
    (hh : ContMDiffOn IP (𝓡 d) ∞ h T)
    (hcomp : ∀ y ∈ T, g.map (L y) = h y) :
    ContMDiffOn IP (𝓡∂ d) ∞ L T := by
  let e := extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (n, (0 : EuclideanHalfSpace 1))
  let J : P → Ambient (d - 1) × Ambient 1 := e ∘ u.chart.symm ∘ L
  have hJ : ContinuousOn J T :=
    (continuousOn_extChartAt _).comp
      (u.chart.symm.continuousOn.comp hL hLt) hLe
  have hleft (y : P) (hy : y ∈ T) : e.symm (e (u.chart.symm (L y))) = u.chart.symm (L y) := by
    simpa only [Function.comp_apply] using e.left_inv (hLe hy)
  have hJs : MapsTo J T (u.normalCoordinateSource n) := by
    intro y hy
    refine ⟨e.map_source (hLe hy), ?_⟩
    change e.symm (e (u.chart.symm (L y))) ∈ u.chart.source
    rw [hleft y hy]
    exact u.chart.map_target (hLt hy)
  have hJeq : ∀ y ∈ T, u.chart (e.symm (J y)) = L y := by
    intro y hy
    dsimp only [J, Function.comp_apply]
    rw [hleft y hy, u.chart.right_inv (hLt hy)]
  have hJsm := u.contMDiffOn_normalCoordinate_lift g n hT hJ hJs hh
    (fun y hy => by change g.map (u.chart (e.symm (J y))) = h y; rw [hJeq y hy]; exact hcomp y hy)
  have he : ContMDiffOn 𝓘(ℝ, Ambient (d - 1) × Ambient 1)
      ((𝓡 (d - 1)).prod (𝓡∂ 1)) ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm _
  have hu := u.smooth.comp (he.comp hJsm (fun y hy => (hJs hy).1))
    (fun y hy => (hJs hy).2)
  exact hu.congr (fun y hy => (hJeq y hy).symm)

/-- Chart localization removes the fixed preferred-chart condition. A
continuous physical lift anywhere in the reference collar is smooth. -/
theorem contMDiffOn_lift_in_collar_target
    (u : f.InnerNormalCollar normal R) (g : ImmersedRegion d M N)
    {T : Set P} (hT : UniqueMDiffOn IP T) {L : P → M} {h : P → Ambient d}
    (hL : ContinuousOn L T) (hLt : MapsTo L T u.chart.target)
    (hh : ContMDiffOn IP (𝓡 d) ∞ h T)
    (hcomp : ∀ y ∈ T, g.map (L y) = h y) :
    ContMDiffOn IP (𝓡∂ d) ∞ L T := by
  intro p hp
  let z := u.chart.symm (L p)
  let n := z.1
  let e := extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (n, (0 : EuclideanHalfSpace 1))
  have hz : z ∈ e.source := by
    dsimp only [e]
    rw [extChartAt_prod]
    exact ⟨mem_extChartAt_source n, by simp only [extChartAt_source]; exact Set.mem_univ _⟩
  have hcoord := (u.chart.symm.continuousOn.comp hL hLt) p hp
  have hnear : (u.chart.symm ∘ L) ⁻¹' e.source ∈ 𝓝[T] p :=
    hcoord.preimage_mem_nhdsWithin ((isOpen_extChartAt_source _).mem_nhds hz)
  obtain ⟨V, hV, hpV, hVs⟩ := mem_nhdsWithin.mp hnear
  have hsmall := u.contMDiffOn_source_lift g n (hT.inter hV)
    (hL.mono inter_subset_left) (hLt.mono_left inter_subset_left)
    (fun y hy => hVs ⟨hy.2, hy.1⟩) (hh.mono inter_subset_left)
    (fun y hy => hcomp y hy.1)
  exact (hsmall p ⟨hp, hpV⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hpV)))

end ParameterManifold

/-- The actual continuous normal-ray lift on a boundary strip is smooth
up to depth zero. Its defining physical equation supplies the smooth map. -/
theorem contMDiffOn_normal_lift
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (hb : f.boundary = g.boundary)
    {U : Set N} (hU : IsOpen U) {ε : ℝ} {L : N × ℝ → M}
    (hL : ContinuousOn L (U ×ˢ Ico 0 ε))
    (hLt : MapsTo L (U ×ˢ Ico 0 ε) u.chart.target)
    (hphys : ∀ p ∈ U ×ˢ Ico 0 ε,
      g.map (L p) = g.boundaryMap p.1 - p.2 • (u.inducedNormal hR g hb).map p.1) :
    ContMDiffOn ((𝓡 (d - 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ d) ∞ L (U ×ˢ Ico 0 ε) := by
  apply u.contMDiffOn_lift_in_collar_target g
    (hU.uniqueMDiffOn.prod (uniqueDiffOn_Ico 0 ε).uniqueMDiffOn) hL hLt _ hphys
  have hB : ContMDiff ((𝓡 (d - 1)).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞
      (fun p : N × ℝ => g.boundaryMap p.1) := g.boundaryMap.contMDiff.comp contMDiff_fst
  have hN : ContMDiff ((𝓡 (d - 1)).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞
      (fun p : N × ℝ => (u.inducedNormal hR g hb).map p.1) :=
    (u.inducedNormal hR g hb).map.contMDiff.comp contMDiff_fst
  have ht : ContMDiff ((𝓡 (d - 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : N × ℝ => p.2) := contMDiff_snd
  exact (hB.sub (ht.smul hN)).contMDiffOn

/-- Every raw immersion with the reference boundary has an actual smooth
local inward normal-ray lift; no target collar is assumed. -/
theorem exists_local_smooth_normal_lift
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (hb : f.boundary = g.boundary) (n : N) :
    ∃ (U : Set N) (ε : ℝ) (L : N × ℝ → M),
      IsOpen U ∧ n ∈ U ∧ 0 < ε ∧
      ContMDiffOn ((𝓡 (d - 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ d) ∞ L (U ×ˢ Ico 0 ε) ∧
      (∀ x ∈ U, L (x, 0) = g.boundary.inclusion x) ∧
      ∀ x ∈ U, ∀ t ∈ Ico 0 ε,
        L (x, t) ∈ u.chart.target ∧
        g.map (L (x, t)) = g.boundaryMap x - t • (u.inducedNormal hR g hb).map x := by
  obtain ⟨U, ε, L, hU, hn, hε, hL, hzero, hphys⟩ :=
    u.exists_local_normal_lift hR g hb n
  refine ⟨U, ε, L, hU, hn, hε, ?_, hzero, hphys⟩
  exact u.contMDiffOn_normal_lift hR g hb hU hL
    (fun p hp => (hphys p.1 hp.1 p.2 hp.2).1)
    (fun p hp => (hphys p.1 hp.1 p.2 hp.2).2)

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.hasFDerivWithinAt_lift_of_continuous,
      ``ExtendibilityPaper.Geometry.contDiffOn_lift_of_continuous,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateSource_mem_nhdsWithin_at,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateSource_uniqueDiffOn,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_contDiffOn,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_exists_derivative_equiv,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contDiffOn_normalCoordinate_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contMDiffOn_normalCoordinate_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contMDiffOn_source_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contMDiffOn_lift_in_collar_target,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contMDiffOn_normal_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_local_smooth_normal_lift] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

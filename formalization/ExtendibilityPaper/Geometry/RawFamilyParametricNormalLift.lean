import ExtendibilityPaper.Geometry.ParametricHalfSpaceInverse
import ExtendibilityPaper.Geometry.RawFamilyParametricNormalCoordinates

/-! Actual local inward normal lifts for a jointly smooth raw immersion
family. One parameter neighborhood, boundary neighborhood, source sheet,
and positive width work together. No target collar or inverse is supplied.
This local statement does not yet assert a uniform collar over the entire
compact parameter family. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped NNReal ContDiff Manifold

namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
  [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- Nearby family members and nearby boundary points have actual normal
ray lifts on one common source sheet. The uniform sheet injectivity is
retained for subsequent gluing; parameter boundaries and corners are allowed. -/
theorem exists_local_parametric_normal_lift
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N) (hb : ∀ p, f.boundary = (g p).boundary)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : P × M => (g p.1).map p.2)) (p₀ : P) (n : N) :
    ∃ (U : Set P) (W : Set N) (O : Set M) (ε : ℝ) (L : (P × N) × ℝ → M),
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ n ∈ W ∧
      IsOpen O ∧ f.boundary.inclusion n ∈ O ∧ 0 < ε ∧
      ContinuousOn L ((U ×ˢ W) ×ˢ Ico 0 ε) ∧
      (∀ p ∈ U, InjOn (g p).map O) ∧
      (∀ p ∈ U, ∀ x ∈ W, L ((p, x), 0) = (g p).boundary.inclusion x) ∧
      ∀ p ∈ U, ∀ x ∈ W, ∀ t ∈ Ico 0 ε,
        L ((p, x), t) ∈ O ∩ u.chart.target ∧
        (g p).map (L ((p, x), t)) =
          (g p).boundaryMap x - t • (u.inducedNormal hR (g p) (hb p)).map x := by
  let I := (𝓡 (d - 1)).prod (𝓡∂ 1)
  let e := extChartAt I (n, (0 : EuclideanHalfSpace 1))
  let x₀ := normalCoordinateBoundary (d := d) n n
  let S := HalfSpaceLocalInverse.halfSpace (depthCovector d) x₀
  let G : (P × N) → (Ambient (d - 1) × Ambient 1) → Ambient d :=
    fun p => u.normalCoordinateMap (g p.1) n
  let D : (P × N) × (Ambient (d - 1) × Ambient 1) →
      (Ambient (d - 1) × Ambient 1) →L[ℝ] Ambient d :=
    fun p => u.normalCoordinateFamilyDerivative g n (p.1.1, p.2)
  let β : P × N → Ambient (d - 1) × Ambient 1 := fun p => normalCoordinateBoundary n p.2
  let B : P × N → Ambient d := fun p => (g p.1).boundaryMap p.2
  let w : P × N → Ambient d := fun p => -(u.inducedNormal hR (g p.1) (hb p.1)).map p.2
  have hG : ∀ z, Continuous (fun p => G p z) := by
    intro z
    exact hF.continuous.comp (continuous_fst.prodMk continuous_const)
  have hmap : Tendsto (fun q : (P × N) × (Ambient (d - 1) × Ambient 1) => (q.1.1, q.2))
      (𝓝[univ ×ˢ S] ((p₀, n), x₀)) (𝓝[univ ×ˢ S] (p₀, x₀)) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousWithinAt.tendsto_nhdsWithin
      (fun q hq => ⟨mem_univ _, hq.2⟩)
  have hD : ContinuousWithinAt D (univ ×ˢ S) ((p₀, n), x₀) :=
    Filter.Tendsto.comp (u.normalCoordinateFamilyDerivative_continuousWithinAt hR g hF p₀ n) hmap
  have hder : ∀ᶠ q in 𝓝[univ ×ˢ S] ((p₀, n), x₀),
      HasFDerivWithinAt (G q.1) (D q) S q.2 :=
    hmap.eventually (u.normalCoordinateFamilyDerivative_eventually_hasFDerivWithinAt hR g p₀ n)
  have hA : D ((p₀, n), x₀) =
      (u.referenceDifferentialEquiv hR (g p₀) n).toContinuousLinearMap :=
    u.normalCoordinateFamilyDerivative_center hR g p₀ n
  let W₀ : Set N := (extChartAt (𝓡 (d - 1)) n).source
  have hW₀ : IsOpen W₀ := isOpen_extChartAt_source n
  have hnW₀ : n ∈ W₀ := mem_extChartAt_source n
  have hβ : ContinuousAt β (p₀, n) := by
    have hc : ContinuousAt (normalCoordinateBoundary (d := d) n) n :=
      normalCoordinateBoundary_continuousAt hnW₀
    exact Filter.Tendsto.comp (g := normalCoordinateBoundary (d := d) n) (f := Prod.snd) hc
      (continuous_snd.continuousAt : ContinuousAt (fun p : P × N => p.2) (p₀, n))
  have hdepth : ∀ᶠ p in 𝓝 (p₀, n), depthCovector d (β p - x₀) = 0 := by
    filter_upwards [] with p
    simp only [β, x₀, map_sub, normalCoordinateBoundary_depth, sub_zero]
  have hB : Continuous B := by
    have hc := hF.continuous.comp
      (continuous_fst.prodMk (f.boundary.inclusion.contMDiff.continuous.comp continuous_snd))
    convert hc using 1
    funext p
    change (g p.1).map ((g p.1).boundary.inclusion p.2) =
      (g p.1).map (f.boundary.inclusion p.2)
    rw [hb p.1]
  have hw : Continuous w := (u.contMDiff_inducedNormal_joint hR g hb hF).continuous.neg
  have hboundary : ∀ᶠ p in 𝓝 (p₀, n), G p (β p) = B p := by
    have hnear := continuous_snd.continuousAt (x := (p₀, n)) (hW₀.mem_nhds hnW₀)
    filter_upwards [hnear] with p hp
    exact u.normalCoordinateMap_boundary (g p.1) (hb p.1) hp
  obtain ⟨V, ε, r, J, hV, hpV, hε, hr, hJ, hi, hzero, hlift⟩ :=
    HalfSpaceLocalInverse.exists_parametric_halfSpace_inward_inverse G D
      (depthCovector d) x₀ (p₀, n) hG hD hder
      (u.referenceDifferentialEquiv hR (g p₀) n) hA β B w hβ rfl hdepth hB hw hboundary
      (u.inducedNormalValue_inverse_depth_pos hR (g p₀) n)
      (u.normalCoordinateSource n) (u.normalCoordinateSource_mem_nhdsWithin_halfSpace hR n)
  have hgood : V ∩ (univ ×ˢ W₀) ∈ 𝓝 (p₀, n) :=
    inter_mem (hV.mem_nhds hpV) ((isOpen_univ.prod hW₀).mem_nhds ⟨mem_univ _, hnW₀⟩)
  obtain ⟨U, W, hU, hpU, hW, hnW, hUW⟩ := mem_nhds_prod_iff'.mp hgood
  have hparam (p : P) (hp : p ∈ U) (x : N) (hx : x ∈ W) : (p, x) ∈ V ∧ x ∈ W₀ := by
    have hh := hUW (show (p, x) ∈ U ×ˢ W from ⟨hp, hx⟩)
    exact ⟨hh.1, hh.2.2⟩
  let O₀ : Set (N × EuclideanHalfSpace 1) := e.source ∩ e ⁻¹' ball x₀ r
  have hO₀ : IsOpen O₀ :=
    (continuousOn_extChartAt _).isOpen_inter_preimage (isOpen_extChartAt_source _) isOpen_ball
  let O : Set M := u.chart.target ∩ u.chart.symm ⁻¹' O₀
  have hO : IsOpen O := u.chart.isOpen_inter_preimage_symm hO₀
  have hboundaryO : f.boundary.inclusion n ∈ O := by
    have hnsource := u.boundary_mem_source hR n
    have hntarget := u.chart.map_source hnsource
    rw [u.boundary_eq] at hntarget
    refine ⟨hntarget, ?_⟩
    have hback : u.chart.symm (f.boundary.inclusion n) = (n, (0 : EuclideanHalfSpace 1)) := by
      rw [← u.boundary_eq n]
      exact u.chart.left_inv hnsource
    change u.chart.symm (f.boundary.inclusion n) ∈ e.source ∩ e ⁻¹' ball x₀ r
    rw [hback]
    exact ⟨mem_extChartAt_source _, mem_ball_self hr⟩
  let L : (P × N) × ℝ → M := fun p => u.chart (e.symm (J p))
  have hJV : MapsTo J ((U ×ˢ W) ×ˢ Ico 0 ε) (u.normalCoordinateSource n) := by
    intro q hq
    exact (hlift q.1 (hparam q.1.1 hq.1.1 q.1.2 hq.1.2).1 q.2 hq.2).1.1
  have hJtarget : MapsTo J ((U ×ˢ W) ×ˢ Ico 0 ε) e.target := fun q hq => (hJV hq).1
  have hJsource : MapsTo (fun q => e.symm (J q)) ((U ×ˢ W) ×ˢ Ico 0 ε)
      u.chart.source := fun q hq => (hJV hq).2
  have hJsmall : ContinuousOn J ((U ×ˢ W) ×ˢ Ico 0 ε) :=
    hJ.mono (fun q hq => ⟨(hparam q.1.1 hq.1.1 q.1.2 hq.1.2).1, hq.2⟩)
  have hLc : ContinuousOn L ((U ×ˢ W) ×ˢ Ico 0 ε) :=
    u.chart.continuousOn.comp
      ((continuousOn_extChartAt_symm _).comp hJsmall hJtarget) hJsource
  have hcoord (p : P) (m : M) (hm : m ∈ O) :
      u.normalCoordinateMap (g p) n (e (u.chart.symm m)) = (g p).map m := by
    dsimp only [normalCoordinateMap]
    rw [e.left_inv hm.2.1, u.chart.right_inv hm.1]
  have hcoordSource (m : M) (hm : m ∈ O) : e (u.chart.symm m) ∈ S ∩ ball x₀ r := by
    refine ⟨?_, hm.2.2⟩
    have hh := extChartAt_target_subset_range _ (e.map_source hm.2.1)
    rw [normalCoordinate_range n] at hh
    exact hh
  refine ⟨U, W, O, ε, L, hU, hpU, hW, hnW, hO, hboundaryO, hε, hLc, ?_, ?_, ?_⟩
  · intro p hp m hm m' hm' heq
    have hpV' := (hparam p hp n hnW).1
    have hcoords : e (u.chart.symm m) = e (u.chart.symm m') :=
      hi (p, n) hpV' (hcoordSource m hm) (hcoordSource m' hm')
        ((hcoord p m hm).trans (heq.trans (hcoord p m' hm').symm))
    have hbacks := e.injOn hm.2.1 hm'.2.1 hcoords
    exact u.chart.symm.injOn hm.1 hm'.1 hbacks
  · intro p hp x hx
    have hpx := hparam p hp x hx
    have hxe : (x, (0 : EuclideanHalfSpace 1)) ∈ e.source := by
      dsimp only [e, I]
      rw [extChartAt_prod]
      exact ⟨hpx.2, mem_extChartAt_source _⟩
    change u.chart (e.symm (J ((p, x), 0))) = _
    rw [hzero (p, x) hpx.1]
    change u.chart (e.symm (e (x, (0 : EuclideanHalfSpace 1)))) = _
    rw [e.left_inv hxe, u.boundary_eq, hb p]
  · intro p hp x hx t ht
    have hpt : ((p, x), t) ∈ (U ×ˢ W) ×ˢ Ico 0 ε := ⟨⟨hp, hx⟩, ht⟩
    have hpx := hparam p hp x hx
    have hh := hlift (p, x) hpx.1 t ht
    have htarget : L ((p, x), t) ∈ u.chart.target := u.chart.map_source (hJsource hpt)
    have hback : u.chart.symm (L ((p, x), t)) = e.symm (J ((p, x), t)) :=
      u.chart.left_inv (hJsource hpt)
    have hLO : L ((p, x), t) ∈ O := by
      refine ⟨htarget, ?_⟩
      change u.chart.symm (L ((p, x), t)) ∈ e.source ∩ e ⁻¹' ball x₀ r
      rw [hback]
      exact ⟨e.map_target (hJtarget hpt), by
        change e (e.symm (J ((p, x), t))) ∈ ball x₀ r
        rw [e.right_inv (hJtarget hpt)]
        exact hh.1.2.2⟩
    refine ⟨⟨hLO, htarget⟩, ?_⟩
    have heq := hh.2.1
    change (g p).map (L ((p, x), t)) = B (p, x) + t • w (p, x) at heq
    simpa only [B, w, smul_neg, sub_eq_add_neg] using heq

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_local_parametric_normal_lift] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

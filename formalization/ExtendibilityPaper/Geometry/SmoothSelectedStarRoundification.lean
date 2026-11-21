import ExtendibilityPaper.Geometry.SmoothSublevelGlobalization
import ExtendibilityPaper.Geometry.SmoothStarRoundification

/-! # Roundification of a compact sublevel selected by an open chart

Only the selected compact sublevel enters the construction. A cutoff removes
unwanted components outside the chart while preserving the actual scalar
and all its derivatives near the selected body.
-/
noncomputable section
open Set Filter Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothStarRadial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {U : Set E}

theorem exists_selected_round_isotopy (hf : ContDiff ℝ ∞ f) (hU : IsOpen U)
    (hK : IsCompact (U ∩ {x | f x≤0})) (h0U : (0:E)∈U) (hzero : f 0<0)
    (hrad : ∀ x∈U, f x=0 → 0<fderiv ℝ f x x) :
    ∃ B : ℝ, 0<B ∧ ∀ ε : ℝ, 0<ε →
      ∃ r : ℝ, 0<r ∧ r<ε ∧ ∃ H : ℝ→E ≃ₘ[ℝ] E,
        ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2) ∧
        (∀ x, H 0 x=x) ∧
        H 1 '' (U ∩ {x | f x≤0})=closedBall (0:E) r ∧
        H 1 '' (U ∩ {x | f x<0})=ball (0:E) r ∧
        (∀ u x, x∉ball (0:E) B → H u x=x) := by
  obtain ⟨g,hg,hgclosed,hgopen,hgeq,_⟩ :=
    SmoothSublevelGlobalization.exists_globalization hf hU hK
  have hgcompact : IsCompact {x | g x≤0} := hgclosed.symm ▸ hK
  have hgzero : g 0<0 := by
    rw [(hgeq 0 ⟨h0U,hzero.le⟩).eq_of_nhds]
    exact hzero
  have hgrad (x : E) (hx : g x=0) : 0<fderiv ℝ g x x := by
    have hxK : x∈U ∩ {x | f x≤0} := hgclosed ▸ (show x∈{x | g x≤0} from hx.le)
    have he := hgeq x hxK
    rw [he.fderiv_eq]
    exact hrad x hxK.1 (he.eq_of_nhds.symm.trans hx)
  simpa only [hgclosed,hgopen] using
    exists_arbitrarily_small_round_isotopy hg hgcompact hgzero hgrad

/-- If the doubled body remains in the chart, the entire constructed
motion has one compact support contained in that chart. -/
theorem exists_selected_round_isotopy_supported (hf : ContDiff ℝ ∞ f) (hU : IsOpen U)
    (hK : IsCompact (U ∩ {x | f x≤0})) (h0U : (0:E)∈U) (hzero : f 0<0)
    (hrad : ∀ x∈U, f x=0 → 0<fderiv ℝ f x x)
    (hdouble : (fun x : E => (2:ℝ) • x) '' (U ∩ {x | f x≤0})⊆U) :
    ∃ K : Set E, IsCompact K ∧ K⊆U ∧ ∀ ε : ℝ, 0<ε →
      ∃ r : ℝ, 0<r ∧ r<ε ∧ ∃ H : ℝ→E ≃ₘ[ℝ] E,
        ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2) ∧
        (∀ x, H 0 x=x) ∧
        H 1 '' (U ∩ {x | f x≤0})=closedBall (0:E) r ∧
        H 1 '' (U ∩ {x | f x<0})=ball (0:E) r ∧
        (∀ u x, x∉K → H u x=x) := by
  obtain ⟨g,hg,hgclosed,hgopen,hgeq,_⟩ :=
    SmoothSublevelGlobalization.exists_globalization hf hU hK
  have hgcompact : IsCompact {x | g x≤0} := hgclosed.symm ▸ hK
  have hgzero : g 0<0 := by
    rw [(hgeq 0 ⟨h0U,hzero.le⟩).eq_of_nhds]
    exact hzero
  have hgrad (x : E) (hx : g x=0) : 0<fderiv ℝ g x x := by
    have hxK : x∈U ∩ {x | f x≤0} := hgclosed ▸ (show x∈{x | g x≤0} from hx.le)
    have he := hgeq x hxK
    rw [he.fderiv_eq]
    exact hrad x hxK.1 (he.eq_of_nhds.symm.trans hx)
  let D := diffeomorph hg hgcompact hgzero hgrad
  let K := D '' closedBall (0:E) 2
  have hKU : K⊆U := by
    apply (image_closedBall_two_subset_double hg hgcompact hgzero hgrad).trans
    simpa only [hgclosed] using hdouble
  have hcore : ∀ x∈closedBall (0:E) (1/2),
      D x=0+coreRadius hg hgcompact hgzero hgrad • x := by
    intro x hx
    simpa only [zero_add] using diffeomorph_linear_core hg hgcompact hgzero hgrad
      (show ‖x‖≤1/2 by simpa using hx)
  obtain ⟨_,_,_,h⟩ := CompactDiffeomorphicBallShrink.exists_arbitrarily_small_round_isotopy_with_support
    D (coreRadius_pos hg hgcompact hgzero hgrad) hcore (by norm_num : (0:ℝ)<1/2)
  refine ⟨K,(isCompact_closedBall (0:E) 2).image D.continuous,hKU,?_⟩
  intro ε hε
  obtain ⟨r,hr,hrε,H,hH,hHi,hH0,hclosed,hopen,_,hfix⟩ := h ε hε
  refine ⟨r,hr,hrε,H,hH,hHi,hH0,?_,?_,hfix⟩
  · simpa only [D,image_closedBall hg hgcompact hgzero hgrad,hgclosed] using hclosed
  · simpa only [D,image_ball hg hgcompact hgzero hgrad,hgopen] using hopen

end ExtendibilityPaper.Geometry.SmoothStarRadial

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.exists_selected_round_isotopy,
      ``ExtendibilityPaper.Geometry.SmoothStarRadial.exists_selected_round_isotopy_supported] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

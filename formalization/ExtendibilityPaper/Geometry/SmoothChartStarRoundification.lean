import ExtendibilityPaper.Geometry.SmoothSelectedStarRoundification
import ExtendibilityPaper.Geometry.SmoothChartSupportedMotion
import ExtendibilityPaper.Geometry.SmoothLocalAffineStraightening
import ExtendibilityPaper.Geometry.SmoothEllipsoidRoundification

/-! # An exactly round physical endpoint from a transverse chart sublevel

The coordinate motion stays in the actual chart. Local affine straightening
then identifies its small terminal chart ball with an actual ellipsoid, and
the proved ellipsoid motion gives an exactly Euclidean round endpoint.
One physical support radius is chosen before the final size.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothChartStarRoundification
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

theorem exists_round_isotopy (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (h0 : (0:E)∈e.source) (hD : Function.Bijective (fderiv ℝ e 0))
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcompact : IsCompact (e.source ∩ {x | f x≤0})) (hzero : f 0<0)
    (hrad : ∀ x∈e.source, f x=0 → 0<fderiv ℝ f x x)
    (hdouble : (fun x : E => (2:ℝ) • x) '' (e.source ∩ {x | f x≤0})⊆e.source) :
    ∃ B : ℝ, 0<B ∧ ∀ ε : ℝ, 0<ε →
      ∃ r : ℝ, 0<r ∧ r<ε ∧ ∃ H : ℝ→E ≃ₘ[ℝ] E,
        ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2) ∧
        (∀ x, H 0 x=x) ∧
        H 1 '' (e '' (e.source ∩ {x | f x≤0}))=closedBall (e 0) r ∧
        H 1 '' (e '' (e.source ∩ {x | f x<0}))=ball (e 0) r ∧
        (∀ u x, x∉ball (e 0) B → H u x=x) := by
  let L : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ e 0).toLinearMap hD).toContinuousLinearEquivOfContinuous
      (fderiv ℝ e 0).continuous
  have hDe : HasFDerivAt e L.toContinuousLinearMap 0 :=
    ((he.contDiffAt (e.open_source.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨a,b,ha,hb,J,hJ,hJi,hJ0,hJaffine,hJfix⟩ :=
    SmoothLocalAffineStraightening.exists_straightening e.open_source h0 he L hDe
  obtain ⟨K,hK,hKU,hround⟩ := SmoothStarRadial.exists_selected_round_isotopy_supported
    hf e.open_source hcompact h0 hzero hrad hdouble
  obtain ⟨s,hs,hsa,C,hC,hCi,hC0,hCclosed,hCopen,hCfix⟩ := hround a ha
  let P : ℝ→E ≃ₘ[ℝ] E := fun u =>
    SmoothChartSupportedMotion.ambientDiffeomorph e (C u) hK hKU (hCfix u) he hei
  have hP : ContDiff ℝ ∞ (fun p : ℝ×E => P p.1 p.2) :=
    SmoothChartSupportedMotion.contDiff_ambientDiffeomorph_family e hK hKU he hei C hCfix hC
  have hP0 (x : E) : P 0 x=x := by
    by_cases hx : x∈e.target
    · change SmoothChartSupportedMotion.ambientHomeomorph e (C 0) hK hKU (hCfix 0) x=x
      rw [SmoothChartSupportedMotion.ambientHomeomorph_apply_mem e (C 0) hK hKU (hCfix 0) hx,
        hC0,e.right_inv hx]
    · exact SmoothChartSupportedMotion.ambientDiffeomorph_fixed e (C 0) hK hKU (hCfix 0) he hei
        (fun h => hx (SmoothChartSupportedMotion.chartSupport_subset_target e hKU h))
  have hPimage (A : Set E) (hA : A⊆e.source) : P 1 '' (e '' A)=e '' (C 1 '' A) := by
    rw [image_image,image_image]
    apply image_congr
    intro x hx
    exact SmoothChartSupportedMotion.ambientDiffeomorph_apply e (C 1) hK hKU (hCfix 1) he hei (hA hx)
  have hPclosed : P 1 '' (e '' (e.source ∩ {x | f x≤0}))=e '' closedBall (0:E) s := by
    rw [hPimage _ inter_subset_left,hCclosed]
  have hPopen : P 1 '' (e '' (e.source ∩ {x | f x<0}))=e '' ball (0:E) s := by
    rw [hPimage _ inter_subset_left,hCopen]
  have hJclosed : J 1 '' (e '' closedBall (0:E) s)=
      (fun x => e 0+L x) '' closedBall (0:E) s := by
    rw [image_image]
    apply image_congr
    intro x hx
    exact hJaffine x (closedBall_subset_ball hsa hx)
  have hJopen : J 1 '' (e '' ball (0:E) s)=
      (fun x => e 0+L x) '' ball (0:E) s := by
    rw [image_image]
    apply image_congr
    intro x hx
    exact hJaffine x (ball_subset_ball hsa.le hx)
  obtain ⟨bP,hbP,hbPcover⟩ :=
    (SmoothChartSupportedMotion.isCompact_chartSupport e hK hKU).isBounded.subset_ball_lt 0 (e 0)
  obtain ⟨bQ,hbQ,hQround⟩ := SmoothEllipsoidRoundification.exists_arbitrarily_small_round_isotopy L (e 0) hs
  let B := max bP (max b bQ)
  have hBP : bP≤B := le_max_left _ _
  have hBJ : b≤B := (le_max_left _ _).trans (le_max_right _ _)
  have hBQ : bQ≤B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,hbP.trans_le hBP,?_⟩
  intro ε hε
  obtain ⟨r,hr,hrε,Q,hQ,hQi,hQ0,hQclosed,hQopen,hQfix⟩ := hQround ε hε
  let H : ℝ→E ≃ₘ[ℝ] E := fun u => ((P u).trans (J u)).trans (Q u)
  have hH : ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) :=
    hQ.comp (contDiff_fst.prodMk (hJ.comp (contDiff_fst.prodMk hP)))
  refine ⟨r,hr,hrε,H,hH,SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H hH,?_,?_,?_,?_⟩
  · intro x
    change Q 0 (J 0 (P 0 x))=x
    rw [hP0,hJ0,hQ0]
  · calc
      H 1 '' (e '' (e.source ∩ {x | f x≤0}))=
          Q 1 '' (J 1 '' (P 1 '' (e '' (e.source ∩ {x | f x≤0})))) := by
            simp only [image_image]; rfl
      _=closedBall (e 0) r := by rw [hPclosed,hJclosed,hQclosed]
  · calc
      H 1 '' (e '' (e.source ∩ {x | f x<0}))=
          Q 1 '' (J 1 '' (P 1 '' (e '' (e.source ∩ {x | f x<0})))) := by
            simp only [image_image]; rfl
      _=ball (e 0) r := by rw [hPopen,hJopen,hQopen]
  · intro u x hx
    have hxP : x∉e '' K := fun hin => hx (ball_subset_ball hBP (hbPcover hin))
    have hPx : P u x=x :=
      SmoothChartSupportedMotion.ambientDiffeomorph_fixed e (C u) hK hKU (hCfix u) he hei hxP
    change Q u (J u (P u x))=x
    rw [hPx,hJfix u x (fun hin => hx (ball_subset_ball hBJ hin)),
      hQfix u x (fun hin => hx (ball_subset_ball hBQ hin))]

end ExtendibilityPaper.Geometry.SmoothChartStarRoundification

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothChartStarRoundification.exists_round_isotopy
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"

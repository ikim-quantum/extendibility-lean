import ExtendibilityPaper.SectionNine.BridgeCapParametrizedShrink
import ExtendibilityPaper.SectionNine.BridgeCappedDiskPlacement
import ExtendibilityPaper.SectionNine.BridgeFrameOrientation
import ExtendibilityPaper.SectionNine.BridgeFrameLinearPath
import ExtendibilityPaper.SectionNine.FilledDiskExterior
import ExtendibilityPaper.Geometry.ConfinedDilation

/-! Extension of the material coordinates of a closed attaching disk. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m

/-- A compactly supported isotopy carries the entire parametrized disk to
one affine disk. The linear map is a positive multiple of the derivative
of the original chart at the centre. -/
theorem straighten_parametrized_chart_disk (e : OpenPartialHomeomorph E E)
    (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target)
    {r : ℝ} (hr : 0 < r) (inside : closedBall 0 r ⊆ e.source) :
    ∃ (k : ℝ) (L : E ≃L[ℝ] E) (K : Set E) (H : ℝ → E ≃ₘ[ℝ] E),
      0 < k ∧ L.toContinuousLinearMap = fderiv ℝ e 0 ∧ IsCompact K ∧
      ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧ (∀ x, H 0 x = x) ∧
      (∀ t ∈ Icc (0:ℝ) 1, EqOn (H t) id Kᶜ) ∧
      ∀ x ∈ closedBall 0 r, H 1 (e x) = e 0 + L (k • x) := by
  have center := inside (mem_closedBall_self hr.le)
  have bij := FilledDiskExterior.chart_derivative e se si center
  let L : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ e 0).toLinearMap bij).toContinuousLinearEquivOfContinuous
      (fderiv ℝ e 0).continuous
  have deriv : HasFDerivAt e L.toContinuousLinearMap 0 :=
    ((se.contDiffAt (e.open_source.mem_nhds center)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨a,b,ha,_,J,sJ,_,startJ,affine,fixJ⟩ :=
    SmoothLocalAffineStraightening.exists_straightening e.open_source center se L deriv
  let k := min 1 (a / (2*r))
  have hk : 0 < k := lt_min zero_lt_one (by positivity)
  have small : k*r < a := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*r)).mp (min_le_right (1:ℝ) (a/(2*r)))
    change min 1 (a / (2*r)) * r < a
    linarith
  obtain ⟨K,S,compactK,_,sS,startS,fixS,shrink⟩ :=
    shrink_parametrized_disk e se si hk (min_le_left _ _) inside
  refine ⟨k,L,K ∪ closedBall (e 0) b,fun t => (S t).trans (J t),hk,rfl,
    compactK.union (isCompact_closedBall _ _),sJ.comp (contDiff_fst.prodMk sS),?_,?_,?_⟩
  · intro x
    exact (congrArg (J 0) (startS x)).trans (startJ x)
  · intro t ht x hx
    have outside : x ∉ K ∪ closedBall (e 0) b := hx
    change J t (S t x) = x
    rw [fixS t ht (fun h => outside (Or.inl h))]
    exact fixJ t x (fun h => outside (Or.inr (ball_subset_closedBall h)))
  · intro x hx
    change J 1 (S 1 (e x)) = _
    rw [shrink x hx]
    apply affine
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg hk.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hk.le).trans_lt small

/-- A smooth open chart on a closed disk extends there, point for point,
to a diffeomorphism of the whole Euclidean space. -/
theorem extend_parametrized_chart_disk (e : OpenPartialHomeomorph E E)
    (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target)
    {r : ℝ} (hr : 0 < r) (inside : closedBall 0 r ⊆ e.source) :
    ∃ D : E ≃ₘ[ℝ] E, EqOn D e (closedBall 0 r) := by
  obtain ⟨k,L,_,H,hk,_,_,_,_,_,endH⟩ := straighten_parametrized_chart_disk e se si hr inside
  let B := (ConfinedDilation.frame (0:E) k hk).trans
    (SmoothLocalAffineStraightening.affineDiffeomorph (e 0) L)
  refine ⟨B.trans (H 1).symm,?_⟩
  intro x hx
  apply (H 1).injective
  change H 1 ((H 1).symm (B x)) = H 1 (e x)
  rw [(H 1).apply_symm_apply,endH x hx]
  change e 0 + L (0 + k • x) = _
  rw [zero_add]

/-- No extension hypothesis on the original closed disk is needed on
any proper concentric subdisk. -/
theorem extend_parametrized_subdisk [NeZero m] (F : SmoothDiskEmbedding m)
    {r : ℝ} (hr : 0 < r) (small : r < 1) :
    ∃ D : E ≃ₘ[ℝ] E, EqOn D F.ambientMap (closedBall 0 r) :=
  extend_parametrized_chart_disk F.interiorChart F.contDiffOn_interiorChart
    F.contDiffOn_interiorChart_symm hr (F.closedBall_subset_interiorChart_source small)

/-- Normalize a parametrized attaching disk to any prescribed scale. The
only freedom in the terminal parametrization is a single orthogonal map. -/
theorem place_parametrized_chart_disk [NeZero m] (e : OpenPartialHomeomorph E E)
    (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target)
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (inside : closedBall 0 r ⊆ e.source) :
    ∃ (O : E ≃ₗᵢ[ℝ] E) (K : Set E) (H : ℝ → E ≃ₘ[ℝ] E), IsCompact K ∧
      ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧ (∀ x, H 0 x = x) ∧
      (∀ t ∈ Icc (0:ℝ) 1, EqOn (H t) id Kᶜ) ∧
      ∀ x ∈ closedBall 0 r, H 1 (e x) = q • O x := by
  obtain ⟨k,L,_,J,hk,_,_,sJ,startJ,_,endJ⟩ := straighten_parametrized_chart_disk e se si hr inside
  have orient : ∃ O : E ≃ₗᵢ[ℝ] E, 0 < LinearMap.det (L.symm.trans O.toContinuousLinearEquiv).toLinearMap := by
    by_cases h : 0 < LinearMap.det L.symm.toLinearMap
    · exact ⟨LinearIsometryEquiv.refl ℝ E,h⟩
    · obtain ⟨O,detO⟩ := BridgeFrame.transverse_reflection (V:=E)
      refine ⟨O,?_⟩
      change 0 < LinearMap.det (O.toLinearMap.comp L.symm.toLinearMap)
      rw [LinearMap.det_comp,detO]
      have neg := lt_of_le_of_ne (le_of_not_gt h) L.symm.toLinearEquiv.isUnit_det'.ne_zero
      linarith
  obtain ⟨O,pos⟩ := orient
  obtain ⟨D,sD,startD,endD⟩ := BridgeFrame.smooth_positive_linear_path _ pos
  let b (t : ℝ) := Real.exp (t * Real.log (q/k))
  have sb : ContDiff ℝ ∞ b := Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)
  let path (t : ℝ) := (((J t).trans (ConfinedDilation.frame (-(t • e 0)) 1 zero_lt_one)).trans
    (D t).toDiffeomorph).trans (ConfinedDilation.frame (0:E) (b t) (Real.exp_pos _))
  have act (t : ℝ) (y : E) : path t y = b t • D t (J t y - t • e 0) := by
    change 0 + b t • D t (-(t • e 0) + (1:ℝ) • J t y) = _
    rw [zero_add,one_smul,add_comm,sub_eq_add_neg]
  have smooth : ContDiff ℝ ∞ (fun z : ℝ × E => path z.1 z.2) := by
    simp only [act]
    exact (sb.comp contDiff_fst).smul ((sD.comp contDiff_fst).clm_apply
      (sJ.sub (contDiff_fst.smul contDiff_const)))
  have start (x : E) : path 0 x = x := by simp [act,b,startJ,startD]
  have compact := (isCompact_closedBall (0:E) r).image_of_continuousOn (e.continuousOn.mono inside)
  obtain ⟨H,K,cK,sH,startH,track⟩ := supported_compact_track path smooth start compact
  refine ⟨O,K,H,cK,sH,startH,fun t ht => (track t ht).1,?_⟩
  intro x hx
  rw [(track 1 ⟨zero_le_one,le_rfl⟩).2 ⟨x,hx,rfl⟩,act,endJ x hx,one_smul,
    add_sub_cancel_left,endD]
  change Real.exp (1 * Real.log (q/k)) • O (L.symm (L (k • x))) = _
  rw [one_mul,Real.exp_log (div_pos hq hk),L.symm_apply_apply,map_smul,smul_smul,
    div_mul_cancel₀ _ hk.ne']

end ExtendibilityPaper.SectionNine.BridgeSpine

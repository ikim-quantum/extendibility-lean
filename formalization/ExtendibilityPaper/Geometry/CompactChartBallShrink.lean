import ExtendibilityPaper.Geometry.CompactRadialShrink
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Algebra.Support

/-!
# A compactly supported shrink of both chart coordinates

Weighted Euclidean coordinates put the entire central closed unit disk
strictly inside one fixed open neighborhood on which the motion is exact
dilation. The motion is supported in a compact cylinder strictly inside
the normal strip. The same neighborhood works for every positive shrink.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.CompactChartBallShrink

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R : ℝ} (hR : 0 < R)

private def coordinateScale : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toFun p := ((1/2 : ℝ) • p.1, (4/R) * p.2)
  invFun p := ((2 : ℝ) • p.1, (R/4) * p.2)
  map_add' p q := by ext <;> simp [smul_add, mul_add]
  map_smul' c p := by ext <;> simp [smul_smul, mul_comm, mul_assoc]
  left_inv p := by
    ext
    · norm_num [smul_smul]
    · dsimp
      field_simp
  right_inv p := by
    ext
    · norm_num [smul_smul]
    · dsimp
      field_simp
  continuous_toFun := (continuous_const.smul continuous_fst).prodMk
    (continuous_const.mul continuous_snd)
  continuous_invFun := (continuous_const.smul continuous_fst).prodMk
    (continuous_const.mul continuous_snd)

/-- The actual weighted coordinate equivalence, retaining both coordinates. -/
def coordinateEquiv : (E × ℝ) ≃L[ℝ] WithLp 2 (E × ℝ) :=
  (coordinateScale hR).trans (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm

@[simp] theorem coordinateEquiv_apply (p : E × ℝ) :
    coordinateEquiv hR p = WithLp.toLp 2 ((1/2 : ℝ) • p.1, (4/R)*p.2) := rfl

@[simp] theorem coordinateEquiv_symm_apply (p : WithLp 2 (E × ℝ)) :
    (coordinateEquiv hR).symm p = ((2 : ℝ) • p.fst, (R/4)*p.snd) := rfl

/-- The fixed compact support cylinder. -/
def supportBox (R : ℝ) : Set (E × ℝ) := closedBall 0 4 ×ˢ Icc (-R/2) (R/2)

theorem norm_coordinateEquiv_horizontal (v : E) :
    ‖coordinateEquiv hR (v,0)‖ = ‖v‖ / 2 := by
  simp only [coordinateEquiv_apply, mul_zero, WithLp.norm_toLp_fst, norm_smul,
    Real.norm_eq_abs]
  norm_num
  ring

theorem horizontal_norm_le_coordinate (p : E × ℝ) :
    ‖p.1‖ / 2 ≤ ‖coordinateEquiv hR p‖ := by
  have hh := WithLp.norm_fst_le E (coordinateEquiv hR p)
  simpa [coordinateEquiv_apply, norm_smul, Real.norm_eq_abs, div_eq_mul_inv,
    mul_comm] using hh

theorem vertical_norm_le_coordinate (p : E × ℝ) :
    (4/R) * |p.2| ≤ ‖coordinateEquiv hR p‖ := by
  have hh := WithLp.norm_snd_le E (coordinateEquiv hR p)
  simpa [coordinateEquiv_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hR,
    abs_of_pos (div_pos (by norm_num : (0:ℝ)<4) hR)] using hh

theorem coordinate_norm_large_of_not_mem {p : E × ℝ}
    (hp : p ∉ supportBox (E:=E) R) : 2 ≤ ‖coordinateEquiv hR p‖ := by
  by_contra hn
  have hn' : ‖coordinateEquiv hR p‖ < 2 := lt_of_not_ge hn
  apply hp
  refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · linarith [horizontal_norm_le_coordinate hR p]
  · have ht : |p.2| < R/2 := by
      have hh := vertical_norm_le_coordinate hR p
      have hm := (div_lt_iff₀ hR).mp
        (show 4 * |p.2| / R < 2 by
          calc 4 * |p.2| / R = (4/R)*|p.2| := by ring
               _ < 2 := hh.trans_lt hn')
      linarith
    simpa only [neg_div, mem_Icc] using abs_le.mp ht.le

include hR in
omit [InnerProductSpace ℝ E] in
theorem supportBox_subset_strip :
    supportBox (E:=E) R ⊆ {p : E × ℝ | |p.2| < R} := by
  intro p hp
  change |p.2| < R
  have hh : |p.2| ≤ R/2 := abs_le.mpr (by simpa only [neg_div, mem_Icc] using hp.2)
  linarith

/-- This open neighborhood of the full central closed disk is independent
of the final shrink parameter. -/
def shrinkNeighborhood : Set (E × ℝ) := (coordinateEquiv hR) ⁻¹' ball 0 1

theorem isOpen_shrinkNeighborhood : IsOpen (shrinkNeighborhood (E:=E) hR) :=
  isOpen_ball.preimage (coordinateEquiv hR).continuous

theorem centralDisk_subset_shrinkNeighborhood :
    closedBall (0:E) 1 ×ˢ ({0} : Set ℝ) ⊆ shrinkNeighborhood hR := by
  rintro ⟨v,t⟩ ⟨hv,ht⟩
  have ht0 : t=0 := ht
  subst t
  change coordinateEquiv hR (v,0) ∈ ball 0 1
  rw [mem_ball_zero_iff,norm_coordinateEquiv_horizontal]
  have hv' := mem_closedBall_zero_iff.mp hv
  linarith

theorem shrinkNeighborhood_subset_supportBox :
    shrinkNeighborhood (E:=E) hR ⊆ supportBox R := by
  intro p hp
  have hn : ‖coordinateEquiv hR p‖ < 1 := mem_ball_zero_iff.mp hp
  by_contra hpK
  have hh := coordinate_norm_large_of_not_mem hR hpK
  linarith

theorem shrinkNeighborhood_subset_strip :
    shrinkNeighborhood (E:=E) hR ⊆ {p : E × ℝ | |p.2| < R} :=
  (shrinkNeighborhood_subset_supportBox hR).trans (supportBox_subset_strip hR)

theorem norm_le_of_mem_shrinkNeighborhood {p : E × ℝ} (hp : p ∈ shrinkNeighborhood hR) :
    ‖p‖ ≤ max 4 (R/2) := by
  have hb := shrinkNeighborhood_subset_supportBox hR hp
  apply norm_prod_le_iff.mpr
  constructor
  · exact (mem_closedBall_zero_iff.mp hb.1).trans (le_max_left _ _)
  · rw [Real.norm_eq_abs]
    exact (abs_le.mpr (by simpa only [neg_div, mem_Icc] using hb.2)).trans (le_max_right _ _)

/-- The entire same neighborhood contracts uniformly into any given ball. -/
theorem exists_small_dilation {η : ℝ} (hη : 0 < η) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧
      ∀ p ∈ shrinkNeighborhood (E:=E) hR, ‖k • p‖ < η := by
  let M : ℝ := max 4 (R/2)
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hM1 : 0 < M+1 := by linarith
  obtain ⟨k,hk,hklt⟩ := exists_between
    (show 0 < min 1 (η/(M+1)) from lt_min (by norm_num) (div_pos hη hM1))
  refine ⟨k,hk,(hklt.trans_le (min_le_left _ _)).le,?_⟩
  intro p hp
  have hnorm : ‖p‖ ≤ M := norm_le_of_mem_shrinkNeighborhood hR hp
  have hkm : k*(M+1) < η := (lt_div_iff₀ hM1).mp (hklt.trans_le (min_le_right _ _))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
  calc k * ‖p‖ ≤ k*M := mul_le_mul_of_nonneg_left hnorm hk.le
       _ < η := by nlinarith

/-- The forward formula is defined smoothly even outside the invertible
parameter range. -/
def shrinkMap (k : ℝ) (p : E × ℝ) : E × ℝ :=
  (coordinateEquiv hR).symm (CompactRadialShrink.radialMap k (coordinateEquiv hR p))

theorem contDiff_shrinkMap_joint :
    ContDiff ℝ ∞ (fun kp : ℝ × (E × ℝ) => shrinkMap hR kp.1 kp.2) := by
  have hQ : ContDiff ℝ ∞ (coordinateEquiv (E:=E) hR) :=
    (coordinateEquiv (E:=E) hR).toContinuousLinearMap.contDiff
  have hI : ContDiff ℝ ∞ (coordinateEquiv (E:=E) hR).symm :=
    (coordinateEquiv (E:=E) hR).symm.toContinuousLinearMap.contDiff
  simpa only [Function.comp_def, shrinkMap] using hI.comp
    (CompactRadialShrink.contDiff_radialMap_joint.comp
      (contDiff_fst.prodMk (hQ.comp contDiff_snd)))

theorem shrinkMap_small (k : ℝ) {p : E × ℝ} (hp : ‖coordinateEquiv hR p‖ ≤ 1) :
    shrinkMap hR k p = k • p := by
  rw [shrinkMap,CompactRadialShrink.radialMap_small k hp,map_smul,
    ContinuousLinearEquiv.symm_apply_apply]

theorem shrinkMap_fixed (k : ℝ) {p : E × ℝ} (hp : p ∉ supportBox (E:=E) R) :
    shrinkMap hR k p = p := by
  rw [shrinkMap,CompactRadialShrink.radialMap_large k (coordinate_norm_large_of_not_mem hR hp),
    ContinuousLinearEquiv.symm_apply_apply]

variable [FiniteDimensional ℝ E]
variable {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)

/-- The actual smooth diffeomorphism obtained by conjugation by Q. -/
def diffeomorph : (E × ℝ) ≃ₘ[ℝ] (E × ℝ) :=
  (coordinateEquiv hR).toDiffeomorph.trans
    ((CompactRadialShrink.diffeomorph (E:=WithLp 2 (E × ℝ)) hk hk1).trans
      (coordinateEquiv hR).symm.toDiffeomorph)

@[simp] theorem diffeomorph_apply (p : E × ℝ) :
    diffeomorph hR hk hk1 p = shrinkMap hR k p := by
  change (coordinateEquiv hR).symm
    (CompactRadialShrink.diffeomorph hk hk1 (coordinateEquiv hR p)) = _
  rw [CompactRadialShrink.diffeomorph_apply]
  rfl

theorem diffeomorph_symm_apply (p : E × ℝ) :
    (diffeomorph hR hk hk1).symm p = (coordinateEquiv hR).symm
      ((CompactRadialShrink.diffeomorph hk hk1).symm (coordinateEquiv hR p)) := rfl

theorem diffeomorph_small {p : E × ℝ} (hp : ‖coordinateEquiv hR p‖ ≤ 1) :
    diffeomorph hR hk hk1 p = k • p := by
  rw [diffeomorph_apply,shrinkMap_small hR k hp]

theorem diffeomorph_on_shrinkNeighborhood {p : E × ℝ} (hp : p ∈ shrinkNeighborhood hR) :
    diffeomorph hR hk hk1 p = k • p :=
  diffeomorph_small hR hk hk1 (mem_ball_zero_iff.mp hp).le

theorem diffeomorph_central {v : E} (hv : ‖v‖ ≤ 1) :
    diffeomorph hR hk hk1 (v,0) = (k • v,0) := by
  have hp : ‖coordinateEquiv hR (v,0)‖ ≤ 1 := by
    rw [norm_coordinateEquiv_horizontal]
    linarith
  simpa using diffeomorph_small hR hk hk1 hp

theorem diffeomorph_fixed {p : E × ℝ} (hp : p ∉ supportBox (E:=E) R) :
    diffeomorph hR hk hk1 p = p := by
  rw [diffeomorph_apply,shrinkMap_fixed hR k hp]

theorem diffeomorph_symm_fixed {p : E × ℝ} (hp : p ∉ supportBox (E:=E) R) :
    (diffeomorph hR hk hk1).symm p = p := by
  apply (diffeomorph hR hk hk1).injective
  change diffeomorph hR hk hk1 ((diffeomorph hR hk hk1).symm p) =
    diffeomorph hR hk hk1 p
  rw [Diffeomorph.apply_symm_apply,diffeomorph_fixed hR hk hk1 hp]

theorem isCompact_supportBox : IsCompact (supportBox (E:=E) R) :=
  (isCompact_closedBall (0:E) 4).prod isCompact_Icc

theorem isBounded_shrinkNeighborhood : Bornology.IsBounded (shrinkNeighborhood (E:=E) hR) :=
  (isCompact_supportBox (E:=E) (R:=R)).isBounded.subset (shrinkNeighborhood_subset_supportBox hR)

theorem diffeomorph_tsupport_subset :
    tsupport (fun p => diffeomorph (E:=E) hR hk hk1 p - p) ⊆ supportBox R := by
  apply closure_minimal _ (isCompact_supportBox (E:=E) (R:=R)).isClosed
  intro p hp
  by_contra hpK
  have hh := diffeomorph_fixed hR hk hk1 hpK
  exact hp (sub_eq_zero.mpr hh)

end ExtendibilityPaper.Geometry.CompactChartBallShrink

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.CompactChartBallShrink.coordinateEquiv,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.coordinateEquiv_apply,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.coordinateEquiv_symm_apply,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.coordinate_norm_large_of_not_mem,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.supportBox_subset_strip,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.isOpen_shrinkNeighborhood,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.centralDisk_subset_shrinkNeighborhood,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.shrinkNeighborhood_subset_supportBox,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.shrinkNeighborhood_subset_strip,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.norm_le_of_mem_shrinkNeighborhood,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.exists_small_dilation,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.contDiff_shrinkMap_joint,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.shrinkMap_small,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.diffeomorph,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.diffeomorph_apply,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.diffeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.diffeomorph_small,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.diffeomorph_on_shrinkNeighborhood,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.diffeomorph_central,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.diffeomorph_fixed,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.diffeomorph_symm_fixed,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.isCompact_supportBox,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.isBounded_shrinkNeighborhood,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.diffeomorph_tsupport_subset] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

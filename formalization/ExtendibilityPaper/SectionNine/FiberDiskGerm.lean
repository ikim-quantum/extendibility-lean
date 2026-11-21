import ExtendibilityPaper.SectionNine.FiberTubeHomotopy
import ExtendibilityPaper.Geometry.SmoothDiskInteriorSupportedMotion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The central germ of a raw embedded disk gives a controlled
straightening through embeddings on a small material ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeDisk
open Geometry
variable {d : ℕ} [NeZero d]

private def bump : ContDiffBump (0 : Ambient d) where
  rIn := 1/4
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def clamp (x : Ambient d) : Ambient d := bump x • x

omit [NeZero d] in
private theorem clamp_mem_ball (x : Ambient d) : clamp x ∈ ball 0 1 := by
  by_cases h : ‖x‖<1/2
  · rw [mem_ball_zero_iff,clamp,norm_smul,Real.norm_eq_abs,abs_of_nonneg bump.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) bump.le_one).trans_lt (by linarith)
  · rw [clamp,bump.zero_of_le_dist (by simpa [bump] using not_lt.mp h),zero_smul]
    exact mem_ball_self (by norm_num)

omit [NeZero d] in
private theorem clamp_eq {x : Ambient d} (h : ‖x‖≤1/4) : clamp x=x := by
  rw [clamp,bump.one_of_mem_closedBall (by simpa [bump] using h),one_smul]

def germ (F : SmoothDiskEmbedding d) (x : Ambient d) : Ambient d := F.ambientMap (clamp x)

theorem germ_smooth (F : SmoothDiskEmbedding d) : ContDiff ℝ ∞ (germ F) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (F.contDiffAt_ambientMap_interior (clamp_mem_ball x)).comp x
    (bump.contDiff.smul contDiff_id).contDiffAt

theorem germ_agrees (F : SmoothDiskEmbedding d) {x : Ambient d} (hx : ‖x‖≤1/4) :
    germ F x=F.ambientMap x := by rw [germ,clamp_eq hx]

theorem germ_eventually_agrees (F : SmoothDiskEmbedding d) {x : Ambient d} (hx : ‖x‖<1/4) :
    germ F =ᶠ[𝓝 x] F.ambientMap := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  exact germ_agrees F hy.le

theorem germ_injective (F : SmoothDiskEmbedding d) :
    InjOn (germ F) (closedBall 0 (1/4)) := by
  intro x hx y hy hxy
  rw [germ_agrees F (by simpa using hx),germ_agrees F (by simpa using hy)] at hxy
  exact F.ambientMap_injOn (closedBall_subset_closedBall (by norm_num) hx)
    (closedBall_subset_closedBall (by norm_num) hy) hxy

theorem germ_derivative (F : SmoothDiskEmbedding d) {x : Ambient d} (hx : ‖x‖<1/4) :
    ∃ A : Ambient d ≃L[ℝ] Ambient d, HasFDerivAt (germ F) A.toContinuousLinearMap x := by
  obtain ⟨A,hA⟩ := F.exists_ambientMap_interior_derivative_equiv (x:=x) (by
    rw [mem_ball_zero_iff]; linarith)
  exact ⟨A,hA.congr_of_eventuallyEq (germ_eventually_agrees F hx)⟩

omit [NeZero d] in
private theorem smul_norm_le (t : I) (x : Ambient d) : ‖t.val • x‖≤‖x‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.property.2

theorem straighten_injective (F : SmoothDiskEmbedding d) (t : I) :
    InjOn (BridgeTube.straighten (germ F) t) (closedBall 0 (1/4)) := by
  intro x hx y hy he
  by_cases ht : (t:ℝ)=0
  · rw [ht,BridgeTube.straighten_zero,BridgeTube.straighten_zero] at he
    obtain ⟨A,hA⟩ := germ_derivative F (x:=0) (by norm_num)
    rw [hA.fderiv] at he
    apply A.injective
    exact add_left_cancel he
  · simp only [BridgeTube.straighten_of_ne (germ_smooth F) ht] at he
    have hg := sub_left_inj.mp (smul_right_injective (Ambient d) (inv_ne_zero ht) (add_left_cancel he))
    apply smul_right_injective (Ambient d) ht
    apply germ_injective F _ _ hg
    · rw [mem_closedBall_zero_iff] at hx ⊢
      exact (smul_norm_le t x).trans hx
    · rw [mem_closedBall_zero_iff] at hy ⊢
      exact (smul_norm_le t y).trans hy

theorem straighten_regular (F : SmoothDiskEmbedding d) (t : I) {x : Ambient d} (hx : ‖x‖<1/4) :
    Function.Bijective (fderiv ℝ (BridgeTube.straighten (germ F) t) x) := by
  rw [(BridgeTube.derivative (germ_smooth F) _ _).fderiv]
  obtain ⟨A,hA⟩ := germ_derivative F ((smul_norm_le t x).trans_lt hx)
  rw [hA.fderiv]
  exact A.bijective

private theorem uniform_enclosure {E Y : Type*} [NormedAddCommGroup E] [TopologicalSpace Y]
    {H : I×E→Y} (hH : Continuous H) {S : Set Y} (hS : IsOpen S) (h0 : ∀ t : I, H (t,0)∈S) :
    ∃ r : ℝ, 0<r ∧ r<1/4 ∧ ∀ t : I, ∀ (x : E), x∈closedBall 0 r → H (t,x)∈S := by
  have hsub : (univ : Set I) ×ˢ ({0} : Set E) ⊆ H ⁻¹' S := by
    rintro ⟨t,x⟩ ⟨_,hx⟩
    have he : x=0 := hx
    subst x
    exact h0 t
  obtain ⟨_,V,_,hV,ht,hv,hprod⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hS.preimage hH) hsub
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hv (mem_singleton 0)))
  let r := min (ε/2) (1/8)
  have hsmall : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨r,lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro t x hx
  exact hprod ⟨ht (mem_univ t),hball (closedBall_subset_ball hsmall hx)⟩

/-- The full straightening of a sufficiently small disk stays in its
original physical interior. The same bound works for every moment of the
regular homotopy. -/
theorem straighten_enclosure (F : SmoothDiskEmbedding d) :
    ∃ r : ℝ, 0<r ∧ r<1/4 ∧ ∀ t : I, ∀ x : Ambient d, x∈closedBall 0 r →
      BridgeTube.straighten (germ F) t x ∈ interior F.image := by
  let H (z : I×Ambient d) := BridgeTube.straighten (germ F) z.1 z.2
  have hreal : Continuous (fun z : ℝ×Ambient d => BridgeTube.straighten (germ F) z.1 z.2) :=
    BridgeTube.continuous_straighten (E:=Ambient d) (F:=Ambient d) (g:=germ F) (germ_smooth F)
  have hpar : Continuous (fun z : I×Ambient d => ((z.1:ℝ),z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hjoin := hreal.comp hpar
  have hH : Continuous H := hjoin
  refine uniform_enclosure (H:=H) (S:=interior F.image) hH isOpen_interior ?_
  intro t
  have hg : germ F 0 = F.ambientMap 0 := germ_agrees F (by norm_num)
  have he : H (t,0) = F.ambientMap 0 := by
    dsimp only [H,BridgeTube.straighten]
    simp only [map_zero,intervalIntegral.integral_zero,add_zero,hg]
  rw [he,←F.ambientMap_image_ball]
  exact ⟨0,mem_ball_self (by norm_num),rfl⟩

end ExtendibilityPaper.SectionNine.BridgeDisk

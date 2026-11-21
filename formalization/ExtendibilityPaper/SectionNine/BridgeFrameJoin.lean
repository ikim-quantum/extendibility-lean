import ExtendibilityPaper.SectionNine.BridgeFrameAssembly

/-! Smooth chronological concatenation on a fixed bridge material source.
A shared constant interval preserves the entire closed, marked interface. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

def firstJoinClock (t : ℝ) := Real.smoothTransition (3*t)
def lastJoinClock (t : ℝ) := Real.smoothTransition (3*t-2)
def joinedMaterialPath (p q : ℝ → ImmersedRegion d M N) (t : ℝ) :=
  if t≤1/2 then p (firstJoinClock t) else q (lastJoinClock t)

theorem smooth_joinedMaterialPath (p q : ℝ → ImmersedRegion d M N)
    (hp : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (p z.1).map z.2))
    (hq : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (q z.1).map z.2))
    (hseam : ∀ x, (p 1).map x=(q 0).map x) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (joinedMaterialPath p q z.1).map z.2) := by
  let a := firstJoinClock
  let b := lastJoinClock
  let r := joinedMaterialPath p q
  have ha : ContDiff ℝ ∞ a := by change ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (3*t)); fun_prop
  have hb : ContDiff ℝ ∞ b := by change ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (3*t-2)); fun_prop
  have hpa := hp.comp ((ha.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hqb := hq.comp ((hb.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  rintro ⟨t,x⟩
  by_cases ht : t<2/3
  · apply (hpa (t,x)).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt (gt_mem_nhds ht)] with z hz
    change z.1<2/3 at hz
    change (r z.1).map z.2=(p (a z.1)).map z.2
    rw [show r z.1=if z.1≤1/2 then p (a z.1) else q (b z.1) from rfl]
    split_ifs with ha'
    · rfl
    · rw [show a z.1=1 from Real.smoothTransition.one_of_one_le (by linarith),
        show b z.1=0 from Real.smoothTransition.zero_of_nonpos (by linarith),hseam]
  · have ht' : 1/3<t := by linarith
    apply (hqb (t,x)).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt (lt_mem_nhds ht')] with z hz
    change 1/3<z.1 at hz
    change (r z.1).map z.2=(q (b z.1)).map z.2
    rw [show r z.1=if z.1≤1/2 then p (a z.1) else q (b z.1) from rfl]
    split_ifs with ha'
    · rw [show a z.1=1 from Real.smoothTransition.one_of_one_le (by linarith),
        show b z.1=0 from Real.smoothTransition.zero_of_nonpos (by linarith),hseam]
    · rfl

/-- Concatenate two real-time material paths without imposing derivative
matching at their common endpoint. Every resulting slice is an original
slice at a time in the closed unit interval. -/
theorem join_material_paths (p q : ℝ → ImmersedRegion d M N)
    (hp : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (p z.1).map z.2))
    (hq : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (q z.1).map z.2))
    (hseam : ∀ x, (p 1).map x=(q 0).map x) :
    ∃ r : ℝ → ImmersedRegion d M N,
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (r z.1).map z.2) ∧
      r 0=p 0 ∧ r 1=q 1 ∧ ∀ t, ∃ s∈Icc (0:ℝ) 1, r t=p s ∨ r t=q s := by
  refine ⟨joinedMaterialPath p q,smooth_joinedMaterialPath p q hp hq hseam,
    by norm_num [joinedMaterialPath,firstJoinClock],by norm_num [joinedMaterialPath,lastJoinClock],?_⟩
  intro t
  by_cases ht : t≤1/2
  · exact ⟨firstJoinClock t,⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,Or.inl (ite_eq_left ht)⟩
  · exact ⟨lastJoinClock t,⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,Or.inr (ite_eq_right ht)⟩

end ExtendibilityPaper.SectionNine.BridgeFrame

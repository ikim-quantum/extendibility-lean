import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-! A local obstruction to identifying two independently rounded marked
rims. A boundary-preserving smooth change of chart with smooth inverse
cannot change their relative contact with the marked half-plane
from exp(-1/x) to exp(-1/x³). -/
noncomputable section
open Set Metric Function Filter Topology
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
namespace RimContact

def slow (x : ℝ) := expNegInvGlue x
def fast (x : ℝ) := expNegInvGlue (x^3)
def edge (x : ℝ) : ℝ × ℝ := (x,slow x)

theorem smooth_slow : ContDiff ℝ ∞ slow := expNegInvGlue.contDiff
theorem smooth_fast : ContDiff ℝ ∞ fast := expNegInvGlue.contDiff.comp (contDiff_id.pow 3)

private theorem slow_le (x : ℝ) (hx : 0<x) : slow x≤x := by
  rw [slow,expNegInvGlue,ite_eq_right hx.not_ge,Real.exp_neg]
  have H : x⁻¹≤Real.exp x⁻¹ := by linarith [Real.add_one_le_exp x⁻¹]
  simpa using inv_anti₀ (inv_pos.mpr hx) H

private theorem slow_half (x : ℝ) (hx : 0<x) : slow (x/2)=slow x*slow x := by
  rw [slow,expNegInvGlue,ite_eq_right (half_pos hx).not_ge,slow,expNegInvGlue,ite_eq_right hx.not_ge,←Real.exp_add]
  congr 1; field_simp; ring

theorem small_gap (C D : ℝ) (c : 0<C) (d : 0<D) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, D*fast (C*x)<slow x := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : (0:ℝ)<(C^3)⁻¹)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (inv_pos.mpr d))] with x x₀ h₁ h₂ h₃
  change 0<x at x₀
  change x<(C^3)⁻¹ at h₁
  change x<1/2 at h₂
  change x<D⁻¹ at h₃
  have hcx : C^3*x<1 := by simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0<C^3)).mp (show x<1/C^3 by simpa only [one_div] using h₁)
  have hdx : D*x<1 := by simpa [mul_comm] using (lt_div_iff₀ d).mp (show x<1/D by simpa only [one_div] using h₃)
  have scal : (C*x)^3≤x/2 := by
    have u := mul_le_mul_of_nonneg_right hcx.le x₀.le
    have v := mul_le_mul_of_nonneg_right (u.trans (by simpa using h₂.le)) x₀.le
    nlinarith
  have small : fast (C*x)≤slow (x/2) := expNegInvGlue.monotone scal
  rw [slow_half x x₀] at small
  calc
    D*fast (C*x) ≤ D*(slow x*slow x) := mul_le_mul_of_nonneg_left small d.le
    _ = (D*slow x)*slow x := by ring
    _ < slow x := mul_lt_of_lt_one_left (expNegInvGlue.pos_of_pos x₀)
      ((mul_le_mul_of_nonneg_left (slow_le _ x₀) d.le).trans_lt hdx)

theorem fst_le_dist (z : ℝ × ℝ) : z.1≤dist z 0 := by
  calc z.1 ≤ |z.1| := le_abs_self _
       _ = dist z.1 (0:ℝ) := by simp [Real.dist_eq]
       _ ≤ dist z 0 := le_max_left _ _

/-- A source-alignment germ at the origin, expressed in local planar
coordinates, must preserve both its true boundary and the marked cap side.
These two explicit smooth graph germs admit no such regular alignment. -/
theorem incompatible_graph_germs (F G : ℝ × ℝ → ℝ × ℝ)
    (hF : ContDiffAt ℝ 1 F 0) (hG : ContDiffAt ℝ 1 G 0) (h₀ : F 0=0)
    (boundary : ∀ᶠ x in 𝓝[>] 0, (F (edge x)).2=fast ((F (edge x)).1))
    (inverse : ∀ᶠ x in 𝓝[>] 0, G (F (edge x))=edge x)
    (cap : ∀ᶠ t : ℝ in 𝓝 0, (G (t,0)).2≤0) : False := by
  obtain ⟨K,U,hU,k⟩ := hF.exists_lipschitzOnWith
  obtain ⟨L,V,hV,l⟩ := hG.exists_lipschitzOnWith
  let q (x : ℝ) := F (edge x)
  let π (x : ℝ) := ((q x).1,(0:ℝ))
  have ne : Tendsto edge (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous edge := continuous_id.prodMk smooth_slow.continuous
    have he : edge 0=0 := Prod.ext rfl expNegInvGlue.zero
    have t : Tendsto edge (𝓝[>] 0) (𝓝 (edge 0)) := (hc.continuousAt (x:=0)).continuousWithinAt
    rwa [he] at t
  have nq : Tendsto q (𝓝[>] 0) (𝓝 0) := (h₀ ▸ hF.continuousAt.tendsto).comp ne
  have nfst : Tendsto (fun x => (q x).1) (𝓝[>] 0) (𝓝 0) := continuous_fst.continuousAt.tendsto.comp nq
  have nπ : Tendsto π (𝓝[>] 0) (𝓝 0) := nfst.prodMk_nhds tendsto_const_nhds
  have k₀ : 0<(K:ℝ)+1 := by positivity
  have l₀ : 0<(L:ℝ)+1 := by positivity
  have impossible : ∀ᶠ x : ℝ in 𝓝[>] 0, False := by
    filter_upwards [self_mem_nhdsWithin,ne hU,nq hV,nπ hV,nfst cap,boundary,inverse,small_gap _ _ k₀ l₀] with x hx hu hv hv' hc hb hi hs
    change 0<x at hx
    have he : dist (edge x) 0=x := by
      change max (dist x (0:ℝ)) (dist (slow x) 0)=x
      have sn : 0≤slow x := expNegInvGlue.nonneg x
      rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg hx.le,abs_of_nonneg sn,max_eq_left (slow_le x hx)]
    have fo := k.dist_le_mul (x:=edge x) (y:=0) hu (mem_of_mem_nhds hU)
    rw [h₀,he] at fo
    have up : (q x).1≤((K:ℝ)+1)*x := (fst_le_dist (q x)).trans (fo.trans (by linarith))
    have nf : fast ((q x).1)≤fast (((K:ℝ)+1)*x) := expNegInvGlue.monotone ((Odd.strictMono_pow (by decide : Odd 3)).monotone up)
    have ng : 0≤(q x).2 := hb ▸ expNegInvGlue.nonneg _
    have ed : dist (q x) (π x)=(q x).2 := by
      change max (dist (q x).1 (q x).1) (dist (q x).2 0)=_
      simp [Real.dist_eq,abs_of_nonneg ng,ng]
    have bo := l.dist_le_mul (x:=q x) (y:=π x) hv hv'
    rw [show G (q x)=edge x from hi,ed] at bo
    change (G (π x)).2≤0 at hc
    have lo : slow x≤dist (edge x) (G (π x)) := by
      apply le_trans _ (le_max_right _ _ : dist (edge x).2 (G (π x)).2≤dist (edge x) (G (π x)))
      change slow x≤|slow x-(G (π x)).2|
      exact (by linarith : slow x≤slow x-(G (π x)).2).trans (le_abs_self _)
    have rhs := (mul_le_mul_of_nonneg_left nf L.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (expNegInvGlue.nonneg _))
    have b : slow x≤((L:ℝ)+1)*fast (((K:ℝ)+1)*x) := (lo.trans bo).trans (by simpa only [q,hb] using rhs)
    exact (not_lt_of_ge b) hs
  exact impossible.exists.choose_spec

end RimContact
end ExtendibilityPaper.SectionNine.BridgeFrame

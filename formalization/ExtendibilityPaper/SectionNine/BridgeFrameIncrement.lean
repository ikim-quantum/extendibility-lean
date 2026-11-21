import ExtendibilityPaper.SectionNine.BridgeFrameRotation
import ExtendibilityPaper.Geometry.SmoothNearIdentity
import Mathlib.Topology.MetricSpace.Thickening

/-! Short, smoothly parameterized ambient increments close to the identity on
the diagonal and supported in a fixed ball are global diffeomorphisms. The
derivative bound is uniform over the parameter interval and all of space. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold NNReal
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform small-time localization; the maps are only required to be the
identity when the two times agree or the spatial point is outside the support. -/
theorem near_diagonal_diffeomorphism (G : ℝ → ℝ → E → E)
    (hG : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => G z.1.1 z.1.2 z.2))
    (hdiag : ∀ a x, G a a x=x) (R : ℝ) (hfix : ∀ a b x, R<‖x‖ → G a b x=x) :
    ∃ δ>0, ∀ a∈Icc (-2:ℝ) 2, ∀ b, |b-a|≤δ → ∃ e : E ≃ₘ[ℝ] E, ∀ x, e x=G a b x := by
  let Δ (z : ℝ × ℝ) (x : E) := G z.1 z.2 x-x
  have hs : ContDiff ℝ ∞ (Function.uncurry Δ) := hG.sub contDiff_snd
  let D (z : (ℝ × ℝ) × E) := fderiv ℝ (Δ z.1) z.2
  have hd : ContDiff ℝ ∞ D := by
    have hh : ContDiff ℝ ∞ (fun z : ((ℝ × ℝ) × E) × E => Δ z.1.1 z.2) :=
      hs.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact hh.fderiv contDiff_snd (by simp)
  let K := (fun z : ℝ × E => ((z.1,z.1),z.2)) '' (Icc (-2:ℝ) 2 ×ˢ closedBall (0:E) R)
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).image
    ((continuous_fst.prodMk continuous_fst).prodMk continuous_snd)
  have hsub : K ⊆ {z | ‖D z‖<1/2} := by
    rintro _ ⟨⟨t,x⟩,_,rfl⟩
    have he : Δ (t,t)=fun _ => 0 := funext (fun y => by simp [Δ,hdiag])
    change ‖fderiv ℝ (Δ (t,t)) x‖<1/2
    rw [he,fderiv_fun_const]
    norm_num
  obtain ⟨δ,hδ,hδsub⟩ := hK.exists_cthickening_subset_open (isOpen_lt hd.continuous.norm continuous_const) hsub
  refine ⟨δ,hδ,?_⟩
  intro a ha b hab
  have hbound (x : E) : ‖fderiv ℝ (Δ (a,b)) x‖ ≤ 1/2 := by
    by_cases hx : ‖x‖≤R
    · refine le_of_lt (hδsub (mem_cthickening_of_dist_le ((a,b),x) ((a,a),x) _ K
        ⟨(a,x),⟨ha,by simpa using hx⟩,rfl⟩ ?_))
      simpa [Prod.dist_eq,Real.dist_eq,abs_nonneg,dist_nonneg] using hab
    · have he : Δ (a,b)=ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds (lt_of_not_ge hx)] with y hy
        simp [Δ,hfix a b y hy]
      rw [he.fderiv_eq,fderiv_fun_const]
      norm_num
  have hp : ContDiff ℝ ∞ (fun x : E => ((a,b),x)) := contDiff_const.prodMk contDiff_id
  have hl : LipschitzWith (1/2 : ℝ≥0) (fun x => G a b x-x) := by
    apply lipschitzWith_of_nnnorm_fderiv_le ((hs.comp hp).differentiable (by simp))
    intro x
    exact_mod_cast hbound x
  exact ⟨Geometry.perturbationDiffeomorph (G a b) (by norm_num : (1/2:ℝ≥0)<1) hl (hG.comp hp),fun _ => rfl⟩

/-- A bounded smooth clock equal to the actual time on the whole unit
interval, for constructing global smooth families from short increments. -/
def boundedTime (t : ℝ) := weight 1 4 (t^2)*t

@[fun_prop] theorem boundedTime_smooth : ContDiff ℝ ∞ boundedTime := by
  unfold boundedTime weight
  fun_prop

theorem boundedTime_mem (t : ℝ) : boundedTime t∈Icc (-2:ℝ) 2 := by
  by_cases h : 4≤t^2
  · simp [boundedTime,weight_outer (by norm_num : (1:ℝ)<4) h]
  · have ht : |t|≤2 := by
      rw [abs_le]
      constructor <;> nlinarith
    have ha : |boundedTime t|≤2 := by
      rw [boundedTime,weight,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg t) (Real.smoothTransition.le_one _)).trans ht
    exact abs_le.mp ha

theorem boundedTime_eq {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : boundedTime t=t := by
  rw [boundedTime,weight_inner (by norm_num : (1:ℝ)<4) (by nlinarith [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]),one_mul]

end ExtendibilityPaper.SectionNine.BridgeFrame

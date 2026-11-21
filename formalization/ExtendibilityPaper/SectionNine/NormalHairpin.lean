import ExtendibilityPaper.SectionNine.HairpinGeometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-! # A uniform radius for the Euclidean normal disks of the hairpin -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A compact parametrized regular embedded curve admits a positive uniform
radius on which its perpendicular disks are pairwise disjoint. -/
theorem compact_normal_radius {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {K : Set ℝ}
    (hK : IsCompact K) (hi : InjOn c K) (hr : ∀ t ∈ K, deriv c t ≠ 0) :
    ∃ δ > 0, ∀ t ∈ K, ∀ s ∈ K, ∀ p : E, dist p (c t) ≤ δ → dist p (c s) ≤ δ →
      ⟪c t-p, deriv c t⟫ = 0 → ⟪c s-p, deriv c s⟫ = 0 → t = s := by
  let f : ℝ × E → ℝ × E := fun q => (⟪c q.1-q.2, deriv c q.1⟫, q.2)
  let g : ℝ × E → ℝ := fun q =>
    ⟪c q.1-q.2, deriv (deriv c) q.1⟫ + ⟪deriv c q.1, deriv c q.1⟫
  let S : Set (ℝ × E) := (fun t => (t,c t)) '' K
  obtain ⟨hc₀,hc'⟩ := contDiff_infty_iff_deriv.mp hc
  obtain ⟨hc₁,hc''⟩ := contDiff_infty_iff_deriv.mp hc'
  have hS : IsCompact S := hK.image (continuous_id.prodMk hc.continuous)
  have hf : Continuous f :=
    (((hc.continuous.comp continuous_fst).sub continuous_snd).inner
      (hc'.continuous.comp continuous_fst)).prodMk continuous_snd
  have hg : Continuous g :=
    (((hc.continuous.comp continuous_fst).sub continuous_snd).inner
      (hc''.continuous.comp continuous_fst)).add
      ((hc'.continuous.comp continuous_fst).inner (hc'.continuous.comp continuous_fst))
  have hSi : InjOn f S := by
    rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩ he
    have he' : c t = c s := congrArg Prod.snd he
    rw [hi ht hs he']
  have hloc : ∀ x ∈ S, ∃ U ∈ 𝓝 x, InjOn f U := by
    rintro _ ⟨t,ht,rfl⟩
    have hgpos : 0 < g (t,c t) := by
      simpa [g, real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr (hr t ht))
    have hN := (isOpen_lt continuous_const hg).mem_nhds hgpos
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hN
    obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ball t ε ×ˢ V, prod_mem_nhds (ball_mem_nhds t hε) hV, ?_⟩
    rintro ⟨a,p⟩ ⟨ha,hp⟩ ⟨b,q⟩ ⟨hb,hq⟩ he
    have he' : p = q := congrArg Prod.snd he
    subst q
    have hm : StrictMonoOn (fun z => ⟪c z-p, deriv c z⟫) (ball t ε) := by
      apply strictMonoOn_of_deriv_pos (convex_ball _ _)
        ((hc.continuous.sub continuous_const).inner hc'.continuous).continuousOn
      intro z hz
      have hd := (hc₀ z).hasDerivAt.sub_const p |>.inner ℝ (hc₁ z).hasDerivAt
      change 0 < deriv (fun t => ⟪c t-p, deriv c t⟫) z
      rw [hd.deriv]
      exact hUV (a := (z,p)) ⟨hB (interior_subset hz), hp⟩
    exact Prod.ext (hm.injOn ha hb (congrArg Prod.fst he)) rfl
  obtain ⟨U,ho,hs,hj⟩ := hSi.exists_isOpen_superset hS (fun _ _ => hf.continuousAt) hloc
  obtain ⟨δ,hδ,hd⟩ := hS.exists_cthickening_subset_open ho hs
  refine ⟨δ,hδ,?_⟩
  intro t ht s hs p hpt hps hnt hns
  have hu : ∀ v ∈ K, dist p (c v) ≤ δ → (v,p) ∈ U := by
    intro v hv h
    apply hd (mem_cthickening_of_dist_le _ (v,c v) _ _ ⟨v,hv,rfl⟩ ?_)
    simpa [Prod.dist_eq] using h
  have he : f (t,p) = f (s,p) := by simp [f,hnt,hns]
  exact congrArg Prod.fst (hj (hu t ht hpt) (hu s hs hps) he)

theorem straight_tangent (d : ℕ) {v : ℝ} (hv : 1 < |v|) :
    deriv (core d 0 1) v = (-2*v) • EuclideanSpace.single 0 (1:ℝ) := by
  have he : height =ᶠ[𝓝 v] fun _ => height v := by
    rcases lt_abs.mp hv with h | h
    · filter_upwards [lt_mem_nhds h] with t ht
      rw [height_upper ht.le,height_upper h.le]
    · have h' : v < -1 := by linarith
      filter_upwards [gt_mem_nhds h'] with t ht
      rw [height_lower ht.le,height_lower h'.le]
  have hh := (hasDerivAt_const v (height v)).congr_of_eventuallyEq he
  have hx : HasDerivAt (fun u : ℝ => 2-u^2) (-2*v) v := by
    convert (((hasDerivAt_id v).pow 2).const_sub 2) using 1 <;> simp [id, Pi.pow_apply]
  have hd := (hx.smul_const (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ))).add
    (hh.smul_const (EuclideanSpace.single (1 : Fin (d+2)) (1:ℝ)))
  have heq : core d 0 1 = (fun y => (2-y^2) • EuclideanSpace.single 0 (1:ℝ)) +
      (fun y => height y • EuclideanSpace.single 1 (1:ℝ)) := by
    ext u : 1
    simp [core,plane]
  rw [heq]
  simpa using hd.deriv

private theorem straight_axial (d : ℕ) {v : ℝ} (hv : 1 < |v|) (p : Ambient d)
    (hn : ⟪core d 0 1 v-p, deriv (core d 0 1) v⟫ = 0) :
    core d 0 1 v 0 = p 0 := by
  have hnz : v ≠ 0 := by rintro rfl; norm_num at hv
  rw [straight_tangent d hv, real_inner_smul_right, EuclideanSpace.inner_single_right] at hn
  simpa [hnz, sub_eq_zero] using hn

/-- A radius independent of arm length works simultaneously along the complete
unit hairpin, including its two unbounded straight rays. -/
theorem unit_normal_radius (d : ℕ) :
    ∃ δ > 0, ∀ t s : ℝ, ∀ p : Ambient d,
      dist p (core d 0 1 t) ≤ δ → dist p (core d 0 1 s) ≤ δ →
      ⟪core d 0 1 t-p, deriv (core d 0 1) t⟫ = 0 →
      ⟪core d 0 1 s-p, deriv (core d 0 1) s⟫ = 0 → t = s := by
  obtain ⟨δ,hδ,hK⟩ := compact_normal_radius (core_smooth d 0 1)
    (K := Icc (-2) 2) isCompact_Icc (core_injective d 0 (by norm_num : (0:ℝ)<1)).injOn
    (fun t _ => core_regular d 0 (by norm_num) t)
  refine ⟨min δ (1/2), lt_min hδ (by norm_num), ?_⟩
  intro t s p ht hs hnt hns
  by_cases h : t ∈ Icc (-2:ℝ) 2 ∧ s ∈ Icc (-2:ℝ) 2
  · exact hK _ h.1 _ h.2 _ (ht.trans (min_le_left ..)) (hs.trans (min_le_left ..)) hnt hns
  have hds := dist_triangle (core d 0 1 t) p (core d 0 1 s)
  rw [dist_comm _ p] at hds
  have h1 : dist (core d 0 1 t) (core d 0 1 s) ≤ 1 := by
    linarith [min_le_right δ (1/2:ℝ)]
  have hx := abs_le.mp ((coordinate_clearance d _ _ 0).trans h1)
  have hy := abs_le.mp ((coordinate_clearance d _ _ 1).trans h1)
  simp [core] at hx hy
  have hlim : ∀ a : ℝ, a ∉ Icc (-2:ℝ) 2 → 4 < a^2 := by
    intro a ha
    simp only [mem_Icc,not_and_or,not_le] at ha
    rcases ha with ha | ha
    · nlinarith [sq_nonneg (a+2)]
    · nlinarith [sq_nonneg (a-2)]
  have hfar : 4 < t^2 ∨ 4 < s^2 := (not_and_or.mp h).imp (hlim t) (hlim s)
  have harms : 1 < t^2 ∧ 1 < s^2 := by rcases hfar with hh | hh <;> constructor <;> linarith [hx.1,hx.2]
  have ht' := (one_lt_sq_iff_one_lt_abs t).mp harms.1
  have hs' := (one_lt_sq_iff_one_lt_abs s).mp harms.2
  have he := (straight_axial d ht' p hnt).trans (straight_axial d hs' p hns).symm
  simp [core] at he
  have hmul : (t-s)*(t+s)=0 := by nlinarith
  rcases mul_eq_zero.mp hmul with e | e
  · linarith
  have hneg : s = -t := by linarith
  rw [hneg,height_neg] at hy
  rcases lt_abs.mp ht' with hh | hh
  · rw [height_upper hh.le] at hy
    linarith [hy.2]
  · rw [height_lower (by linarith)] at hy
    linarith [hy.1]

/-- The normal radius is a positive multiple of the bend scale, independent of
the axial translation and hence of the number of straight blocks. -/
theorem scaled_normal_radius (d : ℕ) :
    ∃ δ > 0, ∀ length : ℝ, ∀ r > 0, ∀ t s : ℝ, ∀ p : Ambient d,
      dist p (core d length r t) ≤ δ*r → dist p (core d length r s) ≤ δ*r →
      ⟪core d length r t-p, deriv (core d length r) t⟫ = 0 →
      ⟪core d length r s-p, deriv (core d length r) s⟫ = 0 → t = s := by
  obtain ⟨δ,hδ,h⟩ := unit_normal_radius d
  refine ⟨δ,hδ,?_⟩
  intro L r hr t s p ht hs hnt hns
  let a := plane d L 0
  let q := r⁻¹ • (p-a)
  have hp : p = a + r • q := by simp [q,smul_smul,hr.ne']
  have hc : core d L r = fun v => a+r • core d 0 1 v := funext (core_rescale d L r)
  have hd (v : ℝ) : deriv (core d L r) v = r • deriv (core d 0 1) v := by
    rw [hc]
    exact ((((core_smooth d 0 1).differentiable (by norm_num) v).hasDerivAt.const_smul r).const_add a).deriv
  have hdist (v : ℝ) : dist p (core d L r v) ≤ δ*r → dist q (core d 0 1 v) ≤ δ := by
    rw [hp, hc, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
      dist_eq_norm]
    intro hh
    exact (mul_le_mul_iff_right₀ hr).mp (by simpa [mul_comm r] using hh)
  have hnorm (v : ℝ) : ⟪core d L r v-p, deriv (core d L r) v⟫ = 0 →
      ⟪core d 0 1 v-q, deriv (core d 0 1) v⟫ = 0 := by
    rw [hp, hd, hc, add_sub_add_left_eq_sub, ← smul_sub, real_inner_smul_left, real_inner_smul_right]
    simp [hr.ne']
  exact h t s q (hdist _ ht) (hdist _ hs) (hnorm _ hnt) (hnorm _ hns)

/-- The compact disk bundle over a finite core arc, with its actual Euclidean
normal spaces and a constant physical radius. -/
def normalDisk (d : ℕ) (L r a b w : ℝ) : Set (ℝ × Ambient d) :=
  {q | q.1 ∈ Icc a b ∧ ‖q.2‖ ≤ w ∧ ⟪q.2, deriv (core d L r) q.1⟫ = 0}

theorem normalDisk_compact (d : ℕ) (L r a b w : ℝ) : IsCompact (normalDisk d L r a b w) := by
  have hd := (contDiff_infty_iff_deriv.mp (core_smooth d L r)).2.continuous
  apply (isCompact_Icc.prod (isCompact_closedBall (0 : Ambient d) w)).of_isClosed_subset
  · exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter
        (isClosed_eq (continuous_snd.inner (hd.comp continuous_fst)) continuous_const))
  · intro q h
    exact ⟨h.1, by simpa using h.2.1⟩

/-- The map adding the normal displacement is an embedding on every finite arc
at all radii up to the same positive fraction of the bend scale. -/
theorem embedded_normal_tube (d : ℕ) :
    ∃ δ > 0, ∀ L : ℝ, ∀ r > 0, ∀ a b w : ℝ, w ≤ δ*r →
      Topology.IsClosedEmbedding (fun q : normalDisk d L r a b w =>
        core d L r q.val.1 + q.val.2) := by
  obtain ⟨δ,hδ,h⟩ := scaled_normal_radius d
  refine ⟨δ,hδ,?_⟩
  intro L r hr a b w hw
  let := isCompact_iff_compactSpace.mp (normalDisk_compact d L r a b w)
  apply Continuous.isClosedEmbedding
    ((((core_smooth d L r).continuous.comp continuous_fst).add continuous_snd).comp continuous_subtype_val)
  rintro ⟨⟨v,n⟩,hn⟩ ⟨⟨s,m⟩,hm⟩ he
  change core d L r v + n = core d L r s + m at he
  obtain ⟨_,hnw,hnp⟩ := hn
  obtain ⟨_,hmw,hmp⟩ := hm
  have hs := h L r hr v s (core d L r v+n)
    (by simpa using hnw.trans hw) (by rw [he]; simpa using hmw.trans hw)
    (by simpa using hnp) (by rw [he]; simpa using hmp)
  subst s
  obtain rfl := add_left_cancel he
  rfl

end ExtendibilityPaper.SectionNine.Hairpin

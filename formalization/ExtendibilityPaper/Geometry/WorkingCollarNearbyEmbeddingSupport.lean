import ExtendibilityPaper.Geometry.WorkingCollarNearby
import ExtendibilityPaper.Geometry.TameParameterMetric

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry

/-- A continuous family is globally injective near an embedded compact
source whenever it is uniformly injective in neighborhoods of each source
point. Compactness rules out collisions of separated source points. -/
theorem eventually_injective_of_compact_local
    {P A X : Type*} [TopologicalSpace P] [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace X] [T2Space X]
    (F : P → A → X) (hF : Continuous (fun p : P × A => F p.1 p.2)) (p : P)
    (hp : Function.Injective (F p))
    (hloc : ∀ x : A, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ᶠ q in 𝓝 p, InjOn (F q) U) :
    ∀ᶠ q in 𝓝 p, Function.Injective (F q) := by
  have hh : ∀ᶠ q in 𝓝 p, ∀ xy ∈ (univ : Set (A × A)),
      F q xy.1 = F q xy.2 → xy.1 = xy.2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨x, y⟩ _
    by_cases hxy : x = y
    · subst y
      obtain ⟨U, hU, hx, hi⟩ := hloc x
      have h1 : ∀ᶠ z : P × (A × A) in 𝓝 (p, (x, x)), z.2.1 ∈ U :=
        (continuous_fst.comp continuous_snd).continuousAt (hU.mem_nhds hx)
      have h2 : ∀ᶠ z : P × (A × A) in 𝓝 (p, (x, x)), z.2.2 ∈ U :=
        (continuous_snd.comp continuous_snd).continuousAt (hU.mem_nhds hx)
      have hq : ∀ᶠ z : P × (A × A) in 𝓝 (p, (x, x)), InjOn (F z.1) U :=
        continuous_fst.continuousAt (x := (p, (x, x))) hi
      filter_upwards [h1, h2, hq] with z hz1 hz2 hzi
      exact hzi hz1 hz2
    · have h1 : Continuous (fun z : P × (A × A) => F z.1 z.2.1) :=
        hF.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have h2 : Continuous (fun z : P × (A × A) => F z.1 z.2.2) :=
        hF.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      have hn : F p x ≠ F p y := fun h => hxy (hp h)
      have he := (isClosed_eq h1 h2).isOpen_compl.mem_nhds
        (show (p, (x, y)) ∈ {z : P × (A × A) | F z.1 z.2.1 = F z.1 z.2.2}ᶜ from hn)
      filter_upwards [he] with z hz
      exact fun h => False.elim (hz h)
  filter_upwards [hh] with q hq x y hxy
  exact hq (x, y) (mem_univ _) hxy

/-- A jointly continuous family of differentials near an invertible central
differential gives a common injective half-space neighborhood. -/
theorem exists_uniform_injOn_of_derivative
    {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : P → E → E) (D : P × E → E →L[ℝ] E)
    {p : P} {x : E} {s : Set E} (hs : Convex ℝ s) (_hx : x ∈ s)
    (hD : ContinuousWithinAt D (univ ×ˢ s) (p, x))
    (hder : ∀ᶠ qy in 𝓝[univ ×ˢ s] (p, x),
      HasFDerivWithinAt (G qy.1) (D qy) s qy.2)
    (e : E ≃L[ℝ] E) (he : D (p, x) = e.toContinuousLinearMap) :
    ∃ t ∈ 𝓝[s] x, ∀ᶠ q in 𝓝 p, InjOn (G q) t := by
  rcases e.subsingleton_or_nnnorm_symm_pos with hE | hpos
  · let := hE
    exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  let c : ℝ≥0 := ‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2
  have hc : 0 < c := half_pos (inv_pos.mpr hpos)
  have hbound : ∀ᶠ qy in 𝓝[univ ×ˢ s] (p, x), ‖D qy - e.toContinuousLinearMap‖₊ < c :=
    (hD.sub continuousWithinAt_const).nnnorm.eventually
      (gt_mem_nhds (by simpa only [Pi.sub_apply, he, sub_self, nnnorm_zero] using hc))
  have hall := hder.and hbound
  rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hall
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hall
  obtain ⟨r, hr, hVr⟩ := Metric.mem_nhdsWithin_iff.mp hV
  let t := s ∩ Metric.ball x r
  refine ⟨t, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr), ?_⟩
  filter_upwards [hU] with q hq
  have hLip : LipschitzOnWith c (fun z => G q z - e z) t := by
    apply (hs.inter (convex_ball x r)).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun y => D (q, y) - e.toContinuousLinearMap)
    · intro y hy
      have h := (hUV (show (q, y) ∈ U ×ˢ V from ⟨hq, hVr ⟨hy.2, hy.1⟩⟩)).1
      exact (h.sub e.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt).mono inter_subset_left
    · intro y hy
      exact (hUV (show (q, y) ∈ U ×ˢ V from ⟨hq, hVr ⟨hy.2, hy.1⟩⟩)).2.le
  exact hLip.approximatesLinearOn.injOn
    (Or.inr (NNReal.half_lt_self (ne_of_gt (inv_pos.mpr hpos))))

end ExtendibilityPaper.Geometry

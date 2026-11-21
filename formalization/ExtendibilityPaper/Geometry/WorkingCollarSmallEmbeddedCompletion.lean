import ExtendibilityPaper.Geometry.CompactEmbeddedNeighborhood
import ExtendibilityPaper.Geometry.WorkingCollarUniformLocalCompletion
import ExtendibilityPaper.Geometry.WorkingCollarRestriction

/-! Compact families of embedded tame sources have genuinely embedded full
working completions at one sufficiently small positive width. The width is
derived from local injectivity and compactness, not assumed as a certificate. -/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {P : Type*} [TopologicalSpace P]

/-- Keeping the parameter as an output coordinate turns uniform local
injectivity in the source into ordinary local injectivity on the product. -/
theorem completedMap_parameterized_isLocallyInjective
    (p : P → Point b R) (hp : Continuous p) {a : ℝ} (ha : 0 ≤ a) (haR : a < R) :
    IsLocallyInjective (fun z : P × Completion b a => (z.1, (p z.1).completedMap a z.2)) := by
  intro z
  obtain ⟨U, hU, hz, hnear⟩ := (p z.1).exists_uniform_completed_local_injective a ha haR z.2
  have hn := (hp.tendsto z.1).eventually hnear
  obtain ⟨V, hVsub, hV, hzV⟩ := mem_nhds_iff.mp hn
  refine ⟨V ×ˢ U, hV.prod hU, ⟨hzV,hz⟩, ?_⟩
  intro x hx y hy he
  have hxy : x.1 = y.1 := congrArg (fun z : P × Ambient d => z.1) he
  apply Prod.ext hxy
  apply hVsub hx.1 hx.2 hy.2
  simpa only [hxy] using congrArg Prod.snd he

/-- One actual positive exterior width embeds every full completion in a
compact family whose original physical maps are injective. All narrower
closed completions inherit the same conclusion. -/
theorem exists_uniform_small_embedded_completion [CompactSpace P] [T2Space P]
    (p : P → Point b R) (hp : Continuous p) (hR : 0 < R)
    (hinj : ∀ t, Function.Injective (p t).f.map) :
    ∃ ε : ℝ, 0 < ε ∧ ε < R ∧ ∀ t w, 0 ≤ w → w ≤ ε →
      IsClosedEmbedding ((p t).completedMap w) := by
  let a := R / 2
  have ha : 0 ≤ a := (half_pos hR).le
  have haR : a < R := half_lt_self hR
  let F : P × Completion b a → P × Ambient d :=
    fun z => (z.1, (p z.1).completedMap a z.2)
  have hF : Continuous F := continuous_fst.prodMk
    (continuous_completedMap_joint ha |>.comp (hp.prodMap continuous_id))
  let height : P × Completion b a → ℝ := fun z => -z.2.val.2
  have hh : Continuous height :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).neg
  have hnonneg : ∀ z, 0 ≤ height z := by
    intro z
    rcases z.2.property with h | h
    · simp only [height, h, neg_zero, le_refl]
    · exact neg_nonneg.mpr h.2.2
  have hzero : InjOn F {z | height z = 0} := by
    intro x hx y hy he
    have hx0 : x.2.val.2 = 0 := neg_eq_zero.mp hx
    have hy0 : y.2.val.2 = 0 := neg_eq_zero.mp hy
    have hxo : x.2 = original b a x.2.val.1 := Subtype.ext (Prod.ext rfl hx0)
    have hyo : y.2 = original b a y.2.val.1 := Subtype.ext (Prod.ext rfl hy0)
    have hxy : x.1 = y.1 := congrArg (fun z : P × Ambient d => z.1) he
    have hephys := congrArg Prod.snd he
    change (p x.1).completedMap a x.2 = (p y.1).completedMap a y.2 at hephys
    rw [hxo, hyo, completedMap_original, completedMap_original, ←hxy] at hephys
    have hbase := hinj x.1 hephys
    exact Prod.ext hxy (Subtype.ext (Prod.ext hbase (hx0.trans hy0.symm)))
  obtain ⟨δ, hδ, hδinj⟩ := exists_injective_small_sublevel hF
    (completedMap_parameterized_isLocallyInjective p hp ha haR) height hh hnonneg hzero
  let ε := min δ a
  have hε : 0 < ε := lt_min hδ (half_pos hR)
  refine ⟨ε, hε, (min_le_right _ _).trans_lt haR, ?_⟩
  intro t w hw hwε
  have hwa : w ≤ a := hwε.trans (min_le_right _ _)
  apply ((p t).continuous_completedMap w).isClosedEmbedding
  intro x y hxy
  have hheight (z : Completion b w) : height (t, inclusion hwa z) ≤ δ := by
    have hz : -z.val.2 ≤ w := by
      rcases z.property with hz | hz
      · simpa only [hz, neg_zero] using hw
      · linarith [hz.2.1]
    exact hz.trans (hwε.trans (min_le_left _ _))
  have he : F (t, inclusion hwa x) = F (t, inclusion hwa y) := by
    change (t, (p t).completedMap a (inclusion hwa x)) =
      (t, (p t).completedMap a (inclusion hwa y))
    exact congrArg (fun v : Ambient d => (t,v))
      (by simpa only [completedMap_inclusion] using hxy)
  exact inclusion_injective hwa (congrArg Prod.snd (hδinj (hheight x) (hheight y) he))

/-- An individual embedded tame source admits a genuinely embedded full
exterior completion; no injectivity of an outward collar is assumed. -/
theorem exists_small_embedded_completion (p : Point b R)
    (hinj : Function.Injective p.f.map) :
    ∃ ε : ℝ, 0 < ε ∧ ε < R ∧ ∀ w, 0 ≤ w → w ≤ ε →
      IsClosedEmbedding (p.completedMap w) := by
  obtain ⟨ε,hε,hεR,hemb⟩ := exists_uniform_small_embedded_completion
    (fun _ : Unit => p) continuous_const p.positive (fun _ => hinj)
  exact ⟨ε,hε,hεR,hemb ()⟩

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_parameterized_isLocallyInjective,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_uniform_small_embedded_completion,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_small_embedded_completion] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

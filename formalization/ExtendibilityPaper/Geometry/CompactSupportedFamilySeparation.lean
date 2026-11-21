import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform separation for compact families of supported motions

Fixing the exterior of a ball forces a homeomorphism to preserve that ball.
The total moving image of a compact set over compact parameters is compact,
so it has one positive radial separation from the outer boundary. The
separation is derived from these assumptions, rather than supplied.
-/

open Set Metric

namespace ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation

variable {E P : Type*} [PseudoMetricSpace E] [TopologicalSpace P]

/-- Exterior fixing and injectivity already imply exact ball invariance. -/
theorem ball_mem_iff_of_fixed (h : E ≃ₜ E) (c : E) (L : ℝ)
    (hfix : ∀ x, x ∉ ball c L → h x = x) (x : E) :
    h x ∈ ball c L ↔ x ∈ ball c L := by
  constructor
  · intro hx
    by_contra hh
    exact hh ((hfix x hh) ▸ hx)
  · intro hx
    by_contra hh
    have he : h (h x) = h x := hfix (h x) hh
    have he' : h x = x := h.injective he
    exact hh (he'.symm ▸ hx)

theorem image_ball_of_fixed (h : E ≃ₜ E) (c : E) (L : ℝ)
    (hfix : ∀ x, x ∉ ball c L → h x = x) : h '' ball c L = ball c L := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (ball_mem_iff_of_fixed h c L hfix x).mpr hx
  · intro hy
    refine ⟨h.symm y,?_,h.apply_symm_apply y⟩
    exact (ball_mem_iff_of_fixed h c L hfix (h.symm y)).mp
      (by simpa only [h.apply_symm_apply] using hy)

/-- The actual union of all moving images, represented as one product image. -/
def movingSet (H : P → E ≃ₜ E) (K : Set P) (A : Set E) : Set E :=
  (fun px : P × E => H px.1 px.2) '' (K ×ˢ A)

omit [TopologicalSpace P] in
theorem movingSet_eq_iUnion (H : P → E ≃ₜ E) (K : Set P) (A : Set E) :
    movingSet H K A = ⋃ p ∈ K, H p '' A := by
  ext y
  simp only [movingSet, mem_image, mem_prod, Prod.exists, mem_iUnion]
  constructor
  · rintro ⟨p,x,⟨hp,hx⟩,he⟩
    exact ⟨p,hp,x,hx,he⟩
  · rintro ⟨p,hp,x,hx,he⟩
    exact ⟨p,x,⟨hp,hx⟩,he⟩

theorem isCompact_movingSet (H : P → E ≃ₜ E) {K : Set P} {A : Set E}
    (hK : IsCompact K) (hA : IsCompact A)
    (hH : ContinuousOn (fun px : P × E => H px.1 px.2) (K ×ˢ A)) :
    IsCompact (movingSet H K A) :=
  (hK.prod hA).image_of_continuousOn hH

omit [TopologicalSpace P] in
theorem movingSet_subset_ball (H : P → E ≃ₜ E) {K : Set P} {A : Set E}
    (c : E) (L : ℝ) (hA : A ⊆ ball c L)
    (hfix : ∀ p ∈ K, ∀ x, x ∉ ball c L → H p x = x) :
    movingSet H K A ⊆ ball c L := by
  rintro _ ⟨⟨p,x⟩,⟨hp,hx⟩,rfl⟩
  exact (ball_mem_iff_of_fixed (H p) c L (hfix p hp) x).mpr (hA hx)

/-- A compact subset of an open ball has a strictly positive radial buffer,
including the case where the compact set is empty. -/
theorem exists_margin_of_isCompact {S : Set E} (hS : IsCompact S)
    (c : E) {L : ℝ} (hL : 0 < L) (hSL : S ⊆ ball c L) :
    ∃ r : ℝ, 0 < r ∧ r ≤ L ∧ S ⊆ closedBall c (L-2*r) := by
  by_cases hne : S.Nonempty
  · obtain ⟨y,hy,hmax⟩ := hS.exists_isMaxOn hne
      (continuous_id.dist continuous_const).continuousOn
    have hyL : dist y c < L := hSL hy
    refine ⟨(L-dist y c)/4,by linarith,by linarith [dist_nonneg (x:=y) (y:=c)],?_⟩
    intro x hx
    have hh : dist x c ≤ dist y c := hmax hx
    change dist x c ≤ L-2*((L-dist y c)/4)
    linarith
  · refine ⟨L/4,by positivity,by linarith,?_⟩
    intro x hx
    exact False.elim (hne ⟨x,hx⟩)

/-- One derived positive margin works for the entire compact parameter set. -/
theorem exists_uniform_margin (H : P → E ≃ₜ E) {K : Set P} {A : Set E}
    (hK : IsCompact K) (hA : IsCompact A)
    (hH : ContinuousOn (fun px : P × E => H px.1 px.2) (K ×ˢ A))
    (c : E) {L : ℝ} (hL : 0 < L) (hAL : A ⊆ ball c L)
    (hfix : ∀ p ∈ K, ∀ x, x ∉ ball c L → H p x = x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ L ∧ movingSet H K A ⊆ closedBall c (L-2*r) :=
  exists_margin_of_isCompact (isCompact_movingSet H hK hA hH) c hL
    (movingSet_subset_ball H c L hAL hfix)

/-- Image-by-image form of the same uniform separation, without an assumed
margin or an assumed moving-image containment. -/
theorem exists_uniform_image_margin (H : P → E ≃ₜ E) {K : Set P} {A : Set E}
    (hK : IsCompact K) (hA : IsCompact A)
    (hH : ContinuousOn (fun px : P × E => H px.1 px.2) (K ×ˢ A))
    (c : E) {L : ℝ} (hL : 0 < L) (hAL : A ⊆ ball c L)
    (hfix : ∀ p ∈ K, ∀ x, x ∉ ball c L → H p x = x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ L ∧ ∀ p ∈ K, H p '' A ⊆ closedBall c (L-2*r) := by
  obtain ⟨r,hr,hrL,hmargin⟩ := exists_uniform_margin H hK hA hH c hL hAL hfix
  refine ⟨r,hr,hrL,?_⟩
  intro p hp y hy
  rcases hy with ⟨x,hx,rfl⟩
  exact hmargin ⟨(p,x),⟨hp,hx⟩,rfl⟩

end ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.ball_mem_iff_of_fixed,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.image_ball_of_fixed,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.movingSet,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.movingSet_eq_iUnion,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.isCompact_movingSet,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.movingSet_subset_ball,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.exists_margin_of_isCompact,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.exists_uniform_margin,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.exists_uniform_image_margin] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

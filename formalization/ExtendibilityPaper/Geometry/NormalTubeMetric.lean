import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-!
# Distance and nearest points in an injective normal tube

Compactness supplies a nearest boundary point. The analytic prerequisite
says that each minimizing displacement lies along the unit normal there.
Injectivity of the normal parametrization on the open strip then identifies
that point with the original source point. No global nonemptiness hypothesis
is needed, including in the description of the entire metric neighborhood.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.NormalTube

variable {N E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Physical point at signed distance `t` along the chosen normal. -/
def normalMap (F n : N → E) (p : N × ℝ) : E := F p.1 + p.2 • n p.1

/-- The source point `y` minimizes distance to `z` among all boundary points. -/
def IsNearest (F : N → E) (z : E) (y : N) : Prop :=
  ∀ x, dist z (F y) ≤ dist z (F x)

theorem normalMap_dist (F n : N → E) (hn : ∀ x, ‖n x‖ = 1) (x : N) (t : ℝ) :
    dist (normalMap F n (x,t)) (F x) = |t| := by
  simp [normalMap,dist_eq_norm,norm_smul,hn]

/-- Any nearest source point to an interior normal point is its original
source point. This step needs no compactness, only the stated minimizing
property and the analytic normal-displacement conclusion. -/
theorem normalMap_nearest_unique (F n : N → E) {R : ℝ}
    (hn : ∀ x, ‖n x‖ = 1)
    (hinj : InjOn (normalMap F n) (univ ×ˢ Ioo (-R) R))
    (hnormal : ∀ z y, IsNearest F z y → ∃ t : ℝ, z = F y + t • n y)
    (x : N) (t : ℝ) (ht : |t| < R) (y : N)
    (hy : IsNearest F (normalMap F n (x,t)) y) : y = x := by
  obtain ⟨τ,hτ⟩ := hnormal _ y hy
  have hdist : dist (normalMap F n (x,t)) (F y) = |τ| := by
    rw [hτ]
    exact normalMap_dist F n hn y τ
  have hτlt : |τ| < R := by
    rw [← hdist]
    exact (hy x).trans_lt ((normalMap_dist F n hn x t).trans_lt ht)
  have heq : (x,t) = (y,τ) := hinj ⟨mem_univ _,abs_lt.mp ht⟩
    ⟨mem_univ _,abs_lt.mp hτlt⟩ hτ
  exact (congrArg Prod.fst heq).symm

variable [TopologicalSpace N] [CompactSpace N]

omit [NormedSpace ℝ E] in
/-- Compactness supplies an actual minimizing source point as soon as one
source point is available. -/
theorem exists_nearest (F : N → E) (hF : Continuous F) (z : E) (hne : Nonempty N) :
    ∃ y : N, infDist z (range F) = dist z (F y) ∧ IsNearest F z y := by
  obtain ⟨x⟩ := hne
  obtain ⟨w,⟨y,rfl⟩,hy⟩ :=
    (isCompact_range hF).exists_infDist_eq_dist ⟨F x,⟨x,rfl⟩⟩ z
  refine ⟨y,hy,?_⟩
  intro x
  rw [← hy]
  exact infDist_le_dist_of_mem ⟨x,rfl⟩

/-- Signed normal distance has absolute value exactly equal to distance
from the entire compact boundary image. -/
theorem normalMap_infDist (F n : N → E) (hF : Continuous F) {R : ℝ}
    (hn : ∀ x, ‖n x‖ = 1)
    (hinj : InjOn (normalMap F n) (univ ×ˢ Ioo (-R) R))
    (hnormal : ∀ z y, IsNearest F z y → ∃ t : ℝ, z = F y + t • n y)
    (x : N) (t : ℝ) (ht : |t| < R) :
    infDist (normalMap F n (x,t)) (range F) = |t| := by
  obtain ⟨y,hy,hmin⟩ := exists_nearest F hF (normalMap F n (x,t)) ⟨x⟩
  have hyx := normalMap_nearest_unique F n hn hinj hnormal x t ht y hmin
  subst y
  exact hy.trans (normalMap_dist F n hn x t)

/-- The foot of each interior normal segment actually is a nearest point. -/
theorem normalMap_isNearest (F n : N → E) (hF : Continuous F) {R : ℝ}
    (hn : ∀ x, ‖n x‖ = 1)
    (hinj : InjOn (normalMap F n) (univ ×ˢ Ioo (-R) R))
    (hnormal : ∀ z y, IsNearest F z y → ∃ t : ℝ, z = F y + t • n y)
    (x : N) (t : ℝ) (ht : |t| < R) : IsNearest F (normalMap F n (x,t)) x := by
  intro y
  rw [normalMap_dist F n hn,
    ← normalMap_infDist F n hF hn hinj hnormal x t ht]
  exact infDist_le_dist_of_mem ⟨y,rfl⟩

theorem isNearest_normalMap_iff (F n : N → E) (hF : Continuous F) {R : ℝ}
    (hn : ∀ x, ‖n x‖ = 1)
    (hinj : InjOn (normalMap F n) (univ ×ˢ Ioo (-R) R))
    (hnormal : ∀ z y, IsNearest F z y → ∃ t : ℝ, z = F y + t • n y)
    (x : N) (t : ℝ) (ht : |t| < R) (y : N) :
    IsNearest F (normalMap F n (x,t)) y ↔ y = x := by
  constructor
  · exact normalMap_nearest_unique F n hn hinj hnormal x t ht y
  · intro hy
    subst y
    exact normalMap_isNearest F n hF hn hinj hnormal x t ht

/-- The image of the open normal strip is exactly the metric thickening
of the boundary. This includes an empty boundary without extra assumptions.
The image equality itself only needs existence of normal representations at
minimizers; strip injectivity is needed for uniqueness and exact distance. -/
theorem image_normalStrip_eq_thickening (F n : N → E) (hF : Continuous F) (R : ℝ)
    (hn : ∀ x, ‖n x‖ = 1)
    (hnormal : ∀ z y, IsNearest F z y → ∃ t : ℝ, z = F y + t • n y) :
    normalMap F n '' (univ ×ˢ Ioo (-R) R) = thickening R (range F) := by
  ext z
  constructor
  · rintro ⟨⟨x,t⟩,⟨_,ht⟩,rfl⟩
    exact mem_thickening_iff.mpr ⟨F x,⟨x,rfl⟩,
      (normalMap_dist F n hn x t).trans_lt (abs_lt.mpr ht)⟩
  · intro hz
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := mem_thickening_iff.mp hz
    obtain ⟨y,_,hy⟩ := exists_nearest F hF z ⟨x⟩
    obtain ⟨t,ht⟩ := hnormal z y hy
    have hdist : dist z (F y) = |t| := by
      rw [ht]
      exact normalMap_dist F n hn y t
    have htR : |t| < R := by
      rw [← hdist]
      exact (hy x).trans_lt hx
    exact ⟨(y,t),⟨mem_univ _,abs_lt.mp htR⟩,ht.symm⟩

end ExtendibilityPaper.Geometry.NormalTube

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NormalTube.normalMap_nearest_unique,
      ``ExtendibilityPaper.Geometry.NormalTube.exists_nearest,
      ``ExtendibilityPaper.Geometry.NormalTube.normalMap_infDist,
      ``ExtendibilityPaper.Geometry.NormalTube.normalMap_isNearest,
      ``ExtendibilityPaper.Geometry.NormalTube.isNearest_normalMap_iff,
      ``ExtendibilityPaper.Geometry.NormalTube.image_normalStrip_eq_thickening] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

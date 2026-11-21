import ExtendibilityPaper.Geometry.RoundBallTameSupport
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Radial offset bands and actual round balls

The signed radial offset is injective above the center. Its finite bands
map exactly onto closed spherical shells, and adjoining the inner closed
ball gives the full target closed ball. These are direct Euclidean facts;
no collar or manifold structure is assumed here.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.RoundBall

variable {d : ℕ}

/-- Signed physical normal offset of a round sphere of radius `S`. -/
def radialOffset (center : Ambient d) (S : ℝ)
    (p : RadialCollar.Sphere (Ambient d) × ℝ) : Ambient d :=
  center + (S+p.2) • (p.1 : Ambient d)

/-- A finite band of the original sphere's signed normal coordinates. -/
def offsetBand (b a : ℝ) : Set (RadialCollar.Sphere (Ambient d) × ℝ) :=
  Set.univ ×ˢ Set.Icc (-b) a

theorem radialOffset_dist (center : Ambient d) (S : ℝ)
    (p : RadialCollar.Sphere (Ambient d) × ℝ) :
    dist (radialOffset center S p) center = |S+p.2| := by
  simp only [radialOffset, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, RadialCollar.norm_sphere, mul_one]

theorem radialOffset_dist_of_nonneg (center : Ambient d) (S : ℝ)
    (p : RadialCollar.Sphere (Ambient d) × ℝ) (hp : 0 ≤ S+p.2) :
    dist (radialOffset center S p) center = S+p.2 := by
  rw [radialOffset_dist, abs_of_nonneg hp]

/-- The positive-radius radial coordinates distinguish both direction and
height, so the offset is injective on the whole punctured radial domain. -/
theorem radialOffset_injOn_positive (center : Ambient d) (S : ℝ) :
    Set.InjOn (radialOffset center S) {p | -S < p.2} := by
  intro p hp q hq heq
  change -S < p.2 at hp
  change -S < q.2 at hq
  have hp' : 0 < S+p.2 := by linarith
  have hq' : 0 < S+q.2 := by linarith
  have ht : p.2 = q.2 := by
    have hd := congrArg (fun x ↦ dist x center) heq
    rw [radialOffset_dist_of_nonneg center S p hp'.le,
      radialOffset_dist_of_nonneg center S q hq'.le] at hd
    linarith
  apply Prod.ext _ ht
  apply Subtype.ext
  have hs : (S+p.2) • (p.1 : Ambient d) = (S+p.2) • (q.1 : Ambient d) := by
    have h := add_left_cancel heq
    simpa only [ht] using h
  exact smul_right_injective (M := Ambient d) hp'.ne' hs

/-- Every band whose inner radius remains positive is faithfully embedded
by its radial physical map. -/
theorem radialOffset_injOn_band (center : Ambient d) {S b a : ℝ} (hbS : b < S) :
    Set.InjOn (radialOffset center S) (offsetBand (d := d) b a) := by
  apply (radialOffset_injOn_positive center S).mono
  intro p hp
  have hlow := hp.2.1
  change -S < p.2
  linarith

/-- The part of a radial band below a signed height is exactly the closed
shell between the corresponding two ordinary Euclidean radii. -/
theorem radialOffset_image_band_subgraph (center : Ambient d) {S b a s : ℝ}
    (hinner : 0 < S-b) (_hs : -b ≤ s) (hsa : s ≤ a) :
    radialOffset center S '' (offsetBand (d := d) b a ∩ {p | p.2 ≤ s}) =
      {x | S-b ≤ dist x center ∧ dist x center ≤ S+s} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hband, hheight⟩, rfl⟩
    have hlow := hband.2.1
    change p.2 ≤ s at hheight
    change S-b ≤ dist (radialOffset center S p) center ∧ dist (radialOffset center S p) center ≤ S+s
    rw [radialOffset_dist_of_nonneg center S p (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlow, hhigh⟩
    have hdist : 0 < dist x center := hinner.trans_le hlow
    have hne : x-center ≠ 0 := sub_ne_zero.mpr (dist_pos.mp hdist)
    let n : RadialCollar.Sphere (Ambient d) :=
      ⟨NormedSpace.normalize (x-center), mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hne)⟩
    refine ⟨(n, dist x center-S), ⟨?_, ?_⟩, ?_⟩
    · exact ⟨Set.mem_univ _, by dsimp; constructor <;> linarith⟩
    · dsimp
      linarith
    · change center + (S+(dist x center-S)) • NormedSpace.normalize (x-center) = x
      rw [add_sub_cancel, dist_eq_norm, NormedSpace.norm_smul_normalize]
      exact add_sub_cancel _ _

/-- The complete closed band has exactly the expected closed-shell image. -/
theorem radialOffset_image_band (center : Ambient d) {S b a : ℝ}
    (hinner : 0 < S-b) (hba : -b ≤ a) :
    radialOffset center S '' offsetBand (d := d) b a =
      {x | S-b ≤ dist x center ∧ dist x center ≤ S+a} := by
  rw [← radialOffset_image_band_subgraph center hinner hba le_rfl]
  congr 1
  exact (Set.inter_eq_left.mpr (fun _ hp ↦ hp.2.2)).symm

/-- Adjoining the unchanged inner core to the radial-band subgraph yields
the entire physical closed ball at the requested signed height. -/
theorem closedBall_union_radialOffset_image_band_subgraph (center : Ambient d)
    {S b a s : ℝ} (hinner : 0 < S-b) (hs : -b ≤ s) (hsa : s ≤ a) :
    Metric.closedBall center (S-b) ∪
      radialOffset center S '' (offsetBand (d := d) b a ∩ {p | p.2 ≤ s}) =
        Metric.closedBall center (S+s) := by
  rw [radialOffset_image_band_subgraph center hinner hs hsa]
  ext x
  simp only [Set.mem_union, Metric.mem_closedBall, Set.mem_ofPred_eq]
  constructor
  · rintro (hcore | ⟨_,hupper⟩)
    · linarith
    · exact hupper
  · intro hupper
    by_cases hcore : dist x center ≤ S-b
    · exact Or.inl hcore
    · exact Or.inr ⟨(not_le.mp hcore).le, hupper⟩

end ExtendibilityPaper.Geometry.RoundBall

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundBall.radialOffset_dist,
      ``ExtendibilityPaper.Geometry.RoundBall.radialOffset_injOn_positive,
      ``ExtendibilityPaper.Geometry.RoundBall.radialOffset_injOn_band,
      ``ExtendibilityPaper.Geometry.RoundBall.radialOffset_image_band_subgraph,
      ``ExtendibilityPaper.Geometry.RoundBall.closedBall_union_radialOffset_image_band_subgraph] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

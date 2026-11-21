import ExtendibilityPaper.Geometry.TameGrowthNet
import ExtendibilityPaper.Geometry.SmoothRegion
import ExtendibilityPaper.Quantum.AmbientSystem

/-! Site counts under a uniform local density. If no ball of radius `ℓ`
holds more than `K` sites, a ball of radius `R` holds at most `K` times a
packing number, which is bounded by a ratio of Euclidean volumes. -/
noncomputable section
open Set Metric MeasureTheory
namespace ExtendibilityPaper.SectionTen
open Geometry
universe u
variable {d : ℕ}

/-- Every ball of radius `ℓ` contains at most `K` sites. -/
def LocalDensity (H : AmbientSpinSystem.{0,u} (Ambient d)) (ℓ : ℝ) (K : ℕ) : Prop :=
  ∀ c : Ambient d, (H.regionSites (ball c ℓ) isBounded_ball).card ≤ K

/-- A ball of radius `R` is covered by the `ℓ`-balls about a separated net,
and the net is counted by packing. -/
theorem LocalDensity.card_regionSites_ball_le {H : AmbientSpinSystem.{0,u} (Ambient d)}
    {ℓ : ℝ} {K : ℕ} (hdens : LocalDensity H ℓ K) (hℓ : 0 < ℓ) (center : Ambient d)
    {R : ℝ} (hR : 0 ≤ R) :
    (H.regionSites (ball center R) isBounded_ball).card ≤ K * packingBound d (R/ℓ) := by
  classical
  obtain ⟨s,hs,hsep,hcover⟩ :=
    exists_finite_separated_net (isCompact_closedBall center R) hℓ
  have hcard : s.card ≤ packingBound d (R/ℓ) :=
    euclidean_card_le_packingBound d s center hℓ (div_nonneg hR hℓ.le)
      (by rw [div_mul_cancel₀ R hℓ.ne']) (fun x hx => hs hx) hsep
  have hsub : H.regionSites (ball center R) isBounded_ball ⊆
      s.biUnion (fun y => H.regionSites (ball y ℓ) isBounded_ball) := by
    intro i hi
    have hpos := (H.mem_regionSites _ _ i).mp hi
    obtain ⟨y,hy,hdist⟩ := hcover (H.position i) (ball_subset_closedBall hpos)
    exact Finset.mem_biUnion.mpr ⟨y,hy,(H.mem_regionSites _ _ i).mpr hdist⟩
  calc
    _ ≤ (s.biUnion (fun y => H.regionSites (ball y ℓ) isBounded_ball)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ y ∈ s, (H.regionSites (ball y ℓ) isBounded_ball).card := Finset.card_biUnion_le
    _ ≤ s.card * K := by simpa using Finset.sum_le_card_nsmul s _ K (fun y _ => hdens y)
    _ ≤ K * packingBound d (R/ℓ) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left K hcard

/-- The packing number is at most a ratio of volumes of two round balls, plus
one for rounding. -/
theorem packingBound_le_volume_ratio (center : Ambient d) {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 0 ≤ R) :
    (packingBound d (R/ℓ) : ℝ) ≤
      (volume (ball center (R+ℓ/2))).toReal / (volume (ball (0 : Ambient d) (ℓ/2))).toReal + 1 := by
  have hρ : 0 < 2*(R/ℓ)+1 := by
    have := div_nonneg hR hℓ.le
    linarith
  have hscale : (2*(R/ℓ)+1)*(ℓ/2) = R+ℓ/2 := by field_simp
  have hvol := Measure.addHaar_ball_mul_of_pos (volume : Measure (Ambient d)) center hρ (ℓ/2)
  rw [hscale, finrank_euclideanSpace_fin] at hvol
  have hpos : 0 < (volume (ball (0 : Ambient d) (ℓ/2))).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (half_pos hℓ)).ne' measure_ball_lt_top.ne
  have hratio : (volume (ball center (R+ℓ/2))).toReal /
      (volume (ball (0 : Ambient d) (ℓ/2))).toReal = (2*(R/ℓ)+1)^d := by
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ.le d),
      mul_div_assoc, div_self hpos.ne', mul_one]
  rw [hratio]
  exact (Nat.ceil_lt_add_one (pow_nonneg hρ.le d)).le

/-- Under a uniform local density the number of sites in a ball is at most
proportional to the volume of a slightly larger ball. -/
theorem LocalDensity.card_regionSites_ball_le_volume {H : AmbientSpinSystem.{0,u} (Ambient d)}
    {ℓ : ℝ} {K : ℕ} (hdens : LocalDensity H ℓ K) (hℓ : 0 < ℓ) (center : Ambient d)
    {R : ℝ} (hR : 0 ≤ R) :
    ((H.regionSites (ball center R) isBounded_ball).card : ℝ) ≤
      K * ((volume (ball center (R+ℓ/2))).toReal /
        (volume (ball (0 : Ambient d) (ℓ/2))).toReal + 1) := by
  have h : ((H.regionSites (ball center R) isBounded_ball).card : ℝ) ≤
      (K : ℝ) * packingBound d (R/ℓ) := by
    exact_mod_cast hdens.card_regionSites_ball_le hℓ center hR
  exact h.trans (mul_le_mul_of_nonneg_left (packingBound_le_volume_ratio center hℓ hR)
    (Nat.cast_nonneg K))

end ExtendibilityPaper.SectionTen
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionTen.LocalDensity.card_regionSites_ball_le,
      ``ExtendibilityPaper.SectionTen.LocalDensity.card_regionSites_ball_le_volume] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

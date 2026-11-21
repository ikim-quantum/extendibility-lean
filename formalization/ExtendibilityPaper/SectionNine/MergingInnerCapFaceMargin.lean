import ExtendibilityPaper.SectionNine.MergingInnerCapFace
import ExtendibilityPaper.SectionNine.MergingInnerCapPair
import ExtendibilityPaper.SectionNine.MergingRoundedTrench

/-!
# The margin of the inner cap disk up to the trench wall

For a point `x = f(q) + n N(q)` of a normal segment and any point `z` of the
sphere, injectivity of the normal tube of radius `s` gives the two chord
inequalities

  `n² + (1 - |n|/s) |f(q) - z|² ≤ |x - z|² ≤ n² + (1 + |n|/s) |f(q) - z|²`.

The lower one, applied to all `z` in the rest of the sphere, shows that over a
cap point at distance at least `5w/16` from the rim the distance to the rest
of the sphere exceeds the height by `w/32` throughout `|n| ≤ 9w/8`. The upper
one, applied to the nearest rim point, bounds the trench function
`Q = dist(·, rim)² - b·height + b²/4` by `(n - b/2)² + (1 + |n|/s) dist(f(q), rim)²`.
Hence wherever the scaled wall function is at most `b/32` near the top height
`b/2`, that is on the cap side up to and beyond the wall `Q = b²/16`, the foot is
at distance at least `5b/32` from the rim and the inner cap disk of half-thickness
`w = b/2` is the exact slab.

A second source of margin needs no normal coordinates: points outside the
`a`-neighbourhood of the band that are near one cap.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-! ### The two chord inequalities -/

section Chord
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ}
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

omit [NeZero d] in
private theorem shift_sq (W N : Ambient d) (t : ℝ) (hN : ‖N‖ = 1) :
    ‖W + t • N‖^2 = ‖W‖^2 + 2*t*⟪W, N⟫_ℝ + t^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hN, Real.norm_eq_abs, mul_one, sq_abs]
  ring

include tube in
/-- The normal component of a chord of the sphere is quadratically small at the scale of
the tube radius. -/
theorem inner_chord_le (hs : 0 < s) (p q : Boundary d) :
    2 * s * |⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ| ≤ ‖F.boundaryMap p - F.boundaryMap q‖^2 := by
  have side (t : ℝ) (ht : |t| < s) :
      0 ≤ ‖F.boundaryMap p - F.boundaryMap q‖^2 +
        2*t*⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ := by
    have near := F.toImmersedRegion.normalTube_isNearest ν tube p t ht q
    rw [F.toImmersedRegion.normalTube_dist, dist_eq_norm] at near
    change |t| ≤ ‖F.boundaryMap p + t • ν.map p - F.boundaryMap q‖ at near
    rw [add_sub_right_comm] at near
    have hnn := norm_nonneg (F.boundaryMap p - F.boundaryMap q + t • ν.map p)
    have sq := sq_le_sq' (by linarith [abs_nonneg t]) near
    rw [sq_abs, shift_sq _ _ _ (ν.norm_one p)] at sq
    linarith
  by_contra hcon
  rw [not_le] at hcon
  have hkpos : 0 < |⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ| := by
    by_contra h0
    have hz : |⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ| = 0 :=
      le_antisymm (not_lt.mp h0) (abs_nonneg _)
    rw [hz, mul_zero] at hcon
    linarith [sq_nonneg ‖F.boundaryMap p - F.boundaryMap q‖]
  have h2k : 0 < 2 * |⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ| := by positivity
  obtain ⟨t, ht1, ht2⟩ := exists_between ((div_lt_iff₀ h2k).mpr
    (by linarith : ‖F.boundaryMap p - F.boundaryMap q‖^2 <
      s * (2 * |⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ|)))
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (sq_nonneg _) h2k.le) ht1
  have h3 := (div_lt_iff₀ h2k).mp ht1
  rcases le_total 0 ⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ with hk | hk
  · rw [abs_of_nonneg hk] at h3
    have := side (-t) (by rw [abs_neg, abs_of_pos ht0]; exact ht2)
    linarith
  · rw [abs_of_nonpos hk] at h3
    have := side t (by rw [abs_of_pos ht0]; exact ht2)
    linarith

include tube in
/-- **Lower chord inequality.** -/
theorem chord_lower (hs : 0 < s) (p q : Boundary d) (n : ℝ) :
    (1 - |n|/s) * dist (F.boundaryMap p) (F.boundaryMap q)^2 + n^2 ≤
      dist (WorkingCollar.normalTube F.toImmersedRegion ν (p, n)) (F.boundaryMap q)^2 := by
  have hk := inner_chord_le F ν tube hs p q
  have hform : dist (WorkingCollar.normalTube F.toImmersedRegion ν (p, n)) (F.boundaryMap q)^2 =
      ‖F.boundaryMap p - F.boundaryMap q‖^2 +
        2*n*⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ + n^2 := by
    rw [dist_eq_norm]
    change ‖F.boundaryMap p + n • ν.map p - F.boundaryMap q‖^2 = _
    rw [add_sub_right_comm, shift_sq _ _ _ (ν.norm_one p)]
  rw [hform, dist_eq_norm]
  have hnk := neg_abs_le (n * ⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ)
  rw [abs_mul] at hnk
  have hdiv : |n|/s * ‖F.boundaryMap p - F.boundaryMap q‖^2 ≥
      2 * |n| * |⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ| := by
    have h1 : 2 * |⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ| ≤
        ‖F.boundaryMap p - F.boundaryMap q‖^2 / s := by
      rw [le_div_iff₀ hs]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg n)
    calc
      _ = |n| * (2 * |⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ|) := by ring
      _ ≤ |n| * (‖F.boundaryMap p - F.boundaryMap q‖^2 / s) := h2
      _ = |n|/s * ‖F.boundaryMap p - F.boundaryMap q‖^2 := by ring
  nlinarith

include tube in
/-- **Upper chord inequality.** -/
theorem chord_upper (hs : 0 < s) (p q : Boundary d) (n : ℝ) :
    dist (WorkingCollar.normalTube F.toImmersedRegion ν (p, n)) (F.boundaryMap q)^2 ≤
      (1 + |n|/s) * dist (F.boundaryMap p) (F.boundaryMap q)^2 + n^2 := by
  have hk := inner_chord_le F ν tube hs p q
  have hform : dist (WorkingCollar.normalTube F.toImmersedRegion ν (p, n)) (F.boundaryMap q)^2 =
      ‖F.boundaryMap p - F.boundaryMap q‖^2 +
        2*n*⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ + n^2 := by
    rw [dist_eq_norm]
    change ‖F.boundaryMap p + n • ν.map p - F.boundaryMap q‖^2 = _
    rw [add_sub_right_comm, shift_sq _ _ _ (ν.norm_one p)]
  rw [hform, dist_eq_norm]
  have hnk := le_abs_self (n * ⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ)
  rw [abs_mul] at hnk
  have hdiv : |n|/s * ‖F.boundaryMap p - F.boundaryMap q‖^2 ≥
      2 * |n| * |⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ| := by
    have h1 : 2 * |⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ| ≤
        ‖F.boundaryMap p - F.boundaryMap q‖^2 / s := by
      rw [le_div_iff₀ hs]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg n)
    calc
      _ = |n| * (2 * |⟪F.boundaryMap p - F.boundaryMap q, ν.map p⟫_ℝ|) := by ring
      _ ≤ |n| * (‖F.boundaryMap p - F.boundaryMap q‖^2 / s) := h2
      _ = |n|/s * ‖F.boundaryMap p - F.boundaryMap q‖^2 := by ring
  nlinarith

/-! ### Margin over the cap, up to distance `5w/16` from the rim -/

variable (u : Bool) {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ)

include tube hw in
/-- **The order-`w` margin.** Over a cap point at distance at least `5w/16` from the rim,
at every height `|n| ≤ 9w/8`, the distance to the rest of the sphere exceeds the
distance to the cap by `w/32`. -/
theorem margin_of_rim (hs : 0 < s) (hws : w ≤ s/8) {q : Boundary d} (hq : q ∈ cap i u)
    (hrim : 5*w/16 ≤ infDist (F.boundaryMap q) (F.boundaryMap '' rim i u)) {n : ℝ}
    (hn : |n| ≤ 9*w/8) :
    infDist (WorkingCollar.normalTube F.toImmersedRegion ν (q, n)) (capImage F i u) + w/32 ≤
      infDist (WorkingCollar.normalTube F.toImmersedRegion ν (q, n)) (coCapImage F i u) := by
  have hns : |n| < s := by linarith
  rw [infDist_normalTube_capImage F i u ν tube hq hns]
  apply (le_infDist (coCapImage_nonempty F i u)).mpr
  rintro z ⟨p, hp, rfl⟩
  have hdeep := le_infDist_coCapImage_of_rim F i u ν tube hs hq (by linarith) hrim
  have hqp : 5*w/16 ≤ dist (F.boundaryMap q) (F.boundaryMap p) :=
    hdeep.trans (infDist_le_dist_of_mem ⟨p, hp, rfl⟩)
  have hch := chord_lower F ν tube hs q p n
  have hr : |n|/s ≤ 9/64 := by rw [div_le_iff₀ hs]; linarith
  have hD2 : 25*w^2/256 ≤ dist (F.boundaryMap q) (F.boundaryMap p)^2 := by
    have := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ 5*w/16) hqp
    nlinarith
  have hprod : 55/64 * (25*w^2/256) ≤
      (1 - |n|/s) * dist (F.boundaryMap q) (F.boundaryMap p)^2 :=
    mul_le_mul (by linarith) hD2 (by positivity) (by linarith)
  have hnw : |n| * w ≤ 9*w/8 * w := mul_le_mul_of_nonneg_right hn hw.le
  have hsq : (|n| + w/32)^2 ≤
      dist (WorkingCollar.normalTube F.toImmersedRegion ν (q, n)) (F.boundaryMap p)^2 := by
    have he : (|n| + w/32)^2 = n^2 + |n| * w/16 + w^2/1024 := by
      rw [add_sq, sq_abs]; ring
    rw [he]
    nlinarith
  exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hsq

include tube hw in
/-- **Exact slab up to distance `5w/16` from the rim.** Over such a cap point the body is
exactly the normal slab of half-thickness `w`. -/
theorem normalTube_mem_faceBody_iff (hs : 0 < s) (hws : w ≤ s/8) (hρw : ρ ≤ w/16384)
    {q : Boundary d} (hq : q ∈ cap i u)
    (hrim : 5*w/16 ≤ infDist (F.boundaryMap q) (F.boundaryMap '' rim i u)) {t : ℝ} (ht : |t| < s) :
    WorkingCollar.normalTube F.toImmersedRegion ν (q, t) ∈ faceBody F i u w ρ hw hρ ↔ |t| ≤ w := by
  have hS := infDist_normalTube_capImage F i u ν tube hq ht
  by_cases hbig : |t| ≤ 9*w/8
  · rw [mem_faceBody_iff_of_margin F i u w ρ hw hρ hρw
      (margin_of_rim F i ν tube u hw hs hws hq hrim hbig), hS]
  · have herr := abs_le.mp (abs_faceFunction_sub_le F i u w ρ hw hρ
      (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)))
    rw [hS] at herr
    change faceFunction F i u w ρ hw hρ _ ≤ w ↔ _
    constructor <;> intro _ <;> linarith

include tube hw in
/-- On both sheets, near height `w`, the defining function is the absolute height. -/
theorem faceFunction_normalTube (hs : 0 < s) (hws : w ≤ s/8) (hρw : ρ ≤ w/16384)
    {q : Boundary d} (hq : q ∈ cap i u)
    (hrim : 5*w/16 ≤ infDist (F.boundaryMap q) (F.boundaryMap '' rim i u)) {t : ℝ}
    (hlo : 7*w/8 + ρ ≤ |t|) (hhi : |t| ≤ 9*w/8 - ρ) :
    faceFunction F i u w ρ hw hρ (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) = |t| := by
  have ht : |t| < s := by linarith
  have hS := infDist_normalTube_capImage F i u ν tube hq ht
  rw [faceFunction_eq_of_margin F i u w ρ hw hρ hρw
    (margin_of_rim F i ν tube u hw hs hws hq hrim (by linarith)) (by rw [hS]; exact hlo)
    (by rw [hS]; exact hhi), hS]

/-! ### The trench function in normal coordinates -/

include tube in
/-- The trench function over a foot `q` at height `n` is at most the squared height
defect plus the squared horizontal distance of the foot to the rim. -/
theorem trenchFunction_normalTube_le (hs : 0 < s) (j : Bool)
    (hne : (F.boundaryMap '' rim i j).Nonempty) (q : Boundary d) {n : ℝ} (hn : |n| < s) (b : ℝ) :
    trenchFunction F ν tube (F.boundaryMap '' rim i j) b
        (WorkingCollar.normalTube F.toImmersedRegion ν (q, n)) ≤
      (n - b/2)^2 + (1 + |n|/s) * infDist (F.boundaryMap q) (F.boundaryMap '' rim i j)^2 := by
  have hcl : IsClosed (rim i j) := isClosed_eq (continuous_boundary_coordinate i) continuous_const
  have hcomp : IsCompact (F.boundaryMap '' rim i j) :=
    hcl.isCompact.image F.boundaryMap.contMDiff.continuous
  obtain ⟨z, ⟨p, hp, rfl⟩, hz⟩ := hcomp.exists_infDist_eq_dist hne (F.boundaryMap q)
  have hup := chord_upper F ν tube hs q p n
  have hle : infDist (WorkingCollar.normalTube F.toImmersedRegion ν (q, n))
      (F.boundaryMap '' rim i j) ≤
      dist (WorkingCollar.normalTube F.toImmersedRegion ν (q, n)) (F.boundaryMap p) :=
    infDist_le_dist_of_mem ⟨p, hp, rfl⟩
  have hsq := mul_self_le_mul_self infDist_nonneg hle
  rw [trenchFunction, F.signedNormalHeight_normalTube ν tube q n hn, hz]
  nlinarith

include tube in
/-- **From the wall function to the rim distance.** Near the top height `b/2`, wherever the
scaled wall function is at most `b/32` (this contains the cap side of the trench wall and
its whole rounding strip), the foot is at distance at least `5b/32` from the rim. -/
theorem rim_distance_of_seamWall_le (hs : 0 < s) (j : Bool)
    (hne : (F.boundaryMap '' rim i j).Nonempty) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (q : Boundary d) {n : ℝ} (hnb : |n - b/2| ≤ b/32)
    (hwall : seamWall F ν tube (F.boundaryMap '' rim i j) b
      (WorkingCollar.normalTube F.toImmersedRegion ν (q, n)) ≤ b/32) :
    5*b/32 ≤ infDist (F.boundaryMap q) (F.boundaryMap '' rim i j) := by
  have hnabs := abs_le.mp hnb
  have hn0 : 0 ≤ n := by linarith
  have hn : |n| < s := by rw [abs_of_nonneg hn0]; linarith
  have hQ := trenchFunction_normalTube_le F i ν tube hs j hne q hn b
  rw [seamWall, div_le_iff₀ hb] at hwall
  have hr : |n|/s ≤ 17/128 := by rw [div_le_iff₀ hs, abs_of_nonneg hn0]; linarith
  have hdefect : (n - b/2)^2 ≤ (b/32)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hnb 2
  by_contra hcon
  rw [not_le] at hcon
  have hδ0 : 0 ≤ infDist (F.boundaryMap q) (F.boundaryMap '' rim i j) := infDist_nonneg
  have hδ2 : infDist (F.boundaryMap q) (F.boundaryMap '' rim i j)^2 ≤ (5*b/32)^2 :=
    pow_le_pow_left₀ hδ0 hcon.le 2
  have hprod : (1 + |n|/s) * infDist (F.boundaryMap q) (F.boundaryMap '' rim i j)^2 ≤
      (145/128) * (5*b/32)^2 :=
    mul_le_mul (by linarith) hδ2 (sq_nonneg _) (by norm_num)
  nlinarith [sq_pos_of_pos hb]

end Chord

/-! ### Margin away from the band -/

variable (u : Bool) {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ)

include hw in
/-- **Margin outside the band neighbourhood.** A point outside the open `a`-neighbourhood of
the band image and within `w + ρ` of one cap has the `w/32` margin, as soon as the two caps
are `s`-separated and `2w ≤ a`, `w ≤ s/8`. -/
theorem margin_of_avoid_band {s a : ℝ}
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    (hwa : 2*w ≤ a) (hws : w ≤ s/8) (hρw : ρ ≤ w/16384) {x : Ambient d}
    (hx : x ∉ thickening a (F.boundaryMap '' band i))
    (hnear : infDist x (capImage F i u) ≤ w + ρ) :
    infDist x (capImage F i u) + w/32 ≤ infDist x (coCapImage F i u) := by
  apply (le_infDist (coCapImage_nonempty F i u)).mpr
  rintro z ⟨p, hp, rfl⟩
  by_cases hband : p ∈ band i
  · have hfar : a ≤ dist x (F.boundaryMap p) := by
      by_contra hlt
      exact hx (mem_thickening_iff.mpr ⟨_, ⟨p, hband, rfl⟩, not_le.mp hlt⟩)
    linarith
  · have hcaps : p ∈ cap i false ∪ cap i true := not_not.mp hband
    obtain ⟨y, hy, hyd⟩ := (isCompact_capImage F i u).exists_infDist_eq_dist
      (capImage_nonempty F i u) x
    have htri := dist_triangle y x (F.boundaryMap p)
    rw [dist_comm y x] at htri
    have hfar : s ≤ dist y (F.boundaryMap p) := by
      cases u
      · rcases hcaps with h | h
        · exact absurd h hp
        · exact hsep y hy _ ⟨p, h, rfl⟩
      · rcases hcaps with h | h
        · rw [dist_comm]; exact hsep _ ⟨p, h, rfl⟩ y hy
        · exact absurd h hp
    linarith

include hw in
/-- **The body outside the band neighbourhood is the closed `w`-neighbourhood of the cap.**
In particular this holds on the closure of the region `B`, where the overshoot of the
rounded side is absent. -/
theorem mem_faceBody_iff_of_avoid_band {s a : ℝ}
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    (hwa : 2*w ≤ a) (hws : w ≤ s/8) (hρw : ρ ≤ w/16384) {x : Ambient d}
    (hx : x ∉ thickening a (F.boundaryMap '' band i)) :
    x ∈ faceBody F i u w ρ hw hρ ↔ infDist x (capImage F i u) ≤ w := by
  by_cases hnear : infDist x (capImage F i u) ≤ w + ρ
  · exact mem_faceBody_iff_of_margin F i u w ρ hw hρ hρw
      (margin_of_avoid_band F i u hw hsep hwa hws hρw hx hnear)
  · have herr := abs_le.mp (abs_faceFunction_sub_le F i u w ρ hw hρ x)
    change faceFunction F i u w ρ hw hρ x ≤ w ↔ _
    constructor <;> intro _ <;> linarith

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.inner_chord_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.chord_lower,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.chord_upper,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.margin_of_rim,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.normalTube_mem_faceBody_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.faceFunction_normalTube,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.trenchFunction_normalTube_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.rim_distance_of_seamWall_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.margin_of_avoid_band,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.mem_faceBody_iff_of_avoid_band] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

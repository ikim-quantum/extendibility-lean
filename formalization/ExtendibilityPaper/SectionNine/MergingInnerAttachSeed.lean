import ExtendibilityPaper.SectionNine.MergingInnerAttachSeedLocal
import ExtendibilityPaper.SectionNine.MergingInnerAttachSeedDisk

/-!
# The initial smooth disk of the raised rim distance

In the chart `attachingChart` of the raised parallel face over the stereographic cap, with
`G = raisedExcess = dist(chart v, rim)² - (b/2)²` and `R = capRadius`, the superlevels

  `seedDisk ε = {v | ‖v‖ ≤ R ∧ ε ≤ G v}`

are, for every sufficiently small `ε > 0`, roundifiable together with their open parts
`seedInterior ε = {v | ‖v‖ < R ∧ ε < G v}`: a smooth ambient isotopy of the hyperplane
carries them onto a round closed ball and its open ball (`exists_roundifiable_seedDisk`).

The planar model `attachingPlanar j b c` of the attaching disk is the member
`seedDisk ((1/16 + c) b²)` of the same family (`attachingPlanar_eq_seedDisk`), and the
chart image of a seed disk is the part of the raised cap at squared rim distance at least
`(b/2)² + ε` (`attachingChart_image_seedDisk`).

Hypotheses: `0 < s`, the injective normal tube and the curvature bound of the sphere at
radius `s`, reach `s` of the physical rim, `2 ≤ d` and `0 < b ≤ s/4`. No disk property and
no global bi-Lipschitz bound is assumed.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
  (curv : F.toImmersedRegion.CurvatureBound ν s)

/-- The closed superlevel of the excess inside the closed stereographic disk of the cap. -/
def seedDisk (j : Bool) (b ε : ℝ) : Set (normalHyperplane (capAxis i j)) :=
  {v | ‖v‖ ≤ capRadius ∧ ε ≤ raisedExcess F i ν hs tube j b v}

/-- The open superlevel of the excess inside the open stereographic disk of the cap. -/
def seedInterior (j : Bool) (b ε : ℝ) : Set (normalHyperplane (capAxis i j)) :=
  {v | ‖v‖ < capRadius ∧ ε < raisedExcess F i ν hs tube j b v}

theorem isCompact_seedDisk (j : Bool) (b ε : ℝ) : IsCompact (seedDisk F i ν hs tube j b ε) :=
  (isCompact_closedBall (0 : normalHyperplane (capAxis i j)) capRadius).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).and
      (isClosed_le continuous_const (continuous_raisedExcess F i ν hs tube j b)))
    (fun _ hv => mem_closedBall_zero_iff.mpr hv.1)

theorem isOpen_seedInterior (j : Bool) (b ε : ℝ) : IsOpen (seedInterior F i ν hs tube j b ε) :=
  (isOpen_lt continuous_norm continuous_const).and
    (isOpen_lt continuous_const (continuous_raisedExcess F i ν hs tube j b))

theorem seedInterior_subset_seedDisk (j : Bool) (b ε : ℝ) :
    seedInterior F i ν hs tube j b ε ⊆ seedDisk F i ν hs tube j b ε :=
  fun _ hv => ⟨hv.1.le, hv.2.le⟩

theorem seedDisk_antitone (j : Bool) (b : ℝ) {ε ε' : ℝ} (h : ε ≤ ε') :
    seedDisk F i ν hs tube j b ε' ⊆ seedDisk F i ν hs tube j b ε :=
  fun _ hv => ⟨hv.1, h.trans hv.2⟩

/-- Off the rim sphere the foot is off the physical rim. -/
theorem footRimDistance_pos_of_norm_ne (hd : 2 ≤ d) (j : Bool)
    {v : normalHyperplane (capAxis i j)} (hv : ‖v‖ ≠ capRadius) :
    0 < footRimDistance F i j v := by
  unfold footRimDistance
  rw [← (isCompact_rimImage F i j).isClosed.notMem_iff_infDist_pos (physical_rim_nonempty F i hd j)]
  rintro ⟨q, hq, hqe⟩
  have hqv : q = inverseStereoSphere (capAxis i j) (capAxis_norm i j) v :=
    F.boundaryMap_injective hqe
  have hsq := (inverseStereoSphere_mem_rim i j v).mp (hqv ▸ hq)
  exact hv ((sq_eq_sq₀ (norm_nonneg v) capRadius_pos.le).mp hsq)

/-- The excess is positive off the rim sphere, in particular in the open disk of the cap. -/
theorem raisedExcess_pos_of_norm_ne (hd : 2 ≤ d) (j : Bool) {b : ℝ} (hb : 0 < b)
    (hbs : b ≤ s/4) {v : normalHyperplane (capAxis i j)} (hv : ‖v‖ ≠ capRadius) :
    0 < raisedExcess F i ν hs tube j b v :=
  (raisedExcess_pos_iff F i ν hs tube hd j hb hbs v).mpr
    (footRimDistance_pos_of_norm_ne F i hd j hv)

/-- The excess vanishes on the rim sphere. -/
theorem raisedExcess_eq_zero_of_norm_eq (hd : 2 ≤ d) (j : Bool) {b : ℝ} (hb : 0 < b)
    (hbs : b ≤ s/4) {v : normalHyperplane (capAxis i j)} (hv : ‖v‖ = capRadius) :
    raisedExcess F i ν hs tube j b v = 0 :=
  raisedExcess_eq_zero_of_foot_mem_rim F i ν hs tube hd j hb hbs
    ((inverseStereoSphere_mem_rim i j v).mpr (by rw [hv]))

include curv in
/-- **The initial smooth disk.** For every sufficiently small `ε > 0` the superlevel
`{‖v‖ ≤ R, ε ≤ G}` of the raised rim-distance excess in the stereographic cap is carried
by a smooth ambient isotopy of the hyperplane onto a round closed ball, and its open part
`{‖v‖ < R, ε < G}` onto the open ball. -/
theorem exists_roundifiable_seedDisk (hd : 2 ≤ d) (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      SmoothRoundIsotopy.Roundifiable (seedDisk F i ν hs tube j b ε)
        (seedInterior F i ν hs tube j b ε) 0 := by
  obtain ⟨η, hη, hηR, hdom, _, hin, _⟩ := exists_seed_collar F i ν hs tube curv hd j hΓ hb hbs
  exact Seed.roundifiable_superlevel hη hηR (continuous_raisedExcess F i ν hs tube j b)
    (fun v hv => raisedExcess_pos_of_norm_ne F i ν hs tube hd j hb hbs hv.ne)
    (fun v hv => raisedExcess_eq_zero_of_norm_eq F i ν hs tube hd j hb hbs hv)
    ((contDiffOn_raisedExcess F i ν hs tube curv j hΓ b).mono (fun v hv => hdom v (le_of_lt hv)))
    hin

include curv in
/-- The same statement as a diffeomorphism of the hyperplane: a small seed disk is the
image of a round closed ball, its open part the image of the open ball and its edge
`{‖v‖ < R, G = ε}` the image of the round sphere. -/
theorem exists_diffeomorph_seedDisk (hd : 2 ≤ d) (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∃ r > 0, ∃ Φ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
        Φ '' closedBall 0 r = seedDisk F i ν hs tube j b ε ∧
        Φ '' ball 0 r = seedInterior F i ν hs tube j b ε ∧
        Φ '' sphere 0 r = {v | ‖v‖ < capRadius ∧ raisedExcess F i ν hs tube j b v = ε} := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_roundifiable_seedDisk F i ν hs tube curv hd j hΓ hb hbs
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨B, _, hB⟩ := h ε hε hεε₀
  obtain ⟨r, hr, _, H, _, _, _, hclosed, hopen, _⟩ := hB 1 one_pos
  have hc : (H 1).symm '' closedBall 0 r = seedDisk F i ν hs tube j b ε := by
    rw [← hclosed, ← image_comp]
    simp
  have ho : (H 1).symm '' ball 0 r = seedInterior F i ν hs tube j b ε := by
    rw [← hopen, ← image_comp]
    simp
  refine ⟨r, hr, (H 1).symm, hc, ho, ?_⟩
  have hsph : sphere (0 : normalHyperplane (capAxis i j)) r = closedBall 0 r \ ball 0 r := by
    ext v
    simp only [mem_sphere_iff_norm, sub_zero, Set.mem_sdiff, mem_closedBall_zero_iff,
      mem_ball_zero_iff, not_lt]
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  have hinj : Function.Injective (fun v => (H 1).symm v) := (H 1).symm.injective
  rw [hsph, Set.image_sdiff hinj, hc, ho]
  ext v
  simp only [seedDisk, seedInterior, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
  constructor
  · rintro ⟨⟨hv, hge⟩, hnot⟩
    have hlt : ‖v‖ < capRadius := by
      refine lt_of_le_of_ne hv (fun heq => ?_)
      rw [raisedExcess_eq_zero_of_norm_eq F i ν hs tube hd j hb hbs heq] at hge
      linarith
    exact ⟨hlt, le_antisymm (hnot hlt) hge⟩
  · rintro ⟨hv, heq⟩
    exact ⟨⟨hv.le, heq.ge⟩, fun _ => heq.le⟩

/-- The planar model of the attaching disk is a member of the seed family. -/
theorem attachingPlanar_eq_seedDisk (j : Bool) (b c : ℝ) :
    attachingPlanar F i ν hs tube j b c = seedDisk F i ν hs tube j b ((1/16 + c) * b^2) := by
  ext v
  simp only [attachingPlanar, seedDisk, raisedExcess, raisedRimDistanceSq, Set.mem_ofPred_eq,
    mem_closedBall_zero_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- **The seed disk on the raised face.** Its chart image is the part of the raised cap
whose squared distance to the physical rim is at least `(b/2)² + ε`. -/
theorem attachingChart_image_seedDisk (j : Bool) (b ε : ℝ) :
    attachingChart F i ν hs tube j b '' seedDisk F i ν hs tube j b ε =
      F.outerBoundaryMap ν hs tube (b/2) '' {q | q ∈ cap i j ∧
        (b/2)^2 + ε ≤ infDist (F.outerBoundaryMap ν hs tube (b/2) q) (F.boundaryMap '' rim i j)^2} := by
  have hcap := cap_stereographic F i j
  ext x
  constructor
  · rintro ⟨v, ⟨hv, hε⟩, rfl⟩
    have hmem : F.stereographicBoundaryParam (capAxis i j) (capAxis_norm i j) v ∈
        capImage F i j := by
      rw [← hcap]; exact ⟨v, mem_closedBall_zero_iff.mpr hv, rfl⟩
    obtain ⟨q', hq', hqeq⟩ := hmem
    have hq : q' = inverseStereoSphere (capAxis i j) (capAxis_norm i j) v :=
      F.boundaryMap_injective hqeq
    refine ⟨inverseStereoSphere (capAxis i j) (capAxis_norm i j) v, ⟨hq ▸ hq', ?_⟩, rfl⟩
    unfold raisedExcess raisedRimDistanceSq at hε
    rw [attachingChart_eq_outer] at hε
    linarith
  · rintro ⟨q, ⟨hq, hε⟩, rfl⟩
    have hmem : F.boundaryMap q ∈ capImage F i j := ⟨q, hq, rfl⟩
    rw [← hcap] at hmem
    obtain ⟨v, hv, hveq⟩ := hmem
    have hvq : inverseStereoSphere (capAxis i j) (capAxis_norm i j) v = q :=
      F.boundaryMap_injective hveq
    refine ⟨v, ⟨mem_closedBall_zero_iff.mp hv, ?_⟩, ?_⟩
    · unfold raisedExcess raisedRimDistanceSq
      rw [attachingChart_eq_outer, hvq]
      linarith
    · rw [attachingChart_eq_outer, hvq]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.Seed.two_mul_le_fderiv_radialDeriv,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.Seed.exists_radial_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.Seed.roundifiable_superlevel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.rimLatitude_foot,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_latitude_le_rim_distance,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_foot_lower_bound,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_quadratic_lower_bound,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiffOn_raisedExcess,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.sphere_subset_seedDomain,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_seed_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_roundifiable_seedDisk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_diffeomorph_seedDisk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingPlanar_eq_seedDisk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingChart_image_seedDisk] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_roundifiable_seedDisk
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_diffeomorph_seedDisk
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_seed_collar

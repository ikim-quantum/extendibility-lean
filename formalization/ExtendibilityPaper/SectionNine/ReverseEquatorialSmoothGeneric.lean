import ExtendibilityPaper.SectionNine.ReverseEquatorialCutReplacement
import ExtendibilityPaper.SectionNine.ReverseEquatorialSmoothHeight

/-! # The equatorial cut for an arbitrary admissible height

The properties of the equatorial cut use only four facts about its height
over the smoothed base: it stays within the width of the midpoint, it is
the midpoint on the base rim, it reads the midpoint at the foot within half
the width, and it is continuous. They are proved here for every such
height, so that the smooth height inherits them. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff NNReal Manifold
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothedRoundedLens
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut

variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))

/-- The facts about a height over the base used by the equatorial cut. -/
structure IsCutHeight (w : ℝ) (m : Ambient d → ℝ) : Prop where
  lower : ∀ z, smoothedSheetHeight d ρ f hf z - w ≤ m z
  upper : ∀ z, m z ≤ smoothedSheetHeight d ρ g hg z + w
  rim : ∀ z ∈ baseRim d ρ f, m z = smoothedEquatorHeight d ρ f g hf hg z
  near : ∀ z, infDist z (baseRim d ρ f) ≤ w/2 →
    m z = smoothedEquatorHeight d ρ f g hf hg (foot d ρ hρ f hf z)
  continuous : Continuous m

/-- The cut with a given height. -/
def gcut (m : Ambient d → ℝ) : Set (WithLp 2 (Ambient d × ℝ)) := graphPoint m '' baseDisk d ρ f

/-- The part of the body on and above the cut. -/
def gupper (η b : ℝ) (m : Ambient d → ℝ) : Set (WithLp 2 (Ambient d × ℝ)) :=
  {p | p ∈ smoothedRoundedLens d ρ hρ f g hf hg η b ∧ m p.fst ≤ p.snd}

/-- The part of the body on and below the cut. -/
def glower (η b : ℝ) (m : Ambient d → ℝ) : Set (WithLp 2 (Ambient d × ℝ)) :=
  {p | p ∈ smoothedRoundedLens d ρ hρ f g hf hg η b ∧ p.snd ≤ m p.fst}

variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable {η b w : ℝ} {m : Ambient d → ℝ}

local notation "μ" => smoothedEquatorHeight d ρ f g hf hg
local notation "lo" => smoothedSheetHeight d ρ f hf
local notation "up" => smoothedSheetHeight d ρ g hg
local notation "σ" => smoothedLensSide d ρ hρ f hf
local notation "S" => baseRim d ρ f
local notation "Z" => baseDisk d ρ f
local notation "Φ" => smoothedRoundedLensFunction d ρ hρ f g hf hg η b
local notation "K" => smoothedRoundedLens d ρ hρ f g hf hg η b

include hfg horder in
/-- The continuous corrected height of the accepted cut is admissible. -/
theorem isCutHeight_cutHeight (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ) :
    IsCutHeight d ρ hρ f g hf hg w (cutHeight d ρ hρ f g hf hg w) where
  lower := cutHeight_lower d ρ hρ f g hf hg hfg horder hw
  upper := cutHeight_upper d ρ hρ f g hf hg hfg horder hw
  rim := fun _ hz => cutHeight_of_mem_rim d ρ hρ f g hf hg w hz
  near := fun _ hz => correctedHeight_of_near _ _ hw _ hz
  continuous := continuous_cutHeight d ρ hρ f g hf hg hρ₁ hw hwR

section Body
variable (hm : IsCutHeight d ρ hρ f g hf hg w m) (hη : 0 < η) (hw : 0 < w)
  (hwb : 2*w + 2*η ≤ b)
include hm hη hw hwb

theorem graph_mem_iff (z : Ambient d) : graphPoint m z ∈ K ↔ z ∈ Z := by
  rw [← side_nonpos_iff d ρ hρ f hf]
  exact graph_mem_lens_iff hη (by linarith) (hm.lower z) (hm.upper z)

theorem gcut_subset_lens : gcut d ρ f m ⊆ K := by
  rintro _ ⟨z, hz, rfl⟩
  exact (graph_mem_iff d ρ hρ f g hf hg hm hη hw hwb z).mpr hz

theorem graph_boundary (z : Ambient d) : Φ (graphPoint m z) = 0 ↔ z ∈ S := by
  rw [← side_zero_iff d ρ hρ f hf]
  exact graph_boundary_iff hη (by linarith) (hm.lower z) (hm.upper z)

/-- The cut meets the boundary of the body exactly in the midpoint equator. -/
theorem gcut_inter_boundary :
    gcut d ρ f m ∩ {p | Φ p = 0} = smoothedEquator d ρ f g hf hg := by
  ext p
  constructor
  · rintro ⟨⟨z, _, rfl⟩, hp⟩
    obtain ⟨x, hx, rfl⟩ := (graph_boundary d ρ hρ f g hf hg hm hη hw hwb z).mp hp
    refine ⟨x, hx, ?_⟩
    change WithLp.toLp 2 (smoothedSheetBase d ρ f x, μ (smoothedSheetBase d ρ f x)) =
      WithLp.toLp 2 (smoothedSheetBase d ρ f x, m (smoothedSheetBase d ρ f x))
    rw [hm.rim _ ⟨x, hx, rfl⟩]
  · rintro ⟨x, hx, rfl⟩
    have hz : smoothedSheetBase d ρ f x ∈ S := ⟨x, hx, rfl⟩
    have he : graphEquatorMap (smoothedSheetBase d ρ f) μ x =
        graphPoint m (smoothedSheetBase d ρ f x) := by
      change WithLp.toLp 2 (smoothedSheetBase d ρ f x, μ (smoothedSheetBase d ρ f x)) =
        WithLp.toLp 2 (smoothedSheetBase d ρ f x, m (smoothedSheetBase d ρ f x))
      rw [hm.rim _ hz]
    rw [he]
    exact ⟨⟨_, baseRim_subset_baseDisk d ρ f hz, rfl⟩,
      (graph_boundary d ρ hρ f g hf hg hm hη hw hwb _).mpr hz⟩

/-- Near the rim the defining function restricted to the cut is the side
function, whose differential is bounded below. -/
theorem gcut_transverse (hηsmall : η ≤ 1/8) {z : Ambient d} (hz : -(η/2) < σ z) :
    fderiv ℝ (fun x => Φ (graphPoint m x)) z = fderiv ℝ σ z ∧ (1/2:ℝ) ≤ ‖fderiv ℝ σ z‖ := by
  refine ⟨fderiv_lens_graph hη (by linarith) (smoothedLensSide_contDiff d ρ hρ f hf).continuous
    hm.lower hm.upper hz, ?_⟩
  exact nearIdentityDiskDefiningFunction_derivative_bound_below _
    (smoothNearIdentityAtScale_contDiff d hρ (diskSheetBase_lipschitz_deviation hf)) hηsmall
    (show -2*η ≤ smoothedLensSide d ρ hρ f hf z by linarith)

theorem gclearance_upper (z : Ambient d) {q : WithLp 2 (Ambient d × ℝ)}
    (hq : up q.fst + b - 2*η ≤ q.snd) : (b - 2*η - w)/2 ≤ dist (graphPoint m z) q :=
  clearance_upper (smoothedSheetHeight_spec d hρ g hg).2.1 (hm.upper z) hq

theorem gclearance_lower (z : Ambient d) {q : WithLp 2 (Ambient d × ℝ)}
    (hq : q.snd ≤ lo q.fst - b + 2*η) : (b - 2*η - w)/2 ≤ dist (graphPoint m z) q :=
  clearance_lower (smoothedSheetHeight_spec d hρ f hf).2.1 (hm.lower z) hq

theorem graph_infDist_boundary_ge (z : Ambient d) :
    min (infDist z S) ((b - 2*η - w)/2) ≤ infDist (graphPoint m z) {p | Φ p = 0} := by
  rcases ({p | Φ p = 0} : Set (WithLp 2 (Ambient d × ℝ))).eq_empty_or_nonempty with he | hne
  · rw [he, infDist_empty]
    by_cases hS : (S).Nonempty
    · obtain ⟨y, hy⟩ := hS
      have hmem : graphPoint m y ∈ ({p | Φ p = 0} : Set (WithLp 2 (Ambient d × ℝ))) :=
        (graph_boundary d ρ hρ f g hf hg hm hη hw hwb y).mpr hy
      rw [he] at hmem
      exact absurd hmem (notMem_empty _)
    · rw [not_nonempty_iff_eq_empty.mp hS, infDist_empty]
      exact min_le_left _ _
  · rw [le_infDist hne]
    intro q hq
    have h := cut_dist_boundary_ge (ψ := σ) hη (smoothedSheetHeight_spec d hρ f hf).2.1
      (smoothedSheetHeight_spec d hρ g hg).2.1 (hm.lower z) (hm.upper z) hq
    rw [side_level_eq d ρ hρ f hf] at h
    exact h

/-- The two pieces meet exactly in the cut. -/
theorem gupper_inter_glower :
    gupper d ρ hρ f g hf hg η b m ∩ glower d ρ hρ f g hf hg η b m = gcut d ρ f m := by
  ext p
  constructor
  · rintro ⟨⟨hK, h1⟩, ⟨_, h2⟩⟩
    have hs := (roundedGraphLens_subset_constraints hη b _ _ _ hK).1
    refine ⟨p.fst, (side_nonpos_iff d ρ hρ f hf p.fst).mp hs, ?_⟩
    have he : p.snd = m p.fst := le_antisymm h2 h1
    change WithLp.toLp 2 (p.fst, m p.fst) = p
    rw [← he]
    rfl
  · rintro ⟨z, hz, rfl⟩
    have hK := (graph_mem_iff d ρ hρ f g hf hg hm hη hw hwb z).mpr hz
    exact ⟨⟨hK, le_rfl⟩, ⟨hK, le_rfl⟩⟩

end Body

theorem gupper_union_glower :
    gupper d ρ hρ f g hf hg η b m ∪ glower d ρ hρ f g hf hg η b m = K := by
  ext p
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases le_total (m p.fst) p.snd with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩

section Ribbon
variable (hm : IsCutHeight d ρ hρ f g hf hg w m) (hη : 0 < η) (hw : 0 < w)
  (hwR : w < baseReach d ρ) (hwb : 2*w + 2*η ≤ b)
include hfg horder hm hη hw hwR hwb

/-- Within half the width the cut is the horizontal normal ribbon of the
equator, and its distance to the boundary of the body is its depth. -/
theorem gcut_ribbon (hηb : 2*η ≤ b) {z : Ambient d} (hne : (S).Nonempty)
    (hz : infDist z S ≤ w/2) :
    foot d ρ hρ f hf z ∈ S ∧
    graphPoint m z = WithLp.toLp 2 (z, μ (foot d ρ hρ f hf z)) ∧
    (WithLp.toLp 2 (foot d ρ hρ f hf z, μ (foot d ρ hρ f hf z)) : WithLp 2 (Ambient d × ℝ)) ∈
      smoothedEquator d ρ f g hf hg ∧
    dist (graphPoint m z)
      (WithLp.toLp 2 (foot d ρ hρ f hf z, μ (foot d ρ hρ f hf z))) = infDist z S ∧
    infDist (graphPoint m z) {p | Φ p = 0} = infDist z S := by
  have hmem : z ∈ thickening (baseReach d ρ) S :=
    (mem_thickening_iff_infDist_lt hne).mpr (by linarith)
  have hfoot : foot d ρ hρ f hf z ∈ S := extension_mem _ hmem
  have hpt : graphPoint m z = WithLp.toLp 2 (z, μ (foot d ρ hρ f hf z)) := by
    change WithLp.toLp 2 (z, m z) = _
    rw [hm.near z hz]
  have heq : (WithLp.toLp 2 (foot d ρ hρ f hf z, μ (foot d ρ hρ f hf z)) :
      WithLp 2 (Ambient d × ℝ)) ∈ smoothedEquator d ρ f g hf hg := by
    obtain ⟨x, hx, hxe⟩ := hfoot
    exact ⟨x, hx, by rw [← hxe]; rfl⟩
  have hdist : dist (graphPoint m z)
      (WithLp.toLp 2 (foot d ρ hρ f hf z, μ (foot d ρ hρ f hf z))) = infDist z S := by
    rw [hpt, dist_same_height]
    exact dist_extension _ hmem
  refine ⟨hfoot, hpt, heq, hdist, ?_⟩
  have hlevel := smoothedEquator_subset_roundedLens_level hρ hf hg hfg horder hη hηb heq
  apply le_antisymm
  · rw [← hdist]
    exact infDist_le_dist_of_mem hlevel
  · have h := graph_infDist_boundary_ge d ρ hρ f g hf hg hm hη hw hwb (η := η) (b := b) z
    have hmin : infDist z S ≤ min (infDist z S) ((b - 2*η - w)/2) :=
      le_min le_rfl (by linarith)
    exact hmin.trans h

/-- The cut leaves the open collar of the boundary exactly at depth equal
to the collar width. -/
theorem graph_mem_collar_iff (hηb : 2*η ≤ b) {a : ℝ} (ha : a ≤ w/2) (hne : (S).Nonempty)
    (z : Ambient d) :
    graphPoint m z ∈ thickening a {p | Φ p = 0} ↔ infDist z S < a := by
  obtain ⟨y, hy⟩ := hne
  have hlevel : ({p | Φ p = 0} : Set (WithLp 2 (Ambient d × ℝ))).Nonempty :=
    ⟨_, (graph_boundary d ρ hρ f g hf hg hm hη hw hwb y).mpr hy⟩
  rw [mem_thickening_iff_infDist_lt hlevel]
  constructor
  · intro h
    have hge := graph_infDist_boundary_ge d ρ hρ f g hf hg hm hη hw hwb (η := η) (b := b) z
    by_contra hcon
    have h1 : a ≤ min (infDist z S) ((b - 2*η - w)/2) :=
      le_min (not_lt.mp hcon) (by linarith)
    linarith
  · intro h
    rw [(gcut_ribbon d ρ hρ f g hf hg hfg horder hm hη hw hwR hwb hηb ⟨y, hy⟩
      (by linarith : infDist z S ≤ w/2)).2.2.2.2]
    exact h

/-- The part of the cut outside the open collar is the graph over the base
points of depth at least the collar width. -/
theorem gcut_diff_collar (hηb : 2*η ≤ b) {a : ℝ} (ha : a ≤ w/2) (hne : (S).Nonempty) :
    gcut d ρ f m \ thickening a {p | Φ p = 0} =
      graphPoint m '' {z | z ∈ Z ∧ a ≤ infDist z S} := by
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hp⟩
    exact ⟨z, ⟨hz, not_lt.mp fun h => hp
      ((graph_mem_collar_iff d ρ hρ f g hf hg hfg horder hm hη hw hwR hwb hηb ha hne z).mpr h)⟩,
      rfl⟩
  · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, fun h => not_lt.mpr hza
      ((graph_mem_collar_iff d ρ hρ f g hf hg hfg horder hm hη hw hwR hwb hηb ha hne z).mp h)⟩

end Ribbon

section Homeomorphs
variable (hm : IsCutHeight d ρ hρ f g hf hg w m) (hη : 0 < η) (hb : 4*η ≤ b) (hw : 0 < w)
  (hwb : 2*w + 2*η ≤ b)

include hm in
/-- The cut is the image of the closed unit disk under the graph embedding. -/
theorem exists_gcut_homeomorph :
    ∃ h : closedBall (0:Ambient d) 1 ≃ₜ ↥(gcut d ρ f m),
      ∀ x, (h x).val = graphPoint m (smoothedSheetBase d ρ f x.val) := by
  let φ : closedBall (0:Ambient d) 1 → WithLp 2 (Ambient d × ℝ) :=
    fun x => graphPoint m (smoothedSheetBase d ρ f x.val)
  have hc : Continuous φ :=
    (continuous_graphPoint hm.continuous).comp
      ((continuous_base d ρ hρ f hf).comp continuous_subtype_val)
  have hi : Function.Injective φ := fun x y h =>
    Subtype.ext (injective_base d ρ hρ f hf (graphPoint_injective _ h))
  have hemb := (hc.isClosedEmbedding hi).isEmbedding
  have hrange : range φ = gcut d ρ f m := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x.val, x.property, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange), fun x => rfl⟩

include hfg horder hm hη hb hw hwb in
/-- The piece above the cut is a topological closed ball. -/
theorem exists_gupper_homeomorph :
    Nonempty (closedBall (0:Ambient (d+1)) 1 ≃ₜ ↥(gupper d ρ hρ f g hf hg η b m)) := by
  let e := (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
    (diskSheetBase_lipschitz_deviation hf)).toHomeomorph
  have hbase : e '' closedBall (0:Ambient d) 1 = {z | σ z ≤ 0} := by
    ext z
    exact (side_nonpos_iff d ρ hρ f hf z).symm
  have hLc := continuous_roundedGraphLensUpper (b := b) hη
    (smoothedLensSide_contDiff d ρ hρ f hf).continuous
    (smoothedSheetHeight_spec d hρ g hg).1.continuous
  have hgap : ∀ x ∈ e '' closedBall (0:Ambient d) 1,
      m x < roundedGraphLensUpper η b hη σ up x := by
    intro x _
    have h1 := hm.upper x
    have hθ := (smoothMaximumZeroThreshold_mem hη (σ x)).1
    unfold roundedGraphLensUpper
    linarith
  let H1 := verticalIntervalHomeomorphOver e (closedBall (0:Ambient d) 1) m
    (roundedGraphLensUpper η b hη σ up) hm.continuous hLc hgap
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient d) ℝ).symm.toHomeomorph
  have hset : T '' verticalIntervalRegion (e '' closedBall (0:Ambient d) 1) m
      (roundedGraphLensUpper η b hη σ up) = gupper d ρ hρ f g hf hg η b m := by
    rw [hbase]
    exact (upperPiece_eq hη hb (smoothedSheetHeight_le ρ hf hg hfg horder) (fun z => by
      have h1 := hm.lower z
      linarith)).symm
  exact ⟨(euclideanClosedCylinderBallHomeomorph d).symm.trans
    (H1.trans ((T.image _).trans (Homeomorph.setCongr hset)))⟩

include hfg horder hm hη hb hw hwb in
/-- The piece below the cut is a topological closed ball. -/
theorem exists_glower_homeomorph :
    Nonempty (closedBall (0:Ambient (d+1)) 1 ≃ₜ ↥(glower d ρ hρ f g hf hg η b m)) := by
  let e := (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
    (diskSheetBase_lipschitz_deviation hf)).toHomeomorph
  have hbase : e '' closedBall (0:Ambient d) 1 = {z | σ z ≤ 0} := by
    ext z
    exact (side_nonpos_iff d ρ hρ f hf z).symm
  have hLc := continuous_roundedGraphLensLower (b := b) hη
    (smoothedLensSide_contDiff d ρ hρ f hf).continuous
    (smoothedSheetHeight_spec d hρ f hf).1.continuous
  have hgap : ∀ x ∈ e '' closedBall (0:Ambient d) 1,
      roundedGraphLensLower η b hη σ lo x < m x := by
    intro x _
    have h1 := hm.lower x
    have hθ := (smoothMaximumZeroThreshold_mem hη (σ x)).1
    unfold roundedGraphLensLower
    linarith
  let H1 := verticalIntervalHomeomorphOver e (closedBall (0:Ambient d) 1)
    (roundedGraphLensLower η b hη σ lo) m hLc hm.continuous hgap
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient d) ℝ).symm.toHomeomorph
  have hset : T '' verticalIntervalRegion (e '' closedBall (0:Ambient d) 1)
      (roundedGraphLensLower η b hη σ lo) m = glower d ρ hρ f g hf hg η b m := by
    rw [hbase]
    exact (lowerPiece_eq hη hb (smoothedSheetHeight_le ρ hf hg hfg horder) (fun z => by
      have h1 := hm.upper z
      linarith)).symm
  exact ⟨(euclideanClosedCylinderBallHomeomorph d).symm.trans
    (H1.trans ((T.image _).trans (Homeomorph.setCongr hset)))⟩

end Homeomorphs

section Sides
variable (hm : IsCutHeight d ρ hρ f g hf hg w m) (hη : 0 < η) (hw : 0 < w)
  (hwb : 2*w + 2*η ≤ b)
include hfg horder hm hη hw hwb

theorem gboundary_above_iff {q : WithLp 2 (Ambient d × ℝ)} (hq : Φ q = 0) :
    m q.fst ≤ q.snd ↔ μ q.fst ≤ q.snd := by
  have hl := hm.lower q.fst
  have hu := hm.upper q.fst
  have hle := smoothedSheetHeight_le ρ hf hg hfg horder q.fst
  have hmid := equatorHeight_eq d ρ f g hf hg q.fst
  rcases boundary_trichotomy hη hq with h | h | h
  · rw [hm.rim _ ((side_zero_iff d ρ hρ f hf _).mp h.1)]
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · exact ⟨fun h' => by linarith, fun h' => by linarith⟩

theorem gboundary_below_iff {q : WithLp 2 (Ambient d × ℝ)} (hq : Φ q = 0) :
    q.snd ≤ m q.fst ↔ q.snd ≤ μ q.fst := by
  have hl := hm.lower q.fst
  have hu := hm.upper q.fst
  have hle := smoothedSheetHeight_le ρ hf hg hfg horder q.fst
  have hmid := equatorHeight_eq d ρ f g hf hg q.fst
  rcases boundary_trichotomy hη hq with h | h | h
  · rw [hm.rim _ ((side_zero_iff d ρ hρ f hf _).mp h.1)]
  · exact ⟨fun h' => by linarith, fun h' => by linarith⟩
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩

end Sides

variable (η b)
variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)

local notation "F" => SmoothedRoundedLens.diskEmbedding d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "A" => ambientEquiv d

/-- The equatorial cut of the smooth disk embedding of the rounded lens for
an arbitrary admissible height. -/
def genericEquatorialCut (hm : IsCutHeight d ρ hρ f g hf hg w m) (hw : 0 < w)
    (hwR : w < baseReach d ρ) (hwb : 2*w + 2*η ≤ b) (hS : (S).Nonempty) :
    EquatorialCut (F) (w/2) ((b - 2*η - w)/2) where
  cut := A '' gcut d ρ f m
  upper := A '' gupper d ρ hρ f g hf hg η b m
  lower := A '' glower d ρ hρ f g hf hg η b m
  top := A '' {q | Φ q = 0 ∧ up q.fst + b - 2*η ≤ q.snd}
  bottom := A '' {q | Φ q = 0 ∧ q.snd ≤ lo q.fst - b + 2*η}
  cut_disk := by
    obtain ⟨h, _⟩ := exists_gcut_homeomorph d ρ hρ f g hf hg hm
    exact ⟨h.trans ((A).toHomeomorph.image _)⟩
  cut_subset := by
    rw [diskEmbedding_image_eq]
    exact image_mono (gcut_subset_lens d ρ hρ f g hf hg hm hη hw hwb)
  cut_rim := by
    rw [diskEmbedding_boundary_eq, ← image_inter (A).injective,
      gcut_inter_boundary d ρ hρ f g hf hg hm hη hw hwb,
      SmoothedRoundedLens.diskEmbedding_equator]
  cover := by
    rw [diskEmbedding_image_eq, ← image_union, gupper_union_glower]
  inter := by
    rw [← image_inter (A).injective, gupper_inter_glower d ρ hρ f g hf hg hm hη hw hwb]
  upper_ball := by
    obtain ⟨h⟩ := exists_gupper_homeomorph d ρ hρ f g hf hg hfg horder hm hη hb hw hwb
    exact ⟨h.trans ((A).toHomeomorph.image _)⟩
  lower_ball := by
    obtain ⟨h⟩ := exists_glower_homeomorph d ρ hρ f g hf hg hfg horder hm hη hb hw hwb
    exact ⟨h.trans ((A).toHomeomorph.image _)⟩
  upper_boundary := by
    rw [diskEmbedding_boundary_eq, ← image_inter (A).injective, diskEmbedding_upperPatch]
    congr 1
    ext q
    constructor
    · rintro ⟨⟨_, h1⟩, hq⟩
      exact ⟨hq, (gboundary_above_iff d ρ hρ f g hf hg hfg horder hm hη hw hwb hq).mp h1⟩
    · rintro ⟨hq, h1⟩
      exact ⟨⟨le_of_eq hq,
        (gboundary_above_iff d ρ hρ f g hf hg hfg horder hm hη hw hwb hq).mpr h1⟩, hq⟩
  lower_boundary := by
    rw [diskEmbedding_boundary_eq, ← image_inter (A).injective, diskEmbedding_lowerPatch]
    congr 1
    ext q
    constructor
    · rintro ⟨⟨_, h1⟩, hq⟩
      exact ⟨hq, (gboundary_below_iff d ρ hρ f g hf hg hfg horder hm hη hw hwb hq).mp h1⟩
    · rintro ⟨hq, h1⟩
      exact ⟨⟨le_of_eq hq,
        (gboundary_below_iff d ρ hρ f g hf hg hfg horder hm hη hw hwb hq).mpr h1⟩, hq⟩
  ribbon := by
    rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩ hx
    rw [diskEmbedding_boundary_eq, infDist_image (A).isometry] at hx ⊢
    have hge := graph_infDist_boundary_ge d ρ hρ f g hf hg hm hη hw hwb (η := η) (b := b) z
    have hz : infDist z S ≤ w/2 := by
      by_contra hcon
      have h1 : w/2 ≤ min (infDist z S) ((b - 2*η - w)/2) :=
        le_min (not_le.mp hcon).le (by linarith)
      linarith
    obtain ⟨_, _, heq, hdist, hinf⟩ := gcut_ribbon d ρ hρ f g hf hg hfg horder hm hη hw hwR hwb
      (by linarith : 2*η ≤ b) hS hz
    refine ⟨A (WithLp.toLp 2 (foot d ρ hρ f hf z, μ (foot d ρ hρ f hf z))), ?_, ?_⟩
    · rw [SmoothedRoundedLens.diskEmbedding_equator]
      exact ⟨_, heq, rfl⟩
    · rw [(A).dist_map, hdist, hinf]
  core := by
    rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩
    rw [diskEmbedding_boundary_eq, infDist_image (A).isometry]
    have hge := graph_infDist_boundary_ge d ρ hρ f g hf hg hm hη hw hwb (η := η) (b := b) z
    by_cases hz : infDist z S ≤ w/2
    · right
      obtain ⟨_, _, heq, hdist, hinf⟩ := gcut_ribbon d ρ hρ f g hf hg hfg horder hm hη hw hwR hwb
        (by linarith : 2*η ≤ b) hS hz
      refine ⟨A (WithLp.toLp 2 (foot d ρ hρ f hf z, μ (foot d ρ hρ f hf z))), ?_, ?_⟩
      · rw [SmoothedRoundedLens.diskEmbedding_equator]
        exact ⟨_, heq, rfl⟩
      · rw [(A).dist_map, hdist, hinf]
    · left
      exact (min_le_min_right _ (not_le.mp hz).le).trans hge
  top_subset := by
    rw [diskEmbedding_upperPatch]
    apply image_mono
    rintro q ⟨hq, h⟩
    have hle := smoothedSheetHeight_le ρ hf hg hfg horder q.fst
    have hmid := equatorHeight_eq d ρ f g hf hg q.fst
    exact ⟨hq, by linarith⟩
  bottom_subset := by
    rw [diskEmbedding_lowerPatch]
    apply image_mono
    rintro q ⟨hq, h⟩
    have hle := smoothedSheetHeight_le ρ hf hg hfg horder q.fst
    have hmid := equatorHeight_eq d ρ f g hf hg q.fst
    exact ⟨hq, by linarith⟩
  clearance_top := by
    rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩ _ ⟨q, ⟨_, hq⟩, rfl⟩
    rw [(A).dist_map]
    exact gclearance_upper d ρ hρ f g hf hg hm hη hw hwb z hq
  clearance_bottom := by
    rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩ _ ⟨q, ⟨_, hq⟩, rfl⟩
    rw [(A).dist_map]
    exact gclearance_lower d ρ hρ f g hf hg hm hη hw hwb z hq

end ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.isCutHeight_cutHeight,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.gcut_inter_boundary,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.gcut_transverse,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.gcut_ribbon,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.gcut_diff_collar,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.exists_gupper_homeomorph,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.exists_glower_homeomorph,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.genericEquatorialCut] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

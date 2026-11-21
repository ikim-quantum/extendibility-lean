import ExtendibilityPaper.Geometry.SmoothedRoundedLensTopology

/-! # A graph cut through a rounded graph lens

The body of the smooth replacement in Proposition 7.6 is the literal
sublevel of `roundedGraphLensFunction`. In the slab of heights that stay
`2η` away from both thickened sheets the defining function is exactly the
side function, so the boundary there is the vertical cylinder over the
base boundary. Any graph whose height stays in that slab lies in the body,
meets the boundary exactly over the base boundary, restricts the defining
function to the side function near the rim, and keeps a uniform distance
from the upper and lower faces. No property of the cut is assumed. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Filter Topology
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.Geometry

section Slab
variable {E : Type*} {η b : ℝ} {ψ lower upper : E → ℝ}

/-- In the product slab the nested smooth maximum is the side function. -/
theorem lens_eq_side_of_slab (hη : 0 < η) {c : ℝ} {z : E} {y : ℝ}
    (hl : lower z - b + c ≤ y) (hu : y ≤ upper z + b - c) (hψ : 3*η/2 - c ≤ ψ z) :
    roundedGraphLensFunction η b ψ lower upper (WithLp.toLp 2 (z,y)) = ψ z := by
  have hi := smoothMaximum_le_max_add hη (lower z - b - y) (y - upper z - b)
  have hm : max (lower z - b - y) (y - upper z - b) ≤ -c :=
    max_le (by linarith) (by linarith)
  change smoothMaximum η (ψ z) (smoothMaximum η (lower z - b - y) (y - upper z - b)) = ψ z
  exact smoothMaximum_eq_left hη (by linarith)

/-- Slab points over the strict interior of the base are interior points. -/
theorem lens_neg_of_slab (hη : 0 < η) {c : ℝ} (hc : η < c) {z : E} {y : ℝ}
    (hl : lower z - b + c ≤ y) (hu : y ≤ upper z + b - c) (hψ : ψ z < -(η/2)) :
    roundedGraphLensFunction η b ψ lower upper (WithLp.toLp 2 (z,y)) < 0 := by
  have hi := smoothMaximum_le_max_add hη (lower z - b - y) (y - upper z - b)
  have hm : max (lower z - b - y) (y - upper z - b) ≤ -c :=
    max_le (by linarith) (by linarith)
  have ho := smoothMaximum_le_max_add hη (ψ z)
    (smoothMaximum η (lower z - b - y) (y - upper z - b))
  have hmax : max (ψ z) (smoothMaximum η (lower z - b - y) (y - upper z - b)) < -(η/2) :=
    max_lt hψ (by linarith)
  change smoothMaximum η (ψ z) (smoothMaximum η (lower z - b - y) (y - upper z - b)) < 0
  linarith

/-- In the slab the body is the product of the base with the heights. -/
theorem lens_nonpos_iff_of_slab (hη : 0 < η) {c : ℝ} (hc : 2*η ≤ c) {z : E} {y : ℝ}
    (hl : lower z - b + c ≤ y) (hu : y ≤ upper z + b - c) :
    roundedGraphLensFunction η b ψ lower upper (WithLp.toLp 2 (z,y)) ≤ 0 ↔ ψ z ≤ 0 := by
  by_cases h : ψ z < -(η/2)
  · exact ⟨fun _ => by linarith, fun _ => (lens_neg_of_slab hη (by linarith) hl hu h).le⟩
  · rw [lens_eq_side_of_slab hη hl hu (by linarith)]

/-- In the slab the boundary is the vertical cylinder over the base boundary. -/
theorem lens_eq_zero_iff_of_slab (hη : 0 < η) {c : ℝ} (hc : 2*η ≤ c) {z : E} {y : ℝ}
    (hl : lower z - b + c ≤ y) (hu : y ≤ upper z + b - c) :
    roundedGraphLensFunction η b ψ lower upper (WithLp.toLp 2 (z,y)) = 0 ↔ ψ z = 0 := by
  by_cases h : ψ z < -(η/2)
  · exact ⟨fun h0 => absurd h0 (lens_neg_of_slab hη (by linarith) hl hu h).ne,
      fun h0 => by linarith⟩
  · rw [lens_eq_side_of_slab hη hl hu (by linarith)]

/-- Every boundary point is on the vertical side cylinder inside the slab,
or belongs to the upper face, or belongs to the lower face. -/
theorem boundary_trichotomy (hη : 0 < η) {p : WithLp 2 (E × ℝ)}
    (hp : roundedGraphLensFunction η b ψ lower upper p = 0) :
    (ψ p.fst = 0 ∧ lower p.fst - b + 2*η ≤ p.snd ∧ p.snd ≤ upper p.fst + b - 2*η) ∨
      upper p.fst + b - 2*η < p.snd ∨ p.snd < lower p.fst - b + 2*η := by
  by_cases hu : upper p.fst + b - 2*η < p.snd
  · exact Or.inr (Or.inl hu)
  by_cases hl : p.snd < lower p.fst - b + 2*η
  · exact Or.inr (Or.inr hl)
  refine Or.inl ⟨?_, not_lt.mp hl, not_lt.mp hu⟩
  exact (lens_eq_zero_iff_of_slab (z := p.fst) (y := p.snd) hη le_rfl
    (not_lt.mp hl) (not_lt.mp hu)).mp hp

end Slab

section Graph
variable {E : Type*} {η b κ : ℝ} {ψ lower upper m : E → ℝ}

/-- The graph of a height function over the base. -/
def graphPoint (m : E → ℝ) (z : E) : WithLp 2 (E × ℝ) := WithLp.toLp 2 (z, m z)

@[simp] theorem graphPoint_fst (m : E → ℝ) (z : E) : (graphPoint m z).fst = z := rfl
@[simp] theorem graphPoint_snd (m : E → ℝ) (z : E) : (graphPoint m z).snd = m z := rfl

theorem graphPoint_injective (m : E → ℝ) : Function.Injective (graphPoint m) :=
  fun _ _ h => congrArg (fun p : WithLp 2 (E × ℝ) => p.fst) h

/-- A graph in the κ-enlarged interval of sheets lies in the body exactly
over the base. -/
theorem graph_mem_lens_iff (hη : 0 < η) (hκ : κ + 2*η ≤ b) {z : E}
    (hlo : lower z - κ ≤ m z) (hhi : m z ≤ upper z + κ) :
    graphPoint m z ∈ roundedGraphLens η b ψ lower upper ↔ ψ z ≤ 0 :=
  lens_nonpos_iff_of_slab (c := b - κ) hη (by linarith) (by linarith) (by linarith)

/-- The graph meets the boundary of the body exactly over the base boundary. -/
theorem graph_boundary_iff (hη : 0 < η) (hκ : κ + 2*η ≤ b) {z : E}
    (hlo : lower z - κ ≤ m z) (hhi : m z ≤ upper z + κ) :
    roundedGraphLensFunction η b ψ lower upper (graphPoint m z) = 0 ↔ ψ z = 0 :=
  lens_eq_zero_iff_of_slab (c := b - κ) hη (by linarith) (by linarith) (by linarith)

/-- Near the rim the defining function of the body restricts on the graph
to the side function itself. -/
theorem lens_graph_eq_side (hη : 0 < η) (hκ : κ + 2*η ≤ b) {z : E}
    (hlo : lower z - κ ≤ m z) (hhi : m z ≤ upper z + κ) (hψ : -(η/2) ≤ ψ z) :
    roundedGraphLensFunction η b ψ lower upper (graphPoint m z) = ψ z :=
  lens_eq_side_of_slab (c := b - κ) hη (by linarith) (by linarith) (by linarith)

end Graph

section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {η b κ : ℝ} {ψ lower upper m : E → ℝ}

theorem dist_fst_le (p q : WithLp 2 (E × ℝ)) : dist p.fst q.fst ≤ dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have h := WithLp.prod_norm_sq_eq_of_L2 (p - q)
  have h2 : ‖(p - q).fst‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖(p - q).snd‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

theorem dist_snd_le (p q : WithLp 2 (E × ℝ)) : dist p.snd q.snd ≤ dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have h := WithLp.prod_norm_sq_eq_of_L2 (p - q)
  have h2 : ‖(p - q).snd‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖(p - q).fst‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- Points with the same height are as far apart as their base points. -/
theorem dist_same_height (z z' : E) (y : ℝ) :
    dist (WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) (WithLp.toLp 2 (z',y)) = dist z z' := by
  rw [dist_eq_norm, dist_eq_norm]
  have h := WithLp.prod_norm_sq_eq_of_L2
    ((WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) - WithLp.toLp 2 (z',y))
  have hs : ((WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) - WithLp.toLp 2 (z',y)).snd = 0 := by
    simp
  have hf : ((WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) - WithLp.toLp 2 (z',y)).fst = z - z' := by
    simp
  rw [hs, hf, norm_zero] at h
  have h' : ‖(WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) - WithLp.toLp 2 (z',y)‖ ^ 2 = ‖z - z'‖ ^ 2 := by
    rw [h]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

/-- Uniform clearance of the cut from the whole upper face. Only the
Lipschitz bound of the upper sheet is used. -/
theorem clearance_upper (hup : LipschitzWith 1 upper) {c : ℝ} {z : E} {y : ℝ}
    {q : WithLp 2 (E × ℝ)} (hy : y ≤ upper z + κ) (hq : upper q.fst + b - c ≤ q.snd) :
    (b - c - κ)/2 ≤ dist (WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) q := by
  have h1 := dist_fst_le (WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) q
  have h2 := dist_snd_le (WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) q
  have hL := hup.dist_le_mul z q.fst
  simp only [NNReal.coe_one, one_mul] at hL
  rw [Real.dist_eq] at hL h2
  change dist z q.fst ≤ _ at h1
  change |y - q.snd| ≤ _ at h2
  have ha := abs_le.mp hL
  have hb := abs_le.mp h2
  linarith [ha.1, ha.2, hb.1, hb.2]

/-- Uniform clearance of the cut from the whole lower face. -/
theorem clearance_lower (hlow : LipschitzWith 1 lower) {c : ℝ} {z : E} {y : ℝ}
    {q : WithLp 2 (E × ℝ)} (hy : lower z - κ ≤ y) (hq : q.snd ≤ lower q.fst - b + c) :
    (b - c - κ)/2 ≤ dist (WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) q := by
  have h1 := dist_fst_le (WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) q
  have h2 := dist_snd_le (WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) q
  have hL := hlow.dist_le_mul z q.fst
  simp only [NNReal.coe_one, one_mul] at hL
  rw [Real.dist_eq] at hL h2
  change dist z q.fst ≤ _ at h1
  change |y - q.snd| ≤ _ at h2
  have ha := abs_le.mp hL
  have hb := abs_le.mp h2
  linarith [ha.1, ha.2, hb.1, hb.2]

/-- A boundary point within the clearance of a cut point lies on the
vertical side cylinder, inside the product slab. -/
theorem boundary_near_cut_on_cylinder (hη : 0 < η)
    (hlow : LipschitzWith 1 lower) (hup : LipschitzWith 1 upper) {z : E} {y : ℝ}
    (hlo : lower z - κ ≤ y) (hhi : y ≤ upper z + κ) {q : WithLp 2 (E × ℝ)}
    (hq : roundedGraphLensFunction η b ψ lower upper q = 0)
    (hd : dist (WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) q < (b - 2*η - κ)/2) :
    ψ q.fst = 0 ∧ lower q.fst - b + 2*η ≤ q.snd ∧ q.snd ≤ upper q.fst + b - 2*η := by
  rcases boundary_trichotomy hη hq with h | h | h
  · exact h
  · exact absurd hd (not_lt.mpr (clearance_upper hup hhi h.le))
  · exact absurd hd (not_lt.mpr (clearance_lower hlow hlo h.le))

/-- The distance from a cut point to the boundary of the body is at least
the smaller of its horizontal depth and the uniform clearance. -/
theorem cut_dist_boundary_ge (hη : 0 < η)
    (hlow : LipschitzWith 1 lower) (hup : LipschitzWith 1 upper) {z : E} {y : ℝ}
    (hlo : lower z - κ ≤ y) (hhi : y ≤ upper z + κ) {q : WithLp 2 (E × ℝ)}
    (hq : roundedGraphLensFunction η b ψ lower upper q = 0) :
    min (infDist z {x | ψ x = 0}) ((b - 2*η - κ)/2) ≤
      dist (WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) q := by
  by_cases hd : dist (WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) q < (b - 2*η - κ)/2
  · have hc := boundary_near_cut_on_cylinder hη hlow hup hlo hhi hq hd
    have h1 := dist_fst_le (WithLp.toLp 2 (z,y) : WithLp 2 (E × ℝ)) q
    change dist z q.fst ≤ _ at h1
    exact (min_le_left _ _).trans
      ((infDist_le_dist_of_mem (show q.fst ∈ {x | ψ x = 0} from hc.1)).trans h1)
  · exact (min_le_right _ _).trans (not_lt.mp hd)

/-- Transversality at the rim. The restriction of the defining function of
the body to the cut has the derivative of the side function. No regularity
of the height of the cut is used. -/
theorem fderiv_lens_graph (hη : 0 < η) (hκ : κ + 2*η ≤ b) (hψc : Continuous ψ)
    (hlo : ∀ z, lower z - κ ≤ m z) (hhi : ∀ z, m z ≤ upper z + κ)
    {z : E} (hz : -(η/2) < ψ z) :
    fderiv ℝ (fun x => roundedGraphLensFunction η b ψ lower upper (graphPoint m x)) z =
      fderiv ℝ ψ z := by
  apply Filter.EventuallyEq.fderiv_eq
  have hopen : IsOpen {x | -(η/2) < ψ x} := isOpen_lt continuous_const hψc
  filter_upwards [hopen.mem_nhds hz] with x hx
  exact lens_graph_eq_side hη hκ (hlo x) (hhi x) hx.le

end Metric

section Pieces
variable {E : Type*} [TopologicalSpace E] {η b : ℝ} {ψ lower upper m : E → ℝ}

theorem continuous_graphPoint (hm : Continuous m) : Continuous (graphPoint m) :=
  (WithLp.prod_continuous_toLp 2 E ℝ).comp (continuous_id.prodMk hm)

omit [TopologicalSpace E] in
/-- The part of the body above the cut is the region of vertical intervals
from the cut to the upper profile of the rounded lens. -/
theorem upperPiece_eq (hη : 0 < η) (hb : 4*η ≤ b) (horder : ∀ z, lower z ≤ upper z)
    (hm : ∀ z, lower z - b + η ≤ m z) :
    {p | p ∈ roundedGraphLens η b ψ lower upper ∧ m p.fst ≤ p.snd} =
      WithLp.toLp 2 '' verticalIntervalRegion {z | ψ z ≤ 0} m
        (roundedGraphLensUpper η b hη ψ upper) := by
  ext p
  rw [mem_ofPred_eq, roundedGraphLens_mem_iff_vertical hη hb ψ lower upper horder]
  constructor
  · rintro ⟨⟨hψ, _, hu⟩, hmp⟩
    exact ⟨(p.fst, p.snd), ⟨hψ, hmp, hu⟩, rfl⟩
  · rintro ⟨q, ⟨hψ, hmq, hu⟩, rfl⟩
    refine ⟨⟨hψ, ?_, hu⟩, hmq⟩
    have hθ := (smoothMaximumZeroThreshold_mem hη (ψ q.1)).1
    change lower q.1 - b - smoothMaximumZeroThreshold η hη (ψ q.1) ≤ q.2
    have h1 := hm q.1
    change m q.1 ≤ q.2 at hmq
    linarith

omit [TopologicalSpace E] in
/-- The part of the body below the cut, in the same interval form. -/
theorem lowerPiece_eq (hη : 0 < η) (hb : 4*η ≤ b) (horder : ∀ z, lower z ≤ upper z)
    (hm : ∀ z, m z ≤ upper z + b - η) :
    {p | p ∈ roundedGraphLens η b ψ lower upper ∧ p.snd ≤ m p.fst} =
      WithLp.toLp 2 '' verticalIntervalRegion {z | ψ z ≤ 0}
        (roundedGraphLensLower η b hη ψ lower) m := by
  ext p
  rw [mem_ofPred_eq, roundedGraphLens_mem_iff_vertical hη hb ψ lower upper horder]
  constructor
  · rintro ⟨⟨hψ, hl, _⟩, hmp⟩
    exact ⟨(p.fst, p.snd), ⟨hψ, hl, hmp⟩, rfl⟩
  · rintro ⟨q, ⟨hψ, hl, hmq⟩, rfl⟩
    refine ⟨⟨hψ, hl, ?_⟩, hmq⟩
    have hθ := (smoothMaximumZeroThreshold_mem hη (ψ q.1)).1
    change q.2 ≤ upper q.1 + b + smoothMaximumZeroThreshold η hη (ψ q.1)
    have h1 := hm q.1
    change q.2 ≤ m q.1 at hmq
    linarith

end Pieces

end ExtendibilityPaper.SectionNine.ReverseEquatorialCut

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.lens_eq_side_of_slab,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.lens_neg_of_slab,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.lens_nonpos_iff_of_slab,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.lens_eq_zero_iff_of_slab,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.boundary_trichotomy,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.graph_mem_lens_iff,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.graph_boundary_iff,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.lens_graph_eq_side,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.dist_same_height,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.clearance_upper,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.clearance_lower,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.boundary_near_cut_on_cylinder,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.cut_dist_boundary_ge,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.fderiv_lens_graph,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.continuous_graphPoint,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.upperPiece_eq,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.lowerPiece_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

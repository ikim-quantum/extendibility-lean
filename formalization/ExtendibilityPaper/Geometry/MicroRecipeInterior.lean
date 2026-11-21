import ExtendibilityPaper.Geometry.MicroRecipeEmbedding
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The region enclosed by two graph disks

The strict graph lens is open and path connected. Its closure and frontier
are computed from its defining inequalities. All arguments use an explicit
height interpolation, without invoking a separation or degree theorem.
-/

noncomputable section
open Set

namespace ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

variable {E : Type*} [NormedAddCommGroup E]

/-- The lens with non-strict inequalities, including both graph sheets. -/
def closedLens (g : GraphLens E) : Set (E × ℝ) :=
  {p | ‖p.1‖ ≤ 1 ∧ g.lower p.1 ≤ p.2 ∧ p.2 ≤ g.upper p.1}

/-- Linear interpolation of the height between the two sheets. -/
def lensParam (g : GraphLens E) (p : E × ℝ) : E × ℝ :=
  (p.1, g.lower p.1 + p.2 * (g.upper p.1 - g.lower p.1))

theorem continuous_lensParam (g : GraphLens E) : Continuous g.lensParam :=
  continuous_fst.prodMk ((g.lower_lipschitz.continuous.comp continuous_fst).add
    (continuous_snd.mul ((g.upper_lipschitz.continuous.comp continuous_fst).sub
      (g.lower_lipschitz.continuous.comp continuous_fst))))

theorem lower_le_upper_on_closedBall (g : GraphLens E) (x : E) (hx : ‖x‖ ≤ 1) :
    g.lower x ≤ g.upper x := by
  rcases lt_or_eq_of_le hx with h | h
  · exact (g.interior_lt x h).le
  · exact (g.boundary_eq x h).le

theorem isOpen_interior (g : GraphLens E) : IsOpen g.interior :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt (g.lower_lipschitz.continuous.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (g.upper_lipschitz.continuous.comp continuous_fst)))

theorem isClosed_closedLens (g : GraphLens E) : IsClosed g.closedLens :=
  (isClosed_le continuous_fst.norm continuous_const).inter
    ((isClosed_le (g.lower_lipschitz.continuous.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (g.upper_lipschitz.continuous.comp continuous_fst)))

theorem image_lensParam_open (g : GraphLens E) :
    g.lensParam '' (Metric.ball (0 : E) 1 ×ˢ Set.Ioo (0 : ℝ) 1) = g.interior := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨x,t⟩, ⟨hx, ht⟩, he⟩
    cases he
    have hx' : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hgap := g.interior_lt x hx'
    change ‖x‖ < 1 ∧ g.lower x < g.lower x + t * (g.upper x - g.lower x) ∧
      g.lower x + t * (g.upper x - g.lower x) < g.upper x
    exact ⟨hx', by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  · rintro ⟨hx, hlo, hup⟩
    have hgap : 0 < g.upper x - g.lower x := sub_pos.mpr (g.interior_lt x hx)
    refine ⟨(x, (y - g.lower x) / (g.upper x - g.lower x)), ⟨?_, ?_⟩, ?_⟩
    · simpa only [Metric.mem_ball, dist_zero_right] using hx
    · refine ⟨div_pos (sub_pos.mpr hlo) hgap, ?_⟩
      exact (div_lt_one hgap).mpr (by linarith)
    · simp [lensParam, div_mul_cancel₀ _ hgap.ne']

theorem image_lensParam_closed (g : GraphLens E) :
    g.lensParam '' (Metric.closedBall (0 : E) 1 ×ˢ Set.Icc (0 : ℝ) 1) = g.closedLens := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨x,t⟩, ⟨hx, ht⟩, he⟩
    cases he
    have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hgap := g.lower_le_upper_on_closedBall x hx'
    change ‖x‖ ≤ 1 ∧ g.lower x ≤ g.lower x + t * (g.upper x - g.lower x) ∧
      g.lower x + t * (g.upper x - g.lower x) ≤ g.upper x
    exact ⟨hx', by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  · rintro ⟨hx, hlo, hup⟩
    rcases lt_or_eq_of_le hx with hxi | hxb
    · have hgap : 0 < g.upper x - g.lower x := sub_pos.mpr (g.interior_lt x hxi)
      refine ⟨(x, (y - g.lower x) / (g.upper x - g.lower x)), ⟨?_, ?_⟩, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      · exact ⟨div_nonneg (sub_nonneg.mpr hlo) hgap.le,
          (div_le_one hgap).mpr (by linarith)⟩
      · simp [lensParam, div_mul_cancel₀ _ hgap.ne']
    · have heq := g.boundary_eq x hxb
      have hy : y = g.lower x := by linarith
      refine ⟨(x, 0), ⟨?_, by norm_num⟩, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      · simp [lensParam, hy]

variable [NormedSpace ℝ E]

theorem closure_interior (g : GraphLens E) : closure g.interior = g.closedLens := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ g.isClosed_closedLens
    intro p hp
    exact ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  · rw [← g.image_lensParam_closed]
    have hclosure : closure (Metric.ball (0 : E) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
        Metric.closedBall (0 : E) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      rw [closure_prod_eq, closure_ball (0 : E) one_ne_zero, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    rw [← hclosure, ← g.image_lensParam_open]
    exact image_closure_subset_closure_image g.continuous_lensParam

theorem isPathConnected_interior (g : GraphLens E) : IsPathConnected g.interior := by
  rw [← g.image_lensParam_open]
  apply IsPathConnected.image _ g.continuous_lensParam
  apply IsPathConnected.prod
  · exact (convex_ball (0 : E) 1).isPathConnected ⟨0, by simp⟩
  · exact (convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1/2, by constructor <;> norm_num⟩

theorem interior_nonempty (g : GraphLens E) : g.interior.Nonempty :=
  g.isPathConnected_interior.nonempty

theorem frontier_interior (g : GraphLens E) :
    frontier g.interior = g.lowerSheet ∪ g.upperSheet := by
  rw [frontier, g.closure_interior, g.isOpen_interior.interior_eq]
  ext ⟨x,y⟩
  change (‖x‖ ≤ 1 ∧ g.lower x ≤ y ∧ y ≤ g.upper x) ∧
      ¬(‖x‖ < 1 ∧ g.lower x < y ∧ y < g.upper x) ↔
    (‖x‖ ≤ 1 ∧ y = g.lower x) ∨ (‖x‖ ≤ 1 ∧ y = g.upper x)
  constructor
  · rintro ⟨⟨hx,hlo,hup⟩, hn⟩
    by_cases hxi : ‖x‖ < 1
    · rcases eq_or_lt_of_le hlo with he | hl
      · exact Or.inl ⟨hx, he.symm⟩
      · exact Or.inr ⟨hx, le_antisymm hup (le_of_not_gt (fun hu => hn ⟨hxi,hl,hu⟩))⟩
    · have hxb : ‖x‖ = 1 := le_antisymm hx (le_of_not_gt hxi)
      have hb := g.boundary_eq x hxb
      exact Or.inl ⟨hx, by linarith⟩
  · rintro (⟨hx, rfl⟩ | ⟨hx, rfl⟩)
    · exact ⟨⟨hx, le_rfl, g.lower_le_upper_on_closedBall x hx⟩, fun h => lt_irrefl _ h.2.1⟩
    · exact ⟨⟨hx, g.lower_le_upper_on_closedBall x hx, le_rfl⟩, fun h => lt_irrefl _ h.2.2⟩

omit [NormedSpace ℝ E] in
/-- A concrete point lies strictly between the two sheets above the base origin. -/
theorem midpoint_mem_interior (g : GraphLens E) :
    ((0 : E), (g.lower 0 + g.upper 0) / 2) ∈ g.interior := by
  have hgap := g.interior_lt 0 (by simp)
  change ‖(0 : E)‖ < 1 ∧ g.lower 0 < (g.lower 0 + g.upper 0) / 2 ∧
    (g.lower 0 + g.upper 0) / 2 < g.upper 0
  exact ⟨by simp, by linarith, by linarith⟩

omit [NormedSpace ℝ E] in
theorem interior_subset_compl_sheets (g : GraphLens E) :
    g.interior ⊆ (g.lowerSheet ∪ g.upperSheet)ᶜ := by
  intro p hp
  rintro (hl | hu)
  · exact (ne_of_gt hp.2.1) hl.2
  · exact (ne_of_lt hp.2.2) hu.2

/-- Within the complement of the two sheets, the strict lens is both open
and closed. Its only ambient frontier points are on the removed sheets. -/
theorem isClopen_interior_in_compl (g : GraphLens E) :
    IsClopen ((Subtype.val : ↥((g.lowerSheet ∪ g.upperSheet)ᶜ) → E × ℝ) ⁻¹' g.interior) := by
  refine ⟨?_, g.isOpen_interior.preimage continuous_subtype_val⟩
  have he : (Subtype.val : ↥((g.lowerSheet ∪ g.upperSheet)ᶜ) → E × ℝ) ⁻¹' g.interior =
      (Subtype.val : ↥((g.lowerSheet ∪ g.upperSheet)ᶜ) → E × ℝ) ⁻¹' closure g.interior := by
    ext p
    constructor
    · exact fun hp => subset_closure hp
    · intro hp
      by_contra hn
      have hf : p.val ∈ frontier g.interior := by
        rw [frontier, g.isOpen_interior.interior_eq]
        exact ⟨hp, hn⟩
      rw [g.frontier_interior] at hf
      exact p.property hf
  rw [he]
  exact isClosed_closure.preimage continuous_subtype_val

/-- The lens is a full connected component of the complement of its two
boundary sheets, rather than merely a connected subset chosen in advance. -/
theorem connectedComponentIn_compl_sheets (g : GraphLens E) (p : E × ℝ)
    (hp : p ∈ g.interior) :
    connectedComponentIn (g.lowerSheet ∪ g.upperSheet)ᶜ p = g.interior := by
  have hpc := g.interior_subset_compl_sheets hp
  apply Set.Subset.antisymm
  · rw [connectedComponentIn_eq_image hpc]
    rintro y ⟨q, hq, rfl⟩
    exact g.isClopen_interior_in_compl.connectedComponent_subset hp hq
  · exact g.isPathConnected_interior.isConnected.isPreconnected.subset_connectedComponentIn
      hp g.interior_subset_compl_sheets

/-- The same component statement with the explicitly parametrized sphere
as the removed set. -/
theorem connectedComponentIn_compl_sphere (g : GraphLens E) (p : E × ℝ)
    (hp : p ∈ g.interior) :
    connectedComponentIn (Set.range (graphSphereMap g.lower g.upper))ᶜ p = g.interior := by
  rw [range_graphSphereMap g.boundary_eq]
  exact g.connectedComponentIn_compl_sheets p hp

theorem interior_eq_component_of_midpoint (g : GraphLens E) :
    g.interior = connectedComponentIn (Set.range (graphSphereMap g.lower g.upper))ᶜ
      ((0 : E), (g.lower 0 + g.upper 0) / 2) :=
  (g.connectedComponentIn_compl_sphere _ g.midpoint_mem_interior).symm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isOpen_physicalInterior (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : r ≠ 0) : IsOpen (g.physicalInterior f center r) :=
  (physicalHomeomorph f center r hr).isOpenMap _ g.isOpen_interior

theorem isPathConnected_physicalInterior (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) : IsPathConnected (g.physicalInterior f center r) :=
  g.isPathConnected_interior.image (continuous_physicalMap f center r)

theorem closure_physicalInterior (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : r ≠ 0) :
    closure (g.physicalInterior f center r) = physicalMap f center r '' g.closedLens := by
  change closure ((physicalHomeomorph f center r hr) '' g.interior) = _
  rw [← Homeomorph.image_closure, g.closure_interior]
  rfl

theorem frontier_physicalInterior (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : r ≠ 0) :
    frontier (g.physicalInterior f center r) =
      g.physicalLower f center r ∪ g.physicalUpper f center r := by
  change frontier ((physicalHomeomorph f center r hr) '' g.interior) = _
  rw [← Homeomorph.image_frontier, g.frontier_interior, Set.image_union]
  rfl

/-- The physical sphere bounds exactly the connected component containing
the image of any point of the graph lens. -/
theorem connectedComponentIn_compl_physicalSphere (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r : ℝ) (hr : r ≠ 0) (p : E × ℝ) (hp : p ∈ g.interior) :
    connectedComponentIn (Set.range (g.physicalSphereMap f center r))ᶜ
        (physicalMap f center r p) = g.physicalInterior f center r := by
  let h := physicalHomeomorph f center r hr
  have hm := h.image_connectedComponentIn (g.interior_subset_compl_sheets hp)
  rw [g.connectedComponentIn_compl_sheets p hp, h.image_compl, Set.image_union] at hm
  rw [g.range_physicalSphereMap]
  exact hm.symm

end ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

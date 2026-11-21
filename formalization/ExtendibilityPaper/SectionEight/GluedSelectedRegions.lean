import ExtendibilityPaper.SectionEight.GluedExtensionWitness
import ExtendibilityPaper.Geometry.SelectedWitness

/-! # Relative witness regions under boundary gluing

A fixed boundary component receives no exterior collar. The seam still
receives its two strips. Each parent embedding into the common completion
preserves this distinction, so the two cuts cover exactly the selected
witness of the glued region.
-/
noncomputable section
namespace ExtendibilityPaper.SectionEight.ExtensionSide
open Set Geometry Geometry.WorkingCollar
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
  {M S X D N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace d) X]
  [TopologicalSpace D] [ChartedSpace (Ambient (d-1)) D]
  {b : SmoothBoundary d M S} {B : SmoothBoundary d X D} {j : N ↪ S}
  {a w : ℝ} (e : Placement (M := M) j a (D := D) (X := X))

/-- On either truncated parent, a fixed exterior foot is removed exactly
when its retained boundary label is fixed after gluing. -/
theorem selected_iff_of_truncated {K : Set S} {F : Set D}
    (offSeam : ∀ z, j z ∉ K) (retained : ∀ s, e.keep s ∈ F ↔ s.val ∈ K)
    {cut : ℝ → Prop} {x : Completion b a} (hx : x ∈ truncated b (j := j) w cut) :
    embedding (B := B) b e x ∈ selectedWitnessRegion B a F w ↔
      x ∈ selectedWitnessRegion b a K w := by
  obtain ⟨p,hp,rfl⟩ := hx
  rw [embedding_parentPoint]
  rcases p with x | (⟨s,t⟩ | ⟨s,t⟩)
  · simp [hostPoint,parentPoint]
  · change outer B a (e.keep s, closedDepth a t) ∈ _ ↔ outer b a (s.val, closedDepth a t) ∈ _
    simp only [outer_mem_selectedWitnessRegion_iff,closedDepth,retained]
  · change original B a (e.cross (s,t)) ∈ _ ↔ outer b a (j s, closedDepth a t) ∈ _
    exact iff_of_true (original_mem_selectedWitnessRegion ..)
      ((outer_mem_selectedWitnessRegion_iff ..).mpr (Or.inr ⟨offSeam s,hp.1⟩))

theorem image_truncated_selected {K : Set S} {F : Set D}
    (offSeam : ∀ z, j z ∉ K) (retained : ∀ s, e.keep s ∈ F ↔ s.val ∈ K)
    (cut : ℝ → Prop) :
    embedding (B := B) b e '' (truncated b (j := j) w cut ∩ selectedWitnessRegion b a K w) =
      (embedding (B := B) b e '' truncated b (j := j) w cut) ∩ selectedWitnessRegion B a F w := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,sel⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(selected_iff_of_truncated e offSeam retained hx).mpr sel⟩
  · rintro ⟨⟨x,hx,rfl⟩,sel⟩
    exact ⟨x,⟨hx,(selected_iff_of_truncated e offSeam retained hx).mp sel⟩,rfl⟩
end ExtendibilityPaper.SectionEight.ExtensionSide

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide ExtensionPair
open scoped Manifold ContDiff

variable {d : ℕ} [NeZero d]
variable {M S M' S' N : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [T2Space M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M S} {g : ImmersedRegion d M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (ha : 0 < a) (haR : a < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))

local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c

local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary T
variable {r : ℝ} (hr : 0 < r) (hra : r < a)
local notation "Wl" => truncated f.boundary (j := j) (a := a) (2*r) (fun t => -r < t)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)


variable (KL : Set S) (KR : Set S')
local notation "F₀" => {z : Faces j j' | Sum.elim (fun s => s.val ∈ KL) (fun s => s.val ∈ KR) z}
local notation "SL" => selectedWitnessRegion f.boundary a KL (2*r)
local notation "SR" => selectedWitnessRegion g.boundary a KR (2*r)

include hr hra

/-- The half-open height conventions of the two seam cuts also hold for
relative witnesses. No clopen assumption is needed for these set equalities. -/
theorem glued_selected_extension_cuts (hL : ∀ z, j z ∉ KL) (hR : ∀ z, j' z ∉ KR) :
    letI := (A).chartedSpace
    (ιL '' (Wl ∩ SL) = selectedWitnessRegion B₀ a F₀ (2*r) ∩ {x | (c).height x.val.1 < r}) ∧
    (ιR '' (Wr ∩ SR) = selectedWitnessRegion B₀ a F₀ (2*r) ∩ {x | -r ≤ (c).height x.val.1}) := by
  letI := (A).chartedSpace
  have left : ∀ s, (L).keep s ∈ F₀ ↔ s.val ∈ KL := fun _ => Iff.rfl
  have right : ∀ s, (T).keep s ∈ F₀ ↔ s.val ∈ KR := fun _ => Iff.rfl
  obtain ⟨hcutL,hcutR⟩ := glued_extension_cuts u v hc hc' j j' hj hj' ha haR agree opposite hr hra
  rw [image_truncated_selected (b := f.boundary) (B := B₀) (w := 2*r) L hL left (fun t => -r < t), image_truncated_selected (b := g.boundary) (B := B₀) (w := 2*r) T hR right (fun t => -r ≤ t), hcutL, hcutR]
  have sub := selectedWitnessRegion_subset_witnessRegion B₀ a F₀ (by linarith : 0 < 2*r)
  constructor <;> ext x <;> exact
    ⟨fun ⟨⟨_,height⟩,sel⟩ => ⟨sel,height⟩, fun ⟨sel,height⟩ => ⟨⟨sub sel,height⟩,sel⟩⟩

/-- The actual glued selected witness is the union of the two truncated
selected parents. The fixed labels may be chosen on either side. -/
theorem glued_selected_extension_union (hL : ∀ z, j z ∉ KL) (hR : ∀ z, j' z ∉ KR) :
    letI := (A).chartedSpace
    ιL '' (Wl ∩ SL) ∪ ιR '' (Wr ∩ SR) = selectedWitnessRegion B₀ a F₀ (2*r) := by
  letI := (A).chartedSpace
  have left : ∀ s, (L).keep s ∈ F₀ ↔ s.val ∈ KL := fun _ => Iff.rfl
  have right : ∀ s, (T).keep s ∈ F₀ ↔ s.val ∈ KR := fun _ => Iff.rfl
  rw [image_truncated_selected (b := f.boundary) (B := B₀) (w := 2*r) L hL left (fun t => -r < t), image_truncated_selected (b := g.boundary) (B := B₀) (w := 2*r) T hR right (fun t => -r ≤ t),
    ← union_inter_distrib_right, glued_extension_union u v hc hc' j j' hj hj' ha haR agree opposite hr hra]
  exact inter_eq_right.mpr (selectedWitnessRegion_subset_witnessRegion _ _ _ (by linarith))

end ExtendibilityPaper.SectionEight
#print axioms ExtendibilityPaper.SectionEight.glued_selected_extension_union

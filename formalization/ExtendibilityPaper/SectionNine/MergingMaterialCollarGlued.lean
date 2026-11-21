import ExtendibilityPaper.SectionNine.MergingMaterialCollarSheets
import ExtendibilityPaper.SectionEight.GluedTopology

/-!
# The bridge material glued from a tube sheet and an annulus sheet along a window

Three ambient sets carry the material: the tube `T`, the annuli `A`, and a single-sheet
model `R` that is valid on an open window `Wn`. Inside the closed core `K ⊆ Wn` of the
window the tube and the annuli are the same material; everywhere else a common physical
point of `T` and `A` is two different points of the material.

The source is the pushout of `T` and `A ∪ (R ∩ K)` along `T ∩ K`. Its physical map is
continuous but not injective. Every point has a sheet of the uniform radius `r`, which
is proved here rather than assumed: within distance `r` of `K` the ball of radius `r`
lies in the window and the sheet is the model `R`; farther away the ball misses the
seam and the sheet is `T` or `A` alone, according to the piece the point is on.
-/

noncomputable section
open Set Metric Topology Filter

namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open SectionEight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set-level hypotheses for gluing a tube sheet and an annulus sheet along a window
with a metric buffer `2r`. -/
structure Overlap (T A K Wn R : Set E) (r : ℝ) : Prop where
  pos : 0 < r
  compact_T : IsCompact T
  compact_A : IsCompact A
  closed_K : IsClosed K
  compact_RK : IsCompact (R ∩ K)
  /-- The core of the window has a buffer of `2r` inside the window. -/
  buffer : ∀ z ∈ K, ball z (2*r) ⊆ Wn
  /-- In the window both pieces lie in the single-sheet model. -/
  fill : (A ∪ T) ∩ Wn ⊆ R
  /-- In the window the model is covered by the pieces and the core. -/
  cover : R ∩ Wn ⊆ A ∪ T ∪ K
  /-- In the window the two pieces meet only inside the core. -/
  sep : T ∩ A ∩ Wn ⊆ K

/-- Inward normal translations of depth below the collar depth stay in the set, as soon
as the frontier points met on the way carry outward normals. -/
theorem inward_mem_of_collarInj {S U : Set E} {ε : ℝ} (cS : CollarInj S U ε)
    (nS : ∀ y ∈ frontier S, y ∈ U → ∃ n, IsOutwardNormal S y n) {x n : E}
    (hxU : x ∈ U) (hxS : x ∈ S) (hn : IsOutwardNormal S x n)
    (hU : ∀ t ∈ Ioo 0 ε, x - t • n ∈ U) : ∀ t ∈ Ico 0 ε, x - t • n ∈ S := by
  have avoid : ∀ t ∈ Ioo 0 ε, x - t • n ∉ frontier S := by
    intro t ht hfr
    obtain ⟨n', hn'⟩ := nS _ hfr (hU t ht)
    have h := cS x (x - t • n) n n' t 0 hxU (hU t ht) hn hn' ⟨ht.1.le, ht.2⟩
      ⟨le_rfl, ht.1.trans ht.2⟩ (by simp)
    exact ht.1.ne' h.2
  intro t ht
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    simpa using hxS
  · exact interior_subset (hn.inward_mem_interior avoid t ⟨h0, ht.2⟩)

namespace Overlap
variable {T A K Wn R : Set E} {r : ℝ} (H : Overlap T A K Wn R r)

omit [InnerProductSpace ℝ E] in
include H in
theorem core_subset_window : K ⊆ Wn := fun z hz =>
  H.buffer z hz (mem_ball_self (by linarith [H.pos]))

/-- The annulus piece: the annuli together with the window sheet over the core. -/
def annulusPiece (_H : Overlap T A K Wn R r) : Set E := A ∪ (R ∩ K)

set_option linter.unusedSectionVars false in
theorem seam_subset_annulusPiece : T ∩ K ⊆ H.annulusPiece := fun _ hz =>
  Or.inr ⟨H.fill ⟨Or.inr hz.1, H.core_subset_window hz.2⟩, hz.2⟩

/-- The seam inside the tube. -/
def seamTube : ↥(T ∩ K) ↪ ↥T := ⟨fun z => ⟨z.val, z.property.1⟩, fun _ _ h =>
  Subtype.ext (congrArg (fun w : ↥T => w.val) h)⟩

/-- The seam inside the annulus piece. -/
def seamAnnulus : ↥(T ∩ K) ↪ ↥H.annulusPiece :=
  ⟨fun z => ⟨z.val, H.seam_subset_annulusPiece z.property⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun w : ↥H.annulusPiece => w.val) h)⟩

/-- The material of the bridge. -/
abbrev Bridge := Glued (seamTube (T := T) (K := K)) H.seamAnnulus

/-- The physical map of the bridge. It is the inclusion on each piece. -/
def phys : H.Bridge → E :=
  Glued.physicalMap (seamTube (T := T) (K := K)) H.seamAnnulus Subtype.val Subtype.val (fun _ => rfl)

/-- The tube sheet. -/
def tubePoint (x : ↥T) : H.Bridge := Glued.left _ _ x

/-- The annulus sheet. -/
def annulusPoint (y : ↥H.annulusPiece) : H.Bridge := Glued.right _ _ y

@[simp] theorem phys_tubePoint (x : ↥T) : H.phys (H.tubePoint x) = x.val := rfl
@[simp] theorem phys_annulusPoint (y : ↥H.annulusPiece) : H.phys (H.annulusPoint y) = y.val := rfl

theorem continuous_phys : Continuous H.phys :=
  Glued.continuous_physicalMap _ _ _ _ _ continuous_subtype_val continuous_subtype_val

theorem continuous_tubePoint : Continuous H.tubePoint :=
  continuous_quot_mk.comp continuous_inl

theorem continuous_annulusPoint : Continuous H.annulusPoint :=
  continuous_quot_mk.comp continuous_inr

theorem tubePoint_injective : Function.Injective H.tubePoint :=
  Glued.left_injective _ _

theorem annulusPoint_injective : Function.Injective H.annulusPoint :=
  Glued.right_injective _ _

/-- The two sheets are the same material exactly over the core of the window. A common
physical point of the tube and the annulus piece outside the core is two points. -/
theorem tubePoint_eq_annulusPoint_iff {x : ↥T} {y : ↥H.annulusPiece} :
    H.tubePoint x = H.annulusPoint y ↔ x.val = y.val ∧ x.val ∈ K := by
  unfold tubePoint annulusPoint
  rw [Glued.left_eq_right_iff]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨rfl, z.property.2⟩
  · rintro ⟨h, hK⟩
    exact ⟨⟨x.val, x.property, hK⟩, Subtype.ext rfl, Subtype.ext h⟩

theorem bridge_cover (p : H.Bridge) :
    (∃ x, H.tubePoint x = p) ∨ ∃ y, H.annulusPoint y = p := by
  induction p using Quotient.inductionOn with
  | _ a =>
    rcases a with x | y
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩

omit [InnerProductSpace ℝ E] in
include H in
theorem compactSpace_tube : CompactSpace ↥T := isCompact_iff_compactSpace.mp H.compact_T

omit [InnerProductSpace ℝ E] in
theorem compactSpace_annulusPiece : CompactSpace ↥H.annulusPiece :=
  isCompact_iff_compactSpace.mp (H.compact_A.union H.compact_RK)

omit [InnerProductSpace ℝ E] in
include H in
theorem compactSpace_seam : CompactSpace ↥(T ∩ K) :=
  isCompact_iff_compactSpace.mp (H.compact_T.inter_right H.closed_K)

omit [InnerProductSpace ℝ E] in
include H in
theorem isClosedEmbedding_seamTube : Topology.IsClosedEmbedding (seamTube (T := T) (K := K)) := by
  have := H.compactSpace_seam
  exact (Continuous.subtype_mk (continuous_subtype_val) _).isClosedEmbedding
    (seamTube (T := T) (K := K)).injective

theorem isClosedEmbedding_seamAnnulus : Topology.IsClosedEmbedding H.seamAnnulus := by
  have := H.compactSpace_seam
  exact (Continuous.subtype_mk (continuous_subtype_val) _).isClosedEmbedding
    H.seamAnnulus.injective

instance instT2 : T2Space H.Bridge :=
  Glued.hausdorff _ _ H.isClosedEmbedding_seamTube H.isClosedEmbedding_seamAnnulus

instance instCompact : CompactSpace H.Bridge := by
  have := H.compactSpace_tube
  have := H.compactSpace_annulusPiece
  exact Glued.compact_glued _ _

/-- A set of the bridge is open as soon as its traces on both sheets are open. -/
theorem isOpen_of_pieces {O : Set H.Bridge} (hT : IsOpen (H.tubePoint ⁻¹' O))
    (hA : IsOpen (H.annulusPoint ⁻¹' O)) : IsOpen O := by
  have h : IsOpen (Quotient.mk (seamSetoid (seamTube (T := T) (K := K)) H.seamAnnulus) ⁻¹' O) := by
    rw [isOpen_sum_iff]
    exact ⟨hT, hA⟩
  exact isQuotientMap_quotient_mk'.isOpen_preimage.mp h

/-- The physical map is injective on each of the two sheets. -/
theorem phys_injOn_tube : InjOn H.phys (range H.tubePoint) := by
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ h
  exact congrArg H.tubePoint (Subtype.ext h)

theorem phys_injOn_annulus : InjOn H.phys (range H.annulusPoint) := by
  rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
  exact congrArg H.annulusPoint (Subtype.ext h)

/-- A physical preimage is the union of its traces on the two sheets. -/
theorem preimage_phys (B : Set E) : H.phys ⁻¹' B =
    H.tubePoint '' {x | x.val ∈ B} ∪ H.annulusPoint '' {y | y.val ∈ B} := by
  ext p
  constructor
  · intro hp
    rcases H.bridge_cover p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, hp, rfl⟩
    · exact Or.inr ⟨y, hp, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact hx
    · exact hy

theorem image_tubePoint (B : Set E) :
    H.tubePoint '' {x | x.val ∈ B} = range H.tubePoint ∩ H.phys ⁻¹' B := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, hx, rfl⟩

theorem image_annulusPoint (B : Set E) :
    H.annulusPoint '' {y | y.val ∈ B} = range H.annulusPoint ∩ H.phys ⁻¹' B := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, hy⟩
  · rintro ⟨⟨y, rfl⟩, hy⟩
    exact ⟨y, hy, rfl⟩

omit [InnerProductSpace ℝ E] in
include H in
/-- Within `r` of the core the ball of radius `r` lies in the window. -/
theorem ball_subset_window {x : E} (near : ∃ z ∈ K, dist x z < r) : ball x r ⊆ Wn := by
  obtain ⟨z, hz, hd⟩ := near
  intro w hw
  refine H.buffer z hz ?_
  rw [mem_ball] at hw ⊢
  linarith [dist_triangle w x z]

/-- The window sheet: both pieces over the ball, modelled on `R`. -/
def windowSheet (p : H.Bridge) (near : ∃ z ∈ K, dist (H.phys p) z < r) : Sheet H.phys p r where
  dom := H.tubePoint '' {x | x.val ∈ ball (H.phys p) r} ∪
    H.annulusPoint '' {y | y.val ∈ ball (H.phys p) r}
  model := R
  isOpen_dom := by
    rw [← H.preimage_phys]
    exact isOpen_ball.preimage H.continuous_phys
  mem_dom := by
    rw [← H.preimage_phys]
    exact mem_ball_self H.pos
  injOn := by
    have hW := H.ball_subset_window near
    have key : ∀ (x : ↥T) (y : ↥H.annulusPiece), x.val ∈ ball (H.phys p) r → x.val = y.val →
        H.tubePoint x = H.annulusPoint y := by
      intro x y hx hxy
      refine H.tubePoint_eq_annulusPoint_iff.mpr ⟨hxy, ?_⟩
      rcases y.property with hA | hRK
      · exact H.sep ⟨⟨x.property, hxy ▸ hA⟩, hW hx⟩
      · exact hxy ▸ hRK.2
    rw [← H.preimage_phys]
    intro a ha b hb hab
    rcases H.bridge_cover a with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
      rcases H.bridge_cover b with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · exact congrArg H.tubePoint (Subtype.ext hab)
    · exact key x y' ha hab
    · exact (key x' y hb hab.symm).symm
    · exact congrArg H.annulusPoint (Subtype.ext hab)
  image_eq := by
    have hW := H.ball_subset_window near
    rw [← H.preimage_phys]
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨hq, ?_⟩
      rcases H.bridge_cover q with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact H.fill ⟨Or.inr x.property, hW hq⟩
      · rcases y.property with hA | hRK
        · exact H.fill ⟨Or.inl hA, hW hq⟩
        · exact hRK.1
    · rintro ⟨hB, hR⟩
      rcases H.cover ⟨hR, hW hB⟩ with (hA | hT) | hK
      · exact ⟨H.annulusPoint ⟨w, Or.inl hA⟩, hB, rfl⟩
      · exact ⟨H.tubePoint ⟨w, hT⟩, hB, rfl⟩
      · exact ⟨H.annulusPoint ⟨w, Or.inr ⟨hR, hK⟩⟩, hB, rfl⟩
  isCompact_core := by
    intro ρ hρ
    have h : (H.tubePoint '' {x | x.val ∈ ball (H.phys p) r} ∪
        H.annulusPoint '' {y | y.val ∈ ball (H.phys p) r}) ∩ H.phys ⁻¹' closedBall (H.phys p) ρ =
        H.phys ⁻¹' closedBall (H.phys p) ρ := by
      rw [← H.preimage_phys]
      exact inter_eq_right.mpr (preimage_mono (closedBall_subset_ball hρ))
    rw [h]
    exact (isClosed_closedBall.preimage H.continuous_phys).isCompact

/-- The tube sheet away from the core: tube points over the ball, modelled on `T`. -/
def tubeSheet (p : H.Bridge) (far : ¬ ∃ z ∈ K, dist (H.phys p) z < r)
    (hp : p ∈ range H.tubePoint) : Sheet H.phys p r where
  dom := H.tubePoint '' {x | x.val ∈ ball (H.phys p) r}
  model := T
  isOpen_dom := by
    refine H.isOpen_of_pieces ?_ ?_
    · rw [preimage_image_eq _ H.tubePoint_injective]
      exact isOpen_ball.preimage continuous_subtype_val
    · have h : H.annulusPoint ⁻¹' (H.tubePoint '' {x | x.val ∈ ball (H.phys p) r}) = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro y ⟨x, hx, hxy⟩
        exact far ⟨x.val, (H.tubePoint_eq_annulusPoint_iff.mp hxy).2, mem_ball'.mp hx⟩
      rw [h]
      exact isOpen_empty
  mem_dom := by
    obtain ⟨x, rfl⟩ := hp
    exact ⟨x, mem_ball_self H.pos, rfl⟩
  injOn := H.phys_injOn_tube.mono (image_subset_range _ _)
  image_eq := by
    ext w
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨hx, x.property⟩
    · rintro ⟨hB, hT⟩
      exact ⟨H.tubePoint ⟨w, hT⟩, ⟨⟨w, hT⟩, hB, rfl⟩, rfl⟩
  isCompact_core := by
    intro ρ hρ
    have := H.compactSpace_tube
    have h : H.tubePoint '' {x | x.val ∈ ball (H.phys p) r} ∩
        H.phys ⁻¹' closedBall (H.phys p) ρ =
        range H.tubePoint ∩ H.phys ⁻¹' closedBall (H.phys p) ρ := by
      rw [H.image_tubePoint]
      ext q
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, closedBall_subset_ball hρ h3⟩, h3⟩
    rw [h]
    exact ((isCompact_range H.continuous_tubePoint).isClosed.inter
      (isClosed_closedBall.preimage H.continuous_phys)).isCompact

/-- The annulus sheet away from the core: annulus points over the ball, modelled on `A`. -/
def annulusSheet (p : H.Bridge) (far : ¬ ∃ z ∈ K, dist (H.phys p) z < r)
    (hp : p ∈ range H.annulusPoint) : Sheet H.phys p r where
  dom := H.annulusPoint '' {y | y.val ∈ ball (H.phys p) r}
  model := A
  isOpen_dom := by
    refine H.isOpen_of_pieces ?_ ?_
    · have h : H.tubePoint ⁻¹' (H.annulusPoint '' {y | y.val ∈ ball (H.phys p) r}) = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro x ⟨y, hy, hyx⟩
        have hxy := H.tubePoint_eq_annulusPoint_iff.mp hyx.symm
        exact far ⟨x.val, hxy.2, mem_ball'.mp (hxy.1 ▸ hy)⟩
      rw [h]
      exact isOpen_empty
    · rw [preimage_image_eq _ H.annulusPoint_injective]
      exact isOpen_ball.preimage continuous_subtype_val
  mem_dom := by
    obtain ⟨y, rfl⟩ := hp
    exact ⟨y, mem_ball_self H.pos, rfl⟩
  injOn := H.phys_injOn_annulus.mono (image_subset_range _ _)
  image_eq := by
    ext w
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨hy, ?_⟩
      rcases y.property with hA | hRK
      · exact hA
      · exact (far ⟨y.val, hRK.2, mem_ball'.mp hy⟩).elim
    · rintro ⟨hB, hA⟩
      exact ⟨H.annulusPoint ⟨w, Or.inl hA⟩, ⟨⟨w, Or.inl hA⟩, hB, rfl⟩, rfl⟩
  isCompact_core := by
    intro ρ hρ
    have := H.compactSpace_annulusPiece
    have h : H.annulusPoint '' {y | y.val ∈ ball (H.phys p) r} ∩
        H.phys ⁻¹' closedBall (H.phys p) ρ =
        range H.annulusPoint ∩ H.phys ⁻¹' closedBall (H.phys p) ρ := by
      rw [H.image_annulusPoint]
      ext q
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, closedBall_subset_ball hρ h3⟩, h3⟩
    rw [h]
    exact ((isCompact_range H.continuous_annulusPoint).isClosed.inter
      (isClosed_closedBall.preimage H.continuous_phys)).isCompact

theorem mem_range_annulusPoint_of_notMem {p : H.Bridge} (hp : p ∉ range H.tubePoint) :
    p ∈ range H.annulusPoint := by
  rcases H.bridge_cover p with h | h
  · exact (hp h).elim
  · exact h

open Classical in
/-- The sheet through a point, of the uniform radius `r`. -/
def sheet (p : H.Bridge) : Sheet H.phys p r :=
  if near : ∃ z ∈ K, dist (H.phys p) z < r then H.windowSheet p near
  else if hp : p ∈ range H.tubePoint then H.tubeSheet p near hp
  else H.annulusSheet p near (H.mem_range_annulusPoint_of_notMem hp)

/-- **Uniform chart alternatives.** Within `r` of the core the sheet is the window
model; otherwise it is the tube alone on the tube sheet and the annuli alone on the
annulus sheet. -/
theorem sheet_model (p : H.Bridge) :
    ((∃ z ∈ K, dist (H.phys p) z < r) ∧ (H.sheet p).model = R ∧ ball (H.phys p) r ⊆ Wn) ∨
    ((∀ z ∈ K, r ≤ dist (H.phys p) z) ∧ p ∈ range H.tubePoint ∧ (H.sheet p).model = T) ∨
    ((∀ z ∈ K, r ≤ dist (H.phys p) z) ∧ p ∈ range H.annulusPoint ∧ (H.sheet p).model = A) := by
  by_cases near : ∃ z ∈ K, dist (H.phys p) z < r
  · left
    refine ⟨near, ?_, H.ball_subset_window near⟩
    unfold sheet
    rw [dite_eq_left near]
    rfl
  · have far : ∀ z ∈ K, r ≤ dist (H.phys p) z := fun z hz =>
      not_lt.mp fun h => near ⟨z, hz, h⟩
    by_cases hp : p ∈ range H.tubePoint
    · right; left
      refine ⟨far, hp, ?_⟩
      unfold sheet
      rw [dite_eq_right near, dite_eq_left hp]
      rfl
    · right; right
      refine ⟨far, H.mem_range_annulusPoint_of_notMem hp, ?_⟩
      unfold sheet
      rw [dite_eq_right near, dite_eq_right hp]
      rfl

/-- The sheet of a tube point away from the core consists of tube points only, and the
sheet of an annulus point away from the core of annulus points only. -/
theorem sheet_dom_tube {p : H.Bridge} (far : ∀ z ∈ K, r ≤ dist (H.phys p) z)
    (hp : p ∈ range H.tubePoint) :
    (H.sheet p).dom = H.tubePoint '' {x | x.val ∈ ball (H.phys p) r} := by
  have near : ¬ ∃ z ∈ K, dist (H.phys p) z < r := fun ⟨z, hz, h⟩ => not_le.mpr h (far z hz)
  unfold sheet
  rw [dite_eq_right near, dite_eq_left hp]
  rfl

theorem sheet_dom_annulus {p : H.Bridge} (far : ∀ z ∈ K, r ≤ dist (H.phys p) z)
    (hp : p ∉ range H.tubePoint) :
    (H.sheet p).dom = H.annulusPoint '' {y | y.val ∈ ball (H.phys p) r} := by
  have near : ¬ ∃ z ∈ K, dist (H.phys p) z < r := fun ⟨z, hz, h⟩ => not_le.mpr h (far z hz)
  unfold sheet
  rw [dite_eq_right near, dite_eq_right hp]
  rfl

theorem sheet_dom_window {p : H.Bridge} (near : ∃ z ∈ K, dist (H.phys p) z < r) :
    (H.sheet p).dom = H.tubePoint '' {x | x.val ∈ ball (H.phys p) r} ∪
      H.annulusPoint '' {y | y.val ∈ ball (H.phys p) r} := by
  unfold sheet
  rw [dite_eq_left near]
  rfl

/-- The physical position of a point lies in the model of its sheet. -/
theorem phys_mem_sheet_model (p : H.Bridge) : H.phys p ∈ (H.sheet p).model := by
  have h : H.phys p ∈ H.phys '' (H.sheet p).dom := mem_image_of_mem _ (H.sheet p).mem_dom
  rw [(H.sheet p).image_eq] at h
  exact h.2

/-- The material structure of the bridge from the normal collars of its three models. -/
def material {ε : ℝ} (hε : ε ≤ r)
    (nT : ∀ x ∈ frontier T, ∃ n, IsOutwardNormal T x n)
    (nA : ∀ x ∈ frontier A, ∃ n, IsOutwardNormal A x n)
    (nR : ∀ x ∈ frontier R ∩ Wn, ∃ n, IsOutwardNormal R x n)
    (cT : CollarInj T univ ε) (cA : CollarInj A univ ε) (cR : CollarInj R Wn ε) :
    Material H.phys r ε where
  sheet := H.sheet
  normal_exists := by
    intro p hp
    rcases H.sheet_model p with ⟨near, hm, hW⟩ | ⟨far, hpT, hm⟩ | ⟨far, hpA, hm⟩
    · rw [hm] at hp ⊢
      exact nR _ ⟨hp, hW (mem_ball_self H.pos)⟩
    · rw [hm] at hp ⊢
      exact nT _ hp
    · rw [hm] at hp ⊢
      exact nA _ hp
  collar_inj := by
    intro p
    rcases H.sheet_model p with ⟨near, hm, hW⟩ | ⟨far, hpT, hm⟩ | ⟨far, hpA, hm⟩
    · rw [hm]
      intro x y n n' t t' hx hy
      exact cR x y n n' t t' (hW hx) (hW hy)
    · rw [hm]
      intro x y n n' t t' _ _
      exact cT x y n n' t t' (mem_univ _) (mem_univ _)
    · rw [hm]
      intro x y n n' t t' _ _
      exact cA x y n n' t t' (mem_univ _) (mem_univ _)
  inward := by
    intro p n hn
    have hmem := H.phys_mem_sheet_model p
    rcases H.sheet_model p with ⟨near, hm, hW⟩ | ⟨far, hpT, hm⟩ | ⟨far, hpA, hm⟩
    · rw [hm] at hn hmem ⊢
      refine inward_mem_of_collarInj cR (fun y hy hyW => nR y ⟨hy, hyW⟩)
        (hW (mem_ball_self H.pos)) hmem hn ?_
      intro t ht
      obtain ⟨z, hz, hd⟩ := near
      refine H.buffer z hz ?_
      rw [mem_ball]
      have h1 : dist (H.phys p - t • n) (H.phys p) = t := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn.1, mul_one,
          Real.norm_eq_abs, abs_of_pos ht.1]
      linarith [dist_triangle (H.phys p - t • n) (H.phys p) z, ht.2]
    · rw [hm] at hn hmem ⊢
      exact inward_mem_of_collarInj cT (fun y hy _ => nT y hy) (mem_univ _) hmem hn
        (fun _ _ => mem_univ _)
    · rw [hm] at hn hmem ⊢
      exact inward_mem_of_collarInj cA (fun y hy _ => nA y hy) (mem_univ _) hmem hn
        (fun _ _ => mem_univ _)

theorem material_sheet {ε : ℝ} (hε : ε ≤ r)
    (nT : ∀ x ∈ frontier T, ∃ n, IsOutwardNormal T x n)
    (nA : ∀ x ∈ frontier A, ∃ n, IsOutwardNormal A x n)
    (nR : ∀ x ∈ frontier R ∩ Wn, ∃ n, IsOutwardNormal R x n)
    (cT : CollarInj T univ ε) (cA : CollarInj A univ ε) (cR : CollarInj R Wn ε) (p : H.Bridge) :
    (H.material hε nT nA nR cT cA cR).sheet p = H.sheet p := rfl

end Overlap

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.Overlap.sheet,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.Overlap.sheet_model,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.Overlap.material,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.Overlap.tubePoint_eq_annulusPoint_iff] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"

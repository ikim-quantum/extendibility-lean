import ExtendibilityPaper.Geometry.SmoothDiskRecipe
import Mathlib.Topology.Algebra.Module.Cardinality

/-! The two-cap geometry of the standard merging configurations of Theorem
9.16. Distances and all buffers are in the original physical metric. -/
noncomputable section
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.MicroRecipe
variable {d : ℕ} [NeZero d]

def cap (i : Fin d) (upper : Bool) : Set (RoundBall.Boundary d) :=
  if upper then {n | (1:ℝ)/2 ≤ n.val i} else {n | n.val i ≤ -(1:ℝ)/2}

def band (i : Fin d) : Set (RoundBall.Boundary d) := (cap i false ∪ cap i true)ᶜ

def capImage (F : SmoothDiskEmbedding d) (i : Fin d) (u : Bool) :=
  F.boundaryMap '' cap i u

def capPair (F : SmoothDiskEmbedding d) (i : Fin d) :=
  capImage F i false ∪ capImage F i true

theorem patches_cover (F : SmoothDiskEmbedding d) (i : Fin d) :
    capPair F i ∪ F.boundaryMap '' band i = range F.boundaryMap := by
  unfold capPair capImage band
  rw [←image_union,←image_union,union_compl_self,image_univ]

def configuration (F : SmoothDiskEmbedding d) (i : Fin d) (a : ℝ) : Configuration (Ambient d) := by
  let U := thickening a (capPair F i)
  let V := thickening a (F.boundaryMap '' band i)
  refine ⟨U \ V, interior F.image \ (U ∪ V), V \ U, U ∩ V,
    ?_,?_,?_,?_,?_,?_⟩ <;> apply disjoint_left.mpr <;> intro x hx hy <;> simp_all

theorem input (F : SmoothDiskEmbedding d) (i : Fin d) (a : ℝ) :
    (configuration F i a).input = thickening a (capImage F i false) ∪ thickening a (capImage F i true) := by
  change (_ \ _) ∪ (_ ∩ _) = _
  rw [←thickening_union]
  unfold capPair
  ext x
  simp only [mem_sdiff,mem_union,mem_inter_iff]
  tauto

theorem discarded (F : SmoothDiskEmbedding d) (i : Fin d) (a : ℝ) :
    (configuration F i a).discardedSide = thickening a (F.boundaryMap '' band i) := by
  ext x
  simp only [Configuration.discardedSide,configuration,mem_sdiff,mem_union,mem_inter_iff]
  tauto

theorem core (F : SmoothDiskEmbedding d) (i : Fin d) (a : ℝ) :
    (configuration F i a).C = interior F.image \ thickening a (range F.boundaryMap) := by
  rw [←patches_cover F i,thickening_union]
  rfl

/-- Separation of the cap images implies clearance for the *entire*
two input components, without any assumption on their diameters. -/
theorem input_clearance (F : SmoothDiskEmbedding d) (i : Fin d) {a s : ℝ}
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    {x y : Ambient d} (hx : x ∈ thickening a (capImage F i false))
    (hy : y ∈ thickening a (capImage F i true)) : s-2*a < dist x y := by
  obtain ⟨p,hp,hxp⟩ := mem_thickening_iff.mp hx
  obtain ⟨q,hq,hyq⟩ := mem_thickening_iff.mp hy
  have h := dist_triangle p x q
  rw [dist_comm p x] at h
  linarith [dist_triangle x y q,hsep p hp q hq]

/-- Choose a common depth for both cap neighborhoods avoiding all the
spin sites. Each entire closed offset has an a/4 buffer in the input
component, leaving room for the boundary attachment operation. -/
theorem buffered_offsets (F : SmoothDiskEmbedding d) (i : Fin d) {a : ℝ} (ha : 0 < a)
    (sites : Set (Ambient d)) (hsites : sites.Countable) :
    ∃ r ∈ Ioo (a/4) (a/2), ∀ u : Bool,
      (∀ x ∈ sites, infDist x (capImage F i u) ≠ r) ∧
      thickening (a/4) (cthickening r (capImage F i u)) ⊆ thickening a (capImage F i u) := by
  let radii (u : Bool) := (fun x => infDist x (capImage F i u)) '' sites
  have hc : (radii false ∪ radii true).Countable := (hsites.image _).union (hsites.image _)
  have hne : (Ioo (a/4) (a/2)).Nonempty := nonempty_Ioo.mpr (by linarith)
  obtain ⟨r,hr,hout⟩ := (hc.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo hne
  refine ⟨r,hr,fun u => ⟨?_,?_⟩⟩
  · intro x hx he
    apply hout
    cases u
    · exact Or.inl ⟨x,hx,he⟩
    · exact Or.inr ⟨x,hx,he⟩
  · apply (thickening_cthickening_subset (a/4) (by linarith [hr.1] : 0 ≤ r) _).trans
    exact thickening_mono (by linarith [hr.2]) _

/-- The chosen seams themselves avoid every spin, including at the
boundary of the closed offset. The cap neighborhoods used for the
gluing have pairwise clearance at least half the separation scale. -/
theorem attachment_buffers (F : SmoothDiskEmbedding d) (i : Fin d)
    {a s : ℝ} (ha : 0 < a) (has : a ≤ s/4) (sites : Set (Ambient d)) (hc : sites.Countable)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q) :
    ∃ r ∈ Ioo (a/4) (a/2),
      (∀ u : Bool, Disjoint (frontier (cthickening r (capImage F i u))) sites ∧
        thickening (a/4) (cthickening r (capImage F i u)) ⊆ (configuration F i a).input) ∧
      ∀ x ∈ thickening (a/4) (cthickening r (capImage F i false)),
      ∀ y ∈ thickening (a/4) (cthickening r (capImage F i true)), s/2 < dist x y := by
  obtain ⟨r,hr,h⟩ := buffered_offsets F i ha sites hc
  refine ⟨r,hr,fun u => ⟨?_,?_⟩,?_⟩
  · apply disjoint_left.mpr
    intro x hx hs
    apply (h u).1 x hs
    have he := (frontier_cthickening_subset _) hx
    change infEDist x (capImage F i u) = ENNReal.ofReal r at he
    simpa [infDist,ENNReal.toReal_ofReal (by linarith [hr.1] : 0 ≤ r)] using congrArg ENNReal.toReal he
  · rw [input]
    cases u
    · exact (h false).2.trans subset_union_left
    · exact (h true).2.trans subset_union_right
  · intro x hx y hy
    have he := input_clearance F i hsep ((h false).2 hx) ((h true).2 hy)
    linarith

end ExtendibilityPaper.SectionNine.StandardMerging

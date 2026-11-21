import ExtendibilityPaper.SectionEight.GluedAtlasTameness
import ExtendibilityPaper.Geometry.WorkingCollarRegions

/-! Coordinates for embedding a parent's outer extension in the glued outer
extension. Original points, surviving exterior faces, and marked exterior
faces have distinct coordinates at strictly positive exterior depth. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.WorkingCollar
open scoped Manifold ContDiff

namespace ExtensionSide
variable {d : ℕ} [NeZero d]
  {M S N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  (b : SmoothBoundary d M S) (j : N ↪ S) (a : ℝ)

abbrev Coordinates := M ⊕ ((↥(range j)ᶜ × Ico (-a) 0) ⊕ (N × Ico (-a) 0))

def closedDepth (t : Ico (-a) 0) : Icc (-a) 0 := ⟨t.val,t.property.1,t.property.2.le⟩

def parentPoint : Coordinates (M := M) j a → Completion b a
  | .inl x => original b a x
  | .inr (.inl (s,t)) => outer b a (s.val,closedDepth a t)
  | .inr (.inr (s,t)) => outer b a (j s,closedDepth a t)

private theorem original_ne_outer {x : M} (s : S) (t : Ico (-a) 0) :
    original b a x ≠ outer b a (s,closedDepth a t) := fun h =>
  t.property.2.ne ((original_eq_outer_iff b a _ _).mp h).2

private theorem outer_eq {s s' : S} {t t' : Ico (-a) 0}
    (h : outer b a (s,closedDepth a t) = outer b a (s',closedDepth a t')) :
    s = s' ∧ t = t' := by
  have he := outer_injective b a h
  exact ⟨congrArg Prod.fst he, Subtype.ext (congrArg (fun q : S × Icc (-a) 0 => q.2.val) he)⟩

theorem parentPoint_bijective : Function.Bijective (parentPoint b j a) := by
  constructor
  · rintro (x | (⟨s,t⟩ | ⟨s,t⟩)) (y | (⟨s',t'⟩ | ⟨s',t'⟩)) he
    · exact congrArg Sum.inl (original_injective b a he)
    · exact (original_ne_outer b a _ _ he).elim
    · exact (original_ne_outer b a _ _ he).elim
    · exact (original_ne_outer b a _ _ he.symm).elim
    · obtain ⟨hs,ht⟩ := outer_eq b a he
      exact congrArg (fun p => Sum.inr (Sum.inl p)) (Prod.ext (Subtype.ext hs) ht)
    · obtain ⟨hs,_⟩ := outer_eq b a he
      exact (s.property ⟨s',hs.symm⟩).elim
    · exact (original_ne_outer b a _ _ he.symm).elim
    · obtain ⟨hs,_⟩ := outer_eq b a he
      exact (s'.property ⟨s,hs⟩).elim
    · obtain ⟨hs,ht⟩ := outer_eq b a he
      exact congrArg (fun p => Sum.inr (Sum.inr p)) (Prod.ext (j.injective hs) ht)
  · intro x
    obtain ⟨y,rfl⟩ := cover_surjective b a x
    rcases y with m | ⟨s,t⟩
    · exact ⟨.inl m,rfl⟩
    · by_cases h : t.val = 0
      · exact ⟨.inl (b.inclusion s), (original_eq_outer_iff b a _ _).mpr ⟨rfl,h⟩⟩
      let z : Ico (-a) 0 := ⟨t.val,t.property.1,lt_of_le_of_ne t.property.2 h⟩
      by_cases hs : s ∈ range j
      · obtain ⟨n,rfl⟩ := hs
        exact ⟨.inr (.inr (n,z)), rfl⟩
      · exact ⟨.inr (.inl (⟨s,hs⟩,z)),rfl⟩

def parentEquiv : Coordinates (M := M) j a ≃ Completion b a :=
  Equiv.ofBijective (parentPoint b j a) (parentPoint_bijective b j a)

variable {X D : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace d) X]
  [TopologicalSpace D] [ChartedSpace (Ambient (d-1)) D] (B : SmoothBoundary d X D)

/-- The two branches of the marked normal chart and the surviving boundary
inclusion determine a placement in the extended host. -/
structure Placement where
  own : M ↪ X
  keep : ↥(range j)ᶜ ↪ D
  cross : (N × Ico (-a) 0) ↪ X
  separate : ∀ x z, own x ≠ cross z

variable {B j a} (e : Placement (M := M) j a (D := D) (X := X))
def hostPoint : Coordinates (M := M) j a → Completion B a
  | .inl x => original B a (e.own x)
  | .inr (.inl (s,t)) => outer B a (e.keep s,closedDepth a t)
  | .inr (.inr p) => original B a (e.cross p)

theorem hostPoint_injective : Function.Injective (hostPoint (B := B) e) := by
  rintro (x | (⟨s,t⟩ | p)) (y | (⟨s',t'⟩ | q)) he
  · exact congrArg Sum.inl (e.own.injective (original_injective B a he))
  · exact (original_ne_outer B a _ _ he).elim
  · exact (e.separate _ _ (original_injective B a he)).elim
  · exact (original_ne_outer B a _ _ he.symm).elim
  · obtain ⟨hs,ht⟩ := outer_eq B a he
    exact congrArg (fun p => Sum.inr (Sum.inl p)) (Prod.ext (e.keep.injective hs) ht)
  · exact (original_ne_outer B a _ _ he.symm).elim
  · exact (e.separate _ _ (original_injective B a he).symm).elim
  · exact (original_ne_outer B a _ _ he).elim
  · exact congrArg (fun p => Sum.inr (Sum.inr p)) (e.cross.injective (original_injective B a he))

def embedding : Completion b a ↪ Completion B a :=
  (parentEquiv b j a).symm.toEmbedding.trans ⟨hostPoint e,hostPoint_injective e⟩

theorem embedding_parentPoint (p : Coordinates (M := M) j a) :
    embedding (B := B) b e (parentPoint b j a p) = hostPoint e p := by
  change hostPoint e ((parentEquiv b j a).symm (parentEquiv b j a p)) = _
  rw [Equiv.symm_apply_apply]

/-- Truncate only the marked exterior strip, using the supplied signed-depth
cut on that strip. The surviving boundary uses the full open witness. -/
def truncated (w : ℝ) (cut : ℝ → Prop) : Set (Completion b a) :=
  parentPoint b j a '' {p | match p with
    | .inl _ => True
    | .inr (.inl (_,t)) => -w < t.val
    | .inr (.inr (_,t)) => -w < t.val ∧ cut t.val}

theorem image_truncated (w : ℝ) (cut : ℝ → Prop) :
    embedding (B := B) b e '' truncated b (j := j) (a := a) w cut =
      range (original B a ∘ e.own) ∪
      (fun p : ↥(range j)ᶜ × Ico (-a) 0 => outer B a (e.keep p.1,closedDepth a p.2)) ''
        {p | -w < p.2.val} ∪
      (fun p : N × Ico (-a) 0 => original B a (e.cross p)) ''
        {p | -w < p.2.val ∧ cut p.2.val} := by
  ext x
  constructor
  · rintro ⟨_,⟨p,h,rfl⟩,rfl⟩
    rw [embedding_parentPoint]
    rcases p with y | (p|p)
    · exact Or.inl (Or.inl ⟨y,rfl⟩)
    · exact Or.inl (Or.inr ⟨p,h,rfl⟩)
    · exact Or.inr ⟨p,h,rfl⟩
  · rintro ((⟨y,rfl⟩|⟨p,h,rfl⟩)|⟨p,h,rfl⟩)
    · exact ⟨_,⟨.inl y,True.intro,rfl⟩,embedding_parentPoint b e _⟩
    · exact ⟨_,⟨.inr (.inl p),h,rfl⟩,embedding_parentPoint b e _⟩
    · exact ⟨_,⟨.inr (.inr p),h,rfl⟩,embedding_parentPoint b e _⟩

end ExtensionSide
end ExtendibilityPaper.SectionEight

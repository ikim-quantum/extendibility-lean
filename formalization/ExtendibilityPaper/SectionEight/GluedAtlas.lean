import ExtendibilityPaper.SectionEight.GluedAtlasCore

/-! An atlas for the topological boundary pushout, using actual parent
charts on the open complements and physical Euclidean charts on the
identified seam. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedHalfSpaceAtlas
open scoped Manifold ContDiff

variable {d : ℕ} [NeZero d]
variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
variable {F : X → Ambient d} {G : Y → Ambient d}

/-- A Euclidean physical neighborhood is an interior chart of the
halfspace model. In particular its center has strictly positive depth. -/
theorem halfspace_of_ambient_chart (s : OpenPartialHomeomorph X (Ambient d)) (x : X)
    (hx : x ∈ s.source) (hF : EqOn F s s.source) :
    ∃ C : ChartData F, x ∈ C.chart.source ∧ (C.chart x).val 0 ≠ 0 := by
  let U : Set (Ambient d) := {z | (0 : ℝ) ≤ 1}
  let b : Ambient d ≃ₜ U := (Homeomorph.Set.univ _).symm.trans
    (Homeomorph.setCongr (show univ = U by ext z; simp [U]))
  let t := s.trans b.toOpenPartialHomeomorph
  have hx' : x ∈ t.source := ⟨hx,mem_univ _⟩
  have hreg : ∀ y : {z : Ambient d | (0 : ℝ) = 1}, 0 < ‖fderiv ℝ (fun _ : Ambient d => (0:ℝ)) y.val‖ :=
    fun y => (zero_ne_one y.property).elim
  obtain ⟨C,hC,hb⟩ := exists_chartData_of_sublevel (f := fun _ => (0:ℝ)) (a := 1) contDiff_const hreg
    (F := F) t (fun z hz => hF hz.1) x hx'
  exact ⟨C,hC,fun h => zero_ne_one (hb.mp h)⟩

/-- Copy a parent chart through two physical-preserving open embeddings.
The depth at the point, including at a surviving boundary point, is preserved. -/
theorem halfspace_chart_on_open_copy {e : D → X} {m : D → Y} (he : IsOpenEmbedding e)
    (hm : IsOpenEmbedding m) (h : ∀ v, F (e v) = G (m v)) (v : D)
    (C : ChartData G) (hv : m v ∈ C.chart.source) :
    ∃ C' : ChartData F, e v ∈ C'.chart.source ∧ C'.chart (e v) = C.chart (m v) := by
  letI : Nonempty D := ⟨v⟩
  let a := he.toOpenPartialHomeomorph e
  let b := hm.toOpenPartialHomeomorph m
  let s := a.symm.trans b
  have hF : ∀ x ∈ s.source, F x = G (s x) := by
    intro x hx
    exact (congrArg F (a.right_inv hx.1).symm).trans (h (a.symm x))
  have h₁ : e v ∈ a.target := a.map_source (show v ∈ a.source from mem_univ _)
  have h₂ : a.symm (e v) = v := he.toOpenPartialHomeomorph_left_inv e
  have h₃ : s (e v) = m v := congrArg m h₂
  exact ⟨C.pullback s hF, ⟨⟨h₁,mem_univ _⟩, (show s (e v) ∈ C.chart.source by rwa [h₃])⟩, congrArg C.chart h₃⟩

namespace Glued
variable {N M M' : Type*} [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace M']
variable (l : N ↪ M) (k : N ↪ M') (hl : IsClosedEmbedding l) (hk : IsClosedEmbedding k)

include hl hk in
theorem openEmbedding_left_off : IsOpenEmbedding
    (fun x : ↥((range l)ᶜ) => left l k x.val) := by
  refine ⟨(closedEmbedding_left l k hl.continuous hk).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  have he : range (fun x : ↥((range l)ᶜ) => left l k x.val) = (range (right l k))ᶜ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩ ⟨y',he⟩
      obtain ⟨z,hz,_⟩ := (left_eq_right_iff l k).mp he.symm
      exact y.property ⟨z,hz⟩
    · intro hx
      induction x using Quotient.inductionOn with
      | _ a =>
        rcases a with y|y
        · refine ⟨⟨y,?_⟩,rfl⟩
          rintro ⟨z,rfl⟩
          exact hx ⟨k z,((left_eq_right_iff _ _).mpr ⟨z,rfl,rfl⟩).symm⟩
        · exact (hx ⟨y,rfl⟩).elim
  rw [he]
  exact (closedEmbedding_right l k hl hk.continuous).isClosed_range.isOpen_compl

include hl hk in
theorem openEmbedding_right_off : IsOpenEmbedding
    (fun x : ↥((range k)ᶜ) => right l k x.val) := by
  refine ⟨(closedEmbedding_right l k hl hk.continuous).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  have he : range (fun x : ↥((range k)ᶜ) => right l k x.val) = (range (left l k))ᶜ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩ ⟨y',he⟩
      obtain ⟨z,_,hz⟩ := (left_eq_right_iff l k).mp he
      exact y.property ⟨z,hz⟩
    · intro hx
      induction x using Quotient.inductionOn with
      | _ a =>
        rcases a with y|y
        · exact (hx ⟨y,rfl⟩).elim
        · refine ⟨⟨y,?_⟩,rfl⟩
          rintro ⟨z,rfl⟩
          exact hx ⟨l z,(left_eq_right_iff _ _).mpr ⟨z,rfl,rfl⟩⟩
  rw [he]
  exact (closedEmbedding_left l k hl.continuous hk).isClosed_range.isOpen_compl

variable {f : M → Ambient d} {g : M' → Ambient d}
variable (agree : ∀ z, f (l z) = g (k z))
variable (L : AtlasData f) (Q : AtlasData g)

/-- The boundary consists of the two original boundaries with the marked
components removed, retaining source occurrences. -/
def survivingBoundary : Set (Glued l k) :=
  (left l k '' (L.boundarySet \ range l)) ∪ (right l k '' (Q.boundarySet \ range k))

variable (seam : ∀ z, ∃ c : OpenPartialHomeomorph (Glued l k) (Ambient d),
  left l k (l z) ∈ c.source ∧ EqOn (physicalMap l k f g agree) c c.source)

include hl hk seam in
theorem exists_glued_halfspace_chart (x : Glued l k) :
    ∃ C : ChartData (physicalMap l k f g agree), x ∈ C.chart.source ∧
      ((C.chart x).val 0 = 0 ↔ x ∈ survivingBoundary l k L Q) := by
  have atSeam (z : N) : ∃ C : ChartData (physicalMap l k f g agree), left l k (l z) ∈ C.chart.source ∧
      ((C.chart (left l k (l z))).val 0 = 0 ↔ left l k (l z) ∈ survivingBoundary l k L Q) := by
    obtain ⟨s,hs,hf⟩ := seam z
    obtain ⟨C,hC,hn⟩ := halfspace_of_ambient_chart s _ hs hf
    refine ⟨C,hC,⟨fun h => (hn h).elim,?_⟩⟩
    rintro (⟨y,hy,he⟩ | ⟨y,hy,he⟩)
    · exact (hy.2 ⟨z,(left_injective l k he).symm⟩).elim
    · obtain ⟨w,_,hw⟩ := (left_eq_right_iff l k).mp he.symm
      exact (hy.2 ⟨w,hw⟩).elim
  induction x using Quotient.inductionOn with
  | _ w =>
    rcases w with x|x
    · by_cases hx : x ∈ range l
      · obtain ⟨z,rfl⟩ := hx; exact atSeam z
      obtain ⟨C,hC,he⟩ := halfspace_chart_on_open_copy (openEmbedding_left_off l k hl hk)
        hl.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal (F := physicalMap l k f g agree)
        (G := f) (fun _ => rfl) ⟨x,hx⟩ (L.localChart x) (L.mem_source x)
      refine ⟨C,hC,?_⟩
      change (C.chart (left l k x)).val 0 = 0 ↔ left l k x ∈ survivingBoundary l k L Q
      change C.chart (left l k x) = (L.localChart x).chart x at he
      rw [he, ← L.isBoundaryPoint_iff]
      constructor
      · intro hb; exact Or.inl ⟨x,⟨hb,hx⟩,rfl⟩
      · rintro (⟨y,hy,he⟩|⟨y,_,he⟩)
        · exact (left_injective l k he) ▸ hy.1
        · obtain ⟨z,hz,_⟩ := (left_eq_right_iff l k).mp he.symm
          exact (hx ⟨z,hz⟩).elim
    · by_cases hx : x ∈ range k
      · obtain ⟨z,rfl⟩ := hx
        change ∃ C : ChartData (physicalMap l k f g agree), right l k (k z) ∈ C.chart.source ∧
          ((C.chart (right l k (k z))).val 0 = 0 ↔ right l k (k z) ∈ survivingBoundary l k L Q)
        simpa only [show left l k (l z) = right l k (k z) from (left_eq_right_iff _ _).mpr ⟨z,rfl,rfl⟩] using atSeam z
      obtain ⟨C,hC,he⟩ := halfspace_chart_on_open_copy (openEmbedding_right_off l k hl hk)
        hk.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal (F := physicalMap l k f g agree)
        (G := g) (fun _ => rfl) ⟨x,hx⟩ (Q.localChart x) (Q.mem_source x)
      refine ⟨C,hC,?_⟩
      change (C.chart (right l k x)).val 0 = 0 ↔ right l k x ∈ survivingBoundary l k L Q
      change C.chart (right l k x) = (Q.localChart x).chart x at he
      rw [he, ← Q.isBoundaryPoint_iff]
      constructor
      · intro hb; exact Or.inr ⟨x,⟨hb,hx⟩,rfl⟩
      · rintro (⟨y,hy,he⟩|⟨y,hy,he⟩)
        · obtain ⟨z,_,hz⟩ := (left_eq_right_iff l k).mp he
          exact (hx ⟨z,hz⟩).elim
        · exact (right_injective l k he) ▸ hy.1

def gluedAtlas : AtlasData (physicalMap l k f g agree) where
  localChart x := (exists_glued_halfspace_chart l k hl hk agree L Q seam x).choose
  mem_source x := (exists_glued_halfspace_chart l k hl hk agree L Q seam x).choose_spec.1

theorem gluedAtlas_boundarySet :
    (gluedAtlas l k hl hk agree L Q seam).boundarySet = survivingBoundary l k L Q := by
  ext x
  exact ((gluedAtlas l k hl hk agree L Q seam).isBoundaryPoint_iff x).trans
    (exists_glued_halfspace_chart l k hl hk agree L Q seam x).choose_spec.2

end Glued
end ExtendibilityPaper.SectionEight

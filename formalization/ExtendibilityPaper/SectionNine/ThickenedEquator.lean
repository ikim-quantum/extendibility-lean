import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-! The strengthened four-region configuration in Theorem 9.13. Enlarging E
along the equator leaves the support and C unchanged, and costs at most a
factor two in the comparison with the standard configuration. -/

noncomputable section
namespace ExtendibilityPaper.SectionNine
open Set Metric Geometry Geometry.MicroRecipe
open scoped Manifold ContDiff

/-- Reassign sites in B or D to the discarded collar E. -/
def enlargeErased {X : Type*} (p : Configuration X) (Z : Set X)
    (hZ : Z ⊆ p.B ∪ p.D ∪ p.E) : Configuration X where
  B := p.B \ Z
  C := p.C
  D := p.D \ Z
  E := p.E ∪ Z
  disjoint_BC := p.disjoint_BC.mono_left sdiff_subset
  disjoint_BD := p.disjoint_BD.mono sdiff_subset sdiff_subset
  disjoint_BE := disjoint_left.mpr fun _ h k => k.elim (disjoint_left.mp p.disjoint_BE h.1) h.2
  disjoint_CD := p.disjoint_CD.mono_right sdiff_subset
  disjoint_CE := by
    apply disjoint_left.mpr
    intro x hx hh
    rcases hh with he | hz
    · exact disjoint_left.mp p.disjoint_CE hx he
    rcases hZ hz with (hb | hd) | he
    · exact disjoint_left.mp p.disjoint_BC hb hx
    · exact disjoint_left.mp p.disjoint_CD hx hd
    · exact disjoint_left.mp p.disjoint_CE hx he
  disjoint_DE := disjoint_left.mpr fun _ h k => k.elim (disjoint_left.mp p.disjoint_DE h.1) h.2

theorem enlargeErased_stronger {X : Type*} {p q : Configuration X} (hp : Configuration.Stronger p q)
    (Z : Set X) (hZ : Z ⊆ p.B ∪ p.D ∪ p.E) (hread : Z ⊆ q.input ∩ q.discardedSide) :
    Configuration.Stronger (enlargeErased p Z hZ) q := by
  refine ⟨?_,?_,hp.interior_subset,?_⟩
  · rintro x (⟨hb,_⟩ | he | hz)
    · exact hp.input_subset (Or.inl hb)
    · exact hp.input_subset (Or.inr he)
    · exact (hread hz).1
  · rintro x (⟨hd,_⟩ | he | hz)
    · exact hp.discarded_subset (Or.inl hd)
    · exact hp.discarded_subset (Or.inr he)
    · exact (hread hz).2
  · rintro x (((⟨hb,_⟩ | hc) | ⟨hd,_⟩) | (he | hz))
    · exact hp.support_subset (Or.inl (Or.inl (Or.inl hb)))
    · exact hp.support_subset (Or.inl (Or.inl (Or.inr hc)))
    · exact hp.support_subset (Or.inl (Or.inr hd))
    · exact hp.support_subset (Or.inr he)
    · rcases hZ hz with (hb | hd) | he
      · exact hp.support_subset (Or.inl (Or.inl (Or.inl hb)))
      · exact hp.support_subset (Or.inl (Or.inr hd))
      · exact hp.support_subset (Or.inr he)

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The open a-neighborhood of the a/2 boundary strip around the equator. -/
def equatorialBand (a : ℝ) : Set (Ambient d) :=
  thickening a (range F.boundaryMap ∩ thickening (a/2) (F.equator i))

theorem equatorialBand_subset_sides (a : ℝ) :
    equatorialBand F i a ⊆ (F.configuration i a).B ∪ (F.configuration i a).D ∪ (F.configuration i a).E := by
  have h := thickening_subset_of_subset a
    (inter_subset_left : range F.boundaryMap ∩ thickening (a/2) (F.equator i) ⊆ range F.boundaryMap)
  intro x hx
  have h' := h hx
  rw [← F.lowerPatch_union_upperPatch i, thickening_union] at h'
  change x ∈ (_ \ _) ∪ (_ \ _) ∪ (_ ∩ _)
  simp only [mem_union,mem_sdiff,mem_inter_iff] at *
  tauto

theorem equatorialBand_subset_readouts {a : ℝ} (ha : 0 ≤ a) :
    equatorialBand F i a ⊆ (F.configuration i (2*a)).input ∩ (F.configuration i (2*a)).discardedSide := by
  have h : equatorialBand F i a ⊆ thickening (2*a) (F.equator i) :=
    ((thickening_subset_of_subset _ inter_subset_right).trans
      (thickening_thickening_subset _ _ _)).trans (thickening_mono (by linarith) _)
  rw [F.configuration_input,F.configuration_discardedSide]
  exact subset_inter (h.trans (thickening_subset_of_subset _ (F.equator_subset_lowerPatch i)))
    (h.trans (thickening_subset_of_subset _ (F.equator_subset_upperPatch i)))

/-- The actual (unsmoothed) widened erased region contains the original E
for any embedded tame disk at a thickness within its normal reach. -/
theorem original_erased_subset_band {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) (ht : F.IsTameBoundary R) :
    (F.configuration i a).E ⊆ equatorialBand F i a := by
  change thickening a (F.lowerPatch i) ∩ thickening a (F.upperPatch i) ⊆ _
  rw [F.thickening_lowerPatch_inter_upperPatch i ht haR]
  apply thickening_subset_of_subset
  exact subset_inter (image_subset_range _ _) (self_subset_thickening (by positivity) _)

/-- The comparison survives any smoothing by deletion that keeps the
original E. The old and enlarged E coincide with Z after reassignment. -/
theorem thickened_equator_stronger {a : ℝ} (ha : 0 < a) (Z : Set (Ambient d))
    (hZ : Z ⊆ equatorialBand F i a) (hE : (F.configuration i a).E ⊆ Z) :
    let p := enlargeErased (F.configuration i a) Z (hZ.trans (equatorialBand_subset_sides F i a))
    p.E = Z ∧ Configuration.Stronger p (F.configuration i (2*a)) := by
  exact ⟨union_eq_right.mpr hE, enlargeErased_stronger (F.configuration_stronger i (by linarith))
    Z _ (hZ.trans (equatorialBand_subset_readouts F i ha.le))⟩

end ExtendibilityPaper.SectionNine

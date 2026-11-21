import ExtendibilityPaper.Geometry.SmoothDiskWitnessDomains
import ExtendibilityPaper.Quantum.AmbientSystem
import Mathlib.Order.Interval.Set.Infinite

/-! # Thicknesses whose support frontier has no spin

The frontier of the open `a`-neighborhood of a compact set `K` lies at
distance exactly `a` from `K`. A locally finite spin system has finitely
many sites in the compact neighborhood of `K` of radius `A`. Their
distances to `K` are the only thicknesses `a ≤ A` at which a site can lie on
the frontier. Every nonempty open window of thicknesses therefore contains a
thickness with no site on the frontier.

For a smooth disk `F` the support of the configuration at thickness `a` is
the open `a`-neighborhood of the image of `F`. The disk is fixed before the
spin system and the thickness is selected afterwards. No tameness of the
disk and no property of a state is used. -/
noncomputable section
open Set Metric

namespace ExtendibilityPaper.SectionNine.ReverseSiteFreeThickness
open ExtendibilityPaper.Geometry
universe u v

section Compact
variable {E : Type u} [MetricSpace E] [ProperSpace E] (H : AmbientSpinSystem.{u,v} E)
  {K : Set E}

omit [ProperSpace E] in
/-- The frontier of the open neighborhood of radius `a` is at distance `a`. -/
theorem infDist_eq_of_mem_frontier_thickening {a : ℝ} (ha : 0 ≤ a) {x : E}
    (hx : x ∈ frontier (thickening a K)) : infDist x K = a := by
  have he : infEDist x K = ENNReal.ofReal a := frontier_thickening_subset K hx
  rw [infDist, he, ENNReal.toReal_ofReal ha]

/-- The thicknesses up to `A` at which a site lies on the frontier of the
open neighborhood of a compact set form a finite set. -/
theorem finite_bad_thicknesses (hK : IsCompact K) (A : ℝ) :
    ∃ B : Finset ℝ, ∀ a, 0 ≤ a → a ≤ A → a ∉ B →
      ∀ s : H.Site, H.position s ∉ frontier (thickening a K) := by
  classical
  have fin := H.finite_on_compact (cthickening A K) hK.cthickening
  refine ⟨fin.toFinset.image fun s => infDist (H.position s) K,?_⟩
  intro a ha haA hgood s hs
  have he : infEDist (H.position s) K = ENNReal.ofReal a := frontier_thickening_subset K hs
  apply hgood
  refine Finset.mem_image.mpr ⟨s,fin.mem_toFinset.mpr ?_,?_⟩
  · exact mem_cthickening_iff.mpr (he.le.trans (ENNReal.ofReal_le_ofReal haA))
  · exact infDist_eq_of_mem_frontier_thickening ha hs

/-- Every nonempty open window of thicknesses contains one at which no site
lies on the frontier of the open neighborhood. -/
theorem exists_site_free_thickening (hK : IsCompact K) {l hi : ℝ} (hl : 0 ≤ l) (hlt : l < hi) :
    ∃ a ∈ Ioo l hi, ∀ s : H.Site, H.position s ∉ frontier (thickening a K) := by
  obtain ⟨B,good⟩ := finite_bad_thicknesses H hK hi
  obtain ⟨a,ha,avoid⟩ := not_subset_iff_exists_mem_notMem.mp
    (show ¬Ioo l hi ⊆ (B : Set ℝ) from fun h => Ioo_infinite hlt (B.finite_toSet.subset h))
  exact ⟨a,ha,good a (hl.trans ha.1.le) ha.2.le avoid⟩

end Compact

section Disk
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
  (H : AmbientSpinSystem.{0,v} (Ambient d))

/-- For a fixed smooth disk, every nonempty open window of thicknesses
contains one at which no site lies on the frontier of the support of the
configuration of the disk. -/
theorem exists_site_free_thickness {l hi : ℝ} (hl : 0 ≤ l) (hlt : l < hi) :
    ∃ a ∈ Ioo l hi, ∀ s : H.Site, H.position s ∉ frontier (F.configuration i a).support := by
  obtain ⟨a,ha,free⟩ := exists_site_free_thickening H F.isCompact_image hl hlt
  refine ⟨a,ha,?_⟩
  rw [F.configuration_support_eq_thickening i (hl.trans_lt ha.1)]
  exact free

/-- The same selection together with any property that holds at every
thickness of the window. -/
theorem exists_site_free_thickness_of_family {l hi : ℝ} (hl : 0 ≤ l) (hlt : l < hi)
    {Φ : ℝ → Prop} (family : ∀ a ∈ Ioo l hi, Φ a) :
    ∃ a ∈ Ioo l hi, (∀ s : H.Site, H.position s ∉ frontier (F.configuration i a).support) ∧
      Φ a := by
  obtain ⟨a,ha,free⟩ := exists_site_free_thickness F i H hl hlt
  exact ⟨a,ha,free,family a ha⟩

variable {F i H}

/-- At a site-free thickness the sites in the closed support are the sites
in the support. -/
theorem position_mem_closure_support_iff {a : ℝ} (ha : 0 < a)
    (free : ∀ s : H.Site, H.position s ∉ frontier (F.configuration i a).support) (s : H.Site) :
    H.position s ∈ closure (F.configuration i a).support ↔
      H.position s ∈ (F.configuration i a).support := by
  have op : IsOpen (F.configuration i a).support := by
    rw [F.configuration_support_eq_thickening i ha]
    exact isOpen_thickening
  refine ⟨fun h => ?_,fun h => subset_closure h⟩
  by_contra out
  exact free s (op.frontier_eq ▸ ⟨h,out⟩)

end Disk
end ExtendibilityPaper.SectionNine.ReverseSiteFreeThickness

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseSiteFreeThickness.finite_bad_thicknesses,
      ``ExtendibilityPaper.SectionNine.ReverseSiteFreeThickness.exists_site_free_thickening,
      ``ExtendibilityPaper.SectionNine.ReverseSiteFreeThickness.exists_site_free_thickness,
      ``ExtendibilityPaper.SectionNine.ReverseSiteFreeThickness.exists_site_free_thickness_of_family,
      ``ExtendibilityPaper.SectionNine.ReverseSiteFreeThickness.position_mem_closure_support_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseSiteFreeThickness.exists_site_free_thickness

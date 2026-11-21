import ExtendibilityPaper.Geometry.SmoothDiskSmoothedReadouts
import ExtendibilityPaper.Quantum.DoubledFiniteSourceRecovery
import ExtendibilityPaper.Quantum.MicroRecipeFinite

/-!
# Finite copy geometry for the actual smoothed disk double

The two copy maps are the literal half-scale smoothed readouts into the
quarter-scale smoothed Double. Every original GBC/GCD label is covered,
G is exactly the unused labels in the original finite window, and the two
full C subsets select disjoint occurrences. Full geometric support containment
ensures that the finite configuration retains every original physical label.
No state or composite smooth-source identification is assumed here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology

namespace ExtendibilityPaper.SmoothedDiskCopyGeometry
open Geometry ImmersedConstraints Geometry.MicroRecipe
universe u
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (F : SmoothDiskEmbedding d) (i : Fin d) (X₀ : Set (Ambient d))
variable [CompactSpace X₀]
variable {a : ℝ} (ha : 0<a)
local notation "hX" => (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace X₀))

/-- Every physical site of the original compact window is retained. -/
abbrev windowSites : Finset H.Site := H.regionSites X₀ (hX).isBounded

/-- The original four regions on the actual sites of the reference window. -/
def configuration : FiniteLocalAxioms.Configuration H.Site :=
  (F.configuration i a).toFinite (windowSites H X₀) H.position

theorem support_subset :
    (configuration H F i X₀ (a:=a)).support ⊆ windowSites H X₀ :=
  Configuration.toFinite_support_subset _ _ _

theorem mem_support (k : H.Site) :
    k ∈ (configuration H F i X₀ (a:=a)).support ↔
      H.position k ∈ X₀ ∧ H.position k ∈ (F.configuration i a).support := by
  simp only [configuration,Configuration.toFinite_support,mem_sites,windowSites,H.mem_regionSites]

/-- Full physical support containment rules out loss of any original support
label in the finite configuration. -/
theorem mem_support_iff (hfull : (F.configuration i a).support ⊆ X₀) (k : H.Site) :
    k ∈ (configuration H F i X₀ (a:=a)).support ↔ H.position k ∈ (F.configuration i a).support := by
  rw [mem_support]
  exact ⟨And.right,fun hk => ⟨hfull hk,hk⟩⟩

/-- G is the whole original unused window, without replacing it by a native
thickening shell or by a larger purification domain. -/
theorem mem_exterior (k : H.Site) :
    k ∈ windowSites H X₀ \ (configuration H F i X₀ (a:=a)).support ↔
      H.position k ∈ X₀ \ (F.configuration i a).support := by
  rw [Finset.mem_sdiff,mem_support]
  simp only [windowSites,H.mem_regionSites,mem_sdiff]
  tauto

theorem C_label (k : H.Site) (hk : k ∈ (configuration H F i X₀ (a:=a)).C) :
    H.position k ∈ (F.configuration i a).C :=
  (mem_sites.mp hk).2

variable (hfull : (F.configuration i a).support ⊆ X₀)

include ha hfull in
/-- Every GBC label belongs to the actual upper-hole readout domain. -/
theorem left_labels (k : H.Site)
    (hk : k ∈ (windowSites H X₀ \ (configuration H F i X₀ (a:=a)).support) ∪
      ((configuration H F i X₀ (a:=a)).B ∪ (configuration H F i X₀ (a:=a)).C)) :
    H.position k ∈ F.smoothedUpperComplement i X₀ (2*a) (by positivity) := by
  apply F.lower_readout_subset_smoothed i X₀ ha hfull
  rcases Finset.mem_union.mp hk with hg | hbc
  · exact Or.inl (Or.inl ((mem_exterior H F i X₀ k).mp hg))
  · rcases Finset.mem_union.mp hbc with hb | hc
    · exact Or.inl (Or.inr (mem_sites.mp hb).2)
    · exact Or.inr (C_label H F i X₀ k hc)

include ha hfull in
/-- Every GCD label belongs to the actual lower-hole readout domain. -/
theorem right_labels (k : H.Site)
    (hk : k ∈ (windowSites H X₀ \ (configuration H F i X₀ (a:=a)).support) ∪
      ((configuration H F i X₀ (a:=a)).C ∪ (configuration H F i X₀ (a:=a)).D)) :
    H.position k ∈ F.smoothedLowerComplement i X₀ (2*a) (by positivity) := by
  apply F.upper_readout_subset_smoothed i X₀ ha hfull
  rcases Finset.mem_union.mp hk with hg | hcd
  · exact Or.inl (Or.inl ((mem_exterior H F i X₀ k).mp hg))
  · rcases Finset.mem_union.mp hcd with hc | hd
    · exact Or.inr (C_label H F i X₀ k hc)
    · exact Or.inl (Or.inr (mem_sites.mp hd).2)

include ha in
theorem exterior_shared (k : H.Site)
    (hk : k ∈ windowSites H X₀ \ (configuration H F i X₀ (a:=a)).support) :
    H.position k ∈ F.smoothedSharedRegion i X₀ a ha :=
  F.surrounding_subset_smoothedSharedRegion i X₀ a ha ((mem_exterior H F i X₀ k).mp hk)

include ha in
theorem C_not_shared (k : H.Site) (hk : k ∈ (configuration H F i X₀ (a:=a)).C) :
    H.position k ∉ F.smoothedSharedRegion i X₀ a ha :=
  fun hs => Set.disjoint_left.mp (F.configuration_C_disjoint_smoothedSharedRegion i X₀ a ha)
    (C_label H F i X₀ k hk) hs

/-- The actual shared subset is relatively open in the native overlap. -/
theorem shared_isOpen :
    IsOpen ((Subtype.val :
      ↥(F.smoothedUpperComplement i X₀ a ha ∩ F.smoothedLowerComplement i X₀ a ha) → Ambient d) ⁻¹'
      F.smoothedSharedRegion i X₀ a ha) := by
  have heq : ((Subtype.val :
      ↥(F.smoothedUpperComplement i X₀ a ha ∩ F.smoothedLowerComplement i X₀ a ha) → Ambient d) ⁻¹'
      F.smoothedSharedRegion i X₀ a ha) =
      (Subtype.val : ↥(F.smoothedUpperComplement i X₀ a ha ∩ F.smoothedLowerComplement i X₀ a ha) → Ambient d) ⁻¹'
        ((F.smoothedUpperComplement i X₀ a ha ∩ F.smoothedLowerComplement i X₀ a ha) \
          F.smoothedSharedRegion i X₀ a ha)ᶜ := by
    ext x
    simp only [mem_preimage,mem_compl_iff,mem_sdiff,x.property,true_and,not_not]
  rw [heq]
  exact (F.isClosed_smoothed_unshared_overlap i X₀ a ha (hX).isClosed).isOpen_compl.preimage
    continuous_subtype_val

local instance upperCompact : CompactSpace (F.smoothedUpperComplement i X₀ a ha) :=
  isCompact_iff_compactSpace.mp (F.isCompact_smoothedUpperComplement i X₀ a ha hX)
local instance lowerCompact : CompactSpace (F.smoothedLowerComplement i X₀ a ha) :=
  isCompact_iff_compactSpace.mp (F.isCompact_smoothedLowerComplement i X₀ a ha hX)
local instance doubleCompact : CompactSpace (F.SmoothedDoubleSource i X₀ a ha) :=
  F.compactSpace_smoothedDoubleSource i X₀ a ha hX

variable (hne : (F.smoothedSharedRegion i X₀ a ha).Nonempty)
local notation "hclosed" => F.isClosed_smoothedSharedRegion i X₀ a ha (IsCompact.isClosed hX)
local notation "hleft" => F.smoothedSharedRegion_subset_upper i X₀ a ha
local notation "hright" => F.smoothedSharedRegion_subset_lower i X₀ a ha
local notation "hopen" => shared_isOpen F i X₀ ha

/-- The literal source associated with the actual compact smoothed Double. -/
def source : Source H (F.SmoothedDoubleSource i X₀ a ha) :=
  DoubledOccurrenceReadout.source H hclosed hne hleft hright hopen

include hfull in
/-- The two copies of the entire unused window select identical factors. -/
theorem shared_exterior_sites :
    DoubledOccurrenceReadout.copySites H hclosed hne hleft hright hopen
      (F.smoothedLeftReadout i X₀ ha)
      (windowSites H X₀ \ (configuration H F i X₀ (a:=a)).support) =
    DoubledOccurrenceReadout.copySites H hclosed hne hleft hright hopen
      (F.smoothedRightReadout i X₀ ha)
      (windowSites H X₀ \ (configuration H F i X₀ (a:=a)).support) := by
  ext k
  constructor
  · intro hk
    obtain ⟨⟨x,hx⟩,hkg⟩ := (DoubledOccurrenceReadout.mem_copySites H hclosed hne hleft hright hopen
      (F.smoothedLeftReadout i X₀ ha) _ k).mp hk
    have he : x.val = H.position k.val.1 :=
      (congrArg (F.smoothedDoublePhysical i X₀ a ha) hx).trans k.property
    have hy := right_labels H F i X₀ ha hfull k.val.1 (Finset.mem_union_left _ hkg)
    have hs := exterior_shared H F i X₀ ha k.val.1 hkg
    have hc : F.smoothedRightReadout i X₀ ha ⟨H.position k.val.1,hy⟩ =
        F.smoothedLeftReadout i X₀ ha x := by
      apply Eq.symm
      apply (DoubledCompactSource.left_eq_right_iff hclosed hne _ _).mpr
      exact ⟨he,he ▸ hs⟩
    exact (DoubledOccurrenceReadout.mem_copySites H hclosed hne hleft hright hopen
      (F.smoothedRightReadout i X₀ ha) _ k).mpr ⟨⟨_,hc.trans hx⟩,hkg⟩
  · intro hk
    obtain ⟨⟨x,hx⟩,hkg⟩ := (DoubledOccurrenceReadout.mem_copySites H hclosed hne hleft hright hopen
      (F.smoothedRightReadout i X₀ ha) _ k).mp hk
    have he : x.val = H.position k.val.1 :=
      (congrArg (F.smoothedDoublePhysical i X₀ a ha) hx).trans k.property
    have hy := left_labels H F i X₀ ha hfull k.val.1 (Finset.mem_union_left _ hkg)
    have hs := exterior_shared H F i X₀ ha k.val.1 hkg
    have hc : F.smoothedLeftReadout i X₀ ha ⟨H.position k.val.1,hy⟩ =
        F.smoothedRightReadout i X₀ ha x := by
      apply (DoubledCompactSource.left_eq_right_iff hclosed hne _ _).mpr
      exact ⟨he.symm,hs⟩
    exact (DoubledOccurrenceReadout.mem_copySites H hclosed hne hleft hright hopen
      (F.smoothedLeftReadout i X₀ ha) _ k).mpr ⟨⟨_,hc.trans hx⟩,hkg⟩

/-- The entire C factors in the two readouts are disjoint, despite sharing
their original physical labels. -/
theorem disjoint_C_sites :
    Disjoint (DoubledOccurrenceReadout.copySites H hclosed hne hleft hright hopen
      (F.smoothedLeftReadout i X₀ ha) (configuration H F i X₀ (a:=a)).C)
      (DoubledOccurrenceReadout.copySites H hclosed hne hleft hright hopen
        (F.smoothedRightReadout i X₀ ha) (configuration H F i X₀ (a:=a)).C) := by
  apply Finset.disjoint_left.mpr
  intro k hl hr
  obtain ⟨⟨x,hx⟩,hkc⟩ := (DoubledOccurrenceReadout.mem_copySites H hclosed hne hleft hright hopen
    (F.smoothedLeftReadout i X₀ ha) _ k).mp hl
  obtain ⟨⟨y,hy⟩,_⟩ := (DoubledOccurrenceReadout.mem_copySites H hclosed hne hleft hright hopen
    (F.smoothedRightReadout i X₀ ha) _ k).mp hr
  have hs := ((DoubledCompactSource.left_eq_right_iff hclosed hne _ _).mp
    (hx.trans hy.symm)).2
  have he : x.val = H.position k.val.1 :=
    (congrArg (F.smoothedDoublePhysical i X₀ a ha) hx).trans k.property
  exact C_not_shared H F i X₀ ha k.val.1 hkc (he ▸ hs)

/-- All finite copy-geometry fields follow from the actual smoothed disk
construction and containment of the unchanged configuration support. -/
def copyGeometry : DoubledFiniteSourceRecovery.Actual.CopyGeometry H hclosed hne hleft hright hopen
    (configuration H F i X₀ (a:=a)) (windowSites H X₀) where
  leftDomain := F.smoothedUpperComplement i X₀ (2*a) (by positivity)
  rightDomain := F.smoothedLowerComplement i X₀ (2*a) (by positivity)
  leftMap := F.smoothedLeftReadout i X₀ ha
  rightMap := F.smoothedRightReadout i X₀ ha
  leftPhysical _ := rfl
  rightPhysical _ := rfl
  left := left_labels H F i X₀ ha hfull
  right := right_labels H F i X₀ ha hfull
  shared := shared_exterior_sites H F i X₀ ha hfull hne
  disjoint_C := disjoint_C_sites H F i X₀ ha hne

end ExtendibilityPaper.SmoothedDiskCopyGeometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SmoothedDiskCopyGeometry.configuration,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.support_subset,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.mem_support_iff,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.mem_exterior,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.left_labels,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.right_labels,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.exterior_shared,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.C_not_shared,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.shared_isOpen,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.source,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.shared_exterior_sites,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.disjoint_C_sites,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.copyGeometry] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

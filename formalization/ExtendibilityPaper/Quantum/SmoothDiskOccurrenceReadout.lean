import ExtendibilityPaper.Geometry.SmoothDiskReadoutEmbeddings
import ExtendibilityPaper.Quantum.DoubledOccurrenceReadout

/-!
# Physical tensor readouts on the actual doubled disk source

The source and both readout embeddings are the explicit geometric construction.
All of the original C region is retained twice, and the surrounding region is
shared. These are tensor-coordinate statements, with no assumed joint state,
smooth witness completion, or recovery channel.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology

namespace ExtendibilityPaper.SmoothDiskOccurrenceReadout
open Geometry ImmersedConstraints FiniteSystem

universe v
variable {d : ℕ} [NeZero d] (H : AmbientSpinSystem.{0,v} (Ambient d))
variable (F : SmoothDiskEmbedding d) (i : Fin d) (X₀ : Set (Ambient d))
variable [CompactSpace X₀]
variable {w b a : ℝ} (hw : 0 < w)
local notation "hX" => (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace X₀))
variable (hG : (F.outerShell X₀ w).Nonempty)

include hw in
/-- Separation of the two actual unshared disk pieces gives the relative
openness required by the finite occurrence construction. -/
theorem shared_isOpen : IsOpen ((Subtype.val :
    ↥(F.upperComplement i X₀ w ∩ F.lowerComplement i X₀ w) → Ambient d) ⁻¹'
    F.outerShell X₀ w) := by
  have heq : ((Subtype.val :
      ↥(F.upperComplement i X₀ w ∩ F.lowerComplement i X₀ w) → Ambient d) ⁻¹'
      F.outerShell X₀ w) =
      (Subtype.val : ↥(F.upperComplement i X₀ w ∩ F.lowerComplement i X₀ w) → Ambient d) ⁻¹'
        ((F.upperComplement i X₀ w ∩ F.lowerComplement i X₀ w) \ F.outerShell X₀ w)ᶜ := by
    ext x
    simp only [mem_preimage,mem_compl_iff,mem_sdiff,x.property,true_and,not_not]
  rw [heq]
  exact (F.isClosed_unshared_overlap i X₀ w hw (IsCompact.isClosed hX)).isOpen_compl.preimage continuous_subtype_val

local instance upperCompact (t : ℝ) : CompactSpace (F.upperComplement i X₀ t) :=
  isCompact_iff_compactSpace.mp (F.isCompact_upperComplement i X₀ t hX)
local instance lowerCompact (t : ℝ) : CompactSpace (F.lowerComplement i X₀ t) :=
  isCompact_iff_compactSpace.mp (F.isCompact_lowerComplement i X₀ t hX)
local instance doubleCompact : CompactSpace (F.DoubleSource i X₀ w) :=
  F.compactSpace_doubleSource i X₀ w hX

/-- The physical map of the literal compact doubled disk source. -/
def source : Source H (F.DoubleSource i X₀ w) :=
  DoubledOccurrenceReadout.source H (F.isClosed_outerShell X₀ w (IsCompact.isClosed hX)) hG
    (F.outerShell_subset_upperComplement i X₀ w)
    (F.outerShell_subset_lowerComplement i X₀ w)
    (shared_isOpen F i X₀ hw)

local notation "s" => source H F i X₀ hw hG
local notation "hclosed" => F.isClosed_outerShell X₀ w (IsCompact.isClosed hX)
local notation "hleft" => F.outerShell_subset_upperComplement i X₀ w
local notation "hright" => F.outerShell_subset_lowerComplement i X₀ w
local notation "hopen" => shared_isOpen F i X₀ hw

/-- The full first physical readout piece is embedded into the native source. -/
def leftEmbedding (hwb : w ≤ b) : SourceEmbedding
    (DoubledOccurrenceReadout.physicalSource H (F.upperComplement i X₀ b)) (s) where
  map := F.leftReadout i X₀ hwb
  injective := F.leftReadout_injective i X₀ hwb
  physical := fun _ => rfl

def rightEmbedding (hwb : w ≤ b) : SourceEmbedding
    (DoubledOccurrenceReadout.physicalSource H (F.lowerComplement i X₀ b)) (s) where
  map := F.rightReadout i X₀ hwb
  injective := F.rightReadout_injective i X₀ hwb
  physical := fun _ => rfl

def leftSites (hwb : w ≤ b) (t : Finset H.Site) : Finset (s).Occurrence :=
  DoubledOccurrenceReadout.copySites H hclosed hG hleft hright hopen (F.leftReadout i X₀ hwb) t

def rightSites (hwb : w ≤ b) (t : Finset H.Site) : Finset (s).Occurrence :=
  DoubledOccurrenceReadout.copySites H hclosed hG hleft hright hopen (F.rightReadout i X₀ hwb) t

/-- Literal restriction to the first readout, expressed in physical spin labels. -/
def leftReadout (hwb : w ≤ b) (t : Finset H.Site)
    (ht : ∀ k∈t, H.position k ∈ F.upperComplement i X₀ b) :
    QChannel (s).FullBasis (Basis H.siteBasis t) :=
  DoubledOccurrenceReadout.copyReadout H hclosed hG hleft hright hopen
    (F.leftReadout i X₀ hwb) (fun _ => rfl) t ht

def rightReadout (hwb : w ≤ b) (t : Finset H.Site)
    (ht : ∀ k∈t, H.position k ∈ F.lowerComplement i X₀ b) :
    QChannel (s).FullBasis (Basis H.siteBasis t) :=
  DoubledOccurrenceReadout.copyReadout H hclosed hG hleft hright hopen
    (F.rightReadout i X₀ hwb) (fun _ => rfl) t ht

/-- Every subregion partial trace is the actual physical partial trace. -/
theorem leftReadout_restrict_ancilla (hwb : w ≤ b) {t u : Finset H.Site}
    (htu : t⊆u) (ht : ∀ k∈t, H.position k ∈ F.upperComplement i X₀ b)
    (hu : ∀ k∈u, H.position k ∈ F.upperComplement i X₀ b)
    (D : Type*) [Fintype D] [DecidableEq D] (ρ : QState (D × (s).FullBasis)) :
    ((FiniteSystem.restriction (H:=H.siteBasis) htu).ancilla D).mapState
      (((leftReadout H F i X₀ hw hG hwb u hu).ancilla D).mapState ρ) =
      ((leftReadout H F i X₀ hw hG hwb t ht).ancilla D).mapState ρ := by
  apply QState.ext
  exact DoubledOccurrenceReadout.copyReadout_restrict_ancilla H hclosed hG hleft hright hopen
    (F.leftReadout i X₀ hwb) (fun _ => rfl) htu ht hu D ρ.val

theorem rightReadout_restrict_ancilla (hwb : w ≤ b) {t u : Finset H.Site}
    (htu : t⊆u) (ht : ∀ k∈t, H.position k ∈ F.lowerComplement i X₀ b)
    (hu : ∀ k∈u, H.position k ∈ F.lowerComplement i X₀ b)
    (D : Type*) [Fintype D] [DecidableEq D] (ρ : QState (D × (s).FullBasis)) :
    ((FiniteSystem.restriction (H:=H.siteBasis) htu).ancilla D).mapState
      (((rightReadout H F i X₀ hw hG hwb u hu).ancilla D).mapState ρ) =
      ((rightReadout H F i X₀ hw hG hwb t ht).ancilla D).mapState ρ := by
  apply QState.ext
  exact DoubledOccurrenceReadout.copyReadout_restrict_ancilla H hclosed hG hleft hright hopen
    (F.rightReadout i X₀ hwb) (fun _ => rfl) htu ht hu D ρ.val

/-- Full C coverage: each C spin has a literal occurrence in each readout,
and the two occurrences are different despite their identical physical label. -/
theorem exists_distinct_C_occurrences (hwb : w ≤ b) (hba : b ≤ a)
    (hfull : (F.configuration i a).support ⊆ X₀)
    (k : H.Site) (hk : H.position k ∈ (F.configuration i a).C) :
    ∃ l r : (s).Occurrence,
      l.val.1 = k ∧ r.val.1 = k ∧
      l.val.2 ∈ range (F.leftReadout i X₀ hwb) ∧
      r.val.2 ∈ range (F.rightReadout i X₀ hwb) ∧ l ≠ r := by
  obtain ⟨u,v,hu,hv,hne⟩ := F.exists_distinct_readout_copies_of_mem_C i X₀ hwb hba hw
    (IsCompact.isClosed hX) hG hfull hk
  refine ⟨⟨(k,F.leftReadout i X₀ hwb u),hu⟩,
    ⟨(k,F.rightReadout i X₀ hwb v),hv⟩,rfl,rfl,⟨u,rfl⟩,⟨v,rfl⟩,?_⟩
  intro he
  exact hne (congrArg (fun z : (s).Occurrence => z.val.2) he)

/-- The surrounding physical spins select one and the same source factor. -/
theorem exists_shared_surrounding_occurrence (hwb : w ≤ b) (hba : b ≤ a) (ha : 0 < a)
    (hfull : (F.configuration i a).support ⊆ X₀)
    (k : H.Site) (hk : H.position k ∈ X₀ \ (F.configuration i a).support) :
    ∃ l : (s).Occurrence, l.val.1 = k ∧
      l.val.2 ∈ range (F.leftReadout i X₀ hwb) ∧
      l.val.2 ∈ range (F.rightReadout i X₀ hwb) := by
  obtain ⟨u,v,hu,hv,he⟩ := F.exists_shared_readout_of_mem_surrounding i X₀ hwb hba ha
    (IsCompact.isClosed hX) hG hfull hk
  refine ⟨⟨(k,F.leftReadout i X₀ hwb u),hu⟩,rfl,⟨u,rfl⟩,⟨v,he.symm⟩⟩

/-- All finite C factors in the two actual readouts are disjoint. -/
theorem disjoint_C_sites (hwb : w ≤ b) (t : Finset H.Site)
    (ht : ∀ k∈t, H.position k ∈ (F.configuration i a).C) :
    Disjoint (leftSites H F i X₀ hw hG hwb t) (rightSites H F i X₀ hw hG hwb t) := by
  apply Finset.disjoint_left.mpr
  intro k hl hr
  obtain ⟨⟨x,hx⟩,hkt⟩ := (DoubledOccurrenceReadout.mem_copySites H hclosed hG hleft hright hopen
    (F.leftReadout i X₀ hwb) t k).mp hl
  obtain ⟨⟨y,hy⟩,_⟩ := (DoubledOccurrenceReadout.mem_copySites H hclosed hG hleft hright hopen
    (F.rightReadout i X₀ hwb) t k).mp hr
  have hxG := ((F.leftReadout_eq_rightReadout_iff i X₀ hwb (IsCompact.isClosed hX) hG x y).mp
    (hx.trans hy.symm)).2
  have he : x.val = H.position k.val.1 :=
    (congrArg (F.doublePhysical i X₀ w) hx).trans k.property
  have hxC : x.val ∈ (F.configuration i a).C := he ▸ ht _ hkt
  exact hxG.2 (self_subset_thickening hw _ (interior_subset hxC.1))

/-- On the original surrounding region both readouts select identical finite
source-factor subsets, not just physically coincident labels. -/
theorem surrounding_sites_eq (hwb : w ≤ b) (hba : b ≤ a) (ha : 0 < a)
    (hfull : (F.configuration i a).support ⊆ X₀) (t : Finset H.Site)
    (ht : ∀ k∈t, H.position k ∈ X₀ \ (F.configuration i a).support) :
    leftSites H F i X₀ hw hG hwb t = rightSites H F i X₀ hw hG hwb t := by
  ext k
  constructor
  · intro hk
    obtain ⟨⟨x,hx⟩,hkt⟩ := (DoubledOccurrenceReadout.mem_copySites H hclosed hG hleft hright hopen
      (F.leftReadout i X₀ hwb) t k).mp hk
    have he : x.val = H.position k.val.1 :=
      (congrArg (F.doublePhysical i X₀ w) hx).trans k.property
    have hxS : x.val ∈ X₀ \ (F.configuration i a).support := he ▸ ht _ hkt
    obtain ⟨u,v,hu,hv,huv⟩ := F.exists_shared_readout_of_mem_surrounding i X₀ hwb hba ha
      (IsCompact.isClosed hX) hG hfull hxS
    have hux : u = x := Subtype.ext hu
    exact (DoubledOccurrenceReadout.mem_copySites H hclosed hG hleft hright hopen
      (F.rightReadout i X₀ hwb) t k).mpr
      ⟨⟨v,huv.symm.trans ((congrArg (F.leftReadout i X₀ hwb) hux).trans hx)⟩,hkt⟩
  · intro hk
    obtain ⟨⟨x,hx⟩,hkt⟩ := (DoubledOccurrenceReadout.mem_copySites H hclosed hG hleft hright hopen
      (F.rightReadout i X₀ hwb) t k).mp hk
    have he : x.val = H.position k.val.1 :=
      (congrArg (F.doublePhysical i X₀ w) hx).trans k.property
    have hxS : x.val ∈ X₀ \ (F.configuration i a).support := he ▸ ht _ hkt
    obtain ⟨u,v,hu,hv,huv⟩ := F.exists_shared_readout_of_mem_surrounding i X₀ hwb hba ha
      (IsCompact.isClosed hX) hG hfull hxS
    have hvx : v = x := Subtype.ext hv
    exact (DoubledOccurrenceReadout.mem_copySites H hclosed hG hleft hright hopen
      (F.leftReadout i X₀ hwb) t k).mpr
      ⟨⟨u,huv.trans ((congrArg (F.rightReadout i X₀ hwb) hvx).trans hx)⟩,hkt⟩

end ExtendibilityPaper.SmoothDiskOccurrenceReadout

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.shared_isOpen,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.source,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.leftEmbedding,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.rightEmbedding,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.leftReadout,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.rightReadout,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.leftReadout_restrict_ancilla,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.rightReadout_restrict_ancilla,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.exists_distinct_C_occurrences,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.exists_shared_surrounding_occurrence,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.disjoint_C_sites,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.surrounding_sites_eq] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

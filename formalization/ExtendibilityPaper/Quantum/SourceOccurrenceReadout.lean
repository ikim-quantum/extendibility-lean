import ExtendibilityPaper.Quantum.ImmersedSourceEmbedding
import ExtendibilityPaper.Quantum.OccurrenceReadout

/-! # Physical copy readouts in an arbitrary compact immersed source

Each copy is an actual section of the physical map on its own domain. No
identification with a native doubled model, including at unused seams, is needed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace ExtendibilityPaper.SourceOccurrenceReadout
open ImmersedConstraints FiniteSystem
universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable (H : AmbientSpinSystem.{u,v} E)
variable {P : Type w} [TopologicalSpace P] [CompactSpace P] (s : Source H P)

/-- Actual source factors selected by a physical label set on one copy. -/
def copySites {V : Set E} (j : V → P) (t : Finset H.Site) : Finset (s).Occurrence :=
  ((s).regionSites (range j)).filter (fun i => i.val.1 ∈ t)

omit [ProperSpace E] in
@[simp] theorem mem_copySites {V : Set E} (j : V → P) (t : Finset H.Site)
    (i : (s).Occurrence) : i ∈ copySites H s j t ↔
      i.val.2 ∈ range j ∧ i.val.1 ∈ t := by
  simp [copySites]

variable {V : Set E} (j : V → P)
variable (hj : ∀ x, s.map (j x) = x.val)
variable (t : Finset H.Site) (ht : ∀ i∈t, H.position i ∈ V)

/-- Every selected physical label has its unique occurrence on this copy. -/
def copyOccurrenceEquiv : copySites H s j t ≃ t where
  toFun i := ⟨i.val.val.1,((mem_copySites H s j t i.val).mp i.property).2⟩
  invFun i := ⟨⟨(i.val,j ⟨H.position i.val,ht i.val i.property⟩),hj _⟩,
    (mem_copySites H s j t _).mpr ⟨⟨_,rfl⟩,i.property⟩⟩
  left_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change j ⟨H.position i.val.val.1,ht _
      ((mem_copySites H s j t i.val).mp i.property).2⟩ = i.val.val.2
    obtain ⟨x,hx⟩ := ((mem_copySites H s j t i.val).mp i.property).1
    have he : x.val = H.position i.val.val.1 := (hj x).symm.trans
      ((congrArg (s.map) hx).trans i.val.property)
    exact (congrArg j (Subtype.ext he.symm)).trans hx
  right_inv i := by apply Subtype.ext; rfl

omit [ProperSpace E] in
@[simp] theorem copyOccurrenceEquiv_label
    (i : copySites H s j t) :
    (copyOccurrenceEquiv H s j hj t ht i).val = i.val.val.1 := rfl

omit [ProperSpace E] in
@[simp] theorem copyOccurrenceEquiv_symm_label (i : t) :
    ((copyOccurrenceEquiv H s j hj t ht).symm i).val.val.1 = i.val := rfl

/-- Relabeling fixes each physical spin basis and retains the chosen source copy. -/
def copyBasisEquiv : Basis (s).localBasis (copySites H s j t) ≃
    Basis H.siteBasis t :=
  relabelBasis (copyOccurrenceEquiv H s j hj t ht) (fun _ => Equiv.refl _)

def copyToPhysical : QChannel
    (Basis (s).localBasis (copySites H s j t)) (Basis H.siteBasis t) :=
  QChannel.reindex (copyBasisEquiv H s j hj t ht)

/-- Literal partial trace from the full doubled system, followed by the
label-preserving coordinates of the specified embedded half. -/
def copyReadout : QChannel (s).FullBasis (Basis H.siteBasis t) :=
  (copyToPhysical H s j hj t ht).comp
    (FiniteSystem.restriction (H := (s).localBasis)
      (show copySites H s j t ⊆ (s).allSites from
      fun i _ => (s).mem_allSites i))

omit [ProperSpace E] in
theorem copySites_mono {t u : Finset H.Site} (htu : t⊆u) :
    copySites H s j t ⊆ copySites H s j u := by
  intro i hi
  obtain ⟨hi,hit⟩ := (mem_copySites H s j t i).mp hi
  exact (mem_copySites H s j u i).mpr ⟨hi,htu hit⟩

omit [ProperSpace E] in
@[simp] theorem copySites_union (t u : Finset H.Site) :
    copySites H s j (t ∪ u) =
      copySites H s j t ∪ copySites H s j u := by
  ext i
  simp only [mem_copySites,Finset.mem_union]
  tauto

omit [ProperSpace E] in
theorem copySites_disjoint {t u : Finset H.Site} (htu : Disjoint t u) :
    Disjoint (copySites H s j t)
      (copySites H s j u) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp htu
    ((mem_copySites H s j t i).mp hi).2
    ((mem_copySites H s j u i).mp hj).2

include hj in
/-- The finite tensor subset is precisely the chosen copy of the physical region. -/
theorem copySites_regionSites (T : Set E) (hT : Bornology.IsBounded T) :
    copySites H s j (H.regionSites T hT) =
      (s).regionSites (j '' ((Subtype.val : V → E) ⁻¹' T)) := by
  ext i
  rw [mem_copySites,(s).mem_regionSites,H.mem_regionSites]
  constructor
  · rintro ⟨⟨x,hx⟩,hi⟩
    refine ⟨x,?_,hx⟩
    change x.val ∈ T
    have he : x.val = H.position i.val.1 := (hj x).symm.trans
      ((congrArg (s.map) hx).trans i.property)
    rwa [he]
  · rintro ⟨x,hx,he⟩
    refine ⟨⟨x,he⟩,?_⟩
    have hpos : H.position i.val.1 = x.val :=
      i.property.symm.trans ((congrArg (s.map) he).symm.trans (hj x))
    exact hpos ▸ hx

omit [ProperSpace E] in
private theorem copy_mem_small_iff {t u : Finset H.Site}
    (hu : ∀ i∈u, H.position i ∈ V)
    (i : copySites H s j u) :
    i.val ∈ copySites H s j t ↔
      (copyOccurrenceEquiv H s j hj u hu i).val ∈ t := by
  rw [mem_copySites]
  exact and_iff_right ((mem_copySites H s j u i.val).mp i.property).1

omit [ProperSpace E] in
private theorem copyBasisEquiv_subset {t u : Finset H.Site} (htu : t⊆u)
    (ht : ∀ i∈t, H.position i ∈ V) (hu : ∀ i∈u, H.position i ∈ V) :
    subsetBasisEquiv (copyOccurrenceEquiv H s j hj u hu)
      (fun _ => Equiv.refl _) (copySites_mono H s j htu) htu
      (copy_mem_small_iff H s j hj hu) =
      copyBasisEquiv H s j hj t ht := by
  apply Equiv.ext
  intro ψ
  funext i
  rfl

omit [ProperSpace E] in
/-- Reading a subregion on an embedded half is exactly the physical partial
trace of the larger half readout, on every operator. -/
theorem copyReadout_restrict {t u : Finset H.Site} (htu : t⊆u)
    (ht : ∀ i∈t, H.position i ∈ V) (hu : ∀ i∈u, H.position i ∈ V)
    (X : Operator (s).FullBasis) :
    (FiniteSystem.restriction (H:=H.siteBasis) htu).toLinearMap
      ((copyReadout H s j hj u hu).toLinearMap X) =
      (copyReadout H s j hj t ht).toLinearMap X := by
  have hh := restriction_relabel
    (copyOccurrenceEquiv H s j hj u hu) (fun _ => Equiv.refl _)
    (copySites_mono H s j htu) htu
    (copy_mem_small_iff H s j hj hu)
    ((FiniteSystem.restriction (H := (s).localBasis)
      (show copySites H s j u ⊆ (s).allSites from fun i _ => (s).mem_allSites i)).toLinearMap X)
  rw [copyBasisEquiv_subset H s j hj htu ht hu] at hh
  rw [FiniteSystem.restriction_comp] at hh
  exact hh

omit [ProperSpace E] in
/-- The same literal partial trace retains every external correlation. -/
theorem copyReadout_restrict_ancilla {t u : Finset H.Site} (htu : t⊆u)
    (ht : ∀ i∈t, H.position i ∈ V) (hu : ∀ i∈u, H.position i ∈ V)
    (D : Type*) [Fintype D] [DecidableEq D] (X : Operator (D × (s).FullBasis)) :
    ((FiniteSystem.restriction (H:=H.siteBasis) htu).ancilla D).toLinearMap
      (((copyReadout H s j hj u hu).ancilla D).toLinearMap X) =
      ((copyReadout H s j hj t ht).ancilla D).toLinearMap X := by
  ext ⟨i,x⟩ ⟨k,y⟩
  exact congrFun (congrFun (copyReadout_restrict H s j hj htu ht hu
    (Matrix.bipartiteBlock X i k)) x) y


end ExtendibilityPaper.SourceOccurrenceReadout

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SourceOccurrenceReadout.mem_copySites,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copyOccurrenceEquiv_label,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copyOccurrenceEquiv_symm_label,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copySites_mono,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copySites_union,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copySites_disjoint,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copySites_regionSites,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copyReadout_restrict,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copyReadout_restrict_ancilla] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

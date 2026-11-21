import ExtendibilityPaper.Geometry.DoubledSourceLocal
import ExtendibilityPaper.Quantum.ImmersedSourceEmbedding
import ExtendibilityPaper.Quantum.OccurrenceReadout

/-!
# Literal tensor readouts on the compact doubled source

The two compact physical pieces are placed at opposite distances from the
closed shared region. Each half is read through its own source occurrences.
Thus the shared region has one tensor factor per physical site, while the
two copies of a region disjoint from it remain distinct factors. Nothing
here constructs or assumes a joint quantum state with prescribed marginals.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Topology

namespace ExtendibilityPaper.DoubledOccurrenceReadout
open ImmersedConstraints FiniteSystem

universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable (H : AmbientSpinSystem.{u,v} E) {A B G : Set E}
variable [CompactSpace A] [CompactSpace B]
variable (hG : IsClosed G) (hne : G.Nonempty) (hGA : G⊆A) (hGB : G⊆B)
variable (hrel : IsOpen ((Subtype.val : ↥(A ∩ B) → E) ⁻¹' G))

local instance doubledCompact : CompactSpace (Geometry.DoubledCompactSource.Source A B G) := Geometry.DoubledCompactSource.compactSpace_source
  (isCompact_iff_compactSpace.mpr inferInstance) (isCompact_iff_compactSpace.mpr inferInstance)

/-- The actual physical projection, with local injectivity supplied by the
proved separation of the shared and unshared overlap. -/
def source : ImmersedConstraints.Source H (Geometry.DoubledCompactSource.Source A B G) where
  map := Geometry.DoubledCompactSource.physical A B G
  continuous_map := Geometry.DoubledCompactSource.continuous_physical A B G
  locally_injective := Geometry.DoubledCompactSource.physical_isLocallyInjective hG hne hGA hGB hrel

/-- An embedded physical piece as a source in its own right. -/
def physicalSource (V : Set E) : ImmersedConstraints.Source H V where
  map := Subtype.val
  continuous_map := continuous_subtype_val
  locally_injective := fun x => ⟨univ,isOpen_univ,mem_univ x,Subtype.val_injective.injOn⟩

def leftEmbedding : SourceEmbedding (physicalSource H A) (source H hG hne hGA hGB hrel) where
  map := Geometry.DoubledCompactSource.left A B G
  injective := Geometry.DoubledCompactSource.left_injective A B G
  physical := fun _ => rfl

def rightEmbedding : SourceEmbedding (physicalSource H B) (source H hG hne hGA hGB hrel) where
  map := Geometry.DoubledCompactSource.right A B G
  injective := Geometry.DoubledCompactSource.right_injective A B G
  physical := fun _ => rfl

local notation "s" => source H hG hne hGA hGB hrel

/-- Actual source factors selected by a physical label set on one copy. -/
def copySites {V : Set E} (j : V → Geometry.DoubledCompactSource.Source A B G) (t : Finset H.Site) : Finset (s).Occurrence :=
  ((s).regionSites (range j)).filter (fun i => i.val.1 ∈ t)

omit [ProperSpace E] in
@[simp] theorem mem_copySites {V : Set E} (j : V → Geometry.DoubledCompactSource.Source A B G) (t : Finset H.Site)
    (i : (s).Occurrence) : i ∈ copySites H hG hne hGA hGB hrel j t ↔
      i.val.2 ∈ range j ∧ i.val.1 ∈ t := by
  simp [copySites]

variable {V : Set E} (j : V → Geometry.DoubledCompactSource.Source A B G)
variable (hj : ∀ x, Geometry.DoubledCompactSource.physical A B G (j x) = x.val)
variable (t : Finset H.Site) (ht : ∀ i∈t, H.position i ∈ V)

/-- Every selected physical label has its unique occurrence on this copy. -/
def copyOccurrenceEquiv : copySites H hG hne hGA hGB hrel j t ≃ t where
  toFun i := ⟨i.val.val.1,((mem_copySites H hG hne hGA hGB hrel j t i.val).mp i.property).2⟩
  invFun i := ⟨⟨(i.val,j ⟨H.position i.val,ht i.val i.property⟩),hj _⟩,
    (mem_copySites H hG hne hGA hGB hrel j t _).mpr ⟨⟨_,rfl⟩,i.property⟩⟩
  left_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change j ⟨H.position i.val.val.1,ht _
      ((mem_copySites H hG hne hGA hGB hrel j t i.val).mp i.property).2⟩ = i.val.val.2
    obtain ⟨x,hx⟩ := ((mem_copySites H hG hne hGA hGB hrel j t i.val).mp i.property).1
    have he : x.val = H.position i.val.val.1 := (hj x).symm.trans
      ((congrArg (Geometry.DoubledCompactSource.physical A B G) hx).trans i.val.property)
    exact (congrArg j (Subtype.ext he.symm)).trans hx
  right_inv i := by apply Subtype.ext; rfl

omit [ProperSpace E] in
@[simp] theorem copyOccurrenceEquiv_label
    (i : copySites H hG hne hGA hGB hrel j t) :
    (copyOccurrenceEquiv H hG hne hGA hGB hrel j hj t ht i).val = i.val.val.1 := rfl

omit [ProperSpace E] in
@[simp] theorem copyOccurrenceEquiv_symm_label (i : t) :
    ((copyOccurrenceEquiv H hG hne hGA hGB hrel j hj t ht).symm i).val.val.1 = i.val := rfl

/-- Relabeling fixes each physical spin basis and retains the chosen source copy. -/
def copyBasisEquiv : Basis (s).localBasis (copySites H hG hne hGA hGB hrel j t) ≃
    Basis H.siteBasis t :=
  relabelBasis (copyOccurrenceEquiv H hG hne hGA hGB hrel j hj t ht) (fun _ => Equiv.refl _)

def copyToPhysical : QChannel
    (Basis (s).localBasis (copySites H hG hne hGA hGB hrel j t)) (Basis H.siteBasis t) :=
  QChannel.reindex (copyBasisEquiv H hG hne hGA hGB hrel j hj t ht)

/-- Literal partial trace from the full doubled system, followed by the
label-preserving coordinates of the specified embedded half. -/
def copyReadout : QChannel (s).FullBasis (Basis H.siteBasis t) :=
  (copyToPhysical H hG hne hGA hGB hrel j hj t ht).comp
    (FiniteSystem.restriction (H := (s).localBasis)
      (show copySites H hG hne hGA hGB hrel j t ⊆ (s).allSites from
      fun i _ => (s).mem_allSites i))

omit [ProperSpace E] in
theorem copySites_mono {t u : Finset H.Site} (htu : t⊆u) :
    copySites H hG hne hGA hGB hrel j t ⊆ copySites H hG hne hGA hGB hrel j u := by
  intro i hi
  obtain ⟨hi,hit⟩ := (mem_copySites H hG hne hGA hGB hrel j t i).mp hi
  exact (mem_copySites H hG hne hGA hGB hrel j u i).mpr ⟨hi,htu hit⟩

omit [ProperSpace E] in
@[simp] theorem copySites_union (t u : Finset H.Site) :
    copySites H hG hne hGA hGB hrel j (t ∪ u) =
      copySites H hG hne hGA hGB hrel j t ∪ copySites H hG hne hGA hGB hrel j u := by
  ext i
  simp only [mem_copySites,Finset.mem_union]
  tauto

omit [ProperSpace E] in
theorem copySites_disjoint {t u : Finset H.Site} (htu : Disjoint t u) :
    Disjoint (copySites H hG hne hGA hGB hrel j t)
      (copySites H hG hne hGA hGB hrel j u) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp htu
    ((mem_copySites H hG hne hGA hGB hrel j t i).mp hi).2
    ((mem_copySites H hG hne hGA hGB hrel j u i).mp hj).2

include hj in
/-- The finite tensor subset is precisely the chosen copy of the physical region. -/
theorem copySites_regionSites (T : Set E) (hT : Bornology.IsBounded T) :
    copySites H hG hne hGA hGB hrel j (H.regionSites T hT) =
      (s).regionSites (j '' ((Subtype.val : V → E) ⁻¹' T)) := by
  ext i
  rw [mem_copySites,(s).mem_regionSites,H.mem_regionSites]
  constructor
  · rintro ⟨⟨x,hx⟩,hi⟩
    refine ⟨x,?_,hx⟩
    change x.val ∈ T
    have he : x.val = H.position i.val.1 := (hj x).symm.trans
      ((congrArg (Geometry.DoubledCompactSource.physical A B G) hx).trans i.property)
    rwa [he]
  · rintro ⟨x,hx,he⟩
    refine ⟨⟨x,he⟩,?_⟩
    have hpos : H.position i.val.1 = x.val :=
      i.property.symm.trans ((congrArg (Geometry.DoubledCompactSource.physical A B G) he).symm.trans (hj x))
    exact hpos ▸ hx

omit [ProperSpace E] in
private theorem copy_mem_small_iff {t u : Finset H.Site}
    (hu : ∀ i∈u, H.position i ∈ V)
    (i : copySites H hG hne hGA hGB hrel j u) :
    i.val ∈ copySites H hG hne hGA hGB hrel j t ↔
      (copyOccurrenceEquiv H hG hne hGA hGB hrel j hj u hu i).val ∈ t := by
  rw [mem_copySites]
  exact and_iff_right ((mem_copySites H hG hne hGA hGB hrel j u i.val).mp i.property).1

omit [ProperSpace E] in
private theorem copyBasisEquiv_subset {t u : Finset H.Site} (htu : t⊆u)
    (ht : ∀ i∈t, H.position i ∈ V) (hu : ∀ i∈u, H.position i ∈ V) :
    subsetBasisEquiv (copyOccurrenceEquiv H hG hne hGA hGB hrel j hj u hu)
      (fun _ => Equiv.refl _) (copySites_mono H hG hne hGA hGB hrel j htu) htu
      (copy_mem_small_iff H hG hne hGA hGB hrel j hj hu) =
      copyBasisEquiv H hG hne hGA hGB hrel j hj t ht := by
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
      ((copyReadout H hG hne hGA hGB hrel j hj u hu).toLinearMap X) =
      (copyReadout H hG hne hGA hGB hrel j hj t ht).toLinearMap X := by
  have hh := restriction_relabel
    (copyOccurrenceEquiv H hG hne hGA hGB hrel j hj u hu) (fun _ => Equiv.refl _)
    (copySites_mono H hG hne hGA hGB hrel j htu) htu
    (copy_mem_small_iff H hG hne hGA hGB hrel j hj hu)
    ((FiniteSystem.restriction (H := (s).localBasis)
      (show copySites H hG hne hGA hGB hrel j u ⊆ (s).allSites from fun i _ => (s).mem_allSites i)).toLinearMap X)
  rw [copyBasisEquiv_subset H hG hne hGA hGB hrel j hj htu ht hu] at hh
  rw [FiniteSystem.restriction_comp] at hh
  exact hh

omit [ProperSpace E] in
/-- The same literal partial trace retains every external correlation. -/
theorem copyReadout_restrict_ancilla {t u : Finset H.Site} (htu : t⊆u)
    (ht : ∀ i∈t, H.position i ∈ V) (hu : ∀ i∈u, H.position i ∈ V)
    (D : Type*) [Fintype D] [DecidableEq D] (X : Operator (D × (s).FullBasis)) :
    ((FiniteSystem.restriction (H:=H.siteBasis) htu).ancilla D).toLinearMap
      (((copyReadout H hG hne hGA hGB hrel j hj u hu).ancilla D).toLinearMap X) =
      ((copyReadout H hG hne hGA hGB hrel j hj t ht).ancilla D).toLinearMap X := by
  ext ⟨i,x⟩ ⟨k,y⟩
  exact congrFun (congrFun (copyReadout_restrict H hG hne hGA hGB hrel j hj htu ht hu
    (Matrix.bipartiteBlock X i k)) x) y

def leftSites (t : Finset H.Site) : Finset (s).Occurrence :=
  copySites H hG hne hGA hGB hrel (Geometry.DoubledCompactSource.left A B G) t

def rightSites (t : Finset H.Site) : Finset (s).Occurrence :=
  copySites H hG hne hGA hGB hrel (Geometry.DoubledCompactSource.right A B G) t

def leftReadout (t : Finset H.Site) (ht : ∀ i∈t, H.position i∈A) :
    QChannel (s).FullBasis (Basis H.siteBasis t) :=
  copyReadout H hG hne hGA hGB hrel (Geometry.DoubledCompactSource.left A B G)
    (fun _ => rfl) t ht

def rightReadout (t : Finset H.Site) (ht : ∀ i∈t, H.position i∈B) :
    QChannel (s).FullBasis (Basis H.siteBasis t) :=
  copyReadout H hG hne hGA hGB hrel (Geometry.DoubledCompactSource.right A B G)
    (fun _ => rfl) t ht

omit [ProperSpace E] in
/-- Over the shared region the two copies select identical source occurrences. -/
theorem leftSites_eq_rightSites (t : Finset H.Site) (ht : ∀ i∈t, H.position i∈G) :
    leftSites H hG hne hGA hGB hrel t = rightSites H hG hne hGA hGB hrel t := by
  ext i
  simp only [leftSites,rightSites,mem_copySites]
  constructor
  · rintro ⟨⟨x,hx⟩,hi⟩
    have hxG : x.val∈G := by
      have he : x.val = H.position i.val.1 :=
        (congrArg (Geometry.DoubledCompactSource.physical A B G) hx).trans i.property
      exact he ▸ ht _ hi
    exact ⟨⟨⟨x.val,hGB hxG⟩,((Geometry.DoubledCompactSource.left_eq_right_iff hG hne x
      ⟨x.val,hGB hxG⟩).mpr ⟨rfl,hxG⟩).symm.trans hx⟩,hi⟩
  · rintro ⟨⟨x,hx⟩,hi⟩
    have hxG : x.val∈G := by
      have he : x.val = H.position i.val.1 :=
        (congrArg (Geometry.DoubledCompactSource.physical A B G) hx).trans i.property
      exact he ▸ ht _ hi
    exact ⟨⟨⟨x.val,hGA hxG⟩,((Geometry.DoubledCompactSource.left_eq_right_iff hG hne
      ⟨x.val,hGA hxG⟩ x).mpr ⟨rfl,hxG⟩).trans hx⟩,hi⟩

omit [ProperSpace E] in
/-- The two copies of any physical region outside the shared part remain
disjoint tensor factors, regardless of physical overlap of the halves. -/
theorem disjoint_copySites (t u : Finset H.Site)
    (ht : ∀ i∈t, H.position i∉G) :
    Disjoint (leftSites H hG hne hGA hGB hrel t) (rightSites H hG hne hGA hGB hrel u) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨⟨x,hx⟩,hit⟩ := (mem_copySites H hG hne hGA hGB hrel
    (Geometry.DoubledCompactSource.left A B G) t i).mp hi
  obtain ⟨⟨y,hy⟩,_⟩ := (mem_copySites H hG hne hGA hGB hrel
    (Geometry.DoubledCompactSource.right A B G) u i).mp hj
  have hxG := ((Geometry.DoubledCompactSource.left_eq_right_iff hG hne x y).mp
    (hx.trans hy.symm)).2
  have he : x.val = H.position i.val.1 :=
    (congrArg (Geometry.DoubledCompactSource.physical A B G) hx).trans i.property
  exact ht _ hit (he ▸ hxG)

/-- The actual left tensor factor over one physical spin. -/
def leftOccurrence (i : H.Site) (hi : H.position i∈A) : (s).Occurrence :=
  ⟨(i,Geometry.DoubledCompactSource.left A B G ⟨H.position i,hi⟩),rfl⟩

/-- The actual right tensor factor over the same physical spin. -/
def rightOccurrence (i : H.Site) (hi : H.position i∈B) : (s).Occurrence :=
  ⟨(i,Geometry.DoubledCompactSource.right A B G ⟨H.position i,hi⟩),rfl⟩

omit [ProperSpace E] [CompactSpace A] [CompactSpace B] in
theorem leftOccurrence_eq_rightOccurrence_iff (i : H.Site)
    (hiA : H.position i∈A) (hiB : H.position i∈B) :
    leftOccurrence H hG hne hGA hGB hrel i hiA =
      rightOccurrence H hG hne hGA hGB hrel i hiB ↔ H.position i∈G := by
  constructor
  · intro he
    exact ((Geometry.DoubledCompactSource.left_eq_right_iff hG hne
      ⟨H.position i,hiA⟩ ⟨H.position i,hiB⟩).mp
        (congrArg (fun x : (s).Occurrence => x.val.2) he)).2
  · intro hiG
    apply Subtype.ext
    exact Prod.ext rfl ((Geometry.DoubledCompactSource.left_eq_right_iff hG hne
      ⟨H.position i,hiA⟩ ⟨H.position i,hiB⟩).mpr ⟨rfl,hiG⟩)

/-- A physical region is read on the literal left embedded copy. -/
def leftRegionReadout (T : Set E) (hT : Bornology.IsBounded T) (hTA : T⊆A) :
    QChannel (s).FullBasis (H.RegionBasis T hT) :=
  leftReadout H hG hne hGA hGB hrel (H.regionSites T hT)
    (fun i hi => hTA ((H.mem_regionSites T hT i).mp hi))

/-- The right copy has its own restriction channel to the same physical labels. -/
def rightRegionReadout (T : Set E) (hT : Bornology.IsBounded T) (hTB : T⊆B) :
    QChannel (s).FullBasis (H.RegionBasis T hT) :=
  rightReadout H hG hne hGA hGB hrel (H.regionSites T hT)
    (fun i hi => hTB ((H.mem_regionSites T hT i).mp hi))

theorem leftRegionReadout_restrict {T U : Set E} (hT : Bornology.IsBounded T)
    (hU : Bornology.IsBounded U) (hTU : T⊆U) (hUA : U⊆A) (X : Operator (s).FullBasis) :
    (H.restriction hT hU hTU).toLinearMap
      ((leftRegionReadout H hG hne hGA hGB hrel U hU hUA).toLinearMap X) =
      (leftRegionReadout H hG hne hGA hGB hrel T hT (hTU.trans hUA)).toLinearMap X :=
  copyReadout_restrict H hG hne hGA hGB hrel (Geometry.DoubledCompactSource.left A B G)
    (fun _ => rfl) (H.regionSites_mono hT hU hTU) _ _ X

theorem rightRegionReadout_restrict {T U : Set E} (hT : Bornology.IsBounded T)
    (hU : Bornology.IsBounded U) (hTU : T⊆U) (hUB : U⊆B) (X : Operator (s).FullBasis) :
    (H.restriction hT hU hTU).toLinearMap
      ((rightRegionReadout H hG hne hGA hGB hrel U hU hUB).toLinearMap X) =
      (rightRegionReadout H hG hne hGA hGB hrel T hT (hTU.trans hUB)).toLinearMap X :=
  copyReadout_restrict H hG hne hGA hGB hrel (Geometry.DoubledCompactSource.right A B G)
    (fun _ => rfl) (H.regionSites_mono hT hU hTU) _ _ X

theorem leftRegionReadout_restrict_ancilla {T U : Set E} (hT : Bornology.IsBounded T)
    (hU : Bornology.IsBounded U) (hTU : T⊆U) (hUA : U⊆A)
    (D : Type*) [Fintype D] [DecidableEq D] (ρ : QState (D × (s).FullBasis)) :
    ((H.restriction hT hU hTU).ancilla D).mapState
      (((leftRegionReadout H hG hne hGA hGB hrel U hU hUA).ancilla D).mapState ρ) =
      ((leftRegionReadout H hG hne hGA hGB hrel T hT (hTU.trans hUA)).ancilla D).mapState ρ := by
  apply QState.ext
  exact copyReadout_restrict_ancilla H hG hne hGA hGB hrel (Geometry.DoubledCompactSource.left A B G)
    (fun _ => rfl) (H.regionSites_mono hT hU hTU) _ _ D ρ.val

theorem rightRegionReadout_restrict_ancilla {T U : Set E} (hT : Bornology.IsBounded T)
    (hU : Bornology.IsBounded U) (hTU : T⊆U) (hUB : U⊆B)
    (D : Type*) [Fintype D] [DecidableEq D] (ρ : QState (D × (s).FullBasis)) :
    ((H.restriction hT hU hTU).ancilla D).mapState
      (((rightRegionReadout H hG hne hGA hGB hrel U hU hUB).ancilla D).mapState ρ) =
      ((rightRegionReadout H hG hne hGA hGB hrel T hT (hTU.trans hUB)).ancilla D).mapState ρ := by
  apply QState.ext
  exact copyReadout_restrict_ancilla H hG hne hGA hGB hrel (Geometry.DoubledCompactSource.right A B G)
    (fun _ => rfl) (H.regionSites_mono hT hU hTU) _ _ D ρ.val

end DoubledOccurrenceReadout
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.DoubledOccurrenceReadout.source,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.leftEmbedding,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.rightEmbedding,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copyOccurrenceEquiv,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copyBasisEquiv,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copyReadout,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copySites_regionSites,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copySites_union,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copySites_disjoint,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copyReadout_restrict,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copyReadout_restrict_ancilla,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.leftSites_eq_rightSites,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.disjoint_copySites,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.leftOccurrence_eq_rightOccurrence_iff,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.leftRegionReadout,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.rightRegionReadout,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.leftRegionReadout_restrict,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.rightRegionReadout_restrict,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.leftRegionReadout_restrict_ancilla,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.rightRegionReadout_restrict_ancilla] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

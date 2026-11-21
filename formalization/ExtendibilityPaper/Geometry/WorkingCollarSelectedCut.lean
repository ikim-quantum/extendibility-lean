import ExtendibilityPaper.Geometry.WorkingCollarCircuit
import ExtendibilityPaper.Geometry.SelectedWitness
import ExtendibilityPaper.Geometry.CircuitFilter

/-!
# Actual completion cuts for moving boundary components

The entire original source is kept along fixed components. Only moving
components are grown or eroded. The fixed band uses source boundary labels,
so different physical sheets remain different source occurrences.
-/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Both signs of the working collar over the fixed boundary labels. -/
def fixedBand (u : f.InnerNormalCollar normal R) (a b : ℝ) (K : Set N) :
    Set (Completion f.boundary a) :=
  outwardPlacement u a b '' {p | p.1 ∈ K}

/-- The original fixed collar replaces the fixed part of every moving cut. -/
def selectedCut (u : f.InnerNormalCollar normal R) (a b : ℝ) (K : Set N) (t : ℝ) :
    Set (Completion f.boundary a) :=
  (cutRegion u a b t \ fixedBand u a b K) ∪
    (visibleRegion f.boundary a ∩ fixedBand u a b K)

theorem fixedBand_subset_range (u : f.InnerNormalCollar normal R) (a b : ℝ)
    (K : Set N) : fixedBand u a b K ⊆ range (outwardPlacement u a b) :=
  image_subset_range _ _

theorem outwardPlacement_mem_fixedBand_iff (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (K : Set N) (p : OutwardBand N a b) :
    outwardPlacement u a b p ∈ fixedBand u a b K ↔ p.1 ∈ K := by
  exact (outwardPlacement_injective u a b hb hbR).mem_set_image

theorem selectedCut_mono (u : f.InnerNormalCollar normal R) (a b : ℝ) (K : Set N) :
    Monotone (selectedCut u a b K) := by
  intro s t hst
  exact union_subset_union (sdiff_subset_sdiff_left (cutRegion_mono u a b hst)) Subset.rfl

@[simp] theorem selectedCut_zero (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (K : Set N) :
    selectedCut u a b K 0 = visibleRegion f.boundary a := by
  unfold selectedCut
  rw [cutRegion_zero u a b hb]
  ext z
  simp only [mem_union, mem_sdiff, mem_inter_iff]
  tauto

theorem visibleRegion_subset_selectedCut (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (K : Set N) {t : ℝ} (ht : 0 ≤ t) :
    visibleRegion f.boundary a ⊆ selectedCut u a b K t := by
  rw [← selectedCut_zero u a b hb K]
  exact selectedCut_mono u a b K ht

theorem selectedCut_subset_visibleRegion (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (K : Set N) {t : ℝ} (ht : t ≤ 0) :
    selectedCut u a b K t ⊆ visibleRegion f.boundary a := by
  rw [← selectedCut_zero u a b hb K]
  exact selectedCut_mono u a b K ht

@[simp] theorem selectedCut_empty (u : f.InnerNormalCollar normal R)
    (a b t : ℝ) : selectedCut u a b ∅ t = cutRegion u a b t := by
  simp [selectedCut, fixedBand]

theorem selectedCut_eq_placed (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (K : Set N) (t : ℝ) :
    selectedCut u a b K t = untouchedCore u a b ∪
      outwardPlacement u a b ''
        {p | (p.2.val ≤ t ∧ p.1 ∉ K) ∨ (p.2.val ≤ 0 ∧ p.1 ∈ K)} := by
  have hinj := outwardPlacement_injective u a b hb hbR
  ext z
  constructor
  · rintro (⟨hz,hn⟩ | ⟨hz,hf⟩)
    · rcases hz with hz | ⟨p,hp,rfl⟩
      · exact Or.inl hz
      · exact Or.inr ⟨p,Or.inl ⟨hp,fun hk => hn ⟨p,hk,rfl⟩⟩,rfl⟩
    · obtain ⟨p,hp,rfl⟩ := hf
      right
      refine ⟨p,Or.inr ⟨?_,hp⟩,rfl⟩
      have hh := (mem_visibleRegion f.boundary a _).mp hz
      rw [outwardPlacement_height] at hh
      have := (min_le_left (-p.2.val) 0)
      linarith
  · rintro (hz | ⟨p,hp,rfl⟩)
    · exact Or.inl ⟨Or.inl hz,fun hf => hz (fixedBand_subset_range u a b K hf)⟩
    · rcases hp with ⟨ht,hk⟩ | ⟨ht,hk⟩
      · exact Or.inl ⟨Or.inr ⟨p,ht,rfl⟩,
          fun hf => hk ((outwardPlacement_mem_fixedBand_iff u a b hb hbR K p).mp hf)⟩
      · exact Or.inr ⟨(mem_visibleRegion f.boundary a _).mpr (by
          rw [outwardPlacement_height, min_eq_right (neg_nonneg.mpr ht)]),⟨p,hk,rfl⟩⟩

@[simp] theorem selectedCut_univ (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (t : ℝ) :
    selectedCut u a b univ t = visibleRegion f.boundary a := by
  rw [selectedCut_eq_placed u a b hb hbR]
  simpa only [cutRegion, mem_univ, not_true_eq_false, and_false, and_true, false_or]
    using cutRegion_zero u a b hb

/-- Positive moving cuts fit in precisely the selected strict witness;
no exterior material over fixed labels is used. -/
theorem selectedCut_subset_selectedWitnessRegion (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (K : Set N)
    {t w : ℝ} (ht : 0 ≤ t) (htw : t < w) :
    selectedCut u a b K t ⊆ selectedWitnessRegion f.boundary a K w := by
  rintro z (⟨hz,hn⟩ | ⟨hz,_⟩)
  · by_cases hv : z ∈ visibleRegion f.boundary a
    · exact Or.inl hv
    · obtain ⟨z,rfl⟩ := cover_surjective f.boundary a z
      cases z with
      | inl x => exact (hv ⟨x,rfl⟩).elim
      | inr p =>
        right
        refine ⟨p,⟨?_,(neg_lt_neg htw).trans_le
          ((mem_cutRegion_iff u a b hb ht _).mp hz)⟩,rfl⟩
        intro hk
        apply hn
        obtain ⟨q,hq⟩ := outer_mem_range_outwardPlacement u a b hb p
        refine ⟨q,?_,hq⟩
        have hpneg : p.2.val < 0 := lt_of_le_of_ne p.2.property.2 (by
          intro he
          exact hv ((mem_visibleRegion f.boundary a _).mpr he))
        have hqpos : 0 < q.2.val := by
          have he := congrArg (fun z : Completion f.boundary a => z.val.2) hq
          change min (-q.2.val) 0 = p.2.val at he
          by_contra h
          rw [min_eq_right (neg_nonneg.mpr (le_of_not_gt h))] at he
          linarith
        rw [outwardPlacement, signedChart_of_nonpos u a b _ (neg_nonpos.mpr hqpos.le)] at hq
        have hlabel := congrArg (fun p : N × Icc (-a) 0 => p.1)
          (outer_injective f.boundary a hq)
        change q.1 = p.1 at hlabel
        change q.1 ∈ K
        rwa [hlabel]
  · exact Or.inl hz

/-- A strict selected witness fits in any wider closed selected cut.
This is the source-host inclusion needed by the actual nearby readout. -/
theorem selectedWitnessRegion_subset_selectedCut (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (K : Set N)
    {w t : ℝ} (ht : 0 ≤ t) (hwt : w ≤ t) :
    selectedWitnessRegion f.boundary a K w ⊆ selectedCut u a b K t := by
  rintro z (hz | ⟨p,hp,rfl⟩)
  · exact visibleRegion_subset_selectedCut u a b hb K ht hz
  · rw [selectedCut_eq_placed u a b hb hbR]
    right
    let q : OutwardBand N a b :=
      (p.1,⟨-p.2.val,by constructor <;> linarith [p.2.property.1,p.2.property.2]⟩)
    refine ⟨q,Or.inl ⟨?_,hp.1⟩,?_⟩
    · change -p.2.val ≤ t
      linarith [hp.2]
    · rw [outwardPlacement, signedChart_of_nonpos u a b _ (by
        change -(-p.2.val) ≤ 0
        simpa only [neg_neg] using p.2.property.2)]
      apply congrArg (outer f.boundary a)
      exact Prod.ext rfl (Subtype.ext (neg_neg _))

/-- A source run confined to moving components transfers to the actual
selected completion cuts, retaining exactly the original interior core. -/
theorem transferCircuit_selected_transforms (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) (K : Set N)
    {C : Circuit (N × ℝ)} {s t : ℝ}
    (h : C.Transforms
      {p | (p.2 ≤ s ∧ p.1 ∉ K) ∨ (p.2 ≤ 0 ∧ p.1 ∈ K)}
      {p | (p.2 ≤ t ∧ p.1 ∉ K) ∨ (p.2 ≤ 0 ∧ p.1 ∈ K)}) :
    (transferCircuit u a b hb hbR C).Transforms
      (selectedCut u a b K s) (selectedCut u a b K t) := by
  have hrun := (h.pullback (bandProjection a b)).image_union_untouched
    (outwardPlacement u a b) (outwardPlacement_injective u a b hb hbR)
    (K := untouchedCore u a b) (by
      intro L hL i
      apply Set.disjoint_left.mpr
      rintro z hz ⟨p,hp,rfl⟩
      exact hz ⟨p,rfl⟩)
  rw [selectedCut_eq_placed u a b hb hbR, selectedCut_eq_placed u a b hb hbR]
  simpa only [transferCircuit, union_comm, Set.preimage_ofPred_eq, bandProjection] using hrun

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.WorkingCollar.selectedCut_zero,
      ``ExtendibilityPaper.Geometry.WorkingCollar.selectedCut_univ,
      ``ExtendibilityPaper.Geometry.WorkingCollar.selectedCut_eq_placed,
      ``ExtendibilityPaper.Geometry.WorkingCollar.selectedCut_subset_selectedWitnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.selectedWitnessRegion_subset_selectedCut,
      ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_selected_transforms] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

import ExtendibilityPaper.SectionEight.GluedExtensionCoordinates
import ExtendibilityPaper.SectionEight.GluedExtensionQuantum

/-! The exterior registers discarded in the final readout are precisely
the outer strips. The seam-free hypothesis gives disjoint visible parents
even where their Euclidean images on other sheets coincide. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.SectionEight.BoundaryQuantum.Placement
open Set Topology ImmersedConstraints MarkovTensor MarkovGluing FiniteSystem
variable {E P Q X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r : ℝ}
  (g : Placement sL sR s VL WL VR WR V W r)
local notation "CL" => (g.eL.map '' VL)
local notation "CR" => (g.eR.map '' VR)
local notation "ML" => (g.eL.map '' g.cutL)
local notation "MR" => (g.eR.map '' g.cutR)
local notation "A₁" => s.regionSites (ML \ MR)
local notation "D₁" => s.regionSites (MR \ ML)
local notation "A₀" => s.regionSites (CL \ g.B)
local notation "D₀" => s.regionSites (CR \ g.C)
local notation "Bₛ" => s.regionSites g.B
local notation "Cₛ" => s.regionSites g.C
local notation "K" => (s.localBasis)
variable (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))

private theorem site_seam (i : s.Occurrence) :
    (i.val.2 ∈ ML ∧ i.val.2 ∈ MR) ↔ i.val.2 ∈ g.B ∨ i.val.2 ∈ g.C := by
  have hh : i ∈ s.regionSites (ML ∩ MR) ↔ i ∈ (Bₛ ∪ Cₛ) := by rw [g.split.sites_eq]
  simpa only [Finset.mem_union,Source.mem_regionSites,mem_inter_iff] using hh

theorem whole_parts : FourParts (s.regionSites (ML ∪ MR)) A₁ Bₛ Cₛ D₁ := by
  have hBC := g.split.disjoint
  constructor
  · ext i
    have hs := site_seam g i
    simp only [Source.mem_regionSites,Finset.mem_union,Set.mem_sdiff,Set.mem_union]
    tauto
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have hs := site_seam g i
    simp only [Source.mem_regionSites,Finset.mem_union,Set.mem_sdiff] at *
    tauto
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have hs := site_seam g i
    have hn := Finset.disjoint_left.mp hBC hi
    simp only [Source.mem_regionSites,Finset.mem_union,Set.mem_sdiff] at *
    tauto
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have hs := site_seam g i
    simp only [Source.mem_regionSites,Set.mem_sdiff] at *
    tauto

include noSeam in
theorem visible_parts : FourParts (s.regionSites V) A₀ Bₛ Cₛ D₀ := by
  have sep (i : s.Occurrence) : i.val.2 ∈ CL → i.val.2 ∉ CR := fun hl hr =>
    Finset.disjoint_left.mp noSeam ((s.mem_regionSites _ i).mpr hl) ((s.mem_regionSites _ i).mpr hr)
  constructor
  · ext i
    have hB := @g.B_visible i.val.2
    have hC := @g.C_visible i.val.2
    have eq : i ∈ s.regionSites V ↔ i ∈ s.regionSites (CL ∪ CR) := Iff.of_eq (congrArg (fun Y => i ∈ s.regionSites Y) g.visible.symm)
    refine eq.trans ?_
    simp only [Source.mem_regionSites,Finset.mem_union,Set.mem_sdiff,Set.mem_union]
    tauto
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have hC := @g.C_visible i.val.2
    have hn := sep i
    simp only [Source.mem_regionSites,Finset.mem_union,Set.mem_sdiff] at *
    tauto
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have hB := @g.B_visible i.val.2
    have hC := @g.C_visible i.val.2
    have hn := sep i
    simp only [Source.mem_regionSites,Finset.mem_union,Set.mem_sdiff] at *
    tauto
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    exact ((s.mem_regionSites _ i).mp hj).2 ((s.mem_regionSites _ i).mp hi)

include noSeam in
theorem exterior_subset : A₀ ⊆ A₁ ∧ D₀ ⊆ D₁ := by
  have hL : CL ⊆ ML := image_mono g.deepL
  have hR : CR ⊆ MR := image_mono g.deepR
  constructor
  · intro i hi
    rw [Source.mem_regionSites] at hi ⊢
    refine ⟨hL hi.1,fun hm => ?_⟩
    rcases (site_seam g i).mp ⟨hL hi.1,hm⟩ with hb|hc
    · exact hi.2 hb
    · exact Finset.disjoint_left.mp noSeam ((s.mem_regionSites _ i).mpr hi.1)
        ((s.mem_regionSites _ i).mpr (g.C_visible hc))
  · intro i hi
    rw [Source.mem_regionSites] at hi ⊢
    refine ⟨hR hi.1,fun hm => ?_⟩
    rcases (site_seam g i).mp ⟨hm,hR hi.1⟩ with hb|hc
    · exact Finset.disjoint_left.mp noSeam ((s.mem_regionSites _ i).mpr (g.B_visible hb))
        ((s.mem_regionSites _ i).mpr hi.1)
    · exact hi.2 hc

theorem full_coordinates : (g.whole_parts).coordinates K = Source.glueEquiv g.split := by
  apply Equiv.ext; intro x; rfl

def visibleCoordinates := (g.visible_parts noSeam).coordinates K

def leftCoordinates : s.RegionBasis CL ≃ Basis K A₀ × Basis K Bₛ :=
  castSplit (by
    ext i; have hB := @g.B_visible i.val.2
    simp only [Finset.mem_union,Source.mem_regionSites,Set.mem_sdiff]; tauto)
    (by apply Finset.disjoint_left.mpr; intro i hi hj
        exact ((s.mem_regionSites _ i).mp hi).2 ((s.mem_regionSites _ i).mp hj))

def rightCoordinates : s.RegionBasis CR ≃ Basis K Cₛ × Basis K D₀ :=
  castSplit (by
    ext i; have hC := @g.C_visible i.val.2
    simp only [Finset.mem_union,Source.mem_regionSites,Set.mem_sdiff]; tauto)
    (by apply Finset.disjoint_left.mpr; intro i hi hj
        exact ((s.mem_regionSites _ i).mp hj).2 ((s.mem_regionSites _ i).mp hi))

theorem erasure_of_visible (τ : s.RegionState (ML ∪ MR)) :
    relabel (g.visibleCoordinates noSeam)
      ((s.restriction (g.visible_subset_witness.trans_eq g.witness.symm)).mapState τ) =
        eraseEnds (B := Basis K Bₛ) (C := Basis K Cₛ) (restriction (H := K) (g.exterior_subset noSeam).1) (restriction (H := K) (g.exterior_subset noSeam).2)
          (relabel (Source.glueEquiv g.split) τ) := by
  rw [←g.full_coordinates]
  exact FourParts.readout K g.whole_parts (g.visible_parts noSeam) (g.exterior_subset noSeam).1
    (g.exterior_subset noSeam).2 τ

private theorem parent_site_union : s.regionSites V = s.regionSites CL ∪ s.regionSites CR := by
  exact (congrArg s.regionSites g.visible).symm.trans (s.regionSites_union _ _)

def parentCoordinates := castSplit (H := K) (parent_site_union g) noSeam

private theorem visibleCoordinates_symm (a : Basis K A₀) (b : Basis K Bₛ) (c : Basis K Cₛ) (d : Basis K D₀) :
    (g.visibleCoordinates noSeam).symm (a,b,c,d) =
      (g.parentCoordinates noSeam).symm ((g.leftCoordinates).symm (a,b),(g.rightCoordinates).symm (c,d)) := by
  apply (g.visibleCoordinates noSeam).injective
  rw [Equiv.apply_symm_apply]
  have he : g.visibleCoordinates noSeam = (g.parentCoordinates noSeam).trans
      (((g.leftCoordinates).prodCongr g.rightCoordinates).trans (Equiv.prodAssoc _ _ _)) := by
    apply Equiv.ext; intro x; rfl
  rw [he]
  simp

theorem visible_marginal_ops (τ : Operator (s.RegionBasis V)) :
    let ω := (QChannel.reindex (g.visibleCoordinates noSeam)).toLinearMap τ
    (discardRightChannel.ancilla (Basis K A₀)).toLinearMap (retainABCChannelTypes.toLinearMap ω) =
      (QChannel.reindex g.leftCoordinates).toLinearMap ((s.restriction g.leftCore_subset).toLinearMap τ) ∧
    discardLeftChannel.toLinearMap (discardLeftChannel.toLinearMap ω) =
      (QChannel.reindex g.rightCoordinates).toLinearMap ((s.restriction g.rightCore_subset).toLinearMap τ) := by
  let e := g.parentCoordinates noSeam
  let ω := (QChannel.reindex (g.visibleCoordinates noSeam)).toLinearMap τ
  constructor
  · have h := restriction_castSplit_left_op (H := K) (parent_site_union g) noSeam
      (s.regionSites_mono g.leftCore_subset) τ
    ext ⟨a,b⟩ ⟨a',b'⟩
    let x := (g.leftCoordinates).symm (a,b)
    let y := (g.leftCoordinates).symm (a',b')
    let z (p : s.RegionBasis CR) := τ (e.symm (x,p)) (e.symm (y,p))
    change (∑ c, ∑ d, ω (a,b,c,d) (a',b',c,d)) = (restriction _).toLinearMap τ x y
    rw [h]
    change _ = ∑ p, z p
    rw [← Equiv.sum_comp g.rightCoordinates.symm z,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    change τ ((g.visibleCoordinates noSeam).symm (a,b,c,d)) ((g.visibleCoordinates noSeam).symm (a',b',c,d)) = _
    rw [visibleCoordinates_symm,visibleCoordinates_symm]
  · have h := restriction_castSplit_right_op (H := K) (parent_site_union g) noSeam
      (s.regionSites_mono g.rightCore_subset) τ
    ext ⟨c,d⟩ ⟨c',d'⟩
    let x := (g.rightCoordinates).symm (c,d)
    let y := (g.rightCoordinates).symm (c',d')
    let z (p : s.RegionBasis CL) := τ (e.symm (p,x)) (e.symm (p,y))
    change (∑ b, ∑ a, ω (a,b,c,d) (a,b,c',d')) = (restriction _).toLinearMap τ x y
    rw [h]
    change _ = ∑ p, z p
    rw [← Equiv.sum_comp g.leftCoordinates.symm z,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change τ ((g.visibleCoordinates noSeam).symm (a,b,c,d)) ((g.visibleCoordinates noSeam).symm (a,b,c',d')) = _
    rw [visibleCoordinates_symm,visibleCoordinates_symm]

theorem visible_marginals (τ : s.RegionState V) :
    let ω := relabel (g.visibleCoordinates noSeam) τ
    marginalAB (retainABCChannelTypes.mapState ω) = relabel g.leftCoordinates
      ((s.restriction g.leftCore_subset).mapState τ) ∧
    marginalBC (discardLeftChannel.mapState ω) = relabel g.rightCoordinates
      ((s.restriction g.rightCore_subset).mapState τ) :=
  ⟨QState.ext (g.visible_marginal_ops noSeam τ.val).1,QState.ext (g.visible_marginal_ops noSeam τ.val).2⟩

def leftCoordinatesWith (Z : Type*) :=
  ((Equiv.refl Z).prodCongr g.leftCoordinates).trans (Equiv.prodAssoc _ _ _).symm

def visibleCoordinatesWith (Z : Type*) := FourParts.withSpectator K (g.visible_parts noSeam) Z

set_option maxHeartbeats 12000000 in
theorem erasure_of_visible_with (Z : Type*) [Fintype Z] [DecidableEq Z] (τ : QState (Z × s.RegionBasis (ML ∪ MR))) :
    relabel (g.visibleCoordinatesWith noSeam Z)
      (((s.restriction (g.visible_subset_witness.trans_eq g.witness.symm)).ancilla Z).mapState τ) =
        eraseEnds (B := Basis K Bₛ) (C := Basis K Cₛ) ((restriction (H := K) (g.exterior_subset noSeam).1).ancilla Z) (restriction (H := K) (g.exterior_subset noSeam).2)
          (relabel (Source.glueEquivAnc g.split Z) τ) := by
  have hh : g.whole_parts.withSpectator K Z = Source.glueEquivAnc g.split Z := by apply Equiv.ext; intro x; rfl
  rw [←hh]
  apply FourParts.readout_with K g.whole_parts (g.visible_parts noSeam) (g.exterior_subset noSeam).1
    (g.exterior_subset noSeam).2 Z τ

theorem visible_marginals_with (Z : Type*) [Fintype Z] [DecidableEq Z] (τ : QState (Z × s.RegionBasis V)) :
    let ω := relabel (g.visibleCoordinatesWith noSeam Z) τ
    marginalAB (retainABCChannelTypes.mapState ω) = relabel (g.leftCoordinatesWith Z)
      (((s.restriction g.leftCore_subset).ancilla Z).mapState τ) ∧
    marginalBC (discardLeftChannel.mapState ω) = relabel g.rightCoordinates
      ((s.restriction g.rightCore_subset).mapState (Source.ptQ Z τ)) := by
  let ω := relabel (g.visibleCoordinatesWith noSeam Z) τ
  constructor
  · apply QState.ext
    ext ⟨⟨z,a⟩,b⟩ ⟨⟨z',a'⟩,b'⟩
    exact congrFun (congrFun (g.visible_marginal_ops noSeam (Matrix.bipartiteBlock τ.val z z')).1 (a,b)) (a',b')
  · have h := (g.visible_marginals noSeam (Source.ptQ Z τ)).2
    refine Eq.trans ?_ h
    apply QState.ext
    ext ⟨c,d⟩ ⟨c',d'⟩
    change (∑ b, ∑ p : Z × Basis K A₀, ω.val (p,b,c,d) (p,b,c',d')) =
      ∑ b, ∑ a : Basis K A₀, (Source.ptQ Z τ).val ((g.visibleCoordinates noSeam).symm (a,b,c,d))
        ((g.visibleCoordinates noSeam).symm (a,b,c',d'))
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Source.ptQ_val]
    rfl

end ExtendibilityPaper.SectionEight.BoundaryQuantum.Placement

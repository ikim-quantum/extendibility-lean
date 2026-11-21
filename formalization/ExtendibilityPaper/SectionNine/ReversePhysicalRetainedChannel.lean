import ExtendibilityPaper.SectionNine.ReversePhysicalEndReadout
import ExtendibilityPaper.Quantum.PureReferenceRecovery

/-! Tracing away the unwanted bridge material commutes with the cap
channel on the signed seam. This computes the retained state's matrix
in the four actual occurrence blocks of Section 8. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option quotPrecheck false
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor SectionEight SectionEight.BoundaryQuantum Set ImmersedConstraints

variable {Ω : Type*} [DecidableEq Ω] (H₀ : Ω → Type*) [∀ i,Fintype (H₀ i)] [∀ i,DecidableEq (H₀ i)]
variable {V A B C D V' D' : Finset Ω}
theorem erase_last_grouped (q : FourParts V A B C D) (q' : FourParts V' A B C D') (hD : D'⊆D)
    (P : Type*) [Fintype P] [DecidableEq P] (γ : QState (P × Basis H₀ V)) :
    groupLeft (groupLeft (relabel (q'.withSpectator H₀ P)
      (((restriction (H:=H₀) (FourParts.kept q q' (Finset.Subset.refl A) hD)).ancilla P).mapState γ))) =
      ((restriction (H:=H₀) hD).ancilla _).mapState
        (groupLeft (groupLeft (relabel (q.withSpectator H₀ P) γ))) := by
  rw [FourParts.readout_with H₀ q q' (Finset.Subset.refl A) hD P γ]
  let ξ := relabel (q.withSpectator H₀ P) γ
  have fixLeft : (amplifyLeft ((restriction (H:=H₀) (Finset.Subset.refl A)).ancilla P)).mapState ξ=ξ := by
    apply QState.ext
    ext ⟨⟨p,a⟩,v⟩ ⟨⟨p',a'⟩,v'⟩
    change (restriction (H:=H₀) (Finset.Subset.refl A)).toLinearMap _ a a'=_
    rw [restriction_self]
    rfl
  change groupLeft (groupLeft (eraseEnds _ _ ξ))=_
  rw [eraseEnds,fixLeft]
  rfl

variable {E L R X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace L] [CompactSpace L] [TopologicalSpace R] [CompactSpace R]
  [TopologicalSpace X] [CompactSpace X] {sL : Source H L} {sR : Source H R} {s : Source H X}
  {VL WL : Set L} {VR WR : Set R} {vis wit : Set X} {r : ℝ}
  (g : Placement sL sR s VL WL VR WR vis wit r)
local notation "CL" => (g.eL.map '' VL)
local notation "CR" => (g.eR.map '' VR)
local notation "A₀" => s.regionSites (CL \ g.B)
local notation "B₀" => s.regionSites g.B
local notation "C₀" => s.regionSites g.C
local notation "D₀" => s.regionSites (CR \ g.C)
variable {ret : Set X}
local notation "K" => (CL∪ret)
local notation "D₁" => s.regionSites (ret \ g.C)

/-- The cap and retained material have the same first three blocks as
the full singly glued host. Only the fourth block is reduced. -/
theorem retained_parts (free : Disjoint (s.regionSites CL) (s.regionSites CR))
    (hC : g.C⊆ret) (hR : ret⊆CR) :
    FourParts (s.regionSites K) A₀ B₀ C₀ D₁ := by
  have sep (i : s.Occurrence) : i.val.2∈CL → i.val.2∉CR := fun h h' =>
    Finset.disjoint_left.mp free ((s.mem_regionSites _ i).mpr h) ((s.mem_regionSites _ i).mpr h')
  constructor
  · ext i
    have hb := @g.B_visible i.val.2
    have hc := @hC i.val.2
    simp only [Source.mem_regionSites,Finset.mem_union,Set.mem_union,Set.mem_sdiff]
    tauto
  · exact (g.visible_parts free).left.mono_right
      (Finset.union_subset_union (Finset.Subset.refl _)
        (Finset.union_subset_union (Finset.Subset.refl _)
          (s.regionSites_mono (Set.sdiff_subset_sdiff_left hR))))
  · exact (g.visible_parts free).middle.mono_right
      (Finset.union_subset_union (Finset.Subset.refl _) (s.regionSites_mono (Set.sdiff_subset_sdiff_left hR)))
  · exact (g.visible_parts free).right.mono_right (s.regionSites_mono (Set.sdiff_subset_sdiff_left hR))

theorem retained_channel (free : Disjoint (s.regionSites CL) (s.regionSites CR))
    (hC : g.C⊆ret) (hR : ret⊆CR) (hK : K⊆vis)
    (P : Type*) [Fintype P] [DecidableEq P] (γ : QState (P × s.RegionBasis vis))
    (F : QChannel (s.RegionBasis g.C) (((P × Basis s.localBasis A₀) × s.RegionBasis g.B) × s.RegionBasis g.C))
    (incoming : QState (s.RegionBasis g.C × Basis s.localBasis D₀))
    (hγ : groupLeft (groupLeft (relabel (g.visibleCoordinatesWith free P) γ))=(amplifyLeft F).mapState incoming) :
    groupLeft (groupLeft (relabel ((retained_parts g free hC hR).withSpectator s.localBasis P)
      (((s.restriction hK).ancilla P).mapState γ))) =
    (amplifyLeft F).mapState (((restriction (H:=s.localBasis)
      (s.regionSites_mono (Set.sdiff_subset_sdiff_left hR))).ancilla _).mapState incoming) := by
  have he := erase_last_grouped s.localBasis (g.visible_parts free) (retained_parts g free hC hR)
    (s.regionSites_mono (Set.sdiff_subset_sdiff_left hR)) P γ
  rw [←show (g.visible_parts free).withSpectator s.localBasis P=g.visibleCoordinatesWith free P from rfl] at hγ
  exact he.trans ((congrArg ((restriction (H:=s.localBasis)
    (s.regionSites_mono (Set.sdiff_subset_sdiff_left hR))).ancilla _).mapState hγ).trans
    (PureReferenceRecovery.ancilla_amplifyLeft F _ incoming))

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.retained_channel do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"

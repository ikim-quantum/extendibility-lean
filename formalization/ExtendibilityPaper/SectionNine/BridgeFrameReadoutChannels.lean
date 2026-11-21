import ExtendibilityPaper.SectionNine.BridgeFrameTameReadout
import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportJoint

/-! The continuous tame readout path supplies the actual separate and
joint transport channels on one bounded window. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameSelectedQuantumChart MovingAnnuli
open ExtendibilityPaper.Geometry.MicroRecipe FiniteSystem TameStateFamily TameSelectedTransportReadoutPath
universe u v w
variable {d : ℕ} [NeZero d] {M : Type v} {N : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N] {b : SmoothBoundary d M N} {Q δ : ℝ}
variable (Γ : C(unitInterval,TameReadout b Q δ))

def readoutHost : C(unitInterval,Point b Q) :=
  ⟨fun t => (Γ t).val.1,continuous_fst.comp (continuous_subtype_val.comp Γ.continuous)⟩

def readoutPoint (i : Bool) : C(unitInterval,Point (RoundAnnulus.boundary d) Q) :=
  ⟨fun t => (Γ t).val.2.1 i,(continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp Γ.continuous)))⟩

def readoutOccurrence (i : Bool) : C(unitInterval × RoundAnnulus.Source d,M) := by
  have h : Continuous (fun t : unitInterval => (Γ t).val.2.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp Γ.continuous)))
  exact ⟨fun z => (Γ z.1).val.2.2 i z.2,continuous_eval.comp ((h.comp continuous_fst).prodMk continuous_snd)⟩

theorem readout_bounded_window {a : ℝ} (ha : 0≤a) :
    ∃ U : Set (Ambient d), Bornology.IsBounded U ∧ ∀ t, (readoutHost Γ t).HasDataBuffer U a := by
  let q := readoutHost Γ
  let L (z : unitInterval × WorkingCollar.Completion b a) := (q z.1).completedMap a z.2
  have hL : Continuous L := (Point.continuous_completedMap_joint ha).comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)
  let U := cthickening Q (range L)
  refine ⟨U,(isCompact_range hL).isBounded.cthickening,fun t x y hy => ?_⟩
  exact mem_cthickening_of_dist_le y (L (t,x)) _ _ (mem_range_self _) (le_of_lt hy)

variable {r : ℝ} (hr : 0<r) (hscale : r ≤ (MainScales.constants d).macroscopic*Q)
    (U : Set (Ambient d)) (guard : ∀ t, (readoutHost Γ t).HasDataBuffer U (8*r))
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (micro : ℝ) (hm : 0 < micro) (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=Q) hU σ)
      (standardScheduledConfigurations d micro r))

def readoutInterval : Path (0 : unitInterval) 1 := ⟨⟨id,continuous_id⟩,rfl,rfl⟩

theorem separate_readout_channels :
    ∃ Y : Bool → Family (b:=RoundAnnulus.boundary d) (H:=H) (X₀:=U) (hr:=hr)
      (hw:=MainScales.constants_working_width_lt hr hscale) (materialHost (readoutHost Γ) 0 guard) ∅,
      (∀ i, (Y i).point=readoutPoint Γ i ∧ (Y i).occurrence=readoutOccurrence Γ i) ∧
      ∃ (h₀ : Disjoint ((Y false).visibleImage 0) ((Y true).visibleImage 0))
        (h₁ : Disjoint ((Y false).visibleImage 1) ((Y true).visibleImage 1)),
        ∃ C : ChannelIso
          (separateAt 0 hscale hU σ (fun _ => hU) (fun _ => Subset.rfl) Y h₀)
          (separateAt 1 hscale hU σ (fun _ => hU) (fun _ => Subset.rfl) Y h₁),
          C.forward=materialForward (readoutHost Γ) (readoutHost Γ).continuous 0 1 readoutInterval U guard H hU σ hr hm hsmall hscale hdata ∧
          C.backward=materialBackward (readoutHost Γ) (readoutHost Γ).continuous 0 1 readoutInterval U guard H hU σ hr hm hsmall hscale hdata :=
  material_separate_transport_at_scale (fun i => readoutPoint Γ i) (readoutHost Γ)
    (fun i => (readoutPoint Γ i).continuous) (readoutHost Γ).continuous (readoutOccurrence Γ)
    (fun i t => (Γ t).property.2.2.1 i) (fun i t => (Γ t).property.1 i) (fun i t => (Γ t).property.2.1 i)
    hr hscale 0 1 readoutInterval (Γ 0).property.2.2.2.1 (Γ 1).property.2.2.2.1 U guard H hU σ micro hm hsmall hdata

theorem joint_readout_channels (gap : 16*r<δ) :
    ∃ Y : Family (b:=MaterialSum.boundary (RoundAnnulus.boundary d)) (H:=H) (X₀:=U) (hr:=hr)
      (hw:=MainScales.constants_working_width_lt hr hscale) (materialHost (readoutHost Γ) 0 guard) ∅,
      Y.point=(fun t => MaterialSum.point (fun i => readoutPoint Γ i t)) ∧
      (∀ t i x, Y.occurrence (t,MaterialSum.tag i x)=readoutOccurrence Γ i (t,x)) ∧
      (∀ t, Y.visibleImage t=original b (8*r) ''
        (range (fun x => readoutOccurrence Γ false (t,x)) ∪ range (fun x => readoutOccurrence Γ true (t,x)))) ∧
      ∃ C : ChannelIso
        (jointAt hU 0 hscale hU σ Subset.rfl Y) (jointAt hU 1 hscale hU σ Subset.rfl Y),
        C.forward=materialForward (readoutHost Γ) (readoutHost Γ).continuous 0 1 readoutInterval U guard H hU σ hr hm hsmall hscale hdata ∧
        C.backward=materialBackward (readoutHost Γ) (readoutHost Γ).continuous 0 1 readoutInterval U guard H hU σ hr hm hsmall hscale hdata :=
  separated_material_joint_transport_at_scale (fun i => readoutPoint Γ i) (readoutHost Γ)
    (fun i => (readoutPoint Γ i).continuous) (readoutHost Γ).continuous (readoutOccurrence Γ)
    (fun i t => (Γ t).property.2.2.1 i) (fun i t => (Γ t).property.1 i) (fun i t => (Γ t).property.2.1 i)
    hr (fun t x y => gap.trans_le ((Γ t).property.2.2.2.2 x y)) hscale 0 1 readoutInterval U guard H hU σ micro hm hsmall hdata
end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.separate_readout_channels
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.joint_readout_channels

import ExtendibilityPaper.SectionNine.BridgeAttachmentTheorem
import ExtendibilityPaper.SectionEight.SelectedRelativeGluingActual

/-! # Attaching a bridge to a parent with fixed boundary components

Theorem 9.15 for a spectator-correlated state of the old parent that is given
only on its selected witness: fixed boundary labels `KR` off the attaching
face receive no exterior collar. The state is used as it stands. In
particular no extension of it across a fixed boundary component is assumed.
The bridge may also have fixed labels `KL`. The output lies in the
information convex set of the glued region relative to the selected glued
witness, and satisfies the same marginal and channel identities as in the
ordinary theorem, with the same channel. -/
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3000000
attribute [local irreducible] ExtendibilityPaper.ImmersedConstraints.Source.regionSites
namespace ExtendibilityPaper.SectionNine
open SectionEight
open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide
  ImmersedConstraints Set Metric Topology
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
variable {M S M' S' N : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [T2Space M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M S} {g : ImmersedRegion d M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a r : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (ha : 0 < a) (haR : a < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "L" => ExtensionPair.left ha j j' c
local notation "Tᵣ" => ExtensionPair.right ha j j' c
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary Tᵣ

local notation "Vₗ" => range j ×ˢ Ico (-r) (2*r)
local notation "Wl" => truncated f.boundary (j := j) (a := a) (2*r) (fun t => -r < t)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)
variable (hr : 0 < r) (hra : 2*r < a)

open Geometry.TameParameterSpace Geometry.TameGrowth Geometry.MicroRecipe TameStateFamily
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR
local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
variable (hseam : ∀ z i, f.boundaryMap (j z) ≠ H.position i)

variable (KL : Set S) (KR : Set S') (hKL : ∀ z, j z ∉ KL) (hKR : ∀ z, j' z ∉ KR)
local notation "F₀" => {z : SectionEight.ExtensionPair.Faces j j' | Sum.elim (fun s => s.val ∈ KL) (fun s => s.val ∈ KR) z}
local notation "SL" => selectedWitnessRegion f.boundary a KL (2*r)
local notation "SR" => selectedWitnessRegion g.boundary a KR (2*r)
local notation "SG" => selectedWitnessRegion B₀ a F₀ (2*r)

open BridgeAttachment MarkovGluing MarkovTensor FiniteSystem
local notation "pActual" => actualBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H hra
local notation "pSel" =>
  actualSelectedBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H KL KR hra hKL hKR
local notation "qActual" => BoundaryQuantum.Placement.swap pActual
local notation "qSel" => BoundaryQuantum.Placement.swap pSel
local notation "nS" => actual_noSeam u v hc hc' j j' hj hj' ha haR agree opposite hr H hra hseam
local notation "WL" => witnessRegion f.boundary a (2*r)
local notation "WR" => witnessRegion g.boundary a (2*r)
local notation "VL" => visibleRegion f.boundary a
local notation "VG" => visibleRegion B₀ a
local notation "WG" => witnessRegion B₀ a (2*r)
local notation "D₊" => shellPlacement v ha '' (range j' ×ˢ Ioc 0 r)
local notation "gLeft" => (qActual).eL.map '' visibleRegion g.boundary a
local notation "extM" => (sG).RegionBasis (gLeft \ (qActual).B)
local notation "TLS" => ιL '' (shellPlacement u ha '' Vₗ)
local notation "ILS" => ιL '' shellCut Vₗ (shellPlacement u ha) 0
local notation "OLS" => ιL '' shellCut Vₗ (shellPlacement u ha) r
local notation "startL" => image_mono (image_mono inter_subset_left (f := shellPlacement u ha)) (f := ιL)
local notation "lctx" => leftShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam

private theorem seam_reverse {E P : Type*} [MetricSpace E] {H₀ : AmbientSpinSystem E}
    [TopologicalSpace P] [CompactSpace P] {s : Source H₀ P} {X Y : Set P}
    (ρ : s.RegionState X) (σ : s.RegionState Y) (hm : s.SeamAgree X Y ρ σ) :
    s.SeamAgree Y X σ ρ := by
  have ho : Y ∩ X ⊆ X ∩ Y := (inter_comm Y X).subset
  have hh := congrArg (s.restriction ho).mapState hm
  unfold Source.SeamAgree
  simpa only [s.restriction_trans] using hh.symm

include hr hra hKR in
omit [T2Space M'] [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S'] [TopologicalSpace N]
  [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M'] in
/-- The outward half over the attaching face lies in the selected witness
of the old parent. -/
theorem selected_half_in_witness : D₊ ⊆ SR := by
  apply shell_inside_selected v ha KR
  rintro ⟨_,t⟩ ⟨⟨z,rfl⟩,ht⟩
  exact ⟨hKR z,⟨by linarith [ht.1],by linarith [ht.2]⟩,show t < 2*r by linarith [ht.2]⟩

include hr hra hKL hKR in
omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M'] in
/-- The bridge-side seam shell lies in both selected parent witnesses. -/
theorem selected_bridge_left_shell_in_both :
    letI := (A).chartedSpace
    TLS ⊆ ιL '' SL ∧ TLS ⊆ ιR '' SR := by
  letI := (A).chartedSpace
  refine ⟨image_mono (selected_shell_parent_subsets u v j j' ha hr KL KR hra hKL hKR).1,?_⟩
  rintro _ ⟨_,⟨⟨_,t⟩,⟨⟨z,rfl⟩,ht⟩,rfl⟩,rfl⟩
  have band : t ∈ Icc (-a) a := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have other : -t ∈ Icc (-a) a := ⟨by linarith [band.2],by linarith [band.1]⟩
  refine ⟨shellPlacement v ha (j' z,-t),?_,?_⟩
  · refine shell_inside_selected v ha KR {(j' z,-t)} ?_ ⟨_,rfl,rfl⟩
    rintro _ rfl
    exact ⟨hKR z,other,show -t < 2*r by linarith [ht.1]⟩
  · rw [right_shell_position u v hc hc' j j' hj hj' ha haR agree opposite z (-t) other,
      left_shell_position u v hc hc' j j' hj hj' ha haR agree opposite z t band]
    congr 2
    exact Prod.ext rfl (Subtype.ext (neg_neg t))

local notation "selL" =>
  selected_bridge_left_shell_in_both u v hc hc' j j' hj hj' ha haR agree opposite hr hra KL KR hKL hKR

include hseam in
/-- Consistent states on the two selected parent hosts that agree on the
bridge-side input half agree on the whole seam overlap of the selected cuts. -/
theorem selected_bridge_left_half_determines_seam {micro : ℝ} {U : Set (Ambient d)}
    (hscale : 256*r ≤ R) (hμ : 0 < micro)
    (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (data : BallDataOn H U R)
    (ref : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (bufferL : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∀ (ρ : (sG).RegionState (ιL '' SL)) (σ : (sG).RegionState (ιR '' SR)),
    IsConsistentOn sG data (ιL '' SL) r (by linarith) ρ → IsConsistentOn sG data (ιR '' SR) r (by linarith) σ →
    ((sG).restriction ((show ILS ⊆ TLS from startL).trans (selL).1)).mapState ρ =
      ((sG).restriction ((show ILS ⊆ TLS from startL).trans (selL).2)).mapState σ →
    (sG).SeamAgree (ιL '' (Wl ∩ SL)) (ιR '' (Wr ∩ SR))
      (((sG).restriction (image_mono inter_subset_right)).mapState ρ)
      (((sG).restriction (image_mono inter_subset_right)).mapState σ) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro ρ σ hρ hσ half
  obtain ⟨Φ,hΦ⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
    hscale hμ hmax data ref bufferL
  have ruleOnHost := ShellReadout.transport_realizes eL
    (leftWorkingEmbedding_isEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H) data (by linarith : r ≤ R)
    (lctx).input (lctx).output Φ PUnit.{1} (hΦ PUnit.{1})
  have hm : (ιL '' (Wl ∩ SL)) ∩ (ιR '' (Wr ∩ SR)) ⊆ OLS := by
    refine (inter_subset_inter (image_mono inter_subset_left) (image_mono inter_subset_left)).trans ?_
    rw [glued_extension_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith)]
    exact left_shell_output_contains u v hc hc' j j' hj hj' ha haR agree opposite hr hra
  exact BridgeAttachment.agree_from_half data (by linarith) (image_mono (lctx).input) (image_mono (lctx).output)
    (selL).1 (selL).2 (image_mono inter_subset_right) (image_mono inter_subset_right) hm
    (ShellReadout.transport eL Φ) ruleOnHost ρ σ hρ hσ half

include hseam in
/-- Matching on the bridge-side input for states on the selected witnesses
gives the seam hypothesis of boundary gluing for the selected placement. -/
theorem selected_bridge_extension_match {micro : ℝ} {U : Set (Ambient d)}
    (hscale : 256*r ≤ R) (hμ : 0 < micro)
    (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (data : BallDataOn H U R)
    (ref : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (bufferL : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∀ (bridgeState : (sL).RegionState SL) (ρ : (sR).RegionState SR),
    IsConsistentOn sL data SL r (by linarith only [hscale,hr]) bridgeState →
    IsConsistentOn sR data SR r (by linarith only [hscale,hr]) ρ →
    ((sG).restriction ((show ILS ⊆ TLS from startL).trans (selL).1)).mapState (((eL).toTarget SL).mapState bridgeState) =
      ((sG).restriction ((show ILS ⊆ TLS from startL).trans (selL).2)).mapState (((eR).toTarget SR).mapState ρ) →
    (sG).SeamAgree (ιL '' (Wl ∩ SL)) (ιR '' (Wr ∩ SR)) ((pSel).leftWitness bridgeState) ((pSel).rightWitness ρ) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro bridgeState ρ hbridgeState hρ half
  have he := selected_bridge_left_half_determines_seam u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
    KL KR hKL hKR hscale hμ hmax data ref bufferL _ _
    (((eL).isConsistentOn_toTarget_iff (pSel).embL data SL _ _).mp hbridgeState)
    (((eR).isConsistentOn_toTarget_iff (pSel).embR data SR _ _).mp hρ) half
  have hleft : ((sG).restriction (image_mono inter_subset_right)).mapState (((eL).toTarget SL).mapState bridgeState) =
      (pSel).leftWitness bridgeState := (eL).restriction_toTarget_state (pSel).intoL bridgeState
  have hright : ((sG).restriction (image_mono inter_subset_right)).mapState (((eR).toTarget SR).mapState ρ) =
      (pSel).rightWitness ρ := (eR).restriction_toTarget_state (pSel).intoR ρ
  exact hleft ▸ hright ▸ he

set_option backward.isDefEq.respectTransparency false in
include hr hra hKR hseam in
/-- The physical vacuum on the outward half of the old parent, read from a
state on its selected witness, and the joint annular sector of the bridge
give the half-marginal equality used by the bridge-left seam circuit. -/
theorem selected_bridge_half_vacuum_agreement
    (A₁ A₂ : Set (Completion f.boundary a)) (hAV : A₁∪A₂⊆VL)
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t))∈A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    {Udata : Set (Ambient d)} (data : BallDataOn H Udata R) (hrR : r≤R)
    (bridgeState : (sL).RegionState VL) (ωhat : (sL).RegionState WL) (ρhat : (sR).RegionState SR)
    (hVW : VL⊆WL) (extends_ω : ((sL).restriction hVW).mapState ωhat=bridgeState)
    (hω : bridgeState∈Sigma11 sL data VL WL (A₁∪A₂) hAV hVW (physicalJointAnchor sL _ hA σ) r hrR) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    let hDA := manuscript_half_in_annuli u v hc hc' j j' hj hj' ha haR agree opposite hr hra A₁ A₂ hann
    let hd := embedded_subreadout eL eR hDA hA
    let hD := selected_half_in_witness v j' ha hr hra KR hKR
    (FiniteEmbeddedWitness.toPhysical sR hd (image_bounded sR D₊)).mapState
      (((sR).restriction hD).mapState ρhat) = σ.state (H.regionSites ((sR).map '' D₊) (image_bounded sR D₊)) →
    ∀ (hb : ILS ⊆ ιL '' WL) (hm : ILS ⊆ ιR '' SR),
      ((sG).restriction hb).mapState (((eL).toTarget WL).mapState ωhat) =
      ((sG).restriction hm).mapState (((eR).toTarget SR).mapState ρhat) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro hDA hd hD vac hb hm
  let Zp := (sL).map '' (A₁∪A₂)
  let hZ := image_bounded sL (A₁∪A₂)
  let σZ := σ.state (H.regionSites Zp hZ)
  have hsub := physical_subreadout eL eR hDA
  obtain ⟨hCA,hCD⟩ := half_input_registers u v hc hc' j j' hj hj' ha haR agree opposite hr hra
    hseam A₁ A₂ hann sG (fun _ => rfl)
  refine half_agreement_of_joint_sector hZ eL eR hAV hVW hD hA hd Subset.rfl hsub hb hm
    hCA hCD.subset data hrR σZ bridgeState ωhat extends_ω hω ρhat ?_
  exact vac.trans (σ.consistent (H.regionSites_mono _ _ hsub)).symm

variable {micro : ℝ} {U : Set (Ambient d)} (hscale : 256*r ≤ R) (hμ : 0 < micro)
  (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (data : BallDataOn H U R)
  (ref : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
  (bf : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a)
  (bg : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer U a)

/-- The conclusion of Theorem 9.15 with a specified channel, for old-parent
states on the full witness. `AdmitsBridgeAttachment` asserts that some
channel has this property. -/
def BridgeAttachmentWith.{z}
    (A₁ A₂ : Set (Completion f.boundary a))
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    (bridgeState : (sL).RegionState VL) (hrR : r ≤ R)
    (Φ : letI := (A).chartedSpace
      letI := (A).isManifold
      QChannel ((sG).RegionBasis (qActual).B) ((sG).RegionBasis (qActual).B × (sG).RegionBasis (qActual).C ×
        (sG).RegionBasis (((eL).map '' VL) \ (qActual).C))) : Prop :=
    letI := (A).chartedSpace
    letI := (A).isManifold
    let hDA := manuscript_half_in_annuli u v hc hc' j j' hj hj' ha haR agree opposite hr hra A₁ A₂ hann
    let hd := embedded_subreadout eL eR hDA hA
    let hD := manuscript_half_in_witness v j' ha hr hra
    let bridgeVisible := ((eL).toTarget VL).mapState bridgeState
    ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × (sR).RegionBasis WR)),
      IsConsistentOn sR data WR r hrR (Source.ptQ Z ρ) →
      (FiniteEmbeddedWitness.toPhysical sR hd (image_bounded sR D₊)).mapState
        (((sR).restriction hD).mapState (Source.ptQ Z ρ)) =
          σ.state (H.regionSites ((sR).map '' D₊) (image_bounded sR D₊)) →
      ∀ (fixed : Set (Completion B₀ a)) (hf : fixed ⊆ gLeft),
      ∃ τ : QState (Z × (sG).RegionBasis VG), τ ∈
        (constraints sG data WG r hrR).informationConvexWithAncilla Z
          ((sG).regionSites_mono (qActual).visible_subset_witness) ∧
        (((sG).restriction (hf.trans (qActual).leftCore_subset)).ancilla Z).mapState τ =
          (((sG).restriction hf).ancilla Z).mapState ((qActual).leftVisibleWith Z ρ) ∧
        (((sG).restriction (qActual).leftCore_subset).ancilla Z).mapState τ = (qActual).leftVisibleWith Z ρ ∧
        ((sG).restriction (qActual).rightCore_subset).mapState (Source.ptQ Z τ) = bridgeVisible ∧
        relabel ((qActual).visibleCoordinatesWith (nS).symm Z) τ =
          (Φ.ancilla (Z × extM)).mapState (relabel ((qActual).leftCoordinatesWith Z) ((qActual).leftVisibleWith Z ρ))

/-- The conclusion of Theorem 9.15 with a specified channel, for old-parent
states on the selected witness `SR`. The spectator `Z` is arbitrary. The
output lies in the information convex set relative to the selected glued
witness `SG`. The seam and visible registers of the selected placement are
those of the ordinary one, so `Φ` has the type of the ordinary channel. -/
def SelectedBridgeAttachmentWith.{z}
    (A₁ A₂ : Set (Completion f.boundary a))
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    (bridgeState : (sL).RegionState VL) (hrR : r ≤ R)
    (Φ : letI := (A).chartedSpace
      letI := (A).isManifold
      QChannel ((sG).RegionBasis (qActual).B) ((sG).RegionBasis (qActual).B × (sG).RegionBasis (qActual).C ×
        (sG).RegionBasis (((eL).map '' VL) \ (qActual).C))) : Prop :=
    letI := (A).chartedSpace
    letI := (A).isManifold
    let hDA := manuscript_half_in_annuli u v hc hc' j j' hj hj' ha haR agree opposite hr hra A₁ A₂ hann
    let hd := embedded_subreadout eL eR hDA hA
    let hD := selected_half_in_witness v j' ha hr hra KR hKR
    let bridgeVisible := ((eL).toTarget VL).mapState bridgeState
    ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × (sR).RegionBasis SR)),
      IsConsistentOn sR data SR r hrR (Source.ptQ Z ρ) →
      (FiniteEmbeddedWitness.toPhysical sR hd (image_bounded sR D₊)).mapState
        (((sR).restriction hD).mapState (Source.ptQ Z ρ)) =
          σ.state (H.regionSites ((sR).map '' D₊) (image_bounded sR D₊)) →
      ∀ (fixed : Set (Completion B₀ a)) (hf : fixed ⊆ gLeft),
      ∃ τ : QState (Z × (sG).RegionBasis VG), τ ∈
        (constraints sG data SG r hrR).informationConvexWithAncilla Z
          ((sG).regionSites_mono (qSel).visible_subset_witness) ∧
        (((sG).restriction (hf.trans (qSel).leftCore_subset)).ancilla Z).mapState τ =
          (((sG).restriction hf).ancilla Z).mapState ((qSel).leftVisibleWith Z ρ) ∧
        (((sG).restriction (qSel).leftCore_subset).ancilla Z).mapState τ = (qSel).leftVisibleWith Z ρ ∧
        ((sG).restriction (qSel).rightCore_subset).mapState (Source.ptQ Z τ) = bridgeVisible ∧
        relabel ((qSel).visibleCoordinatesWith (nS).symm Z) τ =
          (Φ.ancilla (Z × extM)).mapState (relabel ((qSel).leftCoordinatesWith Z) ((qSel).leftVisibleWith Z ρ))

/-- Theorem 9.15 on selected witnesses: one channel, chosen before the
state of the old parent, its selected witness and its spectator. -/
def AdmitsSelectedBridgeAttachment.{z}
    (A₁ A₂ : Set (Completion f.boundary a))
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    (bridgeState : (sL).RegionState VL) (hrR : r ≤ R) : Prop :=
  letI := (A).chartedSpace
  letI := (A).isManifold
  ∃ Φ, SelectedBridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
    KL KR hKL hKR data A₁ A₂ hann hA σ bridgeState hrR Φ

include hscale hμ hmax ref bf in
/-- Theorem 9.15 on the full witness, with its channel written in terms of
the right recovery channel of relative gluing and the visible bridge state. -/
theorem attaching_from_gluing_with.{z}
    (A₁ A₂ : Set (Completion f.boundary a)) (hAV : A₁ ∪ A₂ ⊆ VL)
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    (bridgeState : (sL).RegionState VL)
    (hsector : bridgeState ∈ Sigma11 sL data VL WL (A₁∪A₂) hAV
      (visibleRegion_subset_witnessRegion f.boundary a (by positivity)) (physicalJointAnchor sL _ hA σ) r (by linarith))
    (G : letI := (A).chartedSpace
      letI := (A).isManifold
      QChannel ((sG).RegionBasis (qActual).C) ((sG).RegionBasis (qActual).C × (sG).RegionBasis (qActual).B))
    (hG :
      letI := (A).chartedSpace
      letI := (A).isManifold
      BoundaryQuantum.RelativeGluingWith.{_,_,_,_,z,_} qActual (nS).symm data (by linarith) G) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    BridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam data
      A₁ A₂ hann hA σ bridgeState (by linarith)
      (fromVisibleRight G (relabel (qActual).rightCoordinates (((eL).toTarget VL).mapState bridgeState))) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  unfold BridgeAttachmentWith
  intro hDA hd hD bridgeVisible Z _ _ ρ hρ vac fixed hf
  obtain ⟨bridgeWitness,hb,hvis⟩ := hsector.1
  have half := bridge_half_vacuum_agreement u v hc hc' j j' hj hj' ha haR agree opposite hr hra H
    hseam A₁ A₂ hAV hann hA σ data (by linarith) bridgeState bridgeWitness (Source.ptQ Z ρ)
    _ hvis hsector vac
  have hg := bridge_extension_match u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hμ hscale
    hmax hseam data ref bf bridgeWitness (Source.ptQ Z ρ) hb hρ (half _ _)
  have hs := seam_reverse _ _ hg
  have swapWitness : Source.ptQ Z ((qActual).leftWitnessWith Z ρ) = (pActual).rightWitness (Source.ptQ Z ρ) := by
    unfold BoundaryQuantum.Placement.leftWitnessWith
    rw [Source.ptQ_ancilla,Source.ptQ_ancilla]
    rfl
  have hv : (qActual).rightVisible bridgeWitness = bridgeVisible := congrArg ((eL).toTarget VL).mapState hvis
  obtain ⟨τ,hτ,hp,hl,hc₁,hform⟩ := hG Z ρ bridgeWitness hρ hb (swapWitness ▸ hs) hf
  rw [hv] at hform
  exact ⟨τ,hτ,hp,hl,hc₁.trans hv,hform⟩

include hscale hμ hmax ref bf in
/-- Theorem 9.15 on selected witnesses from selected relative gluing. The
bridge sector is the ordinary one. Its witness is restricted to the selected
bridge witness. The state of the old parent is never extended. -/
theorem selected_attaching_from_gluing_with.{z}
    (A₁ A₂ : Set (Completion f.boundary a)) (hAV : A₁ ∪ A₂ ⊆ VL)
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    (bridgeState : (sL).RegionState VL)
    (hsector : bridgeState ∈ Sigma11 sL data VL WL (A₁∪A₂) hAV
      (visibleRegion_subset_witnessRegion f.boundary a (by positivity)) (physicalJointAnchor sL _ hA σ) r (by linarith))
    (G : letI := (A).chartedSpace
      letI := (A).isManifold
      QChannel ((sG).RegionBasis (qActual).C) ((sG).RegionBasis (qActual).C × (sG).RegionBasis (qActual).B))
    (hG :
      letI := (A).chartedSpace
      letI := (A).isManifold
      BoundaryQuantum.RelativeGluingWith.{_,_,_,_,z,_} qSel (nS).symm data (by linarith) G) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    SelectedBridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
      KL KR hKL hKR data A₁ A₂ hann hA σ bridgeState (by linarith)
      (fromVisibleRight G (relabel (qActual).rightCoordinates (((eL).toTarget VL).mapState bridgeState))) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  unfold SelectedBridgeAttachmentWith
  intro hDA hd hD bridgeVisible Z _ _ ρ hρ vac fixed hf
  obtain ⟨bridgeWitness,hb,hvis⟩ := hsector.1
  have hSW : SL ⊆ WL := selectedWitnessRegion_subset_witnessRegion f.boundary a KL (by positivity)
  let bridgeSel := ((sL).restriction hSW).mapState bridgeWitness
  have hbSel : IsConsistentOn sL data SL r (by linarith) bridgeSel :=
    IsConsistentOn.restrict sL data hb hSW
  have half := selected_bridge_half_vacuum_agreement u v hc hc' j j' hj hj' ha haR agree opposite hr hra H
    hseam KR hKR A₁ A₂ hAV hann hA σ data (by linarith) bridgeState bridgeWitness (Source.ptQ Z ρ)
    _ hvis hsector vac
  have h1 : ILS ⊆ ιL '' SL := (show ILS ⊆ TLS from startL).trans (selL).1
  have halfSel := ((congrArg ((sG).restriction h1).mapState
    ((eL).restriction_toTarget_state hSW bridgeWitness)).symm.trans
      ((sG).restriction_trans h1 (image_mono hSW) _)).trans
        (half (h1.trans (image_mono hSW)) ((show ILS ⊆ TLS from startL).trans (selL).2))
  have hg := selected_bridge_extension_match u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
    KL KR hKL hKR hscale hμ hmax data ref bf bridgeSel (Source.ptQ Z ρ) hbSel hρ halfSel
  have hs := seam_reverse _ _ hg
  have swapWitness : Source.ptQ Z ((qSel).leftWitnessWith Z ρ) = (pSel).rightWitness (Source.ptQ Z ρ) := by
    unfold BoundaryQuantum.Placement.leftWitnessWith
    rw [Source.ptQ_ancilla,Source.ptQ_ancilla]
    rfl
  have hv : (qSel).rightVisible bridgeSel = bridgeVisible :=
    congrArg ((eL).toTarget VL).mapState (((sL).restriction_trans _ hSW bridgeWitness).trans hvis)
  obtain ⟨τ,hτ,hp,hl,hc₁,hform⟩ := hG Z ρ bridgeSel hρ hbSel (swapWitness ▸ hs) hf
  rw [hv] at hform
  exact ⟨τ,hτ,hp,hl,hc₁.trans hv,hform⟩

include hscale hμ hmax ref bf bg hseam in
/-- Theorem 9.15 with one channel serving both kinds of input: old-parent
states on the full witness, and old-parent states given only on the selected
witness. In both cases the spectator is arbitrary. -/
theorem attaching_a_bridge_selected_common.{z}
    (A₁ A₂ : Set (Completion f.boundary a)) (hAV : A₁ ∪ A₂ ⊆ VL)
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    (bridgeState : (sL).RegionState VL)
    (hsector : bridgeState ∈ Sigma11 sL data VL WL (A₁∪A₂) hAV
      (visibleRegion_subset_witnessRegion f.boundary a (by positivity)) (physicalJointAnchor sL _ hA σ) r (by linarith)) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ Φ, BridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam data
        A₁ A₂ hann hA σ bridgeState (by linarith) Φ ∧
      SelectedBridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
        KL KR hKL hKR data A₁ A₂ hann hA σ bridgeState (by linarith) Φ := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  refine (right_selected_relative_boundary_gluing_common u v hc hc' j j' hj hj' ha haR agree opposite hr H
    KL KR hra hKL hKR hseam hscale hμ hmax data ref bf bg).elim fun G hG =>
    ⟨fromVisibleRight G (relabel (qActual).rightCoordinates (((eL).toTarget VL).mapState bridgeState)),?_,?_⟩
  · exact attaching_from_gluing_with u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam hscale hμ hmax
      data ref bf A₁ A₂ hAV hann hA σ bridgeState hsector G hG.1
  · exact selected_attaching_from_gluing_with u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
      KL KR hKL hKR hscale hμ hmax data ref bf A₁ A₂ hAV hann hA σ bridgeState hsector G hG.2

include hscale hμ hmax ref bf bg hseam in
/-- Theorem 9.15 on selected witnesses, with an arbitrary spectator. -/
theorem attaching_a_bridge_selected.{z}
    (A₁ A₂ : Set (Completion f.boundary a)) (hAV : A₁ ∪ A₂ ⊆ VL)
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    (bridgeState : (sL).RegionState VL)
    (hsector : bridgeState ∈ Sigma11 sL data VL WL (A₁∪A₂) hAV
      (visibleRegion_subset_witnessRegion f.boundary a (by positivity)) (physicalJointAnchor sL _ hA σ) r (by linarith)) :
    AdmitsSelectedBridgeAttachment.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
      KL KR hKL hKR data A₁ A₂ hann hA σ bridgeState (by linarith) :=
  (attaching_a_bridge_selected_common u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
    KL KR hKL hKR hscale hμ hmax data ref bf bg A₁ A₂ hAV hann hA σ bridgeState hsector).elim
    fun Φ hΦ => ⟨Φ,hΦ.2⟩

/-- A specified channel for the full witness gives the ordinary statement. -/
theorem BridgeAttachmentWith.admits.{z}
    (A₁ A₂ : Set (Completion f.boundary a))
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    (bridgeState : (sL).RegionState VL) (hrR : r ≤ R)
    (Φ : letI := (A).chartedSpace
      letI := (A).isManifold
      QChannel ((sG).RegionBasis (qActual).B) ((sG).RegionBasis (qActual).B × (sG).RegionBasis (qActual).C ×
        (sG).RegionBasis (((eL).map '' VL) \ (qActual).C)))
    (h : BridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam data
      A₁ A₂ hann hA σ bridgeState hrR Φ) :
    AdmitsBridgeAttachment.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam data
      A₁ A₂ hann hA σ bridgeState hrR :=
  ⟨Φ,h⟩

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.attaching_a_bridge_selected_common,
      ``ExtendibilityPaper.SectionNine.attaching_a_bridge_selected,
      ``ExtendibilityPaper.SectionNine.selected_attaching_from_gluing_with,
      ``ExtendibilityPaper.SectionNine.BridgeAttachmentWith.admits] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

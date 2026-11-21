import ExtendibilityPaper.SectionNine.BridgeGeometricHalfCollar
import ExtendibilityPaper.SectionNine.FiberAnchors
import ExtendibilityPaper.SectionNine.TraceRecovery
import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness
import ExtendibilityPaper.Quantum.TameStateFamily

/-! The separate, joint and approximate sectors of a bridge on its labeled
geometric half-collars. The reference is an ambient density matrix, and
each equality uses the physical pullback to its original spin occurrences. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open Geometry TameParameterSpace WorkingCollar TameStateFamily ImmersedConstraints FiniteEmbeddedWitness
universe u
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R : ℝ}

def occurrence (p : Point b R) (a : ℝ) (S : Set N) : Set (Completion b a) :=
  original b a '' halfCollar p S

theorem occurrence_visible (p : Point b R) (a : ℝ) (S : Set N) :
    occurrence p a S⊆visibleRegion b a := image_subset_range _ _

theorem disjoint_occurrence (p : Point b R) (a : ℝ) {S D : Set N} (h : Disjoint S D) :
    Disjoint (occurrence p a S) (occurrence p a D) :=
  (disjoint_materialBand p h (half_le_self p.positive.le)).image (original_injective b a).injOn (subset_univ _) (subset_univ _)

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)} (hU : Bornology.IsBounded U)
  (σ : H.RegionState U hU) (p : Point b R) {a r : ℝ} (ha : 0≤a) (haR : a<R)
  (hr : 0<r) (hrR : r≤R) (ends : Bool → Set N)
local notation "host" => workingSource H p a ha haR
local notation "K" => occurrence p a
local notation "V" => visibleRegion b a
local notation "W" => witnessRegion b a (2*r)
local notation "VW" => visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ)<2) hr)
local notation "jointK" => (K (ends false) ∪ K (ends true))
local notation "JV" => union_subset (occurrence_visible p a (ends false)) (occurrence_visible p a (ends true))
local notation "data" => BallDataOn.ofFiniteState (R:=R) hU σ

def separateSector (emb : ∀i, InjOn (host).map (K (ends i))) (inside : ∀i, (host).map '' K (ends i)⊆U) : Set ((host).RegionState V) :=
  {ρ | ρ ∈ informationConvexOn host data V W VW r hrR ∧
    ∀i, ((host).restriction (occurrence_visible p a (ends i))).mapState ρ =
      (toSource host (emb i) hU (inside i)).mapState σ}

def jointSector (joint : InjOn (host).map jointK) (window : (host).map '' jointK⊆U) : Set ((host).RegionState V) :=
  {ρ | ρ ∈ informationConvexOn host data V W VW r hrR ∧
    ((host).restriction JV).mapState ρ = (toSource host joint hU window).mapState σ}

def approximateJointSector (joint : InjOn (host).map jointK) (window : (host).map '' jointK⊆U) (ε : ℝ) : Set ((host).RegionState V) :=
  {ρ | ∃ η : (host).RegionState W, ((host).restriction VW).mapState η=ρ ∧
    (∀ q : ReferenceQuery host U W R r, traceError (((host).restriction q.patch_subset).mapState η).val
      (q.branch.reference data hrR q.data_admitted).val≤ε) ∧
    traceError (((host).restriction JV).mapState ρ).val ((toSource host joint hU window).mapState σ).val≤ε}

theorem joint_subset_separate (emb : ∀i, InjOn (host).map (K (ends i))) (inside : ∀i, (host).map '' K (ends i)⊆U)
    (joint : InjOn (host).map jointK) (window : (host).map '' jointK⊆U) :
    jointSector hU σ p ha haR hr hrR ends joint window ⊆
      separateSector hU σ p ha haR hr hrR ends emb inside := by
  rintro ρ ⟨consistent,eq⟩
  refine ⟨consistent,fun i => ?_⟩
  have sub : K (ends i)⊆jointK := by cases i; exact subset_union_left; exact subset_union_right
  have h := congrArg ((host).restriction sub).mapState eq
  rw [(host).restriction_trans,restriction_toSource] at h
  exact h

theorem joint_nonempty_of_approximate (joint : InjOn (host).map jointK) (window : (host).map '' jointK⊆U)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (states : ∀n : ℕ, (approximateJointSector hU σ p ha haR hr hrR ends joint window (ε n)).Nonempty) :
    (jointSector hU σ p ha haR hr hrR ends joint window).Nonempty := by
  obtain ⟨τ,hτ⟩ := exists_joint_anchor host jointK ((toSource host joint hU window).mapState σ)
  have appr (n : ℕ) : (approximateSigma11 host data VW hrR JV τ (ε n)).Nonempty := by
    obtain ⟨ρ,η,hη,localEq,close⟩ := states n
    exact ⟨ρ,η,hη,localEq,by rwa [hτ]⟩
  obtain ⟨ρ,consistent,hρ⟩ := sigma11_nonempty_of_approximate host data VW hrR JV τ ε he appr
  exact ⟨ρ,consistent,hρ.trans hτ⟩

/-- An approximate joint reference on a larger embedded region, such as
the two full model annuli, suffices even with spins at the half-depth cut. -/
theorem approximate_of_larger (joint : InjOn (host).map jointK) (window : (host).map '' jointK⊆U)
    {L : Set (Completion b a)} (sub : jointK⊆L) (lv : L⊆V)
    (li : InjOn (host).map L) (lu : (host).map '' L⊆U) {ε : ℝ} {ρ : (host).RegionState V}
    (η : (host).RegionState W) (restrict : ((host).restriction VW).mapState η=ρ)
    (patch : ∀q : ReferenceQuery host U W R r, traceError (((host).restriction q.patch_subset).mapState η).val
      (q.branch.reference data hrR q.data_admitted).val≤ε)
    (close : traceError (((host).restriction lv).mapState ρ).val ((toSource host li hU lu).mapState σ).val≤ε) :
    ρ∈approximateJointSector hU σ p ha haR hr hrR ends joint window ε := by
  refine ⟨η,restrict,patch,?_⟩
  have h := (traceError_channel ((host).restriction sub) (((host).restriction lv).mapState ρ)
    ((toSource host li hU lu).mapState σ)).trans close
  rw [(host).restriction_trans,restriction_toSource] at h
  exact h

end ExtendibilityPaper.SectionNine.GeometricCollar

/-! Check that the compiled module exports every sector definition and implication. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for decl in #[`ExtendibilityPaper.SectionNine.GeometricCollar.occurrence,
      `ExtendibilityPaper.SectionNine.GeometricCollar.occurrence_visible,
      `ExtendibilityPaper.SectionNine.GeometricCollar.disjoint_occurrence,
      `ExtendibilityPaper.SectionNine.GeometricCollar.separateSector,
      `ExtendibilityPaper.SectionNine.GeometricCollar.jointSector,
      `ExtendibilityPaper.SectionNine.GeometricCollar.approximateJointSector,
      `ExtendibilityPaper.SectionNine.GeometricCollar.joint_subset_separate,
      `ExtendibilityPaper.SectionNine.GeometricCollar.joint_nonempty_of_approximate,
      `ExtendibilityPaper.SectionNine.GeometricCollar.approximate_of_larger] do
    unless env.contains decl do
      throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

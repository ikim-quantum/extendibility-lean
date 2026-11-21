import ExtendibilityPaper.MainBrouwerDefinitions
import ExtendibilityPaper.MainManuscriptFrontend

/-!
# Transport and global states with the constructed Brouwer degree

The microscopic family is the manuscript's full linking-degree family, with
its integer degree supplied internally by `Degree.brouwerDegree`. The common
positive constants `MainScales.constants (n + 1)` depend only on spatial dimension,
before any manifold, spin system, local data, or prescribed joint density.

These are the summary's T1, T2, T3, T8, T15, T16 and T17. The full-witness
protected-subset theorem and the selected-witness whole-component theorem
retain their different witness conditions. All original occurrences, complete
closed-collar joint states and exact data buffers are unchanged.

The transport laws concern actions on information-convex sets. Paths and
homotopies remain in the stated tame parameter space; the broader
regular-homotopy and source-quotient remarks are not asserted by these APIs.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.BrouwerFrontend

open _root_.ExtendibilityPaper.Geometry _root_.ExtendibilityPaper.Geometry.MicroRecipe
open _root_.ExtendibilityPaper.Geometry.TameParameterSpace
open _root_.ExtendibilityPaper.Geometry.TameRelative
open TameStateFamily TameNearbyBidirectional Transport ProtectedInnerCollarReadout
open TameSelectedNearbyChannel

universe u v w uA uX uE uH

section transport

variable {n : ℕ}
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (n + 1 - 1)) N]
variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 (n + 1 - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary (n + 1) M N} {R r micro : ℝ}
variable {H : AmbientSpinSystem.{0, u} (Ambient (n + 1))} {U : Set (Ambient (n + 1))}

/-- T1: one CPTP-represented transport assignment on the `R`-tame parameter
space, with identity, composition, reversal and endpoint-fixed homotopy laws.

This specializes `TameTransport.hasQuantumHomotopyTransport` to the full
manuscript configuration family with the constructed Brouwer degree. -/
theorem main_isomorphism (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hscale : r ≤ (MainScales.constants (n + 1)).macroscopic * R)
    (D : BallData H R)
    (hD : Admission.IsReferenceExtendible D (configurations n micro r)) :
    HasQuantumHomotopyTransport (fun p : Point b R =>
      states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p) :=
  ManuscriptFrontend.main_isomorphism_manuscript hr hmicro hsmall hscale D (degree n) hD

/-- T17: ordinary transport for data on `U`. Every data-radius ball centered
on the full `8 * r` completion must lie in `U`; paths and homotopies stay in
this buffered parameter space.

Specializes `TameTransport.hasQuantumHomotopyTransport_buffered`. -/
theorem buffered_isomorphism (data : BallDataOn H U R) (hr : 0 < r)
    (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hscale : r ≤ (MainScales.constants (n + 1)).macroscopic * R)
    (hdata : Admission.IsReferenceExtendible data (configurations n micro r)) :
    HasQuantumHomotopyTransport (fun q : BufferedPoint b R (8 * r) U =>
      states data hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) q.val) :=
  ManuscriptFrontend.buffered_isomorphism_manuscript data hr hmicro hsmall hscale (degree n) hdata

/-- T15: pull back the tame transport assignment along any continuous family
`F`, retaining all path and homotopy laws on its parameter space.

Specializes `TameTransport.hasQuantumHomotopyTransport_family`. -/
theorem family_isomorphism {P : Type*} [TopologicalSpace P]
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hscale : r ≤ (MainScales.constants (n + 1)).macroscopic * R)
    (D : BallData H R)
    (hD : Admission.IsReferenceExtendible D (configurations n micro r))
    (F : P → Point b R) (hF : Continuous F) :
    HasQuantumHomotopyTransport (fun q : P =>
      states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) (F q)) :=
  ManuscriptFrontend.family_isomorphism_manuscript hr hmicro hsmall hscale D (degree n) hD F hF

/-- T15: transport for a raw jointly smooth family whose members are all
`R`-tame. Continuity in the tame parameter space is derived from `hF`.

Specializes `TameTransport.hasQuantumHomotopyTransport_smoothFamily`. -/
theorem smoothFamily_isomorphism
    {P : Type*} [TopologicalSpace P]
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [ChartedSpace HP P] [IsManifold IP ∞ P]
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hscale : r ≤ (MainScales.constants (n + 1)).macroscopic * R)
    (D : BallData H R)
    (hD : Admission.IsReferenceExtendible D (configurations n micro r))
    (f : P → ImmersedRegion (n + 1) M N)
    (hb : ∀ q, (f q).boundary = b) (ht : ∀ q, (f q).IsTame R)
    (hF : ContMDiff (IP.prod (𝓡∂ (n + 1))) (𝓡 (n + 1)) ∞
      (fun q : P × M => (f q.1).map q.2)) :
    HasQuantumHomotopyTransport (fun q : P =>
      states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale)
        (Point.ofTame (f q) (hb q) (ht q))) :=
  ManuscriptFrontend.smoothFamily_isomorphism_manuscript hr hmicro hsmall hscale D
    (degree n) hD f hb ht hF

end transport

section state

variable {n : ℕ} {H : AmbientSpinSystem.{0, u} (Ambient (n + 1))} {R : ℝ}

/-- T2: a unique compatible family of finite density matrices agrees with
every reference patch. The conclusion concerns reference patches, without
requiring agreement near the boundaries of the larger data patches.

Specializes `global_state_from_extendible_data_main`. -/
theorem global_state_from_extendible_data (data : BallData H R)
    {r micro : ℝ} (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hscale : r ≤ (MainScales.constants (n + 1)).macroscopic * R)
    (hdata : Admission.IsReferenceExtendible data (configurations n micro r)) :
    ∃! σ : GlobalState H.siteBasis,
      σ.ConsistentWithBallData data r (MainScales.constants_reference_le_data hr hscale) :=
  ManuscriptFrontend.global_state_manuscript data hr hmicro hsmall hscale (degree n) hdata

/-- T3: the information convex of a round ball of radius `S ≥ r` has at most
one state. This statement neither assumes nor asserts nonemptiness.

Specializes `RoundBallUniqueness.stateSet_subsingleton`. -/
theorem round_ball_unique (data : BallData H R) (center : Ambient (n + 1))
    (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ R) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r / (294912 * (Geometry.packingBound (n + 1) 32 : ℝ) ^ 2))
    (hdata : Admission.IsReferenceExtendible data (configurations n micro r)) :
    (RoundBallStateFamily.stateSet data center S r hr hrS hrR).Subsingleton :=
  ManuscriptFrontend.round_ball_unique_manuscript data center S r hr hrS hrR
    hmicro hmicroMax (degree n) hdata

/-- T3 on a finite domain: round-ball uniqueness when every data-radius ball
centered in the strict outer witness ball lies in `U`.

Specializes `RoundBallUniqueness.stateSet_subsingleton_on`. -/
theorem round_ball_unique_on {U : Set (Ambient (n + 1))} (data : BallDataOn H U R)
    (center : Ambient (n + 1)) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ R) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r / (294912 * (Geometry.packingBound (n + 1) 32 : ℝ) ^ 2))
    (hbuffer : ∀ x ∈ Metric.ball center (S + 2 * r), Metric.ball x R ⊆ U)
    (hdata : Admission.IsReferenceExtendible data (configurations n micro r)) :
    (RoundBallStateFamily.stateSet data center S r hr hrS hrR).Subsingleton :=
  ManuscriptFrontend.round_ball_unique_on_manuscript data center S r hr hrS hrR
    hmicro hmicroMax hbuffer (degree n) hdata

end state

section protectedTransport

variable {n : ℕ}
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (n + 1 - 1)) N]
variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 (n + 1 - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary (n + 1) M N} {R r micro : ℝ}
variable {H : AmbientSpinSystem.{0, u} (Ambient (n + 1))}
variable {X : Type uX} [TopologicalSpace X]

/-- T8: protect the joint spectator and closed inner collar over any boundary
subset `K`, assuming the source maps are stationary on an open neighborhood
of `K`. The collar width satisfies `0 ≤ width < R`.

These fibers retain the full exterior consistency witness, including past
`K`. Specializes `TameProtectedTransport.hasQuantumHomotopyTransport`. -/
theorem protected_transport (D : BallData H R) (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hscale : r ≤ (MainScales.constants (n + 1)).macroscopic * R)
    (hD : Admission.IsReferenceExtendible D (configurations n micro r))
    (F : X → Point b R) (hF : Continuous F)
    (x₀ : X) (K : Set N) {width : ℝ} (hw0 : 0 ≤ width) (hwidth : width < R)
    {O : Set M} (hO : IsOpen O) (hKO : b.inclusion '' K ⊆ O)
    (hfixed : ∀ x, EqOn (F x).f.map (F x₀).f.map O)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × CollarBasis H (F x₀) K width)) :
    HasQuantumHomotopyTransport (fun x =>
      (statesA D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) (F x) A).fiber
        ((TameProtectedTransport.globalFamilyReadout H F x₀ K hwidth hO hKO hfixed x).ancilla A)
        τ) :=
  ManuscriptFrontend.protected_transport_manuscript D hr hmicro hsmall hscale (degree n) hD
    F hF x₀ K hw0 hwidth hO hKO hfixed A τ

/-- T8 with finite-domain data: protected joint-collar transport with the
same full exterior witness and the complete `8 * r` data buffer.

Specializes `TameProtectedTransport.hasQuantumHomotopyTransport_buffered`. -/
theorem protected_transport_buffered {U : Set (Ambient (n + 1))}
    (data : BallDataOn H U R) (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hscale : r ≤ (MainScales.constants (n + 1)).macroscopic * R)
    (hdata : Admission.IsReferenceExtendible data (configurations n micro r))
    (F : X → BufferedPoint b R (8 * r) U) (hF : Continuous F)
    (x₀ : X) (K : Set N) {width : ℝ} (hw0 : 0 ≤ width) (hwidth : width < R)
    {O : Set M} (hO : IsOpen O) (hKO : b.inclusion '' K ⊆ O)
    (hfixed : ∀ x, EqOn (F x).val.f.map (F x₀).val.f.map O)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × CollarBasis H (F x₀).val K width)) :
    HasQuantumHomotopyTransport (fun x =>
      (statesA data hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) (F x).val A).fiber
        ((TameProtectedAtlas.familyReadout H F x₀ K hwidth hO hKO hfixed x).ancilla A) τ) :=
  ManuscriptFrontend.protected_transport_buffered_manuscript data hr hmicro hsmall hscale
    (degree n) hdata
    F hF x₀ K hw0 hwidth hO hKO hfixed A τ

end protectedTransport

section relative

variable {n : ℕ}
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (n + 1 - 1)) N]
variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 (n + 1 - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary (n + 1) M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0, u} (Ambient (n + 1))}

/-- T16: physical transport fixing the joint state of any spectator and the
full closed `R`-collar of the fixed boundary components. Only moving
components carry exterior witness collars; incompatible fibers may be empty.

The first conclusion covers continuous preconnected fixed-boundary families
based at `F`. Specializes `TameRelativeTransport.relative_isomorphism_theorem`. -/
theorem relative_isomorphism (F : Reference b R fixed) (data : BallData H R)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hscale : r ≤ (MainScales.constants (n + 1)).macroscopic * R)
    (hdata : Admission.IsReferenceExtendible data (configurations n micro r)) :
    F.CoversFixedBoundaryFamilies.{v, w, uX} ∧
      ∀ (A : Type uA) [Fintype A] [DecidableEq A]
        (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)),
        HasPhysicalQuantumHomotopyTransport A
          (fun p : Region F =>
            TameRelativeStateFamily.stateSetWithAncilla F data (8 * r) (by linarith only [hr])
              (MainScales.constants_working_width_lt hr hscale) hr
              (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p)
          (fun p => (TameRelativeStateFamily.readout H F p).ancilla A) :=
  ManuscriptFrontend.relative_isomorphism_manuscript F data hr hmicro hsmall hscale (degree n) hdata

/-- T17: selected-witness relative transport on a buffered domain. The buffer
covers the whole working completion, while exterior consistency witnesses
are required only along the moving boundary components.

Specializes `TameRelativeTransport.hasPhysicalQuantumHomotopyTransport_buffered`. -/
theorem relative_buffered {U : Set (Ambient (n + 1))}
    (F : Reference b R fixed) (data : BallDataOn H U R)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hscale : r ≤ (MainScales.constants (n + 1)).macroscopic * R)
    (hdata : Admission.IsReferenceExtendible data (configurations n micro r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    HasPhysicalQuantumHomotopyTransport A
      (fun p : BufferedRegion F (8 * r) U =>
        TameRelativeStateFamily.stateSetWithAncilla F data (8 * r) (by linarith only [hr])
          (MainScales.constants_working_width_lt hr hscale) hr
          (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p.val)
      (fun p => (TameRelativeStateFamily.readout H F p.val).ancilla A) :=
  ManuscriptFrontend.relative_buffered_manuscript F data hr hmicro hsmall hscale
    (degree n) hdata A τ

/-- T17 for a supplied finite state: relative transport using its actual
local marginals and microscopic extendibility, with the complete data buffer
inside `V`. No extension of `σ` outside `V` is assumed.

Specializes `TameRelativeFiniteSource.hasPhysicalQuantumHomotopyTransport`. -/
theorem relative_finite_source {V : Set (Ambient (n + 1))}
    (F : Reference b R fixed) (hV : Bornology.IsBounded V) (σ : H.RegionState V hV)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hscale : r ≤ (MainScales.constants (n + 1)).macroscopic * R)
    (hσ : FiniteSource.IsExtendible hV σ (configurations n micro r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    HasPhysicalQuantumHomotopyTransport A
      (fun p : BufferedRegion F (8 * r) V =>
        TameRelativeStateFamily.stateSetWithAncilla F
          (BallDataOn.ofFiniteState (H := H) (R := R) hV σ)
          (8 * r) (by linarith only [hr])
          (MainScales.constants_working_width_lt hr hscale) hr
          (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p.val)
      (fun p => (TameRelativeStateFamily.readout H F p.val).ancilla A) :=
  ManuscriptFrontend.relative_finite_source_manuscript F hV σ hr hmicro hsmall hscale
    (degree n) hσ A τ

/-- T16 for raw jointly smooth families on a preconnected parameter space.
The family is uniformly `R`-tame and fixes boundary positions on `fixed`;
stationarity of the outward normals is derived.

Specializes `TameRelativeTransport.hasPhysicalQuantumHomotopyTransport_smoothFamily`. -/
theorem relative_smoothFamily
    {X : Type uX} [TopologicalSpace X] [PreconnectedSpace X]
    {EP : Type uE} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type uH} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [ChartedSpace HP X] [IsManifold IP ∞ X]
    (F : Reference b R fixed) (data : BallData H R)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n + 1)).microscopic * r)
    (hscale : r ≤ (MainScales.constants (n + 1)).macroscopic * R)
    (hdata : Admission.IsReferenceExtendible data (configurations n micro r))
    (f : X → ImmersedRegion (n + 1) M N)
    (hb : ∀ x, (f x).boundary = b) (ht : ∀ x, (f x).IsTame R)
    (hf : ContMDiff (IP.prod (𝓡∂ (n + 1))) (𝓡 (n + 1)) ∞
      (fun z : X × M => (f z.1).map z.2))
    (x₀ : X) (hbase : f x₀ = F.base.f)
    (hfixed : ∀ x n, n ∈ fixed →
      (f x).map (b.inclusion n) = F.base.f.map (b.inclusion n))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    HasPhysicalQuantumHomotopyTransport A
      (fun x : X => TameRelativeStateFamily.stateSetWithAncilla F data (8 * r)
        (by linarith only [hr]) (MainScales.constants_working_width_lt hr hscale) hr
        (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ
        (TameRelativeTransport.smoothFamily F f hb ht hf x₀ hbase hfixed x))
      (fun x => (TameRelativeStateFamily.readout H F
        (TameRelativeTransport.smoothFamily F f hb ht hf x₀ hbase hfixed x)).ancilla A) :=
  ManuscriptFrontend.relative_smoothFamily_manuscript F data hr hmicro hsmall hscale
    (degree n) hdata f hb ht hf x₀ hbase hfixed A τ

end relative

end ExtendibilityPaper.BrouwerFrontend

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.BrouwerFrontend.main_isomorphism,
      ``ExtendibilityPaper.BrouwerFrontend.buffered_isomorphism,
      ``ExtendibilityPaper.BrouwerFrontend.family_isomorphism,
      ``ExtendibilityPaper.BrouwerFrontend.smoothFamily_isomorphism,
      ``ExtendibilityPaper.BrouwerFrontend.global_state_from_extendible_data,
      ``ExtendibilityPaper.BrouwerFrontend.round_ball_unique,
      ``ExtendibilityPaper.BrouwerFrontend.round_ball_unique_on,
      ``ExtendibilityPaper.BrouwerFrontend.protected_transport,
      ``ExtendibilityPaper.BrouwerFrontend.protected_transport_buffered,
      ``ExtendibilityPaper.BrouwerFrontend.relative_isomorphism,
      ``ExtendibilityPaper.BrouwerFrontend.relative_buffered,
      ``ExtendibilityPaper.BrouwerFrontend.relative_finite_source,
      ``ExtendibilityPaper.BrouwerFrontend.relative_smoothFamily] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

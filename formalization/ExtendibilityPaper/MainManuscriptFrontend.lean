import ExtendibilityPaper.MainTransport
import ExtendibilityPaper.GlobalStateMain
import ExtendibilityPaper.Quantum.RoundBallUniqueness
import ExtendibilityPaper.MainProtectedTransport
import ExtendibilityPaper.MainProtectedTransportGlobal
import ExtendibilityPaper.MainRelativeTransport
import ExtendibilityPaper.MainRelativeTransportGlobal
import ExtendibilityPaper.SmoothTransport
import ExtendibilityPaper.SmoothRelativeTransport
import ExtendibilityPaper.MainRelativeFiniteSource
import ExtendibilityPaper.Geometry.HalfLipschitzPairLinking
import ExtendibilityPaper.Geometry.HalfLipschitzPointProvenance

/-!
# Main theorems with the literal manuscript microscopic hypothesis

The manuscript's hypothesis A1′ asks for extendibility over `Λ(r₀, r₁)`, whose configurations
`λ(r₀, f)`, `f ∈ Δ(r₁)`, have interiors defined through a *linking degree*.  Here the degree
is an arbitrary `deg : SphereDegree (Ambient (n+1))`. The determinant-integral construction
`Degree.brouwerDegree` supplies this interface; `MainBrouwerTransport` specializes the results
below without a degree parameter. `manuscriptConfigurations n deg r₀ r₁` equals the
half-Lipschitz family (`manuscriptConfigurations_eq`), which contains the concrete scheduled
family `standardScheduledConfigurations (n+1) r₀ r₁` actually used by the main theorems
(in every dimension, including the point-base case `n = 0`).  Extendibility is antitone in
the family, so the manuscript hypothesis implies the concrete one and each main theorem
becomes a thin corollary.

Ambient dimension is `d = n+1`.  The constants `MainScales.constants (n+1)` depend only on the
dimension, and the degree occurs only inside the hypothesis, after the scale hypotheses: the
statements are `∀ constants, ∀ deg, ...` exactly as the originals with a different
hypothesis.  Nothing is assumed about `deg` beyond being a `SphereDegree`.

Every family of the main theorems is the scheduled one, so all are covered; no theorem is
left over.  (The names `standardConfigurations` / `D.IsExtendible` of the task correspond to
`standardScheduledConfigurations` / `Admission.IsReferenceExtendible`, and
`FiniteSource.IsExtendible` for the finite-source variant.)
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.ManuscriptFrontend
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.MicroRecipe ExtendibilityPaper.Geometry.TameParameterSpace ExtendibilityPaper.Geometry.TameRelative
open TameStateFamily TameNearbyBidirectional Transport ProtectedInnerCollarReadout
open TameSelectedNearbyChannel

universe u v w uA uX uE uH

/-! ### Monotonicity bridges -/

section bridge
variable {n : ℕ} {H : AmbientSpinSystem.{0,u} (Ambient (n+1))} {U : Set (Ambient (n+1))}
  {R : ℝ}

/-- The concrete scheduled family is contained in the manuscript family, for any degree. -/
theorem standardScheduled_subset_manuscript (deg : SphereDegree (Ambient (n+1))) (a r : ℝ) :
    standardScheduledConfigurations (n+1) a r ⊆ manuscriptConfigurations n deg a r := by
  rw [manuscriptConfigurations_eq]
  exact standardScheduledConfigurations_subset_halfLipschitzConfigurations n a r

/-- Reference extendibility is antitone in the family. -/
theorem isReferenceExtendible_mono {Γ Γ' : Set (Configuration (Ambient (n+1)))}
    {data : BallDataOn H U R} (h : Admission.IsReferenceExtendible data Γ) (hΓ : Γ' ⊆ Γ) :
    Admission.IsReferenceExtendible data Γ' :=
  fun q hq => h q (hΓ hq)

/-- Monotonicity bridge: manuscript A1′ implies the extendibility used by the main theorems. -/
theorem isReferenceExtendible_standard_of_manuscript
    {deg : SphereDegree (Ambient (n+1))} {a r : ℝ} {data : BallDataOn H U R}
    (h : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg a r)) :
    Admission.IsReferenceExtendible data (standardScheduledConfigurations (n+1) a r) :=
  isReferenceExtendible_mono h (standardScheduled_subset_manuscript deg a r)

/-- The same bridge for the finite-source predicate. -/
theorem finiteSource_isExtendible_standard_of_manuscript
    {deg : SphereDegree (Ambient (n+1))} {a r : ℝ} {V : Set (Ambient (n+1))}
    {hV : Bornology.IsBounded V} {σ : H.RegionState V hV}
    (h : FiniteSource.IsExtendible hV σ (manuscriptConfigurations n deg a r)) :
    FiniteSource.IsExtendible hV σ (standardScheduledConfigurations (n+1) a r) :=
  fun q hq hg => h q (standardScheduled_subset_manuscript deg a r hq) hg

end bridge

/-! ### T1, T15: tame transport -/

section transport
variable {n : ℕ}
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n+1)) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (n+1-1)) N]
variable [IsManifold (𝓡∂ (n+1)) ∞ M] [IsManifold (𝓡 (n+1-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary (n+1) M N} {R r micro : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient (n+1))} {U : Set (Ambient (n+1))}

/-- T1, manuscript hypothesis (source: `TameTransport.hasQuantumHomotopyTransport`). -/
theorem main_isomorphism_manuscript (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic*r)
    (hscale : r ≤ (MainScales.constants (n+1)).macroscopic*R)
    (D : BallData H R) (deg : SphereDegree (Ambient (n+1)))
    (hD : Admission.IsReferenceExtendible D (manuscriptConfigurations n deg micro r)) :
    HasQuantumHomotopyTransport (fun p : Point b R =>
      states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p) :=
  TameTransport.hasQuantumHomotopyTransport hr hmicro hsmall hscale D
    (isReferenceExtendible_standard_of_manuscript hD)

/-- T17 (ordinary, buffered), manuscript hypothesis
(source: `TameTransport.hasQuantumHomotopyTransport_buffered`). -/
theorem buffered_isomorphism_manuscript (data : BallDataOn H U R) (hr : 0 < r)
    (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic*r)
    (hscale : r ≤ (MainScales.constants (n+1)).macroscopic*R)
    (deg : SphereDegree (Ambient (n+1)))
    (hdata : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg micro r)) :
    HasQuantumHomotopyTransport (fun q : BufferedPoint b R (8*r) U =>
      states data hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) q.val) :=
  TameTransport.hasQuantumHomotopyTransport_buffered data hr hmicro hsmall hscale
    (isReferenceExtendible_standard_of_manuscript hdata)

/-- T15, continuous families (source: `TameTransport.hasQuantumHomotopyTransport_family`). -/
theorem family_isomorphism_manuscript {P : Type*} [TopologicalSpace P]
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic*r)
    (hscale : r ≤ (MainScales.constants (n+1)).macroscopic*R)
    (D : BallData H R) (deg : SphereDegree (Ambient (n+1)))
    (hD : Admission.IsReferenceExtendible D (manuscriptConfigurations n deg micro r))
    (F : P → Point b R) (hF : Continuous F) :
    HasQuantumHomotopyTransport (fun q : P =>
      states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) (F q)) :=
  TameTransport.hasQuantumHomotopyTransport_family hr hmicro hsmall hscale D
    (isReferenceExtendible_standard_of_manuscript hD) F hF

/-- T15, jointly smooth families
(source: `TameTransport.hasQuantumHomotopyTransport_smoothFamily`). -/
theorem smoothFamily_isomorphism_manuscript
    {P : Type*} [TopologicalSpace P]
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [ChartedSpace HP P] [IsManifold IP ∞ P]
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic*r)
    (hscale : r ≤ (MainScales.constants (n+1)).macroscopic*R)
    (D : BallData H R) (deg : SphereDegree (Ambient (n+1)))
    (hD : Admission.IsReferenceExtendible D (manuscriptConfigurations n deg micro r))
    (f : P → ImmersedRegion (n+1) M N)
    (hb : ∀ q, (f q).boundary = b) (ht : ∀ q, (f q).IsTame R)
    (hF : ContMDiff (IP.prod (𝓡∂ (n+1))) (𝓡 (n+1)) ∞
      (fun q : P × M => (f q.1).map q.2)) :
    HasQuantumHomotopyTransport (fun q : P =>
      states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale)
        (Point.ofTame (f q) (hb q) (ht q))) :=
  TameTransport.hasQuantumHomotopyTransport_smoothFamily hr hmicro hsmall hscale D
    (isReferenceExtendible_standard_of_manuscript hD) f hb ht hF

end transport

/-! ### T2, T3: global state and round-ball uniqueness -/

section state
variable {n : ℕ} {H : AmbientSpinSystem.{0,u} (Ambient (n+1))} {R : ℝ}

/-- T2, manuscript hypothesis (source: `global_state_from_extendible_data_main`). -/
theorem global_state_manuscript (data : BallData H R)
    {r micro : ℝ} (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic*r)
    (hscale : r ≤ (MainScales.constants (n+1)).macroscopic*R)
    (deg : SphereDegree (Ambient (n+1)))
    (hdata : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg micro r)) :
    ∃! σ : GlobalState H.siteBasis,
      σ.ConsistentWithBallData data r (MainScales.constants_reference_le_data hr hscale) :=
  global_state_from_extendible_data_main data hr hmicro hsmall hscale
    (isReferenceExtendible_standard_of_manuscript hdata)

/-- T3, manuscript hypothesis (source: `RoundBallUniqueness.stateSet_subsingleton`). -/
theorem round_ball_unique_manuscript (data : BallData H R) (center : Ambient (n+1))
    (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ R) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound (n+1) 32 : ℝ)^2))
    (deg : SphereDegree (Ambient (n+1)))
    (hdata : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg micro r)) :
    (RoundBallStateFamily.stateSet data center S r hr hrS hrR).Subsingleton :=
  RoundBallUniqueness.stateSet_subsingleton data center S r hr hrS hrR hmicro hmicroMax
    (isReferenceExtendible_standard_of_manuscript hdata)

/-- T3, domain-local version (source: `RoundBallUniqueness.stateSet_subsingleton_on`). -/
theorem round_ball_unique_on_manuscript {U : Set (Ambient (n+1))} (data : BallDataOn H U R)
    (center : Ambient (n+1)) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ R) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound (n+1) 32 : ℝ)^2))
    (hbuffer : ∀ x ∈ Metric.ball center (S+2*r), Metric.ball x R ⊆ U)
    (deg : SphereDegree (Ambient (n+1)))
    (hdata : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg micro r)) :
    (RoundBallStateFamily.stateSet data center S r hr hrS hrR).Subsingleton :=
  RoundBallUniqueness.stateSet_subsingleton_on data center S r hr hrS hrR hmicro hmicroMax
    hbuffer (isReferenceExtendible_standard_of_manuscript hdata)

/-- T3, origin version (source: `RoundBallUniqueness.stateSet_subsingleton_zero`). -/
theorem round_ball_unique_zero_manuscript {U : Set (Ambient (n+1))} (data : BallDataOn H U R)
    (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ R) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound (n+1) 32 : ℝ)^2))
    (hbuffer : ∀ x ∈ Metric.ball (0 : Ambient (n+1)) (S+2*r), Metric.ball x R ⊆ U)
    (deg : SphereDegree (Ambient (n+1)))
    (hdata : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg micro r)) :
    (RoundBallStateFamily.stateSet data 0 S r hr hrS hrR).Subsingleton :=
  RoundBallUniqueness.stateSet_subsingleton_zero data S r hr hrS hrR hmicro hmicroMax hbuffer
    (isReferenceExtendible_standard_of_manuscript hdata)

/-- T3, raw (completed-source) coordinates
(source: `RoundBallUniqueness.rawSet_subsingleton_on`). -/
theorem round_ball_raw_unique_on_manuscript {U : Set (Ambient (n+1))} (data : BallDataOn H U R)
    (center : Ambient (n+1)) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ R) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound (n+1) 32 : ℝ)^2))
    (hbuffer : ∀ x ∈ Metric.ball center (S+2*r), Metric.ball x R ⊆ U)
    (deg : SphereDegree (Ambient (n+1)))
    (hdata : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg micro r)) :
    (RoundBallStateFamily.rawSet data center S r hr hrS hrR).Subsingleton :=
  RoundBallUniqueness.rawSet_subsingleton_on data center S r hr hrS hrR hmicro hmicroMax
    hbuffer (isReferenceExtendible_standard_of_manuscript hdata)

end state

/-! ### T8: protected transport -/

section protectedTransport
variable {n : ℕ}
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n+1)) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (n+1-1)) N]
variable [IsManifold (𝓡∂ (n+1)) ∞ M] [IsManifold (𝓡 (n+1-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary (n+1) M N} {R r micro : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient (n+1))}
variable {X : Type uX} [TopologicalSpace X]

/-- T8, global data, manuscript hypothesis
(source: `TameProtectedTransport.hasQuantumHomotopyTransport`). -/
theorem protected_transport_manuscript (D : BallData H R) (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic*r)
    (hscale : r ≤ (MainScales.constants (n+1)).macroscopic*R)
    (deg : SphereDegree (Ambient (n+1)))
    (hD : Admission.IsReferenceExtendible D (manuscriptConfigurations n deg micro r))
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
  TameProtectedTransport.hasQuantumHomotopyTransport D hr hmicro hsmall hscale
    (isReferenceExtendible_standard_of_manuscript hD) F hF x₀ K hw0 hwidth hO hKO hfixed A τ

/-- T8, buffered finite-domain version, manuscript hypothesis
(source: `TameProtectedTransport.hasQuantumHomotopyTransport_buffered`). -/
theorem protected_transport_buffered_manuscript {U : Set (Ambient (n+1))}
    (data : BallDataOn H U R) (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic*r)
    (hscale : r ≤ (MainScales.constants (n+1)).macroscopic*R)
    (deg : SphereDegree (Ambient (n+1)))
    (hdata : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg micro r))
    (F : X → BufferedPoint b R (8*r) U) (hF : Continuous F)
    (x₀ : X) (K : Set N) {width : ℝ} (hw0 : 0 ≤ width) (hwidth : width < R)
    {O : Set M} (hO : IsOpen O) (hKO : b.inclusion '' K ⊆ O)
    (hfixed : ∀ x, EqOn (F x).val.f.map (F x₀).val.f.map O)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × CollarBasis H (F x₀).val K width)) :
    HasQuantumHomotopyTransport (fun x =>
      (statesA data hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) (F x).val A).fiber
        ((TameProtectedAtlas.familyReadout H F x₀ K hwidth hO hKO hfixed x).ancilla A) τ) :=
  TameProtectedTransport.hasQuantumHomotopyTransport_buffered data hr hmicro hsmall hscale
    (isReferenceExtendible_standard_of_manuscript hdata) F hF x₀ K hw0 hwidth hO hKO hfixed A τ

end protectedTransport

/-! ### T16, T17: relative transport -/

section relative
variable {n : ℕ}
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n+1)) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (n+1-1)) N]
variable [IsManifold (𝓡∂ (n+1)) ∞ M] [IsManifold (𝓡 (n+1-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary (n+1) M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient (n+1))}

/-- T16, manuscript hypothesis (source: `TameRelativeTransport.relative_isomorphism_theorem`). -/
theorem relative_isomorphism_manuscript (F : Reference b R fixed) (data : BallData H R)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic*r)
    (hscale : r ≤ (MainScales.constants (n+1)).macroscopic*R)
    (deg : SphereDegree (Ambient (n+1)))
    (hdata : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg micro r)) :
    F.CoversFixedBoundaryFamilies.{v,w,uX} ∧
      ∀ (A : Type uA) [Fintype A] [DecidableEq A]
        (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)),
        HasPhysicalQuantumHomotopyTransport A
          (fun p : Region F =>
            TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
              (MainScales.constants_working_width_lt hr hscale) hr
              (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p)
          (fun p => (TameRelativeStateFamily.readout H F p).ancilla A) :=
  TameRelativeTransport.relative_isomorphism_theorem F data hr hmicro hsmall hscale
    (isReferenceExtendible_standard_of_manuscript hdata)

/-- T17 (relative, buffered), manuscript hypothesis
(source: `TameRelativeTransport.hasPhysicalQuantumHomotopyTransport_buffered`). -/
theorem relative_buffered_manuscript {U : Set (Ambient (n+1))}
    (F : Reference b R fixed) (data : BallDataOn H U R)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic*r)
    (hscale : r ≤ (MainScales.constants (n+1)).macroscopic*R)
    (deg : SphereDegree (Ambient (n+1)))
    (hdata : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg micro r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    HasPhysicalQuantumHomotopyTransport A
      (fun p : BufferedRegion F (8*r) U =>
        TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
          (MainScales.constants_working_width_lt hr hscale) hr
          (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p.val)
      (fun p => (TameRelativeStateFamily.readout H F p.val).ancilla A) :=
  TameRelativeTransport.hasPhysicalQuantumHomotopyTransport_buffered F data hr hmicro hsmall
    hscale (isReferenceExtendible_standard_of_manuscript hdata) A τ

/-- T17 (relative, finite source), manuscript hypothesis on the finite density
(source: `TameRelativeFiniteSource.hasPhysicalQuantumHomotopyTransport`). -/
theorem relative_finite_source_manuscript {V : Set (Ambient (n+1))}
    (F : Reference b R fixed) (hV : Bornology.IsBounded V) (σ : H.RegionState V hV)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic*r)
    (hscale : r ≤ (MainScales.constants (n+1)).macroscopic*R)
    (deg : SphereDegree (Ambient (n+1)))
    (hσ : FiniteSource.IsExtendible hV σ (manuscriptConfigurations n deg micro r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    HasPhysicalQuantumHomotopyTransport A
      (fun p : BufferedRegion F (8*r) V =>
        TameRelativeStateFamily.stateSetWithAncilla F
          (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ)
          (8*r) (by linarith only [hr])
          (MainScales.constants_working_width_lt hr hscale) hr
          (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p.val)
      (fun p => (TameRelativeStateFamily.readout H F p.val).ancilla A) :=
  TameRelativeFiniteSource.hasPhysicalQuantumHomotopyTransport F hV σ hr hmicro hsmall hscale
    (finiteSource_isExtendible_standard_of_manuscript hσ) A τ

/-- T16, global relative transport, manuscript hypothesis
(source: `TameRelativeTransport.hasPhysicalQuantumHomotopyTransport`). -/
theorem relative_global_manuscript (F : Reference b R fixed) (data : BallData H R)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic*r)
    (hscale : r ≤ (MainScales.constants (n+1)).macroscopic*R)
    (deg : SphereDegree (Ambient (n+1)))
    (hdata : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg micro r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    HasPhysicalQuantumHomotopyTransport A
      (fun p : Region F =>
        TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
          (MainScales.constants_working_width_lt hr hscale) hr
          (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p)
      (fun p => (TameRelativeStateFamily.readout H F p).ancilla A) :=
  TameRelativeTransport.hasPhysicalQuantumHomotopyTransport F data hr hmicro hsmall hscale
    (isReferenceExtendible_standard_of_manuscript hdata) A τ

/-- T16, raw jointly smooth families, manuscript hypothesis
(source: `TameRelativeTransport.hasPhysicalQuantumHomotopyTransport_smoothFamily`). -/
theorem relative_smoothFamily_manuscript
    {X : Type uX} [TopologicalSpace X] [PreconnectedSpace X]
    {EP : Type uE} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type uH} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [ChartedSpace HP X] [IsManifold IP ∞ X]
    (F : Reference b R fixed) (data : BallData H R)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic*r)
    (hscale : r ≤ (MainScales.constants (n+1)).macroscopic*R)
    (deg : SphereDegree (Ambient (n+1)))
    (hdata : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg micro r))
    (f : X → ImmersedRegion (n+1) M N)
    (hb : ∀ x, (f x).boundary = b) (ht : ∀ x, (f x).IsTame R)
    (hf : ContMDiff (IP.prod (𝓡∂ (n+1))) (𝓡 (n+1)) ∞
      (fun z : X × M => (f z.1).map z.2))
    (x₀ : X) (hbase : f x₀ = F.base.f)
    (hfixed : ∀ x n, n ∈ fixed →
      (f x).map (b.inclusion n) = F.base.f.map (b.inclusion n))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    HasPhysicalQuantumHomotopyTransport A
      (fun x : X => TameRelativeStateFamily.stateSetWithAncilla F data (8*r)
        (by linarith only [hr]) (MainScales.constants_working_width_lt hr hscale) hr
        (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ
        (TameRelativeTransport.smoothFamily F f hb ht hf x₀ hbase hfixed x))
      (fun x => (TameRelativeStateFamily.readout H F
        (TameRelativeTransport.smoothFamily F f hb ht hf x₀ hbase hfixed x)).ancilla A) :=
  TameRelativeTransport.hasPhysicalQuantumHomotopyTransport_smoothFamily F data hr hmicro hsmall
    hscale (isReferenceExtendible_standard_of_manuscript hdata) f hb ht hf x₀ hbase hfixed A τ

end relative

end ExtendibilityPaper.ManuscriptFrontend

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.ManuscriptFrontend.standardScheduled_subset_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.isReferenceExtendible_standard_of_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.finiteSource_isExtendible_standard_of_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.main_isomorphism_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.buffered_isomorphism_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.family_isomorphism_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.smoothFamily_isomorphism_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.global_state_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.round_ball_unique_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.round_ball_unique_on_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.protected_transport_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.protected_transport_buffered_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.relative_isomorphism_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.relative_buffered_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.relative_finite_source_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.round_ball_unique_zero_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.round_ball_raw_unique_on_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.relative_global_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.relative_smoothFamily_manuscript] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

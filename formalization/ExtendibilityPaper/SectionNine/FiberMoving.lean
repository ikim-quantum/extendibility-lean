import ExtendibilityPaper.Quantum.TameSelectedTransportReadoutPath

/-! The Section 7 path channels act simultaneously on moving annular
vacuum constraints. Each readout has its own embedded completion and
its own physical reference host. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameSelectedQuantumChart
open FiniteSystem TameStateFamily TameSelectedTransportReadoutPath TameSelectedNearbyChannel
universe u v w vH wH uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {MH : Type vH} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type wH} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH]
variable [CompactSpace MH] [T2Space MH]
variable {b : SmoothBoundary d M N} {bH : SmoothBoundary d MH NH} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U X₀ : Set (Ambient d)}

variable {P : Type*} [TopologicalSpace P]
variable {f : Point bH R} {KH : Set NH} {hr : 0<r} {micro : ℝ}
variable {host : P → BufferedRelativePoint f KH (8*r) U} (hhost : Continuous host)
variable (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hmicro : 0<micro) (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R) (hKH : IsClopen KH)
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R := R) hU σ)
  (standardScheduledConfigurations d micro r))
variable (A : Type uA) [Fintype A] [DecidableEq A]
variable {ι : Type*} {K : ι → Set N} {X : ι → Set (Ambient d)}
variable (hK : ∀ i, IsClopen (K i)) (hX : ∀ i, Bornology.IsBounded (X i))
variable (hXU : ∀ i, X i ⊆ U)
variable (Y : ∀ i, Family (b := b) (H := H) (X₀ := X i) (hr := hr)
  (hw := MainScales.constants_working_width_lt hr hscale) host (K i))
variable (ref : ∀ i, QState (A × H.RegionBasis (X i) (hX i)))
variable (hm : ∀ i, (QChannel.traceLeft A _).mapState (ref i) =
  (H.restriction (hX i) hU (hXU i)).mapState σ)

/-- With two readouts this is the separate two-annulus condition. With a
single embedded readout on the disjoint union it prescribes the joint
density. No independence between different readouts is required. -/
def frozen (p : P) : StateSet (A × OriginalBasis (H := H) (host p).val) :=
  {ρ | ρ ∈ statesA (BallDataOn.ofFiniteState (R := R) hU σ) KH hr
    (MainScales.constants_working_width_lt hr hscale) (MainScales.constants_reference_le_data hr hscale)
    (host p).val A ∧ ∀ i, (Y i).Known (hX i) A (ref i) p ρ}

/-- An isomorphism between the actual endpoint fibers, using the unmodified
host path channel in both directions. -/
def comparison {p q : P} (γ : Path p q) :
    ChannelIso (frozen hU σ hscale A hX Y ref p) (frozen hU σ hscale A hX Y ref q) := by
  let data := BallDataOn.ofFiniteState (R := R) hU σ
  let T := TameSelectedTransport.bufferedTransportWithAncilla data f KH hr hmicro hsmall hscale hKH hdata A
  let Rγ := T.comparison (γ.map hhost)
  have preserves {z t : P} (k : Path z t)
      (ρ : QState (A × OriginalBasis (H := H) (host z).val))
      (hρ : ρ ∈ frozen hU σ hscale A hX Y ref z) :
      (T.comparison (k.map hhost)).forward.mapState ρ ∈ frozen hU σ hscale A hX Y ref t := by
    refine ⟨(T.comparison _).forward_mem ρ hρ.1,?_⟩
    intro i
    rw [TameSelectedTransport.bufferedTransportWithAncilla_forward]
    exact (Y i).path_reference hhost hU (hX i) (hXU i) σ hmicro hsmall hscale (hK i) hKH
      hdata k A (ref i) (hm i) ρ hρ.1 (hρ.2 i)
  refine ⟨Rγ.forward,Rγ.backward,preserves γ,?_,fun ρ hρ => Rγ.backward_forward ρ hρ.1,
    fun ρ hρ => Rγ.forward_backward ρ hρ.1⟩
  intro ρ hρ
  have hback := preserves γ.symm ρ hρ
  have he := congrArg (fun e => ((e : _ ≃ _) ⟨ρ,hρ.1⟩).val) (T.comparison_symm (γ.map hhost))
  change (T.comparison (γ.symm.map hhost)).forward.mapState ρ = Rγ.backward.mapState ρ at he
  exact he ▸ hback

/-- The unamplified fiber uses the actual reference marginals in the
physical enclosing region. Its members are density matrices on the host. -/
def physicalFrozen (p : P) : StateSet (OriginalBasis (H := H) (host p).val) :=
  {ρ | ρ ∈ states (BallDataOn.ofFiniteState (R := R) hU σ) KH hr
    (MainScales.constants_working_width_lt hr hscale) (MainScales.constants_reference_le_data hr hscale)
    (host p).val ∧ ∀ i, ((Y i).readout p).mapState ρ =
      ((Y i).reference (hX i) p).mapState ((H.restriction (hX i) hU (hXU i)).mapState σ)}

private theorem physicalFrozen_iff (p : P) (ρ : QState (OriginalBasis (H := H) (host p).val)) :
    ρ ∈ physicalFrozen hU σ hscale hX hXU Y p ↔
      (QChannel.addTrivialAncilla _).mapState ρ ∈ frozen hU σ hscale PUnit.{1} hX Y
        (fun i => (QChannel.addTrivialAncilla _).mapState ((H.restriction (hX i) hU (hXU i)).mapState σ)) p := by
  have he := TameSelectedStateFamily.mem_stateSet_iff_trivialAncilla
    (BallDataOn.ofFiniteState (R := R) hU σ) (8*r) (by linarith only [hr])
    (MainScales.constants_working_width_lt hr hscale) KH hr (MainScales.constants_reference_le_data hr hscale)
    (by linarith only [hr]) (host p).val ρ
  constructor
  · rintro ⟨hρ,hf⟩
    refine ⟨he.mp hρ,?_⟩
    intro i
    simp only [Family.Known,QChannel.ancilla_addTrivialAncilla_state,hf i]
  · rintro ⟨hρ,hf⟩
    refine ⟨he.mpr hρ,?_⟩
    intro i
    have h := hf i
    simp only [Family.Known,QChannel.ancilla_addTrivialAncilla_state] at h
    have hh := congrArg (QChannel.traceLeft PUnit.{1} _).mapState h
    simpa only [QChannel.traceLeft_addTrivialAncilla_state] using hh

/-- Proposition 9.5 for moving annular readouts equipped with the concrete
completed inclusions of Section 7. All selected references are transported
by the same physical path channel. -/
def physicalComparison {p q : P} (γ : Path p q) :
    ChannelIso (physicalFrozen hU σ hscale hX hXU Y p) (physicalFrozen hU σ hscale hX hXU Y q) := by
  let data := BallDataOn.ofFiniteState (R := R) hU σ
  let C := (TameSelectedTransport.bufferedTransport.{u,vH,wH,0} data f KH
    hr hmicro hsmall hscale hKH hdata).comparison (γ.map hhost)
  let ref₀ (i : ι) : QState (PUnit.{1} × H.RegionBasis (X i) (hX i)) :=
    (QChannel.addTrivialAncilla _).mapState ((H.restriction (hX i) hU (hXU i)).mapState σ)
  have hm₀ (i : ι) : (QChannel.traceLeft PUnit _).mapState (ref₀ i) =
      (H.restriction (hX i) hU (hXU i)).mapState σ := QChannel.traceLeft_addTrivialAncilla_state _
  let C₀ := comparison hhost hU σ hmicro hsmall hscale hKH hdata PUnit.{1} hK hX hXU Y ref₀ hm₀ γ
  refine ⟨C.forward,C.backward,?_,?_,fun ρ hρ => C.backward_forward ρ hρ.1,
    fun ρ hρ => C.forward_backward ρ hρ.1⟩
  · intro ρ hρ
    have h := C₀.forward_mem _ ((physicalFrozen_iff hU σ hscale hX hXU Y p ρ).mp hρ)
    change ((TameSelectedTransport.bufferedTransportWithAncilla data f KH hr hmicro hsmall hscale
      hKH hdata PUnit.{1}).comparison (γ.map hhost)).forward.mapState _ ∈ _ at h
    rw [TameSelectedTransport.bufferedTransportWithAncilla_forward,
      QChannel.ancilla_addTrivialAncilla_state] at h
    exact (physicalFrozen_iff hU σ hscale hX hXU Y q _).mpr h
  · intro ρ hρ
    have h := C₀.backward_mem _ ((physicalFrozen_iff hU σ hscale hX hXU Y q ρ).mp hρ)
    change ((TameSelectedTransport.bufferedTransportWithAncilla data f KH hr hmicro hsmall hscale
      hKH hdata PUnit.{1}).comparison (γ.map hhost)).backward.mapState _ ∈ _ at h
    rw [TameSelectedTransport.bufferedTransportWithAncilla_backward,
      QChannel.ancilla_addTrivialAncilla_state] at h
    exact (physicalFrozen_iff hU σ hscale hX hXU Y p _).mpr h

end ExtendibilityPaper.SectionNine.MovingAnnuli

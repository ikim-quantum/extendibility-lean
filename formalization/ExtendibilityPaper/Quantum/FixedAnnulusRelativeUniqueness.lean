import ExtendibilityPaper.Quantum.FixedAnnulusUniqueness
import ExtendibilityPaper.Quantum.RecoveryRelabel
import ExtendibilityPaper.SmoothRelativeTransport

/-!
# The actual closed-collar readout and annular reconstruction

An admitted geometric circuit from the literal closed fixed collar to the
entire visible source gives a physical recovery in the manuscript's original
occurrence coordinates. Relative transport carries the resulting uniqueness
back along any permitted path. Every spectator and every prescribed joint
collar density uses the same physical channels.

The long terminal collar circuit remains an explicit geometric premise.
These adapters do not assert that its construction, and hence the full
fixed-annulus corollary, has already been completed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.FixedAnnulusRelativeUniqueness
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open TameStateFamily TameCoreReadout ImmersedConstraints
universe u v w uA uX uE uH
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable (F : Reference b R fixed)

/-- Embed the complete fixed reference collar into the working completion,
changing only tensor coordinates and preserving physical occurrence labels. -/
def fixedToCompleted (p : Region F) (a : ℝ) (ha : 0≤a) (haR : a<R) :
    QChannel (TameRelativeStateFamily.FixedBasis H F)
      ((workingSource H p.val a ha haR).RegionBasis
        (WorkingCollar.original b a '' (Region.collar F p).region)) :=
  ((originalEmbedding (H:=H) a ha haR p.val).toTarget (Region.collar F p).region).comp
    (QChannel.reindex (TameRelativeStateFamily.basisEquiv H F p).symm)

/-- Exact closed-collar marginal identity, including the full joint spectator. -/
theorem fixedToCompleted_readout (p : Region F) (a : ℝ) (ha : 0≤a) (haR : a<R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p.val)) :
    ((fixedToCompleted (H:=H) F p a ha haR).ancilla A).mapState
      (((TameRelativeStateFamily.readout H F p).ancilla A).mapState ρ) =
    (((workingSource H p.val a ha haR).restriction
      (original_image_subset_visible a (Region.collar F p).region)).ancilla A).mapState
        (((fromOriginal a ha haR p.val).ancilla A).mapState ρ) := by
  rw [fixedToCompleted,TameRelativeStateFamily.readout,QChannel.mapState_ancilla_comp,
    QChannel.mapState_ancilla_comp,TameRelativeStateFamily.coordinates,
    QChannel.reindex_ancilla_symm_mapState]
  exact (QState.ext (originalSubsetReadout_toTarget_ancilla p.val a ha haR
    (Region.collar F p).region A ρ.val)).symm

section Terminal
variable {U : Set (Ambient d)} (data : BallDataOn H U R)
variable (p : Region F) (a : ℝ) (ha : 0≤a) (haR : a<R)
variable {r : ℝ} (hr : 0<r) (hrR : r≤R) (hwa : 2*r<a)
variable {Γ : Set (Configuration (Ambient d))}
variable {C : Geometry.Circuit (WorkingCollar.Completion b a)}
variable (hC : C.Transforms (WorkingCollar.original b a '' (Region.collar F p).region)
  (WorkingCollar.visibleRegion b a))
variable (hp : HasAdmittedRecipeProvenance (workingSource H p.val a ha haR)
  (U:=U) (R:=R) (WorkingCollar.selectedWitnessRegion b a fixed (2*r)) r Γ C)
variable (hdata : Admission.IsReferenceExtendible data Γ)
include hC hp hdata

/-- One channel from the actual reference collar reconstructs all admitted
original states. Its only quantum premise is raw local extendibility. -/
theorem exists_original_recovery_of_admittedCircuit :
    ∃ Φ : QChannel (TameRelativeStateFamily.FixedBasis H F) (OriginalBasis (H:=H) p.val),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A],
        ∀ ρ ∈ TameSelectedStateFamily.stateSetWithAncilla data a ha haR A fixed hr hrR hwa p.val,
          (Φ.ancilla A).mapState
            (((TameRelativeStateFamily.readout H F p).ancilla A).mapState ρ) = ρ := by
  let s := workingSource H p.val a ha haR
  obtain ⟨Φ,hΦ⟩ := FixedAnnulusUniqueness.exists_recovery_of_admittedCircuit s data hC hp
    (original_image_subset_visible a (Region.collar F p).region)
    (WorkingCollar.visibleRegion_subset_selectedWitnessRegion b a fixed (2*r)) hrR hdata
  refine ⟨(toOriginal a ha haR p.val).comp (Φ.comp (fixedToCompleted F p a ha haR)),?_⟩
  intro A _ _ ρ hρ
  rw [QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp,fixedToCompleted_readout]
  rw [hΦ A _ hρ]
  exact toOriginal_fromOriginal_ancilla a ha haR A p.val ρ

/-- Literal fixed-reference readout injectivity on the selected positive IC. -/
theorem fixed_readout_injOn_of_admittedCircuit (A : Type uA) [Fintype A] [DecidableEq A] :
    InjOn ((TameRelativeStateFamily.readout H F p).ancilla A).mapState
      (TameSelectedStateFamily.stateSetWithAncilla data a ha haR A fixed hr hrR hwa p.val) := by
  obtain ⟨Φ,hΦ⟩ := exists_original_recovery_of_admittedCircuit F data p a ha haR hr hrR hwa hC hp hdata
  intro ρ hρ σ hσ he
  exact (hΦ A ρ hρ).symm.trans ((congrArg (Φ.ancilla A).mapState he).trans (hΦ A σ hσ))

/-- At the reconstructed terminal region every prescribed joint closed-collar
state has at most one extension. Positivity comes from selected witnesses. -/
theorem relative_fiber_subsingleton_of_admittedCircuit
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    (TameRelativeStateFamily.stateSetWithAncilla F data a ha haR hr hrR hwa A τ p).Subsingleton := by
  intro ρ hρ σ hσ
  exact fixed_readout_injOn_of_admittedCircuit F data p a ha haR hr hrR hwa hC hp hdata A
    hρ.1 hσ.1 (hρ.2.trans hσ.2.symm)

end Terminal

section Transport
variable (data : BallData H R) {r micro : ℝ}
variable (hr : 0<r) (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
variable {p q : Region F}
variable {C : Geometry.Circuit (WorkingCollar.Completion b (8*r))}
variable (hC : C.Transforms (WorkingCollar.original b (8*r) '' (Region.collar F q).region)
  (WorkingCollar.visibleRegion b (8*r)))
variable (hp : HasAdmittedRecipeProvenance
  (workingSource H q.val (8*r) (by linarith only [hr])
    (MainScales.constants_working_width_lt hr hscale))
  (U:=univ) (R:=R) (WorkingCollar.selectedWitnessRegion b (8*r) fixed (2*r)) r
  (standardScheduledConfigurations d micro r) C)
include hmicro hsmall hdata hC hp

/-- The actual relative path isomorphism transfers the derived terminal
uniqueness to its starting fiber; no terminal quantum uniqueness is assumed. -/
theorem relative_fiber_subsingleton_along_path (γ : Path p q)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    (TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p).Subsingleton := by
  let e := (TameRelativeTransport.relativeTransport F data hr hmicro hsmall hscale hdata A τ).transport.comparison γ
  have hterminal := relative_fiber_subsingleton_of_admittedCircuit F data q (8*r)
    (by linarith only [hr]) (MainScales.constants_working_width_lt hr hscale) hr
    (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) hC hp hdata A τ
  intro ρ hρ σ hσ
  have he := hterminal (e.forward_mem ρ hρ) (e.forward_mem σ hσ)
  exact (e.backward_forward ρ hρ).symm.trans
    ((congrArg e.backward.mapState he).trans (e.backward_forward σ hσ))

/-- A positive compatible witness supplies nonemptiness, while the geometric
terminal circuit and actual relative path supply uniqueness. -/
theorem existsUnique_relative_state_along_path (γ : Path p q)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))
    (σ : QState (A × TameSelectedStateFamily.WitnessBasis (H:=H) (8*r)
      (by linarith only [hr]) (MainScales.constants_working_width_lt hr hscale) p.val fixed r))
    (hσ : σ ∈ TameSelectedStateFamily.witnessSetWithAncilla data (8*r)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hr.le)
      (MainScales.constants_working_width_lt hr hscale) A fixed r
      (MainScales.constants_reference_le_data hr hscale) p.val)
    (hτ : ((TameRelativeStateFamily.readout H F p).ancilla A).mapState
      (((TameSelectedStateFamily.witnessReadout (8*r) (by linarith only [hr])
        (MainScales.constants_working_width_lt hr hscale) fixed r p.val).ancilla A).mapState σ) = τ) :
    ∃! ρ, ρ ∈ TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p := by
  let ρ := ((TameSelectedStateFamily.witnessReadout (8*r) (by linarith only [hr])
    (MainScales.constants_working_width_lt hr hscale) fixed r p.val).ancilla A).mapState σ
  have hρ : ρ ∈ TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p :=
    (TameRelativeStateFamily.mem_stateSetWithAncilla_iff_witness F data (8*r)
      (by linarith only [hr]) (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p ρ).mpr
        ⟨σ,hσ,rfl,hτ⟩
  exact ⟨ρ,hρ,fun ψ hψ => relative_fiber_subsingleton_along_path F data hr hmicro hsmall
    hscale hdata hC hp γ A τ hψ hρ⟩

end Transport


section SmoothFamily
variable {X : Type uX} [TopologicalSpace X] [PreconnectedSpace X]
variable {EP : Type uE} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type uH} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable [ChartedSpace HP X] [IsManifold IP ∞ X]
variable (data : BallData H R) {r micro : ℝ}
variable (hr : 0<r) (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
variable (f : X → ImmersedRegion d M N)
variable (hb : ∀ x, (f x).boundary = b) (ht : ∀ x, (f x).IsTame R)
variable (hf : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
  (fun z : X × M => (f z.1).map z.2))
variable (x₀ : X) (hbase : f x₀ = F.base.f)
variable (hfixed : ∀ x n, n ∈ fixed →
  (f x).map (b.inclusion n) = F.base.f.map (b.inclusion n))
variable {x y : X}
variable {C : Geometry.Circuit (WorkingCollar.Completion b (8*r))}
variable (hC : C.Transforms (WorkingCollar.original b (8*r) ''
  (Region.collar F (TameRelativeTransport.smoothFamily F f hb ht hf x₀ hbase hfixed y)).region)
  (WorkingCollar.visibleRegion b (8*r)))
variable (hp : HasAdmittedRecipeProvenance
  (workingSource H (TameRelativeTransport.smoothFamily F f hb ht hf x₀ hbase hfixed y).val
    (8*r) (by linarith only [hr]) (MainScales.constants_working_width_lt hr hscale))
  (U:=univ) (R:=R) (WorkingCollar.selectedWitnessRegion b (8*r) fixed (2*r)) r
  (standardScheduledConfigurations d micro r) C)
include hmicro hsmall hdata hC hp

/-- Raw smooth boundary-stationary families inherit the uniqueness derived
at their reconstructed endpoint. The smooth relative lift is the existing one. -/
theorem smooth_fiber_subsingleton_along_path (γ : Path x y)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    (TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ
      (TameRelativeTransport.smoothFamily F f hb ht hf x₀ hbase hfixed x)).Subsingleton :=
  relative_fiber_subsingleton_along_path F data hr hmicro hsmall hscale hdata hC hp
    (γ.map (TameRelativeTransport.continuous_smoothFamily F f hb ht hf x₀ hbase hfixed)) A τ

/-- Any actual compatible initial density is the unique member of its
relative fiber. No uniqueness or recovery hypothesis is added. -/
theorem smooth_fiber_eq_singleton_along_path (γ : Path x y)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))
    (ρ : QState (A × OriginalBasis (H:=H)
      (TameRelativeTransport.smoothFamily F f hb ht hf x₀ hbase hfixed x).val))
    (hρ : ρ ∈ TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ
      (TameRelativeTransport.smoothFamily F f hb ht hf x₀ hbase hfixed x)) :
    TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ
      (TameRelativeTransport.smoothFamily F f hb ht hf x₀ hbase hfixed x) = {ρ} :=
  (smooth_fiber_subsingleton_along_path F data hr hmicro hsmall hscale hdata
    f hb ht hf x₀ hbase hfixed hC hp γ A τ).eq_singleton_of_mem hρ

end SmoothFamily

end ExtendibilityPaper.FixedAnnulusRelativeUniqueness

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.fixedToCompleted_readout,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.exists_original_recovery_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.fixed_readout_injOn_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.relative_fiber_subsingleton_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.relative_fiber_subsingleton_along_path,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.existsUnique_relative_state_along_path,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.smooth_fiber_subsingleton_along_path,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.smooth_fiber_eq_singleton_along_path] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

import ExtendibilityPaper.SectionNine.TraceRecovery
import ExtendibilityPaper.Quantum.PureReferenceRecovery

/-! # From low-information long bridges to a fixed exact bridge

The seed carries the outside Z and the reference marginal on AB. Recovering
C from B leaves ZA fixed and approximates ABC. A shortening channel can
therefore supply every patch on a fixed bridge if each patch factors through
one of those two readouts. The joint annulus factors through the fixed side.
-/

noncomputable section
open Matrix Filter Topology
namespace ExtendibilityPaper.SectionNine
open MarkovTensor ImmersedConstraints
variable {Z A B C L : Type*}
variable [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]

/-- Read ABC by removing the outside Z. -/
def removeOutside (Z A I : Type*) [Fintype Z] [DecidableEq Z]
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] : QChannel ((Z × A) × I) (A × I) :=
  amplifyLeft (QChannel.traceLeft Z A)

private theorem traceError_self (ρ : QState L) : traceError ρ.val ρ.val = 0 := by
  simp [traceError]

private theorem traceError_comm (ρ σ : QState L) : traceError ρ.val σ.val = traceError σ.val ρ.val := by
  let e := (Fintype.equivFin L).symm
  change traceNorm ((ρ.val - σ.val).submatrix e e) = _
  rw [← Recovery.traceNorm_neg]
  congr 1
  ext i j
  exact neg_sub _ _

/-- A protected readout after shortening is a channel of the untouched ZA
marginal alone. Its reference value is computed on the transported seed. -/
def ProtectedReadout (ω : QState ((Z × A) × B))
    (J : QChannel ((Z × A) × B × C) L) (r : QState L) : Prop :=
  ∃ K : QChannel (Z × A) L,
    J = K.comp (QChannel.traceRight (Z × A) (B × C)) ∧
    K.mapState ((QChannel.traceRight (Z × A) B).mapState ω) = r

/-- A readout on the shortened tube factors through ABC, and its reference is
obtained by shortening the physical reference density. -/
def TubeReadout (ρ : QState (A × B × C))
    (J : QChannel ((Z × A) × B × C) L) (r : QState L) : Prop :=
  ∃ K : QChannel (A × B × C) L,
    J = K.comp (removeOutside Z A (B × C)) ∧ K.mapState ρ = r

private theorem protected_exact (ω : QState ((Z × A) × B))
    (T : QChannel B (B × C)) (J : QChannel ((Z × A) × B × C) L) (r : QState L)
    (h : ProtectedReadout ω J r) :
    J.mapState ((T.ancilla (Z × A)).mapState ω) = r := by
  obtain ⟨K,rfl,hK⟩ := h
  rw [QChannel.mapState_comp]
  have htr : (QChannel.traceRight (Z × A) (B × C)).mapState
      ((T.ancilla (Z × A)).mapState ω) = (QChannel.traceRight (Z × A) B).mapState ω :=
    QState.ext (FiniteSystem.ancilla_traceRight T ω.val)
  rw [htr,hK]

variable {E : Type*} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem E} {P : Type*} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {U : Set E} {R r : ℝ} (data : BallDataOn H U R)
variable {W Wx A12 : Set P} (hW : W ⊆ Wx) (hr : r ≤ R) (hA : A12 ⊆ W) (σg : s.State)

/-- One long-bridge construction before choosing the recovery map. The
shortening channel is specified on the full extended host. Conditions on it
are checked by composing it with the actual ball restrictions. -/
structure HairpinReadouts (ρ : QState (A × B × C)) (ω : QState ((Z × A) × B)) where
  source_marginal : (removeOutside Z A B).mapState ω = marginalAB ρ
  shorten : QChannel ((Z × A) × B × C) (s.RegionBasis Wx)
  joint_annulus : ProtectedReadout ω ((s.restriction (hA.trans hW)).comp shorten)
    ((s.readout A12).mapState σg)
  patches : ∀ q : ReferenceQuery s U Wx R r,
    let J := (s.restriction q.patch_subset).comp shorten
    let ref := q.branch.reference data hr q.data_admitted
    ProtectedReadout ω J ref ∨ TubeReadout ρ J ref

/-- Each geometric hairpin produces an element of the approximate joint
bridge fiber. Its error depends only on the CMI of its physical reference. -/
theorem approximateSigma11_of_hairpin [Nonempty A] [Nonempty B] [Nonempty C]
    (ρ : QState (A × B × C)) (ω : QState ((Z × A) × B))
    (g : HairpinReadouts s data hW hr hA σg ρ ω) :
    (approximateSigma11 s data hW hr hA σg
      (2 * Real.sqrt (2 - 2 * Real.exp (-conditionalMutualInfo ρ / 2)))).Nonempty := by
  obtain ⟨T,hT⟩ := conditional_recovery_trace ρ
  let υ := (T.ancilla (Z × A)).mapState ω
  let τ := g.shorten.mapState υ
  have hrem : (removeOutside Z A (B × C)).mapState υ =
      (T.ancilla A).mapState (marginalAB ρ) := by
    rw [← g.source_marginal]
    exact (PureReferenceRecovery.ancilla_amplifyLeft (QChannel.traceLeft Z A) T ω).symm
  refine ⟨(s.restriction hW).mapState τ, τ, rfl, ?_, ?_⟩
  · intro q
    let J := (s.restriction q.patch_subset).comp g.shorten
    let ref := q.branch.reference data hr q.data_admitted
    change traceError (J.mapState υ).val ref.val ≤ _
    rcases g.patches q with h | ⟨K,hK,href⟩
    · rw [protected_exact ω T J ref h, traceError_self]
      positivity
    · change K.mapState ρ = ref at href
      change J = _ at hK
      rw [hK,QChannel.mapState_comp,hrem,← href,traceError_comm]
      exact hT _ K
  · rw [s.restriction_trans]
    change traceError (((s.restriction (hA.trans hW)).comp g.shorten).mapState υ).val _ ≤ _
    rw [protected_exact ω T _ _ g.joint_annulus, traceError_self]
    positivity

/-- Nonemptiness of the joint bridge fiber from a sequence of long hairpins.
The four tensor factors of each hairpin may vary independently with n. -/
theorem sigma11_nonempty_of_hairpins
    {Z A B C : ℕ → Type*}
    [∀ k, Fintype (Z k)] [∀ k, DecidableEq (Z k)]
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Nonempty (A k)]
    [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] [∀ k, Nonempty (B k)]
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)] [∀ k, Nonempty (C k)]
    (ρ : ∀ k, QState (A k × B k × C k)) (ω : ∀ k, QState ((Z k × A k) × B k))
    (g : ∀ k, HairpinReadouts s data hW hr hA σg (ρ k) (ω k))
    (hI : Tendsto (fun k => conditionalMutualInfo (ρ k)) atTop (𝓝 0)) :
    (Sigma11 s data W Wx A12 hA hW σg r hr).Nonempty := by
  apply sigma11_nonempty_of_approximate s data hW hr hA σg _
    _ (fun k => approximateSigma11_of_hairpin s data hW hr hA σg _ _ (g k))
  have hc : Continuous (fun x : ℝ => 2 * Real.sqrt (2 - 2 * Real.exp (-x / 2))) := by fun_prop
  have h := (hc.tendsto 0).comp hI
  simpa [Function.comp_def] using h

end ExtendibilityPaper.SectionNine

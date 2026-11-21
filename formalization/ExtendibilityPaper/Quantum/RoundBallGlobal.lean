import ExtendibilityPaper.Quantum.RoundBallPhysical
import ExtendibilityPaper.Quantum.GlobalState

/-!
# A global physical state from positive round witnesses

Round uniqueness supplies equality of the inner marginals of any two
consistent outer witnesses. A common larger positive witness then makes
every finite physical marginal independent of its enclosing ball. The
resulting global state is unique among states with the given reference-ball
marginals. Compatibility of the supplied round witnesses is not assumed.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper

open FiniteSystem

universe u

namespace GlobalState

variable {E : Type*} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem E} {dataR : ℝ}

/-- A global state has the prescribed complete reference-ball marginals. -/
def ConsistentWithBallData (σ : GlobalState H.siteBasis) (data : BallData H dataR)
    (r : ℝ) (hrR : r ≤ dataR) : Prop :=
  ∀ c, σ.state (H.regionSites (ball c r) isBounded_ball) =
    data.reference r hrR c (subset_univ _)

end GlobalState

namespace RoundBallGlobal

open Geometry Geometry.MicroRecipe RoundBallPhysical

variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {dataR r : ℝ} (data : BallData H dataR) (center : Ambient d)
variable (hrR : r ≤ dataR)

/-- The finite input used in the assembly proof. Its uniqueness field will
be supplied by the actual round-ball uniqueness theorem. -/
structure RoundFamily where
  state : ∀ S : ℝ, r ≤ S → H.RegionState (ball center (S + 2*r)) isBounded_ball
  consistent : ∀ S (hS : r ≤ S),
    IsConsistent data r hrR isBounded_ball (state S hS)
  inner_unique : ∀ S (_hS : r ≤ S)
    (ρ : H.RegionState (ball center (S + 2*r)) isBounded_ball),
    IsConsistent data r hrR isBounded_ball ρ →
    ∀ (τ : H.RegionState (ball center (S + 2*r)) isBounded_ball),
    IsConsistent data r hrR isBounded_ball τ →
    ∀ (hinner : ball center S ⊆ ball center (S + 2*r)),
    (H.restriction isBounded_ball isBounded_ball hinner).mapState ρ =
      (H.restriction isBounded_ball isBounded_ball hinner).mapState τ

namespace RoundFamily

omit [NeZero d]

variable {data center hrR} (F : RoundFamily data center hrR) (hr : 0 < r)

private theorem inner_subset_outer (hr : 0 < r) (S : ℝ) :
    ball center S ⊆ ball center (S + 2*r) := ball_subset_ball (by linarith)

/-- A finite physical target read from one positive round witness. -/
def finiteMarginal (S : ℝ) (hS : r ≤ S) (t : Finset H.Site)
    (ht : t ⊆ H.regionSites (ball center S) isBounded_ball) :
    QState (Basis H.siteBasis t) :=
  restrictState (H := H.siteBasis) ht
    ((H.restriction isBounded_ball isBounded_ball (inner_subset_outer hr S)).mapState
      (F.state S hS))

theorem finiteMarginal_eq_of_le {S T : ℝ} (hS : r ≤ S) (hT : r ≤ T) (hST : S ≤ T)
    (t : Finset H.Site)
    (htS : t ⊆ H.regionSites (ball center S) isBounded_ball)
    (htT : t ⊆ H.regionSites (ball center T) isBounded_ball) :
    F.finiteMarginal hr S hS t htS = F.finiteMarginal hr T hT t htT := by
  let houter : ball center (S+2*r) ⊆ ball center (T+2*r) :=
    ball_subset_ball (by linarith)
  let τ := (H.restriction isBounded_ball isBounded_ball houter).mapState (F.state T hT)
  have hτ : IsConsistent data r hrR isBounded_ball τ :=
    (F.consistent T hT).restrict houter
  have he := F.inner_unique S hS (F.state S hS) (F.consistent S hS) τ hτ
    (inner_subset_outer hr S)
  unfold finiteMarginal
  rw [he]
  change restrictState (H := H.siteBasis) htS
      (restrictState (H := H.siteBasis) _ (restrictState (H := H.siteBasis) _ (F.state T hT))) =
    restrictState (H := H.siteBasis) htT (restrictState (H := H.siteBasis) _ (F.state T hT))
  simp only [restrictState_trans]

/-- A common larger actual witness removes the choice of enclosing radius. -/
theorem finiteMarginal_independent (S T : ℝ) (hS : r ≤ S) (hT : r ≤ T)
    (t : Finset H.Site)
    (htS : t ⊆ H.regionSites (ball center S) isBounded_ball)
    (htT : t ⊆ H.regionSites (ball center T) isBounded_ball) :
    F.finiteMarginal hr S hS t htS = F.finiteMarginal hr T hT t htT := by
  let L := max S T
  have hL : r ≤ L := hS.trans (le_max_left _ _)
  have htL : t ⊆ H.regionSites (ball center L) isBounded_ball :=
    htS.trans (H.regionSites_mono isBounded_ball isBounded_ball
      (ball_subset_ball (le_max_left _ _)))
  exact (F.finiteMarginal_eq_of_le hr hS hL (le_max_left _ _) t htS htL).trans
    (F.finiteMarginal_eq_of_le hr hT hL (le_max_right _ _) t htT htL).symm

/-- A deliberately simple radius enclosing every site of a finite target. -/
def enclosureRadius (center : Ambient d) (r : ℝ) (t : Finset H.Site) : ℝ :=
  r + 1 + ∑ i ∈ t, dist (H.position i) center

theorem le_enclosureRadius (center : Ambient d) (r : ℝ) (t : Finset H.Site) :
    r ≤ enclosureRadius (H := H) center r t := by
  have hsum : 0 ≤ ∑ i ∈ t, dist (H.position i) center :=
    Finset.sum_nonneg (fun _ _ => dist_nonneg)
  unfold enclosureRadius
  linarith

theorem subset_enclosure (hr : 0 < r) (t : Finset H.Site) :
    t ⊆ H.regionSites (ball center (enclosureRadius (H := H) center r t)) isBounded_ball := by
  intro i hi
  apply (H.mem_regionSites _ _ _).mpr
  change dist (H.position i) center < _
  have hle := Finset.single_le_sum (fun j (_ : j ∈ t) =>
    (dist_nonneg : 0 ≤ dist (H.position j) center)) hi
  unfold enclosureRadius
  linarith

def marginal (t : Finset H.Site) : QState (Basis H.siteBasis t) :=
  F.finiteMarginal hr (enclosureRadius (H := H) center r t) (le_enclosureRadius center r t)
    t (subset_enclosure hr t)

theorem marginal_eq (t : Finset H.Site) (S : ℝ) (hS : r ≤ S)
    (ht : t ⊆ H.regionSites (ball center S) isBounded_ball) :
    F.marginal hr t = F.finiteMarginal hr S hS t ht :=
  F.finiteMarginal_independent hr _ S (le_enclosureRadius center r t) hS
    t (subset_enclosure hr t) ht

theorem marginal_consistent {s t : Finset H.Site} (h : t ⊆ s) :
    restrictState (H := H.siteBasis) h (F.marginal hr s) = F.marginal hr t := by
  rw [F.marginal_eq hr t (enclosureRadius (H := H) center r s)
    (le_enclosureRadius center r s) (h.trans (subset_enclosure hr s))]
  exact restrictState_trans _ _ _

/-- All finite marginals of the global state, with compatibility proved. -/
def toGlobalState : GlobalState H.siteBasis where
  state := F.marginal hr
  consistent := F.marginal_consistent hr

theorem toGlobalState_consistent :
    (F.toGlobalState hr).ConsistentWithBallData data r hrR := by
  intro c
  let S := r + dist c center + 1
  have hS : r ≤ S := by dsimp [S]; linarith [dist_nonneg (x := c) (y := center)]
  have hball : ball c r ⊆ ball center S := ball_subset_ball' (by dsimp [S]; linarith)
  have ht := H.regionSites_mono isBounded_ball isBounded_ball hball
  change F.marginal hr _ = _
  rw [F.marginal_eq hr _ S hS ht]
  change restrictState (H := H.siteBasis) ht (restrictState (H := H.siteBasis) _ (F.state S hS)) = _
  rw [restrictState_trans]
  exact F.consistent S hS c (hball.trans (inner_subset_outer hr S))

theorem global_unique (σ : GlobalState H.siteBasis)
    (hσ : σ.ConsistentWithBallData data r hrR) : σ = F.toGlobalState hr := by
  apply GlobalState.ext
  intro t
  let S := enclosureRadius (H := H) center r t
  have hS : r ≤ S := le_enclosureRadius center r t
  let τ := σ.state (H.regionSites (ball center (S+2*r)) isBounded_ball)
  have hτ : IsConsistent data r hrR isBounded_ball τ := by
    intro c hcb
    change restrictState (H := H.siteBasis) (H.regionSites_mono isBounded_ball isBounded_ball hcb) (σ.state _) = _
    rw [σ.consistent]
    exact hσ c
  have he := F.inner_unique S hS τ hτ (F.state S hS) (F.consistent S hS)
    (inner_subset_outer hr S)
  have hh := congrArg (restrictState (H := H.siteBasis) (subset_enclosure hr t)) he
  change restrictState (H := H.siteBasis) _ (restrictState (H := H.siteBasis) _ (σ.state _)) = F.marginal hr t at hh
  rw [restrictState_trans, σ.consistent] at hh
  exact hh

include F hr in
theorem exists_unique_global :
    ∃! σ : GlobalState H.siteBasis, σ.ConsistentWithBallData data r hrR :=
  ⟨F.toGlobalState hr, F.toGlobalState_consistent hr,
    fun σ hσ => F.global_unique hr σ hσ⟩

end RoundFamily

/-- T2 assembly from actual positive round witnesses at one fixed center.
Round uniqueness discharges the finite uniqueness input; the witnesses need
not have been chosen compatibly. -/
theorem exists_unique_consistent (hr : 0 < r) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hnonempty : ∀ S (hS : r ≤ S),
      (RoundBallStateFamily.witnessSet data center S r hr hS hrR).Nonempty) :
    ∃! σ : GlobalState H.siteBasis, σ.ConsistentWithBallData data r hrR := by
  have hex S (hS : r ≤ S) :=
    exists_consistent_of_witness_nonempty data center S r hr hS hrR (hnonempty S hS)
  let F : RoundFamily data center hrR := {
    state := fun S hS => (hex S hS).choose
    consistent := fun S hS => (hex S hS).choose_spec
    inner_unique := fun S hS ρ hρ τ hτ _ =>
      inner_restriction_eq data center S r hr hS hrR hmicro hmicroMax hdata ρ hρ τ hτ }
  exact F.exists_unique_global hr

end RoundBallGlobal
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.RoundBallGlobal.RoundFamily.finiteMarginal_independent,
      ``ExtendibilityPaper.RoundBallGlobal.RoundFamily.toGlobalState,
      ``ExtendibilityPaper.RoundBallGlobal.RoundFamily.toGlobalState_consistent,
      ``ExtendibilityPaper.RoundBallGlobal.RoundFamily.global_unique,
      ``ExtendibilityPaper.RoundBallGlobal.exists_unique_consistent] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

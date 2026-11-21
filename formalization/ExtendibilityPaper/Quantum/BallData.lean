import ExtendibilityPaper.Quantum.AmbientSystem
import ExtendibilityPaper.Quantum.GlobalState

/-!
# Local data on admitted physical balls

The input consists only of positive normalized states on radius-`R` open
balls admitted in a physical domain, agreeing on each full joint overlap.
No global witness is part of the input. Smaller reference regions are
obtained by actual partial traces. Their admission always remembers an
admitted original data ball; shrinking the radius does not enlarge the
domain of the supplied data.
-/

noncomputable section

namespace ExtendibilityPaper

universe u v

variable {E : Type u} [MetricSpace E] [ProperSpace E]

omit [ProperSpace E] in
theorem ballOverlap_bounded (c d : E) (r q : ℝ) :
    Bornology.IsBounded (Metric.ball c r ∩ Metric.ball d q) :=
  Metric.isBounded_ball.subset Set.inter_subset_left

/-- Pairwise consistent density matrices on every data ball lying in `U`.
The consistency equation is on the full joint overlap, not separate site marginals. -/
structure BallDataOn (H : AmbientSpinSystem.{u,v} E) (U : Set E) (R : ℝ) where
  state : ∀ (c : E), Metric.ball c R ⊆ U →
    H.RegionState (Metric.ball c R) Metric.isBounded_ball
  overlap : ∀ (c d : E) (hc : Metric.ball c R ⊆ U) (hd : Metric.ball d R ⊆ U),
    (H.restriction (ballOverlap_bounded c d R R) Metric.isBounded_ball
      Set.inter_subset_left).mapState (state c hc) =
    (H.restriction (ballOverlap_bounded c d R R) Metric.isBounded_ball
      Set.inter_subset_right).mapState (state d hd)

/-- Unrestricted local ball data in the entire ambient space. -/
abbrev BallData (H : AmbientSpinSystem.{u,v} E) (R : ℝ) :=
  BallDataOn H Set.univ R

namespace BallDataOn

open FiniteSystem

variable {H : AmbientSpinSystem.{u,v} E} {U : Set E} {R : ℝ}
variable (data : BallDataOn H U R)

/-- A marginal on any finite target contained in one admitted data ball. -/
def finiteMarginal (t : Finset H.Site) (c : E) (hc : Metric.ball c R ⊆ U)
    (ht : t ⊆ H.regionSites (Metric.ball c R) Metric.isBounded_ball) :
    QState (Basis H.siteBasis t) :=
  restrictState (H := H.siteBasis) ht (data.state c hc)

/-- Full overlap consistency makes every contained finite marginal independent
of the admitted enclosing data ball. -/
theorem finiteMarginal_independent (t : Finset H.Site) (c d : E)
    (hc : Metric.ball c R ⊆ U) (hd : Metric.ball d R ⊆ U)
    (htc : t ⊆ H.regionSites (Metric.ball c R) Metric.isBounded_ball)
    (htd : t ⊆ H.regionSites (Metric.ball d R) Metric.isBounded_ball) :
    data.finiteMarginal t c hc htc = data.finiteMarginal t d hd htd := by
  let o := H.regionSites (Metric.ball c R ∩ Metric.ball d R) (ballOverlap_bounded c d R R)
  have hto : t ⊆ o := by
    intro i hi
    apply (H.mem_regionSites _ _ i).mpr
    exact ⟨(H.mem_regionSites _ _ i).mp (htc hi), (H.mem_regionSites _ _ i).mp (htd hi)⟩
  have hoc : o ⊆ H.regionSites (Metric.ball c R) Metric.isBounded_ball :=
    H.regionSites_mono _ _ Set.inter_subset_left
  have hod : o ⊆ H.regionSites (Metric.ball d R) Metric.isBounded_ball :=
    H.regionSites_mono _ _ Set.inter_subset_right
  have hov : restrictState (H := H.siteBasis) hoc (data.state c hc) =
      restrictState (H := H.siteBasis) hod (data.state d hd) :=
    data.overlap c d hc hd
  have hh := congrArg (restrictState (H := H.siteBasis) hto) hov
  simpa only [restrictState_trans, finiteMarginal] using hh

/-- A bounded-region reference is a literal restriction of an admitted data ball. -/
def regionReference (V : Set E) (hV : Bornology.IsBounded V) (c : E)
    (hc : Metric.ball c R ⊆ U) (hVc : V ⊆ Metric.ball c R) : H.RegionState V hV :=
  (H.restriction hV Metric.isBounded_ball hVc).mapState (data.state c hc)

theorem regionReference_independent (V : Set E) (hV : Bornology.IsBounded V) (c d : E)
    (hc : Metric.ball c R ⊆ U) (hd : Metric.ball d R ⊆ U)
    (hVc : V ⊆ Metric.ball c R) (hVd : V ⊆ Metric.ball d R) :
    data.regionReference V hV c hc hVc = data.regionReference V hV d hd hVd :=
  data.finiteMarginal_independent (H.regionSites V hV) c d hc hd
    (H.regionSites_mono hV Metric.isBounded_ball hVc)
    (H.regionSites_mono hV Metric.isBounded_ball hVd)

/-- References are compatible under every further bounded-region restriction. -/
theorem regionReference_restrict {V W : Set E} (hV : Bornology.IsBounded V)
    (hW : Bornology.IsBounded W) (hVW : V ⊆ W) (c : E)
    (hc : Metric.ball c R ⊆ U) (hWc : W ⊆ Metric.ball c R) :
    (H.restriction hV hW hVW).mapState (data.regionReference W hW c hc hWc) =
      data.regionReference V hV c hc (hVW.trans hWc) :=
  H.restriction_trans hV hW Metric.isBounded_ball hVW hWc (data.state c hc)

/-- Radius-`r` concentric reference, preserving admission at the original data radius `R`. -/
def reference (r : ℝ) (hr : r ≤ R) (c : E) (hc : Metric.ball c R ⊆ U) :
    H.RegionState (Metric.ball c r) Metric.isBounded_ball :=
  data.regionReference (Metric.ball c r) Metric.isBounded_ball c hc (Metric.ball_subset_ball hr)

@[simp] theorem reference_self (c : E) (hc : Metric.ball c R ⊆ U) :
    data.reference R le_rfl c hc = data.state c hc := by
  exact restrictState_self (H := H.siteBasis) (data.state c hc)

omit [ProperSpace E] in
/-- References at smaller radii remain inside the explicitly admitted physical domain. -/
theorem reference_admitted {r : ℝ} (hr : r ≤ R) {c : E} (hc : Metric.ball c R ⊆ U) :
    Metric.ball c r ⊆ U := (Metric.ball_subset_ball hr).trans hc

/-- Concentric reference states agree under further radius restriction. -/
theorem reference_restrict {r q : ℝ} (hrq : r ≤ q) (hq : q ≤ R) (c : E)
    (hc : Metric.ball c R ⊆ U) :
    (H.restriction Metric.isBounded_ball Metric.isBounded_ball
      (Metric.ball_subset_ball hrq)).mapState (data.reference q hq c hc) =
      data.reference r (hrq.trans hq) c hc :=
  data.regionReference_restrict Metric.isBounded_ball Metric.isBounded_ball
    (Metric.ball_subset_ball hrq) c hc (Metric.ball_subset_ball hq)

/-- Smaller reference balls retain consistency on their full joint overlap,
even when their radii differ. Both original data-ball admissions remain explicit. -/
theorem reference_overlap {r q : ℝ} (hr : r ≤ R) (hq : q ≤ R) (c d : E)
    (hc : Metric.ball c R ⊆ U) (hd : Metric.ball d R ⊆ U) :
    (H.restriction (ballOverlap_bounded c d r q) Metric.isBounded_ball
      Set.inter_subset_left).mapState (data.reference r hr c hc) =
    (H.restriction (ballOverlap_bounded c d r q) Metric.isBounded_ball
      Set.inter_subset_right).mapState (data.reference q hq d hd) := by
  change (H.restriction _ _ _).mapState (data.regionReference _ _ _ _ _) =
    (H.restriction _ _ _).mapState (data.regionReference _ _ _ _ _)
  rw [data.regionReference_restrict, data.regionReference_restrict]
  exact data.regionReference_independent _ _ c d hc hd _ _

/-- Restricting the physical domain retains exactly those data balls still admitted. -/
def restrictDomain (V : Set E) (hVU : V ⊆ U) : BallDataOn H V R where
  state c hc := data.state c (hc.trans hVU)
  overlap c d hc hd := data.overlap c d (hc.trans hVU) (hd.trans hVU)

/-- Existing global states induce local ball data. This is not an existence
assumption on arbitrary ball data. -/
def ofGlobalState (σ : GlobalState H.siteBasis) : BallDataOn H U R where
  state c _hc := σ.state (H.regionSites (Metric.ball c R) Metric.isBounded_ball)
  overlap c d _hc _hd := by
    exact (σ.consistent (H.regionSites_mono (ballOverlap_bounded c d R R)
      Metric.isBounded_ball Set.inter_subset_left)).trans
      (σ.consistent (H.regionSites_mono (ballOverlap_bounded c d R R)
        Metric.isBounded_ball Set.inter_subset_right)).symm

theorem ofGlobalState_finiteMarginal (σ : GlobalState H.siteBasis)
    (t : Finset H.Site) (c : E) (hc : Metric.ball c R ⊆ U)
    (ht : t ⊆ H.regionSites (Metric.ball c R) Metric.isBounded_ball) :
    (ofGlobalState (U := U) (R := R) σ).finiteMarginal t c hc ht = σ.state t :=
  σ.consistent ht

end BallDataOn

end ExtendibilityPaper

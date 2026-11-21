import ExtendibilityPaper.Quantum.MergingFromBridge
import ExtendibilityPaper.Quantum.RecoveryRelabel
import ExtendibilityPaper.Recovery.ChannelCompactness

/-! # Approximate and exact bridge fibers

A single compactness argument on the fixed *outer* bridge recovers all local
reference equations, even when the set of admitted ball sections is infinite.
The geometric production of the approximants is a separate step.
-/

noncomputable section
open Matrix Filter Topology
namespace ExtendibilityPaper.SectionNine

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The trace norm of the difference, in finite matrix coordinates. -/
def traceError (X Y : Operator B) : ℝ :=
  let e := (Fintype.equivFin B).symm
  traceNorm ((X - Y).submatrix e e)

private theorem continuous_traceError (Y : Operator B) :
    Continuous (fun X => traceError X Y) :=
  Recovery.continuous_traceNorm.comp
    (Continuous.matrix_submatrix (continuous_id.sub continuous_const) _ _)

private theorem eq_of_traceError_eq_zero {X Y : Operator B} (h : traceError X Y = 0) :
    X = Y := by
  let e := Fintype.equivFin B
  have z := (traceNorm_eq_zero_iff _).mp h
  apply sub_eq_zero.mp
  ext i j
  have hij := congrFun (congrFun z (e i)) (e j)
  simpa [Matrix.submatrix_apply, e] using hij

/-- Compactness of normalized positive finite matrices in arbitrary finite labels. -/
theorem exists_state_subsequence (ρ : ℕ → QState A) :
    ∃ σ : QState A, ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun n => (ρ (f n)).val) atTop (𝓝 σ.val) := by
  let e := Fintype.equivFin A
  let u := fun n => ((QChannel.reindex e).mapState (ρ n)).val
  have hu : ∀ n, u n ∈ densityMatrices (Fintype.card A) := fun n =>
    ⟨((QChannel.reindex e).mapState (ρ n)).positive,
     ((QChannel.reindex e).mapState (ρ n)).trace_one⟩
  have : FirstCountableTopology (Operator (Fin (Fintype.card A))) := by
    change FirstCountableTopology (Fin (Fintype.card A) → Fin (Fintype.card A) → ℂ)
    infer_instance
  obtain ⟨X,hX,f,hf,hlim⟩ := densityMatrices_isCompact.tendsto_subseq hu
  let τ : QState (Fin (Fintype.card A)) := ⟨X,hX.1,hX.2⟩
  refine ⟨(QChannel.reindex e.symm).mapState τ, f, hf, ?_⟩
  have h := ((QChannel.reindex e.symm).toLinearMap.continuous_of_finiteDimensional.tendsto X).comp hlim
  change Tendsto (fun n => ((QChannel.reindex e.symm).mapState
    ((QChannel.reindex e).mapState (ρ (f n)))).val) _ _ at h
  simp only [QChannel.reindex_symm_mapState] at h
  exact h

private theorem marginal_eq_of_approx {ρ : ℕ → QState A} {σ : QState A}
    {ε : ℕ → ℝ} {f : ℕ → ℕ} (hε : Tendsto ε atTop (𝓝 0))
    (hf : StrictMono f) (hlim : Tendsto (fun n => (ρ (f n)).val) atTop (𝓝 σ.val))
    (T : QChannel A B) (ω : QState B)
    (h : ∀ n, traceError (T.mapState (ρ n)).val ω.val ≤ ε n) :
    T.mapState σ = ω := by
  apply QState.ext
  apply eq_of_traceError_eq_zero
  have hcont := (continuous_traceError ω.val).comp T.toLinearMap.continuous_of_finiteDimensional
  have hle : traceError (T.mapState σ).val ω.val ≤ 0 :=
    le_of_tendsto_of_tendsto' ((hcont.tendsto _).comp hlim)
      (hε.comp hf.tendsto_atTop) (fun n => h (f n))
  exact le_antisymm hle (traceNorm_nonneg _)

open ImmersedConstraints
universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {U : Set E} {R r : ℝ} (data : BallDataOn H U R)
variable {W Wx A₁ A₂ : Set P} (hW : W ⊆ Wx) (hr : r ≤ R)

/-- The two *individual* annular vacuum conditions. -/
def SigmaSeparate (h₁ : A₁ ⊆ W) (h₂ : A₂ ⊆ W) (σg : s.State) : Set (s.RegionState W) :=
  {ω | ω ∈ informationConvexOn s data W Wx hW r hr ∧
    (s.restriction h₁).mapState ω = (s.readout A₁).mapState σg ∧
    (s.restriction h₂).mapState ω = (s.readout A₂).mapState σg}

theorem sigma11_subset_separate (h₁ : A₁ ⊆ W) (h₂ : A₂ ⊆ W) (σg : s.State) :
    Sigma11 s data W Wx (A₁ ∪ A₂) (Set.union_subset h₁ h₂) hW σg r hr ⊆
      SigmaSeparate s data hW hr h₁ h₂ σg := by
  rintro ω ⟨hω, hj⟩
  have restrict {Z : Set P} (hZ : Z ⊆ A₁ ∪ A₂) :
      (s.restriction (hZ.trans (Set.union_subset h₁ h₂))).mapState ω =
        (s.readout Z).mapState σg := by
    rw [← s.restriction_trans hZ (Set.union_subset h₁ h₂) ω, hj, s.restriction_readout]
  exact ⟨hω, restrict Set.subset_union_left, restrict Set.subset_union_right⟩

variable {A12 : Set P} (hA : A12 ⊆ W)

/-- Definition `def:approximate_ic` with the joint annular vacuum test. -/
def approximateSigma11 (σg : s.State) (ε : ℝ) : Set (s.RegionState W) :=
  {ω | ∃ ρ : s.RegionState Wx, (s.restriction hW).mapState ρ = ω ∧
    (∀ q : ReferenceQuery s U Wx R r,
      traceError ((s.restriction q.patch_subset).mapState ρ).val
        (q.branch.reference data hr q.data_admitted).val ≤ ε) ∧
    traceError ((s.restriction hA).mapState ω).val ((s.readout A12).mapState σg).val ≤ ε}

/-- The compactness step of `thm:bridge_nonempty`. Each approximate visible
state may use a different outer witness. -/
theorem sigma11_nonempty_of_approximate (σg : s.State) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, (approximateSigma11 s data hW hr hA σg (ε n)).Nonempty) :
    (Sigma11 s data W Wx A12 hA hW σg r hr).Nonempty := by
  choose ω hω using h
  choose ρ hρω hlocal hjoint using hω
  obtain ⟨τ,f,hf,ht⟩ := exists_state_subsequence ρ
  refine ⟨(s.restriction hW).mapState τ, ⟨τ, ?_, rfl⟩, ?_⟩
  · intro q
    exact marginal_eq_of_approx hε hf ht _ _ (fun n => hlocal n q)
  · rw [s.restriction_trans]
    apply marginal_eq_of_approx hε hf ht
    intro n
    simpa only [← hρω n, s.restriction_trans] using hjoint n

end ExtendibilityPaper.SectionNine

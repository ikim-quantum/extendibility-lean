import ExtendibilityPaper.Quantum.TameCollarReconstruction
import ExtendibilityPaper.Quantum.TameStateFamilyWidth
import ExtendibilityPaper.Geometry.WorkingCollarDeepCut

/-! Literal partial traces to a core of the original source, independent
of any attached working collar width. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameCoreReadout
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe TameStateFamily ImmersedConstraints FiniteSystem
universe u v w

private theorem restriction_reindex_cast
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : α → Type*) (K : β → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
    [∀i,Fintype (K i)] [∀i,DecidableEq (K i)]
    {s s' a : Finset α} {t t' b : Finset β}
    (hs : s = s') (ht : t = t') (ha : a ⊆ s) (hb : b ⊆ t)
    (e : Basis H s ≃ Basis K t) (e₀ : Basis H a ≃ Basis K b)
    (hnat : ∀ X : Operator (Basis H s),
      (restriction (H:=K) hb).toLinearMap ((QChannel.reindex e).toLinearMap X) =
        (QChannel.reindex e₀).toLinearMap ((restriction (H:=H) ha).toLinearMap X))
    (X : Operator (Basis H s')) :
    (restriction (H:=K) (ht ▸ hb)).toLinearMap
        ((QChannel.reindex (cast (by rw [hs,ht]) e)).toLinearMap X) =
      (QChannel.reindex e₀).toLinearMap ((restriction (H:=H) (hs ▸ ha)).toLinearMap X) := by
  cases hs
  cases ht
  exact hnat X

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- Restrict the original occurrence state to an actual source subset.
The only coordinate change inserts the full finite occurrence index. -/
def originalSubsetReadout (p : Point b R) (K : Set M) :
    QChannel (OriginalBasis (H:=H) p) ((originalSource H p).RegionBasis K) :=
  ((originalSource H p).readout K).comp
    (QChannel.reindex (originalSource H p).fullBasisEquiv.symm)

abbrev CoreBasis (p : Point b R) (k : ℝ) :=
  (originalSource H p).RegionBasis (WorkingCollar.deepOriginal p.collar k)

def coreReadout (p : Point b R) (k : ℝ) :
    QChannel (OriginalBasis (H:=H) p) (CoreBasis (H:=H) p k) :=
  originalSubsetReadout p (WorkingCollar.deepOriginal p.collar k)

theorem original_image_subset_visible (a : ℝ) (K : Set M) :
    WorkingCollar.original b a '' K ⊆ WorkingCollar.visibleRegion b a := by
  rintro z ⟨x,hx,rfl⟩
  exact ⟨x,rfl⟩

/-- Original-source restriction commutes with the actual occurrence
embedding in every working collar, on every operator. -/
theorem originalSubsetReadout_toTarget (p : Point b R) (a : ℝ)
    (ha : 0 ≤ a) (haR : a < R) (K : Set M) (X : Operator (OriginalBasis (H:=H) p)) :
    ((workingSource H p a ha haR).restriction (original_image_subset_visible a K)).toLinearMap
      ((fromOriginal a ha haR p).toLinearMap X) =
      ((originalEmbedding (H:=H) a ha haR p).toTarget K).toLinearMap
        ((originalSubsetReadout p K).toLinearMap X) := by
  let s := originalSource H p
  let t := workingSource H p a ha haR
  let e := originalEmbedding (H:=H) a ha haR p
  have h := restriction_reindex_cast s.localBasis t.localBasis
    s.regionSites_univ (congrArg t.regionSites (Set.image_univ (f:=e.map)))
    (s.regionSites_mono (subset_univ K)) (t.regionSites_mono (image_mono (subset_univ K)))
    (e.basisEquiv univ) (e.basisEquiv K)
    (fun Y => e.restriction_toTarget (subset_univ K) Y)
    ((QChannel.reindex s.fullBasisEquiv.symm).toLinearMap X)
  exact h

theorem originalSubsetReadout_toOriginal (p : Point b R) (a : ℝ)
    (ha : 0 ≤ a) (haR : a < R) (K : Set M)
    (X : Operator (VisibleBasis (H:=H) a ha haR p)) :
    (originalSubsetReadout p K).toLinearMap ((toOriginal a ha haR p).toLinearMap X) =
      ((originalEmbedding (H:=H) a ha haR p).fromTarget K).toLinearMap
        (((workingSource H p a ha haR).restriction
          (original_image_subset_visible a K)).toLinearMap X) := by
  have h := congrArg ((originalEmbedding (H:=H) a ha haR p).fromTarget K).toLinearMap
    (originalSubsetReadout_toTarget p a ha haR K ((toOriginal a ha haR p).toLinearMap X))
  rw [SourceEmbedding.fromTarget_toTarget] at h
  have hi : (fromOriginal a ha haR p).toLinearMap
      ((toOriginal a ha haR p).toLinearMap X) = X :=
    reindex_inverse_apply (originalBasisEquiv a ha haR p) X
  rw [hi] at h
  exact h.symm

theorem originalSubsetReadout_toTarget_ancilla (p : Point b R) (a : ℝ)
    (ha : 0 ≤ a) (haR : a < R) (K : Set M)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × OriginalBasis (H:=H) p)) :
    (((workingSource H p a ha haR).restriction
      (original_image_subset_visible a K)).ancilla A).toLinearMap
      (((fromOriginal a ha haR p).ancilla A).toLinearMap X) =
      (((originalEmbedding (H:=H) a ha haR p).toTarget K).ancilla A).toLinearMap
        (((originalSubsetReadout p K).ancilla A).toLinearMap X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (originalSubsetReadout_toTarget p a ha haR K (Matrix.bipartiteBlock X i j)) x) y

theorem originalSubsetReadout_toOriginal_ancilla (p : Point b R) (a : ℝ)
    (ha : 0 ≤ a) (haR : a < R) (K : Set M)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × VisibleBasis (H:=H) a ha haR p)) :
    ((originalSubsetReadout p K).ancilla A).toLinearMap
        (((toOriginal a ha haR p).ancilla A).toLinearMap X) =
      (((originalEmbedding (H:=H) a ha haR p).fromTarget K).ancilla A).toLinearMap
        ((((workingSource H p a ha haR).restriction
          (original_image_subset_visible a K)).ancilla A).toLinearMap X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (originalSubsetReadout_toOriginal p a ha haR K (Matrix.bipartiteBlock X i j)) x) y

/-- Coordinate equivalence for an original subset identified with an
exact region of the working source. -/
def originalSubsetEquiv (p : Point b R) (a : ℝ) (ha : 0 ≤ a) (haR : a < R)
    (K : Set M) {V : Set (WorkingCollar.Completion b a)}
    (hV : WorkingCollar.original b a '' K = V) :
    (originalSource H p).RegionBasis K ≃ (workingSource H p a ha haR).RegionBasis V :=
  hV ▸ (originalEmbedding (H:=H) a ha haR p).basisEquiv K

theorem originalSubsetEquiv_readout (p : Point b R) (a : ℝ) (ha : 0 ≤ a) (haR : a < R)
    (K : Set M) {V : Set (WorkingCollar.Completion b a)}
    (hV : WorkingCollar.original b a '' K = V) (hvisible : V ⊆ WorkingCollar.visibleRegion b a)
    (X : Operator (OriginalBasis (H:=H) p)) :
    (QChannel.reindex (originalSubsetEquiv p a ha haR K hV)).toLinearMap
        ((originalSubsetReadout p K).toLinearMap X) =
      ((workingSource H p a ha haR).restriction hvisible).toLinearMap
        ((fromOriginal a ha haR p).toLinearMap X) := by
  subst V
  exact (originalSubsetReadout_toTarget p a ha haR K X).symm

theorem cut_eq_original_image (p : Point b R) (a k : ℝ)
    (ha : 0 ≤ a) (haR : a < R) (hk : 0 < k) (hka : k ≤ a) :
    TameMacroRecovery.cut p a (-k) =
      WorkingCollar.original b a '' WorkingCollar.deepOriginal p.collar k := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact WorkingCollar.cutRegion_neg_eq_original_image hu.some a a k ha hk hka haR

theorem deep_original_image (p : Point b R) {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R) :
    WorkingCollar.original b (8*r) '' WorkingCollar.deepOriginal p.collar (5*r) =
      TameMacroRecovery.cut p (8*r) (-5*r) := by
  simpa only [neg_mul] using (cut_eq_original_image p (8*r) (5*r)
    (by positivity) hwidth (by positivity) (by linarith)).symm

/-- The deep core occurrence factors use only original source coordinates. -/
def coreBasisEquiv (p : Point b R) {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R) :
    CoreBasis (H:=H) p (5*r) ≃
      (workingSource H p (8*r) (by positivity) hwidth).RegionBasis
        (TameMacroRecovery.cut p (8*r) (-5*r)) :=
  originalSubsetEquiv p (8*r) (by positivity) hwidth
    (WorkingCollar.deepOriginal p.collar (5*r)) (deep_original_image p hr hwidth)

def coreToDeep (p : Point b R) {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R) :=
  QChannel.reindex (coreBasisEquiv (H:=H) p hr hwidth)

theorem coreToDeep_coreReadout (p : Point b R) {r : ℝ} (hr : 0 < r) (hwidth : 8*r < R)
    (X : Operator (OriginalBasis (H:=H) p)) :
    (coreToDeep p hr hwidth).toLinearMap ((coreReadout p (5*r)).toLinearMap X) =
      (TameCollarReconstruction.deepReadout p hr hwidth).toLinearMap X :=
  originalSubsetEquiv_readout p (8*r) (by positivity) hwidth
    (WorkingCollar.deepOriginal p.collar (5*r)) (deep_original_image p hr hwidth)
    (TameCollarReconstruction.deep_subset_visible p hr) X

theorem coreToDeep_coreReadout_ancilla (p : Point b R) {r : ℝ}
    (hr : 0 < r) (hwidth : 8*r < R)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × OriginalBasis (H:=H) p)) :
    ((coreToDeep p hr hwidth).ancilla A).toLinearMap
        (((coreReadout p (5*r)).ancilla A).toLinearMap X) =
      ((TameCollarReconstruction.deepReadout p hr hwidth).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (coreToDeep_coreReadout p hr hwidth (Matrix.bipartiteBlock X i j)) x) y

theorem coreToDeep_coreReadout_state (p : Point b R) {r : ℝ}
    (hr : 0 < r) (hwidth : 8*r < R) (ρ : QState (OriginalBasis (H:=H) p)) :
    (coreToDeep p hr hwidth).mapState ((coreReadout p (5*r)).mapState ρ) =
      (TameCollarReconstruction.deepReadout p hr hwidth).mapState ρ :=
  QState.ext (coreToDeep_coreReadout p hr hwidth ρ.val)

theorem coreToDeep_coreReadout_ancilla_state (p : Point b R) {r : ℝ}
    (hr : 0 < r) (hwidth : 8*r < R)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × OriginalBasis (H:=H) p)) :
    ((coreToDeep p hr hwidth).ancilla A).mapState
        (((coreReadout p (5*r)).ancilla A).mapState ρ) =
      ((TameCollarReconstruction.deepReadout p hr hwidth).ancilla A).mapState ρ :=
  QState.ext (coreToDeep_coreReadout_ancilla p hr hwidth A ρ.val)

/-- Original-coordinate core marginals determine every actual admitted
joint state. The reconstruction assumptions are exactly those already
proved for the deep collar readout. -/
theorem coreReadout_injOn_stateSetWithAncilla (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (Geometry.MicroRecipe.standardScheduledConfigurations d micro r))
    (A : Type*) [Fintype A] [DecidableEq A] :
    InjOn (((coreReadout (H:=H) p (5*r)).ancilla A).mapState)
      (stateSetWithAncilla data (8*r) (by linarith) (by linarith)
        A hr (by linarith) (by linarith) p) := by
  intro ρ hρ τ hτ heq
  apply TameCollarReconstruction.deepReadout_injOn_stateSetWithAncilla p data hr hscale
    hmicro hmicroMax hbuffer hdata A hρ hτ
  rw [← coreToDeep_coreReadout_ancilla_state,← coreToDeep_coreReadout_ancilla_state,heq]

/-- The same injective readout applies at every permissible working
width; neither its domain basis nor its core basis changes with the width. -/
theorem coreReadout_injOn_stateSetWithAncilla_any_width
    (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (Geometry.MicroRecipe.standardScheduledConfigurations d micro r))
    (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
    (A : Type*) [Fintype A] [DecidableEq A] :
    InjOn (((coreReadout (H:=H) p (5*r)).ancilla A).mapState)
      (stateSetWithAncilla data a ha haR A hr (by linarith) hwa p) := by
  rw [stateSetWithAncilla_width_eq ha haR (by linarith : 0 ≤ 8*r)
    (by linarith : 8*r < R) data A hr (by linarith) hwa (by linarith) p]
  exact coreReadout_injOn_stateSetWithAncilla p data hr hscale hmicro hmicroMax hbuffer hdata A

/-- One fixed physical recovery channel recovers all admitted joint
states from the width-independent original-source core. -/
theorem exists_core_recovery (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (Geometry.MicroRecipe.standardScheduledConfigurations d micro r)) :
    ∃ Φ : QChannel (CoreBasis (H:=H) p (5*r)) (OriginalBasis (H:=H) p),
      ∀ (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
      ∀ ρ ∈ stateSetWithAncilla data a ha haR A hr (by linarith) hwa p,
        (Φ.ancilla A).mapState (((coreReadout p (5*r)).ancilla A).mapState ρ) = ρ := by
  obtain ⟨Φ,hΦ⟩ := TameCollarReconstruction.exists_recovery_on_stateSet p data hr hscale
    hmicro hmicroMax hbuffer hdata
  refine ⟨Φ.comp (coreToDeep p hr (by linarith)),?_⟩
  intro a ha haR hwa A _ _ ρ hρ
  rw [QChannel.mapState_ancilla_comp,coreToDeep_coreReadout_ancilla_state]
  apply hΦ A ρ
  rwa [stateSetWithAncilla_width_eq ha haR (by linarith : 0 ≤ 8*r)
    (by linarith : 8*r < R) data A hr (by linarith) hwa (by linarith) p] at hρ

end ExtendibilityPaper.TameCoreReadout

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameCoreReadout.originalSubsetReadout,
      ``ExtendibilityPaper.TameCoreReadout.originalSubsetReadout_toTarget,
      ``ExtendibilityPaper.TameCoreReadout.originalSubsetReadout_toOriginal_ancilla,
      ``ExtendibilityPaper.TameCoreReadout.coreToDeep_coreReadout_ancilla,
      ``ExtendibilityPaper.TameCoreReadout.coreReadout_injOn_stateSetWithAncilla_any_width,
      ``ExtendibilityPaper.TameCoreReadout.exists_core_recovery] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

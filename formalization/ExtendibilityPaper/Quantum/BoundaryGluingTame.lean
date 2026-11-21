import ExtendibilityPaper.Quantum.BoundaryGluingCollar
import ExtendibilityPaper.Quantum.ImmersedSourcePullback

/-!
# Boundary gluing for tame regions

Manuscript references (labels in `main.tex`):
`lem:gluing_tame`, `thm:boundary_gluing`, `prop:collar-recovery`.

`BoundaryGluingCollar.boundary_gluing_of_collar_recoveries` glues two parents inside one
ambient source `s`, given `RecoversFromDeep` data on the two seam sides.  The tame collar
recovery `recoversFromDeep_of_tame`, however, lives in the working source of a tame point.
This file closes the three gaps between the two.

* (1) Region transport.  `RecoversFromDeep.congr_region` rewrites regions by propositional
  equalities (state class transported along `regionCast`, a `basisCast`).
* (2) Source embeddings.  `RecoversFromDeep.of_embedding`: for a `SourceEmbedding e : s ↪ t`,
  recovery from the deep part `Bd ⊆ V` in `s` gives recovery from `e '' Bd` in `t` for the
  class `pullbackClass e` of host states whose literal pullback `e.pullback` lies in the
  class; the equalities `e '' V = X`, `e '' Bd = Z` are hypotheses, so the target regions
  can be `M ∩ M'` etc. on the nose.  `recoversFromDeep_tame_embedded` specialises to the
  tame class `rawStateSetWithAncilla` of a point `p`.
* (3) Membership.  `rawStateSetWithAncilla` is by definition the set of visible states with
  spectator `A` that are marginals of a positive `A × (outer 2r-collar)` witness whose `A`-
  traced state is `r`-consistent; i.e. "`ρ` has an `r₁`-consistent extension" (with the
  spectator).  `mem_pullbackClass_of_extension` shows that membership of a host state in
  `informationConvexWithAncilla` of the host witness region `Y` (any `Y` containing the
  embedded outer collar) puts it into the pulled-back tame class, using
  `SourceEmbedding.pullback_mem_informationConvexWithAncilla` (physical embeddings transport
  every ball-section constraint).

`boundary_gluing_tame` is the final statement; `boundary_gluing_of_collar_recoveries_petz`
adds the Petz recovery identity `τ = (id ⊗ Φ[σ'])(σ)` to the collar gluing, and
`glued_mem_informationConvexOn` converts consistency of the glued extension into
membership in `IC(M₀ ∪ M₀')`.

Remaining explicit geometric hypotheses: `SeamSplit`, `AdmittedBallsInOnePart`, the
embeddings `eL`, `eR` with the identities locating visible regions and deep cuts, the
inclusions of the embedded outer collars in the witness regions `YL`, `YR`, and
`SeamAgree`.
-/

noncomputable section

namespace ExtendibilityPaper.BoundaryGluingTame

open ExtendibilityPaper ExtendibilityPaper.FiniteSystem ExtendibilityPaper.ImmersedConstraints
  ExtendibilityPaper.BoundaryGluingCollar ExtendibilityPaper.MarkovGluing
  ExtendibilityPaper.MarkovTensor

section Transport

universe u v w w'
variable {E : Type u} [MetricSpace E] {H : AmbientSpinSystem.{u,v} E}
  {P : Type w} [TopologicalSpace P] [CompactSpace P]
  {Q : Type w'} [TopologicalSpace Q] [CompactSpace Q]
  {s : Source H P} {t : Source H Q}

/-- Restriction to the same region is the identity, also with a spectator. -/
theorem restriction_refl_ancilla_state {X : Set Q} (h : X ⊆ X) (A : Type*) [Fintype A]
    [DecidableEq A] (ρ : QState (A × t.RegionBasis X)) :
    ((t.restriction h).ancilla A).mapState ρ = ρ := by
  apply QState.ext
  ext ⟨a, x⟩ ⟨b, y⟩
  exact congrFun (congrFun (FiniteSystem.restriction_self (Matrix.bipartiteBlock ρ.val a b)) x) y

theorem fromTarget_toTarget_ancilla_state (e : SourceEmbedding s t) (V : Set P)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × s.RegionBasis V)) :
    ((e.fromTarget V).ancilla A).mapState (((e.toTarget V).ancilla A).mapState ρ) = ρ :=
  QState.ext (e.fromTarget_toTarget_ancilla V A ρ.val)

theorem toTarget_fromTarget_ancilla_state (e : SourceEmbedding s t) (V : Set P)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × t.RegionBasis (e.map '' V))) :
    ((e.toTarget V).ancilla A).mapState (((e.fromTarget V).ancilla A).mapState ρ) = ρ :=
  QState.ext (e.toTarget_fromTarget_ancilla V A ρ.val)

theorem pullback_refl_ancilla_state (e : SourceEmbedding s t) (V : Set P)
    (h : e.map '' V ⊆ e.map '' V) (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.RegionBasis (e.map '' V))) :
    ((e.pullback h).ancilla A).mapState ρ = ((e.fromTarget V).ancilla A).mapState ρ := by
  unfold SourceEmbedding.pullback
  rw [QChannel.mapState_ancilla_comp, restriction_refl_ancilla_state]

/-- The states of the host `t` whose pullback to the subsource lies in `S`. -/
def pullbackClass (e : SourceEmbedding s t) {V : Set P} {X : Set Q} (hVX : e.map '' V ⊆ X)
    (A : Type*) [Fintype A] [DecidableEq A] (S : Set (QState (A × s.RegionBasis V))) :
    Set (QState (A × t.RegionBasis X)) :=
  {ρ | ((e.pullback hVX).ancilla A).mapState ρ ∈ S}

/-- **Gap (1)+(2).** Recovery from a deep subregion transports along a source embedding. -/
theorem RecoversFromDeep.of_embedding (e : SourceEmbedding s t) {V Bd : Set P} (hBV : Bd ⊆ V)
    {X Z : Set Q} (hX : e.map '' V = X) (hZ : e.map '' Bd = Z) (hZX : Z ⊆ X)
    {A : Type*} [Fintype A] [DecidableEq A] {S : Set (QState (A × s.RegionBasis V))}
    (h : RecoversFromDeep s hBV A S) :
    RecoversFromDeep t hZX A (pullbackClass e hX.le A S) := by
  subst hX hZ
  obtain ⟨Φ, hΦ⟩ := h
  refine ⟨(e.toTarget V).comp (Φ.comp (e.fromTarget Bd)), fun ρ hρ => ?_⟩
  have hρ' : ((e.fromTarget V).ancilla A).mapState ρ ∈ S := by
    have := hρ
    simp only [pullbackClass, Set.mem_ofPred_eq] at this
    rwa [pullback_refl_ancilla_state] at this
  have h1 : ((e.fromTarget Bd).ancilla A).mapState (((t.restriction hZX).ancilla A).mapState ρ)
      = ((s.restriction hBV).ancilla A).mapState (((e.fromTarget V).ancilla A).mapState ρ) :=
    (QState.ext (e.restriction_fromTarget_ancilla hBV A ρ.val)).symm
  rw [QChannel.mapState_ancilla_comp, QChannel.mapState_ancilla_comp, h1, hΦ _ hρ',
    toTarget_fromTarget_ancilla_state]

/-- Transport of the region basis along an equality of regions (`V = V'`). -/
def regionCast (s : Source H P) {V V' : Set P} (h : V = V') : s.RegionBasis V ≃ s.RegionBasis V' :=
  basisCast (H := s.localBasis) (congrArg s.regionSites h)

/-- The states on `A × V'` whose relabelling to `A × V` lies in `S`. -/
def regionCastClass (s : Source H P) {V V' : Set P} (h : V = V') (A : Type*) [Fintype A]
    [DecidableEq A] (S : Set (QState (A × s.RegionBasis V))) :
    Set (QState (A × s.RegionBasis V')) :=
  {ρ | relabel (Equiv.prodCongr (Equiv.refl A) (regionCast s h).symm) ρ ∈ S}

/-- **Gap (1).**  Recovery from a deep subregion is invariant under rewriting the regions by
propositional equalities, the state class being transported along the region-basis
equivalence. -/
theorem RecoversFromDeep.congr_region {V V' Bd Bd' : Set P} (hV : V = V') (hB : Bd = Bd')
    (hBV : Bd ⊆ V) (hBV' : Bd' ⊆ V') {A : Type*} [Fintype A] [DecidableEq A]
    {S : Set (QState (A × s.RegionBasis V))} (h : RecoversFromDeep s hBV A S) :
    RecoversFromDeep s hBV' A (regionCastClass s hV A S) := by
  subst hV hB
  obtain ⟨Φ, hΦ⟩ := h
  refine ⟨Φ, fun ρ hρ => hΦ ρ ?_⟩
  have e : relabel (Equiv.prodCongr (Equiv.refl A) (regionCast s rfl).symm) ρ = ρ :=
    QState.ext rfl
  simpa only [regionCastClass, Set.mem_ofPred_eq, e] using hρ
end Transport

/-! ### Tame regions inside an ambient source -/

section Tame

open Set Topology Geometry Geometry.TameParameterSpace TameStateFamily TameMacroRecovery
  TameCollarReconstruction Geometry.MicroRecipe
open scoped Manifold ContDiff

universe u v w w'
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {Q : Type w'} [TopologicalSpace Q] [CompactSpace Q] {t : Source H Q}

/-- **Gap (2): collar recovery inside an ambient source.**  If the working source of the
tame point `p` embeds into `t`, with the visible region going onto `X` and the deep cut onto
`Z`, then all states of `t` on `A × X` whose pullback is in the tame class are recovered
from `A × Z`. -/
theorem recoversFromDeep_tame_embedded (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (standardScheduledConfigurations d micro r))
    (A : Type*) [Fintype A] [DecidableEq A]
    (e : SourceEmbedding (workingSource H p (8*r) (by linarith) (by linarith)) t)
    {X Z : Set Q} (hX : e.map '' WorkingCollar.visibleRegion b (8*r) = X)
    (hZ : e.map '' cut p (8*r) (-5*r) = Z) (hZX : Z ⊆ X) :
    RecoversFromDeep t hZX A (pullbackClass e hX.le A
      (rawStateSetWithAncilla data (8*r) (by linarith) (by linarith) A hr
        (by linarith) (by linarith) p)) :=
  RecoversFromDeep.of_embedding e (deep_subset_visible p hr) hX hZ hZX
    (recoversFromDeep_of_tame p data hr hscale hmicro hmicroMax hbuffer hdata A)

/-- **Gap (3): the membership hypothesis is the manuscript's.**  A state `ρ` of the host on
`A × X` lies in the pulled-back tame class as soon as it has the spectator-extended
`r`-consistent extension on `A × Y` (`Y` the host image of the outer-extended region
`M^{+2r}`); this is `ρ ∈ IC` with an `r₁`-consistent extension, with any spectator. -/
theorem mem_pullbackClass_of_extension (p : Point b R) (data : BallDataOn H U R)
    {r : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (A : Type*) [Fintype A] [DecidableEq A]
    (e : SourceEmbedding (workingSource H p (8*r) (by linarith) (by linarith)) t)
    (he : Topology.IsEmbedding e.map)
    {X Y : Set Q} (hX : e.map '' WorkingCollar.visibleRegion b (8*r) ⊆ X) (hXY : X ⊆ Y)
    (hY : e.map '' WorkingCollar.witnessRegion b (8*r) (2*r) ⊆ Y)
    (ρ : QState (A × t.RegionBasis X))
    (hρ : ρ ∈ (constraints t data Y r (by linarith)).informationConvexWithAncilla A
      (t.regionSites_mono hXY)) :
    ρ ∈ pullbackClass e hX A
      (rawStateSetWithAncilla data (8*r) (by linarith) (by linarith) A hr
        (by linarith) (by linarith) p) :=
  e.pullback_mem_informationConvexWithAncilla he data
    (WorkingCollar.visibleRegion_subset_witnessRegion b (8*r) (by positivity)) hXY hX hY
    (by linarith)
    A ρ hρ

end Tame

/-! ### Gluing along a collar, with the Petz recovery channel -/

section Gluing

open MarkovGluing MarkovTensor

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
  {P : Type w} [TopologicalSpace P] [CompactSpace P] {s : Source H P}
  {M M' Bs Cs : Set P} {U : Set E} {R r : ℝ}

/-- **Boundary gluing from collar recoveries, with the recovery channel.**  As
`boundary_gluing_of_collar_recoveries`, but the conclusion also records the manuscript's
recovery map: `τ = (id ⊗ Φ[σ'])(σ)` for the Petz channel `Φ` of `σ'` alone. -/
theorem boundary_gluing_of_collar_recoveries_petz (h : s.SeamSplit M M' Bs Cs)
    (hBs : Bs ⊆ M ∩ M') (hCs : Cs ⊆ M' \ Bs)
    (data : BallDataOn H U R) (hr : r ≤ R) (hball : AdmittedBallsInOnePart s U R r M M')
    (σ : s.RegionState M) (σ' : s.RegionState M')
    (hσc : IsConsistentOn s data M r hr σ) (hσc' : IsConsistentOn s data M' r hr σ')
    (hag : s.SeamAgree M M' σ σ')
    (SL : Set (QState (s.RegionBasis (M \ M') × s.RegionBasis (M ∩ M'))))
    (hL : RecoversFromDeep s hBs (s.RegionBasis (M \ M')) SL) (hσL : leftSeamState σ ∈ SL)
    (SR : Set (QState (s.RegionBasis Bs × s.RegionBasis (M' \ Bs))))
    (hR : RecoversFromDeep s hCs (s.RegionBasis Bs) SR) (hσR : rightSeamState hBs σ' ∈ SR) :
    ∃ τ : s.RegionState (M ∪ M'),
      IsConsistentOn s data (M ∪ M') r hr τ ∧
      (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState τ = σ ∧
      (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState τ = σ' ∧
      conditionalMutualInfo (relabel (Source.glueEquiv h) τ) = 0 ∧
      conditionalMutualInfo (groupLeft (relabel (Source.glueEquiv h) τ)) = 0 ∧
      relabel (Source.glueEquiv h) τ =
        gluedStateTypes (rightRecovery (relabel (Source.rightEquiv h) σ'))
          (relabel (Source.leftEquiv h) σ) := by
  have e1 : relabel (Source.leftEquiv h) σ = relabel (Equiv.prodCongr (Equiv.refl _)
      (castSplit (H := s.localBasis) h.sites_eq h.disjoint)) (leftSeamState σ) :=
    relabel_trans_eq _ _ σ
  have e2 : relabel (Source.rightEquiv h) σ' = relabel (Equiv.prodCongr (Equiv.refl _)
      (castSplit (H := s.localBasis) (seamSplit_sites_right h hBs hCs)
        (seamSplit_disjoint_sites_right h))) (rightSeamState hBs σ') := by
    rw [rightEquiv_eq h hBs hCs]
    exact relabel_trans_eq _ _ σ'
  refine boundary_gluing h data hr hball σ σ' hσc hσc' hag ?_ ?_
  · rw [e1]; exact hL.cmi_eq_zero h.sites_eq h.disjoint hσL
  · rw [e2]
    exact hR.cmi_eq_zero (seamSplit_sites_right h hBs hCs) (seamSplit_disjoint_sites_right h) hσR

/-- The membership hypothesis, unfolded: a state of `A × X` lies in the spectator
information convex set iff it is the `A × X` marginal of a state on `A × Y` whose `A`-traced
marginal is `r`-consistent (the manuscript's "`r₁`-consistent extension", with spectator). -/
theorem mem_informationConvexWithAncilla_iff {Q : Type w'} [TopologicalSpace Q]
    [CompactSpace Q] (t : Source H Q) (data : BallDataOn H U R) {X Y : Set Q} (hXY : X ⊆ Y)
    (hr : r ≤ R) (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × t.RegionBasis X)) :
    ρ ∈ (constraints t data Y r hr).informationConvexWithAncilla A (t.regionSites_mono hXY) ↔
      ∃ σ : QState (A × t.RegionBasis Y),
        IsConsistentOn t data Y r hr ((QChannel.traceLeft A (t.RegionBasis Y)).mapState σ) ∧
          ((t.restriction hXY).ancilla A).mapState σ = ρ :=
  Iff.rfl

/-- The glued state restricted to inner regions `M₀ ⊆ M`, `M₀' ⊆ M'` is information convex
(`τ ∈ IC(M₀ ∪ M₀')` with the consistent extension `τ` on `M ∪ M'`), restricting to the
inner restrictions of the parents. -/
theorem glued_mem_informationConvexOn {M₀ M₀' M M' : Set P} (hM : M₀ ⊆ M) (hM' : M₀' ⊆ M')
    (data : BallDataOn H U R) (hr : r ≤ R) (σ : s.RegionState M) (σ' : s.RegionState M')
    (τ : s.RegionState (M ∪ M')) (hτ : IsConsistentOn s data (M ∪ M') r hr τ)
    (h1 : (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState τ = σ)
    (h2 : (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState τ = σ') :
    (s.restriction (Set.union_subset_union hM hM')).mapState τ ∈
        informationConvexOn s data (M₀ ∪ M₀') (M ∪ M') (Set.union_subset_union hM hM') r hr ∧
      (s.restriction (Set.subset_union_left : M₀ ⊆ M₀ ∪ M₀')).mapState
        ((s.restriction (Set.union_subset_union hM hM')).mapState τ) =
          (s.restriction hM).mapState σ ∧
      (s.restriction (Set.subset_union_right : M₀' ⊆ M₀ ∪ M₀')).mapState
        ((s.restriction (Set.union_subset_union hM hM')).mapState τ) =
          (s.restriction hM').mapState σ' := by
  refine ⟨⟨τ, hτ, rfl⟩, ?_, ?_⟩
  · rw [s.restriction_trans, ← h1, s.restriction_trans]
  · rw [s.restriction_trans, ← h2, s.restriction_trans]

end Gluing

/-! ### Final theorem -/

section Final

open Set Topology Geometry Geometry.TameParameterSpace TameStateFamily TameMacroRecovery
  TameCollarReconstruction Geometry.MicroRecipe MarkovGluing MarkovTensor
open scoped Manifold ContDiff

universe u v w w₁ w₂ w₃ w₄
variable {d : ℕ} [NeZero d]
variable {ML : Type w₁} [TopologicalSpace ML] [ChartedSpace (EuclideanHalfSpace d) ML]
variable {NL : Type w₂} [TopologicalSpace NL] [ChartedSpace (Ambient (d - 1)) NL]
variable [IsManifold (𝓡∂ d) ∞ ML] [IsManifold (𝓡 (d - 1)) ∞ NL]
variable [CompactSpace ML] [T2Space ML]
variable {MR : Type w₃} [TopologicalSpace MR] [ChartedSpace (EuclideanHalfSpace d) MR]
variable {NR : Type w₄} [TopologicalSpace NR] [ChartedSpace (Ambient (d - 1)) NR]
variable [IsManifold (𝓡∂ d) ∞ MR] [IsManifold (𝓡 (d - 1)) ∞ NR]
variable [CompactSpace MR] [T2Space MR]
variable {bL : SmoothBoundary d ML NL} {bR : SmoothBoundary d MR NR} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {P : Type v} [TopologicalSpace P] [CompactSpace P] {s : Source H P}
variable {M M' Bs Cs : Set P}

/-- **Boundary gluing of tame regions** (`thm:boundary_gluing`, with `lem:gluing_tame` and
`prop:collar-recovery`).

Ambient data (all geometric, hence explicit hypotheses): a source `s` with the two extended
regions `M`, `M'` (`M = A ∪ B ∪ C`, `M' = B ∪ C ∪ D`), the seam collar `M ∩ M' = Bs ∪ Cs`
(`SeamSplit`), and `AdmittedBallsInOnePart`.

Tameness: the collar `M ∩ M'` is the visible region of the working source of the tame point
`pL` (this is the inner collar of `N₁` in `M`, a tame region by the manuscript), whose deep
cut is `Bs`; the region `M' \ Bs` is the visible region of the working source of the tame
point `pR`, whose deep cut is `Cs`.  The working sources embed into `s` (`eL`, `eR`, with
`hVL`, `hZL`, `hVR`, `hZR` locating the visible regions and deep cuts).

Analytic hypotheses: `σ`, `σ'` are consistent on `M`, `M'` (they are the `r₁`-consistent
extensions `ρ̂`, `ρ̂'`), agree on the seam (Eq. `eq:gluing_collar_match`), and their seam
states (with the spectators `M \ M'`, resp. `Bs`) admit the further `r`-consistent
extension across the outer `2r`-collar of the tame region (`hσL`, `hσR`: membership in the
spectator information convex set, which is exactly the Lean form of "ρ has an
`r₁`-consistent extension").

Conclusion: a state `τ` consistent on `M ∪ M'` restricting to `σ`, `σ'`, with
`I(A:CD|B) = I(AB:D|C) = 0`, and equal to `(id ⊗ Φ[σ'])(σ)` for the Petz channel of `σ'`. -/
theorem boundary_gluing_tame
    (h : s.SeamSplit M M' Bs Cs) (hBs : Bs ⊆ M ∩ M') (hCs : Cs ⊆ M' \ Bs)
    (data : BallDataOn H U R) {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R)
    (hmicro : 0 < micro) (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hball : AdmittedBallsInOnePart s U R r M M')
    -- the left tame collar
    (pL : Point bL R) (hbufL : pL.HasDataBuffer U (8*r))
    (eL : SourceEmbedding (workingSource H pL (8*r) (by linarith) (by linarith)) s)
    (heL : Topology.IsEmbedding eL.map)
    (hVL : eL.map '' WorkingCollar.visibleRegion bL (8*r) = M ∩ M')
    (hZL : eL.map '' cut pL (8*r) (-5*r) = Bs)
    {YL : Set P} (hMYL : M ∩ M' ⊆ YL)
    (hYL : eL.map '' WorkingCollar.witnessRegion bL (8*r) (2*r) ⊆ YL)
    -- the right tame collar
    (pR : Point bR R) (hbufR : pR.HasDataBuffer U (8*r))
    (eR : SourceEmbedding (workingSource H pR (8*r) (by linarith) (by linarith)) s)
    (heR : Topology.IsEmbedding eR.map)
    (hVR : eR.map '' WorkingCollar.visibleRegion bR (8*r) = M' \ Bs)
    (hZR : eR.map '' cut pR (8*r) (-5*r) = Cs)
    {YR : Set P} (hMYR : M' \ Bs ⊆ YR)
    (hYR : eR.map '' WorkingCollar.witnessRegion bR (8*r) (2*r) ⊆ YR)
    -- the parents
    (σ : s.RegionState M) (σ' : s.RegionState M')
    (hσc : IsConsistentOn s data M r (by linarith) σ)
    (hσc' : IsConsistentOn s data M' r (by linarith) σ')
    (hag : s.SeamAgree M M' σ σ')
    (hσL : leftSeamState σ ∈ (constraints s data YL r (by linarith)).informationConvexWithAncilla
      (s.RegionBasis (M \ M')) (s.regionSites_mono hMYL))
    (hσR : rightSeamState hBs σ' ∈
      (constraints s data YR r (by linarith)).informationConvexWithAncilla
        (s.RegionBasis Bs) (s.regionSites_mono hMYR)) :
    ∃ τ : s.RegionState (M ∪ M'),
      IsConsistentOn s data (M ∪ M') r (by linarith) τ ∧
      (s.restriction (Set.subset_union_left : M ⊆ M ∪ M')).mapState τ = σ ∧
      (s.restriction (Set.subset_union_right : M' ⊆ M ∪ M')).mapState τ = σ' ∧
      conditionalMutualInfo (relabel (Source.glueEquiv h) τ) = 0 ∧
      conditionalMutualInfo (groupLeft (relabel (Source.glueEquiv h) τ)) = 0 ∧
      relabel (Source.glueEquiv h) τ =
        gluedStateTypes (rightRecovery (relabel (Source.rightEquiv h) σ'))
          (relabel (Source.leftEquiv h) σ) := by
  have hZXL : Bs ⊆ M ∩ M' := hBs
  have hZXR : Cs ⊆ M' \ Bs := hCs
  exact boundary_gluing_of_collar_recoveries_petz h hBs hCs data (by linarith) hball σ σ' hσc hσc'
    hag _
    (recoversFromDeep_tame_embedded pL data hr hscale hmicro hmicroMax hbufL hdata _ eL hVL hZL
      hZXL)
    (mem_pullbackClass_of_extension pL data hr hscale _ eL heL hVL.le hMYL hYL _ hσL)
    _
    (recoversFromDeep_tame_embedded pR data hr hscale hmicro hmicroMax hbufR hdata _ eR hVR hZR
      hZXR)
    (mem_pullbackClass_of_extension pR data hr hscale _ eR heR hVR.le hMYR hYR _ hσR)

end Final

end ExtendibilityPaper.BoundaryGluingTame

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.BoundaryGluingTame.RecoversFromDeep.congr_region,
      ``ExtendibilityPaper.BoundaryGluingTame.RecoversFromDeep.of_embedding,
      ``ExtendibilityPaper.BoundaryGluingTame.recoversFromDeep_tame_embedded,
      ``ExtendibilityPaper.BoundaryGluingTame.mem_pullbackClass_of_extension,
      ``ExtendibilityPaper.BoundaryGluingTame.mem_informationConvexWithAncilla_iff,
      ``ExtendibilityPaper.BoundaryGluingTame.boundary_gluing_of_collar_recoveries_petz,
      ``ExtendibilityPaper.BoundaryGluingTame.glued_mem_informationConvexOn,
      ``ExtendibilityPaper.BoundaryGluingTame.boundary_gluing_tame] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

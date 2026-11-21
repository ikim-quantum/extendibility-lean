import ExtendibilityPaper.Geometry.SelectedWitness
import ExtendibilityPaper.Quantum.TameStateFamilyAncilla

/-!
# Actual information convex with selected exterior witness components

The bookkeeping source remains the full compact working completion. The
positive joint witness lives only on the selected source region, and every
admitted ball branch contained there is tested. The visible and original
coordinates are exactly those of the ordinary tame state family.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameSelectedStateFamily
open Geometry Geometry.TameParameterSpace WorkingCollar ImmersedConstraints
open TameStateFamily

private theorem informationConvexOn_congr_host
    {E : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
    {P : Type*} [TopologicalSpace P] [CompactSpace P] (s : Source H P)
    {U : Set E} {R r : ℝ} (data : BallDataOn H U R) (hrR : r≤R)
    (V W Z : Set P) (hVW : V⊆W) (hVZ : V⊆Z) (hWZ : W=Z) :
    informationConvexOn s data V W hVW r hrR = informationConvexOn s data V Z hVZ r hrR := by
  subst Z
  rfl

private theorem informationConvexWithAncilla_congr_host
    {E : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
    {P : Type*} [TopologicalSpace P] [CompactSpace P] (s : Source H P)
    {U : Set E} {R r : ℝ} (data : BallDataOn H U R) (hrR : r≤R)
    (V W Z : Set P) (hVW : V⊆W) (hVZ : V⊆Z) (hWZ : W=Z)
    (A : Type*) [Fintype A] [DecidableEq A] :
    (constraints s data W r hrR).informationConvexWithAncilla A (s.regionSites_mono hVW) =
      (constraints s data Z r hrR).informationConvexWithAncilla A (s.regionSites_mono hVZ) := by
  subst Z
  rfl

private theorem informationConvexOn_self
    {E : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
    {P : Type*} [TopologicalSpace P] [CompactSpace P] (s : Source H P)
    {U : Set E} {R r : ℝ} (data : BallDataOn H U R) (hrR : r≤R) (V : Set P) :
    informationConvexOn s data V V Subset.rfl r hrR =
      {ρ | IsConsistentOn s data V r hrR ρ} := by
  have hself (ρ : s.RegionState V) : (s.restriction Subset.rfl).mapState ρ = ρ := by
    apply QState.ext
    exact FiniteSystem.restriction_self ρ.val
  ext ρ
  change (∃ σ, IsConsistentOn s data V r hrR σ ∧
    (s.restriction Subset.rfl).mapState σ = ρ) ↔ _
  simp only [hself, exists_eq_right, Set.mem_ofPred_eq]

private theorem informationConvexWithAncilla_self
    {E : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
    {P : Type*} [TopologicalSpace P] [CompactSpace P] (s : Source H P)
    {U : Set E} {R r : ℝ} (data : BallDataOn H U R) (hrR : r≤R) (V : Set P)
    (A : Type*) [Fintype A] [DecidableEq A] :
    (constraints s data V r hrR).informationConvexWithAncilla A
        (s.regionSites_mono (Subset.rfl : V⊆V)) =
      {ρ | IsConsistentOn s data V r hrR
        ((QChannel.traceLeft A (s.RegionBasis V)).mapState ρ)} := by
  have hself (ρ : QState (A × s.RegionBasis V)) :
      ((s.restriction (Subset.rfl : V⊆V)).ancilla A).mapState ρ = ρ := by
    apply QState.ext
    ext ⟨i,x⟩ ⟨j,y⟩
    exact congrFun (congrFun (FiniteSystem.restriction_self
      (Matrix.bipartiteBlock ρ.val i j)) x) y
  ext ρ
  change (∃ σ, IsConsistentOn s data V r hrR
    ((QChannel.traceLeft A (s.RegionBasis V)).mapState σ) ∧
    ((s.restriction (Subset.rfl : V⊆V)).ancilla A).mapState σ = ρ) ↔ _
  simp only [hself, exists_eq_right, Set.mem_ofPred_eq]

private theorem informationConvexWithAncilla_mono_host
    {E : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
    {P : Type*} [TopologicalSpace P] [CompactSpace P] (s : Source H P)
    {U : Set E} {R r : ℝ} (data : BallDataOn H U R) (hrR : r≤R)
    {V W Z : Set P} (hVW : V⊆W) (hWZ : W⊆Z)
    (A : Type*) [Fintype A] [DecidableEq A] :
    (constraints s data Z r hrR).informationConvexWithAncilla A
        (s.regionSites_mono (hVW.trans hWZ)) ⊆
      (constraints s data W r hrR).informationConvexWithAncilla A
        (s.regionSites_mono hVW) := by
  rintro ρ ⟨σ,hσ,rfl⟩
  refine ⟨((s.restriction hWZ).ancilla A).mapState σ,?_,?_⟩
  · have htrace :
        (QChannel.traceLeft A (s.RegionBasis W)).mapState
          (((s.restriction hWZ).ancilla A).mapState σ) =
        (s.restriction hWZ).mapState
          ((QChannel.traceLeft A (s.RegionBasis Z)).mapState σ) := by
      apply QState.ext
      exact FiniteSystem.ancilla_traceLeft (s.restriction hWZ) σ.val
    change IsConsistentOn s data W r hrR
      ((QChannel.traceLeft A (s.RegionBasis W)).mapState
        (((s.restriction hWZ).ancilla A).mapState σ))
    rw [htrace]
    exact IsConsistentOn.restrict s data hσ hWZ
  · apply QState.ext
    ext ⟨i,x⟩ ⟨j,y⟩
    exact congrFun (congrFun (FiniteSystem.restriction_comp
      (s.regionSites_mono hWZ) (s.regionSites_mono hVW)
      (Matrix.bipartiteBlock σ.val i j)) x) y

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (data : BallDataOn H U R) (a : ℝ) (ha : 0≤a) (haR : a<R)

abbrev WitnessBasis (p : Point b R) (K : Set N) (r : ℝ) :=
  (workingSource H p a ha haR).RegionBasis (selectedWitnessRegion b a K (2*r))

def witnessSet (K : Set N) (r : ℝ) (hrR : r≤R) (p : Point b R) :
    StateSet (WitnessBasis (H:=H) a ha haR p K r) :=
  {σ | IsConsistentOn (workingSource H p a ha haR) data
    (selectedWitnessRegion b a K (2*r)) r hrR σ}

/-- Literal visible partial trace of the selected positive joint witness. -/
def visibleReadout (K : Set N) (r : ℝ) (p : Point b R) :
    QChannel (WitnessBasis (H:=H) a ha haR p K r) (VisibleBasis (H:=H) a ha haR p) :=
  (workingSource H p a ha haR).restriction (visibleRegion_subset_selectedWitnessRegion b a K (2*r))

def witnessReadout (K : Set N) (r : ℝ) (p : Point b R) :
    QChannel (WitnessBasis (H:=H) a ha haR p K r) (OriginalBasis (H:=H) p) :=
  (toOriginal a ha haR p).comp (visibleReadout a ha haR K r p)

def rawStateSet (K : Set N) {r : ℝ} (_hr : 0<r) (hrR : r≤R) (_hw : 2*r<a)
    (p : Point b R) : StateSet (VisibleBasis (H:=H) a ha haR p) :=
  informationConvexOn (workingSource H p a ha haR) data (visibleRegion b a)
    (selectedWitnessRegion b a K (2*r)) (visibleRegion_subset_selectedWitnessRegion b a K (2*r)) r hrR

def stateSet (K : Set N) {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (p : Point b R) : StateSet (OriginalBasis (H:=H) p) :=
  {ρ | (fromOriginal a ha haR p).mapState ρ ∈ rawStateSet data a ha haR K hr hrR hw p}

theorem mem_stateSet_iff (K : Set N) {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (p : Point b R) (ρ : QState (OriginalBasis (H:=H) p)) :
    ρ ∈ stateSet data a ha haR K hr hrR hw p ↔
      ∃ σ : QState (WitnessBasis (H:=H) a ha haR p K r),
        σ ∈ witnessSet data a ha haR K r hrR p ∧
          (witnessReadout a ha haR K r p).mapState σ = ρ := by
  change (∃ σ,σ ∈ witnessSet data a ha haR K r hrR p ∧
    (visibleReadout a ha haR K r p).mapState σ = (fromOriginal a ha haR p).mapState ρ) ↔ _
  constructor
  · rintro ⟨σ,hσ,he⟩
    refine ⟨σ,hσ,?_⟩
    rw [witnessReadout,QChannel.mapState_comp,he,toOriginal_fromOriginal]
  · rintro ⟨σ,hσ,he⟩
    refine ⟨σ,hσ,?_⟩
    rw [← he,witnessReadout,QChannel.mapState_comp,fromOriginal_toOriginal]

theorem rawStateSet_convex (K : Set N) {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (p : Point b R) : (rawStateSet data a ha haR K hr hrR hw p).IsConvex :=
  informationConvexOn_convex _ _ _ _ _ _

theorem rawStateSet_nonempty_iff (K : Set N) {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (p : Point b R) : (rawStateSet data a ha haR K hr hrR hw p).Nonempty ↔
      (witnessSet data a ha haR K r hrR p).Nonempty :=
  informationConvexOn_nonempty_iff _ _ _ _ _ _

theorem rawStateSet_empty {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a) (p : Point b R) :
    rawStateSet data a ha haR ∅ hr hrR hw p = TameStateFamily.rawStateSet data a ha haR hr hrR hw p := by
  exact informationConvexOn_congr_host (workingSource H p a ha haR) data hrR _ _ _ _ _
    (selectedWitnessRegion_empty b a (by positivity : 0<2*r))

theorem stateSet_empty {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a) (p : Point b R) :
    stateSet data a ha haR ∅ hr hrR hw p = TameStateFamily.stateSet data a ha haR hr hrR hw p := by
  unfold stateSet TameStateFamily.stateSet
  rw [rawStateSet_empty data a ha haR hr hrR hw p]

/-- Restricting a full positive witness gives a selected positive witness. -/
theorem full_stateSet_subset (K : Set N) {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (p : Point b R) :
    TameStateFamily.stateSet data a ha haR hr hrR hw p ⊆ stateSet data a ha haR K hr hrR hw p := by
  intro ρ hρ
  exact informationConvexOn_mono_host (workingSource H p a ha haR) data
    (visibleRegion_subset_selectedWitnessRegion b a K (2*r))
    (selectedWitnessRegion_subset_witnessRegion b a K (by positivity : 0<2*r)) hrR hρ

theorem stateSet_nonempty_iff (K : Set N) {r : ℝ} (hr : 0<r) (hrR : r≤R)
    (hw : 2*r<a) (p : Point b R) :
    (stateSet data a ha haR K hr hrR hw p).Nonempty ↔
      (witnessSet data a ha haR K r hrR p).Nonempty := by
  constructor
  · rintro ⟨ρ,hρ⟩
    obtain ⟨σ,hσ,_⟩ := (mem_stateSet_iff data a ha haR K hr hrR hw p ρ).mp hρ
    exact ⟨σ,hσ⟩
  · rintro ⟨σ,hσ⟩
    exact ⟨_,(mem_stateSet_iff data a ha haR K hr hrR hw p _).mpr ⟨σ,hσ,rfl⟩⟩

/-- Excluding more exterior components weakens the positive extension requirement. -/
theorem stateSet_mono_fixed {K L : Set N} (hKL : K⊆L) {r : ℝ} (hr : 0<r)
    (hrR : r≤R) (hw : 2*r<a) (p : Point b R) :
    stateSet data a ha haR K hr hrR hw p ⊆ stateSet data a ha haR L hr hrR hw p := by
  intro ρ hρ
  exact informationConvexOn_mono_host (workingSource H p a ha haR) data
    (visibleRegion_subset_selectedWitnessRegion b a L (2*r))
    (selectedWitnessRegion_antitone_fixed b a (2*r) hKL) hrR hρ

/-- When every exterior component is excluded, the witness is exactly the
visible state, with all admitted reference tests contained in that source region. -/
theorem rawStateSet_univ {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a) (p : Point b R) :
    rawStateSet data a ha haR Set.univ hr hrR hw p =
      {ρ | IsConsistentOn (workingSource H p a ha haR) data (visibleRegion b a) r hrR ρ} := by
  exact (informationConvexOn_congr_host (workingSource H p a ha haR) data hrR
    (visibleRegion b a) (selectedWitnessRegion b a Set.univ (2*r)) (visibleRegion b a)
    (visibleRegion_subset_selectedWitnessRegion b a Set.univ (2*r)) Subset.rfl
    (selectedWitnessRegion_univ b a (2*r))).trans
      (informationConvexOn_self _ _ _ _)

theorem stateSet_univ {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a) (p : Point b R) :
    stateSet data a ha haR Set.univ hr hrR hw p =
      {ρ | IsConsistentOn (workingSource H p a ha haR) data (visibleRegion b a) r hrR
        ((fromOriginal a ha haR p).mapState ρ)} := by
  unfold stateSet
  rw [rawStateSet_univ data a ha haR hr hrR hw p]
  rfl

variable (A : Type*) [Fintype A] [DecidableEq A]

def witnessSetWithAncilla (K : Set N) (r : ℝ) (hrR : r≤R) (p : Point b R) :
    StateSet (A × WitnessBasis (H:=H) a ha haR p K r) :=
  {σ | (QChannel.traceLeft A (WitnessBasis a ha haR p K r)).mapState σ ∈
    witnessSet data a ha haR K r hrR p}

def rawStateSetWithAncilla (K : Set N) {r : ℝ} (_hr : 0<r) (hrR : r≤R) (_hw : 2*r<a)
    (p : Point b R) : StateSet (A × VisibleBasis (H:=H) a ha haR p) :=
  (constraints (workingSource H p a ha haR) data (selectedWitnessRegion b a K (2*r)) r hrR).informationConvexWithAncilla
    A ((workingSource H p a ha haR).regionSites_mono
      (visibleRegion_subset_selectedWitnessRegion b a K (2*r)))

def stateSetWithAncilla (K : Set N) {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (p : Point b R) : StateSet (A × OriginalBasis (H:=H) p) :=
  {ρ | ((fromOriginal a ha haR p).ancilla A).mapState ρ ∈
    rawStateSetWithAncilla data a ha haR A K hr hrR hw p}

theorem mem_stateSetWithAncilla_iff (K : Set N) {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (p : Point b R) (ρ : QState (A × OriginalBasis (H:=H) p)) :
    ρ ∈ stateSetWithAncilla data a ha haR A K hr hrR hw p ↔
      ∃ σ : QState (A × WitnessBasis (H:=H) a ha haR p K r),
        σ ∈ witnessSetWithAncilla data a ha haR A K r hrR p ∧
          ((witnessReadout a ha haR K r p).ancilla A).mapState σ = ρ := by
  change (∃ σ,σ ∈ witnessSetWithAncilla data a ha haR A K r hrR p ∧
    ((visibleReadout a ha haR K r p).ancilla A).mapState σ =
      ((fromOriginal a ha haR p).ancilla A).mapState ρ) ↔ _
  constructor
  · rintro ⟨σ,hσ,he⟩
    refine ⟨σ,hσ,?_⟩
    rw [witnessReadout,QChannel.mapState_ancilla_comp,he,toOriginal_fromOriginal_ancilla]
  · rintro ⟨σ,hσ,he⟩
    refine ⟨σ,hσ,?_⟩
    rw [← he,witnessReadout,QChannel.mapState_ancilla_comp,fromOriginal_toOriginal_ancilla]

theorem rawStateSetWithAncilla_empty {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (p : Point b R) : rawStateSetWithAncilla data a ha haR A ∅ hr hrR hw p =
      TameStateFamily.rawStateSetWithAncilla data a ha haR A hr hrR hw p := by
  exact informationConvexWithAncilla_congr_host (workingSource H p a ha haR) data hrR
    (visibleRegion b a) (selectedWitnessRegion b a ∅ (2*r)) (witnessRegion b a (2*r))
    (visibleRegion_subset_selectedWitnessRegion b a ∅ (2*r))
    (visibleRegion_subset_witnessRegion b a (by positivity))
    (selectedWitnessRegion_empty b a (by positivity : 0<2*r)) A

theorem stateSetWithAncilla_empty {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (p : Point b R) : stateSetWithAncilla data a ha haR A ∅ hr hrR hw p =
      TameStateFamily.stateSetWithAncilla data a ha haR A hr hrR hw p := by
  unfold stateSetWithAncilla TameStateFamily.stateSetWithAncilla
  rw [rawStateSetWithAncilla_empty data a ha haR A hr hrR hw p]

theorem stateSetWithAncilla_nonempty_iff (K : Set N) {r : ℝ} (hr : 0<r) (hrR : r≤R)
    (hw : 2*r<a) (p : Point b R) :
    (stateSetWithAncilla data a ha haR A K hr hrR hw p).Nonempty ↔
      (witnessSetWithAncilla data a ha haR A K r hrR p).Nonempty := by
  constructor
  · rintro ⟨ρ,hρ⟩
    obtain ⟨σ,hσ,_⟩ :=
      (mem_stateSetWithAncilla_iff data a ha haR A K hr hrR hw p ρ).mp hρ
    exact ⟨σ,hσ⟩
  · rintro ⟨σ,hσ⟩
    exact ⟨_,(mem_stateSetWithAncilla_iff data a ha haR A K hr hrR hw p _).mpr ⟨σ,hσ,rfl⟩⟩

theorem stateSetWithAncilla_mono_fixed {K L : Set N} (hKL : K⊆L) {r : ℝ} (hr : 0<r)
    (hrR : r≤R) (hw : 2*r<a) (p : Point b R) :
    stateSetWithAncilla data a ha haR A K hr hrR hw p ⊆
      stateSetWithAncilla data a ha haR A L hr hrR hw p := by
  intro ρ hρ
  exact informationConvexWithAncilla_mono_host (workingSource H p a ha haR) data hrR
    (visibleRegion_subset_selectedWitnessRegion b a L (2*r))
    (selectedWitnessRegion_antitone_fixed b a (2*r) hKL) A hρ

theorem rawStateSetWithAncilla_univ {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (p : Point b R) : rawStateSetWithAncilla data a ha haR A Set.univ hr hrR hw p =
      {ρ | IsConsistentOn (workingSource H p a ha haR) data (visibleRegion b a) r hrR
        ((QChannel.traceLeft A (VisibleBasis (H:=H) a ha haR p)).mapState ρ)} := by
  exact (informationConvexWithAncilla_congr_host (workingSource H p a ha haR) data hrR
    (visibleRegion b a) (selectedWitnessRegion b a Set.univ (2*r)) (visibleRegion b a)
    (visibleRegion_subset_selectedWitnessRegion b a Set.univ (2*r)) Subset.rfl
    (selectedWitnessRegion_univ b a (2*r)) A).trans
      (informationConvexWithAncilla_self _ _ _ _ A)

theorem stateSetWithAncilla_univ {r : ℝ} (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (p : Point b R) : stateSetWithAncilla data a ha haR A Set.univ hr hrR hw p =
      {ρ | IsConsistentOn (workingSource H p a ha haR) data (visibleRegion b a) r hrR
        ((QChannel.traceLeft A (VisibleBasis (H:=H) a ha haR p)).mapState
          (((fromOriginal a ha haR p).ancilla A).mapState ρ))} := by
  unfold stateSetWithAncilla
  rw [rawStateSetWithAncilla_univ data a ha haR A hr hrR hw p]
  rfl

/-- The actual channel discarding only the excluded exterior occurrences. -/
def fullRestriction (K : Set N) {r : ℝ} (hr : 0<r) (p : Point b R) :
    QChannel (TameStateFamily.WitnessBasis (H:=H) a ha haR p r)
      (WitnessBasis (H:=H) a ha haR p K r) :=
  (workingSource H p a ha haR).restriction
    (selectedWitnessRegion_subset_witnessRegion b a K (by positivity : 0<2*r))

theorem witnessReadout_fullRestriction (K : Set N) {r : ℝ} (hr : 0<r) (p : Point b R)
    (X : Operator (TameStateFamily.WitnessBasis (H:=H) a ha haR p r)) :
    (witnessReadout a ha haR K r p).toLinearMap
      ((fullRestriction a ha haR K hr p).toLinearMap X) =
      (TameStateFamily.witnessReadout a ha haR hr p).toLinearMap X := by
  change (toOriginal a ha haR p).toLinearMap
    ((visibleReadout a ha haR K r p).toLinearMap
      ((fullRestriction a ha haR K hr p).toLinearMap X)) =
    (toOriginal a ha haR p).toLinearMap ((TameStateFamily.visibleReadout a ha haR hr p).toLinearMap X)
  apply congrArg (toOriginal a ha haR p).toLinearMap
  exact FiniteSystem.restriction_comp
    ((workingSource H p a ha haR).regionSites_mono
      (selectedWitnessRegion_subset_witnessRegion b a K (by positivity : 0<2*r)))
    ((workingSource H p a ha haR).regionSites_mono
      (visibleRegion_subset_selectedWitnessRegion b a K (2*r))) X

theorem witnessReadout_fullRestriction_ancilla (K : Set N) {r : ℝ} (hr : 0<r) (p : Point b R)
    (X : Operator (A × TameStateFamily.WitnessBasis (H:=H) a ha haR p r)) :
    ((witnessReadout a ha haR K r p).ancilla A).toLinearMap
      (((fullRestriction a ha haR K hr p).ancilla A).toLinearMap X) =
      ((TameStateFamily.witnessReadout a ha haR hr p).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (witnessReadout_fullRestriction a ha haR K hr p
    (Matrix.bipartiteBlock X i j)) x) y

/-- The original full joint witness restricts to a selected joint witness,
retaining every correlation with the spectator and every selected occurrence. -/
theorem full_stateSetWithAncilla_subset (K : Set N) {r : ℝ}
    (hr : 0<r) (hrR : r≤R) (hw : 2*r<a) (p : Point b R) :
    TameStateFamily.stateSetWithAncilla data a ha haR A hr hrR hw p ⊆
      stateSetWithAncilla data a ha haR A K hr hrR hw p := by
  intro ρ hρ
  obtain ⟨σ,hσ,he⟩ :=
    (TameStateFamily.mem_stateSetWithAncilla_iff data a ha haR A hr hrR hw p ρ).mp hρ
  apply (mem_stateSetWithAncilla_iff data a ha haR A K hr hrR hw p ρ).mpr
  refine ⟨((fullRestriction a ha haR K hr p).ancilla A).mapState σ,?_,?_⟩
  · have htrace :
        (QChannel.traceLeft A (WitnessBasis a ha haR p K r)).mapState
          (((fullRestriction a ha haR K hr p).ancilla A).mapState σ) =
        (fullRestriction a ha haR K hr p).mapState
          ((QChannel.traceLeft A (TameStateFamily.WitnessBasis a ha haR p r)).mapState σ) := by
      apply QState.ext
      exact FiniteSystem.ancilla_traceLeft (fullRestriction a ha haR K hr p) σ.val
    change IsConsistentOn (workingSource H p a ha haR) data
      (selectedWitnessRegion b a K (2*r)) r hrR
      ((QChannel.traceLeft A (WitnessBasis a ha haR p K r)).mapState
        (((fullRestriction a ha haR K hr p).ancilla A).mapState σ))
    rw [htrace]
    exact IsConsistentOn.restrict (workingSource H p a ha haR) data hσ
      (selectedWitnessRegion_subset_witnessRegion b a K (by positivity : 0<2*r))
  · apply QState.ext
    exact (witnessReadout_fullRestriction_ancilla a ha haR A K hr p σ.val).trans
      (congrArg QState.val he)

end ExtendibilityPaper.TameSelectedStateFamily

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameSelectedStateFamily.stateSet,
      ``ExtendibilityPaper.TameSelectedStateFamily.mem_stateSet_iff,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSet_empty,
      ``ExtendibilityPaper.TameSelectedStateFamily.full_stateSet_subset,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSet_nonempty_iff,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSet_mono_fixed,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSet_univ,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla,
      ``ExtendibilityPaper.TameSelectedStateFamily.mem_stateSetWithAncilla_iff,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla_empty,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla_nonempty_iff,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla_mono_fixed,
      ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla_univ,
      ``ExtendibilityPaper.TameSelectedStateFamily.witnessReadout_fullRestriction_ancilla,
      ``ExtendibilityPaper.TameSelectedStateFamily.full_stateSetWithAncilla_subset] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

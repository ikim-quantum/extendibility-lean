import ExtendibilityPaper.SectionSeven.ArbitraryBall
import ExtendibilityPaper.MainTransport
import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness
import ExtendibilityPaper.Quantum.DomainConstraints
import ExtendibilityPaper.Quantum.RoundBallUniqueness
import ExtendibilityPaper.Geometry.SelectedWitnessImageBounds
import ExtendibilityPaper.Geometry.NormalNearestOrthogonality
import ExtendibilityPaper.Geometry.WorkingCollarChart
import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportCore

/-!
# Uniqueness on an embedded ball joined to a geometric ball inside its own window

Manuscript reference: Proposition `prop:ball-unique-0` (the embedded-isotopy
statement preceding the isomorphism theorem).

The conclusion is on the physical spins of the endpoint `Y = f₁(M)`, for the
information convex set of Definition `def:ICS`: a visible state has one
positive extension to `Y⁺ = B_{2r}(Y)` whose marginal on every radius-`r` ball
meeting `Y` is the reference state. Only those balls are tested, and only
reference balls inside `Y⁺` need to be available in the data domain.

Every slice is tame at the radius `r` itself: normal curvature at most `1/r`
and an inward `r`-collar. No larger tame radius is used at the endpoint or
along the path, and the witness is never extended beyond `Y⁺`. The extended
image `f_{+2r}(M^{+2r})` is shown to be the metric neighbourhood `B_{2r}(f(M))`,
so the containment hypothesis is the manuscript's.

The library constructs geometric gates only when the curvature radius exceeds
the gate radius by a dimension-only factor. The gates here therefore have a
working scale `g ≤ (MainScales.constants d).macroscopic * r`, and microscopic
extendibility is assumed for the scheduled family at `(micro, g)`. The
manuscript runs its gates at the reference scale `r`. For that scale,
`EmbeddedIsotopyUniquenessCircuit` reduces uniqueness to a physical circuit
of radius-`r` gates.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness

open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameNearbyBidirectional ImmersedConstraints FiniteSystem

universe u v w

/-! ### Reference data at the reference radius, on a window -/

section WindowData

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U V : Set E} {R Q : ℝ}
variable (data : BallDataOn H U R) (hQR : Q ≤ R)
variable (hadm : ∀ c, ball c Q ⊆ V → ball c R ⊆ U)

/-- The radius-`Q` references of the supplied data, as data on a window `V`.
A ball is admitted when it lies in `V`; `hadm` records that the supplied data
contain its reference. No new reference state is introduced. -/
def windowData : BallDataOn H V Q where
  state c hc := data.reference Q hQR c (hadm c hc)
  overlap c d hc hd := data.reference_overlap hQR hQR c d (hadm c hc) (hadm d hd)

/-- Finite marginals below the window radius are those of the supplied data. -/
theorem windowData_finiteMarginal (t : Finset H.Site) (c : E) (hc : ball c Q ⊆ V)
    (ht : t ⊆ H.regionSites (ball c Q) Metric.isBounded_ball) :
    (windowData data hQR hadm).finiteMarginal t c hc ht =
      data.finiteMarginal t c (hadm c hc)
        (ht.trans (H.regionSites_mono _ _ (ball_subset_ball hQR))) := by
  apply QState.ext
  exact restriction_comp (H := H.siteBasis)
    (s := H.regionSites (ball c R) Metric.isBounded_ball)
    (t := H.regionSites (ball c Q) Metric.isBounded_ball) (u := t)
    (H.regionSites_mono _ _ (ball_subset_ball hQR)) ht (data.state c (hadm c hc)).val

/-- Complete recipe references are unchanged, with all joint correlations. -/
theorem windowData_recipeReference (q : Configuration E) (c : E) (hc : ball c Q ⊆ V)
    (hgeom : q.support ⊆ ball c Q) :
    Admission.reference (windowData data hQR hadm) q c hc hgeom =
      Admission.reference data q c (hadm c hc) (hgeom.trans (ball_subset_ball hQR)) :=
  windowData_finiteMarginal data hQR hadm _ c hc
    (q.ambientConfiguration_support_subset H (Admission.supportBounded hgeom)
      Metric.isBounded_ball hgeom)

/-- Geometric extendibility of the supplied data gives the same property of
its window references, with the complete physical support reference. -/
theorem windowData_extendible {Γ : Set (Configuration E)}
    (hdata : Admission.IsReferenceExtendible data Γ) :
    Admission.IsReferenceExtendible (windowData data hQR hadm) Γ := by
  dsimp only [Admission.IsReferenceExtendible] at hdata ⊢
  intro q hq c hc hgeom
  let cfg := q.ambientConfiguration H (Admission.supportBounded hgeom)
  have href := windowData_recipeReference data hQR hadm q c hc hgeom
  have h : cfg.Extendible H.siteBasis
      (Admission.reference data q c (hadm c hc) (hgeom.trans (ball_subset_ball hQR))) :=
    hdata q hq c (hadm c hc) (hgeom.trans (ball_subset_ball hQR))
  exact (congrArg (cfg.Extendible H.siteBasis) href).mpr h

end WindowData

/-! ### The information convex set of Definition `def:ICS` on physical spins -/

section Physical

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U : Set E} {dataR r : ℝ}

omit [ProperSpace E] in
/-- A reference ball meeting `Y` lies in the open `2r`-neighbourhood `Y⁺`. -/
theorem ball_subset_thickening_of_meets {Y : Set E} {c : E} {r : ℝ}
    (h : (ball c r ∩ Y).Nonempty) : ball c r ⊆ thickening (2*r) Y := by
  obtain ⟨y, hyc, hyY⟩ := h
  intro x hx
  rw [mem_thickening_iff]
  refine ⟨y, hyY, ?_⟩
  have h1 : dist x c < r := hx
  have h2 : dist y c < r := hyc
  have h3 := dist_triangle x c y
  rw [dist_comm c y] at h3
  linarith

/-- An extension to `Y⁺ = B_{2r}(Y)` whose marginal on every radius-`r` ball
of `Γ₁(Y)` (the balls meeting `Y`) is the reference state. -/
def IsWitness (data : BallDataOn H U dataR) (r : ℝ) (hrR : r ≤ dataR) (Y : Set E)
    (hY : Bornology.IsBounded Y)
    (σ : H.RegionState (thickening (2*r) Y) hY.thickening) : Prop :=
  ∀ c (hmeet : (ball c r ∩ Y).Nonempty) (hc : ball c dataR ⊆ U),
    (H.restriction isBounded_ball hY.thickening
      (ball_subset_thickening_of_meets hmeet)).mapState σ = data.reference r hrR c hc

/-- `IC(Y)` of Definition `def:ICS`, on the physical spins of `Y`. -/
def informationConvex (data : BallDataOn H U dataR) (hr : 0 < r) (hrR : r ≤ dataR)
    (Y : Set E) (hY : Bornology.IsBounded Y) : StateSet (H.RegionBasis Y hY) :=
  {ρ | ∃ σ : H.RegionState (thickening (2*r) Y) hY.thickening,
    IsWitness data r hrR Y hY σ ∧
    (H.restriction hY hY.thickening
      (self_subset_thickening (by positivity) Y)).mapState σ = ρ}

/-- Testing every reference ball inside `Y⁺`, as the domain form does, can
only shrink the set. -/
theorem domain_informationConvexOn_subset (data : BallDataOn H U dataR) (hr : 0 < r)
    (hrR : r ≤ dataR) (Y : Set E) (hY : Bornology.IsBounded Y) :
    data.informationConvexOn Y (thickening (2*r) Y) hY hY.thickening
      (self_subset_thickening (by positivity) Y) r hrR ⊆
      informationConvex data hr hrR Y hY := by
  rintro ρ ⟨σ, hσ, rfl⟩
  refine ⟨σ, ?_, rfl⟩
  intro c hmeet hc
  exact hσ ⟨c, ball_subset_thickening_of_meets hmeet, hc⟩

end Physical

/-! ### The outer collar inside the metric neighbourhood -/

section Geometry

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- Each point of the completed source lies within the collar depth of the
visible image. -/
theorem completedMap_near_range (p : Point b R) (a : ℝ) (z : WorkingCollar.Completion b a) :
    ∃ y ∈ range p.f.map, dist (p.completedMap a z) y = -z.val.2 := by
  obtain ⟨z, rfl⟩ := WorkingCollar.cover_surjective b a z
  cases z with
  | inl x =>
    refine ⟨p.f.map x, mem_range_self x, ?_⟩
    simp only [WorkingCollar.cover, Sum.elim_inl, Point.completedMap_original, dist_self,
      WorkingCollar.original_val, neg_zero]
  | inr x =>
    refine ⟨p.f.map (b.inclusion x.1), mem_range_self _, ?_⟩
    simp only [WorkingCollar.cover, Sum.elim_inr, WorkingCollar.outer_val]
    exact p.completedMap_outer_dist a x

/-- The extended immersion sends the open outer `w`-collar into the open
metric `w`-neighbourhood of the visible image. -/
theorem completed_image_subset_thickening (p : Point b R) (a w : ℝ) :
    p.completedMap a '' WorkingCollar.witnessRegion b a w ⊆ thickening w (range p.f.map) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, hd⟩ := completedMap_near_range p a z
  rw [mem_thickening_iff]
  refine ⟨y, hy, ?_⟩
  rw [hd]
  have : -w < z.val.2 := hz
  linarith

/-- An embedded outer collar stays embedded at every smaller width. -/
theorem injOn_completedMap_mono (p : Point b R) {a c w v : ℝ} (hac : a ≤ c) (hwv : w ≤ v)
    (h : InjOn (p.completedMap c) (WorkingCollar.witnessRegion b c v)) :
    InjOn (p.completedMap a) (WorkingCollar.witnessRegion b a w) := by
  intro x hx y hy hxy
  apply WorkingCollar.inclusion_injective hac
  apply h
  · exact WorkingCollar.witnessRegion_mono b c hwv hx
  · exact WorkingCollar.witnessRegion_mono b c hwv hy
  · rw [p.completedMap_inclusion hac, p.completedMap_inclusion hac, hxy]

/-- Reference balls around the working completion stay in any window that
contains the corresponding metric neighbourhood of the slice. -/
theorem hasDataBuffer_of_thickening (p : Point b R) {V : Set (Ambient d)} {a : ℝ}
    (ha : 0 ≤ a) (hV : thickening (a + R) (range p.f.map) ⊆ V) : p.HasDataBuffer V a := by
  intro z x hx
  obtain ⟨y, hy, hd⟩ := completedMap_near_range p a z
  apply hV
  rw [mem_thickening_iff]
  refine ⟨y, hy, ?_⟩
  have h1 : dist x (p.completedMap a z) < R := hx
  have h2 := dist_triangle x (p.completedMap a z) y
  have h3 : -z.val.2 ≤ a := by
    rcases z.property with h | h
    · rw [h, neg_zero]
      exact ha
    · linarith [h.2.1]
  linarith

end Geometry

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U V : Set (Ambient d)}
variable {dataR r g micro : ℝ}

/-! ### From a witness on `Y⁺` to a witness on the strict working collar -/

private theorem eight_nonneg {g : ℝ} (hg : 0 < g) : 0 ≤ 8*g := by linarith

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
theorem range_isBounded (p : Point b r) : Bornology.IsBounded (range p.f.map) :=
  (isCompact_range p.f.map.contMDiff.continuous).isBounded

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- The strict `2g`-collar of the working completion lies in `Y⁺`. -/
theorem window_subset (p : Point b r) (hg : 0 < g) (hgr : 8*g < r) :
    p.completedMap (8*g) '' WorkingCollar.witnessRegion b (8*g) (2*g) ⊆
      thickening (2*r) (range p.f.map) :=
  (completed_image_subset_thickening p (8*g) (2*g)).trans
    (thickening_mono (by linarith) _)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
theorem boundaryMap_eq (p : Point b r) (n : N) :
    p.f.boundaryMap n = p.f.map (b.inclusion n) := by
  rcases p with ⟨f, h, normal, hR, hc, hu⟩
  cases h
  rfl

/-- **The outer collar fills the metric neighbourhood.** Every point within
distance `δ` of the visible image is reached by the extended immersion on the
open outer `δ`-collar: its nearest point lies on the boundary image, and the
displacement is the outward normal. No curvature bound or injectivity of the
collar is used, and `δ` may exceed the tame radius. -/
theorem thickening_subset_completed_image (p : Point b r) {a δ : ℝ} (hδa : δ ≤ a) :
    thickening δ (range p.f.map) ⊆
      p.completedMap a '' WorkingCollar.witnessRegion b a δ := by
  intro y hy
  obtain ⟨z, hzY, hyz⟩ := mem_thickening_iff.mp hy
  have hδ : 0 < δ := lt_of_le_of_lt dist_nonneg hyz
  have hcompact : IsCompact (range p.f.map) := isCompact_range p.f.map.contMDiff.continuous
  by_cases hyY : y ∈ range p.f.map
  · obtain ⟨x, rfl⟩ := hyY
    refine ⟨WorkingCollar.original b a x, ?_, p.completedMap_original a x⟩
    change -δ < (0:ℝ)
    linarith
  obtain ⟨q, hqY, hq⟩ := hcompact.exists_infDist_eq_dist ⟨z, hzY⟩ y
  have hmin : ∀ w ∈ range p.f.map, dist y q ≤ dist y w :=
    fun w hw => hq ▸ infDist_le_dist_of_mem hw
  have hs : 0 < dist y q := dist_pos.mpr (fun h => hyY (h ▸ hqY))
  have hsδ : dist y q < δ := (hmin z hzY).trans_lt hyz
  have hfront : q ∈ frontier (range p.f.map) := by
    refine ⟨subset_closure hqY, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let c := min (1/2 : ℝ) (ε / (2 * dist y q))
    have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
    have hc1 : c ≤ 1/2 := min_le_left _ _
    have hc2 : c * dist y q ≤ ε/2 := by
      have hle : c ≤ ε / (2 * dist y q) := min_le_right _ _
      calc c * dist y q ≤ ε / (2 * dist y q) * dist y q :=
            mul_le_mul_of_nonneg_right hle hs.le
        _ = ε/2 := by field_simp
    let q' := q + c • (y - q)
    have hq'ball : q' ∈ ball q ε := by
      rw [mem_ball, dist_eq_norm]
      have he : q' - q = c • (y - q) := by simp only [q', add_sub_cancel_left]
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, ← dist_eq_norm]
      linarith
    have hd : dist y q' = (1 - c) * dist y q := by
      rw [dist_eq_norm]
      have he : y - q' = (1 - c) • (y - q) := by
        simp only [q']
        module
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← dist_eq_norm]
    have hle := hmin q' (hball hq'ball)
    rw [hd] at hle
    nlinarith
  obtain ⟨n, hn⟩ := SectionNine.MovingAnnuli.frontier_map_subset p hfront
  have hbmin : ∀ m, dist y (p.f.boundaryMap n) ≤ dist y (p.f.boundaryMap m) := by
    intro m
    rw [hn]
    exact hmin _ ⟨p.f.boundary.inclusion m, rfl⟩
  obtain ⟨t, hyt, habs⟩ := p.f.normal_direction_of_distance_minimizer p.normal y n hbmin
  rw [hn] at habs
  have htpos : 0 < t := by
    by_contra hneg
    push Not at hneg
    have ht : t = -dist y q := by rw [← habs, abs_of_nonpos hneg]; ring
    let c := min (r/2) (dist y q / 2)
    have hc0 : 0 < c := lt_min (half_pos p.positive) (half_pos hs)
    have hcR : c < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self p.positive)
    have hcs : c < dist y q := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hs)
    let pt : N × EuclideanHalfSpace 1 := (n, WorkingCollar.inwardHalf c)
    have hpar : ImmersedRegion.collarParameter pt = c := by
      change (WorkingCollar.inwardHalf c).val 0 = c
      rw [WorkingCollar.inwardHalf_coord, max_eq_right hc0.le]
    have hpt : pt ∈ p.collar.chart.source := by
      rw [p.collar.source_eq]
      change ImmersedRegion.collarParameter pt < r
      rw [hpar]
      exact hcR
    have hform := p.collar.normal_formula pt hpt
    rw [hpar] at hform
    have hmem : p.f.boundaryMap n - c • p.normal.map n ∈ range p.f.map := ⟨_, hform⟩
    have he : y - (p.f.boundaryMap n - c • p.normal.map n) = (t + c) • p.normal.map n := by
      conv_lhs => rw [hyt]
      module
    have hd : dist y (p.f.boundaryMap n - c • p.normal.map n) = dist y q - c := by
      rw [dist_eq_norm, he, norm_smul, p.normal.norm_one, mul_one, Real.norm_eq_abs, ht,
        abs_of_neg (by linarith)]
      ring
    have hle := hmin _ hmem
    rw [hd] at hle
    linarith
  have hts : t = dist y q := by rw [← habs, abs_of_pos htpos]
  refine ⟨WorkingCollar.outer b a (n, ⟨-t, by constructor <;> linarith⟩), ?_, ?_⟩
  · change -δ < -t
    linarith
  · rw [p.completedMap_outer]
    refine Eq.trans ?_ hyt.symm
    rw [boundaryMap_eq]
    simp only [neg_smul, sub_neg_eq_add]

/-- The image of the open outer `δ`-collar is exactly the open metric
`δ`-neighbourhood: `f_{+δ}(M^{+δ}) = B_δ(f(M))`. -/
theorem completed_image_eq_thickening (p : Point b r) {a δ : ℝ} (hδa : δ ≤ a) :
    p.completedMap a '' WorkingCollar.witnessRegion b a δ = thickening δ (range p.f.map) :=
  Subset.antisymm (completed_image_subset_thickening p a δ)
    (thickening_subset_completed_image p hδa)

/-- Restricting a witness on `Y⁺` to the embedded strict `2g`-collar gives a
witness for the working-scale constraints: each radius-`g` branch sits in the
radius-`r` reference ball with the same center, and that ball meets `Y`. -/
theorem toSource_isConsistent (data : BallDataOn H U dataR) (hrR : r ≤ dataR)
    (p : Point b r) (hg : 0 < g) (hgr : 8*g < r)
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range p.f.map) → ball c dataR ⊆ U)
    (hemb : InjOn (p.completedMap (8*g)) (WorkingCollar.witnessRegion b (8*g) (2*g)))
    (σ : H.RegionState (thickening (2*r) (range p.f.map)) (range_isBounded p).thickening)
    (hσ : IsWitness data r hrR (range p.f.map) (range_isBounded p) σ) :
    (FiniteEmbeddedWitness.toSource (workingSource H p (8*g) (eight_nonneg hg) hgr) hemb
        (range_isBounded p).thickening (window_subset p hg hgr)).mapState σ ∈
      witnessSet (windowData data hrR hadm) (8*g) (eight_nonneg hg) hgr g (by linarith) p := by
  let s := workingSource H p (8*g) (eight_nonneg hg) hgr
  have hY := range_isBounded p
  have hWV := window_subset p hg hgr
  change IsConsistentOn s (windowData data hrR hadm) _ g _ _
  apply (isConsistentOn_iff_reference_equations s _ _ _ _).mpr
  intro q
  have he : q.branch.toPhysical.mapState ((s.restriction q.patch_subset).mapState
        ((FiniteEmbeddedWitness.toSource s hemb hY.thickening hWV).mapState σ)) =
      (H.restriction isBounded_ball (hY.thickening.subset hWV)
        (FiniteEmbeddedWitness.branch_ball_subset s q.branch q.patch_subset)).mapState
          ((FiniteEmbeddedWitness.toPhysical s hemb (hY.thickening.subset hWV)).mapState
            ((FiniteEmbeddedWitness.toSource s hemb hY.thickening hWV).mapState σ)) := by
    apply QState.ext
    exact FiniteEmbeddedWitness.branch_readout s hemb (hY.thickening.subset hWV)
      q.branch q.patch_subset _
  rw [he, FiniteEmbeddedWitness.toPhysical_toSource, H.restriction_trans]
  have hcenter : q.center ∈ thickening (2*g) (range p.f.map) :=
    completed_image_subset_thickening p (8*g) (2*g)
      (FiniteEmbeddedWitness.branch_ball_subset s q.branch q.patch_subset (mem_ball_self hg))
  obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp hcenter
  have hmeet : (ball q.center r ∩ range p.f.map).Nonempty :=
    ⟨y, by rw [mem_ball, dist_comm]; linarith, hy⟩
  have h1 := hσ q.center hmeet (hadm _ q.data_admitted)
  have h2 := congrArg (H.restriction isBounded_ball isBounded_ball
    (ball_subset_ball (show g ≤ r by linarith))).mapState h1
  rw [H.restriction_trans] at h2
  exact h2

/-- **Reduction to the working scale.** If the working-scale fibre of the
`r`-tame endpoint is a subsingleton and its outer `2g`-collar is embedded,
then `IC(Y)` of Definition `def:ICS` at the reference radius `r` is a
subsingleton. Both witnesses live on `Y⁺ = B_{2r}(Y)` only. -/
theorem informationConvex_subsingleton_of_fine (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (p : Point b r) (hg : 0 < g) (hgr : 8*g < r)
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range p.f.map) → ball c dataR ⊆ U)
    (hemb : InjOn (p.completedMap (8*g)) (WorkingCollar.witnessRegion b (8*g) (2*g)))
    (hfine : (states (windowData data hrR hadm) hg hgr (by linarith) p).Subsingleton) :
    (informationConvex data hr hrR (range p.f.map) (range_isBounded p)).Subsingleton := by
  rintro ρ ⟨σ, hσ, rfl⟩ ρ' ⟨σ', hσ', rfl⟩
  let s := workingSource H p (8*g) (eight_nonneg hg) hgr
  have hY := range_isBounded p
  have hWV := window_subset p hg hgr
  have hvisW : WorkingCollar.visibleRegion b (8*g) ⊆
      WorkingCollar.witnessRegion b (8*g) (2*g) :=
    WorkingCollar.visibleRegion_subset_witnessRegion b (8*g) (by positivity)
  have hYvis : range p.f.map ⊆ s.map '' WorkingCollar.visibleRegion b (8*g) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨WorkingCollar.original b _ x, ⟨x, rfl⟩, p.completedMap_original _ x⟩
  have hraw : (rawStateSet (windowData data hrR hadm) (8*g) (eight_nonneg hg) hgr hg
      (by linarith) (by linarith) p).Subsingleton :=
    (coordinateIso (windowData data hrR hadm) (8*g) (eight_nonneg hg) hgr hg
      (by linarith) (by linarith) p).subsingleton_iff.mpr hfine
  have heq : (s.restriction hvisW).mapState
        ((FiniteEmbeddedWitness.toSource s hemb hY.thickening hWV).mapState σ) =
      (s.restriction hvisW).mapState
        ((FiniteEmbeddedWitness.toSource s hemb hY.thickening hWV).mapState σ') :=
    hraw ⟨_, toSource_isConsistent data hrR p hg hgr hadm hemb σ hσ, rfl⟩
      ⟨_, toSource_isConsistent data hrR p hg hgr hadm hemb σ' hσ', rfl⟩
  have key : ∀ σ₀ : H.RegionState (thickening (2*r) (range p.f.map)) hY.thickening,
      (H.restriction hY hY.thickening (self_subset_thickening (by positivity) _)).mapState σ₀ =
      (H.restriction hY (hY.thickening.subset ((image_mono hvisW).trans hWV)) hYvis).mapState
        ((FiniteEmbeddedWitness.toPhysical s (hemb.mono hvisW)
            (hY.thickening.subset ((image_mono hvisW).trans hWV))).mapState
          ((s.restriction hvisW).mapState
            ((FiniteEmbeddedWitness.toSource s hemb hY.thickening hWV).mapState σ₀))) := by
    intro σ₀
    rw [FiniteEmbeddedWitness.restriction_toSource s hemb hY.thickening hWV hvisW σ₀,
      FiniteEmbeddedWitness.toPhysical_toSource, H.restriction_trans]
  rw [key σ, key σ', heq]

/-! ### Transport inside the window and the round seed -/

/-- At a geometric ball the working fibre is the round-ball fibre, on the
original spin occurrences, for data on any domain. -/
theorem round_fiber_eq (D : BallDataOn H V r) (center : Ambient d) (hr : 0 < r)
    (hg : 0 < g) (hw : 8*g < r) (hgr : g ≤ r) :
    states D hg hw hgr (RoundBall.point d center r hr) =
      RoundBallStateFamily.stateSet D center r g hg hgr hgr := by
  change TameStateFamily.stateSet D (8*g) _ _ _ _ _ _ = _
  rw [TameStateFamily.stateSet_width_eq (c := 3*g) _ _ (by positivity)
    (by linarith) D hg hgr _ (by linarith)]
  rfl

private theorem immersion_ext {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace d) X] [ChartedSpace (Ambient (d-1)) Y]
    (f f' : ImmersedRegion d X Y) (hb : f.boundary = f'.boundary)
    (he : ∀ x, f.map x = f'.map x) : f = f' := by
  have hm : f.map = f'.map := ContMDiffMap.ext he
  cases f
  cases f'
  cases hb
  cases hm
  rfl

/-- **Working-scale uniqueness along a path in the window.** A continuous
path of `r`-tame regions starts at an embedded geometric `r`-ball. Along the
path every reference ball around the working completion is in the window `V`
of the data. Then the working-scale fibre of the endpoint has at most one
state. The data are given on `V` only, and their radius is the tame radius. -/
theorem fine_subsingleton_of_path (D : BallDataOn H V r) (hr : 0 < r)
    (hg : 0 < g) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic * g)
    (hscale : g ≤ (MainScales.constants d).macroscopic * r)
    (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro g))
    (γ : unitInterval → Point b r) (hγ : Continuous γ)
    (hbuffer : ∀ t, (γ t).HasDataBuffer V (8*g))
    (center : Ambient d) (hround : range (γ 0).f.map = closedBall center r)
    (hinj : Function.Injective (γ 0).f.map)
    (hseed : ∀ x ∈ ball center (r + 2*g), ball x r ⊆ V) :
    (states D hg (MainScales.constants_working_width_lt hg hscale)
      (MainScales.constants_reference_le_data hg hscale) (γ 1)).Subsingleton := by
  have hw := MainScales.constants_working_width_lt hg hscale
  have hgr := MainScales.constants_reference_le_data hg hscale
  let T := TameTransport.bufferedTransport.{u,v,w,0} (b := b) D hg hmicro hsmall hscale hD
  let Γ : Path (⟨γ 0, hbuffer 0⟩ : BufferedPoint b r (8*g) V) ⟨γ 1, hbuffer 1⟩ :=
    { toFun := fun t => ⟨γ t, hbuffer t⟩
      continuous_toFun := hγ.subtype_mk _
      source' := rfl
      target' := rfl }
  apply (T.comparison Γ).subsingleton_iff.mp
  let s := RoundBall.point d center r hr
  obtain ⟨A, hA, _⟩ := SectionNine.BridgeFrame.diffeomorph_of_matching_sheets
    s.f (γ 0).f (fun _ : Unit => univ) (fun _ => univ)
    (fun _ => isClosed_univ) (fun _ => isClosed_univ)
    (fun _ => ⟨(), mem_univ _⟩) (fun _ => ⟨(), mem_univ _⟩)
    (fun _ => (RoundBall.physicalMap_injective d center r hr).injOn) (fun _ => hinj.injOn)
    (fun _ _ => by simp only [inter_self, image_univ]; exact
      (RoundBall.physicalMap_range d center r hr).trans hround.symm)
  let e := BoundaryCoordinates.reparametrize s (γ 0) A
  have hpoint : e.point (γ 0) = s := by
    apply Point.eq_of_immersion_eq
    apply immersion_ext
    · rfl
    · exact hA
  let E := reparametrizedFiber e (γ 0) D (a := 8*g) (by positivity) hw hg hgr (by linarith)
  apply E.subsingleton_iff.mp
  rw [hpoint]
  change (states D hg hw hgr (RoundBall.point d center r hr)).Subsingleton
  rw [round_fiber_eq D center hr hg hw hgr]
  exact RoundBallUniqueness.stateSet_subsingleton_on D center r g hg hgr hgr hmicro
    (MainScales.microscopic_bound hsmall) hseed hD

/-! ### Proposition `prop:ball-unique-0` -/

/-- **Uniqueness on an embedded ball, tame-path form.** `γ` is a continuous
path of regions that are tame at the reference radius `r` itself. It starts at
an embedded geometric `r`-ball. The extended image `(f_t)_{+2r}(M^{+2r})` of
every slice lies in the terminal one, which is `Y⁺ = B_{2r}(Y)`. The terminal
outer `2r`-collar is embedded, and the reference balls inside `Y⁺` are
available. Then `IC(Y)` of Definition `def:ICS` has at most one state.

Intermediate slices need not be embedded. Gates are built at the working
scale `g`, a dimension-only fraction of `r`. -/
theorem informationConvex_subsingleton_of_tame_path (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (hg : 0 < g) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic * g)
    (hscale : g ≤ (MainScales.constants d).macroscopic * r)
    (hD : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro g))
    (γ : unitInterval → Point b r) (hγ : Continuous γ)
    (center : Ambient d) (hround : range (γ 0).f.map = closedBall center r)
    (hinj : Function.Injective (γ 0).f.map)
    (hcollar : ∀ t, (γ t).completedMap (2*r) '' WorkingCollar.witnessRegion b (2*r) (2*r) ⊆
      (γ 1).completedMap (2*r) '' WorkingCollar.witnessRegion b (2*r) (2*r))
    (hemb : InjOn ((γ 1).completedMap (2*r)) (WorkingCollar.witnessRegion b (2*r) (2*r)))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range (γ 1).f.map) → ball c dataR ⊆ U) :
    (informationConvex data hr hrR (range (γ 1).f.map)
      (range_isBounded (γ 1))).Subsingleton := by
  have hcontain : ∀ t, thickening (2*r) (range (γ t).f.map) ⊆
      thickening (2*r) (range (γ 1).f.map) := fun t => by
    rw [← completed_image_eq_thickening (γ t) le_rfl,
      ← completed_image_eq_thickening (γ 1) le_rfl]
    exact hcollar t
  have hw := MainScales.constants_working_width_lt hg hscale
  apply informationConvex_subsingleton_of_fine data hr hrR (γ 1) hg hw hadm
    (injOn_completedMap_mono (γ 1) (by linarith) (by linarith) hemb)
  apply fine_subsingleton_of_path (windowData data hrR hadm) hr hg hmicro hsmall hscale
    (windowData_extendible data hrR hadm hD) γ hγ ?_ center hround hinj ?_
  · intro t
    apply hasDataBuffer_of_thickening (γ t) (eight_nonneg hg)
    exact (thickening_mono (by linarith) _).trans (hcontain t)
  · intro x hx
    refine Subset.trans ?_ (hcontain 0)
    rw [hround, thickening_closedBall (by linarith) hr.le]
    intro y hy
    have h1 : dist y x < r := hy
    have h2 : dist x center < r + 2*g := hx
    have h3 := dist_triangle y x center
    rw [mem_ball]
    linarith

/-- **Uniqueness on an embedded ball, isotopy form** (manuscript Proposition
`prop:ball-unique-0`). `F` is a jointly smooth family of regions, each with
normal curvature at most `1/r` and an inward `r`-collar. `F 0` is an
embedding onto a geometric `r`-ball. `p₁` presents the endpoint `F 1`
with its outward normal; its extended immersion is injective on the outer
`2r`-collar. Every `2r`-neighbourhood of a slice lies in `Y⁺ = B_{2r}(Y)`,
`Y = F 1 (M)`; by `completed_image_eq_thickening` these neighbourhoods are the
extended images `(f_t)_{+2r}(M^{+2r})`. Then `IC(Y)` has at most one state. -/
theorem informationConvex_subsingleton (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (hg : 0 < g) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic * g)
    (hscale : g ≤ (MainScales.constants d).macroscopic * r)
    (hD : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro g))
    (F : unitInterval → ImmersedRegion d M N) (hb : ∀ t, (F t).boundary = b)
    (hsmooth : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun x : unitInterval × M => (F x.1).map x.2))
    (htame : ∀ t, (F t).IsTame r)
    (center : Ambient d) (hround : range (F 0).map = closedBall center r)
    (hinj : Function.Injective (F 0).map)
    (hcontain : ∀ t, thickening (2*r) (range (F t).map) ⊆ thickening (2*r) (range (F 1).map))
    (p₁ : Point b r) (hp₁ : p₁.f = F 1)
    (hemb : InjOn (p₁.completedMap (2*r)) (WorkingCollar.witnessRegion b (2*r) (2*r)))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range (F 1).map) → ball c dataR ⊆ U) :
    (informationConvex data hr hrR (range (F 1).map)
      (isCompact_range (F 1).map.contMDiff.continuous).isBounded).Subsingleton := by
  have hend : Point.ofTame (F 1) (hb 1) (htame 1) = p₁ :=
    Point.eq_of_immersion_eq _ _ hp₁.symm
  refine informationConvex_subsingleton_of_tame_path data hr hrR hg hmicro hsmall hscale hD
    (fun t => Point.ofTame (F t) (hb t) (htame t))
    (Point.continuous_ofTame_family F hb htame hsmooth) center hround hinj ?_
    (hend ▸ hemb) hadm
  intro t
  rw [completed_image_eq_thickening _ le_rfl, completed_image_eq_thickening _ le_rfl]
  exact hcontain t

/-! ### The manuscript's asymmetric curvature bound -/

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- Operator form of `-(2r)⁻¹ g ≤ K ≤ r⁻¹ g`. For the self-adjoint shape
operator `S` (`dn = df ∘ S`) the two-sided bound says that the spectrum of
`S` lies in `[-1/(2r), 1/r]`, the interval of radius `3/(4r)` about `1/(4r)`. -/
def AsymmetricCurvatureBound (f : ImmersedRegion d M N) (normal : f.UnitNormal) (r : ℝ) :
    Prop :=
  ∀ x (v : TangentSpace (𝓡 (d - 1)) x),
    ‖(4*r) • normal.derivative x v - f.boundaryDerivative x v‖ ≤
      3 * ‖f.boundaryDerivative x v‖

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- The asymmetric bound implies normal curvature at most `1/r`. -/
theorem AsymmetricCurvatureBound.curvatureBound {f : ImmersedRegion d M N}
    {normal : f.UnitNormal} (hr : 0 < r) (h : AsymmetricCurvatureBound f normal r) :
    f.CurvatureBound normal r := by
  intro x v
  have h1 := h x v
  have h2 : ‖(4*r) • normal.derivative x v‖ ≤
      ‖(4*r) • normal.derivative x v - f.boundaryDerivative x v‖ +
        ‖f.boundaryDerivative x v‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le ((4*r) • normal.derivative x v - f.boundaryDerivative x v)
        (f.boundaryDerivative x v)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < 4*r)] at h2
  linarith

/-- **Proposition `prop:ball-unique-0` with the manuscript's geometric
hypotheses.** Each slice has an outward unit normal with curvature
`-(2r)⁻¹ g ≤ K ≤ r⁻¹ g` and an inward `r`-collar. `F 0` is an embedding onto
a geometric `r`-ball. The terminal outer `2r`-collar is embedded, and
`(f_t)_{+2r}(M^{+2r}) ⊆ (f_1)_{+2r}(M^{+2r})` for every slice. Reference
balls inside `Y⁺ = B_{2r}(Y)` are available. Then `IC(Y)` has at most one
state. Microscopic extendibility is assumed at the working scale `g`. -/
theorem informationConvex_subsingleton_of_asymmetric (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (hg : 0 < g) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic * g)
    (hscale : g ≤ (MainScales.constants d).macroscopic * r)
    (hD : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro g))
    (F : unitInterval → ImmersedRegion d M N) (hb : ∀ t, (F t).boundary = b)
    (hsmooth : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun x : unitInterval × M => (F x.1).map x.2))
    (normal : ∀ t, (F t).UnitNormal)
    (hcurv : ∀ t, AsymmetricCurvatureBound (F t) (normal t) r)
    (hcollar : ∀ t, Nonempty ((F t).InnerNormalCollar (normal t) r))
    (center : Ambient d) (hround : range (F 0).map = closedBall center r)
    (hinj : Function.Injective (F 0).map)
    (hcontain : ∀ t, WorkingCollar.extendedMap (F t) (normal t) (2*r) ''
        WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r) ⊆
      WorkingCollar.extendedMap (F 1) (normal 1) (2*r) ''
        WorkingCollar.witnessRegion (F 1).boundary (2*r) (2*r))
    (hemb : InjOn (WorkingCollar.extendedMap (F 1) (normal 1) (2*r))
      (WorkingCollar.witnessRegion (F 1).boundary (2*r) (2*r)))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range (F 1).map) → ball c dataR ⊆ U) :
    (informationConvex data hr hrR (range (F 1).map)
      (isCompact_range (F 1).map.contMDiff.continuous).isBounded).Subsingleton := by
  have htame : ∀ t, (F t).IsTame r := fun t =>
    ⟨hr, normal t, (hcurv t).curvatureBound hr, hcollar t⟩
  let pt (t : unitInterval) : Point (F t).boundary r :=
    { f := F t
      boundary_eq := rfl
      normal := normal t
      positive := hr
      curvature := (hcurv t).curvatureBound hr
      collar_exists := hcollar t }
  let p₁ := pt 1
  have himage (t : unitInterval) :
      WorkingCollar.extendedMap (F t) (normal t) (2*r) ''
        WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r) =
      thickening (2*r) (range (F t).map) :=
    completed_image_eq_thickening (pt t) le_rfl
  have hcontain : ∀ t, thickening (2*r) (range (F t).map) ⊆
      thickening (2*r) (range (F 1).map) := fun t => by
    rw [← himage t, ← himage 1]
    exact hcontain t
  have key : ∀ (b' : SmoothBoundary d M N) (hb' : ∀ t, (F t).boundary = b')
      (q : Point b' r), q.f = F 1 →
      InjOn (q.completedMap (2*r)) (WorkingCollar.witnessRegion b' (2*r) (2*r)) →
      (informationConvex data hr hrR (range (F 1).map)
        (isCompact_range (F 1).map.contMDiff.continuous).isBounded).Subsingleton :=
    fun b' hb' q hq hinjq =>
      informationConvex_subsingleton (b := b') data hr hrR hg hmicro hsmall hscale hD F hb'
        hsmooth htame center hround hinj hcontain q hq hinjq hadm
  have hb1 : ∀ t, (F t).boundary = (F 1).boundary := fun t => (hb t).trans (hb 1).symm
  exact key (F 1).boundary hb1 p₁ rfl hemb

end ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.windowData,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.windowData_extendible,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.informationConvex,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.domain_informationConvexOn_subset,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.completed_image_subset_thickening,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.toSource_isConsistent,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.informationConvex_subsingleton_of_fine,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.fine_subsingleton_of_path,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.informationConvex_subsingleton_of_tame_path,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.informationConvex_subsingleton,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.AsymmetricCurvatureBound.curvatureBound,
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.informationConvex_subsingleton_of_asymmetric] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

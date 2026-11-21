import ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysicalRecovery
import ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical

/-!
# The two families of reference tests of an embedded region

Manuscript reference: the sentence after Definition `def:ICS-immersed`
("this definition coincides with Definition `def:ICS` when `f` is an
embedding"), Proposition `prop:admissible-ball`, and Proposition
`prop:ball-unique-0`.

Definition `def:ICS` tests a witness on `Y⁺ = B_{2r}(Y)` on the reference
balls of `Γ₁(Y)`, the open `r`-balls meeting `Y`. Definition
`def:ICS-immersed` tests it on every admissible copy of an `r`-ball, which for
an embedded open outer `2r`-collar is every open `r`-ball inside `Y⁺`.

* If the outer tangent balls of `Y` exist at every radius below `2r`, an open
  `r`-ball inside `Y⁺` has its center within distance `r` of `Y`. Otherwise
  the center is `q + t • ν q` with `r < t < 2r`, and `q + 2r • ν q` lies in
  the ball at distance exactly `2r` from `Y`, outside the open `Y⁺`.
* A ball whose center is at distance less than `r` meets `Y`.
* A ball whose center is at distance exactly `r` does not meet `Y`. Its
  finitely many spins lie in the ball of the same radius around a center
  moved slightly towards the nearest point of `Y`. That ball meets `Y`, and
  the two reference states agree on those spins because the data patches are
  pairwise consistent.

Hence a witness for `Γ₁(Y)` passes every test inside `Y⁺`, the two
information convex sets are equal, and the embedded isotopy of Proposition
`prop:ball-unique-0` gives at most one state in `IC(Y)` of Definition
`def:ICS`, with gates at the reference radius.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionSeven.EmbeddedManuscriptBallTests

open FiniteSystem
open EmbeddedIsotopyUniqueness (IsWitness informationConvex ball_subset_thickening_of_meets
  domain_informationConvexOn_subset restriction_mapState)
open EmbeddedReferenceGraph

universe u v w

/-! ### Tests at tangent balls -/

section Tangent

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U : Set E} {dataR r : ℝ}

omit [NormedSpace ℝ E] in
/-- The finitely many spins of an open ball stay a positive distance inside. -/
theorem exists_site_radius (hr : 0 < r) (c : E) :
    ∃ m : ℝ, 0 ≤ m ∧ m < r ∧
      ∀ i ∈ H.regionSites (ball c r) isBounded_ball, dist (H.position i) c ≤ m := by
  rcases (H.regionSites (ball c r) isBounded_ball).eq_empty_or_nonempty with he | hne
  · refine ⟨0, le_rfl, hr, fun i hi => ?_⟩
    rw [he] at hi
    simp at hi
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _
      (fun i => dist (H.position i) c) hne
    exact ⟨dist (H.position i₀) c, dist_nonneg, (H.mem_regionSites _ _ i₀).mp hi₀, hmax⟩

omit [NormedSpace ℝ E] in
/-- **Reference states of two centers agree on common spins.** If the spins
of the `r`-ball at `c` lie in the `r`-ball at `c'`, the reference state at
`c'` restricts to the reference state at `c`. -/
theorem reference_restrict_of_sites_subset (data : BallDataOn H U dataR) (hrR : r ≤ dataR)
    {c c' : E} (hc : ball c dataR ⊆ U) (hc' : ball c' dataR ⊆ U)
    (hsub : H.regionSites (ball c r) isBounded_ball ⊆
      H.regionSites (ball c' r) isBounded_ball) :
    restrictState (H := H.siteBasis) hsub (data.reference r hrR c' hc') =
      data.reference r hrR c hc := by
  unfold BallDataOn.reference BallDataOn.regionReference
  rw [restriction_mapState, restriction_mapState, restrictState_trans]
  exact data.finiteMarginal_independent _ c' c hc' hc _ _

/-- **A witness for the balls meeting `Y` passes every test inside `Y⁺`.**
Every open `r`-ball inside `Y⁺ = B_{2r}(Y)` has its center within distance
`r` of the closed region `Y`, and the data balls of the reference balls
inside `Y⁺` are available. Then a state on `Y⁺` whose marginals on the
reference balls meeting `Y` are the reference states is `r`-consistent on
`Y⁺`. -/
theorem isConsistentOn_of_isWitness (data : BallDataOn H U dataR) (hr : 0 < r)
    (hrR : r ≤ dataR) {Y : Set E} (hY : Bornology.IsBounded Y) (hYc : IsClosed Y)
    (hcenter : ∀ c, ball c r ⊆ thickening (2*r) Y → infDist c Y ≤ r)
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) Y → ball c dataR ⊆ U)
    {σ : H.RegionState (thickening (2*r) Y) hY.thickening}
    (hσ : IsWitness data r hrR Y hY σ) :
    data.IsConsistentOn (thickening (2*r) Y) hY.thickening r hrR σ := by
  intro i
  have hne : Y.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_thickening_iff.mp (i.reference_subset (mem_ball_self hr))
    exact ⟨y, hy⟩
  obtain ⟨q, hq, hcq⟩ := hYc.exists_infDist_eq_dist hne i.center
  have hle : dist i.center q ≤ r := hcq ▸ hcenter i.center i.reference_subset
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hmeet : (ball i.center r ∩ Y).Nonempty :=
      ⟨q, by rw [mem_ball, dist_comm]; exact hlt, hq⟩
    have h1 := hσ i.center hmeet i.data_admitted
    rw [restriction_mapState] at h1
    exact h1
  · obtain ⟨m, hm0, hmr, hm⟩ := exists_site_radius (H := H) hr i.center
    have hθ0 : 0 < (r - m)/(2*r) := div_pos (by linarith) (by linarith)
    have hθr : (r - m)/(2*r) * r = (r - m)/2 := by field_simp
    have hqn : ‖q - i.center‖ = r := by
      rw [← dist_eq_norm, dist_comm]
      exact heq
    have hc'c : dist (i.center + ((r - m)/(2*r)) • (q - i.center)) i.center = (r - m)/2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hqn, Real.norm_eq_abs,
        abs_of_pos hθ0, hθr]
    have hc'q : dist q (i.center + ((r - m)/(2*r)) • (q - i.center)) < r := by
      rw [dist_eq_norm]
      have e : q - (i.center + ((r - m)/(2*r)) • (q - i.center)) =
          (1 - (r - m)/(2*r)) • (q - i.center) := by module
      have h1 : 0 < 1 - (r - m)/(2*r) := by
        have : (r - m)/(2*r) * r < 1 * r := by rw [hθr]; linarith
        have := lt_of_mul_lt_mul_right this hr.le
        linarith
      rw [e, norm_smul, hqn, Real.norm_eq_abs, abs_of_pos h1]
      have : (1 - (r - m)/(2*r)) * r = r - (r - m)/2 := by rw [sub_mul, one_mul, hθr]
      rw [this]
      linarith
    have hmeet : (ball (i.center + ((r - m)/(2*r)) • (q - i.center)) r ∩ Y).Nonempty :=
      ⟨q, hc'q, hq⟩
    have hadm' := hadm _ (ball_subset_thickening_of_meets hmeet)
    have hsites : H.regionSites (ball i.center r) isBounded_ball ⊆
        H.regionSites (ball (i.center + ((r - m)/(2*r)) • (q - i.center)) r)
          isBounded_ball := by
      intro j hj
      apply (H.mem_regionSites _ _ j).mpr
      rw [mem_ball]
      have h1 := hm j hj
      have h2 := dist_triangle (H.position j) i.center
        (i.center + ((r - m)/(2*r)) • (q - i.center))
      rw [dist_comm i.center] at h2
      linarith
    have h1 := hσ _ hmeet hadm'
    rw [restriction_mapState] at h1
    have h2 := congrArg (restrictState (H := H.siteBasis) hsites) h1
    rw [restrictState_trans,
      reference_restrict_of_sites_subset data hrR i.data_admitted hadm' hsites] at h2
    exact h2

/-- **The two information convex sets of an embedded region are equal.**
Under the hypotheses of `isConsistentOn_of_isWitness`, `IC(Y)` of Definition
`def:ICS`, tested on the balls meeting `Y`, is the set tested on all
reference balls inside `Y⁺`. -/
theorem informationConvex_eq_informationConvexOn (data : BallDataOn H U dataR) (hr : 0 < r)
    (hrR : r ≤ dataR) {Y : Set E} (hY : Bornology.IsBounded Y) (hYc : IsClosed Y)
    (hcenter : ∀ c, ball c r ⊆ thickening (2*r) Y → infDist c Y ≤ r)
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) Y → ball c dataR ⊆ U) :
    informationConvex data hr hrR Y hY =
      data.informationConvexOn Y (thickening (2*r) Y) hY hY.thickening
        (self_subset_thickening (by positivity) Y) r hrR := by
  apply Subset.antisymm
  · rintro ρ ⟨σ, hσ, rfl⟩
    exact ⟨σ, isConsistentOn_of_isWitness data hr hrR hY hYc hcenter hadm hσ, rfl⟩
  · exact domain_informationConvexOn_subset data hr hrR Y hY

end Tangent

/-! ### No reference ball inside `Y⁺` is centered beyond distance `r` -/

section Center

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {Y : Set E} {ν : E → E} {R r : ℝ}

/-- **Centers of the reference balls inside `Y⁺`.** `Y` is closed with
two-sided tangent balls, and its outer tangent balls exist at every radius
below `2r`. Then an open `r`-ball inside the open neighbourhood `B_{2r}(Y)`
has its center within distance `r` of `Y`. -/
theorem infDist_le_of_ball_subset_thickening (h : TwoSidedBalls Y ν R) (hYc : IsClosed Y)
    (hr : 0 < r)
    (hout : ∀ S, S < 2*r → ∀ q ∈ frontier Y, Disjoint (ball (q + S • ν q) S) Y)
    {c : E} (hball : ball c r ⊆ thickening (2*r) Y) : infDist c Y ≤ r := by
  by_contra hlt
  push Not at hlt
  have hcT : c ∈ thickening (2*r) Y := hball (mem_ball_self hr)
  have hne : Y.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_thickening_iff.mp hcT
    exact ⟨y, hy⟩
  have ht2 : infDist c Y < 2*r := (mem_thickening_iff_infDist_lt hne).mp hcT
  have hcY : c ∉ Y := by
    intro hc
    rw [infDist_zero_of_mem hc] at hlt
    linarith
  obtain ⟨q, hq, hcq⟩ := h.exists_offset_eq hYc hne
    (hout ((infDist c Y + 2*r)/2) (by linarith)) hcY (by linarith)
  have hν := h.unit q hq
  have e : q + (2*r) • ν q - c = (2*r - infDist c Y) • ν q :=
    (congrArg (fun z => q + (2*r) • ν q - z) hcq).trans (by module)
  have hx : q + (2*r) • ν q ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, e, norm_smul, hν, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp (hball hx)
  have hS : 2*r - (2*r - dist (q + (2*r) • ν q) y)/4 < 2*r := by linarith
  have hfar : 2*r - (2*r - dist (q + (2*r) • ν q) y)/4 ≤
      dist y (q + (2*r - (2*r - dist (q + (2*r) • ν q) y)/4) • ν q) := by
    by_contra hnear
    push Not at hnear
    exact Set.disjoint_left.mp (hout _ hS q hq) (mem_ball.mpr hnear) hy
  have hstep : dist (q + (2*r - (2*r - dist (q + (2*r) • ν q) y)/4) • ν q)
      (q + (2*r) • ν q) = (2*r - dist (q + (2*r) • ν q) y)/4 := by
    rw [dist_eq_norm]
    have e2 : q + (2*r - (2*r - dist (q + (2*r) • ν q) y)/4) • ν q - (q + (2*r) • ν q) =
        (-((2*r - dist (q + (2*r) • ν q) y)/4)) • ν q := by module
    rw [e2, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  have htri := dist_triangle y (q + (2*r) • ν q)
    (q + (2*r - (2*r - dist (q + (2*r) • ν q) y)/4) • ν q)
  rw [dist_comm y (q + (2*r) • ν q),
    dist_comm (q + (2*r) • ν q) (q + (2*r - (2*r - dist (q + (2*r) • ν q) y)/4) • ν q)] at htri
  linarith

end Center

/-! ### The comparison for an embedded extension source -/

section Source

open ImmersedConstraints EmbeddedReferenceCircuitPhysical

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U : Set E} {dataR r : ℝ}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]

omit [NormedSpace ℝ E] in
/-- The domain form with host `Z = B_{2r}(Y)` is the form on `Y⁺`. -/
theorem informationConvexOn_congr_host (data : BallDataOn H U dataR) (hr : 0 < r)
    (hrR : r ≤ dataR) {Y Z : Set E} (hY : Bornology.IsBounded Y)
    (hZ : Bornology.IsBounded Z) (hYZ : Y ⊆ Z) (hZeq : Z = thickening (2*r) Y) :
    data.informationConvexOn Y Z hY hZ hYZ r hrR =
      data.informationConvexOn Y (thickening (2*r) Y) hY hY.thickening
        (self_subset_thickening (by positivity) Y) r hrR := by
  subst hZeq
  rfl

/-- **Definition `def:ICS-immersed` coincides with Definition `def:ICS` on an
embedded open collar.** `s` is a finite source with regions `V ⊆ W`. `W` is
open, the source map is injective on it, its image is `B_{2r}` of the image
`Y` of `V`, and it is exhausted by images of compact subsets. `Y` is closed,
every open `r`-ball inside `Y⁺` has its center within distance `r` of `Y`,
and the data balls of those reference balls are available. Then a visible
source state extends to an `r`-consistent state on `W` exactly when its
physical relabelling lies in `IC(Y)` of Definition `def:ICS`. -/
theorem mem_informationConvexOn_iff_physical (s : Source H P) {V W : Set P}
    (data : BallDataOn H U dataR) (hr : 0 < r) (hrR : r ≤ dataR) (hW : InjOn s.map W)
    (hVW : V ⊆ W) (hbV : Bornology.IsBounded (s.map '' V)) (hWo : IsOpen W)
    (hexh : ∀ x ∈ s.map '' W, ∃ K ⊆ W, IsCompact K ∧ s.map '' K ∈ 𝓝 x)
    (hWimage : s.map '' W = thickening (2*r) (s.map '' V))
    (hYc : IsClosed (s.map '' V))
    (hcenter : ∀ c, ball c r ⊆ thickening (2*r) (s.map '' V) → infDist c (s.map '' V) ≤ r)
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (s.map '' V) → ball c dataR ⊆ U)
    (ρ : s.RegionState V) :
    ρ ∈ ImmersedConstraints.informationConvexOn s data V W hVW r hrR ↔
      (FiniteEmbeddedWitness.toPhysical s (hW.mono hVW) hbV).mapState ρ ∈
        informationConvex data hr hrR (s.map '' V) hbV := by
  have hb : Bornology.IsBounded (s.map '' W) := hWimage ▸ hbV.thickening
  have hset : data.informationConvexOn (s.map '' V) (s.map '' W) hbV hb (image_mono hVW)
      r hrR = informationConvex data hr hrR (s.map '' V) hbV :=
    (informationConvexOn_congr_host data hr hrR hbV hb (image_mono hVW) hWimage).trans
      (informationConvex_eq_informationConvexOn data hr hrR hbV hYc hcenter hadm).symm
  rw [← hset]
  constructor
  · exact fun hρ => toPhysical_mem_informationConvexOn s data hrR hW hb hVW hbV
      (fun c hc => exists_ballSection s hWo hW hexh hc) hρ
  · intro hτ
    obtain ⟨ρ', hρ', heq⟩ := exists_source_of_mem_informationConvexOn s data hrR hW hb hVW
      hbV hτ
    have hρρ : ρ' = ρ := by
      apply QState.ext
      exact reindex_injective (FiniteEmbeddedWitness.basisEquiv s (hW.mono hVW) hbV)
        (congrArg QState.val heq)
    exact hρρ ▸ hρ'

end Source

/-! ### Embedded tame regions and Proposition `prop:ball-unique-0` -/

section Embedded

open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe Geometry.TameGrowth
open EmbeddedIsotopyUniqueness (range_isBounded AsymmetricCurvatureBound)
open EmbeddedReferenceCircuitPhysical (outer_ball_disjoint_of_lt)
open EmbeddedReferenceCircuit (informationConvexOn_subsingleton_of_embedded_isotopy)

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {dataR r micro : ℝ}

/-- **Reference balls inside `Y⁺` of an embedded tame region.** `p` is an
embedded region tame at `r` whose open outer `2r`-collar is embedded. Then
every open `r`-ball inside `B_{2r}(p.f(M))` has its center within distance
`r` of `p.f(M)`. -/
theorem infDist_le_of_ball_subset_of_embedded (p : Point b r)
    (hinj : Function.Injective p.f.map)
    (hemb : InjOn (p.completedMap (2*r)) (WorkingCollar.witnessRegion b (2*r) (2*r)))
    {c : Ambient d} (hball : ball c r ⊆ thickening (2*r) (range p.f.map)) :
    infDist c (range p.f.map) ≤ r := by
  have hr := p.positive
  have h := twoSidedBalls p hinj (by linarith : r < 2*r) le_rfl hemb
  have hfr := SectionNine.BridgeSpine.embedded_boundary_frontier p hinj
  apply infDist_le_of_ball_subset_thickening h
    (isCompact_range p.f.map.contMDiff.continuous).isClosed hr ?_ hball
  intro S hS q hq
  rcases le_or_gt S 0 with hS0 | hS0
  · rw [ball_eq_empty.mpr hS0]
    exact empty_disjoint _
  · rw [← hfr] at hq
    obtain ⟨n, rfl⟩ := hq
    rw [normalField_boundaryMap p hinj]
    exact outer_ball_disjoint_of_lt p le_rfl hemb n hS0 hS

/-- **`IC(Y)` of Definition `def:ICS` for an embedded tame region.** The set
tested on the reference balls meeting `Y = p.f(M)` equals the set tested on
all reference balls inside `Y⁺`. -/
theorem informationConvex_eq_of_embedded (data : BallDataOn H U dataR) (hrR : r ≤ dataR)
    (p : Point b r) (hinj : Function.Injective p.f.map)
    (hemb : InjOn (p.completedMap (2*r)) (WorkingCollar.witnessRegion b (2*r) (2*r)))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range p.f.map) → ball c dataR ⊆ U) :
    informationConvex data p.positive hrR (range p.f.map) (range_isBounded p) =
      data.informationConvexOn (range p.f.map) (thickening (2*r) (range p.f.map))
        (range_isBounded p) (range_isBounded p).thickening
        (self_subset_thickening (by have := p.positive; positivity) _) r hrR :=
  informationConvex_eq_informationConvexOn data p.positive hrR (range_isBounded p)
    (isCompact_range p.f.map.contMDiff.continuous).isClosed
    (fun _ hc => infDist_le_of_ball_subset_of_embedded p hinj hemb hc) hadm

/-- **Uniqueness on balls for `IC(Y)` of Definition `def:ICS`** (manuscript
Proposition `prop:ball-unique-0`), with gates at the reference radius. Under
the hypotheses of `informationConvexOn_subsingleton_of_embedded_isotopy`, at
most one state on the spins of `Y = F 1 (M)` extends to a state on
`Y⁺ = B_{2r}(Y)` whose marginals on the reference balls meeting `Y` are the
reference states. -/
theorem informationConvex_subsingleton_of_embedded_isotopy
    (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    {Γ : Set (Configuration (Ambient d))}
    (hΓ : standardScheduledConfigurations d micro r ⊆ Γ)
    (hD : Admission.IsReferenceExtendible data Γ)
    (F : unitInterval → ImmersedRegion d M N)
    (hcont : Continuous (fun x : unitInterval × M => (F x.1).map x.2))
    (normal : ∀ t, (F t).UnitNormal)
    (hcurv : ∀ t, AsymmetricCurvatureBound (F t) (normal t) r)
    (hcollar : ∀ t, Nonempty ((F t).InnerNormalCollar (normal t) r))
    (center : Ambient d) (hround : range (F 0).map = closedBall center r)
    (hinj : ∀ t, Function.Injective (F t).map)
    (hemb : ∀ t, InjOn (WorkingCollar.extendedMap (F t) (normal t) (2*r))
      (WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r)))
    (hcontain : ∀ t, WorkingCollar.extendedMap (F t) (normal t) (2*r) ''
        WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r) ⊆
      WorkingCollar.extendedMap (F 1) (normal 1) (2*r) ''
        WorkingCollar.witnessRegion (F 1).boundary (2*r) (2*r))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range (F 1).map) → ball c dataR ⊆ U) :
    (informationConvex data hr hrR (range (F 1).map)
      (isCompact_range (F 1).map.contMDiff.continuous).isBounded).Subsingleton := by
  let p₁ : Point (F 1).boundary r :=
    { f := F 1
      boundary_eq := rfl
      normal := normal 1
      positive := hr
      curvature := (hcurv 1).curvatureBound hr
      collar_exists := hcollar 1 }
  rw [informationConvex_eq_informationConvexOn data hr hrR
    (isCompact_range (F 1).map.contMDiff.continuous).isBounded
    (isCompact_range (F 1).map.contMDiff.continuous).isClosed
    (fun _ hc => infDist_le_of_ball_subset_of_embedded p₁ (hinj 1) (hemb 1) hc) hadm]
  exact informationConvexOn_subsingleton_of_embedded_isotopy data hr hrR hmicro hmicroMax hΓ hD
    F hcont normal hcurv hcollar center hround hinj hemb hcontain hadm

end Embedded

end ExtendibilityPaper.SectionSeven.EmbeddedManuscriptBallTests

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedManuscriptBallTests.reference_restrict_of_sites_subset,
      ``ExtendibilityPaper.SectionSeven.EmbeddedManuscriptBallTests.isConsistentOn_of_isWitness,
      ``ExtendibilityPaper.SectionSeven.EmbeddedManuscriptBallTests.informationConvex_eq_informationConvexOn,
      ``ExtendibilityPaper.SectionSeven.EmbeddedManuscriptBallTests.infDist_le_of_ball_subset_thickening,
      ``ExtendibilityPaper.SectionSeven.EmbeddedManuscriptBallTests.mem_informationConvexOn_iff_physical,
      ``ExtendibilityPaper.SectionSeven.EmbeddedManuscriptBallTests.infDist_le_of_ball_subset_of_embedded,
      ``ExtendibilityPaper.SectionSeven.EmbeddedManuscriptBallTests.informationConvex_eq_of_embedded,
      ``ExtendibilityPaper.SectionSeven.EmbeddedManuscriptBallTests.informationConvex_subsingleton_of_embedded_isotopy] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

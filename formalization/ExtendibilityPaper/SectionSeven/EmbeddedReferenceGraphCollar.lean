import ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph
import ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness
import ExtendibilityPaper.SectionNine.BridgeMaterialBoundaryFrontier

/-!
# Embedded normal collars of width `R` give two-sided tangent balls of radius `R`

Manuscript reference: the embedded inner `r₁`-collar and outer `2r₁`-collar
of Proposition `prop:ball-unique-0`, and the tubular neighbourhood of
Section `sec:macro`.

For an embedded region tame at radius `R` whose extended immersion is
injective on an outer collar wider than `R`, every boundary point has an
open ball of radius `R` inside the region and one outside, tangent at that
point. Hence the boundary is a graph over the disc of radius `7R/40` in each
tangent hyperplane, with the height, slope and offset-distortion bounds of
`EmbeddedReferenceGraph`. The tame radius, the collar radius and the graph
radius are the same `R`; no curvature radius larger than `R` is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph

open Geometry Geometry.TameParameterSpace
open EmbeddedIsotopyUniqueness (boundaryMap_eq thickening_subset_completed_image)

universe v w

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

open Classical in
/-- The outward unit normal as a field on the boundary image; zero elsewhere. -/
def normalField (p : Point b R) (q : Ambient d) : Ambient d :=
  if h : ∃ n, p.f.boundaryMap n = q then p.normal.map h.choose else 0

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
theorem boundaryMap_injective (p : Point b R) (hinj : Function.Injective p.f.map) :
    Function.Injective p.f.boundaryMap := by
  intro n m hnm
  exact p.f.boundary.embedding.injective (hinj hnm)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
theorem normalField_boundaryMap (p : Point b R) (hinj : Function.Injective p.f.map) (n : N) :
    normalField p (p.f.boundaryMap n) = p.normal.map n := by
  have hex : ∃ m, p.f.boundaryMap m = p.f.boundaryMap n := ⟨n, rfl⟩
  have hc : hex.choose = n := boundaryMap_injective p hinj hex.choose_spec
  unfold normalField
  rw [dite_eq_left_of_eq_true (eq_true hex), hc]

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- A point of the inward collar at depth `s`, as the image of a source point. -/
theorem inward_mem_range (p : Point b R) (n : N) {s : ℝ} (hs0 : 0 ≤ s) (hsR : s < R) :
    ∃ x : M, x = p.collar.chart (n, WorkingCollar.inwardHalf s) ∧
      (n, WorkingCollar.inwardHalf s) ∈ p.collar.chart.source ∧
      p.f.map x = p.f.boundaryMap n - s • p.normal.map n := by
  let pt : N × EuclideanHalfSpace 1 := (n, WorkingCollar.inwardHalf s)
  have hpar : ImmersedRegion.collarParameter pt = s := by
    change (WorkingCollar.inwardHalf s).val 0 = s
    rw [WorkingCollar.inwardHalf_coord, max_eq_right hs0]
  have hpt : pt ∈ p.collar.chart.source := by
    rw [p.collar.source_eq]
    change ImmersedRegion.collarParameter pt < R
    rw [hpar]
    exact hsR
  have hform := p.collar.normal_formula pt hpt
  rw [hpar] at hform
  exact ⟨_, rfl, hpt, hform⟩

/-- **Outer tangent balls.** If the extended immersion is injective on an
outer collar of width `w > R`, the open ball of radius `s ≤ R` tangent from
outside at a boundary point does not meet the region. -/
theorem outer_ball_disjoint (p : Point b R) {a w : ℝ} (hRw : R < w) (hwa : w ≤ a)
    (hemb : InjOn (p.completedMap a) (WorkingCollar.witnessRegion b a w))
    (n : N) {s : ℝ} (hs0 : 0 < s) (hsR : s ≤ R) :
    Disjoint (ball (p.f.boundaryMap n + s • p.normal.map n) s) (range p.f.map) := by
  rw [Set.disjoint_left]
  intro z hz hzY
  have hc : p.f.boundaryMap n + s • p.normal.map n ∈ thickening s (range p.f.map) := by
    rw [mem_thickening_iff]
    exact ⟨z, hzY, by rw [dist_comm]; exact hz⟩
  obtain ⟨z', hz', hz'c⟩ := thickening_subset_completed_image p (by linarith : s ≤ a) hc
  let o : WorkingCollar.Completion b a :=
    WorkingCollar.outer b a (n, ⟨-s, by constructor <;> linarith⟩)
  have hoc : p.completedMap a o = p.f.boundaryMap n + s • p.normal.map n := by
    rw [p.completedMap_outer, boundaryMap_eq]
    simp only [neg_smul, sub_neg_eq_add]
  have hz'W : z' ∈ WorkingCollar.witnessRegion b a w := by
    have h1 : -s < z'.val.2 := hz'
    change -w < z'.val.2
    linarith
  have hoW : o ∈ WorkingCollar.witnessRegion b a w := by
    change -w < -s
    linarith
  have heq : z' = o := hemb hz'W hoW (hz'c.trans hoc.symm)
  have h1 : -s < z'.val.2 := hz'
  rw [heq] at h1
  have h2 : o.val.2 = -s := rfl
  linarith

/-- **Depth of the inward collar.** In an embedded region with an embedded
outer collar, the point at depth `s < R` below a boundary point has distance
at least `s` from every boundary point. -/
theorem le_dist_inward (p : Point b R) (hinj : Function.Injective p.f.map)
    {a w : ℝ} (hRw : R < w) (hwa : w ≤ a)
    (hemb : InjOn (p.completedMap a) (WorkingCollar.witnessRegion b a w))
    (n : N) {s : ℝ} (hs0 : 0 < s) (hsR : s < R) (m : N) :
    s ≤ dist (p.f.boundaryMap n - s • p.normal.map n) (p.f.boundaryMap m) := by
  let : CompactSpace N := b.compactSpace
  set c : Ambient d := p.f.boundaryMap n - s • p.normal.map n with hc
  have hcont : Continuous (fun m : N => dist c (p.f.boundaryMap m)) :=
    continuous_const.dist p.f.boundaryMap.contMDiff.continuous
  obtain ⟨m₀, -, hmin⟩ := isCompact_univ.exists_isMinOn ⟨n, mem_univ n⟩ hcont.continuousOn
  have hmin' : ∀ k, dist c (p.f.boundaryMap m₀) ≤ dist c (p.f.boundaryMap k) :=
    fun k => isMinOn_iff.mp hmin k (mem_univ k)
  refine le_trans ?_ (hmin' m)
  by_contra hlt
  push Not at hlt
  obtain ⟨t, hct, habs⟩ := p.f.normal_direction_of_distance_minimizer p.normal c m₀ hmin'
  obtain ⟨x, hx, hxs, hxc⟩ := inward_mem_range p n hs0.le hsR
  have hcY : c ∈ range p.f.map := ⟨x, hxc⟩
  rcases lt_or_ge 0 t with htpos | htneg
  · have htR : t ≤ R := by
      have : |t| = t := abs_of_pos htpos
      linarith
    have hdis := outer_ball_disjoint p hRw hwa hemb m₀ htpos htR
    rw [← hct] at hdis
    exact Set.disjoint_left.mp hdis (mem_ball_self htpos) hcY
  · have he : |t| = -t := abs_of_nonpos htneg
    have he0 : 0 ≤ -t := by linarith
    have heR : -t < R := by linarith
    obtain ⟨x', hx', hxs', hxc'⟩ := inward_mem_range p m₀ he0 heR
    have hcc : p.f.map x = p.f.map x' := by
      rw [hxc, hxc', ← hc, hct]
      module
    have hxx : x = x' := hinj hcc
    rw [hx, hx'] at hxx
    have hpt := p.collar.chart.injOn hxs hxs' hxx
    have hpar := congrArg ImmersedRegion.collarParameter hpt
    change (WorkingCollar.inwardHalf s).val 0 = (WorkingCollar.inwardHalf (-t)).val 0 at hpar
    rw [WorkingCollar.inwardHalf_coord, WorkingCollar.inwardHalf_coord, max_eq_right hs0.le,
      max_eq_right he0] at hpar
    linarith

/-- **Inner tangent balls.** The open ball of radius `R` tangent from inside
at a boundary point lies in the region. -/
theorem inner_ball_subset (p : Point b R) (hinj : Function.Injective p.f.map)
    {a w : ℝ} (hRw : R < w) (hwa : w ≤ a)
    (hemb : InjOn (p.completedMap a) (WorkingCollar.witnessRegion b a w)) (n : N) :
    ball (p.f.boundaryMap n - R • p.normal.map n) R ⊆ range p.f.map := by
  intro z hz
  have hR := p.positive
  have hdz : dist z (p.f.boundaryMap n - R • p.normal.map n) < R := hz
  have hdz0 : 0 ≤ dist z (p.f.boundaryMap n - R • p.normal.map n) := dist_nonneg
  set dz := dist z (p.f.boundaryMap n - R • p.normal.map n) with hdzdef
  let s : ℝ := (3*R + dz)/4
  have hs0 : 0 < s := by positivity
  have hsR : s < R := by
    change (3*R + dz)/4 < R
    linarith
  set c : Ambient d := p.f.boundaryMap n - s • p.normal.map n with hc
  obtain ⟨x, -, -, hxc⟩ := inward_mem_range p n hs0.le hsR
  have hcY : c ∈ range p.f.map := ⟨x, hxc⟩
  have hzc : dist z c < s := by
    have h1 : dist (p.f.boundaryMap n - R • p.normal.map n) c = R - s := by
      rw [dist_eq_norm]
      have e : p.f.boundaryMap n - R • p.normal.map n - c = (s - R) • p.normal.map n := by
        rw [hc]
        module
      rw [e, norm_smul, p.normal.norm_one, mul_one, Real.norm_eq_abs,
        abs_of_neg (by linarith)]
      ring
    have h2 := dist_triangle z (p.f.boundaryMap n - R • p.normal.map n) c
    change dist z c < (3*R + dz)/4
    have h3 : R - s = R - (3*R + dz)/4 := rfl
    linarith
  by_contra hzY
  let γ : ℝ → Ambient d := fun τ => c + τ • (z - c)
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 ∈ range p.f.map := by
    change c + (0:ℝ) • (z - c) ∈ _
    rw [zero_smul, add_zero]
    exact hcY
  have hγ1 : γ 1 ∉ range p.f.map := by
    change c + (1:ℝ) • (z - c) ∉ _
    rw [one_smul, add_sub_cancel]
    exact hzY
  obtain ⟨τ, hτ, hfr⟩ := exists_mem_frontier_of_path hγ zero_le_one hγ0 hγ1
  rw [← SectionNine.BridgeSpine.embedded_boundary_frontier p hinj] at hfr
  obtain ⟨m, hm⟩ := hfr
  have hdepth := le_dist_inward p hinj hRw hwa hemb n hs0 hsR m
  rw [hm, ← hc] at hdepth
  have hdist : dist c (γ τ) ≤ dist z c := by
    rw [dist_eq_norm, dist_eq_norm]
    have e : c - γ τ = -(τ • (z - c)) := by
      change c - (c + τ • (z - c)) = _
      abel
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
  linarith

/-- **Two-sided tangent balls at the tame radius.** An embedded region tame
at radius `R`, whose extended immersion is injective on an outer collar of
width `w > R`, has tangent balls of radius `R` on both sides of its boundary. -/
theorem twoSidedBalls (p : Point b R) (hinj : Function.Injective p.f.map)
    {a w : ℝ} (hRw : R < w) (hwa : w ≤ a)
    (hemb : InjOn (p.completedMap a) (WorkingCollar.witnessRegion b a w)) :
    TwoSidedBalls (range p.f.map) (normalField p) R where
  pos := p.positive
  unit q hq := by
    rw [← SectionNine.BridgeSpine.embedded_boundary_frontier p hinj] at hq
    obtain ⟨n, rfl⟩ := hq
    rw [normalField_boundaryMap p hinj]
    exact p.normal.norm_one n
  ballIn q hq := by
    rw [← SectionNine.BridgeSpine.embedded_boundary_frontier p hinj] at hq
    obtain ⟨n, rfl⟩ := hq
    rw [normalField_boundaryMap p hinj]
    exact inner_ball_subset p hinj hRw hwa hemb n
  ballOut q hq := by
    rw [← SectionNine.BridgeSpine.embedded_boundary_frontier p hinj] at hq
    obtain ⟨n, rfl⟩ := hq
    rw [normalField_boundaryMap p hinj]
    exact outer_ball_disjoint p hRw hwa hemb n p.positive le_rfl

/-- **The local graph of an embedded slice at its own tame radius.** At each
boundary point `y = f(n)` the boundary of `f(M)` is a graph over the disc of
radius `7R/40` in the tangent hyperplane: unique height at most `R/20`,
bounded by `(20/39) ‖x‖² / R`, with slope at most `2/11`. -/
theorem exists_localGraph_of_embedded (p : Point b R) (hinj : Function.Injective p.f.map)
    {a w : ℝ} (hRw : R < w) (hwa : w ≤ a)
    (hemb : InjOn (p.completedMap a) (WorkingCollar.witnessRegion b a w)) (n : N) :
    ∃ g : Ambient d → ℝ,
      (∀ x, inner ℝ x (p.normal.map n) = 0 → ‖x‖ ≤ 7*R/40 →
        p.f.boundaryMap n + x + g x • p.normal.map n ∈ range p.f.boundaryMap ∧
        39 * R * |g x| ≤ 20 * ‖x‖^2 ∧
        ∀ t : ℝ, |t| ≤ R/20 →
          p.f.boundaryMap n + x + t • p.normal.map n ∈ range p.f.boundaryMap → t = g x) ∧
      (∀ x₁, inner ℝ x₁ (p.normal.map n) = 0 → ‖x₁‖ ≤ 7*R/40 →
        ∀ x₂, inner ℝ x₂ (p.normal.map n) = 0 → ‖x₂‖ ≤ 7*R/40 →
          |g x₂ - g x₁| ≤ (2/11) * ‖x₂ - x₁‖) := by
  have h := twoSidedBalls p hinj hRw hwa hemb
  have hfr := SectionNine.BridgeSpine.embedded_boundary_frontier p hinj
  have hy : p.f.boundaryMap n ∈ frontier (range p.f.map) := hfr ▸ mem_range_self n
  have hν := normalField_boundaryMap p hinj n
  obtain ⟨g, hg, hlip⟩ := h.exists_localGraph hy
  rw [hν] at hg hlip
  refine ⟨g, ?_, hlip⟩
  intro x hx hxn
  obtain ⟨hp, hh, huniq⟩ := hg x hx hxn
  refine ⟨?_, hh, ?_⟩
  · rw [hfr]
    have := hp.2.2.2
    rwa [hν] at this
  · intro t ht htb
    apply huniq t
    refine ⟨by rw [hν]; exact hx, hxn, ht, ?_⟩
    rw [hν, ← hfr]
    exact htb

/-- **The low-distortion offset chart of an embedded slice at its own tame
radius.** With the local graph `g` at `y = f(n)`, the normal offset map
`Φ(x, t) = p(x) + t • ν(p(x))`, `p(x) = y + x + g x • ν(y)`, differs from the
affine map `(x, t) ↦ y + x + t • ν(y)` by a map of Lipschitz constant `2/5`
on the disc of radius `7R/40` times `[-R/6, R/6]`, and is injective there. -/
theorem exists_offsetChart_of_embedded (p : Point b R) (hinj : Function.Injective p.f.map)
    {a w : ℝ} (hRw : R < w) (hwa : w ≤ a)
    (hemb : InjOn (p.completedMap a) (WorkingCollar.witnessRegion b a w)) (n : N) :
    ∃ g : Ambient d → ℝ,
      (∀ x, inner ℝ x (p.normal.map n) = 0 → ‖x‖ ≤ 7*R/40 →
        p.f.boundaryMap n + x + g x • p.normal.map n ∈ range p.f.boundaryMap ∧
        39 * R * |g x| ≤ 20 * ‖x‖^2) ∧
      (∀ x₁, inner ℝ x₁ (p.normal.map n) = 0 → ‖x₁‖ ≤ 7*R/40 →
        ∀ x₂, inner ℝ x₂ (p.normal.map n) = 0 → ‖x₂‖ ≤ 7*R/40 →
          |g x₂ - g x₁| ≤ (2/11) * ‖x₂ - x₁‖ ∧
          ∀ t₁ t₂ : ℝ, |t₂| ≤ R/6 →
            ‖((p.f.boundaryMap n + x₂ + g x₂ • p.normal.map n) +
                t₂ • normalField p (p.f.boundaryMap n + x₂ + g x₂ • p.normal.map n)) -
              ((p.f.boundaryMap n + x₁ + g x₁ • p.normal.map n) +
                t₁ • normalField p (p.f.boundaryMap n + x₁ + g x₁ • p.normal.map n)) -
              ((x₂ - x₁) + (t₂ - t₁) • p.normal.map n)‖ ≤
            (2/5) * ‖(x₂ - x₁) + (t₂ - t₁) • p.normal.map n‖) := by
  have h := twoSidedBalls p hinj hRw hwa hemb
  have hfr := SectionNine.BridgeSpine.embedded_boundary_frontier p hinj
  have hy : p.f.boundaryMap n ∈ frontier (range p.f.map) := hfr ▸ mem_range_self n
  have hν := normalField_boundaryMap p hinj n
  obtain ⟨g, hg, hlip⟩ := h.exists_localGraph hy
  refine ⟨g, ?_, ?_⟩
  · intro x hx hxn
    obtain ⟨hp, hh, -⟩ := hg x (by rw [hν]; exact hx) hxn
    refine ⟨?_, hh⟩
    rw [hfr]
    have := hp.2.2.2
    rwa [hν] at this
  · intro x₁ hx₁ hn₁ x₂ hx₂ hn₂
    have hs := hlip x₁ (by rw [hν]; exact hx₁) hn₁ x₂ (by rw [hν]; exact hx₂) hn₂
    refine ⟨hs, fun t₁ t₂ ht₂ => ?_⟩
    have h₁ := (hg x₁ (by rw [hν]; exact hx₁) hn₁).1
    have h₂ := (hg x₂ (by rw [hν]; exact hx₂) hn₂).1
    have hd := h.offset_distortion (t₁ := t₁) hy h₁ h₂ hs ht₂
    rw [hν] at hd
    exact hd

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.outer_ball_disjoint,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.le_dist_inward,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.inner_ball_subset,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.twoSidedBalls,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.exists_localGraph_of_embedded,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.exists_offsetChart_of_embedded] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

import ExtendibilityPaper.SectionNine.BridgeInwardExteriorOccurrence
import ExtendibilityPaper.Quantum.TameQueryLocalizationPoint

/-! The tested ball of the occurrence obstruction, from one normal segment.

For a boundary point `n` of a tame point `p` and a reference radius `r`
with `128 * r ≤ R`, the inverse normal chart at `n` gives a ball section of
the working completion of width `8 * r`, centered at the physical image of
`n`, of radius `r`, inside the witness collar of width `2 * r`. On the
normal line through `n` it lifts inward points to original source points of
the inner collar over `n`, and outward points to the attached outer collar.

So a site at inward depth `s` and a site at outward height `t` on that
line, both closer than `r` to the image of `n`, are an original occurrence
and a copy. If the outward site also lies on the same labeled half-collar,
the physical sector is empty. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionNine.ExteriorObstruction
open _root_.ExtendibilityPaper.Geometry _root_.ExtendibilityPaper.Geometry.ImmersedRegion
  TameParameterSpace WorkingCollar TameStateFamily ImmersedConstraints GeometricCollar FiniteSystem
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}

/-- The branch over the ball of radius `2 * ρ` around the image of a
boundary point, with its values on the normal line. -/
theorem exists_axis_branch (p : Point b R) (n : N) {ρ : ℝ} (hρ : 0 < ρ) (hscale : 256*ρ ≤ R)
    (ha : 0 ≤ 8*(2*ρ)) (haR : 8*(2*ρ) < R) :
    ∃ branch : BallSection (workingSource H p (8*(2*ρ)) ha haR)
        (p.f.sourceOffsetMap p.normal (n,0)) (2*ρ),
      branch.patch ⊆ witnessRegion b (8*(2*ρ)) (2*(2*ρ)) ∧
      ∀ (z : ball (p.f.sourceOffsetMap p.normal (n,0)) (2*ρ)) (t : ℝ),
        z.val = p.f.sourceOffsetMap p.normal (n,t) → |t| ≤ R/32 →
          (0 < t → branch.section z ∉ visibleRegion b (8*(2*ρ))) ∧
          (t ≤ 0 → branch.section z =
            original b (8*(2*ρ)) (p.collar.chart (n, inwardHalf (-t)))) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  rcases p with ⟨f,h,nrm,hR,hc,hu⟩
  cases h
  obtain ⟨g⟩ := hc.exists_uniform_boundaryGraph hR n
  have ht0 : (0:ℝ) ∈ Icc (-5*ρ/2) (7*ρ/2) := ⟨by linarith, by linarith⟩
  have strip : ∀ z, (g.queryBallSection hc hR 0 ρ z).2 ∈ Ioo (-(8*(2*ρ))) (2*(2*ρ)) := by
    intro z
    have h := (g.queryBallSection_coordinate_bounds hc hR (t₀ := 0) (r := ρ)
      (by rw [abs_zero]; positivity) z).2
    rw [sub_zero] at h
    have hh := abs_lt.mp h
    rw [LocalBoundaryGraph.queryBallSection_height]
    constructor <;> linarith [hh.1, hh.2]
  let B := completeStrictSourceBranch hu.some (8*(2*ρ)) (8*(2*ρ))
    (by linarith : 2*(2*ρ) ≤ 8*(2*ρ)) (g.queryBallSection hc hR 0 ρ) strip
  have right : ∀ z, extendedMap f nrm (8*(2*ρ)) (B z) = z.val :=
    completeStrictSourceBranch_rightInverse hu.some _ _ (by positivity) (by linarith) _ _ strip
      (g.queryBallSection_rightInverse hc hR hρ hscale ht0)
  have opn : IsOpenEmbedding B :=
    completeStrictSourceBranch_isOpenEmbedding hu.some _ _ (by positivity) (by linarith)
      (by positivity) _ _ strip (g.queryBallSection_isOpenEmbedding hc hR hρ hscale ht0)
  refine ⟨⟨B, opn, right⟩, ?_, ?_⟩
  · exact completeStrictSourceBranch_range_subset_witnessRegion hu.some _ _ (by positivity)
      (by linarith) _ strip
  · intro z t hz ht
    have axis : g.queryBallSection hc hR 0 ρ z = (n,t) := by
      change g.sourcePlacement ((g.offsetCoordinateHomeomorph hc hR).symm z.val) = _
      rw [hz, show f.sourceOffsetMap nrm (n,t) =
        g.offsetCoordinateHomeomorph hc hR (f.projectedBoundary nrm n n, t) from
          (g.offsetCoordinateHomeomorph_axis hc hR ht).symm, Homeomorph.symm_apply_apply]
      exact Prod.ext g.basepoint rfl
    have band : t ∈ Icc (-(8*(2*ρ))) (8*(2*ρ)) := by
      have hs := strip z
      rw [axis] at hs
      exact ⟨hs.1.le, by linarith [hs.2]⟩
    have placed : B z = outwardPlacement hu.some (8*(2*ρ)) (8*(2*ρ)) (n, ⟨t, band⟩) :=
      outwardPlacement_eq_of_projection_eq hu.some _ _ _ _ _ axis
    constructor
    · intro tpos hvis
      have h0 : (B z).val.2 = 0 := (mem_visibleRegion _ _ _).mp hvis
      rw [placed, outwardPlacement_height, min_eq_left (by linarith : -t ≤ 0)] at h0
      linarith
    · intro tle
      change B z = _
      rw [placed]
      apply Subtype.ext
      change (hu.some.chart (n, inwardHalf (-t)), min (-t) 0) =
        (hu.some.chart (n, inwardHalf (-t)), (0:ℝ))
      rw [min_eq_right (by linarith : (0:ℝ) ≤ -t)]

section Sector
variable (σ : GlobalState H.siteBasis) (p : Point b R) {r : ℝ} (hr : 0 < r)
  (ha : 0 ≤ 8*r) (haR : 8*r < R) (hrR : r ≤ R) (ends : Bool → Set N)

/-- The lemma to instantiate. A site `ix` at inward depth `s` and a site
`iy` at outward height `t` on the normal line of a boundary point `n` of
the labeled end `i`, both closer than `r` to the image of `n`. Every site
of `T` other than `ix`, in particular `iy`, also lies on the physical image
of that labeled half-collar. If the global reference on `T` records a label
of `ix` at `iy` and is coherent between two labels, the separate sector is
empty. -/
theorem not_globalSeparateSectorNonempty_of_normal_segment (hscale : 128*r ≤ R) (i : Bool)
    {n : N} (hn : n ∈ ends i) {T : Finset H.Site} {ix iy : H.Site} (hx : ix ∈ T) (hy : iy ∈ T)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (posx : H.position ix = p.f.boundaryMap n - s • p.normal.map n)
    (posy : H.position iy = p.f.boundaryMap n + t • p.normal.map n)
    (near : ∀ j ∈ T, H.position j ∈ ball (p.f.boundaryMap n) r)
    (inK : ∀ j ∈ T, j ≠ ix →
      H.position j ∈ (workingSource H p (8*r) ha haR).map '' occurrence p (8*r) (ends i))
    (φ : H.siteBasis ix → H.siteBasis iy)
    (record : ∀ c : Basis H.siteBasis T, c ⟨iy, hy⟩ ≠ φ (c ⟨ix, hx⟩) → (σ.state T).val c c = 0)
    (c₀ c₁ : Basis H.siteBasis T) (differ : φ (c₀ ⟨ix, hx⟩) ≠ φ (c₁ ⟨ix, hx⟩))
    (coherent : (σ.state T).val c₀ c₁ ≠ 0) :
    ¬GlobalSeparateSectorNonempty σ p ha haR hr hrR ends := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = 2*ρ := ⟨r/2, by ring⟩
  have hρ : 0 < ρ := by linarith
  have hR := p.positive
  obtain ⟨branch, wit, axis⟩ := exists_axis_branch (H := H) p n hρ (by linarith) ha haR
  have center : p.f.sourceOffsetMap p.normal (n,0) = p.f.boundaryMap n := by
    simp [ImmersedRegion.sourceOffsetMap]
  have inBall : ∀ j ∈ T, H.position j ∈ ball (p.f.sourceOffsetMap p.normal (n,0)) (2*ρ) := by
    rw [center]
    exact near
  have s_lt : s < 2*ρ := by
    have h := near ix hx
    rwa [posx, mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      p.normal.norm_one, mul_one, Real.norm_of_nonneg hs] at h
  have t_lt : t < 2*ρ := by
    have h := near iy hy
    rwa [posy, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      p.normal.norm_one, mul_one, Real.norm_of_nonneg ht.le] at h
  have ox := (axis ⟨H.position ix, inBall ix hx⟩ (-s)
    (by simp only [ImmersedRegion.sourceOffsetMap, posx, neg_smul, sub_eq_add_neg])
    (by rw [abs_neg, abs_of_nonneg hs]; linarith)).2 (by linarith)
  have oy := (axis ⟨H.position iy, inBall iy hy⟩ t
    (by simp only [ImmersedRegion.sourceOffsetMap, posy])
    (by rw [abs_of_pos ht]; linarith)).1 ht
  have original : branch.section ⟨H.position ix, inBall ix hx⟩ ∈ occurrence p (8*(2*ρ)) (ends i) := by
    rw [ox, neg_neg]
    exact ⟨_, mem_materialBand hn hs (by linarith), rfl⟩
  have inK' : ∀ j ∈ T, H.position j ∈
      (workingSource H p (8*(2*ρ)) ha haR).map '' occurrence p (8*(2*ρ)) (ends i) := by
    intro j hj
    by_cases e : j = ix
    · subst e
      exact ⟨_, original, branch.right_inverse ⟨H.position j, inBall j hx⟩⟩
    · exact inK j hj e
  exact not_globalSeparateSectorNonempty σ p ha haR hr hrR ends i
    ⟨_, branch, wit, subset_univ _⟩ hx hy inBall inK' original oy φ record c₀ c₁ differ coherent

/-- The joint sector is empty under the same data. -/
theorem not_globalJointSectorNonempty_of_normal_segment (hscale : 128*r ≤ R) (i : Bool)
    {n : N} (hn : n ∈ ends i) {T : Finset H.Site} {ix iy : H.Site} (hx : ix ∈ T) (hy : iy ∈ T)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (posx : H.position ix = p.f.boundaryMap n - s • p.normal.map n)
    (posy : H.position iy = p.f.boundaryMap n + t • p.normal.map n)
    (near : ∀ j ∈ T, H.position j ∈ ball (p.f.boundaryMap n) r)
    (inK : ∀ j ∈ T, j ≠ ix →
      H.position j ∈ (workingSource H p (8*r) ha haR).map '' occurrence p (8*r) (ends i))
    (φ : H.siteBasis ix → H.siteBasis iy)
    (record : ∀ c : Basis H.siteBasis T, c ⟨iy, hy⟩ ≠ φ (c ⟨ix, hx⟩) → (σ.state T).val c c = 0)
    (c₀ c₁ : Basis H.siteBasis T) (differ : φ (c₀ ⟨ix, hx⟩) ≠ φ (c₁ ⟨ix, hx⟩))
    (coherent : (σ.state T).val c₀ c₁ ≠ 0) :
    ¬GlobalJointSectorNonempty σ p ha haR hr hrR ends := fun joint =>
  not_globalSeparateSectorNonempty_of_normal_segment σ p hr ha haR hrR ends hscale i hn hx hy hs ht
    posx posy near inK φ record c₀ c₁ differ coherent joint.separate

end Sector

/-! ### The two-site pair -/
section Dimer
variable (p : Point b R) {r : ℝ} (hr : 0 < r)
  (ha : 0 ≤ 8*r) (haR : 8*r < R) (hrR : r ≤ R) (ends : Bool → Set N)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- The pair on a normal segment satisfies the scheduled microscopic
hypothesis at every thickness exceeding half the length of the segment. -/
theorem pair_microExtendible (n : N) {s t micro r' : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (short : s + t < 2*micro) :
    MicroExtendible (ExteriorDimer.system (p.f.boundaryMap n - s • p.normal.map n)
        (p.f.boundaryMap n + t • p.normal.map n))
      (ExteriorDimer.state (p.f.boundaryMap n - s • p.normal.map n)
        (p.f.boundaryMap n + t • p.normal.map n)) micro r' := by
  apply ExteriorDimer.microExtendible
  have e : (p.f.boundaryMap n - s • p.normal.map n) - (p.f.boundaryMap n + t • p.normal.map n) =
      -((s+t) • p.normal.map n) := by
    rw [add_smul]
    abel
  rw [dist_eq_norm, e, norm_neg, norm_smul, p.normal.norm_one, mul_one,
    Real.norm_of_nonneg (add_nonneg hs ht)]
  exact short

/-- The entangled pair with one qubit at inward depth `s` and the other at
outward height `t` on the normal line of a boundary point `n` of the
labeled end `i`. If the outward position also lies on the physical image of
that labeled half-collar, the separate sector of the pair is empty. The
state satisfies `MicroExtendible` whenever `s + t < 2 * micro`. -/
theorem pair_not_globalSeparateSectorNonempty (hscale : 128*r ≤ R) (i : Bool)
    {n : N} (hn : n ∈ ends i) {s t : ℝ} (hs : 0 ≤ s) (hsr : s < r) (ht : 0 < t) (htr : t < r)
    (tip : p.f.boundaryMap n + t • p.normal.map n ∈
      (workingSource (ExteriorDimer.system (p.f.boundaryMap n - s • p.normal.map n)
        (p.f.boundaryMap n + t • p.normal.map n)) p (8*r) ha haR).map ''
        occurrence p (8*r) (ends i)) :
    ¬GlobalSeparateSectorNonempty
      (ExteriorDimer.state (p.f.boundaryMap n - s • p.normal.map n)
        (p.f.boundaryMap n + t • p.normal.map n)) p ha haR hr hrR ends := by
  apply not_globalSeparateSectorNonempty_of_normal_segment _ p hr ha haR hrR ends hscale i hn
    (T := Finset.univ) (ix := false) (iy := true) (Finset.mem_univ _) (Finset.mem_univ _) hs ht
    rfl rfl ?_ ?_ (fun v => v)
    (fun c h => ExteriorDimer.state_record _ _ c fun e => h (Fin.ext e))
    (ExteriorDimer.zeros _ _) (ExteriorDimer.ones _ _)
    (by simp [ExteriorDimer.zeros, ExteriorDimer.ones]) ?_
  · intro j _
    cases j
    · change p.f.boundaryMap n - s • p.normal.map n ∈ ball (p.f.boundaryMap n) r
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, p.normal.norm_one,
        mul_one, Real.norm_of_nonneg hs]
      exact hsr
    · change p.f.boundaryMap n + t • p.normal.map n ∈ ball (p.f.boundaryMap n) r
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, p.normal.norm_one, mul_one,
        Real.norm_of_nonneg ht.le]
      exact htr
  · intro j _ hj
    cases j
    · exact absurd rfl hj
    · exact tip
  · rw [ExteriorDimer.state_coherent]
    norm_num

end Dimer

end ExtendibilityPaper.SectionNine.ExteriorObstruction

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ExteriorObstruction.exists_axis_branch,
      ``ExtendibilityPaper.SectionNine.ExteriorObstruction.not_globalSeparateSectorNonempty_of_normal_segment,
      ``ExtendibilityPaper.SectionNine.ExteriorObstruction.not_globalJointSectorNonempty_of_normal_segment,
      ``ExtendibilityPaper.SectionNine.ExteriorObstruction.pair_microExtendible,
      ``ExtendibilityPaper.SectionNine.ExteriorObstruction.pair_not_globalSeparateSectorNonempty] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

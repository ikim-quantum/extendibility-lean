import ExtendibilityPaper.SectionNine.BridgeGapHostEnds
import ExtendibilityPaper.Geometry.RoundBallFixedScale

/-! A tame planar bridge whose first filling is the lobe.

Start from a tame immersed bridge with two standard ends whose fillings
are at positive distance. Place the fillings by an ambient diffeomorphism
`ψ` and follow with `exp (b ·)` at the rates `b = (π - δ) / cos δ`,
`0 ≤ δ ≤ 1/4`. The source, its boundary marking and the labeled points
never change.

The bridges and both families of fillings are compact smooth families of
immersions that include the rate `π`. One radius `Q` is therefore a tame
radius, in the inward-collar sense, for every bridge and every filling.
`Q` is fixed by the starting bridge before `δ` is chosen.

For `δ > 0` both ends are standard, one filling is the embedded lobe and
its two closest boundary points face each other across an exterior gap of
width at most `2 δ`. Every two-sided normal radius of that filling is at
most the gap. At `δ = 0` the bridge is still a tame immersion at `Q` and
the two points of the labeled boundary have the same image. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold Real
namespace ExtendibilityPaper.SectionNine.GapHost
open ExtendibilityPaper.Geometry ExteriorGap BridgeFrame TameParameterSpace

/-- The closed unit disk with its inclusion into the plane. -/
def unitRegion : ImmersedRegion 2 (RoundBall.Source 2) (RoundBall.Boundary 2) where
  boundary := RoundBall.boundary 2
  map := ⟨fun x => x.val, RoundBall.contMDiff_coe 2⟩
  differential_injective := RoundBall.mfderiv_coe_injective 2

theorem lobe_toImmersedRegion {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ ≤ 1/4) :
    (lobe h₀ h₁).toImmersedRegion = expRegion unitRegion (rate δ) (rate_pos h₀.le h₁).ne' := rfl

theorem lobe_image {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ ≤ 1/4) :
    (lobe h₀ h₁).image = expMap (rate δ) '' closedBall 0 1 :=
  disk_image _ _ _

section Tame
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (2-1)) N]

theorem isTame_mono {f : ImmersedRegion 2 M N} {R Q : ℝ} (tame : f.IsTame R) (hQ : 0 < Q)
    (le : Q ≤ R) : f.IsTame Q := by
  obtain ⟨-, normal, curvature, ⟨u⟩⟩ := tame
  exact ⟨hQ, normal, curvature.mono le, ⟨u.restrictScale le⟩⟩

end Tame

/-- One radius is a tame radius for every lobe, including the limiting
immersion whose two ends touch. -/
theorem exists_uniform_lobe_radius :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4),
      (expRegion unitRegion (rate δ) (rate_pos h₀ h₁).ne').IsTame ε :=
  exists_uniform_host_radius (RoundBall.isTame 2 0 1 one_pos) unitRegion rfl

section Host
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (2-1)) N] [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M]
  [T2Space M] [IsManifold (𝓡 (2-1)) ∞ N] {b : SmoothBoundary 2 M N} {R : ℝ}

/-- The bridge of a placed pair of fillings. The first filling is placed
onto the closed unit disk and the second one inside a closed disk of
radius one. The radius `Q` is chosen before the angle `δ`. For every `δ`
the new bridge is tame at `Q`, both new fillings are tame at `Q` as
regions, both ends are standard, and the first filling is the lobe. -/
theorem exists_placed_gap_host (P : Point b R) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2)
    {S₁ S₂ : Set M} {G₁ G₂ : SmoothDiskEmbedding 2} (first : StandardEnd P.f S₁ G₁)
    (second : StandardEnd P.f S₂ G₂) (unit : ψ '' G₁.image = closedBall 0 1) {c : Ambient 2}
    (inside : ψ '' G₂.image ⊆ closedBall c 1) :
    ∃ Q : ℝ, 0 < Q ∧
      (∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4),
        (hostRegion P.f ψ (rate δ) (rate_pos h₀ h₁).ne').IsTame Q) ∧
      ∀ {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ ≤ 1/4),
        ∃ p : Point b Q,
          p.f = hostRegion P.f ψ (rate δ) (rate_pos h₀.le h₁).ne' ∧
          (lobe h₀ h₁).toImmersedRegion.IsTame Q ∧
          (hostDisk G₂ ψ (rate_pos h₀.le h₁) (rate_lt_pi h₀ h₁) inside).toImmersedRegion.IsTame Q ∧
          StandardEnd p.f S₁ (lobe h₀ h₁) ∧
          StandardEnd p.f S₂ (hostDisk G₂ ψ (rate_pos h₀.le h₁) (rate_lt_pi h₀ h₁) inside) := by
  obtain ⟨ε₁, hε₁, bridge⟩ := exists_uniform_host_radius P.isTame (P.f.postcompose ψ) rfl
  obtain ⟨ε₂, hε₂, lobes⟩ := exists_uniform_lobe_radius
  obtain ⟨ε₃, hε₃, others⟩ := exists_uniform_disk_radius (G₂.postcompose ψ)
  let Q := min ε₁ (min ε₂ ε₃)
  have hQ : 0 < Q := lt_min hε₁ (lt_min hε₂ hε₃)
  have le₁ : Q ≤ ε₁ := min_le_left _ _
  have le₂ : Q ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have le₃ : Q ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Q, hQ, fun δ h₀ h₁ => isTame_mono (bridge δ h₀ h₁) hQ le₁, fun {δ} h₀ h₁ => ?_⟩
  have pos := rate_pos h₀.le h₁
  have small := rate_lt_pi h₀ h₁
  have tame : (hostRegion P.f ψ (rate δ) pos.ne').IsTame Q :=
    isTame_mono (bridge δ h₀.le h₁) hQ le₁
  have unit' : ψ '' G₁.image ⊆ closedBall 0 1 := unit.le
  refine ⟨Point.ofTame (hostRegion P.f ψ (rate δ) pos.ne') P.boundary_eq tame, rfl, isTame_mono (lobes δ h₀.le h₁) hQ le₂,
    isTame_mono (others δ h₀.le h₁) hQ le₃, ?_, ?_⟩
  · exact first.host ψ pos small unit' (by rw [lobe_image, unit])
  · exact second.host ψ pos small inside (hostDisk_image G₂ ψ pos small inside)

theorem rate_zero : rate 0 = π := by simp [rate]

omit [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M] [T2Space M] [IsManifold (𝓡 (2-1)) ∞ N] in
/-- At the rate `π` the first labeled face is no longer embedded. Two
distinct labeled points have the same image. -/
theorem host_limit_touch {f : ImmersedRegion 2 M N} (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) {S₁ : Set M}
    {G₁ : SmoothDiskEmbedding 2} (first : StandardEnd f S₁ G₁)
    (unit : ψ '' G₁.image = closedBall 0 1) :
    ∃ x ∈ S₁, ∃ y ∈ S₁, x ≠ y ∧ expMap π (ψ (f.map x)) = expMap π (ψ (f.map y)) := by
  have circle : ψ '' (f.map '' S₁) = sphere (0 : Ambient 2) 1 := by
    rw [first.face]
    change ψ.toHomeomorph '' frontier G₁.image = _
    rw [ψ.toHomeomorph.image_frontier]
    change frontier (ψ '' G₁.image) = _
    rw [unit, frontier_closedBall _ one_ne_zero]
  have upper : (tip 0 (Or.inl rfl) : Ambient 2) ∈ ψ '' (f.map '' S₁) :=
    circle ▸ (tip 0 (Or.inl rfl)).property
  have lower : (tip 0 (Or.inr rfl) : Ambient 2) ∈ ψ '' (f.map '' S₁) :=
    circle ▸ (tip 0 (Or.inr rfl)).property
  obtain ⟨_, ⟨x, hx, rfl⟩, ex⟩ := upper
  obtain ⟨_, ⟨y, hy, rfl⟩, ey⟩ := lower
  refine ⟨x, hx, y, hy, ?_, ?_⟩
  · intro eq
    subst eq
    have same : plane (tipSource 0 1) = plane (tipSource 0 (-1)) := ex.symm.trans ey
    have im := congrArg Complex.im (plane.injective same)
    simp [tipSource] at im
    linarith
  · rw [ex, ey, ← rate_zero, expMap_tip le_rfl (by norm_num), expMap_tip le_rfl (by norm_num)]
    simp [tipImage]

/-- The same with labeled annuli. Each labeled annulus of the starting
bridge is transported to a labeled annulus of the new bridge with the
same material marking, and its outer filling is the new filling. -/
theorem exists_placed_gap_host_annuli (P : Point b R) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2)
    (a₁ a₂ : MarkedAnnularEnd P.f) (unit : ψ '' a₁.outer.image = closedBall 0 1) {c : Ambient 2}
    (inside : ψ '' a₂.outer.image ⊆ closedBall c 1) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ ≤ 1/4),
      ∃ (p : Point b Q) (e₁ e₂ : MarkedAnnularEnd p.f),
        p.f = hostRegion P.f ψ (rate δ) (rate_pos h₀.le h₁).ne' ∧
        e₁.mark = a₁.mark ∧ e₂.mark = a₂.mark ∧ e₁.outer = lobe h₀ h₁ ∧
        e₂.outer.image = expMap (rate δ) '' (ψ '' a₂.outer.image) ∧
        e₁.outer.toImmersedRegion.IsTame Q ∧ e₂.outer.toImmersedRegion.IsTame Q := by
  obtain ⟨ε₁, hε₁, bridge⟩ := exists_uniform_host_radius P.isTame (P.f.postcompose ψ) rfl
  obtain ⟨ε₂, hε₂, lobes⟩ := exists_uniform_lobe_radius
  obtain ⟨ε₃, hε₃, others⟩ := exists_uniform_disk_radius (a₂.outer.postcompose ψ)
  let Q := min ε₁ (min ε₂ ε₃)
  have hQ : 0 < Q := lt_min hε₁ (lt_min hε₂ hε₃)
  have le₁ : Q ≤ ε₁ := min_le_left _ _
  have le₂ : Q ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have le₃ : Q ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Q, hQ, fun {δ} h₀ h₁ => ?_⟩
  have pos := rate_pos h₀.le h₁
  have small := rate_lt_pi h₀ h₁
  have tame : (hostRegion P.f ψ (rate δ) pos.ne').IsTame Q :=
    isTame_mono (bridge δ h₀.le h₁) hQ le₁
  have unit' : ψ '' a₁.outer.image ⊆ closedBall 0 1 := unit.le
  exact ⟨Point.ofTame (hostRegion P.f ψ (rate δ) pos.ne') P.boundary_eq tame,
    hostMarkedEnd a₁ ψ pos small unit' (lobe h₀ h₁) (by rw [lobe_image, unit]),
    hostMarkedEnd a₂ ψ pos small inside (hostDisk a₂.outer ψ pos small inside)
      (hostDisk_image a₂.outer ψ pos small inside),
    rfl, rfl, rfl, rfl, hostDisk_image a₂.outer ψ pos small inside,
    isTame_mono (lobes δ h₀.le h₁) hQ le₂, isTame_mono (others δ h₀.le h₁) hQ le₃⟩

end Host

section Gap
variable {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ ≤ 1/4)

/-- A tame lobe has its facing pair across a gap of width at most `2 δ`,
whatever its tame radius, and no two-sided normal tube above the gap. -/
theorem lobe_gap {Q : ℝ} (tame : (lobe h₀ h₁).toImmersedRegion.IsTame Q) :
    0 < gap δ ∧ gap δ ≤ 2 * δ ∧
      (∃ ν : (lobe h₀ h₁).toImmersedRegion.UnitNormal,
        (lobe h₀ h₁).toImmersedRegion.CurvatureBound ν Q ∧
        Nonempty ((lobe h₀ h₁).toImmersedRegion.InnerNormalCollar ν Q) ∧
        Nonempty (FacingPair (lobe h₀ h₁) ν (gap δ))) ∧
      ∀ e : ℝ, (lobe h₀ h₁).IsTameBoundary e → e ≤ gap δ := by
  obtain ⟨hQ, ν, curvature, ⟨u⟩⟩ := tame
  exact ⟨gap_pos h₀ h₁, gap_le h₀ h₁, ⟨ν, curvature, ⟨u⟩, ⟨facingPair h₀ h₁ u hQ⟩⟩,
    fun _ => lobe_tame_radius_le h₀ h₁⟩

end Gap

end ExtendibilityPaper.SectionNine.GapHost

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GapHost.exists_uniform_lobe_radius,
      ``ExtendibilityPaper.SectionNine.GapHost.exists_placed_gap_host,
      ``ExtendibilityPaper.SectionNine.GapHost.host_limit_touch,
      ``ExtendibilityPaper.SectionNine.GapHost.exists_placed_gap_host_annuli,
      ``ExtendibilityPaper.SectionNine.GapHost.lobe_gap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

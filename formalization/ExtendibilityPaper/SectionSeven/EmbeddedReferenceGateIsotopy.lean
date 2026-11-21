import ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate
import ExtendibilityPaper.Geometry.RoundBallGrowthTranslated
import ExtendibilityPaper.Geometry.HalfLipschitzPointProvenance
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Proposition `prop:ball-unique-0` at the reference gate scale, from growth of slices

The gates, the microscopic family and the information convex set all have
the reference radius `r`. The single geometric input is `HasReferenceGrowth`:
a slice `X` can be grown past its `η`-neighbourhood by a circuit whose gates
are configurations of the family inside radius-`r` balls contained in
`B_{2r}(X)`. This is Theorem `thm:geom_circuit` for one embedded slice. The
library proves it for round balls of every radius at least `r`
(`hasReferenceGrowth_closedBall`). For a general slice its growth circuits
(`CurvatureBound.exists_local_growth_circuit`) require the curvature radius
to be at least `256` times the gate radius, whereas the manuscript's proof
works at curvature radius `r` with footprint `r/6`, slope at most
`(1/6)/√(1 - 1/36)` and distortion at most `0.31` on `B_{r/6} × [-r/6, r/6]`.

Given this input for every slice, the round seed, the subdivision of the
isotopy, the concatenation of the circuits and the quantum reconstruction
are proved here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate

open Geometry Geometry.MicroRecipe Geometry.TameGrowth

universe u v

/-! ### Circuits along a family of regions -/

section Chain

variable {E : Type u} [MetricSpace E]

/-- **Growth of one slice at the reference radius** (Theorem
`thm:geom_circuit` for an embedded region, in ambient coordinates). A
nonempty geometric circuit transforms `X` into a region containing its open
`η`-neighbourhood. Each gate is a configuration of `Γ` inside a radius-`r`
ball contained in `B_{2r}(X)`. -/
def HasReferenceGrowth (Γ : Set (Configuration E)) (r η : ℝ) (X : Set E) : Prop :=
  ∃ (C : Geometry.Circuit E) (Z : Set E), C ≠ [] ∧ C.Transforms X Z ∧ thickening η X ⊆ Z ∧
    ∀ L ∈ C, ∀ i : Fin L.count, ∃ cfg ∈ Γ, L.gate i = cfg.toGate ∧
      ∃ c, cfg.support ⊆ ball c r ∧ ball c r ⊆ thickening (2*r) X

/-- Every gate is a configuration of `Γ` inside a radius-`r` ball in `V`. -/
def CertifiedIn (Γ : Set (Configuration E)) (r : ℝ) (V : Set E) (C : Geometry.Circuit E) :
    Prop :=
  ∀ L ∈ C, ∀ i : Fin L.count, ∃ cfg ∈ Γ, L.gate i = cfg.toGate ∧
    ∃ c, cfg.support ⊆ ball c r ∧ ball c r ⊆ V

theorem HasReferenceGrowth.mono_family {Γ Γ' : Set (Configuration E)} {r η : ℝ} {X : Set E}
    (h : HasReferenceGrowth Γ r η X) (hΓ : Γ ⊆ Γ') : HasReferenceGrowth Γ' r η X := by
  obtain ⟨C, Z, hne, hC, hZ, hg⟩ := h
  refine ⟨C, Z, hne, hC, hZ, fun L hL i => ?_⟩
  obtain ⟨cfg, hcfg, he, hc⟩ := hg L hL i
  exact ⟨cfg, hΓ hcfg, he, hc⟩

/-- **Concatenation along a family.** The regions `X t` move by less than
`η` over short parameter steps, each grows past its `η`-neighbourhood, and
each `B_{2r}(X t)` lies in the window. Then one circuit transforms `X 0` into
a region containing `X 1`, with every gate certified in the window. -/
theorem exists_circuit_of_growth {X : unitInterval → Set E} {Γ : Set (Configuration E)}
    {r η : ℝ} {V : Set E}
    (hcont : ∃ δ > 0, ∀ s t : unitInterval, dist s t < δ → X t ⊆ thickening η (X s))
    (hgrow : ∀ t, HasReferenceGrowth Γ r η (X t))
    (hwindow : ∀ t, thickening (2*r) (X t) ⊆ V) :
    ∃ (C : Geometry.Circuit E) (Z : Set E),
      C.Transforms (X 0) Z ∧ X 1 ⊆ Z ∧ CertifiedIn Γ r V C := by
  obtain ⟨δ, hδ, hstep⟩ := hcont
  obtain ⟨n, hn⟩ := exists_nat_gt (1/δ)
  have hnpos : (0:ℝ) < n := lt_trans (by positivity) hn
  have hnδ : 1/(n:ℝ) < δ := by
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  let pt (k : ℕ) : unitInterval :=
    ⟨min 1 ((k:ℝ)/n), le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hdist (k : ℕ) : dist (pt k) (pt (k+1)) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have h := abs_min_sub_min_le_max (1:ℝ) ((k:ℝ)/n) 1 (((k+1 : ℕ):ℝ)/n)
    have he : |(k:ℝ)/n - ((k+1 : ℕ):ℝ)/n| = 1/n := by
      have : (k:ℝ)/n - ((k+1 : ℕ):ℝ)/n = -(1/n) := by
        push_cast
        field_simp
        ring
      rw [this, abs_neg, abs_of_pos (by positivity)]
    rw [sub_self, abs_zero, he, max_eq_right (by positivity)] at h
    exact lt_of_le_of_lt h hnδ
  have key : ∀ k : ℕ, ∃ (C : Geometry.Circuit E) (Z : Set E),
      C.Transforms (X 0) Z ∧ X (pt k) ⊆ Z ∧ CertifiedIn Γ r V C := by
    intro k
    induction k with
    | zero =>
      have h0 : pt 0 = 0 := by
        apply Subtype.ext
        change min 1 (((0:ℕ):ℝ)/n) = 0
        simp
      refine ⟨[], X 0, .nil _, by rw [h0], ?_⟩
      intro L hL
      exact absurd hL (List.not_mem_nil)
    | succ k ih =>
      obtain ⟨C, Z, hC, hXZ, hcert⟩ := ih
      obtain ⟨C', Z', hne, hC', hZ', hg⟩ := hgrow (pt k)
      refine ⟨C ++ C', Z', hC.append (hC'.mono_source hne hXZ),
        (hstep (pt k) (pt (k+1)) (hdist k)).trans hZ', ?_⟩
      intro L hL i
      rcases List.mem_append.mp hL with h | h
      · exact hcert L h i
      · obtain ⟨cfg, hcfg, he, c, hs, hb⟩ := hg L h i
        exact ⟨cfg, hcfg, he, c, hs, hb.trans (hwindow _)⟩
  have h1 : pt n = 1 := by
    apply Subtype.ext
    change min 1 ((n:ℝ)/n) = 1
    rw [div_self hnpos.ne', min_self]
  obtain ⟨C, Z, hC, hXZ, hcert⟩ := key n
  exact ⟨C, Z, hC, by rwa [h1] at hXZ, hcert⟩

/-- A jointly continuous family of maps on a compact source moves its image
by less than `η` over short parameter steps. -/
theorem range_step_of_continuous {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (f : unitInterval × M → E) (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s t : unitInterval, dist s t < δ →
      range (fun x => f (t, x)) ⊆ thickening η (range (fun x => f (s, x))) := by
  let g : C(unitInterval, C(M, E)) := (ContinuousMap.mk f hf).curry
  have hu : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hu η hη
  refine ⟨δ, hδ, fun s t hst => ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [mem_thickening_iff]
  refine ⟨f (s, x), mem_range_self x, ?_⟩
  have hd : dist (g t) (g s) < η := h (by rwa [dist_comm])
  exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := g t) (g := g s) x) hd

end Chain

/-! ### Round slices grow at the reference radius -/

section Round

variable {d : ℕ} [NeZero d]

/-- **Round slices.** A closed ball of radius `S ≥ r` grows past its
`η`-neighbourhood by standard gates of radius `r` itself, each inside a
radius-`r` ball contained in `B_{2r}` of the ball. Here
`η = scheduleGrowth (packingBound d 32) (macroNetScale r)`. -/
theorem hasReferenceGrowth_closedBall (center : Ambient d) {r S micro : ℝ}
    (hr : 0 < r) (hrS : r ≤ S) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) :
    HasReferenceGrowth (standardScheduledConfigurations d micro r) r
      (scheduleGrowth (packingBound d 32) (macroNetScale r)) (closedBall center S) := by
  have hm := one_le_packingBound_thirtyTwo d
  have hg : 0 < scheduleGrowth (packingBound d 32) (macroNetScale r) :=
    scheduleGrowth_pos hm (macroNetScale_pos hr)
  have hmicroMax' : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale r) := by
    rwa [scheduleMicro_macroNetScale_eq]
  have hS : 0 < S := hr.trans_le hrS
  obtain ⟨C, hlen, hrun, hgate⟩ := RoundSphere.exists_standard_closedBall_step (d := d) hS hr
    hrS (le_refl S) hmicro hmicroMax' (start := 0) (by simpa using hg.le)
  simp only [add_zero] at hrun
  refine ⟨C.image (fun x => center + x) (add_right_injective center),
    closedBall center (S + scheduleGrowth (packingBound d 32) (macroNetScale r)), ?_, ?_, ?_, ?_⟩
  · intro hnil
    have hl := congrArg List.length hnil
    rw [Circuit.image_length, hlen] at hl
    simp only [List.length_nil] at hl
    omega
  · have h := hrun.image (fun x => center + x) (add_right_injective center)
    simpa only [RoundBall.image_closedBall_translate, add_zero] using h
  · rw [thickening_closedBall hg hS.le, add_comm]
    exact ball_subset_closedBall
  · intro L hL j
    obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
    have hstd : RoundBall.StandardGateInBall micro r S (L₀.gate j) := by
      obtain ⟨cfg, hcfg, he, c, hc, hs, hb⟩ := hgate L₀ hL₀ j
      exact ⟨cfg, hcfg, he, c, hc, hs, hb⟩
    obtain ⟨cfg, hcfg, he, c, _, hs, hb⟩ := hstd.translate center
    refine ⟨cfg, hcfg, he, c, hs, ?_⟩
    rw [thickening_closedBall (by linarith) hS.le, add_comm]
    exact hb

end Round

/-! ### The proposition at the reference gate scale -/

section Main

variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {dataR r micro η : ℝ}

/-- **Proposition `prop:ball-unique-0` at the reference gate scale, for a
family of regions.** `X 0` is a closed geometric `r`-ball, the regions move
continuously, and `B_{2r}(X t) ⊆ B_{2r}(X 1) = Y⁺`. The data are extendible
on a family `Γ` at the reference scale containing the standard gates, and
every slice has `HasReferenceGrowth`. Then at most one state on `Y = X 1`
extends to `Y⁺` consistently with every radius-`r` ball in `Y⁺`. -/
theorem informationConvexOn_subsingleton_of_growth (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    {Γ : Set (Configuration (Ambient d))}
    (hΓ : standardScheduledConfigurations d micro r ⊆ Γ)
    (hD : Admission.IsReferenceExtendible data Γ)
    (X : unitInterval → Set (Ambient d)) (center : Ambient d)
    (hround : X 0 = closedBall center r) (hbdd : Bornology.IsBounded (X 1))
    (hcont : ∃ δ > 0, ∀ s t : unitInterval, dist s t < δ → X t ⊆ thickening η (X s))
    (hgrow : ∀ t, HasReferenceGrowth Γ r η (X t))
    (hcontain : ∀ t, thickening (2*r) (X t) ⊆ thickening (2*r) (X 1))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (X 1) → ball c dataR ⊆ U) :
    (data.informationConvexOn (X 1) (thickening (2*r) (X 1)) hbdd hbdd.thickening
      (self_subset_thickening (by positivity) _) r hrR).Subsingleton := by
  obtain ⟨hseedpos, hseedr, hseed, C₀, hlen₀, hrun₀, hgate₀⟩ :=
    RoundBall.exists_standard_growth_circuit_center_explicit (d := d) center hr (le_refl r)
      hmicro hmicroMax
  obtain ⟨C₁, Z, hrun₁, hXZ, hcert₁⟩ := exists_circuit_of_growth hcont hgrow hcontain
  have hwin0 : ball center (r + 2*r) ⊆ thickening (2*r) (X 1) := by
    refine Subset.trans ?_ (hcontain 0)
    rw [hround, thickening_closedBall (by linarith) hr.le, add_comm]
  have hrun : (C₀ ++ C₁).Transforms
      (closedBall center (r - scheduleGrowth (packingBound d 32) (macroNetScale r))) Z := by
    apply hrun₀.append
    rw [← hround]
    exact hrun₁
  apply informationConvexOn_subsingleton_of_physicalCircuit data hrR hbdd.thickening Γ hbdd
    (self_subset_thickening (by positivity) _) hD center hseedr
    ((ball_subset_ball (by linarith)).trans hwin0)
    (hadm center ((ball_subset_ball (by linarith)).trans hwin0)) hrun hXZ
  intro L hL i
  rcases List.mem_append.mp hL with h | h
  · obtain ⟨cfg, hcfg, he, c, _, hs, hb⟩ := hgate₀ L h i
    exact ⟨⟨cfg, c, hΓ hcfg, hs, hb.trans hwin0, hadm c (hb.trans hwin0)⟩, he⟩
  · obtain ⟨cfg, hcfg, he, c, hs, hb⟩ := hcert₁ L h i
    exact ⟨⟨cfg, c, hcfg, hs, hb, hadm c hb⟩, he⟩

/-- **Proposition `prop:ball-unique-0` at the reference gate scale, for a
continuous family of maps.** The slices are the images `F t (M)` of a compact
source, `F 0 (M)` is a closed geometric `r`-ball, and
`B_{2r}(F t (M)) ⊆ B_{2r}(F 1 (M))`. -/
theorem informationConvexOn_subsingleton_of_family_growth (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    {Γ : Set (Configuration (Ambient d))}
    (hΓ : standardScheduledConfigurations d micro r ⊆ Γ)
    (hD : Admission.IsReferenceExtendible data Γ)
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (F : unitInterval × M → Ambient d) (hF : Continuous F) (center : Ambient d)
    (hround : range (fun x => F (0, x)) = closedBall center r)
    (hη : 0 < η)
    (hgrow : ∀ t : unitInterval,
      HasReferenceGrowth Γ r η (range (fun x => F (t, x))))
    (hcontain : ∀ t : unitInterval, thickening (2*r) (range (fun x => F (t, x))) ⊆
      thickening (2*r) (range (fun x => F (1, x))))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range (fun x => F (1, x))) → ball c dataR ⊆ U) :
    (data.informationConvexOn (range (fun x => F (1, x)))
      (thickening (2*r) (range (fun x => F (1, x))))
      (isCompact_range (hF.comp (Continuous.prodMk_right 1))).isBounded
      (isCompact_range (hF.comp (Continuous.prodMk_right 1))).isBounded.thickening
      (self_subset_thickening (by positivity) _) r hrR).Subsingleton :=
  informationConvexOn_subsingleton_of_growth data hr hrR hmicro hmicroMax hΓ hD
    (fun t => range (fun x => F (t, x))) center hround _
    (range_step_of_continuous F hF hη) hgrow hcontain hadm

end Main

/-! ### The manuscript family -/

section Manuscript

variable {n : ℕ}
variable {H : AmbientSpinSystem.{0,u} (Ambient (n+1))} {U : Set (Ambient (n+1))}
variable {dataR r micro η : ℝ}

/-- The same statement with extendibility over the full half-Lipschitz
family `Λ(micro, r)` of Definition `def:Lambda-micro`. -/
theorem informationConvexOn_subsingleton_of_halfLipschitz_growth
    (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hD : Admission.IsReferenceExtendible data (halfLipschitzConfigurations n micro r))
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (F : unitInterval × M → Ambient (n+1)) (hF : Continuous F) (center : Ambient (n+1))
    (hround : range (fun x => F (0, x)) = closedBall center r)
    (hη : 0 < η)
    (hgrow : ∀ t : unitInterval, HasReferenceGrowth (halfLipschitzConfigurations n micro r) r η
      (range (fun x => F (t, x))))
    (hcontain : ∀ t : unitInterval, thickening (2*r) (range (fun x => F (t, x))) ⊆
      thickening (2*r) (range (fun x => F (1, x))))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range (fun x => F (1, x))) → ball c dataR ⊆ U) :
    (data.informationConvexOn (range (fun x => F (1, x)))
      (thickening (2*r) (range (fun x => F (1, x))))
      (isCompact_range (hF.comp (Continuous.prodMk_right 1))).isBounded
      (isCompact_range (hF.comp (Continuous.prodMk_right 1))).isBounded.thickening
      (self_subset_thickening (by positivity) _) r hrR).Subsingleton :=
  informationConvexOn_subsingleton_of_family_growth data hr hrR hmicro hmicroMax
    (standardScheduledConfigurations_subset_halfLipschitzConfigurations n micro r) hD
    F hF center hround hη hgrow hcontain hadm

end Manuscript

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.exists_circuit_of_growth,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.range_step_of_continuous,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.hasReferenceGrowth_closedBall,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.informationConvexOn_subsingleton_of_growth,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.informationConvexOn_subsingleton_of_family_growth,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.informationConvexOn_subsingleton_of_halfLipschitz_growth] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

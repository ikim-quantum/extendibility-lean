import ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysicalOffsetRegion
import ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitMain

/-!
# Recovery of the outer collar at the reference radius

Manuscript reference: Proposition `prop:collar-recovery`, for the boundary
`N = ∂Y` of an embedded region, with `B = N^{[-r₁,0)}`, `C = N^{[0,r₁)}`,
`D = N^{[r₁,2r₁)}`.

`Y` is closed and bounded with two-sided tangent balls of radius `r`, and its
outer tangent balls exist at every radius below `2r`. Each closed
`t`-neighbourhood, `t < r`, then has two-sided tangent balls of radius `r`,
so the growth pass of `EmbeddedReferenceCircuit` can be repeated. The
resulting circuit transforms `Y` into its closed `r`-neighbourhood. Each gate
is a configuration of the fixed standard family at radius `r`, inside a ball
of radius `r` whose center is not interior to `Y` and which lies in
`B_{2r}(Y)`. Such a ball is contained in the tube of points of `B_{2r}(Y)`
at depth less than `r`. Extendibility then gives one channel that recovers
the marginal on the tube part of the closed `r`-neighbourhood from the
marginal on the tube part of `Y`, for every joint state with a spectator
whose tube marginal is `r`-consistent on the tube.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Geometry Geometry.TameGrowth Geometry.MicroRecipe
open EmbeddedReferenceGraph

variable {d : ℕ} {Y : Set (Ambient d)} {ν : Ambient d → Ambient d} {R : ℝ}

/-- The stage of constant height `g` is the closed `g`-neighbourhood. -/
theorem stage_const_eq_cthickening (h : TwoSidedBalls Y ν R) (hYc : IsClosed Y) {g : ℝ}
    (hg0 : 0 ≤ g) (hgR : g ≤ R/128) : stage Y ν R (fun _ => g) = cthickening g Y := by
  have hR := h.pos
  ext z
  constructor
  · rintro (⟨hz, _⟩ | ⟨q, t, ht, hle, rfl⟩)
    · exact self_subset_cthickening Y hz
    · have hle' : t ≤ g := hle
      rcases le_or_gt t 0 with hneg | hpos
      · apply self_subset_cthickening Y
        rcases eq_or_lt_of_le hneg with h0 | hlt
        · rw [h0, zero_smul, add_zero]
          exact hYc.frontier_subset q.property
        · exact h.offset_mem_of_neg q.property hlt (by linarith [(abs_le.mp ht).1])
      · apply mem_cthickening_of_dist_le _ q.val g Y (hYc.frontier_subset q.property)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, h.unit _ q.property, mul_one,
          Real.norm_eq_abs, abs_of_pos hpos]
        exact hle'
  · intro hz
    by_cases hzY : z ∈ Y
    · have hz0 : z ∈ stage Y ν R (fun _ => 0) := by
        rw [stage_zero h hYc]
        exact hzY
      rcases hz0 with h1 | ⟨q, t, ht, hle, he⟩
      · exact Or.inl h1
      · have hle' : t ≤ 0 := hle
        exact Or.inr ⟨q, t, ht, hle'.trans hg0, he⟩
    · have hne : Y.Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        rw [hempty, cthickening_empty] at hz
        exact hz
      have hle := infDist_le_of_mem_cthickening hg0 hz
      obtain ⟨q, hq, hzq⟩ := h.exists_offset_eq hYc hne h.ballOut hzY (by linarith)
      have hpos : 0 ≤ infDist z Y := infDist_nonneg
      refine Or.inr ⟨⟨q, hq⟩, infDist z Y, ?_, hle, hzq⟩
      rw [abs_of_nonneg hpos]
      linarith

/-- **One pass with an exact target.** For every growth `g` up to the
scheduled growth, a circuit of gates of the fixed standard family at radius
`R` transforms the region into its closed `g`-neighbourhood. The support of
each gate lies in the ball of radius `R` around a boundary point. -/
theorem exists_reference_pass [NeZero d] (hd : 2 ≤ d) (h : TwoSidedBalls Y ν R)
    (hYc : IsClosed Y) (hY : Bornology.IsBounded Y) {micro g : ℝ} (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale R))
    (hg0 : 0 ≤ g) (hg : g ≤ scheduleGrowth (packingBound d 32) (macroNetScale R)) :
    ∃ C : Circuit (Ambient d), C ≠ [] ∧ C.Transforms Y (cthickening g Y) ∧
      ∀ L ∈ C, ∀ i : Fin L.count, ∃ cfg ∈ standardScheduledConfigurations d micro R,
        L.gate i = cfg.toGate ∧ ∃ c ∈ frontier Y, cfg.support ⊆ ball c R := by
  have hR := h.pos
  have hm := one_le_packingBound_thirtyTwo d
  have hη0 : 0 < scheduleGrowth (packingBound d 32) (macroNetScale R) :=
    scheduleGrowth_pos hm (macroNetScale_pos hR)
  obtain ⟨centers, color, hsep, _, htotal, hoverlap, _⟩ := exists_slice_partition h hY
  obtain ⟨_, _, _, hslope, _, hsize, hdepth, _, hmicros, _, _⟩ :=
    RoundSphere.round_schedule_budgets (S := R) (start := 0) hm hR (le_refl R)
      hmicro.le hmicroMax (by simpa using hη0.le)
  have hmacro : macroNetScale R = R/12 := rfl
  rw [hmacro] at hsize hmicros
  rw [abs_zero, zero_add] at hdepth
  have hslope0 : (scheduleGrowth (packingBound d 32) (macroNetScale R) +
      4*(packingBound d 32 : ℕ)*micro) * (8*((packingBound d 32 : ℕ):ℝ)/(R/12)) ≤ 1/48 := hslope
  have hcoef : 0 ≤ 8*((packingBound d 32 : ℕ):ℝ)/(R/12) := by positivity
  have hslope' : (g + 4*(packingBound d 32 : ℕ)*micro) *
      (8*((packingBound d 32 : ℕ):ℝ)/(R/12)) ≤ 1/48 :=
    (mul_le_mul_of_nonneg_right (by linarith) hcoef).trans hslope0
  have hdepth0 : scheduleGrowth (packingBound d 32) (macroNetScale R) +
      4*(packingBound d 32 : ℕ)*micro + 4*micro ≤ R/128 := hdepth
  have hdepth' : g + 4*(packingBound d 32 : ℕ)*micro + 4*micro ≤ R/128 := by linarith
  have hdepth2 : |(0:ℝ)| + g + 4*(packingBound d 32 : ℕ)*micro + 2*micro ≤ R/128 := by
    rw [abs_zero, zero_add]
    linarith
  have hsize' : R/6 + 2*micro ≤ 7*R/40 := by linarith
  have hmicroR : micro ≤ R/2 := by linarith
  have hgR : g ≤ R/128 := by
    have hnn : 0 ≤ 4*((packingBound d 32 : ℕ):ℝ)*micro := by positivity
    linarith
  obtain ⟨C, hlen, hrun, hgate⟩ := exists_slice_circuit h (fun i : centers => (i : Bdry Y))
    color g micro hsep htotal hoverlap hg0 hmicro hslope' hdepth' hsize' hYc
  rw [stage_const_eq_cthickening h hYc hg0 hgR] at hrun
  refine ⟨C, ?_, hrun, ?_⟩
  · intro hnil
    rw [hnil, List.length_nil] at hlen
    omega
  · intro L hL j
    obtain ⟨i, hi⟩ := hgate L hL j
    obtain ⟨cfg, hcfg, hcg, -⟩ := exists_scheduled_gate h
      (fun i : centers => (i : Bdry Y)) color g micro 0 hsep htotal hoverlap
      hg0 hmicro hslope' hdepth2 hd hmicroR i
    have hgi : cfg.toGate = sliceGate h (fun i : centers => (i : Bdry Y)) color g micro i :=
      hcg
    refine ⟨cfg, hcfg, by rw [hi, hgi], (i : Bdry Y).val, (i : Bdry Y).property, ?_⟩
    intro x hx
    have hx1 : x ∈ cfg.toGate.support := hx
    rw [hgi] at hx1
    obtain ⟨v, t, ht, rfl⟩ := sliceGate_support_offset h (fun i : centers => (i : Bdry Y))
      color g micro htotal hoverlap hg0 hmicro hslope' hdepth' hsize' i hx1
    have hdist := offset_chartPoint_dist_le h (i : Bdry Y) v t
    rw [mem_ball]
    linarith

/-- **The circuit of the outer collar.** A closed bounded region with
two-sided tangent balls of radius `R`, whose outer tangent balls exist at
every radius below `2R`, is transformed into its closed `R`-neighbourhood by
a circuit of gates of the fixed standard family at radius `R`. Each gate lies
in a ball of radius `R` inside `B_{2R}(Y)` whose center is not interior to
`Y`. -/
theorem exists_collar_circuit [NeZero d] (hd : 2 ≤ d) (h : TwoSidedBalls Y ν R)
    (hYc : IsClosed Y) (hY : Bornology.IsBounded Y) (hne : Y.Nonempty)
    (hout : ∀ S, S < 2*R → ∀ q ∈ frontier Y, Disjoint (ball (q + S • ν q) S) Y)
    {micro : ℝ} (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale R)) :
    ∃ C : Circuit (Ambient d), C ≠ [] ∧ C.Transforms Y (cthickening R Y) ∧
      ∀ L ∈ C, ∀ i : Fin L.count, ∃ cfg ∈ standardScheduledConfigurations d micro R,
        L.gate i = cfg.toGate ∧
        ∃ c, cfg.support ⊆ ball c R ∧ ball c R ⊆ thickening (2*R) Y ∧ c ∉ interior Y := by
  have hR := h.pos
  have hη0 : 0 < scheduleGrowth (packingBound d 32) (macroNetScale R) :=
    scheduleGrowth_pos (one_le_packingBound_thirtyTwo d) (macroNetScale_pos hR)
  obtain ⟨K, hK, hKη⟩ : ∃ K : ℕ, 0 < K ∧
      R ≤ K * scheduleGrowth (packingBound d 32) (macroNetScale R) := by
    refine ⟨⌈R / scheduleGrowth (packingBound d 32) (macroNetScale R)⌉₊,
      Nat.ceil_pos.mpr (div_pos hR hη0), ?_⟩
    have hle := Nat.le_ceil (R / scheduleGrowth (packingBound d 32) (macroNetScale R))
    rwa [div_le_iff₀ hη0] at hle
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have hg0 : 0 < R / K := div_pos hR hKr
  have hgη : R / K ≤ scheduleGrowth (packingBound d 32) (macroNetScale R) := by
    rw [div_le_iff₀ hKr]
    linarith
  have hKg : (K:ℝ) * (R / K) = R := by field_simp
  have key : ∀ k : ℕ, k ≤ K → ∃ C : Circuit (Ambient d), (0 < k → C ≠ []) ∧
      C.Transforms Y (cthickening (k * (R / K)) Y) ∧
      ∀ L ∈ C, ∀ i : Fin L.count, ∃ cfg ∈ standardScheduledConfigurations d micro R,
        L.gate i = cfg.toGate ∧
        ∃ c, cfg.support ⊆ ball c R ∧ ball c R ⊆ thickening (2*R) Y ∧ c ∉ interior Y := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], fun h0 => absurd h0 (lt_irrefl 0), ?_, ?_⟩
      · rw [Nat.cast_zero, zero_mul, cthickening_zero, hYc.closure_eq]
        exact .nil Y
      · intro L hL
        exact absurd hL List.not_mem_nil
    | succ k ih =>
      intro hk
      obtain ⟨C, _, hC, hcert⟩ := ih (Nat.le_of_succ_le hk)
      have hk1 : ((k:ℝ) + 1) ≤ K := by exact_mod_cast hk
      have hkg : (k:ℝ) * (R / K) < R := by
        have h1 : ((k:ℝ) + 1) * (R / K) ≤ K * (R / K) :=
          mul_le_mul_of_nonneg_right hk1 hg0.le
        linarith
      have hkg0 : 0 ≤ (k:ℝ) * (R / K) := by positivity
      have hX := h.cthickening hYc hne (hout (R + k * (R / K)) (by linarith)) hkg0 hkg le_rfl
      obtain ⟨C', hne', hC', hcert'⟩ := exists_reference_pass hd hX isClosed_cthickening
        hY.cthickening hmicro hmicroMax hg0.le hgη
      rw [cthickening_cthickening hg0.le hkg0] at hC'
      have he : R / K + k * (R / K) = ((k + 1 : ℕ) : ℝ) * (R / K) := by
        push_cast
        ring
      rw [he] at hC'
      refine ⟨C ++ C', fun _ hnil => hne' (List.append_eq_nil_iff.mp hnil).2,
        hC.append hC', ?_⟩
      intro L hL i
      rcases List.mem_append.mp hL with hL | hL
      · exact hcert L hL i
      · obtain ⟨cfg, hcfg, hgate, c, hc, hsupp⟩ := hcert' L hL i
        refine ⟨cfg, hcfg, hgate, c, hsupp, ?_, ?_⟩
        · intro w hw
          rw [mem_thickening_iff_infDist_lt hne]
          have h1 := infDist_le_of_mem_cthickening hkg0
            (isClosed_cthickening.frontier_subset hc)
          have h2 := infDist_le_infDist_add_dist (s := Y) (x := w) (y := c)
          have h3 : dist w c < R := hw
          linarith
        · intro hint
          exact hc.2 (interior_mono (self_subset_cthickening Y) hint)
  obtain ⟨C, hne', hC, hcert⟩ := key K le_rfl
  rw [hKg] at hC
  exact ⟨C, hne' hK, hC, hcert⟩

/-- The tube of `Y` at radius `r`: the points of `B_{2r}(Y)` at depth less
than `r` in `Y`. It is the union of the shells `B`, `C`, `D` without the
spins at depth exactly `r`. -/
def collarTube (Y : Set (Ambient d)) (r : ℝ) : Set (Ambient d) :=
  thickening (2*r) Y \ {x | r ≤ infDist x Yᶜ}

theorem collarTube_isBounded (hY : Bornology.IsBounded Y) (r : ℝ) :
    Bornology.IsBounded (collarTube Y r) :=
  hY.thickening.subset sdiff_subset

/-- A reference ball inside `B_{2r}(Y)` whose center is not interior to `Y`
lies in the tube. -/
theorem ball_subset_collarTube {r : ℝ} {c : Ambient d}
    (hball : ball c r ⊆ thickening (2*r) Y) (hc : c ∉ interior Y) :
    ball c r ⊆ collarTube Y r := by
  intro w hw
  refine ⟨hball hw, ?_⟩
  have hcl : c ∈ closure Yᶜ := by
    rw [closure_compl]
    exact hc
  have hle : infDist w Yᶜ ≤ dist w c := by
    rw [← infDist_closure]
    exact infDist_le_dist_of_mem hcl
  intro hge
  have hge' : r ≤ infDist w Yᶜ := hge
  have hlt : dist w c < r := hw
  linarith

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate

universe u' v'

variable {E : Type u'} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u',v'} E} {U V : Set E} {dataR r : ℝ}
variable (data : BallDataOn H U dataR) (hrR : r ≤ dataR)
variable (hV : Bornology.IsBounded V) (Γ : Set (Geometry.MicroRecipe.Configuration E))

open FiniteSystem Geometry Geometry.MicroRecipe GeometricCircuitRecovery in
/-- **The recovery channel of a certified circuit, with a spectator.** One
channel on the spins of `Y₀` in the window reproduces the marginal on the
spins of `Z` in the window, for every joint state with a spectator whose
window marginal is `r`-consistent. -/
theorem exists_recovery_channel (hD : Admission.IsReferenceExtendible data Γ)
    {C : Geometry.Circuit E} {Y₀ Z : Set E} (hC : C.Transforms Y₀ Z)
    (hp : ∀ L ∈ C, ∀ i : Fin L.count,
      ∃ q : WindowGate U dataR r V Γ, L.gate i = q.configuration.toGate) :
    ∃ Φ : QChannel (Basis H.siteBasis (sites (H := H) hV Y₀))
        (Basis H.siteBasis (sites (H := H) hV Z)),
      ∀ (A : Type) [Fintype A] [DecidableEq A] (ρ : QState (A × H.RegionBasis V hV)),
        data.IsConsistentOn V hV r hrR ((QChannel.traceLeft A _).mapState ρ) →
        (Φ.ancilla A).mapState
            (((restriction (H := H.siteBasis) (sites_subset (H := H) hV Y₀)).ancilla A).mapState
              ρ) =
          ((restriction (H := H.siteBasis) (sites_subset (H := H) hV Z)).ancilla A).mapState
            ρ := by
  obtain ⟨c⟩ := exists_layerCircuit data hrR hV Γ hC hp
  obtain ⟨Φ, hΦ⟩ := c.exists_channel
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hD)
  exact ⟨Φ, fun A _ _ ρ hρ => hΦ A ρ (gateConstraints data hrR hV Γ hρ)⟩

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical

open Geometry Geometry.TameGrowth Geometry.MicroRecipe Geometry.TameParameterSpace
open FiniteSystem GeometricCircuitRecovery
open EmbeddedReferenceGraph EmbeddedReferenceTent EmbeddedReferenceGate
open EmbeddedIsotopyUniqueness (boundaryMap_eq thickening_subset_completed_image
  range_isBounded)

universe u v w

section Region

variable {d : ℕ} [NeZero d] {Y : Set (Ambient d)} {ν : Ambient d → Ambient d}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {dataR r micro : ℝ}

/-- **Recovery from the erased outer collar** (manuscript Proposition
`prop:collar-recovery`, for `N = ∂Y`), at the reference radius. `Y` is a
closed bounded region with two-sided tangent balls of radius `r` and outer
tangent balls at every radius below `2r`. The data are extendible for a
family containing the fixed standard family at `(micro, r)`, and reference
balls inside the tube are available. Then one channel maps the marginal on
the spins of `Y` in the tube to the marginal on the spins of the closed
`r`-neighbourhood in the tube, for every joint state with an arbitrary
spectator whose tube marginal is `r`-consistent on the tube. -/
theorem exists_collar_recovery (hd : 2 ≤ d) (h : TwoSidedBalls Y ν r)
    (hYc : IsClosed Y) (hY : Bornology.IsBounded Y) (hne : Y.Nonempty)
    (hout : ∀ S, S < 2*r → ∀ q ∈ frontier Y, Disjoint (ball (q + S • ν q) S) Y)
    (data : BallDataOn H U dataR) (hrR : r ≤ dataR) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    {Γ : Set (Configuration (Ambient d))}
    (hΓ : standardScheduledConfigurations d micro r ⊆ Γ)
    (hD : Admission.IsReferenceExtendible data Γ)
    (hadm : ∀ c, ball c r ⊆ collarTube Y r → ball c dataR ⊆ U) :
    ∃ Φ : QChannel
        (Basis H.siteBasis (sites (H := H) (collarTube_isBounded hY r) Y))
        (Basis H.siteBasis (sites (H := H) (collarTube_isBounded hY r) (cthickening r Y))),
      ∀ (A : Type) [Fintype A] [DecidableEq A]
        (ρ : QState (A × H.RegionBasis (collarTube Y r) (collarTube_isBounded hY r))),
        data.IsConsistentOn (collarTube Y r) (collarTube_isBounded hY r) r hrR
          ((QChannel.traceLeft A _).mapState ρ) →
        (Φ.ancilla A).mapState
            (((restriction (H := H.siteBasis)
              (sites_subset (H := H) (collarTube_isBounded hY r) Y)).ancilla A).mapState ρ) =
          ((restriction (H := H.siteBasis)
            (sites_subset (H := H) (collarTube_isBounded hY r)
              (cthickening r Y))).ancilla A).mapState ρ := by
  obtain ⟨C, _, hC, hcert⟩ := exists_collar_circuit hd h hYc hY hne hout hmicro
    (by rwa [scheduleMicro_macroNetScale_eq])
  apply exists_recovery_channel data hrR (collarTube_isBounded hY r) Γ hD hC
  intro L hL i
  obtain ⟨cfg, hcfg, hgate, c, hsupp, hball, hc⟩ := hcert L hL i
  exact ⟨⟨cfg, c, hΓ hcfg, hsupp, ball_subset_collarTube hball hc,
    hadm c (ball_subset_collarTube hball hc)⟩, hgate⟩

end Region

section Embedded

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- **Outer tangent balls up to the collar width.** If the extended immersion
is injective on the open outer collar of width `w`, the open ball of radius
`s < w` tangent from outside at a boundary point does not meet the region. -/
theorem outer_ball_disjoint_of_lt (p : Point b R) {a w : ℝ} (hwa : w ≤ a)
    (hemb : InjOn (p.completedMap a) (WorkingCollar.witnessRegion b a w))
    (n : N) {s : ℝ} (hs0 : 0 < s) (hsw : s < w) :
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

variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {dataR r micro : ℝ}

/-- **Recovery from the erased outer collar of an embedded tame region**
(manuscript Proposition `prop:collar-recovery`). `p` is an embedded region
tame at the reference radius `r` whose open outer `2r`-collar is embedded,
and `Y = p.f(M)`. The conclusion is that of `exists_collar_recovery`. -/
theorem exists_collar_recovery_of_embedded [Nonempty M] (hd : 2 ≤ d) (p : Point b r)
    (hinj : Function.Injective p.f.map)
    (hemb : InjOn (p.completedMap (2*r)) (WorkingCollar.witnessRegion b (2*r) (2*r)))
    (data : BallDataOn H U dataR) (hrR : r ≤ dataR) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    {Γ : Set (Configuration (Ambient d))}
    (hΓ : standardScheduledConfigurations d micro r ⊆ Γ)
    (hD : Admission.IsReferenceExtendible data Γ)
    (hadm : ∀ c, ball c r ⊆ collarTube (range p.f.map) r → ball c dataR ⊆ U) :
    ∃ Φ : QChannel
        (Basis H.siteBasis (sites (H := H)
          (collarTube_isBounded (range_isBounded p) r) (range p.f.map)))
        (Basis H.siteBasis (sites (H := H)
          (collarTube_isBounded (range_isBounded p) r) (cthickening r (range p.f.map)))),
      ∀ (A : Type) [Fintype A] [DecidableEq A]
        (ρ : QState (A × H.RegionBasis (collarTube (range p.f.map) r)
          (collarTube_isBounded (range_isBounded p) r))),
        data.IsConsistentOn (collarTube (range p.f.map) r)
          (collarTube_isBounded (range_isBounded p) r) r hrR
          ((QChannel.traceLeft A _).mapState ρ) →
        (Φ.ancilla A).mapState
            (((restriction (H := H.siteBasis)
              (sites_subset (H := H) (collarTube_isBounded (range_isBounded p) r)
                (range p.f.map))).ancilla A).mapState ρ) =
          ((restriction (H := H.siteBasis)
            (sites_subset (H := H) (collarTube_isBounded (range_isBounded p) r)
              (cthickening r (range p.f.map)))).ancilla A).mapState ρ := by
  have hr := p.positive
  have h := twoSidedBalls p hinj (by linarith : r < 2*r) le_rfl hemb
  have hfr := SectionNine.BridgeSpine.embedded_boundary_frontier p hinj
  apply exists_collar_recovery hd h (isCompact_range p.f.map.contMDiff.continuous).isClosed
    (range_isBounded p) (range_nonempty _) ?_ data hrR hmicro hmicroMax hΓ hD hadm
  intro S hS q hq
  rcases le_or_gt S 0 with hS0 | hS0
  · rw [ball_eq_empty.mpr hS0]
    exact empty_disjoint _
  · rw [← hfr] at hq
    obtain ⟨n, rfl⟩ := hq
    rw [normalField_boundaryMap p hinj]
    exact outer_ball_disjoint_of_lt p le_rfl hemb n hS0 hS

end Embedded

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.stage_const_eq_cthickening,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.exists_reference_pass,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.exists_collar_circuit,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGate.exists_recovery_channel,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.exists_collar_recovery,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.outer_ball_disjoint_of_lt,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.exists_collar_recovery_of_embedded] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

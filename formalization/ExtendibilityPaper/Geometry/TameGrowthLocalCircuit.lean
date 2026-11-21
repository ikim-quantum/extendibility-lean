import ExtendibilityPaper.Geometry.TameGrowthLocalCircuitPrefix

/-!
# Truncated (local) constant-depth growth circuit

Manuscript reference: Theorem `thm:geom_circuit_local` and its proof, which
modifies the proof of Theorem `thm:geom_circuit` (Lemmas `lem:gcirc1`,
`lem:gcirc2`): the partition of unity `v_y = q_y / q` is normalized over the
*whole* net `S`, but gates are built only for the sub-net `S'` lying over the
truncation, so that `w_n = (c r_1 + 4 n r_0) chi - 4 n r_0` with
`chi = sum_{y in S'} v_y in [0,1]`; `chi = 1` over `N~` gives inclusion (1),
and `w_n < 0` forces `chi < 1/4`, hence a point outside `N~`, giving (2).

Lean realization.  The compact source boundary `N` carries the global
curvature bound `R` of `CurvatureBound` (the same hypothesis as
`CurvatureBound.exists_standard_macro_circuit`), and `N~ : Set N` is an arbitrary
truncation.  Selected centers (those whose coordinate disk meets the
`4a`-neighbourhood of `N~`, `a = macroNetScale r₁ = r₁/12`) receive the original
colors `0, .., p-1`; all other centers receive the colors `p, .., 2p-1`; the existing
colored pass over `2p` colors (all source machinery reused verbatim) is then
stopped after `p` layers (`GateFamily.coloredPrefix`).  Because the stopped pass keeps the
normalization of the full net, the output height is
`(growth + 8 p micro) * chi - 4 p micro`.

* `LocalGrowthStatement`: the precise target (mirrors the macro theorem).
* `exists_local_growth_circuit_of_partition`: any colored coordinate partition.
* `CurvatureBound.exists_local_growth_circuit`: compactness supplies the partition.

The paper's hypothesis `dist_N (N~, ∂N) > 3 r_1` has no counterpart here: the
Lean boundary `N` is closed and carries the curvature bound everywhere.
-/

noncomputable section

open Set Metric Topology Finset
open scoped Manifold ContDiff ENNReal NNReal

namespace ExtendibilityPaper.Geometry.TameGrowth

/-- Colors of the truncated pass: selected centers keep their color `< p`,
unselected centers are moved to the unused colors `p .. 2p-1`. -/
def localColor {I : Type*} {p : ℕ} (sel : I → Prop) [DecidablePred sel]
    (color : I → Fin p) (i : I) : Fin (2*p) :=
  if sel i then ⟨(color i).val, by have := (color i).isLt; omega⟩
  else ⟨p + (color i).val, by have := (color i).isLt; omega⟩

theorem localColor_val_lt_iff {I : Type*} {p : ℕ} (sel : I → Prop) [DecidablePred sel]
    (color : I → Fin p) (i : I) : (localColor sel color i).val < p ↔ sel i := by
  by_cases h : sel i
  · simp only [localColor, h, ite_true, iff_true]
    exact (color i).isLt
  · simp only [localColor, h, ite_false, iff_false, not_lt]
    omega

theorem localColor_eq {I : Type*} {p : ℕ} (sel : I → Prop) [DecidablePred sel]
    (color : I → Fin p) {i j : I} (h : localColor sel color i = localColor sel color j) :
    color i = color j := by
  have hv := congrArg Fin.val h
  apply Fin.ext
  by_cases hi : sel i <;> by_cases hj : sel j <;> simp only [localColor, hi, hj, ite_true, ite_false] at hv
  · exact hv
  · have := (color i).isLt; omega
  · have := (color j).isLt; omega
  · omega

end ExtendibilityPaper.Geometry.TameGrowth

namespace ExtendibilityPaper.Geometry.ImmersedRegion

open TameGrowth MicroRecipe

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
variable {I : Type*} [Fintype I]

theorem boundaryEDist_comm' (f : ImmersedRegion d M N) (x y : N) :
    f.boundaryEDist x y = f.boundaryEDist y x := by
  let _ := f.boundaryEMetricSpace
  exact edist_comm x y

theorem boundaryEDist_triangle' (f : ImmersedRegion d M N) (x y z : N) :
    f.boundaryEDist x z ≤ f.boundaryEDist x y + f.boundaryEDist y z := by
  let _ := f.boundaryEMetricSpace
  exact edist_triangle x y z

/-- The advance `c r₁` of the truncated pass, with `c` depending only on the
dimension through the number `p` of colors (the pass uses `2p` colors). -/
def localGrowth (p : ℕ) (r₁ : ℝ) : ℝ := scheduleGrowth (2*p) (macroNetScale r₁)

/-- The precise target.  There is a depth-`p` circuit from the signed height
`start` whose output region `Y` satisfies the add inclusion (1) (the whole
`N~`-slab up to `start + g` is present; nothing is present above
`start + 7g/6`; growth happens only within `r₁` of `N~`), the remove
inclusion (2) (anything lost lies over `N \ N~` and within `g/6` below `start`),
and every gate is a literal standard configuration with an admitted
radius-`r₁` reference ball, supported in the `r₁`-neighbourhood of `N~`. -/
def LocalGrowthStatement (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (R : ℝ) (hR : 0 < R) (p : ℕ) (r₁ micro start : ℝ) (Nt : Set N) : Prop :=
  ∃ (C : Circuit (N × ℝ)) (Y : Set (N × ℝ)),
    C.length = p ∧
    C.Transforms {z | z.2 ≤ start} Y ∧
    {z : N × ℝ | z.1 ∈ Nt ∧ z.2 ≤ start + localGrowth p r₁} ⊆ Y ∧
    Y ⊆ {z | z.2 ≤ start + 7/6 * localGrowth p r₁} ∧
    Y \ {z | z.2 ≤ start} ⊆ {x | ∃ y ∈ Nt, f.boundaryEDist y x < ENNReal.ofReal r₁} ×ˢ Set.univ ∧
    {z : N × ℝ | z.2 ≤ start} \ Y ⊆ {z | z.1 ∉ Nt ∧ start - localGrowth p r₁ / 6 < z.2} ∧
    (∀ L ∈ C, ∀ j, f.StandardBallRealization normal micro r₁ (L.gate j)) ∧
    (∀ L ∈ C, ∀ j, (L.gate j).support ⊆
      {x | ∃ y ∈ Nt, f.boundaryEDist y x < ENNReal.ofReal r₁} ×ˢ
        Icc (start - 2 * localGrowth p r₁) (start + 2 * localGrowth p r₁)) ∧
    (letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound (16 * macroNetScale r₁))



/-- Any colored coordinate partition of the source boundary yields the
truncated circuit.  The `p` colors, the unit overlap bound `p`, the `4a`
neighbourhood selection and the late-color relabelling are all internal. -/
theorem exists_local_growth_circuit_of_partition
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    {p : ℕ} (color : I → Fin p) (hp : 1 ≤ p) {r₁ micro start : ℝ}
    (hr : 0 < r₁) (hscale : 256*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro (2*p) (macroNetScale r₁)) (hstart : |start| ≤ 3*r₁)
    (htotal : ∀ x, macroNetScale r₁ ≤
      weightTotal (coordinateTentFamily center graph (2*macroNetScale r₁)) x)
    (hoverlap : ∀ x,
      (activeWeights (coordinateTentFamily center graph (2*macroNetScale r₁)) x).card ≤ p)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*macroNetScale r₁ ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    (Nt : Set N) :
    f.LocalGrowthStatement normal R hR p r₁ micro start Nt := by
  classical
  have hm : 1 ≤ 2*p := by omega
  have hscale' : 128*r₁ ≤ R := by linarith
  obtain ⟨ha, hg, hmicros, hsize, hslope, hdepth, hgap⟩ :=
    macro_signed_recipe_budgets hm hr hscale hmicro.le hmicroMax hstart
  obtain ⟨_, hmicroa, _, h12, _, hsumSmall, _, _⟩ :=
    macro_schedule_budgets hm hr hscale' hmicro.le hmicroMax
  obtain ⟨_, hnet, haR, h6⟩ := macroNetScale_budgets hr hscale'
  have hsmall : 2*macroNetScale r₁ < R/8 := by linarith
  have hr12 : 12*macroNetScale r₁ = r₁ := by unfold macroNetScale; ring
  -- selected centers and their relabelled colors
  let sel : I → Prop := fun i ↦
    ∃ z ∈ Nt, f.boundaryEDist z (center i) < ENNReal.ofReal (4*macroNetScale r₁)
  let color2 : I → Fin (2*p) := localColor sel color
  have hsep2 : ∀ i j, i ≠ j → color2 i = color2 j →
      16*macroNetScale r₁ ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j) :=
    fun i j hij h ↦ hsep i j hij (localColor_eq sel color h)
  have hov2 : ∀ x,
      (activeWeights (coordinateTentFamily center graph (2*macroNetScale r₁)) x).card ≤ 2*p :=
    fun x ↦ (hoverlap x).trans (by omega)
  obtain ⟨C, hlen, hrun, hgate⟩ := exists_shifted_source_coordinate_prefix_circuit hc hR center
    graph color2 ha hg.le hmicro hsmall hmicroa hsize hslope hdepth haR htotal hov2 hsep2
    (k := p) (by omega)
  let q := coordinateTentFamily center graph (2*macroNetScale r₁)
  have hq : ∀ i x, 0 ≤ q i x := coordinateFamily_nonneg center graph hsmall
  have hpos : ∀ x, 0 < weightTotal q x := fun x ↦ ha.trans_le (htotal x)
  let S : N → ℝ := fun x ↦ ∑ i ∈ univ.filter sel, normalizedWeight q i x
  have hSh : ∀ x, height (2*p) (scheduleGrowth (2*p) (macroNetScale r₁)) micro
      (normalizedLayerWeight q color2) p x =
      (scheduleGrowth (2*p) (macroNetScale r₁) + 4*(2*p : ℝ)*micro) * S x - 4*p*micro := by
    intro x
    have hS : ∑ j ∈ range p, normalizedLayerWeight q color2 j x = S x := by
      rw [sum_normalizedLayerWeight]
      exact Finset.sum_congr (Finset.filter_congr fun i _ ↦ localColor_val_lt_iff sel color i) (fun _ _ ↦ rfl)
    unfold height
    rw [hS]
    push_cast
    ring
  have hSbd : ∀ x, 0 ≤ S x ∧ S x ≤ 1 := by
    intro x
    have h := normalizedLayerCumulative_bounds q hq color2 p x (hpos x)
    have hS : ∑ j ∈ range p, normalizedLayerWeight q color2 j x = S x := by
      rw [sum_normalizedLayerWeight]
      exact Finset.sum_congr (Finset.filter_congr fun i _ ↦ localColor_val_lt_iff sel color i) (fun _ _ ↦ rfl)
    simpa only [normalizedLayerCumulative, hS] using h
  -- a nonzero normalized weight lies within `4a` of its center
  have hnear : ∀ i x, normalizedWeight q i x ≠ 0 →
      f.boundaryEDist (center i) x < ENNReal.ofReal (4*macroNetScale r₁) := by
    intro i x hx
    have hqx : q i x ≠ 0 := fun h ↦ hx (by simp [normalizedWeight, h])
    have h := (graph i).coordinateTent_support_subset_boundaryBall (s := 2*macroNetScale r₁)
      (by positivity) hsmall hqx
    have h2 : 2 * (2 * macroNetScale r₁) = 4 * macroNetScale r₁ := by ring
    simpa only [Set.mem_ofPred_eq, h2] using h
  -- over the truncation the selected weights are a full partition of unity
  have hone : ∀ x ∈ Nt, S x = 1 := by
    intro x hx
    have hsum : ∑ i, normalizedWeight q i x = 1 := sum_normalizedWeight q x (hpos x)
    rw [← hsum]
    apply Finset.sum_filter_of_ne
    intro i _ hne
    refine ⟨x, hx, ?_⟩
    rw [boundaryEDist_comm']
    exact hnear i x hne
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h12' : 24*(p : ℝ)*micro ≤ scheduleGrowth (2*p) (macroNetScale r₁) := by
    have h := h12
    push_cast at h
    linarith only [h]
  have hmicro1 : micro ≤ ((2*p : ℕ) : ℝ) * micro := by
    have : (1 : ℝ) ≤ ((2*p : ℕ) : ℝ) := by exact_mod_cast hm
    nlinarith only [this, hmicro]
  have h12c := h12
  have hnorm : ∀ x, (-(scheduleGrowth (2*p) (macroNetScale r₁) / 6) ≤
      (scheduleGrowth (2*p) (macroNetScale r₁) + 4*(2*p : ℝ)*micro) * S x - 4*p*micro) ∧
      ((scheduleGrowth (2*p) (macroNetScale r₁) + 4*(2*p : ℝ)*micro) * S x - 4*p*micro ≤
        7/6 * scheduleGrowth (2*p) (macroNetScale r₁)) := by
    intro x
    obtain ⟨h0, h1⟩ := hSbd x
    have hamp : 0 ≤ scheduleGrowth (2*p) (macroNetScale r₁) + 4*(2*p : ℝ)*micro := by positivity
    have hm1 := mul_nonneg hamp h0
    have hm2 := mul_le_mul_of_nonneg_left h1 hamp
    constructor <;> nlinarith only [hm1, hm2, h12', hmicro, hp']
  refine ⟨C, subgraph (fun x ↦ start + height (2*p) (scheduleGrowth (2*p) (macroNetScale r₁)) micro
    (normalizedLayerWeight q color2) p x), hlen, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) lower: the slab over the truncation is present
    rintro z ⟨hz, hzh⟩
    change z.2 ≤ start + _
    rw [hSh, hone z.1 hz]
    unfold localGrowth at hzh
    nlinarith only [hzh, hmicro, hp']
  · -- (1) upper
    rintro z hz
    change z.2 ≤ start + _ at hz
    rw [hSh] at hz
    show z.2 ≤ start + 7/6 * localGrowth p r₁
    unfold localGrowth
    linarith only [hz, (hnorm z.1).2]
  · -- (1') new points lie near the truncation
    rintro z ⟨hz, hzs⟩
    change z.2 ≤ start + _ at hz
    change ¬ z.2 ≤ start at hzs
    rw [hSh] at hz
    refine ⟨?_, Set.mem_univ _⟩
    have hSpos : 0 < S z.1 := by
      by_contra hle
      have hS0 : S z.1 ≤ 0 := not_lt.mp hle
      have hamp : 0 ≤ scheduleGrowth (2*p) (macroNetScale r₁) + 4*(2*p : ℝ)*micro := by positivity
      have := mul_nonpos_of_nonneg_of_nonpos hamp hS0
      nlinarith only [this, hz, hzs, hmicro, hp']
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hSpos)
    obtain ⟨y, hy, hyc⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨y, hy, ?_⟩
    have h1 := hnear i z.1 hne
    have h2 := (boundaryEDist_triangle' f y (center i) z.1).trans_lt
      (ENNReal.add_lt_add hyc h1)
    refine h2.trans_le ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hr12, ha]
  · -- (2) removed points
    rintro z ⟨hz, hzY⟩
    change z.2 ≤ start at hz
    change ¬ z.2 ≤ start + _ at hzY
    rw [hSh] at hzY
    refine ⟨fun hmem ↦ hzY ?_, ?_⟩
    · rw [hone z.1 hmem]
      nlinarith only [hz, hmicro, hp', hg]
    · unfold localGrowth
      linarith only [hzY, (hnorm z.1).1]
  · -- literal standard configurations with admitted balls
    intro L hL j
    obtain ⟨i, _, hi, _, _⟩ := hgate L hL j
    rw [hi]
    exact macro_shiftedGate_canonical_admissibility hc hR center graph color2 hm hr hscale hmicro
      hmicroMax hstart htotal hov2 hsep2 i
  · -- supports stay near the truncation, in a thin signed strip
    intro L hL j z hz
    obtain ⟨i, hi, hgi, _, hsupp⟩ := hgate L hL j
    have hsel : sel i := (localColor_val_lt_iff sel color i).mp hi
    obtain ⟨y, hy, hyc⟩ := hsel
    have hzs := hsupp hz
    have hheight := shiftedCoordinateSourceGate_support_height hc hR center graph color2 ha hg.le
      hmicro.le hsmall htotal i (hgi ▸ hz)
    refine ⟨⟨y, hy, ?_⟩, ?_⟩
    · have h2 := (boundaryEDist_triangle' f y (center i) z.1).trans_lt
        (ENNReal.add_lt_add hyc hzs.1)
      refine h2.trans_le ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith only [hr12, ha]
    · have habs := abs_le.mp hheight
      unfold localGrowth
      constructor <;> linarith only [habs.1, habs.2, hmicro1, h12c]
  · -- support diameter
    let _ : MetricSpace N := f.boundaryMetric R hR
    intro L hL j
    obtain ⟨i, _, hgi, _, hsupp⟩ := hgate L hL j
    intro x hx y hy
    refine source_support_pairwise_dist_le hR ha.le (start := start)
      (depth := scheduleGrowth (2*p) (macroNetScale r₁) + 4*((2*p : ℕ) : ℝ)*micro + 4*micro)
      (by linarith only [hsumSmall, ha]) hsupp ?_ x hx y hy
    intro z hz
    exact shiftedCoordinateSourceGate_support_height hc hR center graph color2 ha hg.le
      hmicro.le hsmall htotal i (hgi ▸ hz)

/-- Curvature and compactness alone give the truncated constant-depth growth
circuit for every truncation `Nt` (manuscript Theorem `thm:geom_circuit_local`,
for a closed tame source boundary).  The depth is the dimension-only packing
bound `p`, the advance is `localGrowth p r₁ = r₁ / (12288 * (2 * p))`, and the
microscopic radius ranges over `0 < micro ≤ r₁ / (294912 * (2 * p)^2)`. -/
theorem CurvatureBound.exists_local_growth_circuit [CompactSpace N]
    (hc : f.CurvatureBound normal R) (hR : 0 < R) {r₁ micro start : ℝ}
    (hr : 0 < r₁) (hscale : 256*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r₁ / (294912 * ((2 * packingBound d 32 : ℕ) : ℝ)^2))
    (hstart : |start| ≤ 3*r₁) (Nt : Set N) :
    f.LocalGrowthStatement normal R hR (packingBound d 32) r₁ micro start Nt := by
  have hm := one_le_packingBound_thirtyTwo d
  obtain ⟨ha, hnetScale, _, _⟩ := macroNetScale_budgets hr (by linarith : 128*r₁ ≤ R)
  have hmicroMax' : micro ≤ scheduleMicro (2 * packingBound d 32) (macroNetScale r₁) := by
    rwa [scheduleMicro_macroNetScale_eq]
  let _ : MetricSpace N := f.boundaryMetric R hR
  obtain ⟨centers, graph, color, _, _, hsep, _, _, htotal, hoverlap, _, _, _, _, _, _⟩ :=
    hc.exists_source_coordinate_partition hR ha hnetScale
  exact exists_local_growth_circuit_of_partition hc hR (fun i : centers ↦ (i : N)) graph color hm
    hr hscale hmicro hmicroMax' hstart htotal hoverlap hsep Nt

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameGrowth.localColor_val_lt_iff,
      ``ExtendibilityPaper.Geometry.TameGrowth.localColor_eq,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryEDist_comm',
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryEDist_triangle',
      ``ExtendibilityPaper.Geometry.ImmersedRegion.exists_local_growth_circuit_of_partition,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_local_growth_circuit] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

import ExtendibilityPaper.SectionNine.BridgeAbstractHandleChange
import ExtendibilityPaper.SectionNine.BridgeTransverseRoundingChangeUnion

/-! Change of corner chart at a rim, and what localization of a corner
smoothing gives.

A corner is cut out near a compact rim `K` by two functions `U` and `V`:
the body is the union of their nonpositive sets and both vanish on `K`. A
second pair `U'`, `V'` cuts out the same body near `K`. Only the union is
compared. The two faces need not be matched, their order may be exchanged,
and each new function may continue its face beyond the corner in its own
way.

At a rim point every direction which is outward for `U` and `V` is outward
for `U'` and `V'`, provided the differentials of `U'` and `V'` are nonzero
there. This is a one-sided test on rays through the point. When the whole
nonpositive sets of `U` and `U'` agree near the point, the differential of
`U'` is a positive multiple of that of `U`, by
`outward_of_tangent_subbody`.

For a continuous field which is outward for `U` and `V` on the compact rim
the field is therefore outward for `U'` and `V'` on a metric neighborhood
of the rim. Its radius depends on `U'` and `V'`. A monotone function of
`U'` and `V'` has positive derivative along the field at every point of
that neighborhood. For the standard smooth union at depth `σ`, the zeros at
which the union differs from both functions lie in the neighborhood once
`σ` is small.

Nothing is asserted about the field outside that neighborhood. For each
fixed monotone profile `exists_chart_failing_profile` gives a corner chart
of two flat faces, with the same nonpositive sets, in which a constant
field outward for both faces points into the smoothed body at one of its
boundary points. A smoothing of a size chosen before the chart is thus not
covered. The standard smooth unions at different depths are nested, by
`smoothUnion_antitone_depth`, and each is transverse to every direction
outward for `U'` and `V'` at the point, by `smoothUnion_outward`. Hence a
smoothing of larger depth is joined to one of small depth through bodies
transverse to a common outward field of the chart in which it is written,
wherever such a field exists. The comparison of the bodies along that
family is not made here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart

section Germ
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem ray_tendsto (p w : X) :
    Tendsto (fun τ : ℝ => p+τ • w) (𝓝[>] (0:ℝ)) (𝓝 p) := by
  have h : Tendsto (fun τ : ℝ => p+τ • w) (𝓝 (0:ℝ)) (𝓝 (p+(0:ℝ) • w)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
  rw [zero_smul,add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Along a ray of positive derivative from a zero the function is
positive. -/
theorem ray_pos {p w : X} {φ : X → ℝ} {L : X →L[ℝ] ℝ} (dφ : HasFDerivAt φ L p) (zero : φ p=0)
    (pos : 0 < L w) : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < φ (p+τ • w) := by
  have h := ray_leaves_body (Ω:={q | φ q ≤ 0}) dφ zero (Eventually.of_forall fun q => Iff.rfl) pos
  filter_upwards [h] with τ hτ
  exact not_le.mp hτ

/-- Along a ray of negative derivative from a zero the function is
negative. -/
theorem ray_neg {p w : X} {φ : X → ℝ} {L : X →L[ℝ] ℝ} (dφ : HasFDerivAt φ L p) (zero : φ p=0)
    (neg : L w < 0) : ∀ᶠ τ in 𝓝[>] (0:ℝ), φ (p+τ • w) < 0 := by
  have dn : HasFDerivAt (fun q => -φ q) (-L) p := dφ.neg
  have h := ray_pos dn (by rw [zero,neg_zero])
    (show 0 < (-L) w by rw [neg_apply]; linarith)
  filter_upwards [h] with τ hτ
  linarith

/-- Two functions with the same nonpositive set near a common zero. A
direction which is outward for the first is outward for the second, when
the differential of the second is nonzero. -/
theorem outward_of_same_sublevel {p : X} {U U' : X → ℝ} {A A' : X →L[ℝ] ℝ}
    (dU : HasFDerivAt U A p) (dU' : HasFDerivAt U' A' p) (zU : U p=0) (zU' : U' p=0)
    (same : ∀ᶠ q in 𝓝 p, (U q ≤ 0 ↔ U' q ≤ 0)) (regular : A' ≠ 0) {v : X} (hv : 0 < A v) :
    0 < A' v := by
  refine outward_of_tangent_subbody (Ω:={q | U' q ≤ 0}) dU' zU'
    (Eventually.of_forall fun q => Iff.rfl) ?_ regular hv
  intro w hw
  refine ((ray_neg dU zU hw).and ((ray_tendsto p w).eventually same)).frequently.mono ?_
  rintro τ ⟨neg,iff⟩
  exact iff.mp neg.le

/-- Two regular functions with the same nonpositive set near a common zero
have positively proportional differentials there. -/
theorem exists_pos_smul_of_same_sublevel {p : X} {U U' : X → ℝ} {A A' : X →L[ℝ] ℝ}
    (dU : HasFDerivAt U A p) (dU' : HasFDerivAt U' A' p) (zU : U p=0) (zU' : U' p=0)
    (same : ∀ᶠ q in 𝓝 p, (U q ≤ 0 ↔ U' q ≤ 0)) (regA : A ≠ 0) (regA' : A' ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ A'=c • A := by
  have out : ∀ v, 0 < A v → 0 < A' v := fun v hv =>
    outward_of_same_sublevel dU dU' zU zU' same regA' hv
  obtain ⟨v₀,hv₀⟩ : ∃ v₀, 0 < A v₀ := by
    by_contra none
    apply regA
    ext x
    have h1 := not_lt.mp (not_exists.mp none x)
    have h2 := not_lt.mp (not_exists.mp none (-x))
    rw [map_neg] at h2
    rw [zero_apply]
    linarith
  have ker : ∀ z, A z=0 → A' z=0 := by
    intro z hz
    by_contra ne
    have h := out (v₀+(-(A' v₀/A' z)) • z) (by
      rw [map_add,map_smul,hz,smul_zero,add_zero]
      exact hv₀)
    rw [map_add,map_smul,smul_eq_mul,neg_mul,div_mul_cancel₀ _ ne,add_neg_cancel] at h
    exact lt_irrefl _ h
  refine ⟨A' v₀/A v₀,div_pos (out v₀ hv₀) hv₀,?_⟩
  ext w
  have h := ker (w-(A w/A v₀) • v₀) (by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv₀.ne',sub_self])
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
  rw [smul_apply,smul_eq_mul,h]
  field_simp

omit [NormedSpace ℝ X] in
/-- The union of the nonpositive sets from one-sided data. The first
functions have the same nonpositive set, and the second are compared only
on the side of the corner where the first are nonnegative. -/
theorem union_germ_of_quadrant {p : X} {U V U' V' : X → ℝ}
    (first : ∀ᶠ q in 𝓝 p, (U q ≤ 0 ↔ U' q ≤ 0))
    (second : ∀ᶠ q in 𝓝 p, ((0 ≤ U q ∧ V q ≤ 0) ↔ (0 ≤ U' q ∧ V' q ≤ 0))) :
    ∀ᶠ q in 𝓝 p, ((U q ≤ 0 ∨ V q ≤ 0) ↔ (U' q ≤ 0 ∨ V' q ≤ 0)) := by
  filter_upwards [first,second] with q f s
  constructor
  · rintro (h|h)
    · exact Or.inl (f.mp h)
    · by_cases sign : U q ≤ 0
      · exact Or.inl (f.mp sign)
      · exact Or.inr (s.mp ⟨(not_le.mp sign).le,h⟩).2
  · rintro (h|h)
    · exact Or.inl (f.mpr h)
    · by_cases sign : U' q ≤ 0
      · exact Or.inl (f.mpr sign)
      · exact Or.inr (s.mpr ⟨(not_le.mp sign).le,h⟩).2

/-- The one-sided test at a corner point. Near a common zero `p` of the
four functions the union of the nonpositive sets of `U` and `V` is the
union of those of `U'` and `V'`. Then every direction which is outward for
`U` and `V` is outward for `U'` and `V'`, when the differentials of `U'`
and `V'` at `p` are nonzero. No matching of the faces is assumed. -/
theorem outward_of_corner_germ {p : X} {U V U' V' : X → ℝ} {A B A' B' : X →L[ℝ] ℝ}
    (dU : HasFDerivAt U A p) (dV : HasFDerivAt V B p) (dU' : HasFDerivAt U' A' p)
    (dV' : HasFDerivAt V' B' p) (zU : U p=0) (zV : V p=0) (zU' : U' p=0) (zV' : V' p=0)
    (same : ∀ᶠ q in 𝓝 p, ((U q ≤ 0 ∨ V q ≤ 0) ↔ (U' q ≤ 0 ∨ V' q ≤ 0)))
    (regA : A' ≠ 0) (regB : B' ≠ 0) {v : X} (hA : 0 < A v) (hB : 0 < B v) :
    0 < A' v ∧ 0 < B' v := by
  have closedCone : ∀ w, 0 < A w → 0 < B w → 0 ≤ A' w ∧ 0 ≤ B' w := by
    intro w wA wB
    have out := (ray_pos dU zU wA).and ((ray_pos dV zV wB).and
      ((ray_tendsto p w).eventually same))
    constructor
    · by_contra h
      obtain ⟨τ,⟨pU,pV,iff⟩,neg⟩ := (out.and (ray_neg dU' zU' (not_le.mp h))).exists
      rcases iff.mpr (Or.inl neg.le) with h|h <;> linarith
    · by_contra h
      obtain ⟨τ,⟨pU,pV,iff⟩,neg⟩ := (out.and (ray_neg dV' zV' (not_le.mp h))).exists
      rcases iff.mpr (Or.inr neg.le) with h|h <;> linarith
  have strict : ∀ L : X →L[ℝ] ℝ, L ≠ 0 → (∀ w, 0 < A w → 0 < B w → 0 ≤ L w) → 0 < L v := by
    intro L ne nonneg
    obtain ⟨u,hu⟩ : ∃ u, 0 < L u := by
      by_contra none
      apply ne
      ext x
      have h1 := not_lt.mp (not_exists.mp none x)
      have h2 := not_lt.mp (not_exists.mp none (-x))
      rw [map_neg] at h2
      rw [zero_apply]
      linarith
    have den : 0 < 2*(|A u|+|B u|+1) := by positivity
    set δ : ℝ := min (A v) (B v)/(2*(|A u|+|B u|+1)) with hδ
    have δpos : 0 < δ := div_pos (lt_min hA hB) den
    have key : δ*(|A u|+|B u|+1)=min (A v) (B v)/2 := by
      rw [hδ]
      field_simp
    have a1 := mul_le_mul_of_nonneg_left (le_abs_self (A u)) δpos.le
    have b1 := mul_le_mul_of_nonneg_left (le_abs_self (B u)) δpos.le
    have a2 := mul_nonneg δpos.le (abs_nonneg (A u))
    have b2 := mul_nonneg δpos.le (abs_nonneg (B u))
    have mA := min_le_left (A v) (B v)
    have mB := min_le_right (A v) (B v)
    have h := nonneg (v-δ • u)
      (by rw [map_sub,map_smul,smul_eq_mul]; nlinarith)
      (by rw [map_sub,map_smul,smul_eq_mul]; nlinarith)
    rw [map_sub,map_smul,smul_eq_mul] at h
    have := mul_pos δpos hu
    linarith
  exact ⟨strict A' regA fun w a b => (closedCone w a b).1,
    strict B' regB fun w a b => (closedCone w a b).2⟩

end Germ

section Window
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A field which is outward for two functions on a compact set is outward
for both on a metric neighborhood of the set. -/
theorem exists_thickening_outward {K O : Set X} (compact : IsCompact K) (openO : IsOpen O)
    (sub : K ⊆ O) {U' V' : X → ℝ} (sU : ContDiffOn ℝ 1 U' O) (sV : ContDiffOn ℝ 1 V' O)
    {ν : X → X} (cν : ContinuousOn ν O)
    (out : ∀ p∈K, 0 < fderiv ℝ U' p (ν p) ∧ 0 < fderiv ℝ V' p (ν p)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q∈thickening ρ K,
      q∈O ∧ 0 < fderiv ℝ U' q (ν q) ∧ 0 < fderiv ℝ V' q (ν q) := by
  have cU : ContinuousOn (fun q : X => fderiv ℝ U' q (ν q)) O :=
    (sU.continuousOn_fderiv_of_isOpen openO le_rfl).clm_apply cν
  have cV : ContinuousOn (fun q : X => fderiv ℝ V' q (ν q)) O :=
    (sV.continuousOn_fderiv_of_isOpen openO le_rfl).clm_apply cν
  let W : Set X := (O ∩ (fun q : X => fderiv ℝ U' q (ν q)) ⁻¹' Ioi 0) ∩
    (O ∩ (fun q : X => fderiv ℝ V' q (ν q)) ⁻¹' Ioi 0)
  have openW : IsOpen W :=
    (cU.isOpen_inter_preimage openO isOpen_Ioi).inter (cV.isOpen_inter_preimage openO isOpen_Ioi)
  have subW : K ⊆ W := fun p hp => ⟨⟨sub hp,(out p hp).1⟩,⟨sub hp,(out p hp).2⟩⟩
  obtain ⟨ρ,hρ,inside⟩ := compact.exists_thickening_subset_open openW subW
  exact ⟨ρ,hρ,fun q hq => ⟨(inside hq).1.1,(inside hq).1.2,(inside hq).2.2⟩⟩

/-- Change of corner chart at a compact rim. On an open set `O` containing
the rim `K` the unions of the nonpositive sets of the two pairs agree, all
four functions vanish on `K`, and `U'`, `V'` have nonzero differentials on
`K`. A continuous field which is outward for `U` and `V` on `K` is outward
for `U'` and `V'` on a metric neighborhood of `K`. The radius depends on
`U'` and `V'`. -/
theorem exists_chart_window {K O : Set X} (compact : IsCompact K) (openO : IsOpen O) (sub : K ⊆ O)
    {U V U' V' : X → ℝ} (sU : ContDiffOn ℝ 1 U O) (sV : ContDiffOn ℝ 1 V O)
    (sU' : ContDiffOn ℝ 1 U' O) (sV' : ContDiffOn ℝ 1 V' O)
    (rim : ∀ p∈K, U p=0 ∧ V p=0 ∧ U' p=0 ∧ V' p=0)
    (same : ∀ q∈O, ((U q ≤ 0 ∨ V q ≤ 0) ↔ (U' q ≤ 0 ∨ V' q ≤ 0)))
    (regular : ∀ p∈K, fderiv ℝ U' p ≠ 0 ∧ fderiv ℝ V' p ≠ 0)
    {ν : X → X} (cν : ContinuousOn ν O)
    (out : ∀ p∈K, 0 < fderiv ℝ U p (ν p) ∧ 0 < fderiv ℝ V p (ν p)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q∈thickening ρ K,
      q∈O ∧ 0 < fderiv ℝ U' q (ν q) ∧ 0 < fderiv ℝ V' q (ν q) := by
  apply exists_thickening_outward compact openO sub sU' sV' cν
  intro p hp
  have near := openO.mem_nhds (sub hp)
  have d (F : X → ℝ) (sF : ContDiffOn ℝ 1 F O) : HasFDerivAt F (fderiv ℝ F p) p :=
    ((sF.contDiffAt near).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨zU,zV,zU',zV'⟩ := rim p hp
  exact outward_of_corner_germ (d U sU) (d V sV) (d U' sU') (d V' sV') zU zV zU' zV'
    (eventually_of_mem near same) (regular p hp).1 (regular p hp).2 (out p hp).1 (out p hp).2

omit [NormedSpace ℝ X] in
/-- Small values of both functions on a compact set force a point into a
prescribed metric neighborhood of their common zero set. -/
theorem exists_level_window {K N : Set X} (compactN : IsCompact N) {U' V' : X → ℝ}
    (cU : ContinuousOn U' N) (cV : ContinuousOn V' N)
    (corner : ∀ q∈N, U' q=0 → V' q=0 → q∈K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ q∈N, |U' q| ≤ η → |V' q| ≤ η → q∈thickening ρ K := by
  have compactC : IsCompact (N \ thickening ρ K) := compactN.diff isOpen_thickening
  rcases (N \ thickening ρ K).eq_empty_or_nonempty with empty|ne
  · refine ⟨1,one_pos,fun q hq _ _ => ?_⟩
    by_contra off
    have mem : q∈N \ thickening ρ K := ⟨hq,off⟩
    rw [empty] at mem
    exact mem
  · have cg : ContinuousOn (fun q : X => max |U' q| |V' q|) (N \ thickening ρ K) :=
      continuous_max.comp_continuousOn
        (ContinuousOn.prodMk (cU.mono sdiff_subset).abs (cV.mono sdiff_subset).abs)
    obtain ⟨q₀,hq₀,least⟩ := compactC.exists_isMinOn ne cg
    have pos : 0 < max |U' q₀| |V' q₀| := by
      by_contra h
      have z : max |U' q₀| |V' q₀| ≤ 0 := not_lt.mp h
      have zu : U' q₀=0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans z) (abs_nonneg _))
      have zv : V' q₀=0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans z) (abs_nonneg _))
      exact hq₀.2 (self_subset_thickening hρ K (corner q₀ hq₀.1 zu zv))
    refine ⟨max |U' q₀| |V' q₀|/2,half_pos pos,fun q hq hu hv => ?_⟩
    by_contra off
    have low := isMinOn_iff.mp least q ⟨hq,off⟩
    have high : max |U' q| |V' q| ≤ max |U' q₀| |V' q₀|/2 := max_le hu hv
    change max |U' q₀| |V' q₀| ≤ max |U' q| |V' q| at low
    linarith

end Window

section Profile
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The derivative of a function of two functions. -/
theorem fderiv_profile_comp {ψ : ℝ × ℝ → ℝ} {U' V' : X → ℝ} {q : X} {A' B' : X →L[ℝ] ℝ}
    (dψ : DifferentiableAt ℝ ψ (U' q,V' q)) (dU' : HasFDerivAt U' A' q)
    (dV' : HasFDerivAt V' B' q) (v : X) :
    fderiv ℝ (fun y => ψ (U' y,V' y)) q v=
      A' v*fderiv ℝ ψ (U' q,V' q) (1,0)+B' v*fderiv ℝ ψ (U' q,V' q) (0,1) := by
  have pair : HasFDerivAt (fun y => (U' y,V' y)) (A'.prod B') q := dU'.prodMk dV'
  have comp := dψ.hasFDerivAt.comp q pair
  have split : ((A' v,B' v) : ℝ × ℝ)=A' v • ((1,0) : ℝ × ℝ)+B' v • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  change fderiv ℝ (ψ ∘ fun y => (U' y,V' y)) q v=_
  rw [comp.fderiv]
  change fderiv ℝ ψ (U' q,V' q) (A' v,B' v)=_
  rw [split,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

/-- A monotone function of two functions has positive derivative along
every direction which is outward for both. The partial derivatives of the
profile are nonnegative with positive sum. -/
theorem monotone_profile_outward {ψ : ℝ × ℝ → ℝ} {U' V' : X → ℝ} {q : X} {A' B' : X →L[ℝ] ℝ}
    (dψ : DifferentiableAt ℝ ψ (U' q,V' q)) (dU' : HasFDerivAt U' A' q)
    (dV' : HasFDerivAt V' B' q) (m1 : 0 ≤ fderiv ℝ ψ (U' q,V' q) (1,0))
    (m2 : 0 ≤ fderiv ℝ ψ (U' q,V' q) (0,1))
    (pos : 0 < fderiv ℝ ψ (U' q,V' q) (1,0)+fderiv ℝ ψ (U' q,V' q) (0,1))
    {v : X} (hA : 0 < A' v) (hB : 0 < B' v) : 0 < fderiv ℝ (fun y => ψ (U' y,V' y)) q v := by
  rw [fderiv_profile_comp dψ dU' dV']
  rcases m1.lt_or_eq with h|h
  · have := mul_pos hA h
    have := mul_nonneg hB.le m2
    linarith
  · rw [←h,zero_add] at pos
    rw [←h,mul_zero,zero_add]
    exact mul_pos hB pos

/-- The standard corner profile at depth `σ`: the smooth union of the two
coordinates. -/
def unionProfile (σ : ℝ) (w : ℝ × ℝ) : ℝ := smoothUnion σ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd w

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem unionProfile_comp (σ : ℝ) (U' V' : X → ℝ) (q : X) :
    unionProfile σ (U' q,V' q)=smoothUnion σ U' V' q := rfl

theorem contDiff_unionProfile (σ : ℝ) : ContDiff ℝ ∞ (unionProfile σ) :=
  contDiff_fst.sub (contDiff_const.mul
    (contDiff_ramp.comp (contDiff_const.mul (contDiff_fst.sub contDiff_snd))))

/-- The standard profile is monotone in both coordinates, with partial
derivatives of sum one. -/
theorem unionProfile_monotone {σ : ℝ} (hσ : σ ≠ 0) (w : ℝ × ℝ) :
    0 ≤ fderiv ℝ (unionProfile σ) w (1,0) ∧ 0 ≤ fderiv ℝ (unionProfile σ) w (0,1) ∧
      0 < fderiv ℝ (unionProfile σ) w (1,0)+fderiv ℝ (unionProfile σ) w (0,1) := by
  have d := hasFDerivAt_smoothUnion hσ (W:=(Prod.fst : ℝ × ℝ → ℝ)) (C:=Prod.snd) (q:=w)
    hasFDerivAt_fst hasFDerivAt_snd
  have lo : 0 ≤ unionWeight σ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd w := rampSlope_nonneg _
  have hi : unionWeight σ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd w ≤ 1 := rampSlope_le_one _
  have e1 : fderiv ℝ (unionProfile σ) w (1,0)=
      1-unionWeight σ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd w := by
    change fderiv ℝ (smoothUnion σ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd) w (1,0)=_
    rw [d.fderiv]
    simp
  have e2 : fderiv ℝ (unionProfile σ) w (0,1)=
      unionWeight σ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd w := by
    change fderiv ℝ (smoothUnion σ (Prod.fst : ℝ × ℝ → ℝ) Prod.snd) w (0,1)=_
    rw [d.fderiv]
    simp
  rw [e1,e2]
  exact ⟨by linarith,lo,by linarith⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- At a zero of the smooth union at depth `σ` where the two functions
differ by at most `σ`, both are at most `2 σ` in absolute value. Elsewhere
the smooth union is one of the two functions. -/
theorem smoothUnion_zero_small {σ : ℝ} (hσ : 0 < σ) {W C : X → ℝ} {q : X}
    (zero : smoothUnion σ W C q=0) (near : |W q-C q| ≤ σ) : |W q| ≤ 2*σ ∧ |C q| ≤ 2*σ := by
  have lo := smoothUnion_ge hσ W C q
  have hi := smoothUnion_le hσ W C q
  rw [zero] at lo hi
  obtain ⟨n1,n2⟩ := abs_le.mp near
  rcases min_le_iff.mp (show min (W q) (C q) ≤ σ by linarith) with h|h
  · exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- The ramp lies above the identity. -/
theorem ramp_ge_self (u : ℝ) : u ≤ ramp u := by
  have diff : Differentiable ℝ fun u : ℝ => ramp u-u := fun u =>
    ((hasDerivAt_ramp u).sub (hasDerivAt_id u)).differentiableAt
  have anti : Antitone fun u : ℝ => ramp u-u := by
    apply antitone_of_deriv_nonpos diff
    intro u
    have h : HasDerivAt (fun u : ℝ => ramp u-u) (rampSlope u-1) u :=
      (hasDerivAt_ramp u).sub (hasDerivAt_id u)
    rw [h.deriv]
    linarith [rampSlope_le_one u]
  rcases le_total u 1 with h|h
  · have := anti h
    change ramp 1-1 ≤ ramp u-u at this
    rw [ramp_of_one_le le_rfl] at this
    linarith
  · rw [ramp_of_one_le h]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The smooth union lies below both functions. -/
theorem smoothUnion_le_min {σ : ℝ} (hσ : 0 < σ) (W C : X → ℝ) (q : X) :
    smoothUnion σ W C q ≤ min (W q) (C q) := by
  refine le_min (smoothUnion_le hσ W C q) ?_
  have h := mul_le_mul_of_nonneg_left (ramp_ge_self (σ⁻¹*(W q-C q))) hσ.le
  rw [←mul_assoc,mul_inv_cancel₀ hσ.ne',one_mul] at h
  rw [smoothUnion]
  linarith

private theorem depth_term_mono (s : ℝ) : MonotoneOn (fun σ : ℝ => σ*ramp (σ⁻¹*s)) (Ioi 0) := by
  have d (σ : ℝ) (hσ : 0 < σ) : HasDerivAt (fun σ : ℝ => σ*ramp (σ⁻¹*s))
      (1*ramp (σ⁻¹*s)+σ*(rampSlope (σ⁻¹*s)*(-(σ^2)⁻¹*s))) σ := by
    have inner : HasDerivAt (fun σ : ℝ => σ⁻¹*s) (-(σ^2)⁻¹*s) σ :=
      (hasDerivAt_inv hσ.ne').mul_const s
    have outer : HasDerivAt (fun σ : ℝ => ramp (σ⁻¹*s)) (rampSlope (σ⁻¹*s)*(-(σ^2)⁻¹*s)) σ :=
      HasDerivAt.comp (h₂:=ramp) (h:=fun σ : ℝ => σ⁻¹*s) σ (hasDerivAt_ramp (σ⁻¹*s)) inner
    exact (hasDerivAt_id σ).mul outer
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun σ hσ => (d σ hσ).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun σ hσ => (d σ hσ).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro σ hσ
    have pos : (0:ℝ) < σ := hσ
    rw [(d σ pos).deriv]
    have simp1 : σ*(rampSlope (σ⁻¹*s)*(-(σ^2)⁻¹*s))= -(rampSlope (σ⁻¹*s)*(σ⁻¹*s)) := by
      field_simp
    rw [simp1,one_mul]
    have lo := rampSlope_nonneg (σ⁻¹*s)
    have hi := rampSlope_le_one (σ⁻¹*s)
    rcases le_total 0 (σ⁻¹*s) with h|h
    · nlinarith [ramp_ge_self (σ⁻¹*s)]
    · nlinarith [ramp_nonneg (σ⁻¹*s)]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The smooth unions are nested in the depth: a larger depth gives a
smaller function, hence a larger nonpositive set. -/
theorem smoothUnion_antitone_depth {σ σ' : ℝ} (hσ : 0 < σ) (le : σ ≤ σ') (W C : X → ℝ) (q : X) :
    smoothUnion σ' W C q ≤ smoothUnion σ W C q := by
  have h := depth_term_mono (W q-C q) (show σ∈Ioi (0:ℝ) from hσ)
    (show σ'∈Ioi (0:ℝ) from hσ.trans_le le) le
  change σ*ramp (σ⁻¹*(W q-C q)) ≤ σ'*ramp (σ'⁻¹*(W q-C q)) at h
  rw [smoothUnion,smoothUnion]
  linarith

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Smooth unions at two depths agree wherever the two functions differ by
at least the larger depth. There both are the smaller of the two
functions. -/
theorem smoothUnion_depth_agree {σ σ' : ℝ} (hσ : 0 < σ) (le : σ ≤ σ') {W C : X → ℝ} {q : X}
    (far : σ' ≤ |W q-C q|) : smoothUnion σ W C q=smoothUnion σ' W C q := by
  have hσ' : 0 < σ' := hσ.trans_le le
  rcases le_abs.mp far with h|h
  · rw [smoothUnion_of_ge hσ (le.trans h),smoothUnion_of_ge hσ' h]
  · rw [smoothUnion_of_le hσ (by linarith),smoothUnion_of_le hσ' (by linarith)]

end Profile

section Failure

/-- Localization cannot be dropped. Fix a profile `ψ` and one of its zeros
`(a,b)` with `0 < a`, `0 ≤ b`, at which the first partial derivative is
positive. The flat corner in the plane has the faces `x ≤ 0` and `y ≤ 0`,
and the constant field `(1,1)` is outward for both. There is a global
smooth chart `(U',V')` of the plane with the same two nonpositive sets
such that the field `(1,1)` has negative derivative on `ψ (U',V')` at a
zero of that function. The chart depends on the profile. -/
theorem exists_chart_failing_profile {ψ : ℝ × ℝ → ℝ} {a b : ℝ}
    (dψ : DifferentiableAt ℝ ψ (a,b)) (ha : 0 < a) (hb : 0 ≤ b) (zero : ψ (a,b)=0)
    (p1 : 0 < fderiv ℝ ψ (a,b) (1,0)) :
    ∃ (U' V' : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ U' ∧ ContDiff ℝ ∞ V' ∧
      ContDiff ℝ ∞ Ψ ∧ (∀ q, Ψ (U' q,V' q)=q) ∧ (∀ w, (U' (Ψ w),V' (Ψ w))=w) ∧
      (∀ q : ℝ × ℝ, (U' q ≤ 0 ↔ q.1 ≤ 0)) ∧ (∀ q : ℝ × ℝ, (V' q ≤ 0 ↔ q.2 ≤ 0)) ∧
      ∃ q : ℝ × ℝ, ψ (U' q,V' q)=0 ∧ fderiv ℝ (fun y => ψ (U' y,V' y)) q (1,1) < 0 := by
  set D₁ : ℝ := fderiv ℝ ψ (a,b) (1,0) with hD₁
  set D₂ : ℝ := fderiv ℝ ψ (a,b) (0,1) with hD₂
  set M : ℝ := (D₁+|D₂|+1)/(a*D₁) with hM
  have Mpos : 0 < M := div_pos (by positivity) (mul_pos ha p1)
  have Mkey : a*M*D₁=D₁+|D₂|+1 := by
    rw [hM]
    field_simp
  let U' : ℝ × ℝ → ℝ := fun q => q.1*Real.exp (-M*q.2)
  let V' : ℝ × ℝ → ℝ := fun q => q.2
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun w => (w.1*Real.exp (M*w.2),w.2)
  have sU : ContDiff ℝ ∞ U' :=
    contDiff_fst.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))
  have sΨ : ContDiff ℝ ∞ Ψ :=
    (contDiff_fst.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))).prodMk
      contDiff_snd
  have cancel (y : ℝ) : Real.exp (-M*y)*Real.exp (M*y)=1 := by
    rw [←Real.exp_add]
    simp
  have cancel' (y : ℝ) : Real.exp (M*y)*Real.exp (-M*y)=1 := by
    rw [mul_comm,cancel]
  refine ⟨U',V',Ψ,sU,contDiff_snd,sΨ,?_,?_,?_,fun q => Iff.rfl,?_⟩
  · rintro ⟨x,y⟩
    change (x*Real.exp (-M*y)*Real.exp (M*y),y)=(x,y)
    rw [mul_assoc,cancel,mul_one]
  · rintro ⟨u,v⟩
    change (u*Real.exp (M*v)*Real.exp (-M*v),v)=(u,v)
    rw [mul_assoc,cancel',mul_one]
  · rintro ⟨x,y⟩
    change x*Real.exp (-M*y) ≤ 0 ↔ x ≤ 0
    have e := Real.exp_pos (-M*y)
    constructor
    · intro h
      by_contra hx
      exact absurd h (not_le.mpr (mul_pos (not_le.mp hx) e))
    · exact fun h => mul_nonpos_of_nonpos_of_nonneg h e.le
  · have point : (U' (a*Real.exp (M*b),b),V' (a*Real.exp (M*b),b))=(a,b) := by
      change (a*Real.exp (M*b)*Real.exp (-M*b),b)=(a,b)
      rw [mul_assoc,cancel',mul_one]
    refine ⟨(a*Real.exp (M*b),b),by rw [point]; exact zero,?_⟩
    have dS : HasFDerivAt (fun q : ℝ × ℝ => -M*q.2) ((-M) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (a*Real.exp (M*b),b) := hasFDerivAt_snd.const_mul (-M)
    have dE : HasFDerivAt (fun q : ℝ × ℝ => Real.exp (-M*q.2))
        (Real.exp (-M*b) • ((-M) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (a*Real.exp (M*b),b) :=
      dS.exp
    have dU : HasFDerivAt U' ((a*Real.exp (M*b)) • (Real.exp (-M*b) •
        ((-M) • ContinuousLinearMap.snd ℝ ℝ ℝ))+Real.exp (-M*b) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (a*Real.exp (M*b),b) := hasFDerivAt_fst.mul dE
    have dV : HasFDerivAt V' (ContinuousLinearMap.snd ℝ ℝ ℝ) (a*Real.exp (M*b),b) :=
      hasFDerivAt_snd
    have dψ' : DifferentiableAt ℝ ψ (U' (a*Real.exp (M*b),b),V' (a*Real.exp (M*b),b)) := by
      rw [point]
      exact dψ
    rw [fderiv_profile_comp dψ' dU dV,point,←hD₁,←hD₂]
    have valU : ((a*Real.exp (M*b)) • (Real.exp (-M*b) •
        ((-M) • ContinuousLinearMap.snd ℝ ℝ ℝ))+Real.exp (-M*b) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((1,1) : ℝ × ℝ)=Real.exp (-M*b)-a*M := by
      simp only [add_apply,smul_apply,
        ContinuousLinearMap.coe_snd',ContinuousLinearMap.coe_fst',smul_eq_mul,mul_one]
      linear_combination (-(a*M))*cancel' b
    have valV : (ContinuousLinearMap.snd ℝ ℝ ℝ) ((1,1) : ℝ × ℝ)=1 := rfl
    rw [valU,valV]
    have small : Real.exp (-M*b) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have bound := mul_le_mul_of_nonneg_right small p1.le
    have abs := le_abs_self D₂
    nlinarith

end Failure

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.outward_of_same_sublevel,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.exists_pos_smul_of_same_sublevel,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.union_germ_of_quadrant,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.outward_of_corner_germ,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.exists_thickening_outward,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.exists_chart_window,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.exists_level_window,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.monotone_profile_outward,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.unionProfile_monotone,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.smoothUnion_zero_small,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.smoothUnion_le_min,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.smoothUnion_antitone_depth,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.smoothUnion_depth_agree,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.exists_chart_failing_profile] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimChart.exists_chart_window

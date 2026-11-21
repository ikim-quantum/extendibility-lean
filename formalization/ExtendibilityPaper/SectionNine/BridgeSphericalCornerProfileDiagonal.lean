import ExtendibilityPaper.SectionNine.BridgeSphericalCornerProfile
import ExtendibilityPaper.SectionNine.BridgeSphericalCornerChartRescaling

/-! Seam profiles in the spherical corner chart: the data of a diagonal
corner rounding, and the graph after the rim rescaling.

For a seam profile at band width `δ ≤ 1/2400` whose squared radius is even,
the body is the subgraph `h ≤ β s` of one smooth function on every unit
normal disk of both rims, the function is `|s|` off an interval of half
width at most `1/8` and bounded by `1/4` on it, and the body is the capped
handle off the unit disk bundle. The groove is an instance, with graph
between `s` and `|s|`.

The rim rescaling keeps the graph form: after shrinking the normal disks
by the factor `k` the body is the subgraph of `k * β (s / k)`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open _root_.ExtendibilityPaper.Geometry
namespace SphericalCorner
variable {n : ℕ} {δ : ℝ} {ρ : ℝ → ℝ}
local notation "X" => ℝ × Ambient (n+1)
local notation "D" => Ambient 2
local notation "Y" => sphere (0 : Ambient (n+1)) 1 ⊕ sphere (0 : Ambient (n+1)) 1

/-! ### The chart data in the form of the rim -/

theorem chart_zero_mem_rims (c : Y) : chart n (c,0) ∈ attachingRims (n+1) :=
  image_zero_section (n:=n) ▸ mem_image_of_mem _ ⟨mem_univ c,rfl⟩

theorem exists_chart_zero_eq {p : X} (hp : p ∈ attachingRims (n+1)) : ∃ c : Y, chart n (c,0) = p := by
  rw [← image_zero_section] at hp
  obtain ⟨⟨c,z⟩,⟨-,hz⟩,eq⟩ := hp
  obtain rfl : z = 0 := hz
  exact ⟨c,eq⟩

theorem chart_raw (c : Y) (z : D) (hz : ‖z‖ ≤ 2) :
    chart n (c,z) ∈ handleBody (n+1) ↔ z 0 ≤ 0 ∨ z 1 ≤ 0 :=
  chart_mem_handleBody c (by linarith)

/-! ### Support of a seam profile -/

/-- A seam profile at a small band width is the capped handle off the
explicit window at the rims. The two window bounds of the profile enter
here. -/
theorem profile_agree_off_window (Q : ConcreteHandle.SeamProfile δ ρ) (hδ : 0 < δ)
    (small : δ ≤ 1/2000) (p : X)
    (hp : ¬ (abs (|p.1| - 3) ≤ 1/1000 ∧ abs (‖p.2‖^2 - 1) ≤ 3/1000)) :
    p ∈ ConcreteHandle.profileBody (n+1) δ ρ ↔ p ∈ handleBody (n+1) := by
  obtain ⟨t,x⟩ := p
  refine Q.agree hδ (by linarith) ?_
  rintro ⟨ht,hx⟩
  apply hp
  refine ⟨ht.trans (by linarith),?_⟩
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  change abs (‖x‖^2 - 1) ≤ 3/1000
  rw [abs_le]
  constructor <;> nlinarith [norm_nonneg x]

/-- A seam profile at a small band width is the capped handle off the
unit disk bundle of the chart. -/
theorem profile_agree_off_unit (Q : ConcreteHandle.SeamProfile δ ρ) (hδ : 0 < δ)
    (small : δ ≤ 1/2000) (p : X) (hp : p ∉ chart n '' (univ ×ˢ closedBall (0 : D) 1)) :
    p ∈ ConcreteHandle.profileBody (n+1) δ ρ ↔ p ∈ handleBody (n+1) :=
  profile_agree_off_window Q hδ small p fun h => hp (window_subset_image_unit h.1 h.2)

/-- The body of a seam profile is closed. -/
theorem isClosed_profileBody (Q : ConcreteHandle.SeamProfile δ ρ) (hδ : 0 < δ) (small : δ ≤ 1/8) :
    IsClosed (ConcreteHandle.profileBody (n+1) δ ρ) := by
  obtain ⟨Z,eq⟩ := Q.disk (m:=n+1) hδ small
  rw [← eq]
  exact ((isCompact_closedBall _ _).image Z.continuous).isClosed

theorem abs_two_scale (s : ℝ) : |2 * scale * s| = 2 * scale * |s| := by
  rw [abs_mul,abs_of_pos (by linarith [scale_pos] : 0 < 2 * scale)]

/-! ### The data of a diagonal corner rounding -/

/-- A seam profile with even squared radius at band width `δ ≤ 1/2400`, in
the spherical corner chart. The body is the subgraph of one smooth
function on every unit normal disk of both rims. The function is `|s|` off
the interval of half width `δ / (2 * scale) ≤ 1/8` and is bounded by `1/4`
on it. The body is closed and is the capped handle off the unit disk
bundle. -/
theorem seam_profile_diagonal_data (Q : ConcreteHandle.SeamProfile δ ρ)
    (even : ∀ t, ρ (-t) = ρ t) (hδ : 0 < δ) (small : δ ≤ 1/2400) :
    ContDiff ℝ ∞ (bodyGraph δ ρ 1) ∧ δ / (2 * scale) ≤ 1/8 ∧
      (∀ s, δ / (2 * scale) ≤ |s| → bodyGraph δ ρ 1 s = |s|) ∧
      (∀ s, |s| ≤ δ / (2 * scale) → |bodyGraph δ ρ 1 s| ≤ 1/4) ∧
      IsClosed (ConcreteHandle.profileBody (n+1) δ ρ) ∧
      (∀ (c : Y) (z : D), ‖z‖ ≤ 1 →
        (chart n (c,z) ∈ ConcreteHandle.profileBody (n+1) δ ρ ↔
          (z 0 + z 1) / 2 ≤ bodyGraph δ ρ 1 ((z 0 - z 1) / 2))) ∧
      ∀ p, p ∉ chart n '' (univ ×ˢ closedBall (0 : D) 1) →
        (p ∈ ConcreteHandle.profileBody (n+1) δ ρ ↔ p ∈ handleBody (n+1)) := by
  have sc := scale_pos
  have one : |(1:ℝ)| = 1 := abs_one
  have s8 : δ ≤ 1/8 := by linarith
  refine ⟨contDiff_bodyGraph Q hδ s8 one,?_,?_,?_,isClosed_profileBody Q hδ s8,?_,
    profile_agree_off_unit Q hδ (by linarith)⟩
  · rw [div_le_iff₀ (by linarith)]
    unfold scale
    linarith
  · intro s far
    refine bodyGraph_eq_abs Q hδ s8 one ?_
    rw [abs_two_scale]
    rw [div_le_iff₀ (by linarith)] at far
    linarith
  · intro s near
    have near' : |2 * scale * s| ≤ δ := by
      rw [abs_two_scale]
      rw [le_div_iff₀ (by linarith)] at near
      linarith
    refine (abs_bodyGraph_le Q hδ s8 one near').trans ?_
    rw [div_le_iff₀ sc]
    unfold scale
    linarith
  · intro c z hz
    exact chart_mem_profileBody_even δ even c (by linarith)

/-- The graph of the groove is below the capped handle on the whole
line. -/
theorem bodyGraph_groove_le_abs (hδ : 0 < δ) (small : δ ≤ 1/8) (s : ℝ) :
    bodyGraph δ (ConcreteHandle.grooveSq δ) 1 s ≤ |s| := by
  by_cases band : |2 * scale * s| < 2 * δ
  · have ha : |2 * scale * s| ≤ 1/4 := by linarith
    rw [bodyGraph_grooveSq hδ abs_one ha]
    exact grooveGraph_le_abs hδ ha
  · simp only [bodyGraph,band,↓reduceIte,le_refl]

/-- The graph of the groove is above the cap on the whole line. -/
theorem le_bodyGraph_groove (hδ : 0 < δ) (small : δ ≤ 1/8) (s : ℝ) :
    s ≤ bodyGraph δ (ConcreteHandle.grooveSq δ) 1 s := by
  by_cases band : |2 * scale * s| < 2 * δ
  · have ha : |2 * scale * s| ≤ 1/4 := by linarith
    rw [bodyGraph_grooveSq hδ abs_one ha]
    exact le_grooveGraph hδ ha
  · simp only [bodyGraph,band,↓reduceIte,le_abs_self]

/-- The groove at band width `δ ≤ 1/2400` in the spherical corner chart:
the data of a diagonal corner rounding, with a graph between the cap and
the capped handle which has the closed form `grooveGraph` on the range of
the chart. -/
theorem groove_diagonal_data (hδ : 0 < δ) (small : δ ≤ 1/2400) :
    ContDiff ℝ ∞ (bodyGraph δ (ConcreteHandle.grooveSq δ) 1) ∧ δ / (2 * scale) ≤ 1/8 ∧
      (∀ s, δ / (2 * scale) ≤ |s| → bodyGraph δ (ConcreteHandle.grooveSq δ) 1 s = |s|) ∧
      (∀ s, |s| ≤ δ / (2 * scale) → |bodyGraph δ (ConcreteHandle.grooveSq δ) 1 s| ≤ 1/4) ∧
      (∀ s, s ≤ bodyGraph δ (ConcreteHandle.grooveSq δ) 1 s) ∧
      (∀ s, bodyGraph δ (ConcreteHandle.grooveSq δ) 1 s ≤ |s|) ∧
      (∀ s, |2 * scale * s| ≤ 1/4 →
        bodyGraph δ (ConcreteHandle.grooveSq δ) 1 s = grooveGraph δ s) ∧
      IsClosed (ConcreteHandle.profileBody (n+1) δ (ConcreteHandle.grooveSq δ)) ∧
      (∀ (c : Y) (z : D), ‖z‖ ≤ 1 →
        (chart n (c,z) ∈ ConcreteHandle.profileBody (n+1) δ (ConcreteHandle.grooveSq δ) ↔
          (z 0 + z 1) / 2 ≤ bodyGraph δ (ConcreteHandle.grooveSq δ) 1 ((z 0 - z 1) / 2))) ∧
      ∀ p, p ∉ chart n '' (univ ×ˢ closedBall (0 : D) 1) →
        (p ∈ ConcreteHandle.profileBody (n+1) δ (ConcreteHandle.grooveSq δ) ↔
          p ∈ handleBody (n+1)) := by
  have s8 : δ ≤ 1/8 := by linarith
  obtain ⟨sm,half,support,size,closed,rounded,agree⟩ :=
    seam_profile_diagonal_data (n:=n) (ConcreteHandle.grooveSq_profile hδ s8) (grooveSq_even δ)
      hδ small
  exact ⟨sm,half,support,size,le_bodyGraph_groove hδ s8,bodyGraph_groove_le_abs hδ s8,
    fun s ha => bodyGraph_grooveSq hδ abs_one ha,closed,rounded,agree⟩

/-! ### The graph after the rim rescaling -/

/-- The rim rescaling of a seam profile. The body is confined to any
neighborhood of the two rims by a diffeomorphism which preserves the
capped handle, and it stays a subgraph in the diagonal coordinates: on the
shrunken normal disks its graph function is `k * β (s / k)`. -/
theorem profile_rim_rescaling (Q : ConcreteHandle.SeamProfile δ ρ) (hδ : 0 < δ)
    (small : δ ≤ 1/2000) {U : Set X} (op : IsOpen U) (rims : attachingRims (n+1) ⊆ U) :
    ∃ (k : ℝ) (H : X ≃ₘ[ℝ] X), 0 < k ∧ k ≤ 1 ∧
      chart n '' (univ ×ˢ closedBall (0 : D) k) ⊆ U ∧
      (∀ p : X, ¬ (abs (|p.1| - 3) ≤ 1/25 ∧ abs (‖p.2‖^2 - 1) ≤ 1/10) → H p = p) ∧
      H '' handleBody (n+1) = handleBody (n+1) ∧
      (∀ (c : Y) (z : D), ‖z‖ ≤ k →
        (chart n (c,z) ∈ H '' ConcreteHandle.profileBody (n+1) δ ρ ↔
          (z 0 + z 1) / 2 ≤ k * bodyGraph δ ρ (rimSign c) ((z 0 - z 1) / 2 / k))) ∧
      ∀ p ∉ chart n '' (univ ×ˢ closedBall (0 : D) k),
        p ∈ H '' ConcreteHandle.profileBody (n+1) δ ρ ↔ p ∈ handleBody (n+1) := by
  obtain ⟨k,H,hk,k1,fits,off,raw,-,test,out⟩ := spherical_rim_rescaling_of_window
    (ConcreteHandle.profileBody (n+1) δ ρ) (profile_agree_off_window Q hδ small) op rims
  refine ⟨k,H,hk,k1,fits,off,raw,?_,out⟩
  intro c w hw
  have hz : ‖k⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hk.le,inv_mul_le_iff₀ hk]
    linarith
  have back : k • k⁻¹ • w = w := by rw [smul_smul,mul_inv_cancel₀ hk.ne',one_smul]
  have t := test c (k⁻¹ • w) hz
  rw [back] at t
  rw [t,chart_mem_profileBody δ ρ c (by linarith)]
  simp only [PiLp.smul_apply,smul_eq_mul]
  have e1 : (k⁻¹ * w 0 + k⁻¹ * w 1) / 2 = (w 0 + w 1) / 2 / k := by
    field_simp
  have e2 : (k⁻¹ * w 0 - k⁻¹ * w 1) / 2 = (w 0 - w 1) / 2 / k := by
    field_simp
  rw [e1,e2,div_le_iff₀ hk,mul_comm]

end SphericalCorner
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in [``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.seam_profile_diagonal_data,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.groove_diagonal_data,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.profile_agree_off_unit,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.profile_rim_rescaling] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

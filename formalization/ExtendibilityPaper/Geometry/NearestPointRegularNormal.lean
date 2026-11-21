import ExtendibilityPaper.Geometry.NearestPointLimitingNormal
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# First-order normals are genuine normals below reach

A first-order normal inequality at a point of a compact set is upgraded to
the full reach-radius quadratic inequality. The proof constructs actual
nearest points to small displacements, proves their tangential error is
little-o of the displacement, and applies closure of proximal unit normals.
-/

noncomputable section
open Set Metric Topology Filter
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Set E}

/-- Nearest-point minimality converts a first-order normal error into a
quantitative bound for the displacement of the nearest foot. -/
theorem nearest_foot_error_le {p v q : E} {t ε : ℝ}
    (hv : ‖v‖ = 1) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hmin : dist (p+t • v) q ≤ t)
    (hinner : ⟪v,q-p⟫_ℝ ≤ ε*‖q-p‖) :
    ‖q-p‖ ≤ 2*t*ε := by
  have heq : p+t • v-q = t • v-(q-p) := by abel
  have hnorm : ‖t • v‖ = t := by simp [norm_smul,hv,abs_of_nonneg ht]
  have hsq : ‖q-p‖^2 ≤ 2*t*⟪v,q-p⟫_ℝ := by
    have hh : dist (p+t • v) q ^ 2 ≤ t^2 := by
      nlinarith [show 0 ≤ dist (p+t • v) q from dist_nonneg]
    rw [dist_eq_norm,heq,norm_sub_sq_real,hnorm,real_inner_smul_left] at hh
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2*t)
  by_cases hzero : ‖q-p‖=0
  · rw [hzero]
    positivity
  · have hpos : 0 < ‖q-p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    nlinarith

variable [ProperSpace E]

/-- A genuine first-order normal to a compact set with reach satisfies the
full-radius quadratic normal inequality. -/
theorem quadratic_normal_of_regular_normal (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {p v : E} (hp : p ∈ S) (hv : ‖v‖ = 1)
    (hregular : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ S, dist y p < δ → ⟪v,y-p⟫_ℝ ≤ ε*‖y-p‖) :
    ∀ q ∈ S, ⟪v,q-p⟫_ℝ ≤ ‖q-p‖^2 / (2*R) := by
  let ε : ℕ → ℝ := fun k => (1/4)*(1/((k:ℝ)+1))
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεsmall (k : ℕ) : ε k ≤ 1/4 := by
    have hh : 1/((k:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by norm_num)
    dsimp only [ε]
    nlinarith
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/4)
  choose δ hδ hlocal using fun k => hregular (ε k) (hε k)
  let τ : ℕ → ℝ := fun k => min (R/2) (min (δ k/4) (ε k))
  have hτ (k : ℕ) : 0 < τ k := by
    exact lt_min (by positivity) (lt_min (div_pos (hδ k) (by norm_num)) (hε k))
  have hτR (k : ℕ) : τ k < R :=
    (min_le_left _ _).trans_lt (by linarith)
  have hτδ (k : ℕ) : τ k ≤ δ k/4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hτε (k : ℕ) : τ k ≤ ε k :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hτlim : Tendsto τ atTop (𝓝 0) :=
    squeeze_zero (fun k => (hτ k).le) hτε hεlim
  let x : ℕ → E := fun k => p+τ k • v
  have hxdist (k : ℕ) : dist (x k) p = τ k := by
    simp [x,dist_eq_norm,norm_smul,hv,abs_of_pos (hτ k)]
  have hx (k : ℕ) : x k ∈ thickening R S :=
    mem_thickening_iff.mpr ⟨p,hp,(hxdist k).trans_lt (hτR k)⟩
  let foot : ℕ → E := fun k => (map hS R ⟨x k,hx k⟩).val
  have hfoot (k : ℕ) : foot k ∈ S := (map hS R ⟨x k,hx k⟩).property
  have hmin (k : ℕ) : dist (x k) (foot k) = infDist (x k) S :=
    map_dist hS R ⟨x k,hx k⟩
  have hnear (k : ℕ) : dist (x k) (foot k) ≤ τ k :=
    (map_dist_le hS R ⟨x k,hx k⟩ p hp).trans_eq (hxdist k)
  have hfootbound (k : ℕ) : ‖foot k-p‖ ≤ 2*τ k := by
    have hh := dist_triangle (foot k) (x k) p
    rw [dist_comm (foot k) (x k),hxdist] at hh
    rw [← dist_eq_norm]
    linarith [hnear k]
  have herror (k : ℕ) : ‖foot k-p‖ ≤ 2*τ k*ε k := by
    apply nearest_foot_error_le hv (hτ k).le (hε k).le (hnear k)
    apply hlocal k (foot k) (hfoot k)
    rw [dist_eq_norm]
    linarith [hfootbound k,hτδ k,hδ k]
  have hout (k : ℕ) : x k ∉ S := by
    intro hmem
    have hh := hlocal k (x k) hmem (by rw [hxdist]; linarith [hτδ k,hδ k])
    have hnorm : ‖x k-p‖ = τ k := (dist_eq_norm _ _).symm.trans (hxdist k)
    have hinner : ⟪v,x k-p⟫_ℝ = τ k := by
      simp [x,real_inner_smul_right,hv]
    rw [hinner,hnorm] at hh
    nlinarith [hεsmall k,hτ k]
  have hfootlim : Tendsto foot atTop (𝓝 p) := by
    have hh : Tendsto (fun k => foot k-p) atTop (𝓝 0) :=
      squeeze_zero_norm hfootbound (by simpa using hτlim.const_mul 2)
    simpa only [sub_add_cancel,zero_add] using hh.add_const p
  let e : ℕ → E := fun k => (τ k)⁻¹ • (foot k-p)
  have helim : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun k => 2*ε k)
    · intro k
      rw [show e k=(τ k)⁻¹ • (foot k-p) from rfl,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hτ k).le)]
      have hh := mul_le_mul_of_nonneg_left (herror k) (inv_nonneg.mpr (hτ k).le)
      convert hh using 1
      field_simp [(hτ k).ne']
    · simpa using hεlim.const_mul 2
  let residual : ℕ → E := fun k => (τ k)⁻¹ • (x k-foot k)
  have hresidual (k : ℕ) : residual k=v-e k := by
    dsimp only [residual,e,x]
    have hvec : p+τ k • v-foot k=τ k • v-(foot k-p) := by abel
    rw [hvec,smul_sub,smul_smul,inv_mul_cancel₀ (hτ k).ne',one_smul]
  have hreslim : Tendsto residual atTop (𝓝 v) := by
    rw [show residual=(fun k => v-e k) from funext hresidual]
    simpa only [sub_zero] using (tendsto_const_nhds (x := v)).sub helim
  have hdirlim : Tendsto
      (fun k => (dist (x k) (foot k))⁻¹ • (x k-foot k)) atTop (𝓝 v) := by
    have hh := (hreslim.norm.inv₀ (by rw [hv]; norm_num)).smul hreslim
    simp only [hv,inv_one,one_smul] at hh
    convert hh using 1
    ext k
    rw [show residual k=(τ k)⁻¹ • (x k-foot k) from rfl,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hτ k).le),
      ← dist_eq_norm,smul_smul]
    congr 1
    simp [mul_inv_rev,(hτ k).ne']
  exact (limiting_proximal_normal_spec hS R hR hreach x foot hfoot hx hout hmin
    hfootlim hdirlim).2.2

/-- A first-order unit normal gives an actual unique nearest ray throughout
the reach radius, including identification of the canonical nearest map. -/
theorem unit_ray_nearest_of_regular_normal (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {p v : E} (hp : p ∈ S) (hv : ‖v‖ = 1)
    (hregular : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ S, dist y p < δ → ⟪v,y-p⟫_ℝ ≤ ε*‖y-p‖)
    {t : ℝ} (ht : 0 < t) (htR : t < R) :
    dist (p+t • v) p = t ∧ infDist (p+t • v) S = t ∧
      extension hS R (p+t • v) = p ∧
      ∀ q ∈ S, dist (p+t • v) q = infDist (p+t • v) S → q = p := by
  have hquad := quadratic_normal_of_regular_normal hS R hR hreach hp hv hregular
  obtain ⟨hdist,hinf,hunique⟩ :=
    unit_ray_nearest_of_quadratic_normal hR hp hv hquad ht htR
  have hmem : p+t • v ∈ thickening R S :=
    mem_thickening_iff.mpr ⟨p,hp,hdist.trans_lt htR⟩
  refine ⟨hdist,hinf,?_,hunique⟩
  rw [extension_of_mem hS hmem]
  exact hunique _ (map hS R ⟨_,hmem⟩).property (map_dist hS R ⟨_,hmem⟩)

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.nearest_foot_error_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.quadratic_normal_of_regular_normal,
      ``ExtendibilityPaper.Geometry.NearestPoint.unit_ray_nearest_of_regular_normal] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

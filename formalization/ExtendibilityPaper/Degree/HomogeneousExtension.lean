import Mathlib

/-!
# Homogeneous extension of sphere maps, and smooth approximation

For a finite-dimensional real normed space `F` and a continuous self-map `f` of the unit sphere
`Sph F`, the *homogeneous extension* is `homExt f x = ‖x‖ • f (x / ‖x‖)` (and `0` at `0`).
It is a continuous norm-preserving self-map of `F`, functorial in `f`, and homotopies of sphere
maps extend to homotopies of the extensions (jointly continuous in `(t, x)`).

We also prove a smooth approximation theorem: any continuous map `G : E → F` between
finite-dimensional real normed spaces (`F` complete) is uniformly approximated, within any
`ε > 0`, by a `C^∞` map.  This is derived from Mathlib's constant-radius mollification together
with a smooth partition of unity (`exists_contMDiffMap_forall_mem_convex_of_local`).  Versions with
tolerance `ε * ‖x‖ + ε` (and on `ℝ × F` for homotopies) follow, as does a coercivity estimate for
approximants of `homExt f`.
-/

open scoped ContDiff Topology Manifold
open Metric Set
open scoped Classical

namespace ExtendibilityPaper.Degree

/-- The unit sphere of a normed space. -/
abbrev Sph (F : Type*) [NormedAddCommGroup F] : Type _ := {v : F // ‖v‖ = 1}

section Ext

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Normalization of a nonzero vector to the unit sphere. -/
noncomputable def unitVec (x : F) (h : x ≠ 0) : Sph F :=
  ⟨‖x‖⁻¹ • x, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

@[simp] lemma coe_unitVec (x : F) (h : x ≠ 0) : (unitVec x h : F) = ‖x‖⁻¹ • x := rfl

/-- Parametrized homogeneous extension: `extFam K t x = ‖x‖ • K t (x/‖x‖)`, and `0` at `0`. -/
noncomputable def extFam {X : Type*} (K : X → Sph F → Sph F) (t : X) (x : F) : F :=
  if h : x = 0 then 0 else ‖x‖ • ((K t (unitVec x h) : Sph F) : F)

lemma extFam_zero {X : Type*} (K : X → Sph F → Sph F) (t : X) : extFam K t 0 = 0 := by
  simp [extFam]

lemma extFam_of_ne {X : Type*} (K : X → Sph F → Sph F) (t : X) {x : F} (h : x ≠ 0) :
    extFam K t x = ‖x‖ • ((K t (unitVec x h) : Sph F) : F) := by
  simp [extFam, h]

lemma norm_extFam {X : Type*} (K : X → Sph F → Sph F) (t : X) (x : F) :
    ‖extFam K t x‖ = ‖x‖ := by
  by_cases h : x = 0
  · subst h; simp [extFam_zero]
  · rw [extFam_of_ne K t h, norm_smul, (K t _).2, norm_norm, mul_one]

/-- Joint continuity of the parametrized homogeneous extension. -/
lemma continuous_extFam {X : Type*} [TopologicalSpace X] (K : X → Sph F → Sph F)
    (hK : Continuous (fun p : X × Sph F => K p.1 p.2)) :
    Continuous (fun p : X × F => extFam K p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, extFam_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h1 : Filter.Tendsto (fun p : X × F => ‖p.2‖) (𝓝 (t, 0)) (𝓝 ‖(0 : F)‖) :=
      (continuous_norm.comp continuous_snd).tendsto (t, 0)
    simpa [norm_extFam] using h1
  · let S : Set (X × F) := {p | p.2 ≠ 0}
    have hS : IsOpen S := isOpen_ne_fun continuous_snd continuous_const
    have hon : ContinuousOn (fun p : X × F => extFam K p.1 p.2) S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hg : Continuous (fun p : S => (unitVec p.1.2 p.2 : Sph F)) := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).inv₀
          (fun p => norm_ne_zero_iff.2 p.2) |>.smul (continuous_snd.comp continuous_subtype_val)
      have : Continuous (fun p : S => ‖p.1.2‖ • ((K p.1.1 (unitVec p.1.2 p.2) : Sph F) : F)) := by
        refine (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).smul ?_
        exact continuous_subtype_val.comp
          (hK.comp ((continuous_fst.comp continuous_subtype_val).prodMk hg))
      refine this.congr (fun p => ?_)
      simp only [Set.domRestrict_apply]
      exact (extFam_of_ne K p.1.1 p.2).symm
    exact hon.continuousAt (hS.mem_nhds hx)

/-- The homogeneous extension `G_f x = ‖x‖ • f (x/‖x‖)` of a map of the unit sphere. -/
noncomputable def homExt (f : C(Sph F, Sph F)) : C(F, F) where
  toFun x := extFam (fun _ : Unit => (f : Sph F → Sph F)) () x
  continuous_toFun :=
    (continuous_extFam (fun _ : Unit => (f : Sph F → Sph F)) (by fun_prop)).comp
      (continuous_const.prodMk continuous_id : Continuous fun x : F => ((), x))

lemma homExt_apply (f : C(Sph F, Sph F)) (x : F) :
    homExt f x = extFam (fun _ : Unit => (f : Sph F → Sph F)) () x := rfl

@[simp] lemma homExt_zero (f : C(Sph F, Sph F)) : homExt f 0 = 0 := extFam_zero _ _

lemma homExt_of_ne (f : C(Sph F, Sph F)) {x : F} (h : x ≠ 0) :
    homExt f x = ‖x‖ • ((f (unitVec x h) : Sph F) : F) := extFam_of_ne _ _ h

/-- The extension preserves norms. -/
@[simp] lemma norm_homExt (f : C(Sph F, Sph F)) (x : F) : ‖homExt f x‖ = ‖x‖ :=
  norm_extFam _ _ _

/-- The extension restricts to `f` on the sphere. -/
lemma homExt_sphere (f : C(Sph F, Sph F)) (v : Sph F) : homExt f (v : F) = (f v : F) := by
  have h : (v : F) ≠ 0 := norm_ne_zero_iff.1 (by rw [v.2]; exact one_ne_zero)
  rw [homExt_of_ne f h]
  have : unitVec (v : F) h = v := Subtype.ext (by simp [v.2])
  rw [this, v.2, one_smul]

/-- The extension is positively homogeneous. -/
lemma homExt_smul (f : C(Sph F, Sph F)) {c : ℝ} (hc : 0 ≤ c) (x : F) :
    homExt f (c • x) = c • homExt f x := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  by_cases hx : x = 0
  · subst hx; simp
  have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
  rw [homExt_of_ne f hcx, homExt_of_ne f hx]
  have : unitVec (c • x) hcx = unitVec x hx := by
    apply Subtype.ext
    simp only [coe_unitVec, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
    congr 1
    field_simp
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]

/-- Functoriality: composition. -/
lemma homExt_comp (f g : C(Sph F, Sph F)) :
    homExt (f.comp g) = (homExt f).comp (homExt g) := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  simp only [ContinuousMap.comp_apply]
  rw [homExt_of_ne g hx]
  have h1 : ((g (unitVec x hx) : Sph F) : F) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [(g _).2]; exact one_ne_zero)
  rw [homExt_smul f (norm_nonneg x), homExt_sphere, homExt_of_ne _ hx]
  rfl

/-- Functoriality: identity. -/
lemma homExt_id : homExt (ContinuousMap.id (Sph F)) = ContinuousMap.id F := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  rw [homExt_of_ne _ hx]
  simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- The extension of a constant map is `x ↦ ‖x‖ • v`. -/
lemma homExt_const (v : Sph F) (x : F) :
    homExt (ContinuousMap.const (Sph F) v) x = ‖x‖ • (v : F) := by
  by_cases hx : x = 0
  · subst hx; simp
  rw [homExt_of_ne _ hx]; rfl

/-! ### Homotopies -/

/-- The family of extensions of a homotopy is jointly continuous. -/
lemma continuous_homExt_homotopy {f g : C(Sph F, Sph F)}
    (H : ContinuousMap.Homotopy f g) :
    Continuous (fun p : unitInterval × F => homExt (H.curry p.1) p.2) := by
  have := continuous_extFam (X := unitInterval) (fun t => (H.curry t : Sph F → Sph F))
    (by simpa using H.continuous)
  refine this.congr (fun p => ?_)
  rfl

/-- Each member of the extended family preserves norms. -/
lemma norm_homExt_homotopy {f g : C(Sph F, Sph F)} (H : ContinuousMap.Homotopy f g)
    (t : unitInterval) (x : F) : ‖homExt (H.curry t) x‖ = ‖x‖ :=
  norm_homExt _ _

/-- A homotopy of sphere maps extends to a homotopy of their homogeneous extensions. -/
noncomputable def homExtHomotopy {f g : C(Sph F, Sph F)} (H : ContinuousMap.Homotopy f g) :
    ContinuousMap.Homotopy (homExt f) (homExt g) where
  toFun p := homExt (H.curry p.1) p.2
  continuous_toFun := continuous_homExt_homotopy H
  map_zero_left x := by
    have : H.curry 0 = f := by ext v; simp
    show homExt (H.curry 0) x = homExt f x
    rw [this]
  map_one_left x := by
    have : H.curry 1 = g := by ext v; simp
    show homExt (H.curry 1) x = homExt g x
    rw [this]

end Ext

section Approx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Uniform smooth approximation.**  A continuous map between finite-dimensional real normed
spaces is uniformly approximated within any `ε > 0` by a `C^∞` map.  (Local mollification of
Mathlib, glued by a smooth partition of unity.) -/
theorem exists_contDiff_dist_le {G : E → F} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x, dist (g x) (G x) ≤ ε := by
  have key := exists_contMDiffMap_forall_mem_convex_of_local (𝓘(ℝ, E)) (M := E) (F := F)
    (n := (⊤ : ℕ∞)) (t := fun x => closedBall (G x) ε) (fun x => convex_closedBall _ _) ?_
  · obtain ⟨g, hg⟩ := key
    exact ⟨g, contMDiff_iff_contDiff.1 g.contMDiff, fun x => mem_closedBall.1 (hg x)⟩
  · intro x
    obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.1 hG.continuousAt (ε / 2) (half_pos hε)
    have hr : 0 < δ / 2 := half_pos hδ
    obtain ⟨g, hg, hgd⟩ := hG.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hr
    refine ⟨ball x (δ / 2), ball_mem_nhds x hr, g,
      (contMDiff_iff_contDiff.2 hg).contMDiffOn, fun a ha => ?_⟩
    rw [mem_closedBall]
    refine hgd a ε fun y hy => ?_
    have h1 : dist y x < δ := by
      calc dist y x ≤ dist y a + dist a x := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add hy ha
        _ = δ := by ring
    have h2 := hδG h1
    have h3 := hδG (show dist a x < δ by
      have := mem_ball.1 ha; linarith)
    calc dist (G y) (G a) ≤ dist (G y) (G x) + dist (G x) (G a) := dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := by rw [dist_comm (G x)]; exact add_le_add h2.le h3.le
      _ = ε := by ring

/-- Smooth approximation with tolerance `ε * ‖x‖ + ε` (weaker than
`exists_contDiff_dist_le`, which has constant tolerance). -/
theorem exists_contDiff_norm_sub_le {G : E → F} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x, ‖g x - G x‖ ≤ ε * ‖x‖ + ε := by
  obtain ⟨g, hg, h⟩ := exists_contDiff_dist_le hG hε
  refine ⟨g, hg, fun x => ?_⟩
  have := h x
  rw [dist_eq_norm] at this
  nlinarith [norm_nonneg x]

/-- Parametric version on `ℝ × F`, e.g. for a homotopy extended to all times: smooth approximation
of `K : ℝ × F → F` with tolerance `ε * (‖x‖ + 1)` at `(t, x)`. -/
theorem exists_contDiff_norm_sub_le_prod {K : ℝ × F → F} (hK : Continuous K) {ε : ℝ}
    (hε : 0 < ε) [FiniteDimensional ℝ F] :
    ∃ g : ℝ × F → F, ContDiff ℝ ∞ g ∧ ∀ p : ℝ × F, ‖g p - K p‖ ≤ ε * (‖p.2‖ + 1) := by
  obtain ⟨g, hg, h⟩ := exists_contDiff_dist_le hK hε
  refine ⟨g, hg, fun p => ?_⟩
  have := h p
  rw [dist_eq_norm] at this
  nlinarith [norm_nonneg p.2]

end Approx

section Coercive

/-- Coercivity of approximants of a norm-preserving map. -/
lemma coercive_of_approx {E : Type*} [NormedAddCommGroup E]
    {g G : E → E} {ε : ℝ} (hn : ∀ x, ‖G x‖ = ‖x‖)
    (h : ∀ x, ‖g x - G x‖ ≤ ε * ‖x‖ + ε) (x : E) :
    (1 - ε) * ‖x‖ - ε ≤ ‖g x‖ := by
  have := norm_sub_norm_le (G x) (g x)
  rw [norm_sub_rev, hn] at this
  have h2 := h x
  linarith

/-- Coercivity of an approximant of `homExt f`. -/
lemma coercive_of_approx_homExt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : C(Sph F, Sph F)) {g : F → F} {ε : ℝ}
    (h : ∀ x, ‖g x - homExt f x‖ ≤ ε * ‖x‖ + ε) (x : F) :
    (1 - ε) * ‖x‖ - ε ≤ ‖g x‖ :=
  coercive_of_approx (norm_homExt f) h x

end Coercive

end ExtendibilityPaper.Degree

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Degree.homExt_comp,
      ``ExtendibilityPaper.Degree.homExt_id,
      ``ExtendibilityPaper.Degree.homExt_const,
      ``ExtendibilityPaper.Degree.homExt_smul,
      ``ExtendibilityPaper.Degree.homExtHomotopy,
      ``ExtendibilityPaper.Degree.exists_contDiff_dist_le,
      ``ExtendibilityPaper.Degree.exists_contDiff_norm_sub_le_prod,
      ``ExtendibilityPaper.Degree.coercive_of_approx_homExt] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

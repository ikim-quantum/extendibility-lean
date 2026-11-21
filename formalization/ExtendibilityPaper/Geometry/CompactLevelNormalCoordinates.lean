import ExtendibilityPaper.Geometry.SmoothLevelNearestPoint
import ExtendibilityPaper.Geometry.NearestPointContinuity

/-!
# Actual normal coordinates around compact regular scalar levels

The inverse uses the nearest point supplied by compactness and its signed
normal displacement. Normality is proved by Fermat's theorem on the actual
local level graph; tube injectivity proves uniqueness, and the compact-target
closed graph theorem proves continuity of the nearest point. Thus neither a
collar, an inverse, nor continuity of a chosen projection is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace ContDiff

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Tube injectivity gives unique nearest points throughout the actual metric
thickening of a regular scalar level. -/
theorem level_nearest_unique {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {a r : ℝ}
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (hinj : InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // f x = a} → E) (fun x => normal f x.val))
      (univ ×ˢ Ioo (-r) r)) :
    ∀ z ∈ thickening r {x | f x = a}, ∀ x ∈ {x | f x = a},
      ∀ y ∈ {x | f x = a}, dist z x = infDist z {x | f x = a} →
      dist z y = infDist z {x | f x = a} → x = y := by
  intro z hz x hx y hy hxd hyd
  obtain ⟨s, hs, hsd⟩ := normal_direction_of_level_minimizer hf (hreg x hx) hx
    (fun v hv => hxd.trans_le (infDist_le_dist_of_mem hv))
  obtain ⟨t, ht, htd⟩ := normal_direction_of_level_minimizer hf (hreg y hy) hy
    (fun v hv => hyd.trans_le (infDist_le_dist_of_mem hv))
  have hdist : infDist z {x | f x = a} < r :=
    (mem_thickening_iff_infDist_lt ⟨x,hx⟩).mp hz
  have hsr : |s| < r := hsd.trans_lt (hxd.trans_lt hdist)
  have htr : |t| < r := htd.trans_lt (hyd.trans_lt hdist)
  have he := hinj (x₁ := (⟨x,hx⟩,s)) (x₂ := (⟨y,hy⟩,t))
    ⟨mem_univ _,abs_lt.mp hsr⟩ ⟨mem_univ _,abs_lt.mp htr⟩ (hs.symm.trans ht)
  exact congrArg (fun p => p.1.val) he

/-- The canonical nearest point and its signed inner-product coordinate
reconstruct every point of the thickening. This existence statement itself
needs no tube injectivity. -/
theorem nearest_signed_coordinate_spec {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {a r : ℝ}
    (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (z : thickening r {x | f x = a}) :
    let p := NearestPoint.map hK r z
    z.val = p.val + ⟪normal f p.val,z.val-p.val⟫_ℝ • normal f p.val ∧
      |⟪normal f p.val,z.val-p.val⟫_ℝ| < r := by
  dsimp only
  let p := NearestPoint.map hK r z
  obtain ⟨t,ht,htd⟩ := normal_direction_of_level_minimizer hf
    (hreg p.val p.property) p.property
    (fun y hy => NearestPoint.map_dist_le hK r z y hy)
  have hcoord : ⟪normal f p.val,z.val-p.val⟫_ℝ = t := by
    rw [ht,add_sub_cancel_left,inner_smul_right,real_inner_self_eq_norm_sq,
      norm_normal f (hreg p.val p.property)]
    simp
  have hdist : dist z.val p.val < r := by
    rw [NearestPoint.map_dist]
    exact (mem_thickening_iff_infDist_lt ⟨p.val,p.property⟩).mp z.property
  change z.val = p.val + _ ∧ _
  rw [hcoord]
  exact ⟨ht,htd.trans_lt hdist⟩

/-- The actual signed normal collar of a compact regular scalar level.
Empty levels are allowed: both sides are then empty automatically. -/
def compactLevelNormalHomeomorph {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {a r : ℝ}
    (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (hinj : InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // f x = a} → E) (fun x => normal f x.val))
      (univ ×ˢ Ioo (-r) r)) :
    ({x : E // f x = a} × Ioo (-r) r) ≃ₜ thickening r {x | f x = a} := by
  let F : ({x : E // f x = a} × Ioo (-r) r) → thickening r {x | f x = a} :=
    fun p => ⟨p.1.val + p.2.val • normal f p.1.val,
      mem_thickening_iff.mpr ⟨p.1.val,p.1.property,by
        simpa only [dist_eq_norm,add_sub_cancel_left,norm_smul,
          norm_normal f (hreg p.1.val p.1.property),mul_one,Real.norm_eq_abs]
          using abs_lt.mpr p.2.property⟩⟩
  let G : thickening r {x | f x = a} → ({x : E // f x = a} × Ioo (-r) r) :=
    fun z => (NearestPoint.map hK r z,
      ⟨⟪normal f (NearestPoint.map hK r z).val,
        z.val-(NearestPoint.map hK r z).val⟫_ℝ,
        abs_lt.mp (nearest_signed_coordinate_spec hf hK hreg z).2⟩)
  have hFG : Function.RightInverse G F := by
    intro z
    apply Subtype.ext
    exact (nearest_signed_coordinate_spec hf hK hreg z).1.symm
  have hFinj : Function.Injective F := by
    intro p q hpq
    have he := hinj (x₁ := (p.1,p.2.val)) (x₂ := (q.1,q.2.val))
      ⟨mem_univ _,p.2.property⟩ ⟨mem_univ _,q.2.property⟩
      (congrArg Subtype.val hpq)
    apply Prod.ext
    · simpa only using congrArg Prod.fst he
    · exact Subtype.ext (congrArg Prod.snd he)
  have hn : Continuous (fun x : {x : E // f x = a} => normal f x.val) :=
    (contDiffOn_normal hf hreg).continuousOn.domRestrict
  have hp : Continuous (NearestPoint.map hK r) :=
    NearestPoint.continuous_map hK r (level_nearest_unique hf hreg hinj)
  exact
    { toFun := F
      invFun := G
      left_inv := fun p => hFinj (hFG (F p))
      right_inv := hFG
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).add
        ((continuous_subtype_val.comp continuous_snd).smul (hn.comp continuous_fst))).subtype_mk _
      continuous_invFun := hp.prodMk
        (((hn.comp hp).inner (continuous_subtype_val.sub
          (continuous_subtype_val.comp hp))).subtype_mk _) }

@[simp] theorem compactLevelNormalHomeomorph_apply {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {a r : ℝ} (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (hinj : InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // f x = a} → E) (fun x => normal f x.val))
      (univ ×ˢ Ioo (-r) r))
    (p : {x : E // f x = a} × Ioo (-r) r) :
    (compactLevelNormalHomeomorph hf hK hreg hinj p).val =
      p.1.val + p.2.val • normal f p.1.val := rfl

@[simp] theorem compactLevelNormalHomeomorph_symm_apply {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {a r : ℝ} (hK : IsCompact {x | f x = a})
    (hreg : ∀ x, f x = a → 0 < ‖fderiv ℝ f x‖)
    (hinj : InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // f x = a} → E) (fun x => normal f x.val))
      (univ ×ˢ Ioo (-r) r)) (z : thickening r {x | f x = a}) :
    (compactLevelNormalHomeomorph hf hK hreg hinj).symm z =
      (NearestPoint.map hK r z,
        ⟨⟪normal f (NearestPoint.map hK r z).val,
          z.val-(NearestPoint.map hK r z).val⟫_ℝ,
          abs_lt.mp (nearest_signed_coordinate_spec hf hK hreg z).2⟩) := rfl

open Lean Elab Command in
run_cmd do
  for decl in #[``level_nearest_unique, ``nearest_signed_coordinate_spec,
      ``compactLevelNormalHomeomorph, ``compactLevelNormalHomeomorph_apply,
      ``compactLevelNormalHomeomorph_symm_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothLevel

import ExtendibilityPaper.Geometry.SmoothNormalReparametrization

/-!
# Actual product motions with varying normal height

The smooth scalar cutoff acts with a continuous height depending on the
basepoint. Its proved joint inverse supplies a homeomorphism of the whole
product strip. Both closed height bounds and the fixed outer strip endpoints
are retained. Smoothness of the base-dependent inverse is treated separately.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothNormalReparametrization

variable {L : Type*} [TopologicalSpace L]
variable {b : ℝ} (hb : 0 < b)
variable (h : L → ℝ) (hh : Continuous h) (hbound : ∀ x, |h x| ≤ b/2)
variable (B : ℝ) (hB : 5*b/4 ≤ B)

/-- An actual product-strip homeomorphism for a varying graph height. -/
def graphFiberHomeomorph : (L × Ioo (-B) B) ≃ₜ (L × Ioo (-B) B) where
  toFun p := (p.1,⟨reparametrize hb (h p.1) p.2.val,
    abs_lt.mp ((abs_reparametrize_lt_iff_of_support_le hb (h p.1) (hbound p.1)
      hB p.2.val).mpr (abs_lt.mpr p.2.property))⟩)
  invFun p := (p.1,⟨(homeomorph hb (h p.1) (hbound p.1)).symm p.2.val,by
    apply abs_lt.mp
    apply (abs_reparametrize_lt_iff_of_support_le hb (h p.1) (hbound p.1) hB _).mp
    change |homeomorph hb (h p.1) (hbound p.1)
      ((homeomorph hb (h p.1) (hbound p.1)).symm p.2.val)| < B
    rw [Homeomorph.apply_symm_apply]
    exact abs_lt.mpr p.2.property⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (homeomorph hb (h p.1) (hbound p.1)).symm_apply_apply p.2.val
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (homeomorph hb (h p.1) (hbound p.1)).apply_symm_apply p.2.val
  continuous_toFun := continuous_fst.prodMk
    (((contDiff_reparametrize hb).continuous.comp
      ((hh.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  continuous_invFun := by
    apply continuous_fst.prodMk
    apply Continuous.subtype_mk
    have hp : Continuous (fun p : L × Ioo (-B) B =>
        (⟨h p.1,hbound p.1⟩ : {a : ℝ // |a| ≤ b/2})) :=
      (hh.comp continuous_fst).subtype_mk _
    exact (continuous_inverse hb).comp
      (hp.prodMk (continuous_subtype_val.comp continuous_snd))

@[simp] theorem graphFiberHomeomorph_fst (p : L × Ioo (-B) B) :
    (graphFiberHomeomorph hb h hh hbound B hB p).1 = p.1 := rfl

@[simp] theorem graphFiberHomeomorph_snd (p : L × Ioo (-B) B) :
    (graphFiberHomeomorph hb h hh hbound B hB p).2.val =
      reparametrize hb (h p.1) p.2.val := rfl

@[simp] theorem graphFiberHomeomorph_symm_fst (p : L × Ioo (-B) B) :
    ((graphFiberHomeomorph hb h hh hbound B hB).symm p).1 = p.1 := rfl

@[simp] theorem graphFiberHomeomorph_symm_snd (p : L × Ioo (-B) B) :
    ((graphFiberHomeomorph hb h hh hbound B hB).symm p).2.val =
      (homeomorph hb (h p.1) (hbound p.1)).symm p.2.val := rfl

/-- The entire outer part of the strip is fixed, uniformly in the basepoint. -/
theorem graphFiberHomeomorph_fixed (p : L × Ioo (-B) B)
    (hp : 5*b/4 ≤ |p.2.val|) : graphFiberHomeomorph hb h hh hbound B hB p = p := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact reparametrize_eq_self hb (h p.1) hp

theorem graphFiberHomeomorph_symm_fixed (p : L × Ioo (-B) B)
    (hp : 5*b/4 ≤ |p.2.val|) : (graphFiberHomeomorph hb h hh hbound B hB).symm p = p := by
  apply (graphFiberHomeomorph hb h hh hbound B hB).injective
  rw [Homeomorph.apply_symm_apply,graphFiberHomeomorph_fixed hb h hh hbound B hB p hp]

/-- Normal height zero is carried to the prescribed actual graph. -/
theorem graphFiberHomeomorph_zero (x : L) :
    (graphFiberHomeomorph hb h hh hbound B hB
      (x,⟨0,by constructor <;> linarith⟩)).2.val = h x :=
  reparametrize_zero hb (h x)

/-- Each normal fiber has exactly the desired inside/outside order. -/
theorem graphFiberHomeomorph_le_height_iff (p : L × Ioo (-B) B) :
    (graphFiberHomeomorph hb h hh hbound B hB p).2.val ≤ h p.1 ↔ p.2.val ≤ 0 :=
  reparametrize_le_height_iff hb (h p.1) (hbound p.1) p.2.val

theorem graphFiberHomeomorph_lt_height_iff (p : L × Ioo (-B) B) :
    (graphFiberHomeomorph hb h hh hbound B hB p).2.val < h p.1 ↔ p.2.val < 0 := by
  simpa only [graphFiberHomeomorph_snd,reparametrize_zero] using
    (strictMono_reparametrize hb (h p.1) (hbound p.1)).lt_iff_lt
      (a := p.2.val) (b := 0)

/-- A uniform bound on the literal displacement, without derivatives of h. -/
theorem graphFiberHomeomorph_displacement_le (p : L × Ioo (-B) B) :
    |(graphFiberHomeomorph hb h hh hbound B hB p).2.val-p.2.val| ≤ (4/3)*|h p.1| := by
  rw [graphFiberHomeomorph_snd,reparametrize,add_sub_cancel_left,abs_mul,
    abs_of_nonneg (cutoff_nonneg hb p.2.val)]
  exact (mul_le_mul_of_nonneg_left (cutoff_le hb p.2.val) (abs_nonneg (h p.1))).trans_eq
    (mul_comm _ _)

end ExtendibilityPaper.Geometry.SmoothNormalReparametrization

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.graphFiberHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.graphFiberHomeomorph_fixed,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.graphFiberHomeomorph_symm_fixed,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.graphFiberHomeomorph_zero,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.graphFiberHomeomorph_le_height_iff,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.graphFiberHomeomorph_lt_height_iff,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.graphFiberHomeomorph_displacement_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

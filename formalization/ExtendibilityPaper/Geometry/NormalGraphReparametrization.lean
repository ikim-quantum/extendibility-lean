import ExtendibilityPaper.Geometry.MicroRecipePerturbation
import Mathlib.Topology.Algebra.Order.Field

/-!
# A compactly supported scalar normal-graph reparametrization

The explicit tent displacement sends zero to the desired graph height, fixes
the complement of the band, and has Lipschitz constant strictly below one.
The contraction theorem therefore supplies the actual homeomorphism. Its
order and parameter-continuity properties are consequences of this formula.
-/

noncomputable section
open Set Metric Topology
open scoped NNReal

namespace ExtendibilityPaper.Geometry.NormalGraphReparametrization

/-- The triangular cutoff, equal to one at zero and zero outside the band. -/
def tent (b t : ℝ) : ℝ := max (1-|t|/b) 0

/-- The actual scalar map, with height `h` and support band `[-b,b]`. -/
def reparametrize (b h t : ℝ) : ℝ := t+h*tent b t

theorem tent_nonneg (b t : ℝ) : 0 ≤ tent b t := le_max_right _ _

theorem tent_le_one {b : ℝ} (hb : 0 < b) (t : ℝ) : tent b t ≤ 1 := by
  apply max_le _ (by norm_num)
  have hh : 0 ≤ |t|/b := div_nonneg (abs_nonneg _) hb.le
  linarith

@[simp] theorem tent_zero (b : ℝ) : tent b 0 = 1 := by simp [tent]

theorem tent_eq_zero {b t : ℝ} (hb : 0 < b) (ht : b ≤ |t|) : tent b t = 0 := by
  apply max_eq_right
  have hh : 1 ≤ |t|/b := (le_div_iff₀ hb).mpr (by simpa using ht)
  linarith

theorem tent_lipschitz {b : ℝ} (hb : 0 < b) :
    LipschitzWith ⟨b⁻¹,inv_nonneg.mpr hb.le⟩ (tent b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  calc
    |tent b x-tent b y| ≤ |(1-|x|/b)-(1-|y|/b)| := abs_max_sub_max_le_abs _ _ 0
    _ = |(|x| - |y|)|/b := by
      rw [show (1-|x|/b)-(1-|y|/b) = -((|x|-|y|)/b) by ring,
        abs_neg,abs_div,abs_of_pos hb]
    _ ≤ |x - y|/b := div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) hb.le
    _ = b⁻¹ * |x - y| := by ring

theorem displacement_lipschitz {b : ℝ} (hb : 0 < b) (h : ℝ) :
    LipschitzWith ⟨|h|/b,div_nonneg (abs_nonneg _) hb.le⟩ (fun t => h*tent b t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have ht := (tent_lipschitz hb).dist_le_mul x y
  simp only [Real.dist_eq] at ht ⊢
  rw [← mul_sub,abs_mul]
  calc
    _ ≤ |h| * (b⁻¹ * |x - y|) := mul_le_mul_of_nonneg_left ht (abs_nonneg h)
    _ = (|h|/b)*|x - y| := by ring

/-- The actual global homeomorphism, constructed from its strict contraction
bound rather than supplied as a hypothesis. -/
def homeomorph {b : ℝ} (hb : 0 < b) (h : ℝ) (hh : |h| < b) : ℝ ≃ₜ ℝ :=
  MicroRecipe.smallDisplacementHomeomorph (fun t => h*tent b t)
    (show (⟨|h|/b,div_nonneg (abs_nonneg _) hb.le⟩ : ℝ≥0) < 1 from
      (div_lt_one hb).mpr hh) (displacement_lipschitz hb h)

@[simp] theorem homeomorph_apply {b : ℝ} (hb : 0 < b) (h : ℝ) (hh : |h| < b) (t : ℝ) :
    homeomorph hb h hh t = reparametrize b h t := rfl

@[simp] theorem reparametrize_zero (b h : ℝ) : reparametrize b h 0 = h := by
  simp [reparametrize]

theorem reparametrize_eq_self {b : ℝ} (hb : 0 < b) (h : ℝ) {t : ℝ} (ht : b ≤ |t|) :
    reparametrize b h t = t := by simp [reparametrize,tent_eq_zero hb ht]

theorem abs_displacement_le {b : ℝ} (hb : 0 < b) (h t : ℝ) :
    |reparametrize b h t-t| ≤ |h| := by
  simp only [reparametrize,add_sub_cancel_left,abs_mul,abs_of_nonneg (tent_nonneg b t)]
  exact (mul_le_mul_of_nonneg_left (tent_le_one hb t) (abs_nonneg h)).trans_eq (mul_one _)

theorem hasCompactSupport_displacement {b : ℝ} (hb : 0 < b) (h : ℝ) :
    HasCompactSupport (fun t => reparametrize b h t-t) := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro t ht
  change reparametrize b h t-t ≠ 0 at ht
  have habs : |t| < b := by
    by_contra hn
    exact ht (by rw [reparametrize_eq_self hb h (le_of_not_gt hn),sub_self])
  exact ⟨(abs_lt.mp habs).1.le,(abs_lt.mp habs).2.le⟩

theorem strictMono_reparametrize {b : ℝ} (hb : 0 < b) {h : ℝ} (hh : |h| < b) :
    StrictMono (reparametrize b h) := by
  intro x y hxy
  have hc : |h|/b < 1 := (div_lt_one hb).mpr hh
  have hd := (displacement_lipschitz hb h).dist_le_mul x y
  rw [Real.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hxy)] at hd
  change |h*tent b x-h*tent b y| ≤ (|h|/b)*(-(x-y)) at hd
  have hl := le_abs_self (h*tent b x-h*tent b y)
  have hm := mul_lt_mul_of_pos_right hc (sub_pos.mpr hxy)
  have hdiff : h*tent b x-h*tent b y < y-x :=
    (hl.trans hd).trans_lt (by nlinarith only [hm])
  dsimp only [reparametrize]
  linarith only [hdiff]

theorem reparametrize_lt_height_iff {b : ℝ} (hb : 0 < b) {h : ℝ} (hh : |h| < b) (t : ℝ) :
    reparametrize b h t < h ↔ t < 0 := by
  simpa only [reparametrize_zero] using (strictMono_reparametrize hb hh).lt_iff_lt (a := t) (b := 0)

theorem height_lt_reparametrize_iff {b : ℝ} (hb : 0 < b) {h : ℝ} (hh : |h| < b) (t : ℝ) :
    h < reparametrize b h t ↔ 0 < t := by
  simpa only [reparametrize_zero] using (strictMono_reparametrize hb hh).lt_iff_lt (a := 0) (b := t)

theorem reparametrize_le_height_iff {b : ℝ} (hb : 0 < b) {h : ℝ} (hh : |h| < b) (t : ℝ) :
    reparametrize b h t ≤ h ↔ t ≤ 0 := by
  simpa only [reparametrize_zero] using (strictMono_reparametrize hb hh).le_iff_le (a := t) (b := 0)

/-- Forward continuity jointly in height and scalar coordinate. -/
theorem continuous_reparametrize (b : ℝ) :
    Continuous (fun p : ℝ × ℝ => reparametrize b p.1 p.2) := by
  exact continuous_snd.add (continuous_fst.mul
    ((continuous_const.sub (continuous_snd.abs.div_const b)).max continuous_const))

/-- Changing only the height moves each point by at most that height change. -/
theorem dist_reparametrize_height_le {b : ℝ} (hb : 0 < b) (h k t : ℝ) :
    dist (reparametrize b h t) (reparametrize b k t) ≤ dist h k := by
  rw [Real.dist_eq,Real.dist_eq]
  have he : reparametrize b h t-reparametrize b k t = (h-k)*tent b t := by
    simp only [reparametrize]
    ring
  rw [he,abs_mul,abs_of_nonneg (tent_nonneg b t)]
  exact (mul_le_mul_of_nonneg_left (tent_le_one hb t) (abs_nonneg _)).trans_eq (mul_one _)

/-- A quantitative inverse estimate across two different graph heights.
The constant uses only the first height, which also proves local joint
continuity even when other heights approach the admissible endpoints. -/
theorem dist_inverse_le {b : ℝ} (hb : 0 < b)
    (h k : ℝ) (hh : |h| < b) (hk : |k| < b) (t s : ℝ) :
    dist ((homeomorph hb h hh).symm t) ((homeomorph hb k hk).symm s) ≤
      (1-|h|/b)⁻¹*(dist h k+dist t s) := by
  let eh := homeomorph hb h hh
  let ek := homeomorph hb k hk
  have hc : (⟨|h|/b,div_nonneg (abs_nonneg _) hb.le⟩ : ℝ≥0) < 1 :=
    (div_lt_one hb).mpr hh
  have hbnd := MicroRecipe.smallDisplacementHomeomorph_inverse_bound
    (fun u => h*tent b u) hc (displacement_lipschitz hb h) t (eh (ek.symm s))
  change dist (eh.symm t) (eh.symm (eh (ek.symm s))) ≤
    (1-|h|/b)⁻¹*dist t (eh (ek.symm s)) at hbnd
  rw [Homeomorph.symm_apply_apply] at hbnd
  have hp := dist_reparametrize_height_le hb k h (ek.symm s)
  change dist (ek (ek.symm s)) (eh (ek.symm s)) ≤ dist k h at hp
  rw [Homeomorph.apply_symm_apply] at hp
  have hd : dist t (eh (ek.symm s)) ≤ dist h k+dist t s := by
    have ht := (dist_triangle t s (eh (ek.symm s))).trans (add_le_add le_rfl hp)
    simpa only [dist_comm k h,add_comm] using ht
  exact hbnd.trans (mul_le_mul_of_nonneg_left hd
    (inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one hb).mpr hh).le)))

/-- The actual inverse is continuous jointly in graph height and target
coordinate. The admissible-height domain is the open interval `|h| < b`. -/
theorem continuous_inverse {b : ℝ} (hb : 0 < b) :
    Continuous (fun p : {h : ℝ // |h| < b} × ℝ =>
      (homeomorph hb p.1.val p.1.property).symm p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := (1-|p.1.val|/b)⁻¹
  have hC : 0 < C := inv_pos.mpr (sub_pos.mpr ((div_lt_one hb).mpr p.1.property))
  refine ⟨ε/(2*C),by positivity,?_⟩
  intro q hq
  have hd := dist_inverse_le hb p.1.val q.1.val p.1.property q.1.property p.2 q.2
  rw [dist_comm ((homeomorph hb p.1.val p.1.property).symm p.2)
    ((homeomorph hb q.1.val q.1.property).symm q.2)] at hd
  have hfst : dist p.1.val q.1.val ≤ dist q p := by
    rw [dist_comm,Prod.dist_eq]
    exact le_max_left _ _
  have hsnd : dist p.2 q.2 ≤ dist q p := by
    rw [dist_comm,Prod.dist_eq]
    exact le_max_right _ _
  calc
    _ ≤ C*(dist p.1.val q.1.val+dist p.2 q.2) := hd
    _ ≤ C*(2*dist q p) := mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ < ε := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hq
      nlinarith

@[simp] theorem reparametrize_zero_height (b t : ℝ) : reparametrize b 0 t = t := by
  simp [reparametrize]

/-- The reparametrization preserves the open support band exactly. -/
theorem abs_reparametrize_lt_iff {b : ℝ} (hb : 0 < b) {h : ℝ} (hh : |h| < b) (t : ℝ) :
    |reparametrize b h t| < b ↔ |t| < b := by
  have hl : reparametrize b h (-b) = -b :=
    reparametrize_eq_self hb h (by rw [abs_neg,abs_of_pos hb])
  have hu : reparametrize b h b = b :=
    reparametrize_eq_self hb h (by rw [abs_of_pos hb])
  have hleft := (strictMono_reparametrize hb hh).lt_iff_lt (a := -b) (b := t)
  have hright := (strictMono_reparametrize hb hh).lt_iff_lt (a := t) (b := b)
  rw [hl] at hleft
  rw [hu] at hright
  rw [abs_lt,abs_lt]
  exact and_congr hleft hright

/-- The inverse also fixes every scalar outside the support band. -/
theorem homeomorph_symm_eq_self {b : ℝ} (hb : 0 < b) (h : ℝ) (hh : |h| < b)
    {t : ℝ} (ht : b ≤ |t|) : (homeomorph hb h hh).symm t = t := by
  apply (homeomorph hb h hh).injective
  rw [Homeomorph.apply_symm_apply,homeomorph_apply,reparametrize_eq_self hb h ht]

open Lean Elab Command in
run_cmd do
  for decl in #[``tent_lipschitz, ``displacement_lipschitz, ``homeomorph,
      ``homeomorph_apply, ``reparametrize_zero, ``reparametrize_eq_self,
      ``abs_displacement_le, ``hasCompactSupport_displacement, ``strictMono_reparametrize,
      ``reparametrize_lt_height_iff, ``height_lt_reparametrize_iff,
      ``reparametrize_le_height_iff, ``continuous_reparametrize,
      ``dist_reparametrize_height_le, ``dist_inverse_le, ``continuous_inverse,
      ``reparametrize_zero_height, ``abs_reparametrize_lt_iff, ``homeomorph_symm_eq_self] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.NormalGraphReparametrization

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic

/-! The standard local smoothing of an attachment along a closed face.
Normal to the rim there are two closed half-planes, joined on their
negative boundary rays. Taking a square root on each sheet identifies
this quotient with one closed half-plane. The positive rays remain
distinct boundary arcs. The coordinates along the rim are untouched. -/
noncomputable section
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSlitRim

abbrev Half := ℝ × Set.Ici (0 : ℝ)

inductive Glue : Half ⊕ Half → Half ⊕ Half → Prop
  | ray (s : ℝ) (hs : s ≤ 0) :
    Glue (.inl (s,⟨0,(le_refl (0:ℝ))⟩)) (.inr (s,⟨0,(le_refl (0:ℝ))⟩))

abbrev Slit := Quot Glue

def length (s t : ℝ) := Real.sqrt (s^2 + t^2)
def across (s t : ℝ) := Real.sqrt ((length s t + s)/2)
def inward (s t : ℝ) := Real.sqrt ((length s t - s)/2)

private theorem roots (s t : ℝ) (ht : 0 ≤ t) :
    (across s t)^2 - (inward s t)^2 = s ∧ 2 * across s t * inward s t = t := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ s^2 + t^2)
  have hn := Real.sqrt_nonneg (s^2+t^2)
  change (length s t)^2 = _ at h
  change 0 ≤ length s t at hn
  have hm : 0 ≤ (length s t - s)/2 := by nlinarith [sq_nonneg t]
  have hp : 0 ≤ (length s t + s)/2 := by nlinarith [sq_nonneg t]
  have hu : across s t ^ 2 = _ := Real.sq_sqrt hp
  have hv : inward s t ^ 2 = _ := Real.sq_sqrt hm
  have h2 : (2 * across s t * inward s t)^2 = t^2 := by
    calc _ = 4 * (across s t)^2 * (inward s t)^2 := by ring
         _ = _ := by rw [hu,hv]; nlinarith
  have u0 : 0 ≤ across s t := Real.sqrt_nonneg _
  have v0 : 0 ≤ inward s t := Real.sqrt_nonneg _
  exact ⟨by linarith,by nlinarith [mul_nonneg u0 v0]⟩

private theorem unfold_fold (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    across (x^2-y^2) (2*x*y) = x ∧ inward (x^2-y^2) (2*x*y) = y := by
  have l : length (x^2-y^2) (2*x*y) = x^2+y^2 := by
    unfold length
    rw [show (x^2-y^2)^2 + (2*x*y)^2 = (x^2+y^2)^2 by ring,Real.sqrt_sq (by positivity)]
  simp only [across,inward,l]
  constructor
  · rw [show (x^2+y^2+(x^2-y^2))/2=x^2 by ring,Real.sqrt_sq hx]
  · rw [show (x^2+y^2-(x^2-y^2))/2=y^2 by ring,Real.sqrt_sq hy]

def plus (p : Half) : Half :=
  (across p.1 p.2.val, ⟨inward p.1 p.2.val,Real.sqrt_nonneg _⟩)
def minus (p : Half) : Half := (-(plus p).1,(plus p).2)

private theorem plus_eq_minus (s : ℝ) (hs : s ≤ 0) :
    plus (s,⟨0,(le_refl (0:ℝ))⟩) = minus (s,⟨0,(le_refl (0:ℝ))⟩) := by
  have z : across s 0 = 0 := by
    simp [across,length,Real.sqrt_sq_eq_abs,abs_of_nonpos hs]
  exact Prod.ext (by change across s 0 = -(across s 0); rw [z,neg_zero]) rfl

def unfoldSlit : Slit → Half :=
  Quot.lift (Sum.elim plus minus) (fun _ _ h => by cases h with | ray s hs => exact plus_eq_minus s hs)

def foldPoint (p : Half) : Half :=
  (p.1^2 - p.2.val^2, ⟨2*|p.1| * p.2.val,by change 0 ≤ 2 * |p.1| * p.2.val; exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) p.2.property⟩)

def foldSlit (p : Half) : Slit :=
  if 0 ≤ p.1 then Quot.mk Glue (.inl (foldPoint p)) else Quot.mk Glue (.inr (foldPoint p))

private theorem seam_at_zero (p : Half) (h : p.1 = 0) :
    Quot.mk Glue (.inl (foldPoint p)) = Quot.mk Glue (.inr (foldPoint p)) := by
  have e : foldPoint p = (-p.2.val^2, ⟨0,(le_refl (0:ℝ))⟩) := by
    apply Prod.ext
    · simp [foldPoint,h]
    · apply Subtype.ext
      simp [foldPoint,h]
  rw [e]
  exact Quot.sound (.ray _ (by nlinarith [sq_nonneg p.2.val]))

theorem continuous_unfoldSlit : Continuous unfoldSlit := by
  apply continuous_quot_lift
  apply Continuous.sumElim
  · unfold plus across inward length
    fun_prop
  · unfold minus plus across inward length
    fun_prop

theorem continuous_foldSlit : Continuous foldSlit := by
  have cp : Continuous foldPoint := by unfold foldPoint; fun_prop
  exact (continuous_quot_mk.comp (continuous_inl.comp cp)).if_le
    (continuous_quot_mk.comp (continuous_inr.comp cp)) continuous_const continuous_fst
    (fun p h => seam_at_zero p h.symm)

private theorem fold_plus (p : Half) : foldPoint (plus p) = p := by
  have r := roots p.1 p.2.val p.2.property
  exact Prod.ext r.1 (Subtype.ext (by change 2*|across _ _| * inward _ _ = _; rw [abs_of_nonneg (show 0 ≤ across p.1 p.2.val from Real.sqrt_nonneg _)]; exact r.2))

private theorem fold_minus (p : Half) : foldPoint (minus p) = p := by
  have e : foldPoint (minus p) = foldPoint (plus p) := by
    apply Prod.ext
    · simp [foldPoint,minus]
    · apply Subtype.ext
      simp [foldPoint,minus]
  exact e.trans (fold_plus p)

theorem fold_unfold (q : Slit) : foldSlit (unfoldSlit q) = q := by
  induction q using Quot.inductionOn with
  | h q =>
    rcases q with p | p
    · change foldSlit (plus p) = _
      rw [foldSlit,ite_eq_left (show 0 ≤ (plus p).1 from Real.sqrt_nonneg _),fold_plus]
    · change foldSlit (minus p) = _
      by_cases h : 0 ≤ (minus p).1
      · have z : (minus p).1 = 0 := le_antisymm (neg_nonpos.mpr (Real.sqrt_nonneg _)) h
        rw [foldSlit,ite_eq_left h,seam_at_zero _ z,fold_minus]
      · rw [foldSlit,ite_eq_right h,fold_minus]

theorem unfold_foldSlit (p : Half) : unfoldSlit (foldSlit p) = p := by
  have r := unfold_fold |p.1| p.2.val (abs_nonneg _) p.2.property
  rw [sq_abs] at r
  by_cases h : 0 ≤ p.1
  · rw [foldSlit,ite_eq_left h]
    exact Prod.ext (r.1.trans (abs_of_nonneg h)) (Subtype.ext r.2)
  · rw [foldSlit,ite_eq_right h]
    exact Prod.ext (by change -(across (p.1^2-p.2.val^2) (2*|p.1| * p.2.val)) = _; rw [r.1,abs_of_neg (lt_of_not_ge h),neg_neg])
      (Subtype.ext r.2)

/-- The two sheets have a genuine common boundary chart at the tip of the slit. -/
def chart : Slit ≃ₜ Half where
  toFun := unfoldSlit
  invFun := foldSlit
  left_inv := fold_unfold
  right_inv := unfold_foldSlit
  continuous_toFun := continuous_unfoldSlit
  continuous_invFun := continuous_foldSlit

/-- In the product rim chart any change of tangential coordinates acts only
on the rim direction, including at the point where the two sheets split. -/
theorem chart_product_naturality {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (O : S ≃ₜ S') (p : S × Slit) :
    ((Homeomorph.refl S').prodCongr chart) ((O.prodCongr (Homeomorph.refl Slit)) p) =
    (O.prodCongr (Homeomorph.refl Half)) (((Homeomorph.refl S).prodCongr chart) p) := rfl

/-- A smooth formula in signed seam height wherever the inward square-root
coordinate is positive. It therefore includes the glued negative ray. -/
def seamTransition (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2/(2 * inward p.1 p.2), inward p.1 p.2)

/-- On the unglued side the other square-root coordinate is positive.
This formula extends smoothly through the boundary of an individual sheet. -/
def sheetTransition (p : ℝ × ℝ) : ℝ × ℝ :=
  (across p.1 p.2, p.2/(2 * across p.1 p.2))

private theorem contDiffAt_length {p : ℝ × ℝ} (h : p.1^2+p.2^2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => length q.1 q.2) p := by
  unfold length
  have sm : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1^2 + q.2^2) p := by fun_prop
  exact sm.sqrt h

theorem smooth_seamTransition {p : ℝ × ℝ} (h : 0 < length p.1 p.2 - p.1) :
    ContDiffAt ℝ ∞ seamTransition p := by
  have hn : p.1^2+p.2^2 ≠ 0 := by
    intro hz
    have h₁ : p.1 = 0 := by nlinarith [sq_nonneg p.2]
    unfold length at h
    rw [hz,Real.sqrt_zero,h₁] at h
    linarith
  have hv : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => inward q.1 q.2) p := by
    exact (((contDiffAt_length hn).sub contDiffAt_fst).div_const 2).sqrt (by positivity)
  have nz : inward p.1 p.2 ≠ 0 := (Real.sqrt_pos.2 (half_pos h)).ne'
  exact (contDiffAt_snd.div (contDiffAt_const.mul hv) (mul_ne_zero (by norm_num) nz)).prodMk hv

theorem smooth_sheetTransition {p : ℝ × ℝ} (h : 0 < length p.1 p.2 + p.1) :
    ContDiffAt ℝ ∞ sheetTransition p := by
  have hn : p.1^2+p.2^2 ≠ 0 := by
    intro hz
    have h₁ : p.1 = 0 := by nlinarith [sq_nonneg p.2]
    unfold length at h
    rw [hz,Real.sqrt_zero,h₁] at h
    linarith
  have hu : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => across q.1 q.2) p := by
    exact (((contDiffAt_length hn).add contDiffAt_fst).div_const 2).sqrt (by positivity)
  have nz : across p.1 p.2 ≠ 0 := (Real.sqrt_pos.2 (half_pos h)).ne'
  exact hu.prodMk (contDiffAt_snd.div (contDiffAt_const.mul hu) (mul_ne_zero (by norm_num) nz))

/-- Both sheets are described by the *same* smooth transition across
the glued part of the face. The input height is signed by sheet. -/
theorem seamTransition_agrees (p : Half) (hv : 0 < inward p.1 p.2.val) :
    seamTransition (p.1,p.2.val) = ((plus p).1,(plus p).2.val) ∧
    seamTransition (p.1,-p.2.val) = ((minus p).1,(minus p).2.val) := by
  have h := (roots p.1 p.2.val p.2.property).2
  have e : p.2.val / (2 * inward p.1 p.2.val) = across p.1 p.2.val :=
    (div_eq_iff (by positivity)).2 (by linarith)
  have even : inward p.1 (-p.2.val) = inward p.1 p.2.val := by simp [inward,length]
  exact ⟨Prod.ext e rfl,Prod.ext (by change (-_) / _ = -_; rw [even,neg_div,e]; rfl) even⟩

theorem sheetTransition_agrees (p : Half) (hu : 0 < across p.1 p.2.val) :
    sheetTransition (p.1,p.2.val) = ((plus p).1,(plus p).2.val) := by
  have h := (roots p.1 p.2.val p.2.property).2
  refine Prod.ext rfl ?_
  change p.2.val / (2 * across p.1 p.2.val) = inward p.1 p.2.val
  exact (div_eq_iff (by positivity)).2 (by linarith)

/-- The two transition charts cover every overlap with an ordinary
sheet chart. Only the rim itself needs the new boundary coordinate. -/
theorem transition_domains_cover {s t : ℝ} (p : (s,t) ≠ (0,0)) :
    0 < length s t - s ∨ 0 < length s t + s := by
  have pos : 0 < s^2+t^2 := by
    by_contra! h
    exact p (Prod.ext (by nlinarith [sq_nonneg t]) (by nlinarith [sq_nonneg s]))
  have hl : 0 < length s t := Real.sqrt_pos.2 pos
  by_cases hs : s ≤ 0
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- In the signed coordinates of either ordinary chart the inverse
transition is a single polynomial, including on the glued negative ray. -/
def squareCoordinates (p : ℝ × ℝ) : ℝ × ℝ := (p.1^2-p.2^2,2*p.1*p.2)

theorem smooth_squareCoordinates : ContDiff ℝ ∞ squareCoordinates := by
  unfold squareCoordinates
  fun_prop

theorem square_plus_minus (p : Half) :
    squareCoordinates ((plus p).1,(plus p).2.val) = (p.1,p.2.val) ∧
    squareCoordinates ((minus p).1,(minus p).2.val) = (p.1,-p.2.val) := by
  obtain ⟨h₁,h₂⟩ := roots p.1 p.2.val p.2.property
  refine ⟨Prod.ext h₁ h₂,?_⟩
  change ((-across p.1 p.2.val)^2 - (inward p.1 p.2.val)^2,
    2*(-across p.1 p.2.val)*inward p.1 p.2.val) = _
  exact Prod.ext (by simpa only [neg_sq] using h₁) (by linarith)
  
end ExtendibilityPaper.SectionNine.BridgeSlitRim
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSlitRim.chart,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.smooth_seamTransition,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.smooth_sheetTransition,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.seamTransition_agrees,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.sheetTransition_agrees,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.transition_domains_cover,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.smooth_squareCoordinates,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.square_plus_minus] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

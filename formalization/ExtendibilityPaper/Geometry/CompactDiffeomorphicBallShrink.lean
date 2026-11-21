import ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-! # Exact round shrinking of a diffeomorphic ball

An actual ambient diffeomorphism that is a positive scalar affine map near
zero turns a supported radial shrink into an actual isotopy with an exactly
round endpoint. One compact support and outer radius work before the final
size is chosen. Both forward and inverse families are jointly smooth.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink
open CompactFiberShrinkIsotopy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable (e : E ≃ₘ[ℝ] E) {k : ℝ} (hk : 0<k) (hk1 : k≤1)

/-- Conjugation of the proved actual radial diffeomorphism. -/
def isotopy (u : ℝ) : E ≃ₘ[ℝ] E :=
  (e.symm.trans (CompactRadialShrink.diffeomorph (factor_pos hk hk1 u)
    (factor_le_one hk1 u))).trans e

@[simp] theorem isotopy_apply (u : ℝ) (x : E) :
    isotopy e hk hk1 u x=e (CompactRadialShrink.radialMap (factor k u) (e.symm x)) := by
  change e (CompactRadialShrink.diffeomorph (factor_pos hk hk1 u)
    (factor_le_one hk1 u) (e.symm x))=_
  rw [CompactRadialShrink.diffeomorph_apply]

theorem contDiff_isotopy : ContDiff ℝ ∞ (fun p : ℝ×E => isotopy e hk hk1 p.1 p.2) := by
  simp only [isotopy_apply]
  exact e.contDiff.comp (CompactRadialShrink.contDiff_radialMap_joint.comp
    (((contDiff_factor k).comp contDiff_fst).prodMk (e.symm.contDiff.comp contDiff_snd)))

theorem contDiff_isotopy_inverse :
    ContDiff ℝ ∞ (fun p : ℝ×E => (isotopy e hk hk1 p.1).symm p.2) :=
  SmoothDiffeomorphFamilyInverse.contDiff_inverse_family _ (contDiff_isotopy e hk hk1)

@[simp] theorem isotopy_zero (x : E) : isotopy e hk hk1 0 x=x := by
  simp [isotopy_apply,CompactRadialShrink.radialMap,CompactRadialShrink.coefficient]

theorem isotopy_fixed (u : ℝ) {x : E} (hx : x∉e '' closedBall (0:E) 2) :
    isotopy e hk hk1 u x=x := by
  have hn : 2≤‖e.symm x‖ := by
    by_contra h
    apply hx
    exact ⟨e.symm x,by simpa only [mem_closedBall,dist_zero_right] using (lt_of_not_ge h).le,
      e.apply_symm_apply x⟩
  rw [isotopy_apply,CompactRadialShrink.radialMap_large _ hn,e.apply_symm_apply]

theorem isotopy_image_closedBall (u : ℝ) :
    isotopy e hk hk1 u '' (e '' closedBall (0:E) 1)=e '' closedBall (0:E) (factor k u) := by
  rw [image_image]
  have hf : (fun x => isotopy e hk hk1 u (e x)) =
      fun x => e (CompactRadialShrink.diffeomorph (factor_pos hk hk1 u) (factor_le_one hk1 u) x) := by
    funext x
    simp only [isotopy_apply,e.symm_apply_apply,CompactRadialShrink.diffeomorph_apply]
  rw [hf,← image_image,CompactRadialShrink.image_closedBall]

/-- The compact support, and hence its outer radius, is independent of the
shrink factor and time. -/
theorem exists_outerRadius (c : E) :
    ∃ B : ℝ, 0<B ∧ e '' closedBall (0:E) 2 ⊆ ball c B ∧
      ∀ (k : ℝ) (hk : 0<k) (hk1 : k≤1) (u : ℝ) (x : E),
        x∉ball c B → isotopy e hk hk1 u x=x := by
  obtain ⟨B,hB,hcover⟩ := ((isCompact_closedBall (0:E) 2).image e.continuous).isBounded.subset_ball_lt 0 c
  exact ⟨B,hB,hcover,fun _ hk hk1 u _ hx => isotopy_fixed e hk hk1 u (fun h => hx (hcover h))⟩

variable {c : E} {a s : ℝ} (hs : 0<s)
variable (he : ∀ x∈closedBall (0:E) a, e x=c+s•x) (hka : k≤a)

include hs he hka in
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The given affine formula is used only on the actual small ball. -/
theorem affine_image_closedBall : e '' closedBall (0:E) k=closedBall c (s*k) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [he x (closedBall_subset_closedBall hka hx)]
    have hx' : ‖x‖≤k := by simpa only [mem_closedBall,dist_zero_right] using hx
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg hs.le] using mul_le_mul_of_nonneg_left hx' hs.le
  · intro hy
    have hy' : ‖y-c‖≤s*k := by simpa only [mem_closedBall,dist_eq_norm] using hy
    have hx : ‖s⁻¹•(y-c)‖≤k := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      calc s⁻¹*‖y-c‖ ≤ s⁻¹*(s*k) := mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr hs.le)
           _ = k := by rw [← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
    refine ⟨s⁻¹•(y-c),by simpa only [mem_closedBall,dist_zero_right] using hx,?_⟩
    rw [he _ (closedBall_subset_closedBall hka (by
      simpa only [mem_closedBall,dist_zero_right] using hx)),
      smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    abel

include hs he hka in
/-- The terminal image is exactly a round closed ball, not just contained
in one. No global affine hypothesis on e is used. -/
theorem isotopy_one_image_closedBall :
    isotopy e hk hk1 1 '' (e '' closedBall (0:E) 1)=closedBall c (s*k) := by
  rw [isotopy_image_closedBall,factor_one]
  exact affine_image_closedBall e hs he hka

include hs he hka in
/-- The open-ball identity is the literal interior of the closed identity. -/
theorem isotopy_one_image_ball :
    isotopy e hk hk1 1 '' (e '' ball (0:E) 1)=ball c (s*k) := by
  have hi := congrArg interior (isotopy_one_image_closedBall e hk hk1 hs he hka)
  change interior ((isotopy e hk hk1 1).toHomeomorph ''
    (e.toHomeomorph '' closedBall (0:E) 1))=interior (closedBall c (s*k)) at hi
  rw [← (isotopy e hk hk1 1).toHomeomorph.image_interior,
    ← e.toHomeomorph.image_interior,interior_closedBall _ (by norm_num : (1:ℝ)≠0),
    interior_closedBall _ (mul_pos hs hk).ne'] at hi
  exact hi

include hs he in
/-- A fixed outer radius precedes every desired final size. All motions and
both smooth families are constructed from the one actual diffeomorphism. -/
theorem exists_arbitrarily_small_round_isotopy (ha : 0<a) :
    ∃ B : ℝ, 0<B ∧ e '' closedBall (0:E) 2 ⊆ ball c B ∧
      ∀ ε : ℝ, 0<ε →
      ∃ r : ℝ, 0<r ∧ r<ε ∧ ∃ H : ℝ→E ≃ₘ[ℝ] E,
        ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2) ∧
        (∀ x, H 0 x=x) ∧
        H 1 '' (e '' closedBall (0:E) 1)=closedBall c r ∧
        H 1 '' (e '' ball (0:E) 1)=ball c r ∧
        (∀ u x, x∉ball c B → H u x=x) := by
  obtain ⟨B,hB,hcover,hfixed⟩ := exists_outerRadius e c
  refine ⟨B,hB,hcover,?_⟩
  intro ε hε
  let k := min 1 (min a (ε/(2*s)))
  have hk : 0<k := lt_min (by norm_num) (lt_min ha (by positivity))
  have hk1 : k≤1 := min_le_left _ _
  have hka : k≤a := (min_le_right _ _).trans (min_le_left _ _)
  have hks : k≤ε/(2*s) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : s*k<ε := by
    have hh := (le_div_iff₀ (by positivity : 0<2*s)).mp hks
    nlinarith
  exact ⟨s*k,mul_pos hs hk,hsmall,isotopy e hk hk1,
    contDiff_isotopy e hk hk1,contDiff_isotopy_inverse e hk hk1,
    isotopy_zero e hk hk1,isotopy_one_image_closedBall e hk hk1 hs he hka,
    isotopy_one_image_ball e hk hk1 hs he hka,hfixed k hk hk1⟩

include hs he in
/-- The same construction retains its exact compact support, as well as a
fixed enclosing ball. This permits localization through an actual chart. -/
theorem exists_arbitrarily_small_round_isotopy_with_support (ha : 0<a) :
    ∃ B : ℝ, 0<B ∧ e '' closedBall (0:E) 2 ⊆ ball c B ∧
      ∀ ε : ℝ, 0<ε →
      ∃ r : ℝ, 0<r ∧ r<ε ∧ ∃ H : ℝ→E ≃ₘ[ℝ] E,
        ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2) ∧
        (∀ x, H 0 x=x) ∧
        H 1 '' (e '' closedBall (0:E) 1)=closedBall c r ∧
        H 1 '' (e '' ball (0:E) 1)=ball c r ∧
        (∀ u x, x∉ball c B → H u x=x) ∧
        (∀ u x, x∉e '' closedBall (0:E) 2 → H u x=x) := by
  obtain ⟨B,hB,hcover,hfixed⟩ := exists_outerRadius e c
  refine ⟨B,hB,hcover,?_⟩
  intro ε hε
  let k := min 1 (min a (ε/(2*s)))
  have hk : 0<k := lt_min (by norm_num) (lt_min ha (by positivity))
  have hk1 : k≤1 := min_le_left _ _
  have hka : k≤a := (min_le_right _ _).trans (min_le_left _ _)
  have hks : k≤ε/(2*s) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : s*k<ε := by
    have hh := (le_div_iff₀ (by positivity : 0<2*s)).mp hks
    nlinarith
  exact ⟨s*k,mul_pos hs hk,hsmall,isotopy e hk hk1,
    contDiff_isotopy e hk hk1,contDiff_isotopy_inverse e hk hk1,
    isotopy_zero e hk hk1,isotopy_one_image_closedBall e hk hk1 hs he hka,
    isotopy_one_image_ball e hk hk1 hs he hka,hfixed k hk hk1,
    fun u _ hx => isotopy_fixed e hk hk1 u hx⟩

end ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.isotopy,
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.isotopy_apply,
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.contDiff_isotopy,
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.contDiff_isotopy_inverse,
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.isotopy_zero,
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.isotopy_fixed,
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.isotopy_image_closedBall,
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.exists_outerRadius,
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.affine_image_closedBall,
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.isotopy_one_image_closedBall,
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.isotopy_one_image_ball,
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.exists_arbitrarily_small_round_isotopy,
      ``ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink.exists_arbitrarily_small_round_isotopy_with_support] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

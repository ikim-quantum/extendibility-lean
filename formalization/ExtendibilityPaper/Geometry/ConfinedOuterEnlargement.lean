import ExtendibilityPaper.Geometry.ConfinedDilationGeometry

/-!
# An actual outer enlargement fixing the inner geometry

Compose global dilation about `c` with the inverse terminal confined
dilation. The resulting smooth ambient diffeomorphism fixes the closed
core ball pointwise and is exactly global dilation beyond twice that
radius. Its large ball images and its cancellation with confined dilation
are literal identities, not deformation or clearance assumptions.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.ConfinedOuterEnlargement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The genuine positive dilation about an arbitrary physical center. -/
def centeredDilation (c : E) (s : ℝ) (hs : 0<s) : E ≃ₘ[ℝ] E :=
  (ConfinedDilation.frame c 1 zero_lt_one).symm.trans
    (ConfinedDilation.frame c s hs)

@[simp] theorem centeredDilation_apply (c : E) (s : ℝ) (hs : 0<s) (x : E) :
    centeredDilation c s hs x = c+s • (x-c) := by
  simp [centeredDilation]

@[simp] theorem centeredDilation_symm_apply (c : E) (s : ℝ) (hs : 0<s) (x : E) :
    (centeredDilation c s hs).symm x = c+s⁻¹ • (x-c) := by
  apply (centeredDilation c s hs).injective
  change centeredDilation c s hs ((centeredDilation c s hs).symm x)=
    centeredDilation c s hs (c+s⁻¹ • (x-c))
  rw [Diffeomorph.apply_symm_apply,centeredDilation_apply]
  simp [hs.ne']

theorem centeredDilation_dist_center (c : E) (s : ℝ) (hs : 0<s) (x : E) :
    dist (centeredDilation c s hs x) c = s*dist x c := by
  rw [centeredDilation_apply,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg hs.le,←dist_eq_norm]

variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable (c : E) {A s : ℝ} (hA : 0<A) (hs : 1≤s)

/-- The fixed core is canceled out of the global dilation. -/
def enlargement : E ≃ₘ[ℝ] E :=
  (centeredDilation c s (zero_lt_one.trans_le hs)).trans
    (ConfinedDilation.isotopy c hA hs 1).symm

theorem enlargement_apply (x : E) :
    enlargement c hA hs x =
      (ConfinedDilation.isotopy c hA hs 1).symm (c+s • (x-c)) := by
  simp [enlargement]

/-- Confined terminal dilation recovers the exact global similarity. -/
@[simp] theorem confined_comp_enlargement (x : E) :
    ConfinedDilation.isotopy c hA hs 1 (enlargement c hA hs x) = c+s • (x-c) := by
  rw [enlargement_apply,Diffeomorph.apply_symm_apply]

theorem enlargement_core {x : E} (hx : dist x c≤A) :
    enlargement c hA hs x=x := by
  apply (ConfinedDilation.isotopy c hA hs 1).injective
  change ConfinedDilation.isotopy c hA hs 1 (enlargement c hA hs x)=
    ConfinedDilation.isotopy c hA hs 1 x
  rw [confined_comp_enlargement,ConfinedDilation.isotopy_one_core c hA hs hx]

theorem enlargement_exterior {x : E} (hx : 2*A≤dist x c) :
    enlargement c hA hs x=c+s • (x-c) := by
  rw [enlargement_apply]
  apply ConfinedDilation.isotopy_symm_exterior
  have hd := centeredDilation_dist_center c s (zero_lt_one.trans_le hs) x
  rw [centeredDilation_apply] at hd
  rw [hd]
  nlinarith [mul_le_mul_of_nonneg_left hx (zero_le_one.trans hs)]

theorem enlargement_symm_core {x : E} (hx : dist x c≤A) :
    (enlargement c hA hs).symm x=x := by
  apply (enlargement c hA hs).injective
  change enlargement c hA hs ((enlargement c hA hs).symm x)=enlargement c hA hs x
  rw [Diffeomorph.apply_symm_apply,enlargement_core c hA hs hx]

theorem enlargement_symm_exterior {x : E} (hx : 2*(s*A)≤dist x c) :
    (enlargement c hA hs).symm x=c+s⁻¹ • (x-c) := by
  change (centeredDilation c s (zero_lt_one.trans_le hs)).symm
    (ConfinedDilation.isotopy c hA hs 1 x)=_
  rw [ConfinedDilation.isotopy_exterior c hA hs 1 hx,centeredDilation_symm_apply]

/-- The actual map has the identity germ at every strict core point. -/
theorem eventuallyEq_core {x : E} (hx : dist x c<A) :
    (enlargement c hA hs : E→E) =ᶠ[𝓝 x] id := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact enlargement_core c hA hs hy.le

/-- The exterior germ is affine with the exact global dilation factor. -/
theorem eventuallyEq_exterior {x : E} (hx : 2*A<dist x c) :
    (enlargement c hA hs : E→E) =ᶠ[𝓝 x]
      (fun y => (c-s • c)+s • y) := by
  filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx]
    with y hy
  change 2*A<dist y c at hy
  rw [enlargement_exterior c hA hs hy.le,smul_sub]
  abel

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem map_mem_iff_of_fixed_compl (e : E ≃ₘ[ℝ] E) {S : Set E}
    (hfix : ∀x∉S,e x=x) (x : E) : e x∈S ↔ x∈S := by
  constructor
  · intro hx
    by_contra hn
    exact hn (hfix x hn ▸ hx)
  · intro hx
    by_contra hn
    have he : e x=x := e.injective (hfix (e x) hn)
    exact hn (he.symm ▸ hx)

theorem enlargement_mem_closedBall_iff {L : ℝ} (hL : 2*A≤L) (x : E) :
    enlargement c hA hs x∈closedBall c (s*L) ↔ x∈closedBall c L := by
  have hspos : 0<s := zero_lt_one.trans_le hs
  change (ConfinedDilation.isotopy c hA hs 1).symm
    (centeredDilation c s hspos x)∈closedBall c (s*L) ↔ _
  rw [map_mem_iff_of_fixed_compl (ConfinedDilation.isotopy c hA hs 1).symm
    (fun y hy => ConfinedDilation.isotopy_symm_exterior c hA hs 1 (by
      have hy' : s*L<dist y c := lt_of_not_ge hy
      nlinarith [mul_le_mul_of_nonneg_left hL hspos.le]))]
  simp only [mem_closedBall,centeredDilation_dist_center,mul_le_mul_iff_right₀ hspos]

theorem enlargement_mem_ball_iff {L : ℝ} (hL : 2*A≤L) (x : E) :
    enlargement c hA hs x∈ball c (s*L) ↔ x∈ball c L := by
  have hspos : 0<s := zero_lt_one.trans_le hs
  change (ConfinedDilation.isotopy c hA hs 1).symm
    (centeredDilation c s hspos x)∈ball c (s*L) ↔ _
  rw [map_mem_iff_of_fixed_compl (ConfinedDilation.isotopy c hA hs 1).symm
    (fun y hy => ConfinedDilation.isotopy_symm_exterior c hA hs 1 (by
      have hy' : s*L≤dist y c := le_of_not_gt hy
      nlinarith [mul_le_mul_of_nonneg_left hL hspos.le]))]
  simp only [mem_ball,centeredDilation_dist_center,mul_lt_mul_iff_right₀ hspos]

theorem enlargement_mem_sphere_iff {L : ℝ} (hL : 2*A≤L) (x : E) :
    enlargement c hA hs x∈sphere c (s*L) ↔ x∈sphere c L := by
  rw [←closedBall_sdiff_ball,Set.mem_sdiff,enlargement_mem_closedBall_iff c hA hs hL,
    enlargement_mem_ball_iff c hA hs hL,←Set.mem_sdiff,closedBall_sdiff_ball]

theorem enlargement_image_closedBall {L : ℝ} (hL : 2*A≤L) :
    enlargement c hA hs '' closedBall c L=closedBall c (s*L) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (enlargement_mem_closedBall_iff c hA hs hL x).mpr hx
  · intro hy
    refine ⟨(enlargement c hA hs).symm y,?_,Diffeomorph.apply_symm_apply _ y⟩
    exact (enlargement_mem_closedBall_iff c hA hs hL _).mp (by simpa using hy)

theorem enlargement_image_ball {L : ℝ} (hL : 2*A≤L) :
    enlargement c hA hs '' ball c L=ball c (s*L) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (enlargement_mem_ball_iff c hA hs hL x).mpr hx
  · intro hy
    refine ⟨(enlargement c hA hs).symm y,?_,Diffeomorph.apply_symm_apply _ y⟩
    exact (enlargement_mem_ball_iff c hA hs hL _).mp (by simpa using hy)

theorem enlargement_image_sphere {L : ℝ} (hL : 2*A≤L) :
    enlargement c hA hs '' sphere c L=sphere c (s*L) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (enlargement_mem_sphere_iff c hA hs hL x).mpr hx
  · intro hy
    refine ⟨(enlargement c hA hs).symm y,?_,Diffeomorph.apply_symm_apply _ y⟩
    exact (enlargement_mem_sphere_iff c hA hs hL _).mp (by simpa using hy)

/-- Every prescribed core subset, including a closed hole or its strict
interior, is fixed pointwise and has exactly the same image. -/
theorem enlargement_eqOn_core_set {H : Set E} (hH : H⊆closedBall c A) :
    EqOn (enlargement c hA hs) id H := fun _ hx => enlargement_core c hA hs (hH hx)

theorem enlargement_image_core_set {H : Set E} (hH : H⊆closedBall c A) :
    enlargement c hA hs '' H=H := by
  simpa using (enlargement_eqOn_core_set c hA hs hH).image_eq

theorem enlargement_preimage_core_set {H : Set E} (hH : H⊆closedBall c A) :
    enlargement c hA hs ⁻¹' H=H := by
  ext x
  change enlargement c hA hs x∈H ↔ x∈H
  constructor
  · intro hx
    have he : enlargement c hA hs x=x :=
      (enlargement c hA hs).injective (enlargement_core c hA hs (hH hx))
    exact he ▸ hx
  · intro hx
    rw [enlargement_core c hA hs (hH hx)]
    exact hx

/-- In particular the strict hole, including arbitrarily irregular holes,
is unchanged; the statement is about the literal original subset. -/
theorem enlargement_image_interior_core_set {H : Set E} (hH : H⊆closedBall c A) :
    enlargement c hA hs '' interior H=interior H :=
  enlargement_image_core_set c hA hs (interior_subset.trans hH)

/-- The actual closed holed ball changes only its outer radius. -/
theorem enlargement_image_closedBall_sdiff {L : ℝ} (hL : 2*A≤L)
    {H : Set E} (hH : H⊆closedBall c A) :
    enlargement c hA hs '' (closedBall c L \ H)=closedBall c (s*L) \ H := by
  rw [Set.image_sdiff (show Function.Injective (enlargement c hA hs) from
      (enlargement c hA hs).injective),enlargement_image_closedBall c hA hs hL,
    enlargement_image_core_set c hA hs hH]

/-- The strict outer and hole conventions are both retained exactly. -/
theorem enlargement_image_ball_sdiff {L : ℝ} (hL : 2*A≤L)
    {H : Set E} (hH : H⊆closedBall c A) :
    enlargement c hA hs '' (ball c L \ H)=ball c (s*L) \ H := by
  rw [Set.image_sdiff (show Function.Injective (enlargement c hA hs) from
      (enlargement c hA hs).injective),enlargement_image_ball c hA hs hL,
    enlargement_image_core_set c hA hs hH]

open Lean Elab Command in
run_cmd do
  for decl in #[``centeredDilation, ``centeredDilation_apply, ``centeredDilation_symm_apply,
      ``centeredDilation_dist_center, ``enlargement, ``confined_comp_enlargement,
      ``enlargement_core, ``enlargement_exterior, ``enlargement_symm_core,
      ``enlargement_symm_exterior, ``eventuallyEq_core, ``eventuallyEq_exterior,
      ``enlargement_mem_closedBall_iff, ``enlargement_mem_ball_iff,
      ``enlargement_mem_sphere_iff, ``enlargement_image_closedBall,
      ``enlargement_image_ball, ``enlargement_image_sphere,
      ``enlargement_eqOn_core_set, ``enlargement_image_core_set,
      ``enlargement_preimage_core_set, ``enlargement_image_interior_core_set,
      ``enlargement_image_closedBall_sdiff, ``enlargement_image_ball_sdiff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.ConfinedOuterEnlargement

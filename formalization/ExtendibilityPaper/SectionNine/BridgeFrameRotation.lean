import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth orthogonal frame loop acts on a round attachment by an ambient
isotopy. The moving annulus rotates rigidly as a parametrized shell. Across
the radial collar the frame traverses the given loop, and the exterior stays
fixed. Applying the isotopy to the entire source gives agreement on material
attachment neighborhoods even for an immersed tube with other sheets. -/
noncomputable section
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two levels are squared distances from the attachment center. -/
def weight (a b r : ℝ) := Real.smoothTransition ((b-r)/(b-a))

theorem weight_inner {a b r : ℝ} (hab : a<b) (hr : r≤a) : weight a b r=1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))

theorem weight_outer {a b r : ℝ} (hab : a<b) (hr : b≤r) : weight a b r=0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_nonneg.mpr hab.le))

variable (R : ℝ → E ≃ₗᵢ[ℝ] E) (c : E) (a b : ℝ)

/-- The ambient action interpolates the frame parameter in the radial direction. -/
def rotate (t : ℝ) (x : E) : E :=
  c + R (t * weight a b (‖x-c‖^2)) (x-c)

@[simp] theorem radius_rotate (t : ℝ) (x : E) :
    ‖rotate R c a b t x-c‖=‖x-c‖ := by simp only [rotate,add_sub_cancel_left,LinearIsometryEquiv.norm_map]

theorem inverse_rotate (t : ℝ) (x : E) :
    rotate (fun u => (R u).symm) c a b t (rotate R c a b t x)=x := by
  simp only [rotate,add_sub_cancel_left,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.symm_apply_apply,add_sub_cancel]

theorem rotate_inverse (t : ℝ) (x : E) :
    rotate R c a b t (rotate (fun u => (R u).symm) c a b t x)=x := by
  simp only [rotate,add_sub_cancel_left,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.apply_symm_apply,add_sub_cancel]

theorem contDiff_rotate (hR : ContDiff ℝ ∞ (fun u => (R u : E →L[ℝ] E))) :
    ContDiff ℝ ∞ (fun z : ℝ × E => rotate R c a b z.1 z.2) := by
  let v (z : ℝ × E) := z.2-c
  have hv : ContDiff ℝ ∞ v := contDiff_snd.sub contDiff_const
  have hw : ContDiff ℝ ∞ (fun z => weight a b (‖v z‖^2)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (hv.norm_sq ℝ)).div_const _)
  exact contDiff_const.add ((hR.comp (contDiff_fst.mul hw)).clm_apply hv)

variable [CompleteSpace E]

theorem contDiff_inverseFrame (hR : ContDiff ℝ ∞ (fun u => (R u : E →L[ℝ] E))) :
    ContDiff ℝ ∞ (fun u => ((R u).symm : E →L[ℝ] E)) := by
  simp_rw [← LinearIsometryEquiv.adjoint_eq_symm]
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).toContinuousLinearEquiv.contDiff.comp hR

/-- The inverse uses the inverse orthogonal frame at the same radius. -/
def rotation (hR : ContDiff ℝ ∞ (fun u => (R u : E →L[ℝ] E))) (t : ℝ) : E ≃ₘ[ℝ] E where
  toFun := rotate R c a b t
  invFun := rotate (fun u => (R u).symm) c a b t
  left_inv := inverse_rotate R c a b t
  right_inv := rotate_inverse R c a b t
  contMDiff_toFun := ((contDiff_rotate R c a b hR).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((contDiff_rotate _ c a b (contDiff_inverseFrame R hR)).comp
    (contDiff_const.prodMk contDiff_id)).contMDiff

variable (hR : ContDiff ℝ ∞ (fun u => (R u : E →L[ℝ] E)))
  (h₀ : R 0=LinearIsometryEquiv.refl ℝ E)

include h₀ in
theorem rotation_zero (x : E) : rotation R c a b hR 0 x=x := by
  change rotate R c a b 0 x=x
  simp [rotate,h₀]

theorem rotation_inner (hab : a<b) (t : ℝ) {x : E} (hx : ‖x-c‖^2≤a) :
    rotation R c a b hR t x = c + R t (x-c) := by
  change rotate R c a b t x=_
  simp [rotate,weight_inner hab hx]

include h₀ in
theorem rotation_outer (hab : a<b) (t : ℝ) {x : E} (hx : b≤‖x-c‖^2) :
    rotation R c a b hR t x = x := by
  change rotate R c a b t x=x
  simp [rotate,weight_outer hab hx,h₀]

/-- Every radial set is invariant, including the outer ball and every
concentric readout shell, with no loss of clearance to a stationary end. -/
theorem image_radial (t : ℝ) (S : Set ℝ) :
    rotation R c a b hR t '' {x | ‖x-c‖∈S} = {x | ‖x-c‖∈S} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change ‖rotate R c a b t x-c‖∈S
    rwa [radius_rotate]
  · intro hy
    obtain ⟨x,rfl⟩ := (rotation R c a b hR t).surjective y
    refine ⟨x,?_,rfl⟩
    change ‖rotate R c a b t x-c‖∈S at hy
    rwa [radius_rotate] at hy

/-- At time one the frame is read along the physical radial collar. -/
theorem terminal_twist (x : E) :
    rotation R c a b hR 1 x = c + R (weight a b (‖x-c‖^2)) (x-c) := by
  change rotate R c a b 1 x=_
  simp [rotate]

section Bridge
open Geometry
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable (f : ImmersedRegion d M N)
variable (Q : ℝ → Ambient d ≃ₗᵢ[ℝ] Ambient d) (p : Ambient d)
  (hQ : ContDiff ℝ ∞ (fun u => (Q u : Ambient d →L[ℝ] Ambient d)))

/-- The regular homotopy acts on the fixed material bridge. Running time
from one to zero removes its prescribed collar twist. -/
def untwist (t : ℝ) : ImmersedRegion d M N :=
  f.postcompose (rotation Q p a b hQ (1-t))

theorem smooth_untwist :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : ℝ × M => (untwist a b f Q p hQ z.1).map z.2) := by
  apply f.contMDiff_postcompose_family (fun t : ℝ => rotation Q p a b hQ (1-t))
  exact (contDiff_rotate Q p a b hQ).comp
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)

theorem untwist_start (x : M) :
    (untwist a b f Q p hQ 0).map x =
      p + Q (weight a b (‖f.map x-p‖^2)) (f.map x-p) := by
  change rotation Q p a b hQ (1-0) (f.map x) = _
  rw [sub_zero,terminal_twist]

theorem untwist_end (hQ₀ : Q 0=LinearIsometryEquiv.refl ℝ _) (x : M) :
    (untwist a b f Q p hQ 1).map x = f.map x := by
  change rotation Q p a b hQ (1-1) (f.map x)=f.map x
  rw [sub_self,rotation_zero Q p a b hQ hQ₀]

/-- Every material point in the moving attachment, including a whole collar
when it lies in the inner ball, traces the same rigid rotation. -/
theorem untwist_attachment (hab : a<b) (t : ℝ) (x : M) (hx : ‖f.map x-p‖^2≤a) :
    (untwist a b f Q p hQ t).map x = p + Q (1-t) (f.map x-p) :=
  rotation_inner Q p a b hQ hab _ hx

/-- On the fixed attachment every material point stays fixed; the rotating
attachment also comes back pointwise when the prescribed frame is a loop. -/
theorem untwist_marked_ends (hab : a<b)
    (hQ₀ : Q 0=LinearIsometryEquiv.refl ℝ _) (hQ₁ : Q 1=LinearIsometryEquiv.refl ℝ _)
    (A B : Set M) (hA : ∀ x∈A, ‖f.map x-p‖^2 ≤ a)
    (hB : ∀ x∈B, b ≤ ‖f.map x-p‖^2) :
    (∀ t x, x∈B → (untwist a b f Q p hQ t).map x=f.map x) ∧
    (∀ x∈A, (untwist a b f Q p hQ 0).map x=f.map x) ∧
    ∀ t x, x∈A → (untwist a b f Q p hQ t).map x=p+Q (1-t) (f.map x-p) := by
  refine ⟨fun t x hx => rotation_outer Q p a b hQ hQ₀ hab _ (hB x hx), ?_,
    fun t x hx => untwist_attachment a b f Q p hQ hab t x (hA x hx)⟩
  intro x hx
  rw [untwist_attachment a b f Q p hQ hab 0 x (hA x hx),sub_zero,hQ₁]
  simp

end Bridge
end ExtendibilityPaper.SectionNine.BridgeFrame

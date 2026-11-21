import ExtendibilityPaper.SectionNine.BridgeFrameSphereRotation
import ExtendibilityPaper.Geometry.SmoothDiskSimilarityRecipe

/-! Actual similarity paths carrying round shells, their whole fillings,
and a designated inner attachment center along prescribed positive radii
and center paths. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ}

structure RoundMarkedEnd (d : ℕ) where
  center : Ambient d
  radius : ℝ
  positive : 0<radius
  mark : Ambient d
  at_inner : dist mark center=radius/2

namespace RoundMarkedEnd
variable (e e' : RoundMarkedEnd d)

def filled := closedBall e.center e.radius
def shell := e.filled \ ball e.center (e.radius/2)

/-- Given a smooth path of desired centers and radii, it lifts to a
smooth spatial similarity that matches the marked inner point at the end. -/
theorem transport (hd : 2≤d) (c : ℝ → Ambient d) (r : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (hr : ContDiff ℝ ∞ r) (hp : ∀ t, 0<r t) (hc₀ : c 0=e.center) (hc₁ : c 1=e'.center)
    (hr₀ : r 0=e.radius) (hr₁ : r 1=e'.radius) :
    ∃ H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d, ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) ∧
      (∀ x, H 0 x=x) ∧ H 1 e.mark=e'.mark ∧
      (∀ t, H t '' e.filled=closedBall (c t) (r t)) ∧
      ∀ t, H t '' e.shell=closedBall (c t) (r t) \ ball (c t) (r t/2) := by
  let unit (b : RoundMarkedEnd d) := b.radius⁻¹ • (b.mark-b.center)
  have hunit (b : RoundMarkedEnd d) : ‖unit b‖=1/2 := by
    rw [show ‖unit b‖=‖b.radius⁻¹‖*‖b.mark-b.center‖ from norm_smul ..,
      ←dist_eq_norm,b.at_inner,Real.norm_of_nonneg (inv_nonneg.mpr b.positive.le)]
    field_simp [b.positive.ne']
  obtain ⟨A,hA,hA₀,hA₁⟩ := smooth_sphere_rotation (E:=Ambient d) (by simpa [Ambient] using hd)
    (unit e) (unit e') ((hunit e).trans (hunit e').symm)
  let k (t : ℝ) := r t/e.radius
  have hk (t : ℝ) : 0<k t := div_pos (hp _) e.positive
  have hks : ContDiff ℝ ∞ k := hr.div_const _
  let a (t : ℝ) := c t-k t • A t e.center
  let H (t : ℝ) := ambientSimilarity (a t) (k t) (hk t) (A t)
  have hH (t : ℝ) (x : Ambient d) : H t x=c t+k t • A t (x-e.center) := by
    change c t-k t • A t e.center+k t • A t x=_
    rw [map_sub,smul_sub]; abel
  have cent (t : ℝ) : H t e.center=c t := by simp [hH]
  have hdist (t : ℝ) (x : Ambient d) : dist (H t x) (c t)=k t*dist x e.center := by
    rw [←cent t]
    exact ambientSimilarity_dist _ _ _ _ _ _
  have hrk (t : ℝ) : r t=k t*e.radius := (div_mul_cancel₀ _ e.positive.ne').symm
  have hi (t : ℝ) : Injective (H t : Ambient d → Ambient d) := (H t).injective
  have hb (t : ℝ) : H t '' e.filled=closedBall (c t) (r t) := by
    ext y
    obtain ⟨x,rfl⟩ := (H t).surjective y
    refine (hi t).mem_set_image.trans ?_
    change dist x e.center≤e.radius ↔ dist (H t x) (c t)≤r t
    rw [hdist,hrk t,mul_le_mul_iff_right₀ (hk t)]
  refine ⟨H,?_,?_,?_,hb,?_⟩
  · simp only [hH]
    exact (hc.comp contDiff_fst).add ((hks.comp contDiff_fst).smul (hA.comp
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))))
  · intro x
    simp [hH,hc₀,k,hr₀,e.positive.ne',hA₀]
  · rw [hH,hc₁]
    have h := congrArg (fun x : Ambient d => e'.radius • x) hA₁
    simp only [unit,map_smul,smul_smul] at h
    rw [mul_inv_cancel₀ e'.positive.ne',one_smul] at h
    dsimp only [k]
    rw [hr₁,div_eq_mul_inv,h]
    abel
  · intro t
    rw [shell,image_sdiff (hi t),hb]
    congr 1
    ext y
    obtain ⟨x,rfl⟩ := (H t).surjective y
    refine (hi t).mem_set_image.trans ?_
    change dist x e.center<e.radius/2 ↔ dist (H t x) (c t)<r t/2
    rw [hdist,hrk t,mul_div_assoc,mul_lt_mul_iff_right₀ (hk t)]

end RoundMarkedEnd
end ExtendibilityPaper.SectionNine.BridgeFrame

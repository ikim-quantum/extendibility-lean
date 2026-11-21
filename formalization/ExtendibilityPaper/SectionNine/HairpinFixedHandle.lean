import ExtendibilityPaper.SectionNine.HairpinHandleBuffer
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryUniformModel

/-! Fix one full normalized handle before choosing the physical scale. Its
dilation into the actual shortened state carries any prescribed metric
buffer, uniformly over all arm lengths. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder Geometry MovingAnnuli Set Metric Real
variable {d : ℕ}

def handleDomain (d : ℕ) (K q w : ℝ) : Set (Hairpin.Ambient d) :=
  {x | x 0∈Icc (portParameter K q 0 true) (portParameter K q 0 false) ∧ ‖transverse d x‖≤w}

private theorem core_axial_lower {K q : ℝ} (hK : 1≤K) (hq : 0<q) {w : ℝ}
    {x : Hairpin.Ambient d} (hx : x∈handleDomain d K q w) :
    -(K+10)≤(Hairpin.core d (3/4) q (x 0)) 0 := by
  let V := 2+((3/4:ℝ)+K+10-0)/q
  have hp : 0≤V := by dsimp [V]; linarith [div_nonneg (by linarith : (0:ℝ)≤3/4+K+10-0) hq.le]
  have hb : |x 0|≤√V := abs_le.mpr ⟨hx.1.1,hx.1.2⟩
  have hh := (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mpr hb
  rw [sq_abs,sq_sqrt hp] at hh
  have he : (3/4:ℝ)+q*(2-V)= -(K+10) := by dsimp [V]; field_simp; ring
  rw [←he,Hairpin.core,plane_zero]
  linarith [mul_le_mul_of_nonneg_left hh hq.le]

private theorem scale_core (d : ℕ) (s q t : ℝ) :
    Hairpin.core d (3*(s/4)) (s*q) t=s • Hairpin.core d (3/4) q t := by
  unfold Hairpin.core plane
  simp only [smul_add,smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- For this fixed model the whole ball has a lift on one arm with its
correct material label, or lies in the distal physical tube. -/
def CarriesHandleBall (M : PhysicalModel d) {len : ℝ} (hl : 0≤len)
    (F : UniformFinger d M.R M.ε (terminalLength (4*M.W) M.K len)
      (terminalLength_nonneg (mul_pos (by norm_num) M.positive) M.bound hl))
    (H : AmbientSpinSystem (Hairpin.Ambient d)) (x : Hairpin.Ambient d) (ρ : ℝ) : Prop :=
  let s := 4*M.W
  have hs : 0<s := by dsimp [s]; linarith [M.positive]
  let S := retainedSource hs M.bound hl F (r:=M.rad) H
  let Q := retainedArms hs M.bound hl F (r:=M.rad)
  let T := Retraction.finalTube d M.rad (s/4) (advance d)
  (∃ i : Bool, ∀ y∈closedBall x ρ, ∃ p : proximal S Q T (3*s/16), S.map p.val=y ∧
    ∃ z : RoundBall.Source (d+2), p.val.val=pairOccurrence (coreOccurrence d) (1,MaterialSum.tag i z)) ∨
  closedBall x ρ ⊆ distal T (s/16)

universe u
theorem exists_fixed_buffered_handle (d : ℕ) {wmax : ℝ} (hmax : 0<wmax) :
    ∃ K q w : ℝ, 1≤K ∧ K+2<q ∧ 0<w ∧ w≤wmax ∧
      InjOn (handleChart d (3/4) q) (handleDomain d K q w) ∧
      (∀ x∈handleDomain d K q w, Function.Injective (fderiv ℝ (handleChart d (3/4) q) x)) ∧
      ∀ (ρ Wmin : ℝ), ∃ M : PhysicalModel.{u} d, Wmin≤M.W ∧ M.K=K ∧ M.rad=(4*M.W)*q ∧
        ∀ {len} (hl : 0≤len)
          (F : UniformFinger d M.R M.ε (terminalLength (4*M.W) M.K len)
            (terminalLength_nonneg (mul_pos (by norm_num) M.positive) M.bound hl))
          (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)),
          ∀ x∈handleDomain d K q w,
            CarriesHandleBall M hl F H ((4*M.W) • handleChart d (3/4) q x) ρ := by
  obtain ⟨K,q,hK,hq,physical⟩ := exists_physical_model_fixed_shape.{u} d
  have hq₀ : 0<q := by linarith
  obtain ⟨w,hw,hi,hclose⟩ := exists_embedded_handle (d:=d) (3/4) hq₀
    (portParameter K q 0 true) (portParameter K q 0 false) (η:=1/128) (by norm_num)
  have hsub : handleDomain d K q (min w wmax)⊆handleDomain d K q w :=
    fun _ hx => ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
  refine ⟨K,q,min w wmax,hK,hq,lt_min hw hmax,min_le_right _ _,hi.mono hsub,
    fun x hx => (hclose x (hsub hx)).1,?_⟩
  intro ρ Wmin
  obtain ⟨M,hW,hMK,hMq⟩ := physical (max Wmin (32*ρ))
  refine ⟨M,(le_max_left _ _).trans hW,hMK,hMq,?_⟩
  intro len hl F H x hx
  let s := 4*M.W
  have hs : 0<s := by dsimp [s]; linarith [M.positive]
  have hr : s/8<M.rad := by rw [hMq]; change s/8<s*q; nlinarith [mul_pos hs (show 0<q-1/8 by linarith)]
  have hcore : Hairpin.core d (3*(s/4)) M.rad (x 0)=s • Hairpin.core d (3/4) q (x 0) := by
    rw [hMq]; exact scale_core d s q _
  apply handle_ball_in_parent hs M.bound hl F H (advance_bounds d).1.le hr
    (t:=x 0) (η:=s/128)
  · rw [hcore,hMK]
    change -s*(K+10)≤s*((Hairpin.core d (3/4) q (x 0)) 0)
    linarith [mul_le_mul_of_nonneg_left (core_axial_lower hK hq₀ hx) hs.le]
  · dsimp [s]; linarith [(le_max_right _ _).trans hW,M.positive]
  · dsimp [s]; linarith [(le_max_right _ _).trans hW,M.wide,(advance_bounds d).2]
  · rw [hcore,dist_smul₀,Real.norm_eq_abs,abs_of_pos hs]
    linarith [mul_le_mul_of_nonneg_left (hclose x (hsub hx)).2.le hs.le]

end ExtendibilityPaper.SectionNine.HairpinJoin

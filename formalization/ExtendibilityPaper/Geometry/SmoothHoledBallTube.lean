import ExtendibilityPaper.Geometry.SmoothHoledBallBoundary
import ExtendibilityPaper.Geometry.NormalTubeMetric
import ExtendibilityPaper.Geometry.WorkingCollarLocal

/-!
# The actual normal tube of a smooth holed ball

The inner tube reverses the hole's normal coordinate. The outer sphere's
tube is radially injective. A physical separation of twice the open tube
radius excludes collisions between the two components.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothHoledBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The unit radial vector of a literal sphere. -/
theorem norm_sphere_normal {c : E} {L : ℝ} (hL : 0 < L) (z : sphere c L) :
    ‖L⁻¹ • (z.val-c)‖ = 1 := by
  have hn : ‖z.val-c‖ = L := by simpa only [mem_sphere,dist_eq_norm] using z.property
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le),hn,inv_mul_cancel₀ hL.ne']

omit [CompleteSpace E] in
/-- Centered sphere offsets have their exact positive radial magnitude. -/
theorem sphere_normalMap_norm {c : E} {L : ℝ} (hL : 0 < L)
    (z : sphere c L) (t : ℝ) (ht : 0 ≤ L+t) :
    ‖NormalTube.normalMap (fun x : sphere c L => x.val)
      (fun x => L⁻¹ • (x.val-c)) (z,t)-c‖ = L+t := by
  have he : NormalTube.normalMap (fun x : sphere c L => x.val)
      (fun x => L⁻¹ • (x.val-c)) (z,t)-c = (L+t) • (L⁻¹ • (z.val-c)) := by
    rw [add_smul,smul_smul,mul_inv_cancel₀ hL.ne',one_smul]
    simp only [NormalTube.normalMap]
    abel
  rw [he,norm_smul,Real.norm_of_nonneg ht,norm_sphere_normal hL,mul_one]

omit [CompleteSpace E] in
/-- The sphere's genuine radial normal tube is injective before its center. -/
theorem sphere_normalMap_injOn {c : E} {L r : ℝ} (hL : 0 < L) (hrL : r ≤ L) :
    InjOn (NormalTube.normalMap (fun x : sphere c L => x.val)
      (fun x => L⁻¹ • (x.val-c))) (univ ×ˢ Ioo (-r) r) := by
  rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ he
  have htp : 0 < L+t := by linarith [ht.1]
  have hsp : 0 < L+s := by linarith [hs.1]
  have hts : t = s := by
    have hn := congrArg (fun z : E => ‖z-c‖) he
    rw [sphere_normalMap_norm hL x t htp.le,sphere_normalMap_norm hL y s hsp.le] at hn
    linarith
  subst s
  have hscaled : (1+t*L⁻¹) • (x.val-c) = (1+t*L⁻¹) • (y.val-c) := by
    have hh := congrArg (fun z : E => z-c) he
    simpa only [NormalTube.normalMap,add_smul,one_smul,smul_smul,add_sub_right_comm] using hh
  have hcoef : 0 < 1+t*L⁻¹ := by
    have hp : 0 < (L+t)*L⁻¹ := mul_pos htp (inv_pos.mpr hL)
    simpa only [add_mul,mul_inv_cancel₀ hL.ne'] using hp
  have hxy : x = y := by
    apply Subtype.ext
    exact sub_left_injective (smul_right_injective (M := E) hcoef.ne' hscaled)
  exact Prod.ext hxy rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The buffered inner set is at physical distance at least 2r from the sphere. -/
theorem inner_sphere_separated {g : E → ℝ} {w L r : ℝ} {c : E}
    (hdepth : {z | g z = w} ⊆ closedBall c (L-2*r))
    {x y : E} (hx : g x = w) (hy : y ∈ sphere c L) : 2*r ≤ dist x y := by
  have hinner : dist x c ≤ L-2*r := hdepth hx
  have houter : dist y c = L := hy
  have htri := dist_triangle y x c
  rw [dist_comm y x,houter] at htri
  linarith

omit [CompleteSpace E] in
/-- A collision of unit-normal offsets in the open radius-r strips forces
base points to be closer than 2r. -/
theorem normal_collision_dist_lt {x y nx ny : E} {t s r : ℝ}
    (hnx : ‖nx‖ = 1) (hny : ‖ny‖ = 1) (ht : |t| < r) (hs : |s| < r)
    (he : x+t • nx = y+s • ny) : dist x y < 2*r := by
  have hx : dist x (x+t • nx) = |t| := by
    rw [dist_comm]
    simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,hnx,mul_one,Real.norm_eq_abs]
  have hy : dist (x+t • nx) y = |s| := by
    rw [he]
    simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,hny,mul_one,Real.norm_eq_abs]
  have hh := dist_triangle x (x+t • nx) y
  rw [hx,hy] at hh
  linarith

/-- Global tube injectivity for the literal product zero level follows from
the actual hole tube and the geometric buffer to the outer sphere. -/
theorem normalMap_injOn {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {w L r : ℝ} {c : E} (hL : 0 < L) (hhole : {z | g z ≤ w} ⊆ ball c L)
    (hreg : ∀ z : {z : E | g z = w}, 0 < ‖fderiv ℝ g z.val‖)
    (_hr : 0 < r) (hrL : r ≤ L)
    (hdepth : {z | g z = w} ⊆ closedBall c (L-2*r))
    (hInnerTube : InjOn (NormalTube.normalMap (fun z : {z : E | g z = w} => z.val)
      (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioo (-r) r)) :
    InjOn (NormalTube.normalMap (fun z : {z : E | definingFunction g w c L z = 0} => z.val)
      (fun z => SmoothLevel.normal (definingFunction g w c L) z.val))
      (univ ×ˢ Ioo (-r) r) := by
  rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ he
  have hx : x.val ∈ {z | g z = w} ∪ sphere c L := by
    rw [← zero_level_eq hL]
    exact x.property
  have hy : y.val ∈ {z | g z = w} ∪ sphere c L := by
    rw [← zero_level_eq hL]
    exact y.property
  have hnear : dist x.val y.val < 2*r := normal_collision_dist_lt
    (SmoothLevel.norm_normal _ (norm_fderiv_pos_zero hg hL hhole hreg x))
    (SmoothLevel.norm_normal _ (norm_fderiv_pos_zero hg hL hhole hreg y))
    (abs_lt.mpr ht) (abs_lt.mpr hs) he
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have he' : NormalTube.normalMap (fun z : {z : E | g z = w} => z.val)
        (fun z => SmoothLevel.normal g z.val) (⟨x.val,hx⟩,-t) =
      NormalTube.normalMap (fun z : {z : E | g z = w} => z.val)
        (fun z => SmoothLevel.normal g z.val) (⟨y.val,hy⟩,-s) := by
      simpa only [NormalTube.normalMap,normal_inner hg hL hhole hx,
        normal_inner hg hL hhole hy,smul_neg,neg_smul] using he
    have heq := hInnerTube (x₁ := (⟨x.val,hx⟩,-t)) (x₂ := (⟨y.val,hy⟩,-s))
      ⟨mem_univ _,by constructor <;> linarith [ht.1,ht.2]⟩
      ⟨mem_univ _,by constructor <;> linarith [hs.1,hs.2]⟩ he'
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : {z : E | g z = w} × ℝ => z.1.val) heq
    · have hts := congrArg Prod.snd heq
      exact neg_injective hts
  · exact (not_lt_of_ge (inner_sphere_separated hdepth hx hy) hnear).elim
  · have hfar := inner_sphere_separated hdepth hy hx
    rw [dist_comm] at hfar
    exact (not_lt_of_ge hfar hnear).elim
  · have he' : NormalTube.normalMap (fun z : sphere c L => z.val)
        (fun z => L⁻¹ • (z.val-c)) (⟨x.val,hx⟩,t) =
      NormalTube.normalMap (fun z : sphere c L => z.val)
        (fun z => L⁻¹ • (z.val-c)) (⟨y.val,hy⟩,s) := by
      simpa only [NormalTube.normalMap,normal_outer hg hL hhole hx,
        normal_outer hg hL hhole hy] using he
    have heq := sphere_normalMap_injOn hL hrL
      (x₁ := (⟨x.val,hx⟩,t)) (x₂ := (⟨y.val,hy⟩,s)) ⟨mem_univ _,ht⟩ ⟨mem_univ _,hs⟩ he'
    exact Prod.ext (Subtype.ext (congrArg (fun z : sphere c L × ℝ => z.1.val) heq))
      (congrArg (fun z : sphere c L × ℝ => z.2) heq)

section Euclidean
variable {d : ℕ} [NeZero d] {g : Ambient d → ℝ} {w L r : ℝ} {c : Ambient d}

/-- The preceding injection is exactly that of the actual constructed region
and its actual smooth normal field. -/
theorem normalTube_injOn (hg : ContDiff ℝ ∞ g) (hL : 0 < L)
    (hhole : {z | g z ≤ w} ⊆ ball c L)
    (hreg : ∀ z : {z : Ambient d | g z = w}, 0 < ‖fderiv ℝ g z.val‖)
    (hr : 0 < r) (hrL : r ≤ L)
    (hdepth : {z | g z = w} ⊆ closedBall c (L-2*r))
    (hInnerTube : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z = w} => z.val)
      (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioo (-r) r)) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    InjOn (WorkingCollar.normalTube (immersedRegion hg hL hhole hreg)
      (unitNormal hg hL hhole hreg)) (univ ×ˢ Ioo (-r) r) :=
  normalMap_injOn hg hL hhole hreg hr hrL hdepth hInnerTube

end Euclidean
end ExtendibilityPaper.Geometry.SmoothHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.norm_sphere_normal,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.sphere_normalMap_norm,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.sphere_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.inner_sphere_separated,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.normal_collision_dist_lt,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.normalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.normalTube_injOn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

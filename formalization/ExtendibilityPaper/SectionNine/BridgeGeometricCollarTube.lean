import ExtendibilityPaper.SectionNine.BridgeGeometricCollarRadius

/-! Two-sided normal injectivity of the full shell, with a quantitative
radius independent of the immersion and its deformation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open Geometry BridgeFrame TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} (n : f.UnitNormal) (j : RoundBall.Boundary d → N)
  (sj : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ j)
  (rj : ∀ x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) j x))
  {w R q : ℝ} (hw : 0<w) (hwR : w<R) (curv : f.CurvatureBound n R)
local notation "shell" => normalAnnulus n j sj rj hw hwR curv
local notation "ν" => shellNormal n j sj rj hw hwR curv
abbrev labeledRay (z : RoundBall.Boundary d × ℝ) := f.boundaryMap (j z.1)+z.2 • n.map (j z.1)
local notation "ray" => labeledRay n j

def shellPoint (hq : 0<q) (width : q≤w/2) (room : q≤R-w) : Point (RoundAnnulus.boundary d) q :=
  ⟨shell,rfl,ν,hq,shell_curvature n j sj rj hw hwR curv room,⟨shellCollar n j sj rj hw hwR curv width⟩⟩

private def shellRayCoordinate (w : ℝ) : RoundAnnulus.Boundary d × ℝ → RoundBall.Boundary d × ℝ
  | (.inl x,t) => (x,-w-t)
  | (.inr x,t) => (x,t)

private theorem tube_formula (z : RoundAnnulus.Boundary d × ℝ) :
    normalTube shell ν z = ray (shellRayCoordinate w z) := by
  obtain ⟨k,t⟩ := z
  cases k with
  | inl x =>
    change (f.boundaryMap (j x)+(w*(0-1)) • n.map (j x)) + t • ((-1:ℝ) • n.map (j x)) =
      f.boundaryMap (j x)+(-w-t) • n.map (j x)
    rw [show w*((0:ℝ)-1)= -w by ring,sub_smul,neg_one_smul,smul_neg,sub_eq_add_neg,add_assoc]
  | inr x =>
    change (f.boundaryMap (j x)+(w*(1-1)) • n.map (j x)) + t • ((1:ℝ) • n.map (j x)) =
      f.boundaryMap (j x)+t • n.map (j x)
    simp

theorem shell_tube_injOn (width : q≤w/2) (room : q≤R-w)
    (reach : InjOn ray (univ ×ˢ Ioo (-R) R)) :
    InjOn (normalTube shell ν) (univ ×ˢ Ioo (-q) q) := by
  have maps : MapsTo (shellRayCoordinate (d:=d) w) (univ ×ˢ Ioo (-q) q) (univ ×ˢ Ioo (-R) R) := by
    rintro ⟨k,t⟩ ⟨_,lo,hi⟩
    cases k <;> exact ⟨trivial,by dsimp [shellRayCoordinate]; constructor <;> linarith⟩
  rintro ⟨k,t⟩ hk ⟨l,s⟩ hl eq
  rw [tube_formula,tube_formula] at eq
  have both := reach (maps hk) (maps hl) eq
  have ang := congrArg Prod.fst both
  have dep := congrArg Prod.snd both
  rcases hk with ⟨_,tk,kt⟩
  rcases hl with ⟨_,sl,ls⟩
  cases k <;> cases l <;> dsimp only [shellRayCoordinate] at dep ang
    <;> dsimp at tk kt sl ls
    <;> (congr 2 <;> first | assumption | linarith)

theorem shell_injective (reach : InjOn ray (univ ×ˢ Ioo (-R) R)) :
    Injective (shell).map := by
  intro x y eq
  have inRange (z : RoundAnnulus.Source d) :
      (z.1,readoutDepth w z.2)∈(univ : Set (RoundBall.Boundary d)) ×ˢ Ioo (-R) R := by
    refine ⟨trivial,?_⟩
    change -R<w*(z.2.val-1) ∧ w*(z.2.val-1)<R
    constructor <;> nlinarith [mul_nonneg hw.le z.2.property.1,mul_nonneg hw.le (sub_nonneg.mpr z.2.property.2)]
  have both := reach (inRange x) (inRange y) eq
  have times := congrArg Prod.snd both
  refine Prod.ext (show x.1=y.1 from (Prod.mk.inj both).1) ?_
  apply Subtype.ext
  linarith [mul_left_cancel₀ hw.ne' (show w*(x.2.val-1)=w*(y.2.val-1) from times)]

end ExtendibilityPaper.SectionNine.GeometricCollar

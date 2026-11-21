import ExtendibilityPaper.SectionNine.BridgeInwardGeometricCollar
import ExtendibilityPaper.SectionNine.BridgeGeometricCollarTube
import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportEmbedded

/-! The buried shell of a standard outer face: the material at inward depths
`[lo,hi]` with `0<lo` and `hi<R`. It is the normal shell of thickness
`hi-lo` over the inner face of the shell of thickness `hi`. Both of its faces
and its whole working completion are at positive depth below `R`. The
inward collar of the filling alone therefore embeds the completion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open Geometry BridgeFrame TameParameterSpace WorkingCollar

section Window
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} (n : f.UnitNormal) (j : RoundBall.Boundary d → N)
  (sj : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ j)
  (rj : ∀ x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) j x))
  {w R q c e : ℝ} (hw : 0<w) (hwR : w<R) (curv : f.CurvatureBound n R)
local notation "shell" => normalAnnulus n j sj rj hw hwR curv
local notation "ν" => shellNormal n j sj rj hw hwR curv
local notation "ray" => labeledRay n j

private def windowRayCoordinate (w : ℝ) : RoundAnnulus.Boundary d × ℝ → RoundBall.Boundary d × ℝ
  | (.inl x,t) => (x,-w-t)
  | (.inr x,t) => (x,t)

private theorem window_tube_formula (z : RoundAnnulus.Boundary d × ℝ) :
    normalTube shell ν z = ray (windowRayCoordinate w z) := by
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

/-- The two-sided tube of a normal shell from injectivity of the labeled
rays on an arbitrary window of signed heights. -/
theorem shell_tube_injOn_window (width : q≤w/2) (lower : w+q≤c) (upper : q≤e)
    (reach : InjOn ray (univ ×ˢ Ioo (-c) e)) :
    InjOn (normalTube shell ν) (univ ×ˢ Ioo (-q) q) := by
  have maps : MapsTo (windowRayCoordinate (d:=d) w) (univ ×ˢ Ioo (-q) q) (univ ×ˢ Ioo (-c) e) := by
    rintro ⟨k,t⟩ ⟨_,lo,hi⟩
    cases k <;> exact ⟨trivial,by dsimp [windowRayCoordinate]; constructor <;> linarith⟩
  rintro ⟨k,t⟩ hk ⟨l,s⟩ hl eq
  rw [window_tube_formula,window_tube_formula] at eq
  have both := reach (maps hk) (maps hl) eq
  have ang := congrArg Prod.fst both
  have dep := congrArg Prod.snd both
  rcases hk with ⟨_,tk,kt⟩
  rcases hl with ⟨_,sl,ls⟩
  cases k <;> cases l <;> dsimp only [windowRayCoordinate] at dep ang
    <;> dsimp at tk kt sl ls
    <;> (congr 2 <;> first | assumption | linarith)

theorem shell_injective_window (hc : w<c) (he : 0<e) (reach : InjOn ray (univ ×ˢ Ioo (-c) e)) :
    Injective (shell).map := by
  intro x y eq
  have inRange (z : RoundAnnulus.Source d) :
      (z.1,readoutDepth w z.2)∈(univ : Set (RoundBall.Boundary d)) ×ˢ Ioo (-c) e := by
    refine ⟨trivial,?_⟩
    change -c<w*(z.2.val-1) ∧ w*(z.2.val-1)<e
    constructor <;> nlinarith [mul_nonneg hw.le z.2.property.1,mul_nonneg hw.le (sub_nonneg.mpr z.2.property.2)]
  have both := reach (inRange x) (inRange y) eq
  have times := congrArg Prod.snd both
  refine Prod.ext (show x.1=y.1 from (Prod.mk.inj both).1) ?_
  apply Subtype.ext
  linarith [mul_left_cancel₀ hw.ne' (show w*(x.2.val-1)=w*(y.2.val-1) from times)]

end Window

section Buried
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} (n : f.UnitNormal) (j : RoundBall.Boundary d → N)
  (sj : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ j)
  (rj : ∀ x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) j x))
  {lo hi R q : ℝ} (hlo : 0<lo) (hlh : lo<hi) (hhR : hi<R) (curv : f.CurvatureBound n R)

theorem innerFace_smooth : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞
    (Sum.inl : RoundBall.Boundary d → RoundAnnulus.Boundary d) := ContMDiff.inl

theorem innerFace_regular (x : RoundBall.Boundary d) : Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1))
    (Sum.inl : RoundBall.Boundary d → RoundAnnulus.Boundary d) x) := by
  rw [mfderiv_sumInl (p := (Sum.inl x : RoundAnnulus.Boundary d))]
  exact fun _ _ h => h

local notation "outer" => normalAnnulus n j sj rj (hlo.trans hlh) hhR curv
local notation "ν₀" => shellNormal n j sj rj (hlo.trans hlh) hhR curv
local notation "curv₀" => shell_curvature n j sj rj (hlo.trans hlh) hhR curv (le_refl (R-hi))

/-- The buried shell as a tame point of the round annulus. -/
def buriedPoint (hq : 0<q) (width : q≤(hi-lo)/2) (room : q≤(R-hi)-(hi-lo)) :
    Point (RoundAnnulus.boundary d) q :=
  shellPoint ν₀ Sum.inl innerFace_smooth innerFace_regular (sub_pos.mpr hlh)
    (by linarith : hi-lo<R-hi) curv₀ hq width room

/-- The physical map of the buried shell runs from depth `lo` to depth `hi`. -/
theorem buriedPoint_map (hq : 0<q) (width : q≤(hi-lo)/2) (room : q≤(R-hi)-(hi-lo))
    (z : RoundAnnulus.Source d) :
    (buriedPoint n j sj rj hlo hlh hhR curv hq width room).f.map z =
      f.boundaryMap (j z.1)-(lo+(hi-lo)*z.2.val) • n.map (j z.1) := by
  change (f.boundaryMap (j z.1)+(hi*(0-1)) • n.map (j z.1)) +
    ((hi-lo)*(z.2.val-1)) • ((-1:ℝ) • n.map (j z.1))=_
  module

private theorem buried_ray (x : RoundBall.Boundary d) (τ : ℝ) :
    labeledRay ν₀ Sum.inl (x,τ)=labeledRay n j (x,-(hi+τ)) := by
  change (f.boundaryMap (j x)+(hi*(0-1)) • n.map (j x)) + τ • ((-1:ℝ) • n.map (j x))=
    f.boundaryMap (j x)+(-(hi+τ)) • n.map (j x)
  module

private theorem buried_reach (base : InjOn (labeledRay n j) (univ ×ˢ Ioo (-R) 0)) :
    InjOn (labeledRay ν₀ (Sum.inl : RoundBall.Boundary d → RoundAnnulus.Boundary d))
      (univ ×ˢ Ioo (-hi) (R-hi)) := by
  rintro ⟨x,s⟩ ⟨_,hs⟩ ⟨y,t⟩ ⟨_,ht⟩ eq
  rw [buried_ray n j sj rj hlo hlh hhR curv x s,buried_ray n j sj rj hlo hlh hhR curv y t] at eq
  have both := base (x₁:=(x,-(hi+s))) (x₂:=(y,-(hi+t)))
    ⟨trivial,by constructor <;> linarith [hs.1,hs.2]⟩ ⟨trivial,by constructor <;> linarith [ht.1,ht.2]⟩ eq
  have depth : -(hi+s)= -(hi+t) := congrArg Prod.snd both
  exact Prod.ext (show x=y from congrArg Prod.fst both) (by linarith)

/-- The buried shell and its working completion are embedded at every
width below `lo`, using only inward rays of the labeled face. -/
theorem buried_completion_injective (hq : 0<q) (width : q≤(hi-lo)/2) (room : q≤(R-hi)-(hi-lo))
    {a : ℝ} (ha : 0≤a) (haq : a<q) (alo : a<lo)
    (base : InjOn (labeledRay n j) (univ ×ˢ Ioo (-R) 0)) :
    Injective ((buriedPoint n j sj rj hlo hlh hhR curv hq width room).completedMap a) := by
  let s := min q lo
  have hs : 0<s := lt_min hq hlo
  have sq : s≤q := min_le_left q lo
  have gapR : hi-lo<R-hi := by linarith
  have reach := buried_reach n j sj rj hlo hlh hhR curv base
  have emb := MovingAnnuli.embedded_completion_of_normalTube
    (buriedPoint n j sj rj hlo hlh hhR curv hs (sq.trans width) (sq.trans room))
    (shell_injective_window ν₀ Sum.inl innerFace_smooth innerFace_regular (sub_pos.mpr hlh) gapR curv₀
      (by linarith : hi-lo<hi) (by linarith : 0<R-hi) reach)
    (shell_tube_injOn_window ν₀ Sum.inl innerFace_smooth innerFace_regular (sub_pos.mpr hlh) gapR curv₀ (sq.trans width)
      (by linarith [min_le_right q lo] : hi-lo+s≤hi) (by linarith : s≤R-hi) reach)
    ha (lt_min haq alo)
  exact emb.injective

end Buried

section Face
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R : ℝ}
  (p : Point b R) (F : SmoothDiskEmbedding d) (j : RoundBall.Boundary d → N)
  (jo : IsOpen (range j)) (face : range (p.f.boundaryMap ∘ j)=frontier F.image)
  (inward : ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (j n)-s • p.normal.map (j n)∈F.image)
  {ν : F.toImmersedRegion.UnitNormal} (v : F.toImmersedRegion.InnerNormalCollar ν R)

include jo face inward v in
/-- The labeled inward rays of a standard outer face are injective to the
full depth of the inward collar of its filling. No exterior tube is used. -/
theorem inward_signed_rays_injective (emb : Injective (p.f.boundaryMap ∘ j)) :
    InjOn (labeledRay p.normal j) (univ ×ˢ Ioo (-R) 0) := by
  obtain ⟨s,hs,n,tube,same⟩ := BridgeFrame.small_outward_reference F v p.positive
  have feet := F.boundaryMap_range_eq_frontier.trans face.symm
  have foot (k : RoundBall.Boundary d) : ∃ x, F.boundaryMap x=p.f.boundaryMap (j k) ∧
      ν.map x=p.normal.map (j k) := by
    obtain ⟨x,hx⟩ := feet.symm ▸ mem_range_self (f:=p.f.boundaryMap ∘ j) k
    exact ⟨x,hx,(same x).symm.trans
      (BridgeFrame.matched_outer_normal F j jo face p.normal inward n hs tube x k hx)⟩
  rintro ⟨k,t⟩ ⟨_,ht⟩ ⟨l,u⟩ ⟨_,hu⟩ he
  obtain ⟨x,hx,hn⟩ := foot k
  obtain ⟨y,hy,hm⟩ := foot l
  have eq := BridgeFrame.inward_normal_injective F v (x₁:=(x,-t)) (x₂:=(y,-u))
    ⟨trivial,by linarith [ht.2],by linarith [ht.1]⟩ ⟨trivial,by linarith [hu.2],by linarith [hu.1]⟩ (by
      change F.boundaryMap x-(-t) • ν.map x=F.boundaryMap y-(-u) • ν.map y
      rw [hx,hy,hn,hm,neg_smul,neg_smul,sub_neg_eq_add,sub_neg_eq_add]
      exact he)
  exact Prod.ext (emb (hx.symm.trans ((congrArg F.boundaryMap (show x=y from congrArg Prod.fst eq)).trans hy)))
    (neg_injective (show -t= -u from congrArg Prod.snd eq))

end Face
end ExtendibilityPaper.SectionNine.GeometricCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GeometricCollar.shell_tube_injOn_window,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.shell_injective_window,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.buriedPoint,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.buriedPoint_map,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.buried_completion_injective,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.inward_signed_rays_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

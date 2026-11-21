import ExtendibilityPaper.SectionNine.BridgeInwardGeometricCollar
import ExtendibilityPaper.SectionNine.BridgeGeometricCollarTube
import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportEmbedded

/-! A filled disk with its manuscript inward collar at radius `R` and an
embedded two-sided normal tube at a second, arbitrarily smaller radius `e`
has injective normal rays on the whole mixed interval `(-R,e)`. The readout
shell of a standard outer face then has an embedded working completion at
every width below `e`. No exterior tube at the radius `R` occurs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open Geometry BridgeFrame TameParameterSpace WorkingCollar

section Disk
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) {R e : ℝ}
    {ν : F.toImmersedRegion.UnitNormal} (v : F.toImmersedRegion.InnerNormalCollar ν R)

include v in
/-- The normal of the inward collar is the outward normal selected by any
embedded two-sided tube, at whatever radius the latter exists. -/
theorem inward_normal_eq_outward (hR : 0<R) (n : F.toImmersedRegion.UnitNormal) (he : 0<e)
    (curv : F.toImmersedRegion.CurvatureBound n e)
    (tube : InjOn (normalTube F.toImmersedRegion n) (univ ×ˢ Ioo (-e) e)) (x : RoundBall.Boundary d) :
    (F.outwardNormal n he tube).map x=ν.map x := by
  let w := F.normalCollar n he curv tube
  exact (v.normal_eq_referenceFormula hR rfl w he x).trans (v.normal_eq_referenceFormula hR rfl v hR x).symm

include v in
/-- Inward rays to the full depth `R` and outward rays to the exterior
radius `e` are jointly injective. -/
theorem mixed_normal_injective (hR : 0<R) (ext : F.IsTameBoundary e) :
    InjOn (fun z : RoundBall.Boundary d × ℝ => F.boundaryMap z.1+z.2 • ν.map z.1)
      (univ ×ˢ Ioo (-R) e) := by
  obtain ⟨he,n,curv,tube⟩ := ext
  have same := inward_normal_eq_outward F v hR n he curv tube
  have inner {x y : RoundBall.Boundary d} {s t : ℝ} (hs : -R<s) (s0 : s≤0) (ht : -R<t) (t0 : t≤0)
      (eq : F.boundaryMap x+s • ν.map x=F.boundaryMap y+t • ν.map y) : (x,s)=(y,t) := by
    have h := inward_normal_injective F v (x₁:=(x,-s)) (x₂:=(y,-t))
      ⟨trivial,by linarith,by linarith⟩ ⟨trivial,by linarith,by linarith⟩
      (by simpa only [neg_smul,sub_neg_eq_add] using eq)
    exact Prod.ext (show x=y from congrArg Prod.fst h) (neg_injective (show -s= -t from congrArg Prod.snd h))
  have inside {x : RoundBall.Boundary d} {s : ℝ} (hs : -R<s) (s0 : s≤0) :
      F.boundaryMap x+s • ν.map x∈F.image := by
    have h := (inward_normal_depth F v hR x (t:=-s) (by linarith) (by linarith)).1
    simpa only [neg_smul,sub_neg_eq_add] using h
  have outside {x : RoundBall.Boundary d} {s : ℝ} (s0 : 0<s) (hs : s<e) :
      F.boundaryMap x+s • ν.map x∉F.image := by
    have h := F.outwardNormal_positive_notMem n he tube x ⟨s0,hs⟩
    change F.boundaryMap x+s • (F.outwardNormal n he tube).map x∉F.image at h
    rwa [same] at h
  rintro ⟨x,s⟩ ⟨_,hs,se⟩ ⟨y,t⟩ ⟨_,ht,te⟩ eq
  change F.boundaryMap x+s • ν.map x=F.boundaryMap y+t • ν.map y at eq
  rcases le_or_gt s 0 with s0|s0 <;> rcases le_or_gt t 0 with t0|t0
  · exact inner hs s0 ht t0 eq
  · exact (outside t0 te (eq ▸ inside hs s0)).elim
  · exact (outside s0 se (eq.symm ▸ inside ht t0)).elim
  · apply F.outwardNormal_normalTube_injOn n he tube (x₁:=(x,s)) (x₂:=(y,t))
      ⟨trivial,by linarith,se⟩ ⟨trivial,by linarith,te⟩
    change F.boundaryMap x+s • (F.outwardNormal n he tube).map x=
      F.boundaryMap y+t • (F.outwardNormal n he tube).map y
    rw [same,same]
    exact eq

end Disk

section Face
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R e : ℝ}
  (p : Point b R) (F : SmoothDiskEmbedding d) (j : RoundBall.Boundary d → N)
  (jo : IsOpen (range j)) (face : range (p.f.boundaryMap ∘ j)=frontier F.image)
  (inward : ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (j n)-s • p.normal.map (j n)∈F.image)
  {ν : F.toImmersedRegion.UnitNormal} (v : F.toImmersedRegion.InnerNormalCollar ν R)

include jo face inward v in
/-- The labeled normal rays of a standard outer face are injective on the
mixed interval. The exterior radius is that of the filling's own tube. -/
theorem mixed_signed_rays_injective (ext : F.IsTameBoundary e) (emb : Injective (p.f.boundaryMap ∘ j)) :
    InjOn (labeledRay p.normal j) (univ ×ˢ Ioo (-R) e) := by
  obtain ⟨s,hs,n,tube,same⟩ := BridgeFrame.small_outward_reference F v p.positive
  have feet := F.boundaryMap_range_eq_frontier.trans face.symm
  have foot (k : RoundBall.Boundary d) : ∃ x, F.boundaryMap x=p.f.boundaryMap (j k) ∧
      ν.map x=p.normal.map (j k) := by
    obtain ⟨x,hx⟩ := feet.symm ▸ mem_range_self (f:=p.f.boundaryMap ∘ j) k
    exact ⟨x,hx,(same x).symm.trans
      (BridgeFrame.matched_outer_normal F j jo face p.normal inward n hs tube x k hx)⟩
  rintro ⟨k,t⟩ hk ⟨l,u⟩ hl he
  obtain ⟨x,hx,hn⟩ := foot k
  obtain ⟨y,hy,hm⟩ := foot l
  have eq := mixed_normal_injective F v p.positive ext (x₁:=(x,t)) (x₂:=(y,u))
    ⟨trivial,hk.2⟩ ⟨trivial,hl.2⟩ (by
      change F.boundaryMap x+t • ν.map x=F.boundaryMap y+u • ν.map y
      rw [hx,hy,hn,hm]
      exact he)
  exact Prod.ext (emb (hx.symm.trans ((congrArg F.boundaryMap (congrArg Prod.fst eq)).trans hy)))
    (show t=u from congrArg Prod.snd eq)

end Face

section Shell
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} (n : f.UnitNormal) (j : RoundBall.Boundary d → N)
  (sj : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ j)
  (rj : ∀ x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) j x))
  {w R q e : ℝ} (hw : 0<w) (hwR : w<R) (curv : f.CurvatureBound n R)
local notation "shell" => normalAnnulus n j sj rj hw hwR curv
local notation "ν" => shellNormal n j sj rj hw hwR curv
local notation "ray" => labeledRay n j

private def mixedRayCoordinate (w : ℝ) : RoundAnnulus.Boundary d × ℝ → RoundBall.Boundary d × ℝ
  | (.inl x,t) => (x,-w-t)
  | (.inr x,t) => (x,t)

private theorem mixed_tube_formula (z : RoundAnnulus.Boundary d × ℝ) :
    normalTube shell ν z = ray (mixedRayCoordinate w z) := by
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

/-- The two-sided tube of the shell at a radius bounded by the exterior
radius of the labeled face. The inner face uses only inward rays. -/
theorem shell_tube_injOn_mixed (width : q≤w/2) (room : q≤R-w) (qe : q≤e)
    (reach : InjOn ray (univ ×ˢ Ioo (-R) e)) :
    InjOn (normalTube shell ν) (univ ×ˢ Ioo (-q) q) := by
  have maps : MapsTo (mixedRayCoordinate (d:=d) w) (univ ×ˢ Ioo (-q) q) (univ ×ˢ Ioo (-R) e) := by
    rintro ⟨k,t⟩ ⟨_,lo,hi⟩
    cases k <;> exact ⟨trivial,by dsimp [mixedRayCoordinate]; constructor <;> linarith⟩
  rintro ⟨k,t⟩ hk ⟨l,s⟩ hl eq
  rw [mixed_tube_formula,mixed_tube_formula] at eq
  have both := reach (maps hk) (maps hl) eq
  have ang := congrArg Prod.fst both
  have dep := congrArg Prod.snd both
  rcases hk with ⟨_,tk,kt⟩
  rcases hl with ⟨_,sl,ls⟩
  cases k <;> cases l <;> dsimp only [mixedRayCoordinate] at dep ang
    <;> dsimp at tk kt sl ls
    <;> (congr 2 <;> first | assumption | linarith)

theorem shell_injective_mixed (he : 0<e) (reach : InjOn ray (univ ×ˢ Ioo (-R) e)) :
    Injective (shell).map := by
  intro x y eq
  have inRange (z : RoundAnnulus.Source d) :
      (z.1,readoutDepth w z.2)∈(univ : Set (RoundBall.Boundary d)) ×ˢ Ioo (-R) e := by
    refine ⟨trivial,?_⟩
    change -R<w*(z.2.val-1) ∧ w*(z.2.val-1)<e
    constructor <;> nlinarith [mul_nonneg hw.le z.2.property.1,mul_nonneg hw.le (sub_nonneg.mpr z.2.property.2)]
  have both := reach (inRange x) (inRange y) eq
  have times := congrArg Prod.snd both
  refine Prod.ext (show x.1=y.1 from (Prod.mk.inj both).1) ?_
  apply Subtype.ext
  linarith [mul_left_cancel₀ hw.ne' (show w*(x.2.val-1)=w*(y.2.val-1) from times)]

/-- The working completion of the shell is embedded at each width below
both its own tame radius and the exterior radius of the labeled face. -/
theorem shell_completion_injective (hq : 0<q) (width : q≤w/2) (room : q≤R-w) {a : ℝ}
    (ha : 0≤a) (haq : a<q) (hae : a<e) (reach : InjOn ray (univ ×ˢ Ioo (-R) e)) :
    Injective ((shellPoint n j sj rj hw hwR curv hq width room).completedMap a) := by
  have he : 0<e := ha.trans_lt hae
  let s := min q e
  have hs : 0<s := lt_min hq he
  have sq : s≤q := min_le_left q e
  have emb := MovingAnnuli.embedded_completion_of_normalTube
    (shellPoint n j sj rj hw hwR curv hs (sq.trans width) (sq.trans room))
    (shell_injective_mixed n j sj rj hw hwR curv he reach)
    (shell_tube_injOn_mixed n j sj rj hw hwR curv (sq.trans width) (sq.trans room) (min_le_right q e) reach)
    ha (lt_min haq hae)
  exact emb.injective

end Shell
end ExtendibilityPaper.SectionNine.GeometricCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GeometricCollar.inward_normal_eq_outward,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.mixed_normal_injective,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.mixed_signed_rays_injective,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.shell_tube_injOn_mixed,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.shell_injective_mixed,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.shell_completion_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

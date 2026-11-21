import ExtendibilityPaper.SectionNine.BridgeGeometricCollarTube
import ExtendibilityPaper.SectionNine.BridgeGeometricCollarEmbedding
import ExtendibilityPaper.SectionNine.BridgeFrameTameReadout
import ExtendibilityPaper.Geometry.ProtectedInnerCollar

/-! A prescribed smooth deformation of a tame bridge, with standard outer
faces, carries continuous annular readouts of a prescribed common thickness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry BridgeFrame TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R w δ : ℝ}

private def depth {w : ℝ} (hw : 0<w) (u : unitInterval) : Icc (0:ℝ) w :=
  ⟨w*(1-u.val),mul_nonneg hw.le (sub_nonneg.mpr u.property.2),by nlinarith [mul_nonneg hw.le u.property.1]⟩

private theorem depth_onto {w : ℝ} (hw : 0<w) : Surjective (depth hw) := by
  intro s
  have h : s.val/w≤1 := (div_le_one hw).mpr s.property.2
  have h' := div_nonneg s.property.1 hw.le
  refine ⟨⟨1-s.val/w,by constructor <;> linarith⟩,Subtype.ext ?_⟩
  change w*(1-(1-s.val/w))=s.val
  field_simp
  ring

theorem geometric_readout_path
    (p : unitInterval → Point b R)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (p z.1).f.map z.2))
    (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (jo : ∀ i, IsOpen (range (j i))) (di : Disjoint (range (j false)) (range (j true)))
    (F : Bool → unitInterval → SmoothDiskEmbedding d)
    (ν : ∀ i t, (F i t).toImmersedRegion.UnitNormal)
    (tube : ∀ i t, InjOn (normalTube (F i t).toImmersedRegion (ν i t)) (univ ×ˢ Ioo (-R) R))
    (emb : ∀ i t, Injective ((p t).f.boundaryMap ∘ j i))
    (face : ∀ i t, range ((p t).f.boundaryMap ∘ j i)=frontier (F i t).image)
    (inward : ∀ i t x, ∀ᶠ s in 𝓝[>] (0:ℝ),
      (p t).f.boundaryMap (j i x)-s • (p t).normal.map (j i x)∈(F i t).image)
    (gap : ∀ t, ∀ x ∈ (F false t).image, ∀ y ∈ (F true t).image, δ≤dist x y)
    (lo : R/4≤w) (hi : w<R/2) :
    ∃ Γ : C(unitInterval,TameReadout b (R/8) δ),
      (∀ t, (Γ t).val.1.f=(p t).f) ∧
      ∀ t i, range ((Γ t).val.2.2 i)=ProtectedInnerCollar.region (p t) (range (j i)) w := by
  have hR := (p 0).positive
  have hw : 0<w := by linarith
  have hwR : w<R := by linarith
  have hq : 0<R/8 := by linarith
  have hqR : R/8≤R := by linarith
  have width : R/8≤w/2 := by linarith
  have room : R/8≤R-w := by linarith
  let A (t : unitInterval) (i : Bool) := shellPoint (p t).normal (j i) (sj i) (rj i) hw hwR (p t).curvature hq width room
  have hp := Point.continuous_of_jointly_smooth_immersion p hs
  have cd : Continuous (depth hw) :=
    (continuous_const.mul (continuous_const.sub continuous_subtype_val)).subtype_mk _
  let m (i : Bool) : C(unitInterval × RoundAnnulus.Source d,M) :=
    ⟨fun z => (p z.1).inwardStrip w (j i z.2.1,depth hw z.2.2),
      (Point.continuous_inwardStrip_joint hw.le hwR).comp
        ((hp.comp continuous_fst).prodMk (((sj i).continuous.comp continuous_snd.fst).prodMk
          (cd.comp continuous_snd.snd)))⟩
  have ranges (t : unitInterval) (i : Bool) :
      range ((m i).curry t)=ProtectedInnerCollar.region (p t) (range (j i)) w := by
    ext x
    rw [ProtectedInnerCollar.mem_region_iff]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,mem_range_self z.1,depth hw z.2,rfl⟩
    · rintro ⟨_,⟨k,rfl⟩,s,h⟩
      obtain ⟨u,rfl⟩ := depth_onto hw s
      exact ⟨(k,u),h⟩
  have inside (t : unitInterval) (i : Bool) :
      range ((m i).curry t) ⊆ halfCollar (p t) (range (j i)) := by
    rw [ranges,ProtectedInnerCollar.region_eq_chart_image]
    exact image_mono (fun z hz => ⟨hz.1,hz.2.trans_lt hi⟩)
  have hit (t : unitInterval) (i : Bool) (x : RoundAnnulus.Source d) :
      (p t).f.map ((m i).curry t x)=(A t i).f.map x := by
    rw [show (p t).f.map ((m i).curry t x)=_ from (p t).map_inwardStrip hwR (j i x.1,depth hw x.2)]
    change (p t).f.map (b.inclusion (j i x.1)) - (w*(1-x.2.val)) • _ =
      (p t).f.boundaryMap (j i x.1) + (w*(x.2.val-1)) • _
    rw [show w*(x.2.val-1)= -(w*(1-x.2.val)) by ring,neg_smul,sub_eq_add_neg]
    change _=(p t).f.map ((p t).f.boundary.inclusion (j i x.1))+_
    rw [(p t).boundary_eq]
    rfl
  have cA (i : Bool) : Continuous (fun t => A t i) := by
    apply Point.continuous_of_jointly_smooth_immersion (IP:=𝓡∂ 1)
    have bn := Point.contMDiff_normal_joint p hs
    have refr : ContMDiff ((𝓡∂ 1).prod (𝓡 (d-1))) (𝓡 d) ∞
        (fun z : unitInterval × N => (p z.1).f.boundaryMap z.2) := by
      have H := hs.comp (contMDiff_fst.prodMk (b.inclusion.contMDiff.comp contMDiff_snd))
      exact H.congr (fun z => by change (p z.1).f.map ((p z.1).f.boundary.inclusion z.2)=_; rw [(p z.1).boundary_eq]; rfl)
    have pars := smooth_readout_parameters (j i) (sj i) w
    have ang : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) ((𝓡∂ 1).prod (𝓡 (d-1))) ∞
        (fun z : unitInterval × RoundAnnulus.Source d => (z.1,j i z.2.1)) :=
      contMDiff_fst.prodMk ((contMDiff_fst.comp pars).comp (contMDiff_snd (I:=𝓡∂ 1) (n:=∞)))
    have sd : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) 𝓘(ℝ,ℝ) ∞
        (fun z : unitInterval × RoundAnnulus.Source d => readoutDepth w z.2.2) :=
      (contMDiff_snd.comp pars).comp (contMDiff_snd (I:=𝓡∂ 1) (n:=∞))
    exact (refr.comp ang).add (sd.smul (bn.comp ang))
  let B (t : unitInterval) : ReadoutTuple b (R/8) :=
    ((p t).restrictScale hq hqR,A t,fun i => (m i).curry t)
  have cB : Continuous B := ((Point.continuous_restrictScale hq hqR).comp hp).prodMk
    ((continuous_pi cA).prodMk (continuous_pi (fun i => (m i).curry.continuous)))
  have valid (t : unitInterval) : (B t).Valid δ := by
    have reach (i : Bool) := signed_rays_injective (p t) (F i t) (j i) (jo i) (face i t)
      (inward i t) (ν i t) (tube i t) (emb i t)
    have disk (i : Bool) (x : RoundAnnulus.Source d) : (A t i).f.map x∈(F i t).image := by
      have im := physical_image_halfCollar (p t) (F i t) (j i) (jo i) (face i t)
        (inward i t) (ν i t) (tube i t)
      exact (im.subset ⟨_,inside t i (mem_range_self x),hit t i x⟩).1
    exact ⟨fun i => shell_injective (p t).normal (j i) (sj i) (rj i) hw hwR (p t).curvature (reach i),
      fun i => shell_tube_injOn (p t).normal (j i) (sj i) (rj i) hw hwR (p t).curvature width room (reach i),hit t,
      (disjoint_materialBand (p t) di (by linarith : R/2≤R)).mono (inside t false) (inside t true),
      fun x y => gap t _ (disk false x) _ (disk true y)⟩
  exact ⟨⟨fun t => ⟨B t,valid t⟩,cB.subtype_mk _⟩,fun _ => rfl,ranges⟩

end ExtendibilityPaper.SectionNine.GeometricCollar

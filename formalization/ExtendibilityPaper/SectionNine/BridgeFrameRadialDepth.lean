import ExtendibilityPaper.SectionNine.BridgeFrameRadialEnd
import ExtendibilityPaper.SectionNine.BridgeFrameRadialSlope
import ExtendibilityPaper.SectionNine.BridgeFrameDiskDepth

/-! Radial coordinates on a marked annulus are uniformly transverse to
the physical distance levels of its actual outer filling. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

theorem radial_coordinates_of_material_end (a : MarkedAnnularEnd f) :
    ∃ (e : Ambient d ≃ₘ[ℝ] Ambient d) (B : MarkedAnnularEnd f)
      (E : Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞),
      B.outer=a.outer ∧ B.source=a.source ∧ (∀ z, B.mark z=a.mark (E z)) ∧
      e '' closedBall 0 1=a.outer.image ∧
      ∀ z, B.annulus.map z=e ((1-(1-z.2.val)/2) • z.1.val) := by
  obtain ⟨H,c,r,hr,occ,B,E,out,src,mark,phys⟩ := radial_material_end a
  let L := LinearIsometryEquiv.refl ℝ (Ambient d)
  let S := ambientSimilarity c r hr L
  let e := S.trans H.symm
  refine ⟨e,B,E,out,src,mark,?_,fun z => ?_⟩
  · have hs : S '' closedBall 0 1=closedBall c r := by
      ext y
      change y∈S.toEquiv '' closedBall 0 1 ↔ _
      rw [S.toEquiv.image_eq_preimage_symm,mem_preimage]
      change dist (L.symm (r⁻¹ • (y-c))) 0≤1 ↔ dist y c≤r
      rw [dist_zero_right,LinearIsometryEquiv.norm_map,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←div_eq_inv_mul,div_le_iff₀ hr,one_mul,dist_eq_norm]
    change (fun x => H.symm (S x)) '' closedBall 0 1=_
    rw [←image_image H.symm S,hs,←occ]
    exact H.toEquiv.symm_image_image _
  · rw [phys]
    change H.symm (c+_ • z.1.val)=H.symm (c+r • ((1-(1-z.2.val)/2) • z.1.val))
    rw [smul_smul]
    congr 3; ring

theorem radial_depth_coordinates (F : SmoothDiskEmbedding d) (e : Ambient d ≃ₘ[ℝ] Ambient d)
    (fill : e '' closedBall 0 1=F.image) :
    ∃ (P : Ambient d × ℝ → ℝ) (w : ℝ), ContDiff ℝ ∞ P ∧ 0<w ∧ w<1 ∧
      (∀ n : RoundBall.Boundary d, P (n.val,0)=0) ∧
      (∀ n : RoundBall.Boundary d, ∀ s∈Icc 0 w, 0<fderiv ℝ P (n.val,s) (0,1)) ∧
      ∀ n : RoundBall.Boundary d, ∀ s∈Icc 0 w,
        P (n.val,s)=infDist (e ((1-s/2) • n.val)) (frontier F.image) := by
  obtain ⟨D,U,hD,hU,near,zero,deriv,inside,depth⟩ := smooth_disk_depth F
  have wall (n : RoundBall.Boundary d) : e n.val∈frontier F.image := by
    rw [←fill,show frontier (e '' closedBall 0 1)=e '' sphere 0 1 by
      change frontier (e.toHomeomorph '' closedBall 0 1)=_
      rw [←e.toHomeomorph.image_frontier,frontier_closedBall _ one_ne_zero]
      rfl]
    exact mem_image_of_mem _ n.property
  let G := D ∘ e
  have hG : ContDiff ℝ ∞ G := hD.comp e.contMDiff.contDiff
  have inner (n : RoundBall.Boundary d) (s : ℝ) (hs : s∈Icc 0 1) : e ((1-s) • n.val)∈F.image := by
    rw [←fill]
    apply mem_image_of_mem
    simpa [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2),mem_sphere_zero_iff_norm.mp n.property] using hs.1
  have slope (n : RoundBall.Boundary d) : 0<fderiv ℝ G n.val (-n.val) := by
    apply inward_radial_slope G n (hG.differentiable (by simp) _) (fun x => zero _ (wall x))
    · intro bad
      have back : D=G ∘ e.symm := by funext x; simp [G]
      have hd := fderiv_comp (e n.val) (hG.differentiable (by simp) _)
        (e.symm.contMDiff.contDiff.differentiable (by simp) _)
      rw [←back,e.symm_apply_apply,bad] at hd
      have one := deriv _ (near (wall n))
      simp [hd] at one
    · have hc : Continuous (fun s : ℝ => e ((1-s) • n.val)) := e.continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
      have ev : ∀ᶠ s in 𝓝 (0:ℝ), e ((1-s) • n.val)∈U := hc.continuousAt (hU.mem_nhds (by simpa using near (wall n)))
      filter_upwards [ev.filter_mono nhdsWithin_le_nhds,(gt_mem_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with s hsu hs hp
      exact (inside _ hsu).mpr (inner n s ⟨hp.le,hs.le⟩)
  let v (z : Ambient d × ℝ) := (1-z.2/2) • z.1
  let P := G ∘ v
  have hv : ContDiff ℝ ∞ v := (contDiff_const.sub (contDiff_snd.div_const 2)).smul contDiff_fst
  have hp : ContDiff ℝ ∞ P := hG.comp hv
  have z0 (n : RoundBall.Boundary d) : P (n.val,0)=0 := by simpa [P,v,G] using zero _ (wall n)
  have pos (n : RoundBall.Boundary d) : 0<fderiv ℝ P (n.val,0) (0,1) := by
    have h := ((hp.differentiable (by simp) (n.val,0)).hasFDerivAt.comp (0:ℝ) (hasFDerivAt_prodMk_right n.val 0)).hasDerivAt
    have hr : HasDerivAt (fun s : ℝ => (1-s/2) • n.val) ((-(1/2:ℝ)) • n.val) 0 := by
      convert! (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id (x:=(0:ℝ))).div_const 2)).smul_const n.val) using 1; simp
    have hh : HasFDerivAt G (fderiv ℝ G n.val) ((1-(0:ℝ)/2) • n.val) := by simpa using (hG.differentiable (by simp) n.val).hasFDerivAt
    have h' := hh.comp_hasDerivAt 0 hr
    change HasDerivAt (fun s : ℝ => P (n.val,s)) (fderiv ℝ P (n.val,0) (0,1)) 0 at h
    have eq := h.unique h'
    rw [eq,neg_smul,←smul_neg,map_smul,smul_eq_mul]
    exact mul_pos (by norm_num) (slope n)
  let O := (e ∘ v) ⁻¹' U ∩ {z | 0<fderiv ℝ P z (0,1)}
  have op : IsOpen O := (hU.preimage (e.continuous.comp hv.continuous)).inter
    (isOpen_lt continuous_const ((hp.continuous_fderiv (by simp)).clm_apply continuous_const))
  obtain ⟨b,hb,hit⟩ := ((isCompact_sphere (0:Ambient d) 1).prod (isCompact_singleton (x:=(0:ℝ)))).exists_cthickening_subset_open op
    (fun z hz => by obtain ⟨x,s⟩ := z; obtain ⟨hx,rfl⟩ := hz; exact ⟨by simpa [v] using near (wall ⟨x,hx⟩),pos ⟨x,hx⟩⟩)
  let w := min b (1/2)
  have hw : 0<w := lt_min hb (by norm_num)
  have hw1 : w<1 := (min_le_right _ _).trans_lt (by norm_num)
  have spec (n : RoundBall.Boundary d) (s : ℝ) (hs : s∈Icc 0 w) : (n.val,s)∈O :=
    hit (mem_cthickening_of_dist_le (n.val,s) (n.val,0) _ _ ⟨n.property,rfl⟩ (by
      simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg hs.1] using And.intro hb.le (hs.2.trans (min_le_left b (1/2)))))
  refine ⟨P,w,hp,hw,hw1,z0,fun n s hs => (spec n s hs).2,fun n s hs => ?_⟩
  exact depth _ (spec n s hs).1 (inner n (s/2) ⟨by linarith [hs.1],by linarith [hs.2]⟩)
end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.radial_depth_coordinates

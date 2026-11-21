import ExtendibilityPaper.SectionNine.BridgeFrameNormalAnnulus
import ExtendibilityPaper.Geometry.RawFamilyParametricNormalCollar
import ExtendibilityPaper.Geometry.TameFamilyAmplification

/-! Smooth embedded annulus readouts on any weak regular deformation
whose two labeled boundary components remain individually embedded. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {I : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold I ∞ P]
  [CompactSpace P] [T2Space P]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N]
  {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R : ℝ}

/-- A genuine continuously varying tame family with globally embedded
two-sided normal tubes, constructed from the jointly smooth embeddings. -/
theorem embedded_tame_readout_family [IsManifold (𝓡∂ d) ∞ M]
    (c : f.InnerNormalCollar ν R) (hR : 0<R) (g : P → ImmersedRegion d M N)
    (hb : ∀ p, f.boundary=(g p).boundary)
    (hs : ContMDiff (I.prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : P × M => (g z.1).map z.2))
    (hi : ∀ p, Injective (g p).map) :
    ∃ r : ℝ, 0<r ∧ ∃ A : P → TameParameterSpace.Point f.boundary r, Continuous A ∧
      (∀ p, (A p).f=g p) ∧ ∀ p, InjOn (WorkingCollar.normalTube (A p).f (A p).normal) (univ ×ˢ Ioo (-r) r) := by
  obtain ⟨a,ha,tube⟩ := uniform_component_tube id continuous_id injective_id c hR g hb hs
    (fun p => (hi p).comp (g p).boundary.embedding.injective)
  obtain ⟨b,hbpos,coll⟩ := c.exists_uniform_inducedNormal_collars hR g hb hs
  let r := min a b
  have hr : 0<r := lt_min ha hbpos
  let A (p : P) : TameParameterSpace.Point f.boundary r := ⟨g p,(hb p).symm,c.inducedNormal hR (g p) (hb p),
    hr,((tube p).1).mono (min_le_left _ _),⟨(coll p).2.some.restrictScale (min_le_right _ _)⟩⟩
  refine ⟨r,hr,A,TameParameterSpace.Point.continuous_of_jointly_smooth_immersion A hs,
    fun _ => rfl,fun p => ((tube p).2).mono ?_⟩
  exact fun z hz => ⟨hz.1,lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hz.2.1,hz.2.2.trans_le (min_le_left _ _)⟩

theorem moving_collar_readouts (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (disj : Disjoint (range (j false)) (range (j true)))
    (c : f.InnerNormalCollar ν R) (hR : 0<R) (g : P → ImmersedRegion d M N)
    (hb : ∀ p, f.boundary=(g p).boundary)
    (hs : ContMDiff (I.prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : P × M => (g z.1).map z.2))
    (hi : ∀ i p, Injective ((g p).boundaryMap ∘ j i)) (ji : ∀ i, Injective (j i))
    {w : ℝ} (hw : 0<w) :
    ∃ r : ℝ, 0<r ∧ r<w ∧ ∃ A : Bool → P → ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d),
      ∃ m : Bool → C(P × RoundAnnulus.Source d,M),
        (∀ i p, (A i p).boundary=RoundAnnulus.boundary d) ∧
        (∀ i, ContMDiff (I.prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : P × RoundAnnulus.Source d => (A i z.1).map z.2)) ∧
        (∀ i p, Injective (A i p).map) ∧ (∀ i p x, (g p).map (m i (p,x))=(A i p).map x) ∧
        (∀ i p n, m i (p,(n,1))=(g p).boundary.inclusion (j i n)) ∧
        (∀ i p x, (A i p).map x=(g p).boundaryMap (j i x.1) + readoutDepth r x.2 • (c.inducedNormal hR (g p) (hb p)).map (j i x.1)) ∧
        (∀ p, Disjoint (range (fun x => m false (p,x))) (range (fun x => m true (p,x)))) := by
  obtain ⟨r,L,hr,hrw,curv,cl,_,el,zero,phys,embed⟩ := short_material_readout_pair j (fun i => (sj i).continuous)
    ji hw c hR g hb hs hi
  let n (p : P) := c.inducedNormal hR (g p) (hb p)
  let A (i : Bool) (p : P) := normalAnnulus (n p) (j i) (sj i) (rj i) hr (by linarith : r<2*r) (curv p)
  let depth (t : unitInterval) : Icc (0:ℝ) r := ⟨r*(1-t.val),mul_nonneg hr.le (sub_nonneg.mpr t.property.2),
    by nlinarith [mul_nonneg hr.le t.property.1]⟩
  have depc : Continuous depth := (continuous_const.mul (continuous_const.sub continuous_subtype_val)).subtype_mk _
  let m (i : Bool) : C(P × RoundAnnulus.Source d,M) := ⟨fun z => L ((z.1,j i z.2.1),depth z.2.2),cl.comp_continuous
    ((continuous_fst.prodMk ((sj i).continuous.comp continuous_snd.fst)).prodMk
      (continuous_subtype_val.comp (depc.comp continuous_snd.snd))) (fun z => ⟨mem_univ _,(depth z.2.2).property⟩)⟩
  have label (i : Bool) (p : P) (x : RoundAnnulus.Source d) : (A i p).map x=
      (g p).boundaryMap (j i x.1)+readoutDepth r x.2 • (n p).map (j i x.1) := rfl
  have hit (i : Bool) (p : P) (x : RoundAnnulus.Source d) : (g p).map (m i (p,x))=(A i p).map x := by
    rw [label,show (g p).map (m i (p,x))=_ from phys p _ _ (depth x.2).property]
    change _ - (r*(1-x.2.val)) • _ = _ + (r*(x.2.val-1)) • _
    rw [show r*(x.2.val-1)=-(r*(1-x.2.val)) by ring,neg_smul,sub_eq_add_neg]
  refine ⟨r,hr,hrw,A,m,fun _ _ => rfl,fun i => ?_,fun i p x y e => ?_,hit,fun i p n => ?_,label,fun p => ?_⟩
  · have bn := c.contMDiff_inducedNormal_joint hR g hb hs
    have refr : ContMDiff (I.prod (𝓡 (d-1))) (𝓡 d) ∞ (fun z : P × N => (g z.1).boundaryMap z.2) := by
      have H := hs.comp (contMDiff_fst.prodMk (f.boundary.inclusion.contMDiff.comp contMDiff_snd))
      exact H.congr (fun z => by change (g z.1).map ((g z.1).boundary.inclusion z.2)=(g z.1).map (f.boundary.inclusion z.2); rw [hb])
    have parms := smooth_readout_parameters (j i) (sj i) r
    have ang : ContMDiff (I.prod (𝓡∂ d)) (I.prod (𝓡 (d-1))) ∞ (fun z : P × RoundAnnulus.Source d => (z.1,j i z.2.1)) := contMDiff_fst.prodMk ((contMDiff_fst.comp parms).comp (contMDiff_snd (I:=I) (n:=∞)))
    have sd : ContMDiff (I.prod (𝓡∂ d)) 𝓘(ℝ,ℝ) ∞ (fun z : P × RoundAnnulus.Source d => readoutDepth r z.2.2) := (contMDiff_snd.comp parms).comp (contMDiff_snd (I:=I) (n:=∞))
    exact ((refr.comp ang).add (sd.smul (bn.comp ang))).congr (fun z => label _ _ _)
  · have emb : (x.1,depth x.2)=(y.1,depth y.2) := (embed i p).injective ((hit i p x).trans (e.trans (hit i p y).symm))
    have dep := congrArg (fun z : RoundBall.Boundary d × Icc (0:ℝ) r => z.2.val) emb
    change r*(1-x.2.val)=r*(1-y.2.val) at dep
    exact Prod.ext (Prod.mk.inj emb).1 (Subtype.ext (by linarith [mul_left_cancel₀ hr.ne' dep]))
  · change L ((p,j i n),r*(1-(1:ℝ)))=_
    rw [sub_self,mul_zero,zero]
  · apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    have he : (j true y.1,depth y.2)=(j false x.1,depth x.2) := (el p).injective e
    exact disjoint_left.mp disj (mem_range_self x.1) ⟨y.1,(Prod.mk.inj he).1⟩

theorem uniform_tame_material_readouts [IsManifold (𝓡∂ d) ∞ M] (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (disj : Disjoint (range (j false)) (range (j true)))
    (c : f.InnerNormalCollar ν R) (hR : 0<R) (g : P → ImmersedRegion d M N)
    (hb : ∀ p, f.boundary=(g p).boundary)
    (hs : ContMDiff (I.prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : P × M => (g z.1).map z.2))
    (hi : ∀ i p, Injective ((g p).boundaryMap ∘ j i)) (ji : ∀ i, Injective (j i))
    {w : ℝ} (hw : 0<w) :
    ∃ ρ : ℝ, 0<ρ ∧ ∃ q : P → TameParameterSpace.Point f.boundary ρ,
      ∃ A : Bool → P → TameParameterSpace.Point (RoundAnnulus.boundary d) ρ,
      ∃ m : Bool → C(P × RoundAnnulus.Source d,M), Continuous q ∧ (∀ p, (q p).f=g p) ∧
        (∀ i, Continuous (A i)) ∧ (∀ i p, Injective (A i p).f.map) ∧
        (∀ i p, InjOn (WorkingCollar.normalTube (A i p).f (A i p).normal) (univ ×ˢ Ioo (-ρ) ρ)) ∧
        (∀ i p x, (q p).f.map (m i (p,x))=(A i p).f.map x) ∧
        (∀ i p n, m i (p,(n,1))=(g p).boundary.inclusion (j i n)) ∧
        (∀ p, Disjoint (range (fun x => m false (p,x))) (range (fun x => m true (p,x)))) ∧
        ∃ r : ℝ, 0<r ∧ r<w ∧ ∀ i p x, (A i p).f.map x=(g p).boundaryMap (j i x.1) +
          readoutDepth r x.2 • (c.inducedNormal hR (g p) (hb p)).map (j i x.1) := by
  obtain ⟨r,hr,hrw,B,m,bb,sB,iB,hit,edge,phys,di⟩ := moving_collar_readouts j sj rj disj c hR g hb hs hi ji hw
  obtain ⟨h,hh,Q,cQ,qeq⟩ := c.exists_uniform_tame_family hR g hb hs
  let C := RoundAnnulus.collar d 0 2 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
  choose a ha A cA aeq tube using fun i => embedded_tame_readout_family C (by norm_num) (B i)
    (fun p => (bb i p).symm) (sB i) (iB i)
  let ρ := min h (min (a false) (a true))
  have hρ : 0<ρ := lt_min hh (lt_min (ha false) (ha true))
  have hq : ρ≤h := min_le_left _ _
  have hA (i : Bool) : ρ≤a i := (min_le_right _ _).trans (by cases i; exact min_le_left ..; exact min_le_right ..)
  let q (p : P) := (Q p).restrictScale hρ hq
  let A' (i : Bool) (p : P) := (A i p).restrictScale hρ (hA i)
  have eqA (i : Bool) (p : P) : (A' i p).f=B i p := aeq i p
  refine ⟨ρ,hρ,q,A',m,(TameParameterSpace.Point.continuous_restrictScale hρ hq).comp cQ,qeq,
    fun i => (TameParameterSpace.Point.continuous_restrictScale hρ (hA i)).comp (cA i),
    fun i p => (eqA i p).symm ▸ iB i p,fun i p => (tube i p).mono ?_,
    fun i p x => ?_,edge,di,r,hr,hrw,fun i p x => ?_⟩
  · exact fun z hz => ⟨hz.1,lt_of_le_of_lt (neg_le_neg (hA i)) hz.2.1,hz.2.2.trans_le (hA i)⟩
  · change (Q p).f.map (m i (p,x))=(A' i p).f.map x
    rw [qeq,eqA]; exact hit i p x
  · rw [eqA]; exact phys i p x

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.moving_collar_readouts
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.uniform_tame_material_readouts

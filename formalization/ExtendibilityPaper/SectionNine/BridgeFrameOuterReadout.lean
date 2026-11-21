import ExtendibilityPaper.SectionNine.BridgeFrameOuterTube
import ExtendibilityPaper.Geometry.RawFamilyParametricNormalEmbedding

/-! A short readout attached to a labeled boundary component throughout a
weak regular deformation. The material collar lifts on the entire source
boundary stay mutually disjoint even when other physical sheets overlap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Function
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

theorem short_material_readout_pair
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (j : Bool → X → N) (hj : ∀ i, Continuous (j i)) (hji : ∀ i, Injective (j i))
    {w : ℝ} (hw : 0<w)
    (c : f.InnerNormalCollar ν R) (hR : 0<R)
    (g : P → ImmersedRegion d M N) (hb : ∀ t, f.boundary=(g t).boundary)
    (hs : ContMDiff (I.prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : P × M => (g z.1).map z.2))
    (inj : ∀ i t, Injective ((g t).boundaryMap ∘ j i)) :
    ∃ (r : ℝ) (L : (P × N) × ℝ → M), 0<r ∧ r<w ∧
      (∀ p, (g p).CurvatureBound (c.inducedNormal hR (g p) (hb p)) (2*r)) ∧
      ContinuousOn L (univ ×ˢ Icc 0 r) ∧
      (∀ p, ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡∂ d) ∞
        (fun z : N × ℝ => L ((p,z.1),z.2)) (univ ×ˢ Icc 0 r)) ∧
      (∀ p, IsClosedEmbedding (fun z : N × Icc (0 : ℝ) r => L ((p,z.1),z.2))) ∧
      (∀ p n, L ((p,n),0)=(g p).boundary.inclusion n) ∧
      (∀ p n s, s∈Icc 0 r → (g p).map (L ((p,n),s))=
        (g p).boundaryMap n - s • (c.inducedNormal hR (g p) (hb p)).map n) ∧
      (∀ i p, IsClosedEmbedding (fun z : X × Icc (0:ℝ) r => (g p).map (L ((p,j i z.1),z.2)))) := by
  choose a ha tube using fun i => uniform_component_tube (j i) (hj i) (hji i) c hR g hb hs (inj i)
  obtain ⟨b,L,hbpos,cl,sl,el,start,phys⟩ := c.exists_uniform_parametric_closed_normal_embedding hR g hb hs
  let r := min (min (a false) (a true)/2) (min b (w/2))
  have hr : 0<r := lt_min (half_pos (lt_min (ha false) (ha true))) (lt_min hbpos (half_pos hw))
  have a2 (i : Bool) : 2*r≤a i := by
    have h := min_le_left (min (a false) (a true)/2) (min b (w/2))
    have h' : min (a false) (a true)≤a i := by cases i; exact min_le_left ..; exact min_le_right ..
    change 2*min (min (a false) (a true)/2) (min b (w/2))≤a i; linarith
  have ra (i : Bool) : r<a i := by linarith [a2 i]
  have rb : r≤b := (min_le_right _ _).trans (min_le_left _ _)
  let outer (x : Icc (0:ℝ) r) : Icc (0:ℝ) b := ⟨x.val,x.property.1,x.property.2.trans rb⟩
  have co : Continuous outer := continuous_subtype_val.subtype_mk _
  have ci (p : P) : Continuous (fun z : N × Icc (0 : ℝ) r => L ((p,z.1),z.2)) :=
    (el p).continuous.comp (continuous_fst.prodMk (co.comp continuous_snd))
  refine ⟨r,L,hr,((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hw),
    fun p => ((tube false p).1).mono (a2 false),cl.mono (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans rb⟩),fun p => (sl p).mono (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans rb⟩),fun p => (ci p).isClosedEmbedding ?_,
    start,fun p n s h => (phys p n s ⟨h.1,h.2.trans rb⟩).2,fun i p => ?_⟩
  · intro x y he
    have h : (x.1,outer x.2)=(y.1,outer y.2) := (el p).injective he
    exact Prod.ext ((Prod.mk.inj h).1) (Subtype.ext (congrArg (fun z : N × Icc (0 : ℝ) b => z.2.val) h))
  · apply ((g p).map.contMDiff.continuous.comp ((ci p).comp (((hj i).comp continuous_fst).prodMk continuous_snd))).isClosedEmbedding
    intro x y he
    have inside (s : Icc (0:ℝ) r) : -s.val∈Ioo (-(a i)) (a i) :=
      ⟨neg_lt_neg (s.property.2.trans_lt (ra i)),lt_of_le_of_lt (neg_nonpos.mpr s.property.1) (ha i)⟩
    have ee := (tube i p).2 (show (x.1,-x.2.val)∈(univ : Set X) ×ˢ Ioo (-(a i)) (a i) from ⟨mem_univ _,inside _⟩)
      (show (y.1,-y.2.val)∈(univ : Set X) ×ˢ Ioo (-(a i)) (a i) from ⟨mem_univ _,inside _⟩) (by
        change (g p).map (L ((p,j i x.1),x.2))=(g p).map (L ((p,j i y.1),y.2)) at he
        rw [(phys _ _ _ ⟨x.2.property.1,x.2.property.2.trans rb⟩).2,
          (phys _ _ _ ⟨y.2.property.1,y.2.property.2.trans rb⟩).2] at he
        simpa only [WorkingCollar.normalTube,neg_smul,sub_eq_add_neg] using he)
    exact Prod.ext ((Prod.mk.inj ee).1) (Subtype.ext (neg_injective (Prod.mk.inj ee).2))

theorem short_material_readouts
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (j : X → N) (hj : Continuous j) (hji : Injective j)
    (c : f.InnerNormalCollar ν R) (hR : 0<R)
    (g : P → ImmersedRegion d M N) (hb : ∀ t, f.boundary=(g t).boundary)
    (hs : ContMDiff (I.prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : P × M => (g z.1).map z.2))
    (inj : ∀ t, Injective ((g t).boundaryMap ∘ j)) :
    ∃ (r : ℝ) (L : (P × N) × ℝ → M), 0<r ∧
      ContinuousOn L (univ ×ˢ Icc 0 r) ∧
      (∀ p, ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡∂ d) ∞
        (fun z : N × ℝ => L ((p,z.1),z.2)) (univ ×ˢ Icc 0 r)) ∧
      (∀ p, IsClosedEmbedding (fun z : N × Icc (0 : ℝ) r => L ((p,z.1),z.2))) ∧
      (∀ p n, L ((p,n),0)=(g p).boundary.inclusion n) ∧
      (∀ p n s, s∈Icc 0 r → (g p).map (L ((p,n),s))=
        (g p).boundaryMap n - s • (c.inducedNormal hR (g p) (hb p)).map n) ∧
      (∀ p, IsClosedEmbedding (fun z : X × Icc (0:ℝ) r => (g p).map (L ((p,j z.1),z.2)))) := by
  obtain ⟨r,L,hr,_,_,cl,sl,el,start,phys,emb⟩ := short_material_readout_pair (fun _ => j) (fun _ => hj)
    (fun _ => hji) zero_lt_one c hR g hb hs (fun _ => inj)
  exact ⟨r,L,hr,cl,sl,el,start,phys,emb false⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.short_material_readouts

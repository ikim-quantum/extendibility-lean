import ExtendibilityPaper.SectionNine.BridgeFrameJoinReadout

/-! Smooth host and material readout families before, during, and after a
weak outer-boundary deformation. The material maps match at both joins. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] {f : ImmersedRegion d M N}

def readoutEndpoint : Bool → unitInterval | false => 0 | true => 1

structure ReadoutPhase (g : unitInterval → ImmersedRegion d M N) (δ : ℝ) where
  region : Bool → unitInterval → ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)
  mark : Bool → C(unitInterval × RoundAnnulus.Source d,M)
  boundary : ∀ i t, (region i t).boundary=RoundAnnulus.boundary d
  smooth : ∀ i, ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × RoundAnnulus.Source d => (region i z.1).map z.2)
  embedded : ∀ i t, Injective (region i t).map
  physical : ∀ i t x, (g t).map (mark i (t,x))=(region i t).map x
  disjoint : ∀ t, Disjoint (range (fun x => mark false (t,x))) (range (fun x => mark true (t,x)))
  clearance : ∀ t x y, δ≤dist ((region false t).map x) ((region true t).map y)

private theorem readout_width {w : Bool → Bool → ℝ} (hw : ∀ e i, 0<w e i) :
    ∃ a : ℝ, 0<a ∧ ∀ e i, a≤w e i := by
  refine ⟨min (min (w false false) (w false true)) (min (w true false) (w true true)),
    lt_min (lt_min (hw _ _) (hw _ _)) (lt_min (hw _ _) (hw _ _)),?_⟩
  intro e i; cases e <;> cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem readout_phases_of_weak_deformation (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (jo : ∀ i, IsOpen (range (j i))) (ji : ∀ i, Injective (j i))
    (dj : Disjoint (range (j false)) (range (j true)))
    {v : f.UnitNormal} {R : ℝ} (c : f.InnerNormalCollar v R) (hR : 0<R)
    (g : unitInterval → ImmersedRegion d M N) (hb : ∀ t, f.boundary=(g t).boundary)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (g z.1).map z.2))
    (hi : ∀ i t, Injective ((g t).boundaryMap ∘ j i))
    (a : (e : Bool) → Bool → MarkedAnnularEnd (g (readoutEndpoint e))) (T : Bool → Set M) (closed : ∀ e, IsClosed (T e))
    (apart : ∀ e i, Disjoint (a e i).source (a e (!i)).source)
    (cover : ∀ e i x, x∈(a e i).source ∨ x∈(a e (!i)).source ∨ x∈T e)
    (seam : ∀ e i x, x∈(a e i).source ∩ T e → ∃ n, x=(a e i).mark (n,0))
    (edge : ∀ e i, range ((g (readoutEndpoint e)).boundary.inclusion ∘ j i)=range (fun n => (a e i).mark (n,1)))
    {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ t n m, δ≤dist ((g t).boundaryMap (j false n)) ((g t).boundaryMap (j true m)))
    (endGap : ∀ e x, x∈(a e false).outer.image → ∀ y∈(a e true).outer.image, δ≤dist x y) :
    ∃ (A : ReadoutPhase g (δ/2)) (B : ∀ e, ReadoutPhase (fun _ => g (readoutEndpoint e)) (δ/2))
      (E : Bool → Bool → Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞),
      (∀ e i z, (B e).mark i (0,z)=(a e i).mark (E e i z)) ∧
      (∀ e i z, (B e).mark i (1,z)=A.mark i (readoutEndpoint e,z)) ∧
      ∀ e i t z, (B e).mark i (t,z)∈(a e i).source := by
  obtain ⟨r₀,hr₀,coll⟩ := c.exists_uniform_inducedNormal_collars hR g hb hs
  choose w hw join using fun e i => join_endpoint_readout (a e i) (a e (!i)) (closed e) (apart e i)
    (cover e i) (seam e i) (j i) (jo i) (edge e i) _ hr₀ (coll (readoutEndpoint e)).2.some
  obtain ⟨w₀,hw₀,lim⟩ := readout_width hw
  let cap := if 0<δ then min w₀ (δ/4) else w₀
  have pos : 0<cap := by
    by_cases h : 0<δ
    · simpa [cap,h] using And.intro hw₀ (div_pos h (by norm_num : (0:ℝ)<4))
    · simpa [cap,h] using hw₀
  have le : cap≤w₀ := by by_cases h : 0<δ <;> simp [cap,h]
  obtain ⟨r,hr,hrw,A,m,bd,sA,iA,phys,atEdge,rays,di⟩ := moving_collar_readouts j sj rj dj c hR g hb hs hi ji pos
  let endMark (e i : Bool) : C(RoundAnnulus.Source d,M) :=
    ⟨fun z => m i (readoutEndpoint e,z),(m i).continuous.comp (continuous_const.prodMk continuous_id)⟩
  choose E P J bP sP iP matchP contained start _ joinMark joinPhys using fun e i => join e i r hr
    (hrw.trans_le (le.trans (lim e i))) (A i (readoutEndpoint e)) (endMark e i)
    (iA i _) (phys i _) (atEdge i _) (rays i _)
  have close (i : Bool) (t : unitInterval) (z : RoundAnnulus.Source d) :
      dist ((A i t).map z) ((g t).boundaryMap (j i z.1))≤r := by
    rw [rays,dist_eq_norm,add_sub_cancel_left,norm_smul,(c.inducedNormal hR (g t) (hb t)).norm_one,mul_one,
      Real.norm_eq_abs,readoutDepth,abs_mul,abs_of_pos hr,abs_of_nonpos (sub_nonpos.mpr z.2.property.2)]
    nlinarith [mul_nonneg hr.le z.2.property.1]
  have midgap (t : unitInterval) (x y : RoundAnnulus.Source d) : δ/2≤dist ((A false t).map x) ((A true t).map y) := by
    by_cases hd : 0<δ
    · have cap' : cap≤δ/4 := by simp [cap,hd]
      have h := dist_triangle ((g t).boundaryMap (j false x.1)) ((A false t).map x) ((g t).boundaryMap (j true y.1))
      have near := close false t x
      rw [dist_comm] at near
      linarith [gap t x.1 y.1,close true t y,hrw.trans_le cap',
        dist_triangle ((A false t).map x) ((A true t).map y) ((g t).boundaryMap (j true y.1))]
    · linarith [dist_nonneg (x:=(A false t).map x) (y:=(A true t).map y)]
  let U : ReadoutPhase g (δ/2) := ⟨A,m,bd,sA,iA,phys,di,midgap⟩
  let V (e : Bool) : ReadoutPhase (fun _ => g (readoutEndpoint e)) (δ/2) := {
    region := fun i t => P e i t.val
    mark := fun i => ⟨fun p => J e i (p.1.val,p.2),(J e i).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
    boundary := fun i t => bP e i t.val
    smooth := fun i => (sP e i).comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
    embedded := fun i t => iP e i t.val
    physical := fun i t z => matchP e i t.val z
    disjoint := fun t => (apart e false).mono (by rintro _ ⟨x,rfl⟩; exact contained e false t.val x) (by rintro _ ⟨y,rfl⟩; exact contained e true t.val y)
    clearance := fun t x y => by
      have inside (i : Bool) (z : RoundAnnulus.Source d) : (P e i t.val).map z∈(a e i).outer.image := by
        obtain ⟨u,hu⟩ := contained e i t.val z
        exact (a e i).contained ⟨u,((a e i).physical u).symm.trans ((congrArg (g (readoutEndpoint e)).map hu).trans (matchP e i _ z))⟩
      exact (half_le_self hδ).trans (endGap e _ (inside false x) _ (inside true y)) }
  exact ⟨U,V,E,fun e i z => start e i z,fun e i z => joinMark e i z,fun e i t z => contained e i t.val z⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.readout_phases_of_weak_deformation

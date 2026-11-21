import ExtendibilityPaper.SectionNine.BridgeFrameCollarReadoutFamily

/-! At the prescribed geometric radius, the entire weak-path middle and
its two canonical annulus readouts are amplified together. -/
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

theorem amplified_collar_transport_inputs [IsManifold (𝓡∂ d) ∞ M] (j : Bool → RoundBall.Boundary d → N)
    (sj : ∀ i, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (j i))
    (rj : ∀ i x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (j i) x))
    (disj : Disjoint (range (j false)) (range (j true)))
    (c : f.InnerNormalCollar ν R) (hR : 0<R) (g : P → ImmersedRegion d M N)
    (hb : ∀ p, f.boundary=(g p).boundary)
    (hs : ContMDiff (I.prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : P × M => (g z.1).map z.2))
    (hi : ∀ i p, Injective ((g p).boundaryMap ∘ j i)) (ji : ∀ i, Injective (j i))
    {w : ℝ} (hw : 0<w) {Q δ : ℝ} (hQ : 0<Q) (hδ : 0≤δ)
    (gap : ∀ p x y, δ≤dist ((g p).boundaryMap (j false x)) ((g p).boundaryMap (j true y))) :
    ∃ k : ℝ, 1≤k ∧ ∃ q : P → TameParameterSpace.Point f.boundary Q,
      ∃ A : Bool → P → TameParameterSpace.Point (RoundAnnulus.boundary d) Q,
      ∃ m : Bool → C(P × RoundAnnulus.Source d,M), Continuous q ∧
        (∀ p x, (q p).f.map x=k • (g p).map x) ∧
        (∀ i, Continuous (A i)) ∧ (∀ i p, Injective (A i p).f.map) ∧
        (∀ i p, InjOn (WorkingCollar.normalTube (A i p).f (A i p).normal) (univ ×ˢ Ioo (-Q) Q)) ∧
        (∀ i p x, (q p).f.map (m i (p,x))=(A i p).f.map x) ∧
        (∀ i p n, m i (p,(n,1))=(g p).boundary.inclusion (j i n)) ∧
        (∀ p, Disjoint (range (fun x => m false (p,x))) (range (fun x => m true (p,x)))) ∧
        (∀ p x y, δ/2≤dist ((A false p).f.map x) ((A true p).f.map y)) ∧
        ∃ r : ℝ, 0<r ∧ r<w ∧ ∀ i p x, (A i p).f.map x=k • ((g p).boundaryMap (j i x.1) +
          readoutDepth r x.2 • (c.inducedNormal hR (g p) (hb p)).map (j i x.1)) := by
  let w' := if 0<δ then min w (δ/4) else w
  have hw' : 0<w' := by
    by_cases h : 0<δ
    · simpa only [w',ite_eq_left h] using lt_min hw (div_pos h (by norm_num : (0:ℝ)<4))
    · simpa [w',h] using hw
  have small : w'≤w := by by_cases h : 0<δ <;> simp [w',h]
  obtain ⟨ρ,hρ,q,A,m,cq,fq,ca,ia,ta,matchA,edge,dis,r,hr,hrw,phys⟩ := uniform_tame_material_readouts
    j sj rj disj c hR g hb hs hi ji hw'
  let k := TameParameterSpace.Point.amplifyFactor ρ Q
  have hk := TameParameterSpace.Point.one_le_amplifyFactor ρ Q
  have hkp := TameParameterSpace.Point.amplifyFactor_pos ρ Q
  let q' (p : P) := TameParameterSpace.Point.amplifyTo hρ Q hQ (q p)
  let A' (i : Bool) (p : P) := TameParameterSpace.Point.amplifyTo hρ Q hQ (A i p)
  have amp (i : Bool) (p : P) (x : RoundAnnulus.Source d) :
      (A' i p).f.map x=k • (A i p).f.map x := TameParameterSpace.Point.amplifyTo_map ..
  refine ⟨k,hk,q',A',m,(TameParameterSpace.Point.continuous_amplifyTo hρ Q hQ).comp cq,
    fun p x => ?_,fun i => (TameParameterSpace.Point.continuous_amplifyTo hρ Q hQ).comp (ca i),
    fun i p x y e => ia i p (smul_right_injective (M:=Ambient d) hkp.ne' ((amp i p x).symm.trans (e.trans (amp i p y)))),
    fun i p => ?_,fun i p x => ?_,edge,dis,fun p x y => ?_,r,hr,hrw.trans_le small,fun i p x => (amp i p x).trans (congrArg _ (phys i p x))⟩
  · change (TameParameterSpace.Point.amplifyTo hρ Q hQ (q p)).f.map x=_
    rw [TameParameterSpace.Point.amplifyTo_map,fq]
  · have room := TameParameterSpace.Point.le_amplifyFactor_mul hρ Q
    have sub : (univ : Set (RoundAnnulus.Boundary d)) ×ˢ Ioo (-Q) Q ⊆ univ ×ˢ Ioo (-(k*ρ)) (k*ρ) :=
      fun z hz => ⟨hz.1,lt_of_le_of_lt (neg_le_neg room) hz.2.1,hz.2.2.trans_le room⟩
    exact ((A i p).f.similarity_normalTube_injOn 0 k hkp (LinearIsometryEquiv.refl ℝ _) (ta i p)).mono sub
  · change (TameParameterSpace.Point.amplifyTo hρ Q hQ (q p)).f.map _=_
    rw [TameParameterSpace.Point.amplifyTo_map,amp,matchA]
  · rcases eq_or_lt_of_le hδ with h|h
    · subst δ; simpa only [zero_div] using (dist_nonneg : 0≤dist ((A' false p).f.map x) ((A' true p).f.map y))
    have near (i : Bool) (z : RoundAnnulus.Source d) :
        dist ((A i p).f.map z) ((g p).boundaryMap (j i z.1))≤r := by
      rw [phys,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,(c.inducedNormal hR (g p) (hb p)).norm_one,mul_one,
        readoutDepth,abs_mul,abs_of_pos hr,abs_of_nonpos (sub_nonpos.mpr z.2.property.2)]
      nlinarith [mul_nonneg hr.le z.2.property.1]
    have rsmall : r<δ/4 := hrw.trans_le (by simp [w',h])
    have tri := dist_triangle ((g p).boundaryMap (j false x.1)) ((A false p).f.map x) ((g p).boundaryMap (j true y.1))
    have tri' := dist_triangle ((A false p).f.map x) ((A true p).f.map y) ((g p).boundaryMap (j true y.1))
    have d' : δ/2≤dist ((A false p).f.map x) ((A true p).f.map y) := by
      have nl := near false x; rw [dist_comm] at nl
      linarith [gap p x.1 y.1,near true y]
    rw [amp,amp,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hkp]
    rw [dist_eq_norm] at d'
    exact d'.trans (le_mul_of_one_le_left (norm_nonneg _) hk)

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.amplified_collar_transport_inputs

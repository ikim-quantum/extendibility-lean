import ExtendibilityPaper.SectionNine.BridgeSpinePhysicalOrientation

/-! Boundary orientation of the change of markings is determined by the
two physical immersions and the side they occupy at each marked face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ}

private theorem choose_same_side (a b : ℝ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (pos : 0<a*b) :
    (1-s)*a+s*b ≠ 0 := by
  rcases mul_pos_iff.mp pos with h|h
  · have e := mul_nonneg (sub_nonneg.mpr hs.2) h.1.le
    rcases eq_or_lt_of_le hs.1 with h0|ht
    · rw [←h0]; simpa using h.1.ne'
    · exact (add_pos_of_nonneg_of_pos e (mul_pos ht h.2)).ne'
  · have e := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) h.1.le
    rcases eq_or_lt_of_le hs.1 with h0|ht
    · rw [←h0]; simpa using h.1.ne
    · exact (add_neg_of_nonpos_of_neg e (mul_neg_of_pos_of_neg ht h.2)).ne

/-- Agreement on the tangent hyperplane and passage to the same side give
two linear maps the same orientation. The transverse vector may have a
different derivative and arbitrary tangential shear in the two maps. -/
theorem face_frame_orientation (A C : Ambient d →L[ℝ] Ambient d) (hi : Injective A)
    (source target : Ambient d →L[ℝ] ℝ) (w : Ambient d) (hw : source w=1)
    (tangent : ∀ h, source h=0 → A h=C h ∧ target (A h)=0)
    (side : 0<target (A w)*target (C w)) : 0<LinearMap.det A.toLinearMap * LinearMap.det C.toLinearMap := by
  let P (t : ℝ) := (1-t) • A + t • C
  have inj (t) (ht : t∈Icc (0:ℝ) 1) : Injective (P t) := by
    apply (injective_iff_map_eq_zero (P t).toLinearMap).mpr
    intro z hz
    let h := z-source z • w
    have zero : source h=0 := by simp [h,hw]
    obtain ⟨agree,tan⟩ := tangent h zero
    have hc : P t h=A h := by
      change (1-t) • A h+t • C h=_
      rw [←agree,←add_smul,sub_add_cancel,one_smul]
    have split : z=h+source z • w := (sub_add_cancel _ _).symm
    have e : A h+source z • P t w=0 := by
      calc
        _ = P t (h+source z • w) := by rw [map_add,map_smul,hc]
        _ = 0 := split ▸ hz
    have value : target (P t w)=(1-t)*target (A w)+t*target (C w) := by
      change target ((1-t) • A w+t • C w)=_
      simp
    have projected := congrArg target e
    simp only [map_add,map_smul,map_zero,tan,zero_add,smul_eq_mul,value] at projected
    have sz := (mul_eq_zero.mp projected).resolve_right (choose_same_side _ _ t ht side)
    rw [sz,zero_smul,add_zero] at e
    have eh : h=0 := hi (e.trans A.map_zero.symm)
    simpa [sz,eh] using split
  let D (t : ℝ) := LinearMap.det (P t).toLinearMap
  have cont : Continuous D := ContinuousLinearMap.continuous_det.comp
    (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const))
  have nz (t) (ht : t∈Icc (0:ℝ) 1) : D t≠0 :=
    (LinearEquiv.ofInjectiveEndo (P t).toLinearMap (inj t ht)).isUnit_det'.ne_zero
  have h0 : D 0=LinearMap.det A.toLinearMap := by simp [D,P]
  have h1 : D 1=LinearMap.det C.toLinearMap := by simp [D,P]
  rw [←h0,←h1]
  rcases lt_or_gt_of_ne (nz 0 ⟨le_rfl,zero_le_one⟩) with hn|hp
  · apply mul_pos_of_neg_of_neg hn
    by_contra bad
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one cont.continuousOn (show 0∈Icc (D 0) (D 1) from ⟨hn.le,le_of_not_gt bad⟩)
    exact nz t ht eq
  · apply mul_pos hp
    by_contra bad
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' zero_le_one cont.continuousOn (show 0∈Icc (D 1) (D 0) from ⟨le_of_not_gt bad,hp.le⟩)
    exact nz t ht eq

variable [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- Differential of a physical immersion expressed in the coordinates of
another immersion of the same material. -/
def physicalFrame (f j : ImmersedRegion d M N) (x : M) : Ambient d ≃L[ℝ] Ambient d :=
  let E (g : ImmersedRegion d M N) := LinearEquiv.ofInjectiveEndo
    (mfderiv (𝓡∂ d) (𝓡 d) g.map x).toLinearMap (g.differential_injective x)
  ((E j).symm.trans (E f)).toContinuousLinearEquiv

theorem det_physicalFrame (f j : ImmersedRegion d M N) (x : M) :
    LinearMap.det (physicalFrame f j x).toLinearMap = materialJacobian f x / materialJacobian j x := by
  let J := LinearEquiv.ofInjectiveEndo (mfderiv (𝓡∂ d) (𝓡 d) j.map x).toLinearMap (j.differential_injective x)
  let F := LinearEquiv.ofInjectiveEndo (mfderiv (𝓡∂ d) (𝓡 d) f.map x).toLinearMap (f.differential_injective x)
  change LinearMap.det (F.toLinearMap.comp J.symm.toLinearMap) = LinearMap.det F.toLinearMap / LinearMap.det J.toLinearMap
  rw [LinearMap.det_comp,eq_div_iff J.isUnit_det'.ne_zero,mul_assoc,LinearEquiv.det_symm_mul_det,mul_one]


def CoorientedFaceMatch (A B : Ambient d ≃L[ℝ] Ambient d) (L : Ambient d →L[ℝ] Ambient d) : Prop :=
  ∃ (source target : Ambient d →L[ℝ] ℝ) (w : Ambient d), source w=1 ∧
    (∀ h, source h=0 → A h=B (L h) ∧ target (A h)=0) ∧ 0<target (A w)*target (B (L w))

private theorem match_product {A B : Ambient d ≃L[ℝ] Ambient d} {L : Ambient d →L[ℝ] Ambient d}
    (h : CoorientedFaceMatch A B L) : 0<LinearMap.det A.toLinearMap *
      (LinearMap.det B.toLinearMap * LinearMap.det L.toLinearMap) := by
  obtain ⟨source,target,w,hw,tan,side⟩ := h
  have pos := face_frame_orientation A.toContinuousLinearMap (B.toContinuousLinearMap.comp L)
    A.injective source target w hw tan side
  change 0<LinearMap.det A.toLinearMap * LinearMap.det (B.toLinearMap.comp L.toLinearMap) at pos
  rwa [LinearMap.det_comp] at pos

variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
  {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M'] [T2Space M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']

/-- Local agreement of physical tangents and the inward side at one point
on each face suffices to realize the two prescribed boundary identifications.
Orientation signs are derived by following both physical immersions across the source. -/
theorem identify_cooriented_round_sources (hd : 2≤d) (j f : ImmersedRegion d M N)
    (k g : ImmersedRegion d M' N') (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (model' : range k.map=roundSource u v r) (φ ψ : SphereMark d)
    (x y : M) (x' y' : M') (hx : j.map x∈sphere u r) (hy : j.map y∈sphere v r)
    (hx' : k.map x'∈sphere u r) (hy' : k.map y'∈sphere v r)
    (near : CoorientedFaceMatch (physicalFrame f j x) (physicalFrame g k x') (fderiv ℝ (radialMark φ) v))
    (far : CoorientedFaceMatch (physicalFrame f j y) (physicalFrame g k y') (fderiv ℝ (radialMark ψ) u)) :
    ∃ E : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞,
      (∀ z (n : RoundBall.Boundary d), j.map z=u+r • n.val → k.map (E z)=u+r • (φ n : Ambient d)) ∧
      (∀ z (n : RoundBall.Boundary d), j.map z=v+r • n.val → k.map (E z)=v+r • (ψ n : Ambient d)) := by
  apply identify_compatibly_marked_round_sources hd j k ij ik u v hu hv sep hr hl model model' φ ψ
  have F := round_face_orientation hd f j ij u v hu hv sep hr hl model (Or.inl hx) (Or.inr hy)
  have G := round_face_orientation hd g k ik u v hu hv sep hr hl model' (Or.inl hx') (Or.inr hy')
  rw [←det_physicalFrame,←det_physicalFrame] at F G
  have a := match_product near
  have b := match_product far
  by_contra h
  have bound := mul_nonpos_of_nonneg_of_nonpos (mul_pos F G).le (le_of_not_gt h)
  have pos := mul_pos a b
  ring_nf at pos bound
  exact (not_lt_of_ge bound) pos
end ExtendibilityPaper.SectionNine.BridgeSpine

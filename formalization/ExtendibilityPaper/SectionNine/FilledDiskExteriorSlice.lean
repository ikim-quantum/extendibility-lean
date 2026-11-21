import ExtendibilityPaper.SectionNine.FilledDiskExteriorAmbient
import ExtendibilityPaper.Geometry.RawNormalTubeSmoothInverse
import ExtendibilityPaper.Geometry.RoundAnnulusTame

/-! Smooth material angle coordinates on a physical neighborhood of every
slice of a one-sided smoothly embedded closed annulus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.FilledDiskExterior
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

private abbrev Ann (d : ℕ) [NeZero d] :=
  ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)

private def shorten (s : I) (p : RoundAnnulus.Source d) : RoundAnnulus.Source d :=
  (p.1, s * p.2)

private theorem smooth_shorten (s : I) : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (@shorten d s) := by
  have h : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (@shorten d s) := by
    apply contMDiff_fst.prodMk
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    refine ⟨continuous_const.mul continuous_snd,?_⟩
    change ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ (fun p : RoundAnnulus.Source d => s.val*p.2.val)
    exact contMDiff_const.mul ((contMDiff_subtypeVal_Icc (x:=(0:ℝ)) (y:=1)).comp contMDiff_snd)
  exact (ProductHalfSpaceModel.contMDiff_toHalfSpace d (RoundAnnulus.Source d)).comp
    (h.comp (ProductHalfSpaceModel.contMDiff_fromHalfSpace d (RoundAnnulus.Source d)))

private theorem shorten_derivative (s : I) (hs : 0<s.val) (p : RoundAnnulus.Source d) :
    Function.Injective (mfderiv (𝓡∂ d) (𝓡∂ d) (shorten s) p) := by
  let f := RoundAnnulus.physicalMap d 0 2 1
  have hcomp : f ∘ shorten s = RoundAnnulus.physicalMap d 0 2 s.val := by
    ext1 q
    simp [f,shorten,RoundAnnulus.physicalMap,RoundAnnulus.radius]
  have hi := RoundAnnulus.physicalMap_derivative_injective_half d 0 2 s.val hs
    (lt_of_le_of_lt s.property.2 (by norm_num)) p
  rw [←hcomp,mfderiv_comp p ((RoundAnnulus.contMDiff_physicalMap_half d 0 2 1).mdifferentiableAt
    (by simp)) ((smooth_shorten s).mdifferentiableAt (by simp))] at hi
  exact fun _ _ h => hi (congrArg (mfderiv (𝓡∂ d) (𝓡 d) f (shorten s p)) h)

private def subannulus (A : Ann d) (s : I) (hs : 0<s.val) : Ann d where
  boundary := RoundAnnulus.boundary d
  map := ⟨A.map ∘ shorten s,A.map.contMDiff.comp (smooth_shorten s)⟩
  differential_injective p := by
    change Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (A.map ∘ shorten s) p)
    rw [mfderiv_comp p (A.map.contMDiff.mdifferentiableAt (by simp))
      ((smooth_shorten s).mdifferentiableAt (by simp))]
    exact (A.differential_injective _).comp (shorten_derivative s hs p)

private theorem subannulus_injective (A : Ann d) (hi : Function.Injective A.map)
    (s : I) (hs : 0<s.val) : Function.Injective (subannulus A s hs).map := by
  intro p q h
  have h' := hi h
  have hangle := congrArg (fun z : RoundAnnulus.Source d => z.1) h'
  exact Prod.ext hangle (Subtype.ext (mul_left_cancel₀ hs.ne' (congrArg (fun z : RoundAnnulus.Source d => z.2.val) h')))

private theorem annulus_boundary_tube (A : Ann d) (hb : A.boundary=RoundAnnulus.boundary d)
    (ha : Function.Injective A.map) :
    ∃ (ν : A.UnitNormal) (r : ℝ), 0<r ∧ A.CurvatureBound ν r ∧
      InjOn (WorkingCollar.normalTube A ν) (univ ×ˢ Ioo (-r) r) := by
  let u := RoundAnnulus.collar d 0 4 2 1 (by norm_num) (by norm_num) (by norm_num)
  let ν := u.inducedNormal zero_lt_one A hb.symm
  obtain ⟨κ,hκ,hcurv⟩ := u.exists_inducedNormal_curvatureBound zero_lt_one A hb.symm
  let T := WorkingCollar.normalTube A ν
  have hcont : Continuous T :=
    (A.boundaryMap.contMDiff.continuous.comp continuous_fst).add
      (continuous_snd.smul (ν.map.contMDiff.continuous.comp continuous_fst))
  let Z := (univ : Set (RoundAnnulus.Boundary d)) ×ˢ ({0} : Set ℝ)
  have hZ : IsCompact Z := isCompact_univ.prod isCompact_singleton
  have hi : InjOn T Z := by
    rintro ⟨x,s⟩ ⟨_,hs⟩ ⟨y,t⟩ ⟨_,ht⟩ h
    obtain rfl : s = 0 := hs
    obtain rfl : t = 0 := ht
    refine Prod.ext ?_ rfl
    apply A.boundary.embedding.injective
    apply ha
    change A.boundaryMap x + (0 : ℝ) • ν.map x = A.boundaryMap y + (0 : ℝ) • ν.map y at h
    change A.boundaryMap x=A.boundaryMap y
    simpa using h
  obtain ⟨W,hW,hZW,hWi⟩ := hi.exists_isOpen_superset hZ (fun _ _ => hcont.continuousAt) (by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    obtain rfl : t = 0 := ht
    obtain ⟨V,hV,hx,hVi⟩ := WorkingCollar.normalTube_injOn_open hcurv hκ x 0 (by simpa using hκ)
    exact ⟨V,hV.mem_nhds hx,hVi⟩)
  obtain ⟨B,V,_,hV,hB,hV₀,hprod⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hW hZW
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hV₀ (mem_singleton (0:ℝ))))
  let r := min δ κ
  refine ⟨ν,r,lt_min hδ hκ,hcurv.mono (min_le_right _ _),hWi.mono ?_⟩
  rintro ⟨x,t⟩ ⟨_,ht⟩
  apply hprod
  refine ⟨hB (mem_univ x),hball ?_⟩
  rw [mem_ball, Real.dist_eq, sub_zero]
  exact (abs_lt.mpr ht).trans_le (min_le_left _ _)

private theorem annulus_angles (A : Ann d) (hb : A.boundary=RoundAnnulus.boundary d)
    (ha : Function.Injective A.map) :
    ∃ (U : Set (Ambient d)) (π : Ambient d → RoundBall.Boundary d), IsOpen U ∧
      range A.boundaryMap ⊆ U ∧ ContMDiffOn (𝓡 d) (𝓡 (d-1)) ∞ π U ∧
      ∀ n, π (A.boundaryMap n)=RoundAnnulus.RadialCollar.boundaryProjection d n := by
  classical
  obtain ⟨ν,r,hr,hc,hi⟩ := annulus_boundary_tube A hb ha
  let U := thickening r (range A.boundaryMap)
  let e := A.normalTubeHomeomorph ν hi hr
  let k (z : Ambient d) := if h:z∈U then (e.symm ⟨z,h⟩).val
    else (Sum.inl (RoundBall.boundaryBasepoint d), (0:ℝ))
  have hk (z : U) : k z.val=(e.symm z).val := by simp [k,z.property]
  have hkc : ContinuousOn k U := continuousOn_iff_continuous_domRestrict.mpr (by
    change Continuous (fun z : U => k z.val)
    simp only [hk]
    exact continuous_subtype_val.comp e.symm.continuous)
  let j (z : Ambient d) := ((k z).1,-(k z).2)
  have hj := WorkingCollar.contMDiffOn_signedNormalTube_lift (IP:=𝓡 d) hc hr
    (hkc.fst.prodMk hkc.snd.neg : ContinuousOn j U) (fun z hz => by
      change |-(k z).2|<r
      rw [abs_neg,show k z=(e.symm ⟨z,hz⟩).val from hk ⟨z,hz⟩]
      exact abs_lt.mpr (e.symm ⟨z,hz⟩).property.2) (h:=id) contMDiffOn_id (fun z hz => by
        change A.boundaryMap (k z).1 - (-(k z).2) • ν.map (k z).1=z
        rw [neg_smul,sub_neg_eq_add,show k z=(e.symm ⟨z,hz⟩).val from hk ⟨z,hz⟩]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩))
  refine ⟨U,RoundAnnulus.RadialCollar.boundaryProjection d ∘ Prod.fst ∘ j,
    isOpen_thickening,self_subset_thickening hr _,?_,?_⟩
  · exact (RoundAnnulus.RadialCollar.contMDiff_boundaryProjection d).comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn hj)
  · intro n
    let p : univ ×ˢ Ioo (-r) r := ⟨(n,0),trivial,by simpa using hr,hr⟩
    have he : (e p).val=A.boundaryMap n := by change A.boundaryMap n+(0:ℝ) • ν.map n=_; simp
    change RoundAnnulus.RadialCollar.boundaryProjection d (k (A.boundaryMap n)).1=_
    rw [←he,hk (e p),e.symm_apply_apply]

/-- Every material slice of the original one-sided annulus has smooth
angular coordinates on an ambient neighborhood. -/
theorem exists_slice_retraction
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (ha : Function.Injective A.map) (s : I) :
    ∃ (U : Set (Ambient d)) (π : Ambient d → RoundBall.Boundary d), IsOpen U ∧
      range (fun n => A.map (n,s)) ⊆ U ∧ ContMDiffOn (𝓡 d) (𝓡 (d-1)) ∞ π U ∧
      ∀ n, π (A.map (n,s))=n := by
  by_cases hs : 0<s.val
  · let B := subannulus A s hs
    obtain ⟨U,π,hU,hBU,hπ,hp⟩ := annulus_angles B rfl (subannulus_injective A ha s hs)
    have h (n : RoundBall.Boundary d) : B.boundaryMap (.inr n)=A.map (n,s) := by
      apply congrArg A.map
      exact Prod.ext rfl (mul_one s)
    refine ⟨U,π,hU,?_,hπ,fun n => (congrArg π (h n).symm).trans (hp (.inr n))⟩
    rintro _ ⟨n,rfl⟩
    exact hBU ⟨_ ,h n⟩
  · have hs0 : s=0 := Subtype.ext (le_antisymm (le_of_not_gt hs) s.property.1)
    subst s
    let B := subannulus A 1 zero_lt_one
    obtain ⟨U,π,hU,hBU,hπ,hp⟩ := annulus_angles B rfl (subannulus_injective A ha 1 zero_lt_one)
    have h (n : RoundBall.Boundary d) : B.boundaryMap (.inl n)=A.map (n,0) := by
      apply congrArg A.map
      exact Prod.ext rfl (mul_zero 1)
    refine ⟨U,π,hU,?_,hπ,fun n => (congrArg π (h n).symm).trans (hp (.inl n))⟩
    rintro _ ⟨n,rfl⟩
    exact hBU ⟨_ ,h n⟩

end ExtendibilityPaper.SectionNine.FilledDiskExterior
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_slice_retraction do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"

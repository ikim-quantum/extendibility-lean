import ExtendibilityPaper.SectionNine.ReversePhysicalHoledRegion
import ExtendibilityPaper.Geometry.SmoothLevelTangentRange
import ExtendibilityPaper.Geometry.FixedBoundaryNormalFamily

/-! Transfer of the original annulus's quantitative inward normal collar
and curvature bound to the physical regular defining function of its hole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry ImmersedRegion
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

omit [NeZero d] in
private theorem negative_normal_value {g : Ambient d→ℝ} (hg : ContDiff ℝ ∞ g)
    (z : Ambient d) (hreg : 0<‖fderiv ℝ g z‖) {R : ℝ} (hR : 0<R) :
    ∃ t ∈ Ioo 0 R, g (z-t • SmoothLevel.normal g z)<g z := by
  let f (u : ℝ) := g (z+u • SmoothLevel.normal g z)
  have hpos : ∀ᶠ u : ℝ in 𝓝[<] 0, 0<u⁻¹*(f u-f 0) := by
    simpa only [zero_add,smul_eq_mul] using
      (SmoothLevel.hasDerivAt_normal_offset hg hreg).tendsto_slope_zero_left.eventually
        (lt_mem_nhds hreg)
  have hneg : ∀ᶠ u : ℝ in 𝓝[<] 0, u<0 := self_mem_nhdsWithin
  have hbound : ∀ᶠ u : ℝ in 𝓝[<] 0, -R<u := nhdsWithin_le_nhds (lt_mem_nhds (by linarith : -R<(0:ℝ)))
  obtain ⟨u,hu,hb,hp⟩ := (hneg.and (hbound.and hpos)).exists
  have hlt : f u<f 0 := by
    by_contra! hh
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hu.le) (sub_nonneg.mpr hh)) hp)
  refine ⟨-u,⟨by linarith,by linarith⟩,?_⟩
  simpa [f] using hlt

private theorem inward_ray_formula {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R : ℝ}
    (u : f.InnerNormalCollar ν R) (n : N) {t : ℝ} (ht : t∈Ico 0 R) :
    (n,WorkingCollar.inwardHalf t)∈u.chart.source ∧
    f.map (u.chart (n,WorkingCollar.inwardHalf t))=f.boundaryMap n-t • ν.map n := by
  have hco : collarParameter (n,WorkingCollar.inwardHalf t)=t := max_eq_right ht.1
  have hsource : (n,WorkingCollar.inwardHalf t)∈u.chart.source := by
    rw [u.source_eq]
    change collarParameter (n,WorkingCollar.inwardHalf t)<R
    rw [hco]
    exact ht.2
  exact ⟨hsource,(u.normal_formula _ hsource).trans (by rw [hco])⟩

theorem hole_face_orthogonal (f : ImmersedRegion d M N) (face : Set N) (ho : IsOpen face)
    {g : Ambient d→ℝ} (hg : ContDiff ℝ ∞ g) {a : ℝ}
    (hface : f.boundaryMap '' face={z | g z=a}) :
    ∀ n∈face, ∀v, inner ℝ (SmoothLevel.normal g (f.boundaryMap n)) (f.boundaryDerivative n v)=0 := by
  have hlev (n : N) (hn : n∈face) : g (f.boundaryMap n)=a := by
    have he : f.boundaryMap n∈f.boundaryMap '' face := mem_image_of_mem _ hn
    rwa [hface] at he
  have horth (n : N) (hn : n∈face) (v : TangentSpace (𝓡 (d-1)) n) :
      inner ℝ (SmoothLevel.normal g (f.boundaryMap n)) (f.boundaryDerivative n v)=0 := by
    apply SmoothLevel.normal_orthogonal
    have he : (g ∘ f.boundaryMap) =ᶠ[𝓝 n] (fun _ => a) :=
      Filter.mem_of_superset (ho.mem_nhds hn) (fun n' hn' => hlev n' hn')
    have hchain := ((hg.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.comp n
      ((f.boundaryMap.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv
    have hzero := he.mfderiv_eq (I:=𝓡 (d-1)) (I':=𝓘(ℝ,ℝ))
    rw [mfderiv_const] at hzero
    have hv := congrArg (fun D : TangentSpace (𝓡 (d-1)) n →L[ℝ] ℝ => D v) (hchain.symm.trans hzero)
    exact hv
  exact horth

/-- The oriented geometric normal on a retained hole face, for any actual
inward collar of the annulus. -/
theorem hole_face_normal (f : ImmersedRegion d M N) {R : ℝ} (hR : 0<R) {ν : f.UnitNormal}
    (u : f.InnerNormalCollar ν R) (face : Set N) (ho : IsOpen face)
    {g : Ambient d→ℝ} (hg : ContDiff ℝ ∞ g) {a : ℝ}
    (reg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
    (hface : f.boundaryMap '' face={z | g z=a}) (hside : ∀x : M, a≤g (f.map x)) :
    ∀n∈face, SmoothLevel.normal g (f.boundaryMap n) = -ν.map n := by
  have hlev (n : N) (hn : n∈face) : g (f.boundaryMap n)=a := by
    have he : f.boundaryMap n∈f.boundaryMap '' face := mem_image_of_mem _ hn
    rwa [hface] at he
  have horth := hole_face_orthogonal f face ho hg hface
  have hnrm (n : N) (hn : n∈face) : SmoothLevel.normal g (f.boundaryMap n) = -ν.map n := by
    have hreg := reg _ (hlev n hn)
    rcases ν.eq_or_eq_neg_of_orthogonal n _ (SmoothLevel.norm_normal g hreg)
      (fun v => (real_inner_comm ..).trans (horth n hn v)) with he | he
    · obtain ⟨t,ht,hbad⟩ := negative_normal_value hg _ hreg hR
      have h := hside (u.chart (n,WorkingCollar.inwardHalf t))
      rw [(inward_ray_formula u n ⟨ht.1.le,ht.2⟩).2,←he] at h
      rw [hlev n hn] at hbad
      exact (not_lt_of_ge h hbad).elim
    · exact he
  exact hnrm

/-- On the hole face of an actual tame annulus the scalar outward normal
points into the annulus. Its physical one-sided strip is injective and its
tangential derivative has the given curvature bound, independently of how
the material sphere is marked. -/
theorem quantitative_hole_face (f : ImmersedRegion d M N) (hi : Function.Injective f.map)
    {R : ℝ} (htame : f.IsTame R) (face : Set N) (ho : IsOpen face)
    {g : Ambient d→ℝ} (hg : ContDiff ℝ ∞ g) {a : ℝ}
    (reg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
    (hface : f.boundaryMap '' face={z | g z=a})
    (hside : ∀x : M, a≤g (f.map x)) :
    (∀ r, 0≤r → r<R → InjOn (NormalTube.normalMap
      (fun z : {z : Ambient d | g z=a} => z.val) (fun z => SmoothLevel.normal g z.val))
      (univ ×ˢ Icc 0 r)) ∧
    ∀ z : Ambient d, g z=a → ∀ v : Ambient d, fderiv ℝ g z v=0 →
      R*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖ := by
  obtain ⟨hR,ν,hc,⟨u⟩⟩ := htame
  have horth := hole_face_orthogonal f face ho hg hface
  have hnrm := hole_face_normal f hR u face ho hg reg hface hside
  constructor
  · intro r _ hr
    rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ he
    obtain ⟨n,hn,hx⟩ := (show x.val∈f.boundaryMap '' face by rw [hface]; exact x.property)
    obtain ⟨m,hm,hy⟩ := (show y.val∈f.boundaryMap '' face by rw [hface]; exact y.property)
    have htn := inward_ray_formula u n (t:=t) ⟨ht.1,ht.2.trans_lt hr⟩
    have hsm := inward_ray_formula u m (t:=s) ⟨hs.1,hs.2.trans_lt hr⟩
    change x.val+t • SmoothLevel.normal g x.val=y.val+s • SmoothLevel.normal g y.val at he
    rw [←hx,←hy,hnrm n hn,hnrm m hm,smul_neg,smul_neg,←sub_eq_add_neg,←sub_eq_add_neg] at he
    have hnm := u.chart.injOn htn.1 hsm.1 (hi (htn.2.trans (he.trans hsm.2.symm)))
    have hnm' := congrArg (fun q : N×EuclideanHalfSpace 1 => q.1) hnm
    have hts := congrArg (fun q : N×EuclideanHalfSpace 1 => q.2.val 0) hnm
    refine Prod.ext (Subtype.ext (hx.symm.trans ((congrArg f.boundaryMap hnm').trans hy))) ?_
    simpa only [WorkingCollar.inwardHalf_coord,max_eq_right ht.1,max_eq_right hs.1] using hts
  · intro z hz v hv
    obtain ⟨n,hn,rfl⟩ := (show z∈f.boundaryMap '' face by rw [hface]; exact hz)
    let D := f.boundaryDerivative n
    have hD : LinearMap.range D.toLinearMap=normalHyperplane (SmoothLevel.normal g (f.boundaryMap n)) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro w ⟨b,rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth n hn b)
      · rw [LinearMap.finrank_range_of_inj (f.boundaryDerivative_injective n),
          finrank_normalHyperplane _ (SmoothLevel.norm_normal g (reg _ hz))]
        simpa only [finrank_euclideanSpace_fin] using
          (tangentSpaceCastModel (𝓡 (d-1)) n).toLinearEquiv.finrank_eq
    have hvr : v∈LinearMap.range D.toLinearMap := by
      rw [hD]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (SmoothLevel.normal_orthogonal g _ hv)
    obtain ⟨b,hb⟩ := hvr
    have he : (fun n' => -ν.map n') =ᶠ[𝓝 n] (SmoothLevel.normal g ∘ f.boundaryMap) :=
      Filter.mem_of_superset (ho.mem_nhds hn) fun n' hn' => (hnrm n' hn').symm
    have hnormal := (SmoothLevel.contDiffAt_normal hg (reg _ hz)).differentiableAt (by simp)
    have hchain := hnormal.hasFDerivAt.hasMFDerivAt.comp n
      ((f.boundaryMap.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt)
    have hneg := (ν.map.contMDiff.mdifferentiableAt (x:=n) (by simp)).hasMFDerivAt.neg
    have heq := (hneg.congr_of_eventuallyEq_abuse he.symm).mfderiv
    have heq' := hchain.mfderiv.symm.trans heq
    have hval := congrArg (fun T : TangentSpace (𝓡 (d-1)) n →L[ℝ] Ambient d => T b) heq'
    change fderiv ℝ (SmoothLevel.normal g) (f.boundaryMap n) (D b) = -(ν.derivative n b) at hval
    change D b=v at hb
    rw [←hb,hval,norm_neg]
    exact hc n b

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.quantitative_hole_face do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"

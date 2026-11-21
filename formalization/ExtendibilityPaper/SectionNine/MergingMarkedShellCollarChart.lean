import ExtendibilityPaper.SectionNine.MergingEndCutRelative
import ExtendibilityPaper.SectionNine.MergingSmoothCutUndoShift

/-!
# The flat attaching collar chart of a contact face

For each cut of the merging tube this module constructs one smooth chart of
the ambient space

  `c : ℝ × Ambient m → Ambient (m+1)`,   `c (t,x)`,

defined on `(-b/48, b/48) × Ambient m`, in which the contact face of the
rounded middle and the rounded end shell is the closed unit ball at depth
zero and the two rounded pieces are the two half-collars.

The chart is the adapted cut collar of `MergingSmoothCutUndoCollar` in a new
disk variable. An adapted collar has the round ball of some radius as the
whole cutting disk, and the flat face is the smaller region `V_j ≤ -c·b` of
it, which is not round in the collar's disk variable. That region is the
image of the closed unit ball under the composition of the actual immersion
of the face with the inverse of the collar chart, hence a smooth closed
disk of the model space; the library rounding of smooth disks then gives a
diffeomorphism of the model space taking the closed unit ball onto it. No
flatness of an arbitrary collar is assumed.

* `exists_disk_of_local_embedding`: a map which is smooth near the closed
  unit ball, injective on it and regular on it restricts to a smooth disk.
* `exists_face_param`: the flat face as the image of the closed unit ball
  under an immersion whose whole image is at the cutting height.
* `ContactCollar`: the properties of the chart.
* `exists_contact_collar`: the chart exists at each cut.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

/-- A map of the model space which is smooth near the closed unit ball,
injective on it and has injective derivative at its points is a smooth
disk. -/
theorem exists_disk_of_local_embedding {m : ℕ} [NeZero m] {κ : Ambient m → Ambient m}
    {U : Set (Ambient m)} (openU : IsOpen U) (cover : closedBall (0 : Ambient m) 1 ⊆ U)
    (sκ : ContDiffOn ℝ ∞ κ U) (inj : InjOn κ (closedBall 0 1))
    (reg : ∀ x ∈ closedBall (0 : Ambient m) 1, Injective (fderiv ℝ κ x)) :
    ∃ D : SmoothDiskEmbedding m, ∀ x : RoundBall.Source m, D.map x = κ x.val := by
  have smooth : ContMDiff (𝓡∂ m) (𝓡 m) ∞ (κ ∘ fun x : RoundBall.Source m => x.val) :=
    sκ.contMDiffOn.comp_contMDiff (RoundBall.contMDiff_coe m) fun x => cover x.property
  refine ⟨{ map := ⟨κ ∘ fun x : RoundBall.Source m => x.val,smooth⟩
            injective := fun x y h => Subtype.ext (inj x.property y.property h)
            differential_injective := ?_ },fun _ => rfl⟩
  intro x
  have inner := ((RoundBall.contMDiff_coe m).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have outer : HasMFDerivAt (𝓡 m) (𝓡 m) κ x.val (fderiv ℝ κ x.val) :=
    ((sκ.contDiffAt (openU.mem_nhds (cover x.property))).differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt
  have whole := outer.comp x inner
  change Injective (mfderiv (𝓡∂ m) (𝓡 m) (κ ∘ fun x : RoundBall.Source m => x.val) x)
  rw [whole.mfderiv]
  exact (reg x.val x.property).comp (RoundBall.mfderiv_coe_injective m x)

section General
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
variable {b c : ℝ} (H : TubeData F i ν s b c)
include H

/-- **The flat face as an immersed unit ball at the cutting height.** The
whole image of the immersion, not only the face, has height `U = -b/16`. -/
theorem exists_face_param (hc : c ≤ 1/128) (j : Bool) :
    ∃ ι : normalHyperplane (capAxis i j) → Ambient d,
      ContDiff ℝ ∞ ι ∧ Injective ι ∧ (∀ v, Injective (fderiv ℝ ι v)) ∧
      ι '' closedBall (0 : normalHyperplane (capAxis i j)) 1 = cutFace F i ν hs tube j b c ∧
      ∀ v, seamTop F outN outTube b (ι v) = -b/16 := by
  have hb := H.hb
  have hbs := H.hbs
  have hb' : (0:ℝ) < 7*b/8 := by positivity
  have hbs' : 7*b/8 ≤ s/4 := by linarith
  have hc' := cutFaceDepth_pos H.hc0
  obtain ⟨r,hr,Θ,hΘ⟩ := exists_diffeomorph_attachingPlanar F i ν hs tube H.curv H.dim j
    (H.reach j) (b := 7*b/8) (c := cutFaceDepth c) hb' hbs' (by linarith) (cutFaceDepth_le hc)
  let S := ConfinedOuterEnlargement.centeredDilation (0 : normalHyperplane (capAxis i j)) r hr
  have hS : S '' closedBall 0 1 = closedBall 0 r := by
    have eq : (⇑S) = fun x => r • x := by
      funext x
      simp [S]
    rw [eq, Metric.smul_image_closedBall hr.ne']
    simp [Real.norm_of_nonneg hr.le]
  let Ξ := S.trans Θ
  have hΞ : Ξ '' closedBall 0 1 = attachingPlanar F i ν hs tube j (7*b/8) (cutFaceDepth c) := by
    change (Θ ∘ S) '' closedBall 0 1 = _
    rw [Set.image_comp,hS,hΘ]
  refine ⟨fun v => attachingChart F i ν hs tube j (7*b/8) (Ξ v),
    (contDiff_attachingChart F i ν hs tube j (7*b/8)).comp Ξ.contDiff,
    (attachingChart_injective F i ν hs tube j hb' hbs').comp Ξ.injective,?_,?_,?_⟩
  · intro v
    have hΞd : HasFDerivAt Ξ (fderiv ℝ Ξ v) v :=
      (Ξ.contDiff.differentiable (by simp) v).hasFDerivAt
    have ha : HasFDerivAt (attachingChart F i ν hs tube j (7*b/8))
        (fderiv ℝ (attachingChart F i ν hs tube j (7*b/8)) (Ξ v)) (Ξ v) :=
      ((contDiff_attachingChart F i ν hs tube j (7*b/8)).differentiable (by simp) (Ξ v)).hasFDerivAt
    have hd := HasFDerivAt.comp (g := attachingChart F i ν hs tube j (7*b/8)) (f := Ξ) v ha hΞd
    change Injective (fderiv ℝ (attachingChart F i ν hs tube j (7*b/8) ∘ Ξ) v)
    rw [hd.fderiv]
    exact (fderiv_attachingChart_injective F i ν hs tube H.curv j hb' hbs' (Ξ v)).comp
      (Seed.fderiv_diffeomorph_injective Ξ v)
  · change (attachingChart F i ν hs tube j (7*b/8) ∘ Ξ) '' closedBall 0 1 =
      attachingDisk F i ν hs tube j (7*b/8) (cutFaceDepth c)
    rw [Set.image_comp,hΞ,attachingDisk_eq_chart_image F i ν hs tube j hb' hbs' hc']
  · intro v
    have habs : |7*b/8/2| < s := by
      rw [abs_of_pos (by positivity)]
      linarith
    have hh : F.signedNormalHeight outN outTube (attachingChart F i ν hs tube j (7*b/8) (Ξ v)) =
        7*b/8/2 :=
      F.signedNormalHeight_normalTube outN outTube
        (inverseStereoSphere (capAxis i j) (capAxis_norm i j) (Ξ v)) (7*b/8/2) habs
    change F.signedNormalHeight outN outTube (attachingChart F i ν hs tube j (7*b/8) (Ξ v)) - b/2 =
      -b/16
    rw [hh]
    ring

end General

variable {m : ℕ} [NeZero m]
variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The flat attaching collar chart of the contact face at the cut of cap
`j`. The first coordinate is the height measured from the cut and the
closed unit ball at depth zero is the flat face. -/
structure ContactCollar (j : Bool) (b c : ℝ)
    (ch : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))) : Prop where
  source : ch.source = Ioo (-(b/48)) (b/48) ×ˢ univ
  smooth : ContDiffOn ℝ ∞ ch ch.source
  smooth_symm : ContDiffOn ℝ ∞ ch.symm ch.target
  /-- The closed unit ball at depth zero is exactly the flat face. -/
  face : ch '' ({0} ×ˢ closedBall (0 : Ambient m) 1) = cutFace F i ν hs tube j b c
  /-- The depth-zero slice contains the whole cutting disk. -/
  cut_disk : ∃ P : Set (Ambient m), closedBall 0 1 ⊆ P ∧
    ch '' ({0} ×ˢ P) = attachingDisk F i ν hs tube j (7*b/8) (11/784)
  /-- The first coordinate is the height from the cut. -/
  height : ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x : Ambient m,
    seamTop F outN outTube b (ch (t,x)) = -b/16 + t
  /-- Over the unit ball the chart stays in the tube at depth at least
  `c·b` from the wall. -/
  deep : ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0 : Ambient m) 1,
    ch (t,x) ∈ roundedTubeBody F i ν hs tube b c ∧
    seamWall F outN outTube (F.boundaryMap '' rim i j) b (ch (t,x)) ≤ -(c*b)
  /-- Two pieces with the seam profiles are the two half-collars over the
  unit ball. -/
  germs : ∀ Dm Sh : Set (Ambient (m+1)),
    (∀ (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)),
      CutCollar F i ν hs tube j b c (b/48) R Φ →
      SeamProfile F i ν hs tube j b c (b/48) R Φ Dm Sh) →
    ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0 : Ambient m) 1,
      (ch (t,x) ∈ Dm ↔ t ≤ 0) ∧ (ch (t,x) ∈ Sh ↔ 0 ≤ t)
  /-- The interior of an exact rounded filling is the open lower
  half-collar over the unit ball. -/
  filling : ∀ O I₁ D : Set (Ambient (m+1)), cthickening b (capImage F i j) ⊆ O →
    EndExact F i ν hs tube j b c I₁ D →
    ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0 : Ambient m) 1,
      (ch (t,x) ∈ interior D ↔ t < 0)

variable {b c : ℝ} (H : TubeData F i ν s b c)
include H

/-- **The flat attaching collar chart exists at each cut.** -/
theorem exists_contact_collar (hc : c ≤ 1/128) (j : Bool) :
    ∃ ch : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)),
      ContactCollar F i ν hs tube j b c ch := by
  classical
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  let : Fact (Module.finrank ℝ (Ambient (m+1)) = m+1) := ⟨by simp [Ambient]⟩
  have nonzero : capAxis i j ≠ 0 := fun zero => by
    have := capAxis_norm i j
    rw [zero,norm_zero] at this
    exact zero_ne_one this
  let L : Ambient m ≃ₗᵢ[ℝ] normalHyperplane (capAxis i j) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton m nonzero).repr.symm
  have sL : ContDiff ℝ ∞ L := L.toContinuousLinearEquiv.contDiff
  have sLs : ContDiff ℝ ∞ L.symm := L.symm.toContinuousLinearEquiv.contDiff
  have hLd : ∀ y : Ambient m, HasFDerivAt (⇑L)
      (L.toContinuousLinearEquiv : Ambient m →L[ℝ] normalHyperplane (capAxis i j)) y := fun y =>
    (L.toContinuousLinearEquiv : Ambient m →L[ℝ] normalHyperplane (capAxis i j)).hasFDerivAt
  have hLsd : ∀ w : normalHyperplane (capAxis i j), HasFDerivAt (⇑L.symm)
      (L.symm.toContinuousLinearEquiv : normalHyperplane (capAxis i j) →L[ℝ] Ambient m) w :=
    fun w =>
      (L.symm.toContinuousLinearEquiv : normalHyperplane (capAxis i j) →L[ℝ] Ambient m).hasFDerivAt
  obtain ⟨R,hR,Φ,hΦ,C,A⟩ := exists_adapted_cut_collar F i ν hs tube H j
  have hη0 : (0:ℝ) < b/48 := by positivity
  have h0 : (0:ℝ) ∈ Ioo (-(b/48)) (b/48) := ⟨by linarith,hη0⟩
  have hfin : Module.finrank ℝ (normalHyperplane (capAxis i j) × ℝ) =
      Module.finrank ℝ (Ambient (m+1)) :=
    (normalFrame (capAxis i j) (capAxis_norm i j)).toLinearEquiv.finrank_eq
  obtain ⟨e,hes,hef,hesm,heism⟩ := CutUndo.exists_chart_of_injOn_immersion hfin hΦ
    (isOpen_univ.prod isOpen_Ioo) C.injOn (fun p hp => C.immersion p.1 p.2 hp.2)
  obtain ⟨ι,sι,injι,regι,imgι,hι⟩ := exists_face_param F i ν hs tube H hc j
  -- points of the face in the collar
  have hLball : ∀ x ∈ closedBall (0 : Ambient m) 1,
      L x ∈ closedBall (0 : normalHyperplane (capAxis i j)) 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff,L.norm_map]
    exact mem_closedBall_zero_iff.mp hx
  have hfacept : ∀ x ∈ closedBall (0 : Ambient m) 1,
      ∃ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, Φ (v,0) = ι (L x) ∧
        seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ≤ -(c*b) := by
    intro x hx
    have hmem : ι (L x) ∈ cutFace F i ν hs tube j b c := by
      rw [← imgι]
      exact mem_image_of_mem ι (hLball x hx)
    obtain ⟨v,hv,heq,hw⟩ := cutFace_subset_center F i ν hs tube H C hη0 hmem
    exact ⟨v,hv,heq,hw⟩
  have hsrc : ∀ (v : normalHyperplane (capAxis i j)) (t : ℝ), t ∈ Ioo (-(b/48)) (b/48) →
      (v,t) ∈ e.source := by
    intro v t ht
    rw [hes]
    exact ⟨trivial,ht⟩
  -- the inverse collar chart on the face immersion
  let N : Set (Ambient m) := {x | ι (L x) ∈ e.target}
  have hN : IsOpen N := e.open_target.preimage (sι.continuous.comp sL.continuous)
  let g : Ambient m → normalHyperplane (capAxis i j) × ℝ := fun x => e.symm (ι (L x))
  have sg : ContDiffOn ℝ ∞ g N := heism.comp (sι.comp sL).contDiffOn (fun x hx => hx)
  have hgface : ∀ x ∈ closedBall (0 : Ambient m) 1,
      ∃ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, g x = (v,0) ∧
        Φ (v,0) = ι (L x) ∧
        seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ≤ -(c*b) := by
    intro x hx
    obtain ⟨v,hv,heq,hw⟩ := hfacept x hx
    refine ⟨v,hv,?_,heq,hw⟩
    change e.symm (ι (L x)) = (v,0)
    rw [← heq,← hef,e.left_inv (hsrc v 0 h0)]
  have hcoverN : closedBall (0 : Ambient m) 1 ⊆ N := by
    intro x hx
    obtain ⟨v,-,heq,-⟩ := hfacept x hx
    change ι (L x) ∈ e.target
    rw [← heq,← hef]
    exact e.map_source (hsrc v 0 h0)
  have hg2 : ∀ x ∈ N, (g x).2 = 0 := by
    intro x hx
    have hp : g x ∈ e.source := e.map_target hx
    have hpI : (g x).2 ∈ Ioo (-(b/48)) (b/48) := by
      rw [hes] at hp
      exact hp.2
    have hval : Φ ((g x).1,(g x).2) = ι (L x) := by
      have h1 : e (g x) = ι (L x) := e.right_inv hx
      rwa [hef] at h1
    have h2 := C.height (g x).1 (g x).2 hpI
    rw [hval,hι] at h2
    linarith
  let κ₀ : Ambient m → Ambient m := fun x => R⁻¹ • L.symm (g x).1
  have sκ₀ : ContDiffOn ℝ ∞ κ₀ N := (sLs.comp_contDiffOn sg.fst).const_smul R⁻¹
  have hRinv : R⁻¹ ≠ 0 := inv_ne_zero hR.ne'
  have injκ₀ : InjOn κ₀ (closedBall 0 1) := by
    intro x hx y hy hxy
    obtain ⟨v,-,hgv,hΦv,-⟩ := hgface x hx
    obtain ⟨w,-,hgw,hΦw,-⟩ := hgface y hy
    have h1 : R⁻¹ • L.symm v = R⁻¹ • L.symm w := by
      have := hxy
      change R⁻¹ • L.symm (g x).1 = R⁻¹ • L.symm (g y).1 at this
      rwa [hgv,hgw] at this
    have h2 : v = w := L.symm.injective (smul_right_injective _ hRinv h1)
    subst h2
    exact L.injective (injι (hΦv.symm.trans hΦw))
  have regκ₀ : ∀ x ∈ closedBall (0 : Ambient m) 1, Injective (fderiv ℝ κ₀ x) := by
    intro x hx
    have hxN := hcoverN hx
    have hgd : HasFDerivAt g (fderiv ℝ g x) x :=
      ((sg.contDiffAt (hN.mem_nhds hxN)).differentiableAt (by simp)).hasFDerivAt
    -- the derivative of `g` is injective
    have hginj : Injective (fderiv ℝ g x) := by
      have hed : HasFDerivAt e (fderiv ℝ e (g x)) (g x) :=
        ((hesm.contDiffAt (e.open_source.mem_nhds (e.map_target hxN))).differentiableAt
          (by simp)).hasFDerivAt
      have hcomp := HasFDerivAt.comp (g := e) (f := g) x hed hgd
      have hιL : HasFDerivAt (fun y : Ambient m => ι (L y))
          ((fderiv ℝ ι (L x)).comp (L.toContinuousLinearEquiv : Ambient m →L[ℝ] _)) x :=
        HasFDerivAt.comp (g := ι) (f := L) x
          (sι.differentiable (by simp) (L x)).hasFDerivAt (hLd x)
      have hev : (e ∘ g) =ᶠ[𝓝 x] fun y : Ambient m => ι (L y) := by
        filter_upwards [hN.mem_nhds hxN] with y hy
        exact e.right_inv hy
      have heq := hcomp.unique (hιL.congr_of_eventuallyEq hev)
      intro a a' haa
      have h1 := congrArg (fun T : Ambient m →L[ℝ] Ambient (m+1) => T a) heq
      have h2 := congrArg (fun T : Ambient m →L[ℝ] Ambient (m+1) => T a') heq
      have h1' : fderiv ℝ e (g x) (fderiv ℝ g x a) = fderiv ℝ ι (L x) (L a) := h1
      have h2' : fderiv ℝ e (g x) (fderiv ℝ g x a') = fderiv ℝ ι (L x) (L a') := h2
      rw [haa] at h1'
      exact L.injective (regι (L x) (h1'.symm.trans h2'))
    -- its second component vanishes
    have hsnd : ∀ a, (fderiv ℝ g x a).2 = 0 := by
      have hs2 : HasFDerivAt (fun y : Ambient m => (g y).2)
          ((ContinuousLinearMap.snd ℝ (normalHyperplane (capAxis i j)) ℝ).comp (fderiv ℝ g x)) x :=
        HasFDerivAt.comp (g := Prod.snd) (f := g) x hasFDerivAt_snd hgd
      have hzero : HasFDerivAt (fun y : Ambient m => (g y).2) (0 : Ambient m →L[ℝ] ℝ) x := by
        apply (hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq
        filter_upwards [hN.mem_nhds hxN] with y hy
        exact hg2 y hy
      have heq := hs2.unique hzero
      intro a
      have := congrArg (fun T : Ambient m →L[ℝ] ℝ => T a) heq
      exact this
    have h1 : HasFDerivAt (fun y : Ambient m => L.symm (g y).1)
        (((L.symm.toContinuousLinearEquiv : _ →L[ℝ] Ambient m).comp
          (ContinuousLinearMap.fst ℝ (normalHyperplane (capAxis i j)) ℝ)).comp (fderiv ℝ g x)) x :=
      HasFDerivAt.comp (g := fun p : normalHyperplane (capAxis i j) × ℝ => L.symm p.1) (f := g) x
        (HasFDerivAt.comp (g := L.symm) (f := Prod.fst) (g x) (hLsd (g x).1) hasFDerivAt_fst) hgd
    have h2 := h1.const_smul R⁻¹
    change Injective (fderiv ℝ (R⁻¹ • fun y : Ambient m => L.symm (g y).1) x)
    rw [h2.fderiv]
    intro a a' haa
    have haa' : R⁻¹ • L.symm (fderiv ℝ g x a).1 = R⁻¹ • L.symm (fderiv ℝ g x a').1 := haa
    have h3 : (fderiv ℝ g x a).1 = (fderiv ℝ g x a').1 :=
      L.symm.injective (smul_right_injective _ hRinv haa')
    exact hginj (Prod.ext h3 ((hsnd a).trans (hsnd a').symm))
  obtain ⟨Dκ,hDκ⟩ := exists_disk_of_local_embedding hN hcoverN sκ₀ injκ₀ regκ₀
  have hκ₀ball : ∀ x ∈ closedBall (0 : Ambient m) 1, κ₀ x ∈ closedBall (0 : Ambient m) 1 := by
    intro x hx
    obtain ⟨v,hv,hgv,-,-⟩ := hgface x hx
    change R⁻¹ • L.symm (g x).1 ∈ closedBall (0 : Ambient m) 1
    rw [hgv,mem_closedBall_zero_iff,norm_smul,norm_inv,Real.norm_of_nonneg hR.le,L.symm.norm_map,
      inv_mul_le_iff₀ hR]
    linarith [mem_closedBall_zero_iff.mp hv]
  have hDκimg : Dκ.image = κ₀ '' closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,(hDκ x).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,hDκ ⟨x,hx⟩⟩
  have hinside : Dκ.image ⊆ ball (0 : Ambient m) 2 := by
    rw [hDκimg]
    rintro _ ⟨x,hx,rfl⟩
    exact closedBall_subset_ball (by norm_num) (hκ₀ball x hx)
  obtain ⟨Hm,Kc,-,-,-,-,-,hround⟩ := BridgeSpine.TubeFaces.confined_rounding Dκ (s := 1) (r := 2)
    one_pos (by norm_num) hinside
  let κ : Ambient m ≃ₘ[ℝ] Ambient m := (Hm 1).symm
  have hκimg : κ '' closedBall 0 1 = κ₀ '' closedBall 0 1 := by
    rw [← hDκimg,← hround]
    exact (Hm 1).symm_image_image Dκ.image
  -- the collar point over a point of the unit ball
  have hκface : ∀ x ∈ closedBall (0 : Ambient m) 1,
      L (R • κ x) ∈ closedBall (0 : normalHyperplane (capAxis i j)) R ∧
      seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (L (R • κ x),0)) ≤ -(c*b) ∧
      Φ (L (R • κ x),0) ∈ cutFace F i ν hs tube j b c := by
    intro x hx
    have hmem : κ x ∈ κ₀ '' closedBall 0 1 := by
      rw [← hκimg]
      exact mem_image_of_mem κ hx
    obtain ⟨y,hy,hyx⟩ := hmem
    obtain ⟨v,hv,hgv,hΦv,hw⟩ := hgface y hy
    have hval : L (R • κ x) = v := by
      rw [← hyx]
      change L (R • (R⁻¹ • L.symm (g y).1)) = v
      rw [hgv,smul_inv_smul₀ hR.ne',L.apply_symm_apply]
    rw [hval]
    exact ⟨hv,hw,(mem_cutFace_collar' F i ν hs tube H C hη0 hv).mpr hw⟩
  -- the chart
  let cf : ℝ × Ambient m → Ambient (m+1) := fun p => Φ (L (R • κ p.2),p.1)
  have sinner : ContDiff ℝ ∞ (fun p : ℝ × Ambient m => L (R • κ p.2)) :=
    sL.comp ((κ.contDiff.comp contDiff_snd).const_smul R)
  have scf : ContDiff ℝ ∞ cf := hΦ.comp (sinner.prodMk contDiff_fst)
  have hLinj : ∀ y y' : Ambient m, L (R • κ y) = L (R • κ y') → y = y' := fun y y' h =>
    κ.injective (smul_right_injective _ hR.ne' (L.injective h))
  have injcf : InjOn cf (Ioo (-(b/48)) (b/48) ×ˢ (univ : Set (Ambient m))) := by
    rintro ⟨t,x⟩ ⟨ht,-⟩ ⟨t',x'⟩ ⟨ht',-⟩ heq
    have hpair := C.injOn (show (L (R • κ x),t) ∈
      (univ : Set (normalHyperplane (capAxis i j))) ×ˢ Ioo (-(b/48)) (b/48) from ⟨trivial,ht⟩)
      (show (L (R • κ x'),t') ∈ (univ : Set (normalHyperplane (capAxis i j))) ×ˢ
        Ioo (-(b/48)) (b/48) from ⟨trivial,ht'⟩) heq
    have h1 : L (R • κ x) = L (R • κ x') := congrArg Prod.fst hpair
    have h2 : t = t' := congrArg Prod.snd hpair
    rw [hLinj x x' h1,h2]
  have immcf : ∀ p ∈ Ioo (-(b/48)) (b/48) ×ˢ (univ : Set (Ambient m)),
      Injective (fderiv ℝ cf p) := by
    rintro ⟨t,x⟩ ⟨ht,-⟩
    have hκd : HasFDerivAt κ (fderiv ℝ κ x) x := (κ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hk1 : HasFDerivAt (fun p : ℝ × Ambient m => κ p.2)
        ((fderiv ℝ κ x).comp (ContinuousLinearMap.snd ℝ ℝ (Ambient m))) (t,x) :=
      HasFDerivAt.comp (g := κ) (f := Prod.snd) (t,x) hκd hasFDerivAt_snd
    have hk2 := hk1.const_smul R
    have hk3 : HasFDerivAt (fun p : ℝ × Ambient m => L (R • κ p.2))
        ((L.toContinuousLinearEquiv : Ambient m →L[ℝ] _).comp
          (R • (fderiv ℝ κ x).comp (ContinuousLinearMap.snd ℝ ℝ (Ambient m)))) (t,x) :=
      HasFDerivAt.comp (g := L) (f := fun p : ℝ × Ambient m => R • κ p.2) (t,x)
        (hLd (R • κ x)) hk2
    have hk4 := hk3.prodMk (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,x)))
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (L (R • κ x),t)) (L (R • κ x),t) :=
      (hΦ.differentiable (by simp) _).hasFDerivAt
    have hd := HasFDerivAt.comp (g := Φ)
      (f := fun p : ℝ × Ambient m => (L (R • κ p.2),p.1)) (t,x) hΦd hk4
    change Injective (fderiv ℝ (Φ ∘ fun p : ℝ × Ambient m => (L (R • κ p.2),p.1)) (t,x))
    rw [hd.fderiv]
    apply (C.immersion (L (R • κ x)) t ht).comp
    intro a a' haa
    have h1 : L (R • fderiv ℝ κ x a.2) = L (R • fderiv ℝ κ x a'.2) := congrArg Prod.fst haa
    have h2 : a.1 = a'.1 := congrArg Prod.snd haa
    have h3 : a.2 = a'.2 := Seed.fderiv_diffeomorph_injective κ x
      (smul_right_injective _ hR.ne' (L.injective h1))
    exact Prod.ext h2 h3
  have hfin' : Module.finrank ℝ (ℝ × Ambient m) = Module.finrank ℝ (Ambient (m+1)) := by
    simp [Ambient,add_comm]
  obtain ⟨ch,hchs,hchf,hchsm,hchism⟩ := CutUndo.exists_chart_of_injOn_immersion hfin' scf
    (isOpen_Ioo.prod isOpen_univ) injcf immcf
  have hval : ∀ (t : ℝ) (x : Ambient m), ch (t,x) = Φ (L (R • κ x),t) := fun t x => hchf (t,x)
  have hwall : ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0 : Ambient m) 1,
      seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (L (R • κ x),t)) ≤ -(c*b) := by
    intro t ht x hx
    obtain ⟨hv,hw,-⟩ := hκface x hx
    by_cases h : -(b/24) ≤ seamWall F outN outTube (F.boundaryMap '' rim i j) b
        (Φ (L (R • κ x),0)) ∨
        -(b/24) ≤ seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (L (R • κ x),t))
    · rw [A _ hv t ht h]
      exact hw
    · rw [not_or,not_le,not_le] at h
      linarith [h.2]
  refine ⟨ch,hchs,hchsm,hchism,?_,?_,?_,?_,?_,?_⟩
  · -- the face
    ext z
    constructor
    · rintro ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
      obtain rfl : t = 0 := ht
      rw [hval]
      exact (hκface x hx).2.2
    · intro hz
      have hz' : z ∈ ι '' closedBall (0 : normalHyperplane (capAxis i j)) 1 := by rwa [imgι]
      obtain ⟨w,hw,rfl⟩ := hz'
      have hyball : L.symm w ∈ closedBall (0 : Ambient m) 1 := by
        rw [mem_closedBall_zero_iff,L.symm.norm_map]
        exact mem_closedBall_zero_iff.mp hw
      obtain ⟨v,hv,hgv,hΦv,-⟩ := hgface (L.symm w) hyball
      rw [L.apply_symm_apply] at hΦv
      have hmem : κ₀ (L.symm w) ∈ κ '' closedBall 0 1 := by
        rw [hκimg]
        exact mem_image_of_mem κ₀ hyball
      obtain ⟨x,hx,hxκ⟩ := hmem
      refine ⟨(0,x),⟨rfl,hx⟩,?_⟩
      rw [hval,hxκ]
      change Φ (L (R • (R⁻¹ • L.symm (g (L.symm w)).1)),0) = ι w
      rw [hgv,smul_inv_smul₀ hR.ne',L.apply_symm_apply,hΦv]
  · -- the whole cutting disk
    refine ⟨{x | ‖κ x‖ ≤ 1},fun x hx => ?_,?_⟩
    · have hmem : κ x ∈ κ₀ '' closedBall 0 1 := by
        rw [← hκimg]
        exact mem_image_of_mem κ hx
      obtain ⟨y,hy,hyx⟩ := hmem
      change ‖κ x‖ ≤ 1
      rw [← hyx]
      exact mem_closedBall_zero_iff.mp (hκ₀ball y hy)
    · rw [← C.cut_disk F i ν hs tube H hη0]
      ext z
      constructor
      · rintro ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
        obtain rfl : t = 0 := ht
        rw [hval]
        refine ⟨(L (R • κ x),0),⟨?_,rfl⟩,rfl⟩
        rw [mem_closedBall_zero_iff,L.norm_map,norm_smul,Real.norm_of_nonneg hR.le]
        have hx' : ‖κ x‖ ≤ 1 := hx
        nlinarith
      · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
        obtain rfl : t = 0 := ht
        refine ⟨(0,κ.symm (R⁻¹ • L.symm v)),⟨rfl,?_⟩,?_⟩
        · change ‖κ (κ.symm (R⁻¹ • L.symm v))‖ ≤ 1
          rw [κ.apply_symm_apply,norm_smul,norm_inv,Real.norm_of_nonneg hR.le,L.symm.norm_map,
            inv_mul_le_iff₀ hR]
          linarith [mem_closedBall_zero_iff.mp hv]
        · rw [hval,κ.apply_symm_apply,smul_inv_smul₀ hR.ne',L.apply_symm_apply]
  · intro t ht x
    rw [hval]
    exact C.height _ t ht
  · intro t ht x hx
    rw [hval]
    obtain ⟨hv,-,-⟩ := hκface x hx
    refine ⟨?_,hwall t ht x hx⟩
    have hmem : Φ (L (R • κ x),t) ∈ (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩
        roundedTubeBody F i ν hs tube b c := by
      rw [← C.slice t ht]
      exact ⟨(L (R • κ x),t),⟨hv,rfl⟩,rfl⟩
    exact hmem.2
  · intro Dm Sh hP t ht x hx
    rw [hval]
    obtain ⟨hv,hw,-⟩ := hκface x hx
    exact SeamProfile.face_germs F i ν hs tube H C (hP R Φ C) rfl hc A hv hw ht
  · intro O I₁ D buf E t ht x hx
    rw [hval]
    obtain ⟨hv,-,-⟩ := hκface x hx
    have hw := hwall t ht x hx
    rw [filling_interior_iff F i ν hs tube H j C (by linarith : b/48 ≤ b/32) hc buf E hv ht]
    constructor
    · intro hpos
      by_contra hnot
      rw [not_lt] at hnot
      exact (not_le.mpr hpos) (CutReassembly.smoothMax_nonpos_of_deep pos (by linarith)
        (by linarith) (Or.inr hw))
    · intro hneg
      exact lt_of_lt_of_le (by linarith) (le_smoothMax_left pos _ _)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_disk_of_local_embedding,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_face_param,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_contact_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

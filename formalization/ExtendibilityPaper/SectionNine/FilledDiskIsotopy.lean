import ExtendibilityPaper.SectionNine.FiberDiskContraction
import ExtendibilityPaper.SectionNine.FiberDiskGerm
import ExtendibilityPaper.SectionNine.FiberEllipsoid
import ExtendibilityPaper.Geometry.SmoothDiskSimilarity
import Mathlib.Topology.Homotopy.Basic

/-! A filled smooth disk can be rounded inside its original image. The
terminal disk retains the framing of the initial embedding. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeDisk
open Geometry
variable {d : ℕ} [NeZero d]

private def mapContinuous (F : SmoothDiskEmbedding d) : C(RoundBall.Source d, Ambient d) :=
  ⟨F.map, F.map.contMDiff.continuous⟩

private def sliceWithin (U : Set (Ambient d)) (f : C(RoundBall.Source d, Ambient d)) : Prop :=
  ∃ F : SmoothDiskEmbedding d, (∀ x, f x = F.map x) ∧ F.image ⊆ U

private abbrev Motion (U : Set (Ambient d)) (F G : SmoothDiskEmbedding d) :=
  ContinuousMap.HomotopyWith (mapContinuous F) (mapContinuous G) (sliceWithin U)

private def motionOfFamily {U : Set (Ambient d)} {F G : SmoothDiskEmbedding d}
    (H : I → SmoothDiskEmbedding d)
    (hc : Continuous (fun z : I × RoundBall.Source d => (H z.1).map z.2))
    (h₀ : ∀ x, (H 0).map x = F.map x) (h₁ : ∀ x, (H 1).map x = G.map x)
    (hU : ∀ t, (H t).image ⊆ U) : Motion U F G where
  toFun z := (H z.1).map z.2
  continuous_toFun := hc
  map_zero_left := h₀
  map_one_left := h₁
  prop' t := ⟨H t, fun _ => rfl, hU t⟩

/-- Postcompose a filled disk by an ambient map regular and injective on its image. -/
private def regularImage (D : SmoothDiskEmbedding d) (g : Ambient d → Ambient d)
    (hg : ContDiff ℝ ∞ g) (hi : InjOn g D.image)
    (hd : ∀ y ∈ D.image, Function.Injective (fderiv ℝ g y)) : SmoothDiskEmbedding d where
  map := ⟨g ∘ D.map, hg.contMDiff.comp D.map.contMDiff⟩
  injective := fun x y h => D.injective (hi ⟨x,rfl⟩ ⟨y,rfl⟩ h)
  differential_injective x := by
    change Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (g ∘ D.map) x)
    rw [mfderiv_comp x (hg.contMDiff.mdifferentiableAt (by simp))
      (D.map.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hd _ ⟨x,rfl⟩).comp (D.differential_injective x)

private def straightDisk (F : SmoothDiskEmbedding d) {r : ℝ} (hr : 0 < r)
    (hr' : r < 1/4) (t : I) : SmoothDiskEmbedding d := by
  let D := SmoothDiskEmbedding.round (0 : Ambient d) r hr
  have hD : D.image = closedBall 0 r := SmoothDiskEmbedding.round_image _ _ _
  apply regularImage D (BridgeTube.straighten (germ F) t)
    (BridgeTube.smooth_slice (germ_smooth F) t)
  · exact (straighten_injective F t).mono (hD ▸ closedBall_subset_closedBall hr'.le)
  · intro x hx
    rw [hD, mem_closedBall_zero_iff] at hx
    exact (straighten_regular F t (hx.trans_lt hr')).injective

private theorem straightDisk_apply (F : SmoothDiskEmbedding d) {r : ℝ} (hr : 0 < r)
    (hr' : r < 1/4) (t : I) (x : RoundBall.Source d) :
    (straightDisk F hr hr' t).map x = BridgeTube.straighten (germ F) t (r • x.val) := by
  change BridgeTube.straighten (germ F) t ((0 : Ambient d) + r • x.val) = _
  rw [zero_add]

private def roundedDisk (A : Ambient d ≃L[ℝ] Ambient d) {K : ℝ}
    (hK : ‖(A : Ambient d →L[ℝ] Ambient d)‖ ≤ K)
    (c : Ambient d) {r : ℝ} (hr : 0 < r) (t : I) : SmoothDiskEmbedding d := by
  let D := SmoothDiskEmbedding.round (0 : Ambient d) 1 zero_lt_one
  have hs : ContDiff ℝ ∞ (roundEllipsoid A K t) :=
    (smooth_roundEllipsoid A K).comp (f := fun x : Ambient d => ((t:ℝ), x))
      (contDiff_const.prodMk contDiff_id)
  let Q := regularImage D _ hs (roundEllipsoid_bijective A K hK t.property.1).injective.injOn
    (fun x _ => (roundEllipsoid_regular A K hK t.property.1 x).injective)
  exact Q.similarity c r hr (LinearIsometryEquiv.refl ℝ _)

private theorem roundedDisk_apply (A : Ambient d ≃L[ℝ] Ambient d) {K : ℝ}
    (hK : ‖(A : Ambient d →L[ℝ] Ambient d)‖ ≤ K)
    (c : Ambient d) {r : ℝ} (hr : 0 < r) (t : I) (x : RoundBall.Source d) :
    (roundedDisk A hK c hr t).map x = c + r • roundEllipsoid A K t x.val := by
  change c + r • roundEllipsoid A K t (0 + (1:ℝ) • x.val) = _
  rw [one_smul,zero_add]

omit [NeZero d] in
private theorem scaled_mem {r : ℝ} (hr : 0 < r) (x : RoundBall.Source d) :
    r • x.val ∈ closedBall 0 r := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp x.property)

private def shrinkMotion (F : SmoothDiskEmbedding d) (u : I) (hu : 0 < u.val) :
    Motion F.image F (shrink F u hu) := by
  let s (t : I) := Icc.convexComb (1 : I) u t
  have hs (t : I) : 0 < (s t).val :=
    hu.trans_le (Icc.le_convexComb (show u ≤ (1 : I) from u.property.2) (unitInterval.symm t) |>.trans_eq
      (Icc.convexComb_symm u 1 t))
  apply motionOfFamily (fun t => shrink F (s t) (hs t))
  · exact F.map.contMDiff.continuous.comp (continuous_shrinkSource.comp
      (((Icc.continuous_convexComb (1 : I) u).comp continuous_fst).prodMk continuous_snd))
  · intro x
    simp only [s,Icc.convexComb_zero]
    exact shrink_at_one F x
  · intro x
    simp only [s,Icc.convexComb_one]
  · exact fun t => shrink_subset F (s t) (hs t)

private def straightenMotion (F : SmoothDiskEmbedding d) (u : I) (hu : 0 < u.val)
    (hu' : u.val < 1/4) (hU : ∀ t : I, ∀ x ∈ closedBall (0 : Ambient d) u.val,
        BridgeTube.straighten (germ F) t x ∈ interior F.image) :
    Motion F.image (shrink F u hu) (straightDisk F hu hu' 0) := by
  apply ContinuousMap.HomotopyWith.symm
  apply motionOfFamily (straightDisk F hu hu')
  · simp only [straightDisk_apply]
    apply (BridgeTube.continuous_straighten (germ_smooth F)).comp
      (f := fun z : I × RoundBall.Source d => ((z.1 : ℝ), u.val • z.2.val))
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).const_smul u.val)
  · exact fun _ => rfl
  · intro x
    rw [straightDisk_apply, show ((1 : I) : ℝ) = 1 from rfl, BridgeTube.straighten_one (germ_smooth F),
      germ_agrees F ((mem_closedBall_zero_iff.mp (scaled_mem hu x)).trans hu'.le)]
    exact F.ambientMap_coe (shrinkSource u x)
  · rintro t _ ⟨x,rfl⟩
    rw [straightDisk_apply]
    exact interior_subset (hU t _ (scaled_mem hu x))

omit [NeZero d] in
private theorem affine_image_ball (c : Ambient d) {r : ℝ} (hr : 0 < r) (K : ℝ) :
    (fun y : Ambient d => c + r • y) '' closedBall 0 K = closedBall c (r*K) := by
  rw [← Set.image_image (fun y : Ambient d => c + y) (fun y : Ambient d => r • y), Metric.smul_image_closedBall hr.ne', smul_zero, Real.norm_of_nonneg hr.le]
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa [mem_closedBall, dist_eq_norm] using hz
  · intro hy
    exact ⟨y-c, by simpa [mem_closedBall,dist_eq_norm] using hy, by abel_nf⟩

private theorem roundedDisk_image (A : Ambient d ≃L[ℝ] Ambient d) {K : ℝ}
    (hK : ‖(A : Ambient d →L[ℝ] Ambient d)‖ ≤ K) (c : Ambient d) {r : ℝ}
    (hr : 0 < r) (t : I) :
    (roundedDisk A hK c hr t).image =
      (fun y : Ambient d => c + r • y) '' (roundEllipsoid A K t '' closedBall 0 1) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x.val,x.property,rfl⟩,(roundedDisk_apply _ _ _ _ _ _).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨⟨x,hx⟩,roundedDisk_apply _ _ _ _ _ _⟩

private def roundingMotion (F : SmoothDiskEmbedding d) (A : Ambient d ≃L[ℝ] Ambient d)
    (hA : HasFDerivAt (germ F) A.toContinuousLinearMap 0)
    {K : ℝ} (hK : ‖(A : Ambient d →L[ℝ] Ambient d)‖ ≤ K)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1/4)
    (hU : closedBall (germ F 0) (r*K) ⊆ F.image) :
    Motion F.image (straightDisk F hr hr' 0) (roundedDisk A hK (germ F 0) hr 1) := by
  apply motionOfFamily (roundedDisk A hK (germ F 0) hr)
  · simp only [roundedDisk_apply]
    apply continuous_const.add
    apply Continuous.const_smul (c := r)
    exact (smooth_roundEllipsoid A K).continuous.comp
      (f := fun z : I × RoundBall.Source d => ((z.1 : ℝ), z.2.val))
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  · intro x
    rw [roundedDisk_apply,straightDisk_apply,show ((0 : I) : ℝ) = 0 from rfl,BridgeTube.straighten_zero,
      roundEllipsoid_zero,hA.fderiv]
    simp
  · exact fun _ => rfl
  · intro t
    rw [roundedDisk_image]
    apply Set.Subset.trans (image_mono (roundEllipsoid_enclosed A K hK t).image_subset)
    rwa [affine_image_ball _ hr]

/-- Every filled embedded disk in positive dimension admits a jointly continuous
isotopy through smooth disk embeddings inside its original image. The final
image is a round ball of positive radius about the original material center. -/
theorem exists_filledDisk_isotopy (F : SmoothDiskEmbedding d) :
    ∃ (H : I → SmoothDiskEmbedding d) (r : ℝ), 0 < r ∧
      Continuous (fun z : I × RoundBall.Source d => (H z.1).map z.2) ∧
      (∀ x, (H 0).map x = F.map x) ∧ (∀ t, (H t).image ⊆ F.image) ∧
      (H 1).image = closedBall (F.map center) r := by
  obtain ⟨A,hA⟩ := germ_derivative F (x := 0) (by norm_num)
  let K := max 1 ‖(A : Ambient d →L[ℝ] Ambient d)‖
  have hK : ‖(A : Ambient d →L[ℝ] Ambient d)‖ ≤ K := le_max_right _ _
  have hKpos : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨a,ha,ha',hencl⟩ := straighten_enclosure F
  have hc : germ F 0 = F.map center := (germ_agrees F (by norm_num)).trans (F.ambientMap_coe center)
  have hci : germ F 0 ∈ interior F.image := by
    rw [germ_agrees F (by norm_num), ← F.ambientMap_image_ball]
    exact ⟨0,mem_ball_self zero_lt_one,rfl⟩
  obtain ⟨b,hb,hB⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hci)
  let r := min a (b / (2*K))
  have hr : 0 < r := lt_min ha (by positivity)
  have hra : r ≤ a := min_le_left _ _
  have hr' : r < 1/4 := hra.trans_lt ha'
  have hrK : r*K < b := by
    have h := (le_div_iff₀ (show 0 < 2*K by positivity)).mp (min_le_right a (b/(2*K)))
    dsimp [r]
    nlinarith
  let u : I := ⟨r,hr.le,by linarith⟩
  let M := ((shrinkMotion F u hr).trans (straightenMotion F u hr hr'
      (fun t x hx => hencl t x (closedBall_subset_closedBall hra hx)))).trans
    (roundingMotion F A hA hK hr hr' ((closedBall_subset_ball hrK).trans (hB.trans interior_subset)))
  choose H happ hsub using fun t => M.prop' t
  have he (t : I) (x : RoundBall.Source d) : (H t).map x = M (t,x) := (happ t x).symm
  refine ⟨H,r*K,mul_pos hr hKpos,?_,?_,hsub,?_⟩
  · exact M.continuous.congr (fun z => (he z.1 z.2).symm)
  · intro x
    exact (he 0 x).trans (M.map_zero_left x)
  · have heq : (H 1).image = (roundedDisk A hK (germ F 0) hr 1).image := by
      apply congrArg Set.range
      funext x
      exact (he 1 x).trans (M.map_one_left x)
    rw [heq, roundedDisk_image, show ((1 : I) : ℝ) = 1 from rfl, roundEllipsoid_one_image A hK hKpos,
      affine_image_ball _ hr, hc]

end ExtendibilityPaper.SectionNine.BridgeDisk

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.SectionNine.BridgeDisk.exists_filledDisk_isotopy
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{decl} depends on forbidden axiom {ax}"

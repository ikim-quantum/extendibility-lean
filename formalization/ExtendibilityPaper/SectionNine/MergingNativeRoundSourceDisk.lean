import ExtendibilityPaper.SectionNine.MergingNativeEndContactMaps
import ExtendibilityPaper.SectionNine.FilledDiskExteriorAmbient
import ExtendibilityPaper.Geometry.SmoothRoundifiableRelativePath
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyCenter
import ExtendibilityPaper.Geometry.SmoothDiskCoordinates

/-!
# Smooth disks after local maps, and the inverted exterior of a smooth disk

Two general statements on smooth disk embeddings, used for the fillings of
the boundary spheres of the native merging material.

* `exists_disk_comp`: a smooth disk followed by a map which, at every point
  of the disk, is smooth with injective differential, and which is injective
  on the disk, is a smooth disk. The map need not be defined as a
  diffeomorphism of the ambient space. `disk_comp_image`,
  `disk_comp_frontier`, `disk_comp_interior` give its image, its frontier
  and its interior.
* `exists_disk_comp_local`: the same for a map which is only regular on the
  disk piecewise (`RegularOn`): near each point of the disk it agrees on the
  disk with a smooth map with injective differential.
* `exists_inverted_exterior`: for a smooth disk `K` with the origin in its
  interior, the image of the complement of the interior of `K` by the
  inversion `sphereInv` in the unit sphere, together with the origin, is a
  smooth disk. Its interior is the inverted complement of `K` with the
  origin and its frontier is the inverted frontier of `K`.

The second statement uses the compactly supported rounding of a smooth disk
(`FilledDiskExterior.roundifiable`): an ambient diffeomorphism `J` which is
the identity outside a ball and maps `K` onto the closed unit ball. The
conjugate of `J⁻¹` by the inversion is the identity near the origin, so it
is smooth there, and it maps the closed unit ball onto the inverted
exterior. No recognition of disks is assumed.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry

variable {d : ℕ} [NeZero d]

/-- **A smooth disk after a map which is regular on the disk.** -/
theorem exists_disk_comp (D : SmoothDiskEmbedding d) (f : Ambient d → Ambient d)
    (smooth : ∀ y ∈ D.image, ContDiffAt ℝ ∞ f y)
    (regular : ∀ y ∈ D.image, Injective (fderiv ℝ f y))
    (inj : InjOn f D.image) :
    ∃ D' : SmoothDiskEmbedding d, ∀ x, D'.map x = f (D.map x) := by
  have pt : ∀ x : RoundBall.Source d, D.map x ∈ D.image := fun x => mem_range_self x
  have sm : ContMDiff (𝓡∂ d) (𝓡 d) ∞ (f ∘ D.map) := fun x =>
    (smooth _ (pt x)).contMDiffAt.comp x (D.map.contMDiff x)
  refine ⟨⟨⟨f ∘ D.map,sm⟩,fun x y h => D.injective (inj (pt x) (pt y) h),fun x => ?_⟩,
    fun _ => rfl⟩
  have df : DifferentiableAt ℝ f (D.map x) := (smooth _ (pt x)).differentiableAt (by simp)
  have key : mfderiv (𝓡∂ d) (𝓡 d) (f ∘ D.map) x =
      (mfderiv (𝓡 d) (𝓡 d) f (D.map x)).comp (mfderiv (𝓡∂ d) (𝓡 d) D.map x) :=
    mfderiv_comp x df.mdifferentiableAt ((D.map.contMDiff x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at key
  intro u w h
  apply D.differential_injective x
  apply regular _ (pt x)
  have h' : mfderiv (𝓡∂ d) (𝓡 d) (f ∘ D.map) x u = mfderiv (𝓡∂ d) (𝓡 d) (f ∘ D.map) x w := h
  rw [key] at h'
  exact h'

/-- A map is *regular on a set* when, near every point of the set, it agrees
on the set with a map which is smooth with injective differential at that
point. The map need not be continuous off the set. -/
def RegularOn (f : Ambient d → Ambient d) (S : Set (Ambient d)) : Prop :=
  ∀ y ∈ S, ∃ f' : Ambient d → Ambient d, ContDiffAt ℝ ∞ f' y ∧ Injective (fderiv ℝ f' y) ∧
    ∀ᶠ z in 𝓝 y, z ∈ S → f z = f' z

omit [NeZero d] in
theorem RegularOn.of_contDiffAt {f : Ambient d → Ambient d} {S : Set (Ambient d)}
    (smooth : ∀ y ∈ S, ContDiffAt ℝ ∞ f y) (regular : ∀ y ∈ S, Injective (fderiv ℝ f y)) :
    RegularOn f S :=
  fun y hy => ⟨f,smooth y hy,regular y hy,Eventually.of_forall fun _ _ => rfl⟩

/-- **A smooth disk after a map which is regular on the disk, piecewise.**
The map is given near each point of the disk by a smooth map with injective
differential, and only its values on the disk are used. -/
theorem exists_disk_comp_local (D : SmoothDiskEmbedding d) (f : Ambient d → Ambient d)
    (regular : RegularOn f D.image) (inj : InjOn f D.image) :
    ∃ D' : SmoothDiskEmbedding d, ∀ x, D'.map x = f (D.map x) := by
  have pt : ∀ x : RoundBall.Source d, D.map x ∈ D.image := fun x => mem_range_self x
  have point : ∀ x : RoundBall.Source d,
      ContMDiffAt (𝓡∂ d) (𝓡 d) ∞ (f ∘ D.map) x ∧
        Injective (mfderiv (𝓡∂ d) (𝓡 d) (f ∘ D.map) x) := by
    intro x
    obtain ⟨f',cf,rf,ev⟩ := regular _ (pt x)
    have near : f ∘ D.map =ᶠ[𝓝 x] f' ∘ D.map := by
      filter_upwards [D.map.contMDiff.continuous.continuousAt.eventually ev] with z hz
      exact hz (pt z)
    have sm : ContMDiffAt (𝓡∂ d) (𝓡 d) ∞ (f' ∘ D.map) x :=
      cf.contMDiffAt.comp x (D.map.contMDiff x)
    refine ⟨sm.congr_of_eventuallyEq near,?_⟩
    rw [near.mfderiv_eq]
    have df : DifferentiableAt ℝ f' (D.map x) := cf.differentiableAt (by simp)
    have key : mfderiv (𝓡∂ d) (𝓡 d) (f' ∘ D.map) x =
        (mfderiv (𝓡 d) (𝓡 d) f' (D.map x)).comp (mfderiv (𝓡∂ d) (𝓡 d) D.map x) :=
      mfderiv_comp x df.mdifferentiableAt ((D.map.contMDiff x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at key
    intro u w h
    apply D.differential_injective x
    apply rf
    have h' : mfderiv (𝓡∂ d) (𝓡 d) (f' ∘ D.map) x u =
        mfderiv (𝓡∂ d) (𝓡 d) (f' ∘ D.map) x w := h
    rw [key] at h'
    exact h'
  exact ⟨⟨⟨f ∘ D.map,fun x => (point x).1⟩,fun x y h => D.injective (inj (pt x) (pt y) h),
    fun x => (point x).2⟩,fun _ => rfl⟩

section Comp
variable {D D' : SmoothDiskEmbedding d} {f : Ambient d → Ambient d}
  (h : ∀ x, D'.map x = f (D.map x))
include h

theorem disk_comp_image : D'.image = f '' D.image := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨D.map x,mem_range_self x,(h x).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,h x⟩

theorem disk_comp_frontier : frontier D'.image = f '' frontier D.image := by
  rw [← D'.boundaryMap_range_eq_frontier,← D.boundaryMap_range_eq_frontier]
  ext y
  constructor
  · rintro ⟨n,rfl⟩
    refine ⟨D.boundaryMap n,mem_range_self n,?_⟩
    rw [SmoothDiskEmbedding.boundaryMap_apply,SmoothDiskEmbedding.boundaryMap_apply,h]
  · rintro ⟨_,⟨n,rfl⟩,rfl⟩
    refine ⟨n,?_⟩
    rw [SmoothDiskEmbedding.boundaryMap_apply,SmoothDiskEmbedding.boundaryMap_apply,h]

theorem disk_comp_interior (inj : InjOn f D.image) : interior D'.image = f '' interior D.image := by
  have eq : ∀ S : Set (Ambient d), IsClosed S → interior S = S \ frontier S := fun S cS => by
    rw [cS.frontier_eq,sdiff_sdiff_cancel_left interior_subset]
  rw [eq _ D'.isClosed_image,eq _ D.isClosed_image,disk_comp_frontier h,disk_comp_image h]
  exact (inj.image_sdiff_subset D.isClosed_image.frontier_subset).symm

end Comp

/-- The differential of an ambient diffeomorphism is injective. -/
theorem diffeomorph_fderiv_injective (J : Ambient d ≃ₘ[ℝ] Ambient d) (x : Ambient d) :
    Injective (fderiv ℝ J x) :=
  injective_fderiv_of_leftInverse (g := J.symm)
    ((J.contDiff.contDiffAt (x := x)).differentiableAt (by simp))
    ((J.symm.contDiff.contDiffAt (x := J x)).differentiableAt (by simp))
    (Eventually.of_forall fun z => J.symm_apply_apply z)

/-- The inversion is injective off the origin. -/
theorem sphereInv_inj {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {u v : X}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : sphereInv u = sphereInv v) : u = v := by
  rw [← sphereInv_sphereInv hu,← sphereInv_sphereInv hv,h]

/-- The conjugate of the inverse of an ambient diffeomorphism by the
inversion, extended by the origin. -/
def invertedMap (J : Ambient d ≃ₘ[ℝ] Ambient d) (z : Ambient d) : Ambient d :=
  if z = 0 then 0 else sphereInv (J.symm (sphereInv z))

omit [NeZero d] in
theorem invertedMap_zero (J : Ambient d ≃ₘ[ℝ] Ambient d) : invertedMap J 0 = 0 := by
  simp [invertedMap]

omit [NeZero d] in
theorem invertedMap_of_ne (J : Ambient d ≃ₘ[ℝ] Ambient d) {z : Ambient d} (hz : z ≠ 0) :
    invertedMap J z = sphereInv (J.symm (sphereInv z)) := by
  simp [invertedMap,hz]

omit [NeZero d] in
/-- The image of the points whose inverted norm satisfies a condition. -/
theorem invertedMap_image (J : Ambient d ≃ₘ[ℝ] Ambient d) (Pn : ℝ → Prop)
    (big : ∀ t, Pn t → 1 ≤ t) :
    invertedMap J '' {z | z ≠ 0 ∧ Pn ‖z‖⁻¹} = sphereInv '' {u | Pn ‖J u‖} := by
  ext y
  constructor
  · rintro ⟨z,⟨hz,hp⟩,rfl⟩
    refine ⟨J.symm (sphereInv z),?_,(invertedMap_of_ne J hz).symm⟩
    change Pn ‖J (J.symm (sphereInv z))‖
    rw [J.apply_symm_apply,norm_sphereInv]
    exact hp
  · rintro ⟨u,hu,rfl⟩
    have hu' : Pn ‖J u‖ := hu
    have wne : J u ≠ 0 := by
      intro zero
      have := big _ hu'
      rw [zero,norm_zero] at this
      linarith
    have zne : sphereInv (J u) ≠ 0 := sphereInv_ne_zero wne
    refine ⟨sphereInv (J u),⟨zne,?_⟩,?_⟩
    · rw [norm_sphereInv,inv_inv]
      exact hu'
    · rw [invertedMap_of_ne J zne,sphereInv_sphereInv wne,J.symm_apply_apply]

/-- **The inverted exterior of a smooth disk around the origin is a smooth
disk.** -/
theorem exists_inverted_exterior (K : SmoothDiskEmbedding d)
    (zero : (0 : Ambient d) ∈ interior K.image) :
    ∃ E : SmoothDiskEmbedding d,
      E.image = sphereInv '' (interior K.image)ᶜ ∪ {0} ∧
      interior E.image = sphereInv '' K.imageᶜ ∪ {0} ∧
      frontier E.image = sphereInv '' frontier K.image := by
  obtain ⟨B₀,hB₀,-,H,-,-,-,fix,hS,hO⟩ :=
    ((FilledDiskExterior.roundifiable K).change_center 0).exists_prescribed_radius one_pos
  let J : Ambient d ≃ₘ[ℝ] Ambient d := H 1
  have hS' : J '' K.image = closedBall 0 1 := hS
  have hO' : J '' interior K.image = ball 0 1 := hO
  have fixJ : ∀ x, x ∉ ball (0:Ambient d) B₀ → J x = x := fix 1 ⟨zero_le_one,le_rfl⟩
  have fixS : ∀ x, x ∉ ball (0:Ambient d) B₀ → J.symm x = x := fun x hx =>
    J.injective ((J.apply_symm_apply x).trans (fixJ x hx).symm)
  have memK : ∀ u, u ∈ K.image ↔ ‖J u‖ ≤ 1 := by
    intro u
    rw [← mem_closedBall_zero_iff,← hS']
    exact ⟨fun hu => mem_image_of_mem J hu,fun ⟨v,hv,eq⟩ => J.injective eq ▸ hv⟩
  have memI : ∀ u, u ∈ interior K.image ↔ ‖J u‖ < 1 := by
    intro u
    rw [← mem_ball_zero_iff,← hO']
    exact ⟨fun hu => mem_image_of_mem J hu,fun ⟨v,hv,eq⟩ => J.injective eq ▸ hv⟩
  have J0 : ‖J 0‖ < 1 := (memI 0).mp zero
  -- off the origin, in the closed ball
  have inner_ne : ∀ z : Ambient d, z ≠ 0 → ‖z‖ ≤ 1 → J.symm (sphereInv z) ≠ 0 := by
    intro z hz le eq
    have val : sphereInv z = J 0 := by rw [← eq,J.apply_symm_apply]
    have nrm : 1 ≤ ‖sphereInv z‖ := by
      rw [norm_sphereInv]
      exact (one_le_inv₀ (norm_pos_iff.mpr hz)).mpr le
    rw [val] at nrm
    linarith
  -- near the origin the map is the identity
  have Bpos : 0 < 1/B₀ := one_div_pos.mpr hB₀
  have small : ∀ z : Ambient d, ‖z‖ < 1/B₀ → invertedMap J z = z := by
    intro z hz
    by_cases z0 : z = 0
    · rw [z0,invertedMap_zero]
    · rw [invertedMap_of_ne J z0,fixS,sphereInv_sphereInv z0]
      rw [mem_ball_zero_iff,norm_sphereInv,not_lt]
      have pos := norm_pos_iff.mpr z0
      rw [le_inv_comm₀ hB₀ pos,← one_div]
      exact hz.le
  have nearZero : invertedMap J =ᶠ[𝓝 (0 : Ambient d)] id := by
    filter_upwards [ball_mem_nhds (0 : Ambient d) Bpos] with z hz
    exact small z (mem_ball_zero_iff.mp hz)
  have nearOff : ∀ z : Ambient d, z ≠ 0 →
      invertedMap J =ᶠ[𝓝 z] fun y => sphereInv (J.symm (sphereInv y)) := by
    intro z hz
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    exact invertedMap_of_ne J hy
  have smoothOff : ∀ z : Ambient d, z ≠ 0 → ‖z‖ ≤ 1 →
      ContDiffAt ℝ ∞ (fun y => sphereInv (J.symm (sphereInv y))) z := by
    intro z hz le
    have inner : ContDiffAt ℝ ∞ (fun y : Ambient d => J.symm (sphereInv y)) z :=
      ContDiffAt.comp (g := J.symm) (f := sphereInv (X := Ambient d)) z
        J.symm.contDiff.contDiffAt (contDiffAt_sphereInv hz)
    exact ContDiffAt.comp (g := sphereInv (X := Ambient d))
      (f := fun y : Ambient d => J.symm (sphereInv y)) z
      (contDiffAt_sphereInv (inner_ne z hz le)) inner
  have smooth : ∀ z ∈ closedBall (0 : Ambient d) 1, ContDiffAt ℝ ∞ (invertedMap J) z := by
    intro z hz
    by_cases z0 : z = 0
    · rw [z0]
      exact contDiffAt_id.congr_of_eventuallyEq nearZero
    · exact (smoothOff z z0 (mem_closedBall_zero_iff.mp hz)).congr_of_eventuallyEq (nearOff z z0)
  have regular : ∀ z ∈ closedBall (0 : Ambient d) 1, Injective (fderiv ℝ (invertedMap J) z) := by
    intro z hz
    by_cases z0 : z = 0
    · rw [z0,nearZero.fderiv_eq]
      rw [fderiv_id]
      exact fun _ _ h => h
    · have le := mem_closedBall_zero_iff.mp hz
      rw [(nearOff z z0).fderiv_eq]
      have ds : DifferentiableAt ℝ (sphereInv (X := Ambient d)) z :=
        (contDiffAt_sphereInv z0).differentiableAt (by simp)
      have dJ : DifferentiableAt ℝ J.symm (sphereInv z) :=
        (J.symm.contDiff.contDiffAt).differentiableAt (by simp)
      have ds' : DifferentiableAt ℝ (sphereInv (X := Ambient d)) (J.symm (sphereInv z)) :=
        (contDiffAt_sphereInv (inner_ne z z0 le)).differentiableAt (by simp)
      have first : Injective (fderiv ℝ (J.symm ∘ sphereInv (X := Ambient d)) z) :=
        injective_fderiv_comp dJ ds (diffeomorph_fderiv_injective J.symm _)
          (sphereInv_fderiv_injective z0)
      exact injective_fderiv_comp (f := J.symm ∘ sphereInv (X := Ambient d))
        (h := sphereInv (X := Ambient d)) ds' (dJ.comp z ds)
        (sphereInv_fderiv_injective (inner_ne z z0 le)) first
  have inj : InjOn (invertedMap J) (closedBall (0 : Ambient d) 1) := by
    intro z hz z' hz' eq
    have le := mem_closedBall_zero_iff.mp hz
    have le' := mem_closedBall_zero_iff.mp hz'
    by_cases z0 : z = 0
    · by_cases z0' : z' = 0
      · rw [z0,z0']
      · rw [z0,invertedMap_zero,invertedMap_of_ne J z0'] at eq
        exact (sphereInv_ne_zero (inner_ne z' z0' le') eq.symm).elim
    · by_cases z0' : z' = 0
      · rw [z0',invertedMap_zero,invertedMap_of_ne J z0] at eq
        exact (sphereInv_ne_zero (inner_ne z z0 le) eq).elim
      · rw [invertedMap_of_ne J z0,invertedMap_of_ne J z0'] at eq
        exact sphereInv_inj z0 z0'
          (J.symm.injective (sphereInv_inj (inner_ne z z0 le) (inner_ne z' z0' le') eq))
  let R := SmoothDiskEmbedding.round (0 : Ambient d) 1 one_pos
  have Rimage : R.image = closedBall (0 : Ambient d) 1 := SmoothDiskEmbedding.round_image _ _ _
  obtain ⟨E,hE⟩ := exists_disk_comp R (invertedMap J) (Rimage ▸ smooth) (Rimage ▸ regular)
    (Rimage ▸ inj)
  -- the three sets
  have closedSet : closedBall (0 : Ambient d) 1 = {0} ∪ {z | z ≠ 0 ∧ (fun t : ℝ => 1 ≤ t) ‖z‖⁻¹} := by
    ext z
    rw [mem_closedBall_zero_iff]
    by_cases z0 : z = 0
    · simp [z0]
    · have pos := norm_pos_iff.mpr z0
      simp only [mem_union,mem_singleton_iff,z0,false_or,mem_ofPred_eq,ne_eq,not_false_eq_true,
        true_and]
      exact (one_le_inv₀ pos).symm
  have openSet : ball (0 : Ambient d) 1 = {0} ∪ {z | z ≠ 0 ∧ (fun t : ℝ => 1 < t) ‖z‖⁻¹} := by
    ext z
    rw [mem_ball_zero_iff]
    by_cases z0 : z = 0
    · simp [z0]
    · have pos := norm_pos_iff.mpr z0
      simp only [mem_union,mem_singleton_iff,z0,false_or,mem_ofPred_eq,ne_eq,not_false_eq_true,
        true_and]
      exact (one_lt_inv₀ pos).symm
  have sphereSet : sphere (0 : Ambient d) 1 = {z | z ≠ 0 ∧ (fun t : ℝ => t = 1) ‖z‖⁻¹} := by
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · intro one
      refine ⟨fun z0 => ?_,?_⟩
      · rw [z0,norm_zero] at one
        exact zero_ne_one one
      · change ‖z‖⁻¹ = 1
        rw [one,inv_one]
    · rintro ⟨-,one⟩
      exact inv_eq_one.mp one
  have setA : {u | (fun t : ℝ => 1 ≤ t) ‖J u‖} = (interior K.image)ᶜ := by
    ext u
    change 1 ≤ ‖J u‖ ↔ u ∉ interior K.image
    rw [memI,not_lt]
  have setB : {u | (fun t : ℝ => 1 < t) ‖J u‖} = K.imageᶜ := by
    ext u
    change 1 < ‖J u‖ ↔ u ∉ K.image
    rw [memK,not_le]
  have setC : {u | (fun t : ℝ => t = 1) ‖J u‖} = frontier K.image := by
    ext u
    change ‖J u‖ = 1 ↔ u ∈ frontier K.image
    rw [K.isClosed_image.frontier_eq,Set.mem_sdiff,memK,memI]
    constructor
    · intro one
      exact ⟨one.le,by rw [one]; exact lt_irrefl _⟩
    · rintro ⟨le,nlt⟩
      exact le_antisymm le (not_lt.mp nlt)
  refine ⟨E,?_,?_,?_⟩
  · rw [disk_comp_image hE,Rimage,closedSet,image_union,image_singleton,invertedMap_zero,
      invertedMap_image J _ (fun _ ht => ht),setA,union_comm]
  · rw [disk_comp_interior hE (Rimage ▸ inj),Rimage,interior_closedBall _ one_ne_zero,openSet,
      image_union,image_singleton,invertedMap_zero,invertedMap_image J _ (fun _ ht => ht.le),
      setB,union_comm]
  · rw [disk_comp_frontier hE,Rimage,frontier_closedBall _ one_ne_zero,sphereSet,
      invertedMap_image J (fun t : ℝ => t = 1) (fun _ ht => ht.ge),setC]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_disk_comp,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RegularOn.of_contDiffAt,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_disk_comp_local,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.disk_comp_image,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.disk_comp_frontier,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.disk_comp_interior,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.diffeomorph_fderiv_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.sphereInv_inj,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.invertedMap_image,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_inverted_exterior] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_inverted_exterior

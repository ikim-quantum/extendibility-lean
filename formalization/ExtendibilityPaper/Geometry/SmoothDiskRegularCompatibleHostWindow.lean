import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostMotion
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlasSmoothLift

/-!
# Literal host coordinates on a fixed inner physical window

The auxiliary distance-to-shared-set coordinate is unchanged when a remote
outer enclosure is enlarged. Thus both labeled copies, including the seam,
have an actual coordinate-preserving transition on a fixed inner window.
The proof localizes the distance infimum at a genuine shared point; it does
not assume physical injectivity of the doubled source.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry

/-- A known point of the smaller set localizes the distance infimum. -/
theorem infDist_eq_of_local_subset {E : Type*} [MetricSpace E]
    {S T : Set E} (hST : S⊆T) {x y : E} (hy : y∈S)
    (hlocal : T∩closedBall x (dist y x)⊆S) : infDist x S=infDist x T := by
  apply le_antisymm
  · calc
      infDist x S ≤ infDist x (T∩closedBall x (dist y x)) :=
        infDist_le_infDist_of_subset hlocal ⟨y,hST hy,mem_closedBall.mpr le_rfl⟩
      _ = infDist x T := infDist_inter_closedBall_of_mem (hST hy)
  · exact infDist_le_infDist_of_subset hST ⟨y,hy⟩

namespace DoubledCompactSource
variable {E : Type*} [MetricSpace E] {A B G A' B' G' W : Set E}

/-- Local agreement of the physical pieces and shared-distance labels gives
literal equality of the source carriers above the window. -/
theorem mem_carrier_iff_on_window
    (hA : ∀x∈W, x∈A ↔ x∈A') (hB : ∀x∈W, x∈B ↔ x∈B')
    (hG : ∀x∈W, infDist x G=infDist x G') {z : E×ℝ} (hz : z.1∈W) :
    z∈carrier A B G ↔ z∈carrier A' B' G' := by
  constructor
  · rintro (⟨x,hx,hxz⟩ | ⟨x,hx,hxz⟩)
    · have hxW : x∈W := by simpa only [←hxz,upper] using hz
      exact Or.inl ⟨x,(hA x hxW).mp hx,by
        change (x,infDist x G')=z
        rw [←hG x hxW]
        exact hxz⟩
    · have hxW : x∈W := by simpa only [←hxz,lower] using hz
      exact Or.inr ⟨x,(hB x hxW).mp hx,by
        change (x,-infDist x G')=z
        rw [←hG x hxW]
        exact hxz⟩
  · rintro (⟨x,hx,hxz⟩ | ⟨x,hx,hxz⟩)
    · have hxW : x∈W := by simpa only [←hxz,upper] using hz
      exact Or.inl ⟨x,(hA x hxW).mpr hx,by
        change (x,infDist x G)=z
        rw [hG x hxW]
        exact hxz⟩
    · have hxW : x∈W := by simpa only [←hxz,lower] using hz
      exact Or.inr ⟨x,(hB x hxW).mpr hx,by
        change (x,-infDist x G)=z
        rw [hG x hxW]
        exact hxz⟩

/-- The window transition preserves both coordinates of the original
labeled source; it does not collapse duplicate physical points. -/
def windowCoordinateHomeomorph
    (hA : ∀x∈W, x∈A ↔ x∈A') (hB : ∀x∈W, x∈B ↔ x∈B')
    (hG : ∀x∈W, infDist x G=infDist x G') :
    {z : Source A B G | physical A B G z∈W} ≃ₜ
      {z : Source A' B' G' | physical A' B' G' z∈W} where
  toFun z := ⟨⟨z.val.val,(mem_carrier_iff_on_window hA hB hG z.property).mp z.val.property⟩,z.property⟩
  invFun z := ⟨⟨z.val.val,(mem_carrier_iff_on_window hA hB hG z.property).mpr z.val.property⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

@[simp] theorem windowCoordinateHomeomorph_val
    (hA : ∀x∈W, x∈A ↔ x∈A') (hB : ∀x∈W, x∈B ↔ x∈B')
    (hG : ∀x∈W, infDist x G=infDist x G')
    (z : {z : Source A B G | physical A B G z∈W}) :
    (windowCoordinateHomeomorph hA hB hG z).val.val=z.val.val := rfl

end DoubledCompactSource

section OpenWindows
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
  (e : U≃ₜV) (x₀ : X) (y₀ : Y)

/-- Turn an actual homeomorphism of open windows into a partial chart.
Fallback values only totalize the map outside its declared source/target. -/
def openWindowChart : OpenPartialHomeomorph X Y := by
  classical
  refine {
    toFun := fun x => if hx:x∈U then (e ⟨x,hx⟩).val else y₀
    invFun := fun y => if hy:y∈V then (e.symm ⟨y,hy⟩).val else x₀
    source := U
    target := V
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := hU
    open_target := hV
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }
  · intro x hx
    simp only [dite_eq_left hx]
    exact (e ⟨x,hx⟩).property
  · intro y hy
    simp only [dite_eq_left hy]
    exact (e.symm ⟨y,hy⟩).property
  · intro x hx
    simp only [dite_eq_left hx,dite_eq_left (e ⟨x,hx⟩).property,e.symm_apply_apply]
  · intro y hy
    simp only [dite_eq_left hy,dite_eq_left (e.symm ⟨y,hy⟩).property,e.apply_symm_apply]
  · rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.continuous using 1
    funext z
    simp only [Set.domRestrict_apply,dite_eq_left z.property]
    rfl
  · rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.symm.continuous using 1
    funext z
    simp only [Set.domRestrict_apply,dite_eq_left z.property]
    rfl

@[simp] theorem openWindowChart_source : (openWindowChart hU hV e x₀ y₀).source=U := rfl
@[simp] theorem openWindowChart_target : (openWindowChart hU hV e x₀ y₀).target=V := rfl

theorem openWindowChart_apply (x : X) (hx : x∈U) :
    openWindowChart hU hV e x₀ y₀ x=(e ⟨x,hx⟩).val := by
  classical
  exact dite_eq_left hx

theorem openWindowChart_symm_apply (y : Y) (hy : y∈V) :
    (openWindowChart hU hV e x₀ y₀).symm y=(e.symm ⟨y,hy⟩).val := by
  classical
  exact dite_eq_left hy
end OpenWindows

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0<a)

/-- Monotonicity here changes only the enclosure, not either actual hole. -/
theorem regularCompatibleSharedRegion_mono {X Y : Set (Ambient d)} (hXY : X⊆Y) :
    F.regularCompatibleSharedRegion i X a ha⊆F.regularCompatibleSharedRegion i Y a ha := by
  intro x hx
  exact ⟨⟨⟨hXY hx.1.1.1,hx.1.1.2⟩,⟨hXY hx.1.2.1,hx.1.2.2⟩⟩,hx.2⟩

/-- A genuine shared point supplies the label-localization radius. -/
theorem regularCompatibleSharedRegion_infDist_eq_local
    {X Y : Set (Ambient d)} (hXY : X⊆Y) {x y : Ambient d}
    (hy : y∈F.regularCompatibleSharedRegion i X a ha)
    (hlocal : closedBall x (dist y x)⊆X) :
    infDist x (F.regularCompatibleSharedRegion i X a ha)=
      infDist x (F.regularCompatibleSharedRegion i Y a ha) := by
  apply infDist_eq_of_local_subset (F.regularCompatibleSharedRegion_mono i ha hXY) hy
  intro z hz
  exact ⟨⟨⟨hlocal hz.2,hz.1.1.1.2⟩,⟨hlocal hz.2,hz.1.1.2.2⟩⟩,hz.1.2⟩

/-- The original shared labels on the fixed inner ball are independent of
every later outer radius. The witness is derived from a smaller actual host. -/
theorem regularCompatibleSharedRegion_infDist_eq_round
    {B L depth : ℝ} (hB : 0<B)
    (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (B-depth))
    (hmargin : a/256≤depth) (hBL : 3*B≤L) {x : Ambient d}
    (hx : x∈closedBall F.outerBallCenter B) :
    infDist x (F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter (3*B)) a ha)=
      infDist x (F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter L) a ha) := by
  obtain ⟨y,hy⟩ := F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin (le_refl (0:ℝ))
  have hy' : y∈F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter B) a ha := by
    simpa only [add_zero] using hy
  have hyd : dist y F.outerBallCenter≤B := hy'.1.1.1
  have hBB : B≤3*B := by linarith
  apply F.regularCompatibleSharedRegion_infDist_eq_local i ha
    (closedBall_subset_closedBall hBL)
    (F.regularCompatibleSharedRegion_mono i ha (closedBall_subset_closedBall hBB) hy')
  intro z hz
  have hd := dist_triangle z x F.outerBallCenter
  have hyx := dist_triangle y F.outerBallCenter x
  rw [dist_comm F.outerBallCenter x] at hyx
  change dist z F.outerBallCenter≤3*B
  have hzx := mem_closedBall.mp hz
  have hxc := mem_closedBall.mp hx
  linarith

variable {X Y W : Set (Ambient d)} (hXY : X⊆Y) (hWX : W⊆X)
  (hG : ∀x∈W,
    infDist x (F.regularCompatibleSharedRegion i X a ha)=
      infDist x (F.regularCompatibleSharedRegion i Y a ha))

/-- Actual identity on both occurrence coordinates, restricted to a fixed
physical window. This preserves duplicated interior points separately. -/
def regularCompatibleHostWindowHomeomorph :
    {z : F.RegularCompatibleHost i X a ha | F.regularCompatibleHostPhysical i X a ha z∈W} ≃ₜ
      {z : F.RegularCompatibleHost i Y a ha | F.regularCompatibleHostPhysical i Y a ha z∈W} :=
  DoubledCompactSource.windowCoordinateHomeomorph
    (fun _ hx => ⟨fun h => ⟨hXY h.1,h.2⟩,fun h => ⟨hWX hx,h.2⟩⟩)
    (fun _ hx => ⟨fun h => ⟨hXY h.1,h.2⟩,fun h => ⟨hWX hx,h.2⟩⟩) hG

@[simp] theorem regularCompatibleHostWindowHomeomorph_val
    (z : {z : F.RegularCompatibleHost i X a ha | F.regularCompatibleHostPhysical i X a ha z∈W}) :
    (F.regularCompatibleHostWindowHomeomorph i ha hXY hWX hG z).val.val=z.val.val := rfl

/-- An actual partial homeomorphism on the entire open inner window. -/
def regularCompatibleHostWindowChart (hW : IsOpen W)
    (x₀ : F.RegularCompatibleHost i X a ha) (y₀ : F.RegularCompatibleHost i Y a ha) :
    OpenPartialHomeomorph (F.RegularCompatibleHost i X a ha) (F.RegularCompatibleHost i Y a ha) :=
  openWindowChart
    (hW.preimage (F.continuous_regularCompatibleHostPhysical i X a ha))
    (hW.preimage (F.continuous_regularCompatibleHostPhysical i Y a ha))
    (F.regularCompatibleHostWindowHomeomorph i ha hXY hWX hG) x₀ y₀

@[simp] theorem regularCompatibleHostWindowChart_source (hW : IsOpen W)
    (x₀ : F.RegularCompatibleHost i X a ha) (y₀ : F.RegularCompatibleHost i Y a ha) :
    (F.regularCompatibleHostWindowChart i ha hXY hWX hG hW x₀ y₀).source=
      {z | F.regularCompatibleHostPhysical i X a ha z∈W} := rfl

@[simp] theorem regularCompatibleHostWindowChart_target (hW : IsOpen W)
    (x₀ : F.RegularCompatibleHost i X a ha) (y₀ : F.RegularCompatibleHost i Y a ha) :
    (F.regularCompatibleHostWindowChart i ha hXY hWX hG hW x₀ y₀).target=
      {z | F.regularCompatibleHostPhysical i Y a ha z∈W} := rfl

theorem regularCompatibleHostWindowChart_val (hW : IsOpen W)
    (x₀ : F.RegularCompatibleHost i X a ha) (y₀ : F.RegularCompatibleHost i Y a ha)
    (z : F.RegularCompatibleHost i X a ha) (hz : F.regularCompatibleHostPhysical i X a ha z∈W) :
    (F.regularCompatibleHostWindowChart i ha hXY hWX hG hW x₀ y₀ z).val=z.val := by
  rw [regularCompatibleHostWindowChart,openWindowChart_apply _ _ _ _ _ z hz]
  rfl

theorem regularCompatibleHostWindowChart_symm_val (hW : IsOpen W)
    (x₀ : F.RegularCompatibleHost i X a ha) (y₀ : F.RegularCompatibleHost i Y a ha)
    (z : F.RegularCompatibleHost i Y a ha) (hz : F.regularCompatibleHostPhysical i Y a ha z∈W) :
    ((F.regularCompatibleHostWindowChart i ha hXY hWX hG hW x₀ y₀).symm z).val=z.val := by
  rw [regularCompatibleHostWindowChart,openWindowChart_symm_apply _ _ _ _ _ z hz]
  rfl

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.infDist_eq_of_local_subset,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.mem_carrier_iff_on_window,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.windowCoordinateHomeomorph,
      ``ExtendibilityPaper.Geometry.openWindowChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_mono,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_infDist_eq_local,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_infDist_eq_round,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostWindowHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostWindowChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostWindowChart_val,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostWindowChart_symm_val] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

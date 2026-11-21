import ExtendibilityPaper.SectionNine.BridgeReferenceFaceCharts
import ExtendibilityPaper.SectionNine.BridgeSlitPhysicalFold

/-! Compare both sheets at each physical cut with the same ambient coordinate,
including the rim. The additional coordinate changes of the middle piece and
the second cut have smooth inverses near their entire attaching disks. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSlitRim
open BridgeSpine.ThreeDiskReference
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : V}

private theorem meridian_reflect (a b : ℝ) :
    meridian (⟨-a,b⟩ : ℂ) = (-(meridian (⟨a,b⟩ : ℂ)).1,(meridian (⟨a,b⟩ : ℂ)).2) := by
  apply Prod.ext <;>
    simp [meridian,cayley_im,cayley_re,Complex.normSq_apply,neg_div]

theorem physicalChart_mirror (hp : ‖p‖=1) (v : V) :
    physicalChart hp (mirror p v) = mirror p (physicalChart hp v) := by
  have perpEq : perp p (mirror p v)=perp p v := by
    rw [perp,inner_mirror hp,mirror,perp]
    module
  have eq := meridian_reflect ⟪p,v⟫_ℝ ‖perp p v‖
  change (meridian (profile p (mirror p v))).1 • p +
      ((1+(meridian (profile p (mirror p v))).2)/‖perp p (mirror p v)‖) • perp p (mirror p v)
    = mirror p ((meridian (profile p v)).1 • p +
      ((1+(meridian (profile p v)).2)/‖perp p v‖) • perp p v)
  simp only [profile,perpEq,inner_mirror hp,eq]
  simp only [mirror,inner_add_right,real_inner_smul_right,
    inner_perp hp,real_inner_self_eq_norm_sq,hp,one_pow,mul_one,mul_zero,add_zero]
  module

/-- The Cayley data before the slit square root on a single reference disk. -/
def SheetReads (hp : ‖p‖=1) (middle : Bool) (w y : V) : Prop :=
  ∃ z : Half, z.1 = -(cayley (profile p w)).im ∧ z.2.val = -(cayley (profile p w)).re ∧
    place p (direction p w)
      (chart (Quot.mk Glue (if middle then Sum.inl z else Sum.inr z))) = physicalChart hp y

private theorem reads_fold (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) :
    SheetReads hp true (fold p v) v := by
  obtain ⟨z,hs,ht,h,_⟩ := folded_reference_rim_coordinates hp hv
  exact ⟨z,hs,ht,h⟩

private theorem reads_reflected (hp : ‖p‖=1) {v : V} (hv : v∈end0 p) :
    SheetReads hp false (fold p (mirror p v)) v := by
  obtain ⟨z,hs,ht,_,h⟩ := folded_reference_rim_coordinates hp ((mirror_bijOn hp).mapsTo hv)
  rw [physicalChart_mirror hp,mirror_mirror hp] at h
  exact ⟨z,hs,ht,h⟩

variable [FiniteDimensional ℝ V]

/-- Inverting the near transition on the middle disk makes both sheet
readouts coincide with the physical chart around the flat cut. -/
theorem near_cut_comparison (hp : ‖p‖=1) :
    ∃ e : OpenPartialHomeomorph V V, backHemisphere p ⊆ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ v∈face0 p, fold p v ∈ e.source) ∧
      (∀ v∈mid p, fold p v ∈ e.source →
        SheetReads hp true (e.symm (unfoldMid p v)) v) ∧
      (∀ v∈end0 p, SheetReads hp false (unfoldEnd0 p v) v) := by
  obtain ⟨e,sub,eq,sm,si⟩ := near_face_chart hp
  refine ⟨e,sub,sm,si,?_,?_,fun _ hv => reads_reflected hp hv⟩
  · intro v hv
    apply sub
    rw [←unfoldEnd0_image_face0 hp]
    exact ⟨v,hv,by simp only [unfoldEnd0,mirror_of_inner_eq_zero hv.2]⟩
  · intro v hv hin
    have h : unfoldMid p v = e (fold p v) := (eq _).symm
    rw [h,e.left_inv hin]
    exact reads_fold hp hv.1

/-- The same smooth physical coordinate straightens both sheets of the
curved far cut. Its composition with the physical chart contains the
entire far rim in its source. -/
theorem far_cut_comparison (hp : ‖p‖=1) :
    ∃ e : OpenPartialHomeomorph V V, face1 p ⊆ e.source ∧ e '' face1 p = face0 p ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      rim1 p ⊆ (e.trans (physicalChart hp)).source ∧
      (∀ v∈mid p, SheetReads hp true (unfoldMid p v) (e v)) ∧
      (∀ v∈end1 p, SheetReads hp false (unfoldEnd1 p v) (e v)) := by
  obtain ⟨e,inside,eq,im,sm,si⟩ := far_face_chart hp
  refine ⟨e,inside,im,sm,si,?_,?_,?_⟩
  · intro v hv
    refine ⟨inside ⟨hv.1,hv.2.2⟩,?_⟩
    change e v ∈ (physicalChart hp).source
    rw [eq]
    exact (physicalChart_rim hp hv.2).1
  · intro v hv
    rw [eq]
    exact reads_fold hp ⟨norm_sigma_le hp (norm_fold_le hp hv.1),hv.2⟩
  · intro v hv
    rw [eq]
    exact reads_reflected hp ⟨norm_sigma_le hp (norm_fold_le hp hv.1),hv.2⟩

end ExtendibilityPaper.SectionNine.BridgeSlitRim
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSlitRim.near_cut_comparison,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.far_cut_comparison] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

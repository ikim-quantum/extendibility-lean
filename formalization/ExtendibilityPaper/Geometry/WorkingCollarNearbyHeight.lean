import ExtendibilityPaper.Geometry.WorkingCollarNearbyCover
import ExtendibilityPaper.Geometry.WorkingCollarRegions

/-! Uniform height control for actual nearby lifts. The resulting inclusions
apply to full strict witness regions, not just their visible marginals. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry

/-- Joint continuity on a compact source gives uniform scalar closeness. -/
theorem eventually_abs_sub_lt_of_compact
    {P A : Type*} [TopologicalSpace P] [TopologicalSpace A] [CompactSpace A]
    (f : P → A → ℝ) (hf : Continuous (fun qx : P × A => f qx.1 qx.2))
    (p : P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ x, |f q x - f p x| < ε := by
  have he : ∀ᶠ q in 𝓝 p, ∀ x ∈ (univ : Set A), |f q x-f p x|<ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    have h : Continuous (fun qx : P × A => |f qx.1 qx.2-f p qx.2|) :=
      (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).abs
    exact h.continuousAt (isOpen_Iio.mem_nhds (by simpa using hε))
  filter_upwards [he] with q hq x
  exact hq x (mem_univ _)

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N}
namespace WorkingCollar

/-- A strict smaller witness is contained in the literal closed smaller completion. -/
theorem witnessRegion_subset_range_inclusion {e a : ℝ} (hea : e ≤ a) :
    witnessRegion b a e ⊆ range (inclusion (b := b) hea) := by
  intro z hz
  refine ⟨⟨z.val,?_⟩,?_⟩
  · rcases z.property with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1,hz.le,h.2.2⟩
  · exact Subtype.ext rfl

/-- Height closeness controls the image of every strict witness. -/
theorem image_witnessRegion_subset_of_height_close {a c ε : ℝ}
    (L : Completion b c → Completion b a)
    (hL : ∀ x, |(L x).val.2-x.val.2| < ε) (w : ℝ) :
    L '' witnessRegion b c w ⊆ witnessRegion b a (w+ε) := by
  rintro z ⟨x,hx,rfl⟩
  have h := (abs_lt.mp (hL x)).1
  change -w < x.val.2 at hx
  change -(w+ε) < (L x).val.2
  linarith

theorem image_visibleRegion_subset_of_height_close {a c ε : ℝ}
    (L : Completion b c → Completion b a)
    (hL : ∀ x, |(L x).val.2-x.val.2| < ε) :
    L '' visibleRegion b c ⊆ witnessRegion b a ε := by
  rintro z ⟨x,hx,rfl⟩
  have h := (abs_lt.mp (hL x)).1
  rw [(mem_visibleRegion b c x).mp hx] at h
  simpa using h

/-- Range coverage and height control locate preimages in the correct strict witness. -/
theorem witnessRegion_subset_image_of_height_close {a c e ε : ℝ}
    (hea : e ≤ a) (L : Completion b c → Completion b a)
    (hL : ∀ x, |(L x).val.2-x.val.2| < ε)
    (hcover : range (inclusion (b := b) hea) ⊆ range L) :
    witnessRegion b a e ⊆ L '' witnessRegion b c (e+ε) := by
  intro z hz
  obtain ⟨x,rfl⟩ := hcover (witnessRegion_subset_range_inclusion hea hz)
  refine ⟨x,?_,rfl⟩
  have h := (abs_lt.mp (hL x)).2
  change -e < (L x).val.2 at hz
  change -(e+ε) < x.val.2
  linarith

theorem visibleRegion_subset_image_of_height_close {a c e ε : ℝ}
    (_he : 0 ≤ e) (hea : e ≤ a) (L : Completion b c → Completion b a)
    (hL : ∀ x, |(L x).val.2-x.val.2| < ε)
    (hcover : range (inclusion (b := b) hea) ⊆ range L) :
    visibleRegion b a ⊆ L '' witnessRegion b c ε := by
  rintro z ⟨m,rfl⟩
  have hz : original b a m ∈ range (inclusion (b := b) hea) :=
    ⟨original b e m,rfl⟩
  obtain ⟨x,hx⟩ := hcover hz
  refine ⟨x,?_,hx⟩
  have h := (abs_lt.mp (hL x)).2
  rw [hx] at h
  change 0-x.val.2 < ε at h
  change -ε < x.val.2
  linarith
end WorkingCollar

namespace TameParameterSpace.Point
open WorkingCollar
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M] {R : ℝ}

/-- Every actual lift is uniformly close in source height on an open
neighborhood in the genuine tame-parameter topology. -/
theorem exists_open_completed_lift_height (p : Point b R)
    (a c : ℝ) (hc : 0 ≤ c) (hca : c ≤ a)
    {margin : Set (Completion b a)}
    (L : NearbyMapLift (p.completedMap a) (inclusionContinuous hca)
      (p.completedContinuous c) margin) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (Point b R), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∃ hq : q.completedContinuous c ∈ L.maps,
        ∀ x, |(L.map ⟨q.completedContinuous c,hq⟩ x).val.2-x.val.2| < ε := by
  let W : Set (Point b R) := (fun q => q.completedContinuous c) ⁻¹' L.maps
  have hW : IsOpen W := L.open_maps.preimage (continuous_completedContinuous hc)
  let pW : W := ⟨p,L.base_mem⟩
  let φ : W → L.maps := fun q => ⟨q.val.completedContinuous c,q.property⟩
  have hφ : Continuous φ :=
    ((continuous_completedContinuous hc).comp continuous_subtype_val).subtype_mk _
  let F : W → Completion b c → ℝ := fun q x => (L.map (φ q) x).val.2
  have hF : Continuous (fun qx : W × Completion b c => F qx.1 qx.2) :=
    continuous_snd.comp (continuous_subtype_val.comp
      (L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd)))
  have he := eventually_abs_sub_lt_of_compact F hF pW hε
  have hbase (x : Completion b c) : F pW x = x.val.2 :=
    congrArg (fun z : Completion b a => z.val.2) (L.base_lift x)
  simp_rw [hbase] at he
  obtain ⟨V,hVsub,hVo,hpV⟩ := mem_nhds_iff.mp he
  refine ⟨Subtype.val '' V,hW.isOpenEmbedding_subtypeVal.isOpenMap _ hVo,
    ⟨pW,hpV,rfl⟩,?_⟩
  rintro q ⟨qW,hqW,rfl⟩
  exact ⟨qW.property,hVsub hqW⟩

/-- The same actual open neighborhood supplies both full witness image
containment and preimages of fixed smaller witnesses in their correct bands. -/
theorem exists_open_completed_lift_witness_comparison (p : Point b R)
    (a c e : ℝ) (he : 0 ≤ e) (hec : e < c) (hca : c ≤ a) (haR : a < R)
    {margin : Set (Completion b a)}
    (L : NearbyMapLift (p.completedMap a) (inclusionContinuous hca)
      (p.completedContinuous c) margin) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (Point b R), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∃ hq : q.completedContinuous c ∈ L.maps,
        let l := L.map ⟨q.completedContinuous c,hq⟩
        (∀ x, |(l x).val.2-x.val.2| < ε) ∧
        (l '' visibleRegion b c ⊆ witnessRegion b a ε) ∧
        (∀ w, l '' witnessRegion b c w ⊆ witnessRegion b a (w+ε)) ∧
        (visibleRegion b a ⊆ l '' witnessRegion b c ε) ∧
        (witnessRegion b a e ⊆ l '' witnessRegion b c (e+ε)) := by
  obtain ⟨U,hU,hpU,hUh⟩ := p.exists_open_completed_lift_height a c (he.trans hec.le) hca L hε
  obtain ⟨V,hV,hpV,hVc⟩ := p.exists_open_completed_lift_cover a c e he hec hca haR L
  refine ⟨U∩V,hU.inter hV,⟨hpU,hpV⟩,?_⟩
  intro q hq
  obtain ⟨hqL,hh⟩ := hUh q hq.1
  obtain ⟨hqL',hc⟩ := hVc q hq.2
  exact ⟨hqL,hh,image_visibleRegion_subset_of_height_close _ hh,
    image_witnessRegion_subset_of_height_close _ hh,
    visibleRegion_subset_image_of_height_close he (hec.le.trans hca) _ hh hc,
    witnessRegion_subset_image_of_height_close (hec.le.trans hca) _ hh hc⟩

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.eventually_abs_sub_lt_of_compact,
      ``ExtendibilityPaper.Geometry.WorkingCollar.witnessRegion_subset_range_inclusion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.image_witnessRegion_subset_of_height_close,
      ``ExtendibilityPaper.Geometry.WorkingCollar.image_visibleRegion_subset_of_height_close,
      ``ExtendibilityPaper.Geometry.WorkingCollar.witnessRegion_subset_image_of_height_close,
      ``ExtendibilityPaper.Geometry.WorkingCollar.visibleRegion_subset_image_of_height_close,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_lift_height,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_lift_witness_comparison] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

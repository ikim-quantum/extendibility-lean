import ExtendibilityPaper.Geometry.WorkingCollarSignedStripBand
import ExtendibilityPaper.Geometry.WorkingCollarTransportedSignedCover

/-!
# Reverse containment of nearby original deep cores

Compactness keeps the transported original source within a fixed thin outer
witness. Coverage of the reference shallow band and injectivity of the actual
transport then exclude the nearby deep core from that shallow region.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

omit [T2Space M] in
/-- Joint continuity and compactness keep every transported original point
strictly above any prescribed negative outer height near the base map. -/
theorem eventually_original_height_gt (p : Point b R)
    (a c e : ℝ) (he : 0 < e) (hca : c ≤ a)
    (W : Set (Point b R)) (hpW : p ∈ W)
    (E : W × Completion b c → Completion b a) (hE : Continuous E)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion hca x) :
    ∀ᶠ q : W in 𝓝 (⟨p,hpW⟩ : W), ∀ x : M,
      -e < (E (q,original b c x)).val.2 := by
  have hcont : Continuous (fun qx : W × M => (E (qx.1,original b c qx.2)).val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp
      (hE.comp (continuous_fst.prodMk ((continuous_original b c).comp continuous_snd))))
  have hh : ∀ᶠ q : W in 𝓝 (⟨p,hpW⟩ : W), ∀ x ∈ (univ : Set M),
      -e < (E (q,original b c x)).val.2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    apply hcont.continuousAt
    apply isOpen_Ioi.mem_nhds
    change -e < (E (⟨p,hpW⟩,original b c x)).val.2
    rw [hbase]
    change -e < (0 : ℝ)
    linarith
  filter_upwards [hh] with q hq x
  exact hq x (mem_univ _)

/-- Assembly from actual signed-band coverage. The coverage hypothesis is
eventual near the reference parameter, not an assumed comparison of cores. -/
theorem exists_open_reverse_deep_of_signed_cover (p : Point b R)
    (r : ℝ) (hr : 0 < r) (hR : 8*r < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (E : W × Completion b (4*r) → Completion b (8*r)) (hE : Continuous E)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion (by linarith : 4*r ≤ 8*r) x)
    (hinj : ∀ q : W, Function.Injective (fun x => E (q,x)))
    (hcover : ∀ᶠ q : W in 𝓝 (⟨p,hpW⟩ : W),
      range (p.signedStrip (8*r) r (3*r) (by linarith)) ⊆
        range (fun z : N × Icc (-(2*r)) (4*r) =>
          E (q,q.val.signedStrip (4*r) (2*r) (4*r) (by linarith) z))) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      ∀ q : V,
        (fun x => E (⟨q.val,hVW q.property⟩,x)) ''
            (original b (4*r) '' deepOriginal q.val.collar (5*r)) ⊆
          original b (8*r) '' deepOriginal p.collar (3*r) := by
  have hheight := p.eventually_original_height_gt (8*r) (4*r) r hr
    (by linarith) W hpW E hE hbase
  have hreverse : ∀ᶠ q : W in 𝓝 (⟨p,hpW⟩ : W),
      (fun x => E (q,x)) '' (original b (4*r) '' deepOriginal q.val.collar (5*r)) ⊆
        original b (8*r) '' deepOriginal p.collar (3*r) := by
    filter_upwards [hheight,hcover] with q hheightq hcoverq
    rintro z ⟨x,⟨m,hm,rfl⟩,rfl⟩
    by_contra hz
    have hzband := p.mem_signedStrip_eight_three_range hr (by linarith) (hheightq m) hz
    obtain ⟨v,hv⟩ := hcoverq hzband
    have hsame := hinj q hv
    have hnot := q.val.signedStrip_not_mem_original_deep (4*r) (2*r) (4*r) (5*r)
      (by linarith) (by positivity) (by linarith) v
    apply hnot
    rw [hsame]
    exact ⟨m,hm,rfl⟩
  obtain ⟨B,hBsub,hBo,hpB⟩ := mem_nhds_iff.mp hreverse
  let V := Subtype.val '' B
  have hV : IsOpen V := hW.isOpenEmbedding_subtypeVal.isOpenMap _ hBo
  have hpV : p ∈ V := ⟨⟨p,hpW⟩,hpB,rfl⟩
  have hVW : V ⊆ W := by rintro q ⟨qW,_,rfl⟩; exact qW.property
  refine ⟨V,hV,hpV,hVW,?_⟩
  intro q
  obtain ⟨qW,hqB,hqeq⟩ := q.property
  have heq : qW = (⟨q.val,hVW q.property⟩ : W) := Subtype.ext hqeq
  subst qW
  exact hBsub hqB

/-- Every actual continuous nearby physical embedding carries its original
depth-`5r` core into the reference original depth-`3r` core after shrinking
the parameter neighborhood. Signed-band coverage is proved geometrically. -/
theorem exists_open_reverse_deep (p : Point b R)
    (r : ℝ) (hr : 0 < r) (hR : 8*r < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (E : W × Completion b (4*r) → Completion b (8*r)) (hE : Continuous E)
    (hphysical : ∀ q x, p.completedMap (8*r) (E (q,x)) = q.val.completedMap (4*r) x)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion (by linarith : 4*r ≤ 8*r) x)
    (hinj : ∀ q : W, Function.Injective (fun x => E (q,x))) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      ∀ q : V,
        (fun x => E (⟨q.val,hVW q.property⟩,x)) ''
            (original b (4*r) '' deepOriginal q.val.collar (5*r)) ⊆
          original b (8*r) '' deepOriginal p.collar (3*r) := by
  obtain ⟨U,hU,hpU,hUW,hcover⟩ :=
    p.exists_open_signed_cover hr hR W hW hpW E hE hphysical hbase
  apply p.exists_open_reverse_deep_of_signed_cover r hr hR W hW hpW E hE hbase hinj
  have hUevent : ∀ᶠ q : W in 𝓝 (⟨p,hpW⟩ : W), q.val ∈ U :=
    continuous_subtype_val.continuousAt (hU.mem_nhds hpU)
  filter_upwards [hUevent] with q hq
  exact hcover ⟨q.val,hq⟩

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.eventually_original_height_gt,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_reverse_deep_of_signed_cover,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_reverse_deep] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

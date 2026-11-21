import ExtendibilityPaper.Geometry.WorkingCollarReverseDeep

/-! Reverse comparison with arbitrary strictly separated inward depths.
The auxiliary signed tube uses their midpoint, independently of the outer
completion widths. In particular, nearby depth five maps into fixed depth four. -/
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

/-- Actual nearby source embeddings preserve any strict inward-depth gap.
The signed tube coverage is constructed, not assumed. -/
theorem exists_open_reverse_deep_at_depths (p : Point b R)
    (r : ℝ) (hr : 0 < r) (hR : 8*r < R)
    (k₀ k₁ : ℝ) (hk₀ : 0 < k₀) (hgap : k₀ < k₁) (hk₁R : k₁ < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (E : W × Completion b (4*r) → Completion b (8*r)) (hE : Continuous E)
    (hphysical : ∀ q x, p.completedMap (8*r) (E (q,x)) = q.val.completedMap (4*r) x)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion (by linarith : 4*r ≤ 8*r) x)
    (hinj : ∀ q : W, Function.Injective (fun x => E (q,x))) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      ∀ q : V,
        (fun x => E (⟨q.val,hVW q.property⟩,x)) ''
            (original b (4*r) '' deepOriginal q.val.collar k₁) ⊆
          original b (8*r) '' deepOriginal p.collar k₀ := by
  let T := (k₀+k₁)/2
  have hTk : T < k₁ := by dsimp only [T]; linarith
  have hkT : k₀ < T := by dsimp only [T]; linarith
  obtain ⟨U,hU,hpU,hUW,hcover⟩ := p.exists_open_signed_strip_cover
    (8*r) (4*r) (2*r) T r k₀ hr.le hk₀.le (by linarith) hkT
    (by linarith) (by linarith) (by linarith) hR (hTk.trans hk₁R)
    W hW hpW E hE hphysical hbase
  have hUevent : ∀ᶠ q : W in 𝓝 (⟨p,hpW⟩ : W), q.val ∈ U :=
    continuous_subtype_val.continuousAt (hU.mem_nhds hpU)
  have hheight := p.eventually_original_height_gt (8*r) (4*r) r hr
    (by linarith) W hpW E hE hbase
  have hreverse : ∀ᶠ q : W in 𝓝 (⟨p,hpW⟩ : W),
      (fun x => E (q,x)) '' (original b (4*r) '' deepOriginal q.val.collar k₁) ⊆
        original b (8*r) '' deepOriginal p.collar k₀ := by
    filter_upwards [hheight,hUevent] with q hheightq hqU
    rintro z ⟨x,⟨m,hm,rfl⟩,rfl⟩
    by_contra hz
    have hzband := p.mem_signedStrip_range_of_not_mem_deepOriginal
      (8*r) k₀ r (by positivity) hk₀ (hgap.trans hk₁R) (by linarith) (hheightq m) hz
    obtain ⟨v,hv⟩ := hcover ⟨q.val,hqU⟩ hzband
    have hsame := hinj q hv
    have hnot := q.val.signedStrip_not_mem_original_deep (4*r) (2*r) T k₁
      (by linarith) (hk₀.trans hgap) hTk v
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

/-- The reference depth-four core contains every transported nearby
depth-five core. The auxiliary inward tube reaches `9r/2`, while the
outer completion width stays `4r`. -/
theorem exists_open_reverse_deep_five_four (p : Point b R)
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
          original b (8*r) '' deepOriginal p.collar (4*r) :=
  p.exists_open_reverse_deep_at_depths r hr hR (4*r) (5*r)
    (by positivity) (by linarith) (by linarith) W hW hpW E hE hphysical hbase hinj

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_reverse_deep_at_depths,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_reverse_deep_five_four] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

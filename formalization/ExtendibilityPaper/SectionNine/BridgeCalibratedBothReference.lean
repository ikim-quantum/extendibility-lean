import ExtendibilityPaper.SectionNine.BridgeCalibratedNearReference

/-! One placement of the reference attachment with calibrated smooth rim
coordinates at both cuts.

The placement is the corrected placement `K.ballHomeomorph` of a near
correction `K`, a homeomorphism of the reference attachment onto the closed
unit ball. The ends are placed as before the correction, so the hole
labels are kept.

At the near cut the calibrated rim chart was identified with the physical
chart of the uncut ball under this placement. At the far cut the
identification was made for the uncorrected placement. The correction is
the identity on an open neighborhood `K.O` of the back hemisphere of the
middle disk, so the two placements agree on the far sheet points whose
collar parameters lie in the open set `K.farSheet`. That set contains a
product window around the far rim, by compactness, and rim data of the far
face exist at every small width and depth with the label `backChart m` as
both charts. For rim data whose window lies in `K.farSheet` the two
placements agree on the whole source of the calibrated chart, and the far
identity transfers to the corrected placement.

`exists_calibrated_reference_placement` states the result for both rims at
once. The ambient coordinate is the physical chart at the near rim, and
`sigma ∘ fold` followed by the physical chart at the far rim. Both are
smooth with smooth inverses at the placed points.

`contDiffWithinAt_placement_iff` is the test which remains for a
parametrization `ψ` of a piece of the attachment by an original chart: the
placement read in the ambient coordinate is smooth along `ψ` exactly when
the calibrated chart, placed by the explicit map `place`, is smooth along
`ψ`. The second function does not involve the placement. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half Glue place physicalChart)
open CalibratedFar CalibratedNear

namespace CalibratedBoth
variable {m : ℕ}

/-! ### The test along a parametrization -/

/-- Two maps of a space which agree on a set are smooth along a
parametrization into that set together. No structure on the space is
used. -/
theorem contDiffWithinAt_placement_iff {Q Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A B : Q → W} {N : Set Q}
    (same : ∀ q ∈ N, A q = B q) {ψ : Z → Q} {s : Set Z} {y₀ : Z}
    (near : ∀ᶠ y in 𝓝[s] y₀, ψ y ∈ N) (at_point : ψ y₀ ∈ N) :
    ContDiffWithinAt ℝ ∞ (fun y => A (ψ y)) s y₀ ↔
      ContDiffWithinAt ℝ ∞ (fun y => B (ψ y)) s y₀ := by
  have ev : (fun y => A (ψ y)) =ᶠ[𝓝[s] y₀] fun y => B (ψ y) := near.mono fun y hy => same _ hy
  exact ⟨fun h => h.congr_of_eventuallyEq ev.symm (same _ at_point).symm,
    fun h => h.congr_of_eventuallyEq ev (same _ at_point)⟩

/-! ### The far cut under the corrected placement -/

/-- Rim data of the reference diagram at the far face whose whole window
lies in the far sheet of the correction. The charts are the label of the
far face on the whole parameter space. -/
theorem exists_far_rimData (K : NearCorrection m) :
    ∃ D : LocalRim.RimData (refMiddle m) (refEnd m) true, D.δ ≤ 1/4 ∧
      (∀ x, D.F x = refMiddleChart m true x) ∧ (∀ x, D.H x = refEndChart m true x) ∧
      ∀ (θ : RoundBall.Boundary m) (p : Half), p ∈ LocalRim.window D.ε D.δ →
        ((p.2.val,(1+p.1) • θ.val) : ℝ × Ambient m) ∈ K.farSheet := by
  obtain ⟨ε₁,δ₁,hε₁,ε₁lt,hδ₁,δ₁lt,window⟩ := exists_product_window K.isOpen_farSheet
    (fun _ hq => K.face_subset_farSheet ⟨hq.1,sphere_subset_closedBall hq.2⟩)
  obtain ⟨ε₀,hε₀,data⟩ := LocalRim.exists_rimData (refMiddle m) (refEnd m) true
    (F:=backChart m) (H:=backChart m) (F':=nearChart m) backChart_openFaceChart
    backChart_openFaceChart nearChart_openFaceChart (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    refMiddle_disjoint.symm
  obtain ⟨D,Dε,Dδ,DF,DH⟩ := data (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_left _ _)
    ((min_le_right _ _).trans_lt ε₁lt) (min δ₁ (1/4)) (lt_min hδ₁ (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨D,by rw [Dδ]; exact min_le_right _ _,DF,DH,?_⟩
  intro θ p hp
  rw [Dε,Dδ] at hp
  have hs := abs_lt.mp hp.1
  have e1 := min_le_right ε₀ ε₁
  have d1 := min_le_left δ₁ (1/4 : ℝ)
  have t0 : 0 ≤ p.2.val := p.2.property
  have t1 : p.2.val < min δ₁ (1/4) := hp.2
  have nx : ‖(1+p.1) • θ.val‖ = 1+p.1 := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith),mem_sphere_zero_iff_norm.mp θ.property,
      mul_one]
  apply window
  · rw [abs_of_nonneg t0]
    linarith
  · rw [nx]
    linarith
  · rw [nx]
    linarith

variable [NeZero m]

/-- On the source of the calibrated chart of far rim data whose window
lies in the far sheet, the corrected placement is the uncorrected one. -/
theorem point_eq_refHomeomorph_far (K : NearCorrection m)
    (D : LocalRim.RimData (refMiddle m) (refEnd m) true)
    (agreeF : ∀ x ∈ LocalRim.annulus m D.ε, D.F x = refMiddleChart m true x)
    (inside : ∀ (θ : RoundBall.Boundary m) (p : Half), p ∈ LocalRim.window D.ε D.δ →
      ((p.2.val,(1+p.1) • θ.val) : ℝ × Ambient m) ∈ K.farSheet) :
    ∀ q ∈ D.calibratedChart.source, K.point q = (refHomeomorph m q).val := by
  intro q hq
  rw [LocalRim.RimData.calibratedChart_source] at hq
  have win : BridgeSlitRim.foldPoint (D.rimChart q).2 ∈ LocalRim.window D.ε D.δ :=
    D.rimChart.map_source hq
  have back : D.invFun (D.rimChart q) = q := D.rimChart.left_inv hq
  have t1 : (BridgeSlitRim.foldPoint (D.rimChart q).2).2.val ≤ 1 := by
    linarith [win.2,D.δ_lt]
  by_cases s : 0 ≤ (D.rimChart q).2.1
  · rw [D.invFun_of_nonneg s] at back
    obtain ⟨hv,-,-⟩ := LocalRim.sheetVec_spec D.F D.ε_lt D.δ_lt D.subF (D.rimChart q).1 win
    have xa := (LocalRim.polar_mem_annulus (m:=m) D.ε_lt (D.rimChart q).1 win).2
    have he : D.F ((1+(BridgeSlitRim.foldPoint (D.rimChart q).2).1) • (D.rimChart q).1.val) =
        backChart m ((1+(BridgeSlitRim.foldPoint (D.rimChart q).2).1) • (D.rimChart q).1.val) :=
      agreeF _ xa
    have col : LocalRim.sheetVec D.F (D.rimChart q).1 (BridgeSlitRim.foldPoint (D.rimChart q).2) =
        outerCollar (backChart m) ((BridgeSlitRim.foldPoint (D.rimChart q).2).2.val,
          (1+(BridgeSlitRim.foldPoint (D.rimChart q).2).1) • (D.rimChart q).1.val) := by
      change (1 - (BridgeSlitRim.foldPoint (D.rimChart q).2).2.val) •
          (D.F ((1+(BridgeSlitRim.foldPoint (D.rimChart q).2).1) • (D.rimChart q).1.val)).val =
        (1 - (BridgeSlitRim.foldPoint (D.rimChart q).2).2.val) •
          (backChart m ((1+(BridgeSlitRim.foldPoint (D.rimChart q).2).1) •
            (D.rimChart q).1.val)).val
      rw [he]
    have far := K.point_far (q:=((BridgeSlitRim.foldPoint (D.rimChart q).2).2.val,
        (1+(BridgeSlitRim.foldPoint (D.rimChart q).2).1) • (D.rimChart q).1.val))
      (inside (D.rimChart q).1 _ win) (BridgeSlitRim.foldPoint (D.rimChart q).2).2.property t1
    rw [← col] at far
    rw [← back,far]
    exact (refHomeomorph_middle (m:=m) hv).symm
  · rw [D.invFun_of_neg s] at back
    obtain ⟨hv,-,-⟩ := LocalRim.sheetVec_spec D.H D.ε_lt D.δ_lt D.subH (D.rimChart q).1 win
    rw [← back]
    exact K.point_tip_eq_refPoint true hv

/-- The far-cut chart identity under the corrected placement. -/
theorem calibrated_far_corrected (K : NearCorrection m)
    (D : LocalRim.RimData (refMiddle m) (refEnd m) true)
    (agreeF : ∀ x ∈ LocalRim.annulus m D.ε, D.F x = refMiddleChart m true x)
    (agreeH : ∀ x ∈ LocalRim.annulus m D.ε, D.H x = refEndChart m true x)
    (inside : ∀ (θ : RoundBall.Boundary m) (p : Half), p ∈ LocalRim.window D.ε D.δ →
      ((p.2.val,(1+p.1) • θ.val) : ℝ × Ambient m) ∈ K.farSheet) :
    ∀ q ∈ D.calibratedChart.source,
      place (refPole m : Ambient (m+1)) (dirEmbed m (D.calibratedChart q).1.val)
          (D.calibratedChart q).2 =
        physicalChart norm_refPole (sigma (refPole m : Ambient (m+1))
          (fold (refPole m : Ambient (m+1)) (K.point q))) := by
  intro q hq
  rw [point_eq_refHomeomorph_far K D agreeF inside q hq]
  exact calibrated_far_chart D agreeF agreeH q hq

omit [NeZero m] in
/-- The placement of a point of the far rim of the middle disk is a point
of the far rim of the uncut ball. -/
theorem packMid_backChart_mem_rim1 {x : Ambient m} (hx : ‖x‖ = 1) :
    packMid (refPole m : Ambient (m+1)) (backChart m x : Ambient (m+1)) ∈
      rim1 (refPole m : Ambient (m+1)) := by
  have hp := norm_refPole (m:=m)
  have hW : (backChart m x : Ambient (m+1)) ∈ closedBall (0:Ambient (m+1)) 1 :=
    mem_closedBall_zero_iff.mpr (norm_backChart x).le
  have hv := (packMid_bijOn hp).mapsTo hW
  have unf : fold (refPole m : Ambient (m+1)) (sigma (refPole m : Ambient (m+1))
      (fold (refPole m : Ambient (m+1))
        (packMid (refPole m : Ambient (m+1)) (backChart m x : Ambient (m+1))))) =
      (backChart m x : Ambient (m+1)) := (packMid_invOn hp).2 hW
  have onRim : (backChart m x : Ambient (m+1)) ∈ rim (refPole m : Ambient (m+1)) := by
    refine ⟨norm_backChart x,?_⟩
    rw [inner_backChart,hx]
    norm_num
  have h₁ : sigma (refPole m : Ambient (m+1)) (fold (refPole m : Ambient (m+1))
      (packMid (refPole m : Ambient (m+1)) (backChart m x : Ambient (m+1)))) ∈
      halfBall (refPole m : Ambient (m+1)) := (sigma_fold_bijOn_mid hp).mapsTo hv
  exact ⟨hv.1,(fold_mem_rim_iff hp h₁).mp (by rw [unf]; exact onRim)⟩

/-! ### Both rims at once -/

/-- One placement of the reference attachment with calibrated smooth rim
coordinates at both cuts.

There are a homeomorphism `Φ` of the reference attachment onto the closed
unit ball, rim data `Dn` at the near face and `Df` at the far face whose
charts are the labels of those faces, a chart `e = sigma ∘ fold` of the
ambient space, smooth with smooth inverse, and an open set `Nf` in the
source of the calibrated chart of `Df`, such that:

* both ends are placed by `refEndPack`;
* every point of the near rim is in the source of the calibrated chart of
  `Dn`, and every point of the far rim is in `Nf`;
* at each `q` of the source of the calibrated chart of `Dn`, the placed
  point is in the source of the physical chart, the physical chart is
  smooth there with smooth inverse at its value, and the calibrated chart
  value placed by `place` is the physical chart at the placed point;
* at each `q` of `Nf` the same holds with `e` followed by the physical
  chart;
* for arbitrary holes strictly inside the ends, the punctured attachment,
  the labeled hole boundaries and the annular pieces are placed onto the
  ball without the interiors of the placed holes, the frontiers of the
  placed holes and the placed ends without the interiors of their holes. -/
theorem exists_calibrated_reference_placement (m : ℕ) [NeZero m] :
    ∃ (Φ : Attachment (refMiddle m) (refEnd m) ≃ₜ RoundBall.Source (m+1))
      (Dn : LocalRim.RimData (refMiddle m) (refEnd m) false)
      (Df : LocalRim.RimData (refMiddle m) (refEnd m) true)
      (e : OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1)))
      (Nf : Set (Attachment (refMiddle m) (refEnd m))),
      (∀ x, Dn.F x = refMiddleChart m false x) ∧ (∀ x, Dn.H x = refEndChart m false x) ∧
      (∀ x, Df.F x = refMiddleChart m true x) ∧ (∀ x, Df.H x = refEndChart m true x) ∧
      (∀ i, ∀ v ∈ closedBall (0:Ambient (m+1)) 1,
        (Φ (Attachment.tip (refMiddle m) (refEnd m) i v)).val = refEndPack m i v) ∧
      (∀ v, e v = sigma (refPole m : Ambient (m+1)) (fold (refPole m : Ambient (m+1)) v)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      IsOpen Nf ∧ Nf ⊆ Df.calibratedChart.source ∧
      (∀ x : RoundBall.Source m, ‖x.val‖ = 1 →
        Attachment.middle (refMiddle m) (refEnd m) (refMiddle m false x).val ∈
          Dn.calibratedChart.source) ∧
      (∀ x : RoundBall.Source m, ‖x.val‖ = 1 →
        Attachment.middle (refMiddle m) (refEnd m) (refMiddle m true x).val ∈ Nf) ∧
      (∀ q ∈ Dn.calibratedChart.source,
        (Φ q).val ∈ (physicalChart (norm_refPole (m:=m))).source ∧
        ContDiffAt ℝ ∞ (physicalChart (norm_refPole (m:=m))) (Φ q).val ∧
        ContDiffAt ℝ ∞ (physicalChart (norm_refPole (m:=m))).symm
          (physicalChart norm_refPole (Φ q).val) ∧
        place (refPole m : Ambient (m+1)) (dirEmbed m (Dn.calibratedChart q).1.val)
            (Dn.calibratedChart q).2 = physicalChart norm_refPole (Φ q).val) ∧
      (∀ q ∈ Nf,
        (Φ q).val ∈ (e.trans (physicalChart (norm_refPole (m:=m)))).source ∧
        ContDiffAt ℝ ∞ (e.trans (physicalChart (norm_refPole (m:=m)))) (Φ q).val ∧
        ContDiffAt ℝ ∞ (e.trans (physicalChart (norm_refPole (m:=m)))).symm
          ((e.trans (physicalChart norm_refPole)) (Φ q).val) ∧
        place (refPole m : Ambient (m+1)) (dirEmbed m (Df.calibratedChart q).1.val)
            (Df.calibratedChart q).2 = (e.trans (physicalChart norm_refPole)) (Φ q).val) ∧
      ∀ (Y : Bool → SmoothDiskEmbedding (m+1))
        (inside : ∀ i, (Y i).image ⊆ Metric.ball (0:Ambient (m+1)) 1),
        (fun q => (Φ q).val) '' Attachment.punctured (refMiddle m) (refEnd m) Y =
          closedBall (0:Ambient (m+1)) 1 \
            (interior (placedHole false (Y false) (inside false)).image ∪
              interior (placedHole true (Y true) (inside true)).image) ∧
        ∀ i, (fun q => (Φ q).val) '' Attachment.holeBoundary (refMiddle m) (refEnd m) i (Y i) =
            frontier (placedHole i (Y i) (inside i)).image ∧
          (fun q => (Φ q).val) '' Attachment.annulus (refMiddle m) (refEnd m) i (Y i) =
            refEndPack m i '' closedBall (0:Ambient (m+1)) 1 \
              interior (placedHole i (Y i) (inside i)).image := by
  obtain ⟨K⟩ := nonempty_nearCorrection (m:=m)
  have hp := norm_refPole (m:=m)
  obtain ⟨Dn,-,nF,nH,nRim,nearId⟩ := exists_calibrated_near_reference K
  obtain ⟨Df,-,fF,fH,fInside⟩ := exists_far_rimData K
  obtain ⟨e,inFace,eq,-,sm,si⟩ := far_face_chart hp
  have contPoint : Continuous fun q : Attachment (refMiddle m) (refEnd m) => K.point q :=
    continuous_subtype_val.comp K.ballHomeomorph.continuous
  let Nf : Set (Attachment (refMiddle m) (refEnd m)) :=
    Df.calibratedChart.source ∩ (fun q => K.point q) ⁻¹' (e.trans (physicalChart hp)).source
  have rimSource : rim1 (refPole m : Ambient (m+1)) ⊆ (e.trans (physicalChart hp)).source := by
    intro v hv
    refine ⟨inFace ⟨hv.1,hv.2.2⟩,?_⟩
    change e v ∈ (physicalChart hp).source
    rw [eq]
    exact (BridgeSlitRim.physicalChart_rim hp hv.2).1
  refine ⟨K.ballHomeomorph,Dn,Df,e,Nf,nF,nH,fF,fH,fun i v hv => K.point_tip i hv,eq,sm,si,
    Df.calibratedChart.open_source.inter ((e.trans (physicalChart hp)).open_source.preimage
      contPoint),inter_subset_left,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact nRim x (by linarith [Dn.ε_pos])
  · intro x hx
    have src : Attachment.middle (refMiddle m) (refEnd m) (refMiddle m true x).val ∈
        Df.calibratedChart.source := by
      rw [LocalRim.RimData.calibratedChart_source]
      exact Df.face_mem_source x (by linarith [Df.ε_pos])
    refine ⟨src,rimSource ?_⟩
    change K.point (Attachment.middle (refMiddle m) (refEnd m) (refMiddle m true x).val) ∈
      rim1 (refPole m : Ambient (m+1))
    have hv : (refMiddle m true x).val ∈ closedBall (0:Ambient (m+1)) 1 :=
      mem_closedBall_zero_iff.mpr (norm_backChart x.val).le
    rw [point_eq_refHomeomorph_far K Df (fun y _ => fF y) fInside _ src,
      refHomeomorph_middle (m:=m) hv]
    exact packMid_backChart_mem_rim1 hx
  · exact nearId
  · intro q hq
    have mem : K.point q ∈ (e.trans (physicalChart hp)).source := hq.2
    have he : e (K.point q) ∈ (physicalChart hp).source := mem.2
    have s1 : ContDiffAt ℝ ∞ e (K.point q) := sm.contDiffAt (e.open_source.mem_nhds mem.1)
    have s2 := BridgeSlitRim.smooth_physicalChart hp he
    have tgt := (physicalChart hp).map_source he
    have s3 := BridgeSlitRim.smooth_physicalChart_symm hp tgt
    have back : (physicalChart hp).symm (physicalChart hp (e (K.point q))) = e (K.point q) :=
      (physicalChart hp).left_inv he
    have s4 : ContDiffAt ℝ ∞ e.symm ((physicalChart hp).symm (physicalChart hp (e (K.point q)))) := by
      rw [back]
      exact si.contDiffAt (e.open_target.mem_nhds (e.map_source mem.1))
    refine ⟨mem,?_,?_,?_⟩
    · exact ContDiffAt.comp (g:=physicalChart hp) (f:=e) (K.point q) s2 s1
    · exact ContDiffAt.comp (g:=e.symm) (f:=(physicalChart hp).symm)
        (physicalChart hp (e (K.point q))) s4 s3
    · change _ = physicalChart hp (e (K.point q))
      rw [eq]
      exact calibrated_far_corrected K Df (fun y _ => fF y) (fun y _ => fH y) fInside q hq.1
  · intro Y inside
    exact ⟨K.point_image_punctured Y inside,fun i =>
      ⟨K.point_image_holeBoundary Y inside i,K.point_image_annulus Y inside i⟩⟩

end CalibratedBoth
end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedBoth.contDiffWithinAt_placement_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedBoth.exists_far_rimData,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedBoth.point_eq_refHomeomorph_far,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedBoth.calibrated_far_corrected,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedBoth.packMid_backChart_mem_rim1,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedBoth.exists_calibrated_reference_placement] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"

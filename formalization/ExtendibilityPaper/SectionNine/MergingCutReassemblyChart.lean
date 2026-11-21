import ExtendibilityPaper.SectionNine.MergingCutReassembly
import ExtendibilityPaper.Geometry.TameGrowthImageBall

/-!
# The collar as a smooth chart: ordinary boundary and product corners

The whole-disk collar of a cut is a smooth chart of the ambient space on an
open set containing the entire closed collar.

* `CutCollar.exists_localInverse`: at every point of the open strip the
  collar map is a local diffeomorphism with `C∞` inverse. The differential
  is injective between spaces of the same dimension.
* `CutCollar.exists_product_chart`: an open set `W` of the strip, containing
  `closedBall × (-η,η)`, with open image, on which
  - the tube is exactly `closedBall × (-η,η)`: its boundary is the lateral
    sphere, an ordinary smooth boundary;
  - the middle is `closedBall × (-η,0]` and the end is `closedBall × [0,η)`:
    each has one corner, the product of the sphere with the cut height.
* `CutCollar.rounded_middle_chart`: below the defect height a rounded middle
  is the same product as the tube. A pushed face is therefore a regular
  slice: it meets the boundary of the rounded piece in the lateral sphere,
  along which the boundary is the product of the sphere with the collar
  interval.

The open set consists of the collar points over the cap without its rim. The
corresponding statement for a rounded end in the direction "in the rounded
end implies in the closed ball" is not proved here, because the rounded end
contains material outside the tube; the direction used for the pushed face
is `CutCollar.end_deep`.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN

/-- The cap without its rim. -/
def strictCap (j : Bool) : Set (Boundary d) := {q | q ∈ cap i j ∧ q ∉ rim i j}

omit [NeZero d] in
theorem isOpen_strictCap (j : Bool) : IsOpen (strictCap (d := d) i j) := by
  cases j
  · have eq : strictCap (d := d) i false = {q : Boundary d | q.val i < -(1:ℝ)/2} := by
      ext q
      constructor
      · rintro ⟨h,ne⟩
        have h' : q.val i ≤ -(1:ℝ)/2 := h
        have ne' : q.val i ≠ -(1:ℝ)/2 := ne
        exact lt_of_le_of_ne h' ne'
      · intro h
        have h' : q.val i < -(1:ℝ)/2 := h
        refine ⟨(show q.val i ≤ -(1:ℝ)/2 from h'.le),fun e => ?_⟩
        have e' : q.val i = -(1:ℝ)/2 := e
        linarith
    rw [eq]
    exact isOpen_lt (continuous_boundary_coordinate i) continuous_const
  · have eq : strictCap (d := d) i true = {q : Boundary d | (1:ℝ)/2 < q.val i} := by
      ext q
      constructor
      · rintro ⟨h,ne⟩
        have h' : (1:ℝ)/2 ≤ q.val i := h
        have ne' : q.val i ≠ (1:ℝ)/2 := ne
        exact lt_of_le_of_ne h' (fun e => ne' e.symm)
      · intro h
        have h' : (1:ℝ)/2 < q.val i := h
        refine ⟨(show (1:ℝ)/2 ≤ q.val i from h'.le),fun e => ?_⟩
        have e' : q.val i = (1:ℝ)/2 := e
        linarith
    rw [eq]
    exact isOpen_lt continuous_const (continuous_boundary_coordinate i)

/-- The normal tube over the cap without its rim is open. -/
theorem isOpen_strictCap_tube (j : Bool) : IsOpen (ray '' (strictCap i j ×ˢ Ioo (-s) s)) := by
  let e := F.toImmersedRegion.normalTubeHomeomorph outN outTube hs
  let P := {p : Boundary d × ℝ // p ∈ (univ : Set (Boundary d)) ×ˢ Ioo (-s) s}
  let f : P → Ambient d := Subtype.val ∘ e
  have fo : IsOpenMap f := isOpen_thickening.isOpenEmbedding_subtypeVal.isOpenMap.comp e.isOpenMap
  have op : IsOpen (Subtype.val ⁻¹' (strictCap i j ×ˢ (univ : Set ℝ)) : Set P) :=
    ((isOpen_strictCap i j).prod isOpen_univ).preimage continuous_subtype_val
  have eq : ray '' (strictCap i j ×ˢ Ioo (-s) s) =
      f '' (Subtype.val ⁻¹' (strictCap i j ×ˢ (univ : Set ℝ))) := by
    ext x
    constructor
    · rintro ⟨⟨q,n⟩,⟨hq,hn⟩,rfl⟩
      exact ⟨⟨(q,n),trivial,hn⟩,⟨hq,trivial⟩,rfl⟩
    · rintro ⟨⟨⟨q,n⟩,hp⟩,hmem,rfl⟩
      exact ⟨(q,n),⟨hmem.1,hp.2⟩,rfl⟩
  rw [eq]
  exact fo _ op

section Collar
variable {b c η R : ℝ} {j : Bool} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
  (C : CutCollar F i ν hs tube j b c η R Φ)
include C

/-- **The collar map is a local diffeomorphism of the open strip.** -/
theorem CutCollar.exists_localInverse {p : normalHyperplane (capAxis i j) × ℝ}
    (hp : p.2 ∈ Ioo (-η) η) :
    ∃ e : OpenPartialHomeomorph (normalHyperplane (capAxis i j) × ℝ) (Ambient d),
      p ∈ e.source ∧ (e : normalHyperplane (capAxis i j) × ℝ → Ambient d) = Φ ∧
      ContDiffAt ℝ ∞ e.symm (Φ p) := by
  have hC : ContDiffAt ℝ ∞ Φ p :=
    C.smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial,hp⟩)
  let L : (normalHyperplane (capAxis i j) × ℝ) ≃L[ℝ] Ambient d :=
    ((fderiv ℝ Φ p).toLinearMap.linearEquivOfInjective (C.immersion p.1 p.2 hp)
      (normalFrame (capAxis i j) (capAxis_norm i j)).toLinearEquiv.finrank_eq).toContinuousLinearEquiv
  have hD : HasFDerivAt Φ L.toContinuousLinearMap p :=
    (hC.differentiableAt (by simp)).hasFDerivAt
  exact ⟨hC.toOpenPartialHomeomorph _ hD (by simp),
    hC.mem_toOpenPartialHomeomorph_source hD (by simp),rfl,hC.to_localInverse hD (by simp)⟩

/-- **The product chart.** On an open set of the strip containing the whole
closed collar, with open image, the collar map is a local diffeomorphism in
which the tube is the closed ball at every height, the middle is its
nonpositive part and the end its nonnegative part. -/
theorem CutCollar.exists_product_chart (H : TubeData F i ν s b c) (hη : η ≤ b/32) :
    ∃ W : Set (normalHyperplane (capAxis i j) × ℝ), IsOpen W ∧ W ⊆ univ ×ˢ Ioo (-η) η ∧
      closedBall 0 R ×ˢ Ioo (-η) η ⊆ W ∧ IsOpen (Φ '' W) ∧
      (∀ p ∈ W, ∃ e : OpenPartialHomeomorph (normalHyperplane (capAxis i j) × ℝ) (Ambient d),
        p ∈ e.source ∧ (e : normalHyperplane (capAxis i j) × ℝ → Ambient d) = Φ ∧
        ContDiffAt ℝ ∞ e.symm (Φ p)) ∧
      (∀ p ∈ W, (Φ p ∈ roundedTubeBody F i ν hs tube b c ↔ p.1 ∈ closedBall 0 R)) ∧
      (∀ p ∈ W, (Φ p ∈ roundedTubeBody F i ν hs tube b c ∩ centralCutRegion F i ν hs tube b ↔
        p.1 ∈ closedBall 0 R ∧ p.2 ≤ 0)) ∧
      (∀ p ∈ W, (Φ p ∈ roundedTubeBody F i ν hs tube b c ∩ raisedEndCaps F i ν hs tube b ↔
        p.1 ∈ closedBall 0 R ∧ 0 ≤ p.2)) := by
  have hb := H.hb
  have hbs := H.hbs
  have hN : IsOpen (ray '' (strictCap i j ×ˢ Ioo (-s) s)) := isOpen_strictCap_tube F i ν hs tube j
  let W : Set (normalHyperplane (capAxis i j) × ℝ) :=
    (univ ×ˢ Ioo (-η) η) ∩ Φ ⁻¹' (ray '' (strictCap i j ×ˢ Ioo (-s) s))
  have hW : IsOpen W :=
    C.smooth.continuousOn.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) hN
  have sub : W ⊆ univ ×ˢ Ioo (-η) η := inter_subset_left
  have tubeIff : ∀ p ∈ W, (Φ p ∈ roundedTubeBody F i ν hs tube b c ↔ p.1 ∈ closedBall 0 R) := by
    rintro ⟨v,t⟩ ⟨⟨-,ht⟩,⟨q,n⟩,⟨hq,hn⟩,eq⟩
    have height := C.ray_height F i ν hs tube ht (abs_lt.mpr hn) eq
    refine C.mem_tube_iff F i ν hs tube ht ⟨q,hq.1,?_⟩
    rw [← height]
    exact eq
  have local_ : ∀ p ∈ W, ∃ e : OpenPartialHomeomorph (normalHyperplane (capAxis i j) × ℝ)
      (Ambient d), p ∈ e.source ∧ (e : normalHyperplane (capAxis i j) × ℝ → Ambient d) = Φ ∧
      ContDiffAt ℝ ∞ e.symm (Φ p) := fun p hp => C.exists_localInverse F i ν hs tube (sub hp).2
  refine ⟨W,hW,sub,?_,?_,local_,tubeIff,?_,?_⟩
  · rintro ⟨v,t⟩ ⟨hv,ht⟩
    obtain ⟨q,hq,eq,hT⟩ := C.over_cap F i ν hs tube hv ht
    have strip : |t| ≤ b/32 := (abs_lt.mpr ht).le.trans hη
    obtain ⟨lo,hi⟩ := abs_le.mp strip
    refine ⟨⟨trivial,ht⟩,(q,7*b/16 + t),⟨⟨hq,fun onRim => ?_⟩,⟨by linarith,by linarith⟩⟩,eq⟩
    rw [← eq] at hT
    have big := (cut_slice_point F i ν hs tube H j hq strip).mp hT
    have close : infDist (F.outerBoundaryMap ν hs tube (7*b/16 + t) q)
        (F.boundaryMap '' rim i j) ≤ 7*b/16 + t :=
      (infDist_le_dist_of_mem (mem_image_of_mem F.boundaryMap onRim)).trans_eq
        ((F.toImmersedRegion.normalTube_dist outN q (7*b/16 + t)).trans
          (abs_of_pos (by linarith)))
    have sq := mul_self_le_mul_self infDist_nonneg close
    have h1 := mul_nonneg (by linarith : (0:ℝ) ≤ b/32 - t) (by linarith : (0:ℝ) ≤ b/32 + t)
    have h2 := mul_nonneg hb.le (by linarith : (0:ℝ) ≤ b/32 + t)
    nlinarith [mul_pos hb hb]
  · exact isOpen_image_of_isLocalHomeomorphOn hW (fun p hp => by
      obtain ⟨e,he,heq,-⟩ := local_ p hp
      exact ⟨e,he,heq.symm⟩)
  · rintro ⟨v,t⟩ hp
    have ht : t ∈ Ioo (-η) η := (sub hp).2
    constructor
    · intro h
      have hv := (tubeIff _ hp).mp h.1
      exact ⟨hv,(C.middle v hv t ht).mp h⟩
    · rintro ⟨hv,h⟩
      exact (C.middle v hv t ht).mpr h
  · rintro ⟨v,t⟩ hp
    have ht : t ∈ Ioo (-η) η := (sub hp).2
    constructor
    · intro h
      have hv := (tubeIff _ hp).mp h.1
      exact ⟨hv,(C.ends v hv t ht).mp h⟩
    · rintro ⟨hv,h⟩
      exact (C.ends v hv t ht).mpr h

/-- **A pushed face is a regular slice.** Below the defect height, at a
chart point where the tube is the closed ball, a rounded middle is the same
closed ball: there its boundary is the lateral sphere, in product with the
collar parameter. -/
theorem CutCollar.rounded_middle_chart (H : TubeData F i ν s b c) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ b/16) {Dm : Set (Ambient d)}
    (sub : Dm ⊆ roundedTubeBody F i ν hs tube b c ∩ centralCutRegion F i ν hs tube b)
    (lost : MiddleDefect F i ν hs tube b c ε Dm)
    {v : normalHyperplane (capAxis i j)} {t : ℝ} (ht : t ∈ Ioo (-η) η) (deep : t ≤ -ε)
    (hT : Φ (v,t) ∈ roundedTubeBody F i ν hs tube b c ↔ v ∈ closedBall 0 R) :
    Φ (v,t) ∈ Dm ↔ v ∈ closedBall 0 R :=
  ⟨fun h => hT.mp (sub h).1,fun hv => C.middle_deep F i ν hs tube H hε0 hε lost hv ht deep⟩

end Collar

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.isOpen_strictCap,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.isOpen_strictCap_tube,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.exists_localInverse,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.exists_product_chart,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.rounded_middle_chart] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

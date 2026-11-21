import ExtendibilityPaper.SectionNine.BridgeDiskTubeCoordinateGlue
import ExtendibilityPaper.Geometry.SmoothChartSupportedMotion

/-! The cap-and-glue criterion with the middle piece filling its side.

The source is covered by a closed middle piece `T` and two closed end
pieces `A false`, `A true`, each with its own chart into a normed space
`X`. The middle is the piece which fills one side of each contact face.
This is the case for a rounded middle disk of a tube cut across its
interior: its boundary runs tangentially into the wall of the tube, and the
contact face is the part of that boundary inside the source. The end
pieces are then cusped along the rim and nothing is assumed about them
there.

At contact face `i` the chart `b` of the middle is read in a chart `χ i` of
`X`, defined only near the face, in which the face lies in the closed unit
disk of the zero hyperplane and the middle is the nonpositive side. For a
middle disk parametrized by the round ball, `χ i` is the polar collar of the
ball over a cap. The end chart `a i` is related to `b` near the face only
through a transition `C i` in these coordinates, which fixes the hyperplane
and has positive normal derivative. So the charts agree on the face as maps
and their collar germs are not compared.

Then the source has one injective immersion into `X` which is the end chart
on each whole closed end and whose image is exactly the union of the three
chart images. On the middle it is the middle chart, changed only over the
two flat neighborhoods `χ i '' N i`. The collar germ extension of each
transition is carried to `X` through `χ i` and is absorbed by the middle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube
open ExtendibilityPaper.Geometry
variable {m : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m

/-- The correction of a chart across a face, carried to the target of a
flattening chart `χ`. The body `B` is the nonpositive side in the chart and
contains the nonpositive part of the neighborhood `N` of the closed disk.
The correction `G` is a diffeomorphism of the whole target space. It maps
`B` onto itself, is the identity off `χ '' N`, maps `χ '' N` to itself, and
near the closed disk it is the transition `C` read through `χ`. -/
theorem exists_chart_correction (χ : OpenPartialHomeomorph P X)
    (sχ : ContDiffOn ℝ ∞ χ χ.source) (sχi : ContDiffOn ℝ ∞ χ.symm χ.target)
    {U N : Set P} (hU : IsOpen U) (hN : IsOpen N)
    (hFU : ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U)
    (hFN : ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ N) (hNs : N ⊆ χ.source)
    {C : P → P} (hC : ContDiffOn ℝ ∞ C U)
    (hfix : ∀ x : E, ((0:ℝ),x) ∈ U → C (0,x) = (0,x))
    (hpos : ∀ x ∈ closedBall (0:E) 1, 0 < (fderiv ℝ C (0,x) (1,0)).1)
    {B : Set X} (side : ∀ p ∈ χ.source, χ p ∈ B → p.1 ≤ 0)
    (full : ∀ p ∈ N, p.1 ≤ 0 → χ p ∈ B) :
    ∃ G : X ≃ₘ[ℝ] X, G '' B = B ∧ (∀ y ∉ χ '' N, G y = y) ∧ (∀ y ∈ χ '' N, G y ∈ χ '' N) ∧
      ∃ W : Set P, IsOpen W ∧ ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ W ∧ W ⊆ N ∧ W ⊆ U ∧
        ∀ p ∈ W, G (χ p) = χ (C p) := by
  have compactFace : IsCompact (({0} : Set ℝ) ×ˢ closedBall (0:E) 1) :=
    isCompact_singleton.prod (isCompact_closedBall _ _)
  obtain ⟨L,cL,hFL,hLN⟩ := exists_compact_between compactFace hN hFN
  obtain ⟨D,⟨W,hW,hFW,hWsub,eq⟩,_,out,_,_,inv⟩ :=
    exists_face_correction hU isOpen_interior hFU hFL hC hfix hpos
  have fixL (p : P) (hp : p ∉ L) : D p = p := out p fun h => hp (interior_subset h)
  have hLs : L ⊆ χ.source := hLN.trans hNs
  let G := SmoothChartSupportedMotion.ambientDiffeomorph χ D cL hLs fixL sχ sχi
  have onChart {q : P} (hq : q ∈ χ.source) : G (χ q) = χ (D q) :=
    SmoothChartSupportedMotion.ambientDiffeomorph_apply χ D cL hLs fixL sχ sχi hq
  have fixed (y : X) (hy : y ∉ χ '' L) : G y = y :=
    SmoothChartSupportedMotion.ambientDiffeomorph_fixed χ D cL hLs fixL sχ sχi hy
  have offN (y : X) (hy : y ∉ χ '' N) : G y = y := fixed y fun h => hy (image_mono hLN h)
  let S : Set P := {p | p ∈ χ.source ∧ χ p ∈ B}
  have invS : D '' S = S := inv S (fun p hp => side p hp.1 hp.2)
    (fun p hp neg => ⟨hNs (hLN (interior_subset hp)),full p (hLN (interior_subset hp)) neg⟩)
  have offTarget (y : X) (hy : y ∉ χ.target) : G y = y :=
    fixed y fun ⟨p,hp,e⟩ => hy (e ▸ χ.map_source (hLs hp))
  refine ⟨G,?_,offN,?_,W,hW,hFW,fun p hp => hLN (interior_subset (hWsub hp).2),
    fun p hp => (hWsub hp).1,fun p hp => ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      by_cases inT : y ∈ χ.target
      · have hq : χ.symm y ∈ χ.source := χ.map_target inT
        have back : χ (χ.symm y) = y := χ.right_inv inT
        have mem : D (χ.symm y) ∈ S := by
          rw [←invS]
          exact ⟨_,⟨hq,by rw [back]; exact hy⟩,rfl⟩
        rw [←back,onChart hq]
        exact mem.2
      · rw [offTarget y inT]
        exact hy
    · intro y hy
      by_cases inT : y ∈ χ.target
      · have hq : χ.symm y ∈ χ.source := χ.map_target inT
        have back : χ (χ.symm y) = y := χ.right_inv inT
        have mem : χ.symm y ∈ D '' S := by
          rw [invS]
          exact ⟨hq,by rw [back]; exact hy⟩
        obtain ⟨p,hp,e⟩ := mem
        exact ⟨χ p,hp.2,by rw [onChart hp.1,e,back]⟩
      · exact ⟨y,hy,offTarget y inT⟩
  · intro y hy
    by_contra h
    have same := offN (G y) h
    exact h (by rw [G.injective same]; exact hy)
  · have src : p ∈ χ.source := hLs (interior_subset (hWsub hp).2)
    rw [onChart src,eq hp]

/-- The cap-and-glue criterion with the middle piece filling its side of
both contact faces. The middle chart `b` is flat at face `i` in the chart
`χ i`, where the middle is the nonpositive side and fills the nonpositive
part of `N i`. Each end chart `a i` is related to `b` near its face by a
transition which fixes the hyperplane and has positive normal derivative.
An end point off the middle is not sent into the image of the middle. Then
one injective immersion of the source is the end chart on each closed end,
is the middle chart off the two flat neighborhoods, and has the union of
the three chart images as its image. -/
theorem glue_face_matched_middle {T : Set M} {A : Bool → Set M} (closedT : IsClosed T)
    (closedA : ∀ i, IsClosed (A i)) (cover : ∀ x, x ∈ T ∨ ∃ i, x ∈ A i)
    (apart : Disjoint (A false) (A true)) {b : M → X} {a : Bool → M → X}
    (sb : ∀ x ∈ T, ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,X) ∞ b x)
    (sa : ∀ i, ∀ x ∈ A i, ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,X) ∞ (a i) x)
    (rb : ∀ x ∈ T, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,X) b x))
    (ra : ∀ i, ∀ x ∈ A i, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,X) (a i) x))
    (ib : InjOn b T) (ia : ∀ i, InjOn (a i) (A i))
    (χ : Bool → OpenPartialHomeomorph P X)
    (sχ : ∀ i, ContDiffOn ℝ ∞ (χ i) (χ i).source)
    (sχi : ∀ i, ContDiffOn ℝ ∞ (χ i).symm (χ i).target)
    {N : Bool → Set P} (hN : ∀ i, IsOpen (N i))
    (hFN : ∀ i, ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ N i) (hNs : ∀ i, N i ⊆ (χ i).source)
    (sepN : Disjoint (χ false '' N false) (χ true '' N true))
    (cut : ∀ i, ∀ x ∈ A i ∩ T, ∃ p ∈ ({0} : Set ℝ) ×ˢ closedBall (0:E) 1, b x = χ i p)
    (midSide : ∀ i, ∀ p ∈ (χ i).source, χ i p ∈ b '' T → p.1 ≤ 0)
    (full : ∀ i, ∀ p ∈ N i, p.1 ≤ 0 → χ i p ∈ b '' T)
    {U : Bool → Set P} (hU : ∀ i, IsOpen (U i))
    (hFU : ∀ i, ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U i)
    {C : Bool → P → P} (hC : ∀ i, ContDiffOn ℝ ∞ (C i) (U i))
    (hfix : ∀ i, ∀ x : E, ((0:ℝ),x) ∈ U i → C i (0,x) = (0,x))
    (hpos : ∀ i, ∀ x ∈ closedBall (0:E) 1, 0 < (fderiv ℝ (C i) (0,x) (1,0)).1)
    (transition : ∀ i, ∀ x ∈ A i ∩ T, ∀ᶠ y in 𝓝 x, a i y = χ i (C i ((χ i).symm (b y))))
    (endOff : ∀ i, ∀ x ∈ A i, x ∉ T → a i x ∉ b '' T)
    (sepA : Disjoint (a false '' A false) (a true '' A true)) :
    ∃ j : M → X, ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,X) ∞ j ∧ Injective j ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,X) j x)) ∧
      (∀ i, ∀ x ∈ A i, j x = a i x) ∧
      (∀ x ∈ T, (∀ i, b x ∉ χ i '' N i) → j x = b x) ∧
      range j = a false '' A false ∪ b '' T ∪ a true '' A true := by
  choose G inv fixed stay W hW hFW hWN _ eqG using fun i =>
    exists_chart_correction (χ i) (sχ i) (sχi i) (hU i) (hN i) (hFU i) (hFN i) (hNs i) (hC i)
      (hfix i) (hpos i) (B := b '' T) (midSide i) (full i)
  let GG : X ≃ₘ[ℝ] X := (G true).trans (G false)
  have GGapply (y : X) : GG y = G false (G true y) := rfl
  let b' : M → X := fun x => GG (b x)
  have fixOther (i : Bool) (z : X) (hz : z ∈ χ i '' N i) : G (!i) z = z := by
    apply fixed
    intro h
    cases i
    · exact disjoint_left.mp sepN hz h
    · exact disjoint_left.mp sepN h hz
  have nearFace (i : Bool) (z : X) (hz : z ∈ χ i '' N i) : GG z = G i z := by
    rw [GGapply]
    cases i
    · have h : G true z = z := fixOther false z hz
      rw [h]
    · exact fixOther true _ (stay true z hz)
  have image : b' '' T = b '' T := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      change GG (b x) ∈ b '' T
      rw [GGapply]
      have first : G true (b x) ∈ b '' T := by
        rw [←inv true]
        exact ⟨_,mem_image_of_mem b hx,rfl⟩
      rw [←inv false]
      exact ⟨_,first,rfl⟩
    · intro y hy
      rw [←inv false] at hy
      obtain ⟨z,hz,rfl⟩ := hy
      rw [←inv true] at hz
      obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hz
      exact ⟨x,hx,rfl⟩
  have sb' (x : M) (hx : x ∈ T) : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,X) ∞ b' x :=
    GG.contMDiff.contMDiffAt.comp x (sb x hx)
  have rb' (x : M) (hx : x ∈ T) : Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,X) b' x) :=
    regular_diffeo_comp GG (sb x hx) (rb x hx)
  have ib' : InjOn b' T := fun x hx y hy eq => ib hx hy (GG.injective eq)
  have matched (i : Bool) (x : M) (hx : x ∈ A i ∩ T) : ∀ᶠ y in 𝓝 x, a i y = b' y := by
    obtain ⟨p,hp,bx⟩ := cut i x hx
    have src : p ∈ (χ i).source := hNs i (hFN i hp)
    have tgt : b x ∈ (χ i).target := bx ▸ (χ i).map_source src
    have back : (χ i).symm (b x) = p := by rw [bx]; exact (χ i).left_inv src
    have cont : ContinuousAt (fun y => (χ i).symm (b y)) x :=
      ((χ i).continuousAt_symm tgt).comp (sb x hx.2).continuousAt
    have inW : ∀ᶠ y in 𝓝 x, (χ i).symm (b y) ∈ W i :=
      cont.preimage_mem_nhds ((hW i).mem_nhds (back ▸ hFW i hp))
    have inT : ∀ᶠ y in 𝓝 x, b y ∈ (χ i).target :=
      (sb x hx.2).continuousAt.preimage_mem_nhds ((χ i).open_target.mem_nhds tgt)
    filter_upwards [inW,inT,transition i x hx] with y hy ty eq
    have chart : χ i ((χ i).symm (b y)) = b y := (χ i).right_inv ty
    have mem : b y ∈ χ i '' N i := ⟨_,hWN i hy,chart⟩
    change a i y = GG (b y)
    rw [nearFace i _ mem,eq,←eqG i _ hy,chart]
  have sepT (i : Bool) (x : M) (hx : x ∈ A i) (y : M) (hy : y ∈ T) (eq : a i x = b' y) :
      x ∈ T := by
    by_contra out
    apply endOff i x hx out
    rw [eq,←image]
    exact mem_image_of_mem b' hy
  have sepA' (x : M) (hx : x ∈ A false) (y : M) (hy : y ∈ A true) :
      a false x ≠ a true y := fun eq =>
    disjoint_left.mp sepA (mem_image_of_mem _ hx) (eq ▸ mem_image_of_mem _ hy)
  obtain ⟨j,sj,inj,reg,onT,onA,rng⟩ := glue_matched_charts closedT closedA cover apart sb' sa
    rb' ra matched ib' ia sepT sepA'
  refine ⟨j,sj,inj,reg,onA,fun x hx off => ?_,?_⟩
  · rw [onT x hx]
    change GG (b x) = b x
    rw [GGapply,fixed true _ (off true),fixed false _ (off false)]
  · rw [rng,image]

end ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.exists_chart_correction,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.glue_face_matched_middle] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.glue_face_matched_middle

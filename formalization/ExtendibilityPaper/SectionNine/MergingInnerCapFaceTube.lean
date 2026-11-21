import ExtendibilityPaper.SectionNine.MergingSmoothMaxContact
import ExtendibilityPaper.SectionNine.MergingInnerCapFaceMargin
import ExtendibilityPaper.SectionNine.MergingRoundedTubeBody

/-!
# The inner cap disk against the actual rounded tube

The trench parameter is `b`, the tube is `roundedTubeBody F i ν hs tube b c`, and the
inner cap disk is `faceBody F i j (b/2) ρ`. The tube heights are those of the tube
modules: the top face is at outward height `b/2`.

* **Material.** `faceBody ⊆ roundedTubeBody ∪ E`: the whole inner disk, including the
  `ρ`-overshoot of its rounded side, is covered by the actual tube except inside the
  erased region. Outside the `a`-neighbourhood of the band, in particular on the
  closure of `B`, the inner disk is exactly `infDist · cap ≤ b/2` and lies in the tube.
* **Plateau at the wall.** On the cap side, wherever `|seamTop| < b/32` and
  `seamWall < b/32`, the inner disk is exactly `seamTop ≤ 0`. The wall is `seamWall = 0`
  and every smooth-min or smooth-max strip of width `c·b`, `c ≤ 1/32`, is inside.
* **Attaching disk.** The cap-side part of the top face of the tube,
  `attachingDisk`, lies in the tube, on its frontier, and on the level `b/2` of the
  defining function of the inner disk. Its base in the cap is exactly the
  closed superlevel of squared rim distance at `(5/16+c)·b²` on the raised face.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- A tube point closer to the cap than to the rest of the sphere has its foot in the cap. -/
theorem exists_cap_foot (u : Bool) (ν : F.toImmersedRegion.UnitNormal) {s : ℝ}
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
    {x : Ambient d} (hx : x ∈ thickening s (range F.boundaryMap))
    (hlt : infDist x (capImage F i u) < infDist x (coCapImage F i u)) :
    ∃ q ∈ cap i u, ∃ n : ℝ, |n| < s ∧
      WorkingCollar.normalTube F.toImmersedRegion ν (q, n) = x ∧
      F.signedNormalHeight ν tube x = n := by
  let p := F.toImmersedRegion.normalTubeCoordinates ν tube ⟨x, hx⟩
  have hpx : WorkingCollar.normalTube F.toImmersedRegion ν p.val = x :=
    F.toImmersedRegion.normalTubeCoordinates_right ν tube ⟨x, hx⟩
  have hdist : dist x (F.boundaryMap p.val.1) = |p.val.2| := by
    have h := F.toImmersedRegion.normalTube_dist ν p.val.1 p.val.2
    rwa [hpx] at h
  have hM : infDist x (range F.boundaryMap) = |p.val.2| := by
    have h := F.toImmersedRegion.normalTube_infDist ν tube p.val.1 p.val.2
      (abs_lt.mpr p.property.2)
    rwa [hpx] at h
  have hle : infDist x (range F.boundaryMap) ≤ infDist x (capImage F i u) :=
    infDist_le_infDist_of_subset (capImage_subset_range F i u) (capImage_nonempty F i u)
  refine ⟨p.val.1, ?_, p.val.2, abs_lt.mpr p.property.2, hpx,
    F.signedNormalHeight_eq_coordinate ν tube hx⟩
  by_contra hq
  have hup : infDist x (coCapImage F i u) ≤ dist x (F.boundaryMap p.val.1) :=
    infDist_le_dist_of_mem ⟨_, hq, rfl⟩
  linarith

variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-! ### Material: the inner disk is covered by the tube outside the erased region -/

/-- Outside the band neighbourhood the closed `b/2`-neighbourhood of a cap lies in the
actual rounded tube. -/
theorem slab_subset_roundedTubeBody (hd : 2 ≤ d) {a b c : ℝ} (hb : 0 < b) (fit : b ≤ a)
    (hc : 0 < c) (small : c ≤ 1/32) (u : Bool) {x : Ambient d}
    (hx : x ∉ thickening a (F.boundaryMap '' band i))
    (hslab : infDist x (capImage F i u) ≤ b/2) :
    x ∈ roundedTubeBody F i ν hs tube b c := by
  rw [roundedTubeBody_eq_trenchedBody F i ν hs tube hd hb hc small]
  refine ⟨?_, fun hcut => ?_⟩
  · obtain ⟨y, hy, hyd⟩ := (isCompact_capImage F i u).exists_infDist_eq_dist
      (capImage_nonempty F i u) x
    exact mem_cthickening_of_dist_le x y (b/2) F.image
      (F.boundary_subset_image (capImage_subset_range F i u hy)) (hyd ▸ hslab)
  · exact hx ((closure_trenchCuts_subset_erased F i (hb.trans_le fit)
      (by linarith : 3*b/4 < a) _ (subset_closure hcut)).2)

/-- **The inner disk is covered by the tube and the erased region.** This includes the
`ρ`-overshoot of the rounded side of the inner disk. -/
theorem faceBody_subset_tube_union_erased (hd : 2 ≤ d)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    {a b c ρ : ℝ} (hb : 0 < b) (fit : b ≤ a) (has : a ≤ s/4) (hc : 0 < c) (small : c ≤ 1/32)
    (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384) (u : Bool) :
    faceBody F i u (b/2) ρ (half_pos hb) hρ ⊆
      roundedTubeBody F i ν hs tube b c ∪ (configuration F i a).E := by
  intro x hx
  by_cases hband : x ∈ thickening a (F.boundaryMap '' band i)
  · right
    have hnear := faceBody_subset_cthickening F i u (b/2) ρ (half_pos hb) hρ hx
    have hthick := cthickening_subset_thickening' (hb.trans_le fit) (by linarith : b/2 + ρ < a)
      (capImage F i u) hnear
    have inPair : capImage F i u ⊆ capPair F i := by
      cases u
      · exact subset_union_left
      · exact subset_union_right
    exact ⟨thickening_subset_of_subset a inPair hthick, hband⟩
  · left
    exact slab_subset_roundedTubeBody F i ν hs tube hd hb fit hc small u hband
      ((mem_faceBody_iff_of_avoid_band F i u (half_pos hb) hρ hsep (by linarith) (by linarith)
        hρw hband).mp hx)

/-- The part of the inner disk missing from the tube is erased. -/
theorem faceBody_diff_tube_subset_erased (hd : 2 ≤ d)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    {a b c ρ : ℝ} (hb : 0 < b) (fit : b ≤ a) (has : a ≤ s/4) (hc : 0 < c) (small : c ≤ 1/32)
    (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384) (u : Bool) :
    faceBody F i u (b/2) ρ (half_pos hb) hρ \ roundedTubeBody F i ν hs tube b c ⊆
      (configuration F i a).E := by
  rintro x ⟨hx, hT⟩
  rcases faceBody_subset_tube_union_erased F i ν hs tube hd hsep hb fit has hc small hρ hρw u hx
    with h | h
  · exact absurd h hT
  · exact h

/-- **Annulus filling with the actual inner disks.** Points of an outer filling missing
from its annulus and from the tube are erased. No inclusion of the inner disk in the
closed `b/2`-neighbourhood of its cap is assumed. -/
theorem annuli_fill_outside_erased_face (hd : 2 ≤ d)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    {a b c ρ : ℝ} (hb : 0 < b) (fit : b ≤ a) (has : a ≤ s/4) (hc : 0 < c) (small : c ≤ 1/32)
    (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384) (outer : Bool → Set (Ambient d)) (u : Bool) :
    outer u \ ((outer u \ interior (faceBody F i u (b/2) ρ (half_pos hb) hρ)) ∪
        roundedTubeBody F i ν hs tube b c) ⊆ (configuration F i a).E := by
  rintro x ⟨hxo, hnot⟩
  have hxI : x ∈ interior (faceBody F i u (b/2) ρ (half_pos hb) hρ) := by
    by_contra miss
    exact hnot (Or.inl ⟨hxo, miss⟩)
  exact faceBody_diff_tube_subset_erased F i ν hs tube hd hsep hb fit has hc small hρ hρw u
    ⟨interior_subset hxI, fun h => hnot (Or.inr h)⟩

/-- **On the closure of `B` the inner disk is the slab and lies in the tube.** -/
theorem faceBody_on_closure_B (hd : 2 ≤ d)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    {a b c ρ : ℝ} (hb : 0 < b) (fit : b ≤ a) (has : a ≤ s/4) (hc : 0 < c) (small : c ≤ 1/32)
    (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384) (u : Bool) {x : Ambient d}
    (inB : x ∈ closure (configuration F i a).B) :
    (x ∈ faceBody F i u (b/2) ρ (half_pos hb) hρ ↔ infDist x (capImage F i u) ≤ b/2) ∧
      (x ∈ faceBody F i u (b/2) ρ (half_pos hb) hρ → x ∈ roundedTubeBody F i ν hs tube b c) := by
  have avoid : x ∉ thickening a (F.boundaryMap '' band i) :=
    closure_minimal (fun _ h => h.2) isOpen_thickening.isClosed_compl inB
  have hiff := mem_faceBody_iff_of_avoid_band F i u (half_pos hb) hρ hsep
    (by linarith : 2*(b/2) ≤ a) (by linarith : b/2 ≤ s/8) hρw avoid
  exact ⟨hiff, fun hx => slab_subset_roundedTubeBody F i ν hs tube hd hb fit hc small u avoid
    (hiff.mp hx)⟩

/-! ### The plateau reaches the trench wall -/

/-- **Exactness in normal coordinates near the wall.** Over a cap foot, at outward height
within `b/32` of the top height `b/2`, wherever the scaled wall function is at most `b/32`,
the defining function of the inner disk is the height, and the inner disk is `n ≤ b/2`. -/
theorem faceFunction_near_wall (hd : 2 ≤ d) (j : Bool) {b ρ : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384) {q : Boundary d} (hq : q ∈ cap i j) {n : ℝ}
    (hnb : |n - b/2| ≤ b/32)
    (hwall : seamWall F outN outTube (F.boundaryMap '' rim i j) b
      (WorkingCollar.normalTube F.toImmersedRegion outN (q, n)) ≤ b/32) :
    faceFunction F i j (b/2) ρ (half_pos hb) hρ
        (WorkingCollar.normalTube F.toImmersedRegion outN (q, n)) = n ∧
      (WorkingCollar.normalTube F.toImmersedRegion outN (q, n) ∈
        faceBody F i j (b/2) ρ (half_pos hb) hρ ↔ n ≤ b/2) := by
  have hrim := rim_distance_of_seamWall_le F i outN outTube hs j (physical_rim_nonempty F i hd j)
    hb hbs q hnb hwall
  have hnabs := abs_le.mp hnb
  have hn0 : 0 < n := by linarith
  have hrim' : 5*(b/2)/16 ≤ infDist (F.boundaryMap q) (F.boundaryMap '' rim i j) := by linarith
  have hf := faceFunction_normalTube F i outN outTube j (half_pos hb) hρ hs (by linarith) hρw hq
    hrim' (t := n) (by rw [abs_of_pos hn0]; linarith) (by rw [abs_of_pos hn0]; linarith)
  have hmem := normalTube_mem_faceBody_iff F i outN outTube j (half_pos hb) hρ hs
    (by linarith : b/2 ≤ s/8) hρw hq hrim' (t := n) (by rw [abs_of_pos hn0]; linarith)
  rw [abs_of_pos hn0] at hf hmem
  exact ⟨hf, hmem⟩

/-- The cap-side window around the top of the trench wall. -/
def faceWindow (j : Bool) (b : ℝ) : Set (Ambient d) :=
  {x | infDist x (capImage F i j) < infDist x (coCapImage F i j) ∧
    |seamTop F outN outTube b x| < b/32 ∧
    seamWall F outN outTube (F.boundaryMap '' rim i j) b x < b/32}

/-- **Window agreement.** In the cap-side window the inner disk is exactly the material
below the top face `seamTop ≤ 0` of the tube, and its defining function is the outward
height. The window contains the wall `seamWall = 0` and every rounding strip
`|seamWall| ≤ c·b` with `c < 1/32`. -/
theorem faceBody_inter_faceWindow (hd : 2 ≤ d) (j : Bool) {b ρ : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384) :
    faceBody F i j (b/2) ρ (half_pos hb) hρ ∩ faceWindow F i ν hs tube j b =
      {x | seamTop F outN outTube b x ≤ 0} ∩ faceWindow F i ν hs tube j b ∧
    ∀ x ∈ faceWindow F i ν hs tube j b,
      faceFunction F i j (b/2) ρ (half_pos hb) hρ x = F.signedNormalHeight outN outTube x := by
  have key : ∀ x ∈ faceWindow F i ν hs tube j b,
      faceFunction F i j (b/2) ρ (half_pos hb) hρ x = F.signedNormalHeight outN outTube x ∧
      (x ∈ faceBody F i j (b/2) ρ (half_pos hb) hρ ↔ seamTop F outN outTube b x ≤ 0) := by
    rintro x ⟨hlt, htop, hwall⟩
    have hxT : x ∈ thickening s (range F.boundaryMap) := by
      by_contra hnot
      have h0 : F.signedNormalHeight outN outTube x = 0 := by
        simp [SmoothDiskEmbedding.signedNormalHeight, hnot]
      rw [seamTop, h0, zero_sub, abs_neg, abs_of_pos (half_pos hb)] at htop
      linarith
    obtain ⟨q, hq, n, _, rfl, hheight⟩ := exists_cap_foot F i j outN outTube hxT hlt
    rw [seamTop, hheight] at htop
    obtain ⟨hf, hmem⟩ := faceFunction_near_wall F i ν hs tube hd j hb hbs hρ hρw hq htop.le
      hwall.le
    refine ⟨hf.trans hheight.symm, ?_⟩
    rw [hmem, seamTop, hheight]
    constructor <;> intro h <;> linarith
  refine ⟨?_, fun x hx => (key x hx).1⟩
  ext x
  constructor
  · rintro ⟨hx, hwin⟩
    exact ⟨(key x hwin).2.mp hx, hwin⟩
  · rintro ⟨hx, hwin⟩
    exact ⟨(key x hwin).2.mpr hx, hwin⟩

/-! ### The attaching disk -/

/-- The cap points whose raised copies at height `b/2` are in the rounded tube. -/
def attachingBase (j : Bool) (b c : ℝ) : Set (Boundary d) :=
  {q | q ∈ cap i j ∧ roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c
    (F.outerBoundaryMap ν hs tube (b/2) q) ≤ 0}

/-- The attaching disk `δ_j`: the cap-side part of the top face of the tube. -/
def attachingDisk (j : Bool) (b c : ℝ) : Set (Ambient d) :=
  F.outerBoundaryMap ν hs tube (b/2) '' attachingBase F i ν hs tube j b c

private theorem outer_eq_normalTube (b : ℝ) (q : Boundary d) :
    F.outerBoundaryMap ν hs tube (b/2) q =
      WorkingCollar.normalTube F.toImmersedRegion outN (q, b/2) := rfl

private theorem seamTop_outer {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4) (q : Boundary d) :
    seamTop F outN outTube b (F.outerBoundaryMap ν hs tube (b/2) q) = 0 := by
  rw [seamTop, outer_eq_normalTube, F.signedNormalHeight_normalTube outN outTube q (b/2)
    (by rw [abs_of_pos (half_pos hb)]; linarith), sub_self]

/-- The base contains the cap points strictly beyond the rounding strip of the wall. -/
theorem mem_attachingBase_of_seamWall_le (j : Bool) {b c : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (hc : 0 < c) {q : Boundary d} (hq : q ∈ cap i j)
    (hwall : seamWall F outN outTube (F.boundaryMap '' rim i j) b
      (F.outerBoundaryMap ν hs tube (b/2) q) + c*b ≤ 0) :
    q ∈ attachingBase F i ν hs tube j b c := by
  refine ⟨hq, ?_⟩
  rw [roundedTrench_eq_seamTop F outN outTube hb hc
    (by rw [seamTop_outer F ν hs tube hb hbs q]; exact hwall), seamTop_outer F ν hs tube hb hbs q]

/-- On the raised cap the whole rounded attachment is one closed
superlevel set of squared distance to the physical rim. -/
theorem mem_attachingBase_iff_distance (j : Bool) {b c : ℝ} (hb : 0<b)
    (hbs : b≤s/4) (hc : 0<c) (q : Boundary d) :
    q∈attachingBase F i ν hs tube j b c ↔ q∈cap i j ∧
      (5/16+c)*b^2 ≤ infDist (F.outerBoundaryMap ν hs tube (b/2) q) (F.boundaryMap '' rim i j)^2 := by
  change (_ ∧ smoothMax _ _ _≤0) ↔ _
  rw [seamTop_outer F ν hs tube hb hbs, smoothMax_zero_left_nonpos_iff (mul_pos hc hb)]
  apply and_congr_right
  intro _
  have height := seamTop_outer F ν hs tube hb hbs q
  unfold seamTop at height
  unfold seamWall trenchFunction
  rw [sub_eq_zero.mp height, div_le_iff₀ hb]
  constructor <;> intro h <;> nlinarith

/-- The attaching face is compact, including its edge in the rounded
transition strip. -/
theorem isCompact_attachingDisk (j : Bool) {b c : ℝ} (hb : 0<b) (hbs : b≤s/4) (hc : 0<c) :
    IsCompact (attachingDisk F i ν hs tube j b c) := by
  have closedCap : IsClosed (cap i j) := by
    cases j
    · exact isClosed_le (continuous_boundary_coordinate i) continuous_const
    · exact isClosed_le continuous_const (continuous_boundary_coordinate i)
  have eq : attachingBase F i ν hs tube j b c = cap i j ∩
      {q | (5/16+c)*b^2 ≤ infDist (F.outerBoundaryMap ν hs tube (b/2) q) (F.boundaryMap '' rim i j)^2} :=
    Set.ext (mem_attachingBase_iff_distance F i ν hs tube j hb hbs hc)
  have cont := (F.outerBoundaryMap ν hs tube (b/2)).contMDiff.continuous
  have closedBase : IsClosed (attachingBase F i ν hs tube j b c) := by
    rw [eq]
    exact closedCap.inter (isClosed_le continuous_const (((continuous_infDist_pt _).comp cont).pow 2))
  exact closedBase.isCompact.image cont

/-- The base lies on the cap side of the wall, hence in the exact plateau. -/
theorem seamWall_nonpos_of_mem_attachingBase (j : Bool) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {q : Boundary d} (hq : q ∈ attachingBase F i ν hs tube j b c) :
    seamWall F outN outTube (F.boundaryMap '' rim i j) b
      (F.outerBoundaryMap ν hs tube (b/2) q) ≤ 0 :=
  (le_smoothMax_right (mul_pos hc hb) _ _).trans hq.2

/-- **The attaching disk lies on the boundary level of the inner disk.** -/
theorem attachingDisk_subset_face_level (hd : 2 ≤ d) (j : Bool) {b c ρ : ℝ} (hb : 0 < b)
    (hbs : b ≤ s/4) (hc : 0 < c) (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384) :
    attachingDisk F i ν hs tube j b c ⊆
      {x | faceFunction F i j (b/2) ρ (half_pos hb) hρ x = b/2} := by
  rintro _ ⟨q, hq, rfl⟩
  have hwall := seamWall_nonpos_of_mem_attachingBase F i ν hs tube j hb hc hq
  rw [outer_eq_normalTube] at hwall ⊢
  exact (faceFunction_near_wall F i ν hs tube hd j hb hbs hρ hρw hq.1 (n := b/2)
    (by rw [sub_self, abs_zero]; positivity) (by linarith)).1

/-- **The attaching disk lies in the tube and on its frontier.** -/
theorem attachingDisk_subset_tube (hd : 2 ≤ d)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    (j : Bool) {b c : ℝ} (hb : 0 < b) (hbs : b ≤ s/4) (hc : 0 < c) (small : c ≤ 1/32) :
    attachingDisk F i ν hs tube j b c ⊆
      roundedTubeBody F i ν hs tube b c ∩ frontier (roundedTubeBody F i ν hs tube b c) := by
  rintro _ ⟨q, hq, rfl⟩
  have hrange : F.outerBoundaryMap ν hs tube (b/2) q ∈ frontier (cthickening (b/2) F.image) := by
    rw [F.frontier_cthickening_image_eq_outerBoundary ν hs tube (by positivity) (by linarith)]
    exact ⟨q, rfl⟩
  have hin : F.outerBoundaryMap ν hs tube (b/2) q ∈ cthickening (b/2) F.image :=
    isClosed_cthickening.frontier_subset hrange
  have hT : F.outerBoundaryMap ν hs tube (b/2) q ∈ roundedTubeBody F i ν hs tube b c := by
    rw [roundedTubeBody_eq_trenchedBody F i ν hs tube hd hb hc small]
    refine ⟨hin, fun hcut => ?_⟩
    have hnear : dist (F.outerBoundaryMap ν hs tube (b/2) q) (F.boundaryMap q) = b/2 := by
      rw [F.outerBoundaryMap_apply, dist_eq_norm, add_sub_cancel_left, norm_smul,
        (F.outwardNormal ν hs tube).norm_one, Real.norm_of_nonneg (by positivity), mul_one]
    have hfar : ∀ {k : Bool}, k ≠ j →
        F.outerBoundaryMap ν hs tube (b/2) q ∉ cthickening (3*b/4) (F.boundaryMap '' rim i k) := by
      intro k hk hmem
      have hcl : IsClosed (rim i k) :=
        isClosed_eq (continuous_boundary_coordinate i) continuous_const
      have hcomp : IsCompact (F.boundaryMap '' rim i k) :=
        hcl.isCompact.image F.boundaryMap.contMDiff.continuous
      rw [hcomp.cthickening_eq_biUnion_closedBall (by positivity)] at hmem
      obtain ⟨z, ⟨p, hp, rfl⟩, hzd⟩ := mem_iUnion₂.mp hmem
      have hpcap : p ∈ cap i k := by
        cases k
        · exact (show p.val i = -1/2 from hp).le
        · exact (show p.val i = 1/2 from hp).ge
      have htri := dist_triangle (F.boundaryMap q) (F.outerBoundaryMap ν hs tube (b/2) q)
        (F.boundaryMap p)
      have hnear' : dist (F.boundaryMap q) (F.outerBoundaryMap ν hs tube (b/2) q) = b/2 := by
        rw [dist_comm]; exact hnear
      have hzd' : dist (F.outerBoundaryMap ν hs tube (b/2) q) (F.boundaryMap p) ≤ 3*b/4 := hzd
      have hsepqp : s ≤ dist (F.boundaryMap q) (F.boundaryMap p) := by
        cases j <;> cases k
        · exact absurd rfl hk
        · exact hsep _ ⟨q, hq.1, rfl⟩ _ ⟨p, hpcap, rfl⟩
        · rw [dist_comm]; exact hsep _ ⟨p, hpcap, rfl⟩ _ ⟨q, hq.1, rfl⟩
        · exact absurd rfl hk
      linarith
    rcases hcut with h | h
    · cases j
      · exact (not_lt.mpr hq.2) h.2
      · exact hfar (by decide) h.1
    · cases j
      · exact hfar (by decide) h.1
      · exact (not_lt.mpr hq.2) h.2
  refine ⟨hT, subset_closure hT, fun hint => ?_⟩
  have hsub : roundedTubeBody F i ν hs tube b c ⊆ cthickening (b/2) F.image := fun _ h => h.1
  exact hrange.2 (interior_mono hsub hint)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_cap_foot,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.slab_subset_roundedTubeBody,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.faceBody_subset_tube_union_erased,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.faceBody_diff_tube_subset_erased,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.annuli_fill_outside_erased_face,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.faceBody_on_closure_B,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.faceFunction_near_wall,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.faceBody_inter_faceWindow,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.mem_attachingBase_of_seamWall_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.seamWall_nonpos_of_mem_attachingBase,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingDisk_subset_face_level,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingDisk_subset_tube] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

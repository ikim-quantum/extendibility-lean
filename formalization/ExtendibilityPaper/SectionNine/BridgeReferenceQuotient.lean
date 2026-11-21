import ExtendibilityPaper.SectionNine.BridgeReferenceQuotientCharts

/-! The reference three-disk attachment is the round ball, and so is every
three-disk attachment.

The three placements `packMid`, `packEnd0`, `packEnd1` of the round
reference map the three closed unit balls into the closed unit ball. They
agree on the two seams of the reference diagram `refMiddle`, `refEnd`, so
they descend to the quotient `Attachment (refMiddle m) (refEnd m)`. The
descended map is continuous. It is surjective because the placed balls
cover the unit ball, and injective because two placed balls meet only along
a seam. The quotient is compact and the ball is Hausdorff, so the map is a
homeomorphism `refHomeomorph`.

For two arbitrary closed attaching diagrams `f`, `h`, with the two faces of
the middle disk disjoint, the matching homeomorphism onto the reference
attachment followed by `refHomeomorph` is a homeomorphism of
`Attachment f h` onto the closed unit ball. On the middle disk it is the
middle matching followed by `packMid`, and on each end it is the end
matching followed by the placement of that end. On both sheets of each
seam it is the turn of the face parameter in the seam coordinates of open
face charts, followed by the placement, and the charts on the reference
side are the explicit charts `refMiddleChart`, `refEndChart`. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-- The placement of the end ball with label `i`: the near end for `false`
and the far end for `true`. -/
def refEndPack (m : ℕ) (i : Bool) : Ambient (m+1) → Ambient (m+1) :=
  bif i then packEnd1 (refPole m : Ambient (m+1)) else packEnd0 (refPole m : Ambient (m+1))

theorem packMid_mem {v : V} (hv : v ∈ closedBall (0:V) 1) :
    packMid (refPole m : V) v ∈ closedBall (0:V) 1 :=
  mem_closedBall_zero_iff.mpr ((packMid_bijOn norm_refPole).mapsTo hv).1.1

theorem refEndPack_mem (i : Bool) {v : V} (hv : v ∈ closedBall (0:V) 1) :
    refEndPack m i v ∈ closedBall (0:V) 1 := by
  cases i
  · exact mem_closedBall_zero_iff.mpr ((packEnd0_bijOn norm_refPole).mapsTo hv).1
  · exact mem_closedBall_zero_iff.mpr ((packEnd1_bijOn norm_refPole).mapsTo hv).1.1

theorem continuousOn_refEndPack (i : Bool) : ContinuousOn (refEndPack m i) (closedBall (0:V) 1) := by
  cases i
  · exact continuousOn_packEnd0 norm_refPole
  · exact continuousOn_packEnd1 norm_refPole

theorem refEndPack_injOn (i : Bool) : InjOn (refEndPack m i) (closedBall (0:V) 1) := by
  cases i
  · exact (packEnd0_bijOn norm_refPole).injOn
  · exact (packEnd1_bijOn norm_refPole).injOn

/-- The three placements on the three disks. -/
def refDiskMap (m : ℕ) : Disks m → RoundBall.Source (m+1)
  | Sum.inl v => ⟨packMid (refPole m : Ambient (m+1)) v.val,packMid_mem v.property⟩
  | Sum.inr (i,v) => ⟨refEndPack m i v.val,refEndPack_mem i v.property⟩

theorem continuous_refDiskMap : Continuous (refDiskMap m) := by
  refine continuous_sum_dom.2 ⟨?_,?_⟩
  · exact Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_packMid norm_refPole)) _
  · rw [continuous_prod_of_discrete_left]
    intro i
    exact Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_refEndPack i)) _

/-- The placements agree on the two seams of the reference diagram. -/
theorem refDiskMap_seam (a b : Disks m) (r : Seam (refMiddle m) (refEnd m) a b) :
    refDiskMap m a = refDiskMap m b := by
  obtain ⟨i,x⟩ := r
  apply Subtype.ext
  have back := backChart_mem x.property
  have bmem := backHemisphere_subset back
  cases i
  · have nmem : (refMiddle m false x : V) ∈ closedBall (0:V) 1 :=
      sphere_subset_closedBall (refMiddle m false x).property
    change packMid (refPole m : V) (refMiddle m false x : V) =
      packEnd0 (refPole m : V) (backChart m x.val : V)
    exact (packMid_eq_packEnd0_iff norm_refPole nmem bmem).mpr ⟨back,refMiddle_false_val x⟩
  · change packMid (refPole m : V) (backChart m x.val : V) =
      packEnd1 (refPole m : V) (backChart m x.val : V)
    exact (packMid_eq_packEnd1_iff norm_refPole bmem bmem).mpr ⟨back,rfl⟩

theorem refDiskMap_surjective : Surjective (refDiskMap m) := by
  intro w
  have mem : w.val ∈ packEnd0 (refPole m : V) '' closedBall 0 1 ∪
      packMid (refPole m : V) '' closedBall 0 1 ∪ packEnd1 (refPole m : V) '' closedBall 0 1 := by
    rw [pack_cover norm_refPole]
    exact w.property
  rcases mem with (⟨v,hv,e⟩ | ⟨v,hv,e⟩) | ⟨v,hv,e⟩
  · exact ⟨Sum.inr (false,⟨v,hv⟩),Subtype.ext e⟩
  · exact ⟨Sum.inl ⟨v,hv⟩,Subtype.ext e⟩
  · exact ⟨Sum.inr (true,⟨v,hv⟩),Subtype.ext e⟩

/-- A point of the middle ball and a point of an end ball with the same
placement are glued by the seam. -/
theorem seam_of_packMid_eq {v w : RoundBall.Source (m+1)} {j : Bool}
    (e : packMid (refPole m : V) v.val = refEndPack m j w.val) :
    Quot.mk (Seam (refMiddle m) (refEnd m)) (Sum.inl v) = Quot.mk _ (Sum.inr (j,w)) := by
  cases j
  · obtain ⟨back,eq⟩ := (packMid_eq_packEnd0_iff norm_refPole v.property w.property).mp e
    rw [←backChart_image] at back
    obtain ⟨x,hx,hw⟩ := back
    have ev : v = RoundBall.boundaryInclusion (m+1) (refMiddle m false ⟨x,hx⟩) := by
      apply Subtype.ext
      change v.val = (refMiddle m false ⟨x,hx⟩ : V)
      rw [refMiddle_false_val,eq]
      exact congrArg _ hw.symm
    have ew : w = RoundBall.boundaryInclusion (m+1) (refEnd m false ⟨x,hx⟩) :=
      Subtype.ext hw.symm
    rw [ev,ew]
    exact Quot.sound (Seam.glue false ⟨x,hx⟩)
  · obtain ⟨back,eq⟩ := (packMid_eq_packEnd1_iff norm_refPole v.property w.property).mp e
    rw [←backChart_image] at back
    obtain ⟨x,hx,hv⟩ := back
    have ev : v = RoundBall.boundaryInclusion (m+1) (refMiddle m true ⟨x,hx⟩) :=
      Subtype.ext hv.symm
    have ew : w = RoundBall.boundaryInclusion (m+1) (refEnd m true ⟨x,hx⟩) :=
      Subtype.ext (eq.trans hv.symm)
    rw [ev,ew]
    exact Quot.sound (Seam.glue true ⟨x,hx⟩)

/-- Two points of the three disks with the same placement are equal in the
attachment. -/
theorem quot_eq_of_refDiskMap_eq {a b : Disks m} (e : refDiskMap m a = refDiskMap m b) :
    Quot.mk (Seam (refMiddle m) (refEnd m)) a = Quot.mk _ b := by
  have ev := congrArg Subtype.val e
  rcases a with v | ⟨i,v⟩ <;> rcases b with w | ⟨j,w⟩
  · have := (packMid_bijOn norm_refPole).injOn v.property w.property ev
    rw [Subtype.ext this]
  · exact seam_of_packMid_eq ev
  · exact (seam_of_packMid_eq ev.symm).symm
  · change refEndPack m i v.val = refEndPack m j w.val at ev
    cases i <;> cases j
    · rw [Subtype.ext (refEndPack_injOn false v.property w.property ev)]
    · exact absurd ev (packEnd0_ne_packEnd1 norm_refPole v.property w.property)
    · exact absurd ev.symm (packEnd0_ne_packEnd1 norm_refPole w.property v.property)
    · rw [Subtype.ext (refEndPack_injOn true v.property w.property ev)]

/-- The glued placement of the reference attachment. -/
def refMap (m : ℕ) : Attachment (refMiddle m) (refEnd m) → RoundBall.Source (m+1) :=
  Quot.lift (refDiskMap m) refDiskMap_seam

theorem continuous_refMap : Continuous (refMap m) :=
  continuous_quot_lift _ continuous_refDiskMap

theorem refMap_bijective : Bijective (refMap m) := by
  constructor
  · intro a b
    induction a using Quot.inductionOn with | _ a => ?_
    induction b using Quot.inductionOn with | _ b => ?_
    exact quot_eq_of_refDiskMap_eq
  · intro w
    obtain ⟨a,ha⟩ := refDiskMap_surjective w
    exact ⟨Quot.mk _ a,ha⟩

/-- The reference three-disk attachment is homeomorphic to the closed unit
ball, by the three placements of the round reference. -/
def refHomeomorph (m : ℕ) : Attachment (refMiddle m) (refEnd m) ≃ₜ RoundBall.Source (m+1) :=
  haveI : CompactSpace (RoundBall.Source (m+1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective (refMap m) refMap_bijective)
    continuous_refMap

/-- On the middle disk the reference homeomorphism is the middle
placement. -/
theorem refHomeomorph_middle {v : V} (hv : v ∈ closedBall (0:V) 1) :
    (refHomeomorph m (Attachment.middle (refMiddle m) (refEnd m) v) : V) =
      packMid (refPole m : V) v := by
  change (refMap m (Quot.mk _ (Sum.inl (RoundBall.sourceRetraction (m+1) v))) : V) = _
  rw [RoundBall.sourceRetraction_of_mem (m+1) hv]
  rfl

/-- On each end the reference homeomorphism is the placement of that end. -/
theorem refHomeomorph_tip (i : Bool) {v : V} (hv : v ∈ closedBall (0:V) 1) :
    (refHomeomorph m (Attachment.tip (refMiddle m) (refEnd m) i v) : V) = refEndPack m i v := by
  change (refMap m (Quot.mk _ (Sum.inr (i,RoundBall.sourceRetraction (m+1) v))) : V) = _
  rw [RoundBall.sourceRetraction_of_mem (m+1) hv]
  rfl

variable [NeZero m]

/-- Attaching maps given by open face charts. The attachment is homeomorphic
to the closed unit ball by the matching onto the reference followed by the
three placements. On both sheets of each seam the homeomorphism is the turn
of the face parameter, read in the given charts and in the explicit charts
of the reference, followed by the placement. -/
theorem attachment_homeomorph_ball_of_open_charts (F H : Bool → E → S)
    (chartF : ∀ i, ∃ U, OpenFaceChartOn (F i) U) (chartH : ∀ i, ∃ U, OpenFaceChartOn (H i) U)
    (apartF : Disjoint (F false '' closedBall (0:E) 1) (F true '' closedBall (0:E) 1)) :
    ∃ (ε : ℝ) (M : FaceMatch (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
        (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m))
      (Φ : Attachment (fun i (x : RoundBall.Source m) => F i x.val)
        (fun i (x : RoundBall.Source m) => H i x.val) ≃ₜ RoundBall.Source (m+1)),
      0 < ε ∧ Φ = M.homeomorph.trans (refHomeomorph m) ∧
      (∀ v ∈ closedBall (0:V) 1,
        (Φ (Attachment.middle _ _ v) : V) = packMid (refPole m : V) (M.A v)) ∧
      (∀ i, ∀ v ∈ closedBall (0:V) 1,
        (Φ (Attachment.tip _ _ i v) : V) = refEndPack m i (M.B i v)) ∧
      ∀ i (q : P), q.2 ∈ closedBall (0:E) (1+ε) →
        (-1/4 ≤ q.1 → q.1 ≤ 0 →
          (Φ (Attachment.middle _ _ (innerCollar (F i) q)) : V) =
            packMid (refPole m : V)
              (innerCollar (refMiddleChart m i) (seamTurn (M.O i) q))) ∧
        (0 ≤ q.1 → q.1 ≤ 1/4 →
          (Φ (Attachment.tip _ _ i (outerCollar (H i) q)) : V) =
            refEndPack m i (outerCollar (refEndChart m i) (seamTurn (M.O i) q))) := by
  have chart : ∀ u ∈ [F,refMiddleChart m,H,refEndChart m], ∀ i, ∃ U, OpenFaceChartOn (u i) U := by
    intro u hu i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact chartF i
    · exact refMiddleChart_openFaceChart i
    · exact chartH i
    · exact refEndChart_openFaceChart i
  obtain ⟨ε,M,hε,mid,tip,seam⟩ := attachment_homeomorph_of_open_charts F (refMiddleChart m) H
    (refEndChart m) chart apartF refMiddleChart_disjoint
  have ballA {v : V} (hv : v ∈ closedBall (0:V) 1) : M.A v ∈ closedBall (0:V) 1 := by
    rw [mem_closedBall_zero_iff,M.normA]
    exact mem_closedBall_zero_iff.mp hv
  have ballB (i : Bool) {v : V} (hv : v ∈ closedBall (0:V) 1) :
      M.B i v ∈ closedBall (0:V) 1 := by
    rw [mem_closedBall_zero_iff,M.normB]
    exact mem_closedBall_zero_iff.mp hv
  refine ⟨ε,M,M.homeomorph.trans (refHomeomorph m),hε,rfl,?_,?_,?_⟩
  · intro v hv
    change (refHomeomorph m (M.homeomorph (Attachment.middle _ _ v)) : V) = _
    rw [mid v hv]
    exact refHomeomorph_middle (ballA hv)
  · intro i v hv
    change (refHomeomorph m (M.homeomorph (Attachment.tip _ _ i v)) : V) = _
    rw [tip i v hv]
    exact refHomeomorph_tip i (ballB i hv)
  · intro i q hq
    constructor
    · intro lo hi
      change (refHomeomorph m (M.homeomorph (Attachment.middle _ _ (innerCollar (F i) q))) : V) = _
      rw [(seam i q hq).1 lo hi]
      apply refHomeomorph_middle
      rw [mem_closedBall_zero_iff,norm_innerCollar _ (show -1 ≤ (seamTurn (M.O i) q).1 by
        change -1 ≤ q.1; linarith)]
      change 1+q.1 ≤ 1
      linarith
    · intro lo hi
      change (refHomeomorph m (M.homeomorph (Attachment.tip _ _ i (outerCollar (H i) q))) : V) = _
      rw [(seam i q hq).2 lo hi]
      apply refHomeomorph_tip
      rw [mem_closedBall_zero_iff,norm_outerCollar _ (show (seamTurn (M.O i) q).1 ≤ 1 by
        change q.1 ≤ 1; linarith)]
      change 1-q.1 ≤ 1
      linarith

/-- Every three-disk attachment is homeomorphic to the closed unit ball.
The attaching maps are arbitrary smooth injective immersions of the closed
unit disk, with the two faces of the middle disk disjoint. Nothing is
assumed about the quotient. Open face charts `F`, `H` extending the
attaching maps are produced, and the homeomorphism is the matching onto the
reference followed by the three placements, with the seam formulas of
`attachment_homeomorph_ball_of_open_charts`. -/
theorem attachment_homeomorph_ball (f h : Bool → RoundBall.Source m → S)
    (smooth : ∀ u ∈ [f,h], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i))
    (inj : ∀ u ∈ [f,h], ∀ i, Injective (u i))
    (reg : ∀ u ∈ [f,h], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x))
    (apartf : Disjoint (range (f false)) (range (f true))) :
    ∃ (F H : Bool → E → S) (ε : ℝ) (M : FaceMatch f (refMiddle m) h (refEnd m))
      (Φ : Attachment f h ≃ₜ RoundBall.Source (m+1)),
      0 < ε ∧
      (∀ i (x : RoundBall.Source m), F i x.val = f i x ∧ H i x.val = h i x) ∧
      (∀ i, ∃ U, OpenFaceChartOn (F i) U) ∧ (∀ i, ∃ U, OpenFaceChartOn (H i) U) ∧
      Φ = M.homeomorph.trans (refHomeomorph m) ∧
      (∀ v ∈ closedBall (0:V) 1,
        (Φ (Attachment.middle f h v) : V) = packMid (refPole m : V) (M.A v)) ∧
      (∀ i, ∀ v ∈ closedBall (0:V) 1,
        (Φ (Attachment.tip f h i v) : V) = refEndPack m i (M.B i v)) ∧
      ∀ i (q : P), q.2 ∈ closedBall (0:E) (1+ε) →
        (-1/4 ≤ q.1 → q.1 ≤ 0 →
          (Φ (Attachment.middle f h (innerCollar (F i) q)) : V) =
            packMid (refPole m : V)
              (innerCollar (refMiddleChart m i) (seamTurn (M.O i) q))) ∧
        (0 ≤ q.1 → q.1 ≤ 1/4 →
          (Φ (Attachment.tip f h i (outerCollar (H i) q)) : V) =
            refEndPack m i (outerCollar (refEndChart m i) (seamTurn (M.O i) q))) := by
  choose F UF cF hF using fun i => exists_open_face_chart (f i)
    (smooth f (by simp) i) (inj f (by simp) i) (reg f (by simp) i)
  choose H UH cH hH using fun i => exists_open_face_chart (h i)
    (smooth h (by simp) i) (inj h (by simp) i) (reg h (by simp) i)
  obtain rfl : f = fun i (x : RoundBall.Source m) => F i x.val :=
    funext fun i => funext fun x => (hF i x).symm
  obtain rfl : h = fun i (x : RoundBall.Source m) => H i x.val :=
    funext fun i => funext fun x => (hH i x).symm
  have apartF : Disjoint (F false '' closedBall (0:E) 1) (F true '' closedBall (0:E) 1) := by
    refine apartf.mono ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨ε,M,Φ,hε,eq,mid,tip,seam⟩ := attachment_homeomorph_ball_of_open_charts F H
    (fun i => ⟨_,cF i⟩) (fun i => ⟨_,cH i⟩) apartF
  exact ⟨F,H,ε,M,Φ,hε,fun i x => ⟨rfl,rfl⟩,fun i => ⟨_,cF i⟩,fun i => ⟨_,cH i⟩,eq,mid,tip,seam⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.refHomeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.refMiddle_data,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.refEnd_data,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.refMiddle_disjoint,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.nearChart_openFaceChart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.attachment_homeomorph_ball_of_open_charts,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.attachment_homeomorph_ball] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"

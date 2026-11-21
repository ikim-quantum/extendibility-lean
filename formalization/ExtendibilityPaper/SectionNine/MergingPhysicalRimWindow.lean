import ExtendibilityPaper.SectionNine.MergingInnerCapFacePair
import ExtendibilityPaper.SectionNine.MergingWholeTrench
import ExtendibilityPaper.SectionNine.MergingReentrantRimSupport

/-! # The reentrant fillet on the physical annulus and tube -/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
  (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The cap-side window within range of a single physical trench. -/
def rimWindow (j : Bool) (b : ℝ) : Set (Ambient d) :=
  faceWindow F i ν hs tube j b ∩ {x | infDist x (F.boundaryMap '' rim i j) < 3*b/4}

variable {b c : ℝ} (H : TubeData F i ν s b c)

include H in
private theorem near_in_normal_tube {j : Bool} {x : Ambient d}
    (near : infDist x (F.boundaryMap '' rim i j) < 3*b/4) :
    x ∈ thickening s (range F.boundaryMap) :=
  thickening_subset_of_subset s (image_subset_range _ _)
    (mem_rim_tube_of_near F i ν H near)

include H in
theorem isOpen_rimWindow (j : Bool) : IsOpen (rimWindow F i ν hs tube j b) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨⟨hcap, htop, hwall⟩, hnear⟩
  have height := (F.contDiffAt_signedNormalHeight outN outTube
    (F.outwardNormal_curvatureBound ν hs tube H.curv) (near_in_normal_tube F i ν H hnear)).continuousAt
  have top : ContinuousAt (seamTop F outN outTube b) x := height.sub continuousAt_const
  have wall : ContinuousAt (seamWall F outN outTube (F.boundaryMap '' rim i j) b) x := by
    unfold seamWall trenchFunction
    fun_prop (disch := assumption)
  filter_upwards [((continuous_infDist_pt _).continuousAt.eventually_lt
      (continuous_infDist_pt _).continuousAt hcap), top.abs.eventually (eventually_lt_nhds htop),
      wall.eventually (eventually_lt_nhds hwall),
      (continuous_infDist_pt _).continuousAt.eventually (eventually_lt_nhds hnear)]
      with y hy ht hw hn
  exact ⟨⟨hy,ht,hw⟩,hn⟩

include H in
/-- Every cap-side corner where the unrounded flank meets the parallel face
belongs to the comparison window. -/
theorem seam_mem_rimWindow (j : Bool) {q : Boundary d} (hq : q ∈ cap i j)
    (wall : seamWall F outN outTube (F.boundaryMap '' rim i j) b
      (WorkingCollar.normalTube F.toImmersedRegion outN (q,b/2)) = 0) :
    WorkingCollar.normalTube F.toImmersedRegion outN (q,b/2) ∈ rimWindow F i ν hs tube j b := by
  have hb := H.hb
  have hbs := H.hbs
  have ht : |b/2 - b/2| ≤ b/32 := by rw [sub_self, abs_zero]; positivity
  have hw := rim_distance_of_seamWall_le F i outN outTube hs j (physical_rim_nonempty F i H.dim j)
    hb hbs q ht (wall.trans_le (by positivity))
  have margin := margin_of_rim F i outN outTube j (half_pos hb) hs (by linarith) hq
    (by linarith : 5*(b/2)/16 ≤ _) (n := b/2) (by rw [abs_of_pos (half_pos hb)]; linarith)
  have height := F.signedNormalHeight_normalTube outN outTube q (b/2)
    (by rw [abs_of_pos (half_pos hb)]; linarith)
  have top : seamTop F outN outTube b
      (WorkingCollar.normalTube F.toImmersedRegion outN (q,b/2)) = 0 := by
    rw [seamTop, height, sub_self]
  refine ⟨⟨by linarith, by rw [top, abs_zero]; positivity, wall.trans_lt (by positivity)⟩, ?_⟩
  rw [seamWall, trenchFunction, height, div_eq_zero_iff] at wall
  rcases wall with eq | eq
  · change infDist _ _ < 3*b/4
    by_contra! far
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 3*b/4) far, sq_pos_of_pos hb]
  · exact (hb.ne' eq).elim

/-- The actual annular shell and the two-trench body admit the physical fillet on
this window. Its entire added material lies in the erased region outside the core. -/
theorem physical_rim_fill (j : Bool) {a ρ : ℝ} (fit : b ≤ a) (small : c ≤ 1/64)
    (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384) {D : Set (Ambient d)}
    (buffer : cthickening b (capImage F i j) ⊆ D)
    (level : frontier (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) =
      {x | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ x = b/2}) :
    let U := rimWindow F i ν hs tube j b
    let A := D \ interior (faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    let T := roundedTubeBody F i ν hs tube b c
    let R := {x | reentrantTrench F outN outTube (F.boundaryMap '' rim i j) b c x ≤ 0}
    (A ∪ T ∪ R ∩ U) ∩ U = R ∩ U ∧
      (A ∪ T ∪ R ∩ U) \ (A ∪ T) ⊆ (configuration F i a).E \ (configuration F i a).C := by
  intro U A T R
  apply reentrant_window_fill_erased F i outN outTube j H.hb fit H.hc0 small
  · obtain ⟨body, fn⟩ := faceBody_inter_faceWindow F i ν hs tube H.dim j H.hb H.hbs hρ hρw
    ext x
    by_cases hu : x ∈ U
    · have hf := fn x hu.1
      have inD : x ∈ D := by
        apply buffer
        apply thickening_subset_cthickening
        apply thickening_subset_of_subset b (rimImage_subset_capImage F i j)
        exact (mem_thickening_iff_infDist_lt (physical_rim_nonempty F i H.dim j)).mpr
          (lt_trans hu.2 (by linarith [H.hb]))
      have memb := Set.ext_iff.mp body x
      simp only [mem_inter_iff, hu.1, and_true, mem_ofPred_eq] at memb
      simp only [A, mem_inter_iff, hu, and_true, Set.mem_sdiff, inD, true_and, mem_ofPred_eq]
      constructor
      · intro hout
        by_contra! neg
        have edge := (show x ∈ frontier _ from ⟨subset_closure (memb.mpr neg.le), hout⟩)
        rw [level] at edge
        change faceFunction _ _ _ _ _ _ _ x = _ at edge
        rw [hf] at edge
        unfold seamTop at neg
        linarith
      · intro pos inside
        have nonpos := memb.mp (interior_subset inside)
        have edge : x ∈ frontier (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) := by
          rw [level]
          change faceFunction _ _ _ _ _ _ _ x = _
          rw [hf]
          unfold seamTop at pos nonpos
          linarith
        exact edge.2 inside
    · simp [hu]
  · ext x
    by_cases hu : x ∈ U
    · simp only [mem_inter_iff, hu, and_true, mem_ofPred_eq, T]
      rw [mem_roundedTubeBody_iff_of_tube F i ν hs tube H (near_in_normal_tube F i ν H hu.2),
        wholeTrench_eq_of_near F i ν hs tube H hu.2]
    · simp [hu]

/-- Choose both nested disk pairs at the manuscript scale. On each cap-side
corner window the resulting material boundary is the reentrant level surface. -/
theorem exists_annuli_with_physical_fillet {a c ρ : ℝ} (ha : 0 < a) (has : a ≤ s/4)
    (K : TubeData F i ν s (a/8) c) (small : c ≤ 1/64) (tame : F.IsTameBoundary s)
    (sites : Set (Ambient d)) (count : sites.Countable) (hr : 0 < ρ)
    (moll : ρ * (1 + mollifierSecondDerivativeConstant d) ≤ a/262144) :
    ∃ D I : Bool → SmoothDiskEmbedding d, ∀ j,
      (D j).IsTameBoundary (a/512) ∧ Disjoint (frontier (D j).image) sites ∧
      (I j).IsTameBoundary (a/524288) ∧ thickening (a/8) (I j).image ⊆ (D j).image ∧
      let U := rimWindow F i ν hs tube j (a/8)
      let A := (D j).image \ interior (I j).image
      let T := roundedTubeBody F i ν hs tube (a/8) c
      let R := {x | reentrantTrench F outN outTube (F.boundaryMap '' rim i j) (a/8) c x ≤ 0}
      let M := A ∪ T ∪ R ∩ U
      frontier M ∩ U = reentrantTrenchPatch F outN outTube (F.boundaryMap '' rim i j) (a/8) c ∩ U ∧
        M \ (A ∪ T) ⊆ (configuration F i a).E \ (configuration F i a).C := by
  obtain ⟨_, _, D, I, outer, _, inner⟩ :=
    exists_cap_annulus_face_disks F i ha has tame K.reach K.sep sites count hr moll
  refine ⟨D, I, fun j => ?_⟩
  obtain ⟨_, dtame, free, _, buffer, _⟩ := outer j
  obtain ⟨im, itame, edge, _, clearance⟩ := inner j
  refine ⟨dtame, free, itame, clearance, ?_⟩
  intro U A T R M
  have size : ρ ≤ a/8/2/16384 := by
    have nn : (0:ℝ) ≤ mollifierSecondDerivativeConstant d := NNReal.coe_nonneg _
    nlinarith [mul_nonneg hr.le nn]
  rw [im] at edge
  have cov := (cthickening_mono (by linarith : a/8 ≤ a/5) (capImage F i j)).trans buffer
  obtain ⟨agree, erased⟩ := physical_rim_fill F i ν hs tube K j (by linarith : a/8 ≤ a)
    small hr size cov edge
  have matchBody : M ∩ U = R ∩ U := by simpa only [M,A,im] using agree
  have boundary := frontier_sheet_inter_window F outN outTube (isCompact_rimImage F i j)
    (physical_rim_nonempty F i K.dim j) (image_subset_range _ _) (K.reach j)
    (F.outwardNormal_curvatureBound ν hs tube K.curv) K.hb K.hbs K.hc0 small
    (isOpen_rimWindow F i ν hs tube K j) matchBody
  have incl : frontier M ∩ U ⊆ {x | infDist x (F.boundaryMap '' rim i j) < 3*(a/8)/4} :=
    fun _ hx => hx.2.2
  rw [inter_eq_left.mpr incl] at boundary
  exact ⟨boundary, by simpa only [M,A,im] using erased⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

import ExtendibilityPaper.SectionNine.MergingCapLatitude
import ExtendibilityPaper.SectionNine.RoundShellStraighteningRetraction
import ExtendibilityPaper.Geometry.SmoothDiskPrescribedSmoothingRoundification
import ExtendibilityPaper.Geometry.SmoothDiskRegularLevelTameness
import ExtendibilityPaper.Geometry.SmoothDiskAmbientDiffeomorph

/-! Smooth closed disk fillings of the actual buffered caps in Section 9.
The intermediate latitude reparametrization may shrink the tame radius of
the parametrizing sphere. Propagation to the physical width uses the reach
of the original cap. -/
noncomputable section
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry RoundBall Set Metric
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The closed smooth sublevel for the prescribed kernel and width is the
image of a smooth disk, up to one eighth of the physical cap reach. -/
theorem cap_sublevel_disk {s w σ : ℝ} (ht : F.IsTameBoundary s) (u : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i u) s)
    (hw : 0<w) (hws : w≤s/8) (hσ : 0<σ) (hσw : σ≤w/1024) :
    ∃ D : SmoothDiskEmbedding d, D.image=smoothDistanceSublevel (capImage F i u) w σ hσ := by
  obtain ⟨A,_,_,hA⟩ := cap_ambient_isotopy F i u ht
  let G := F.postcompose (A 1)
  let n := capAxis i u
  have hn : ‖n‖=1 := capAxis_norm i u
  let S := capImage F i u
  have hpatch : G.stereographicBoundaryParam n hn '' closedBall 0 1=S := by
    rw [G.image_stereographicBoundaryParam_closedBall]
    change (A 1 ∘ F.boundaryMap) '' _=_
    exact (image_image (A 1) F.boundaryMap _).symm.trans hA
  have hS : IsCompact S := hpatch ▸ (isCompact_closedBall (0:normalHyperplane n) 1).image
    (G.contDiff_stereographicBoundaryParam n hn).continuous
  have hne : S.Nonempty := hpatch ▸ ⟨_,0,by simp,rfl⟩
  have hreach := cap_reach F i ht u hΓ
  obtain ⟨N,r,hr,hc,hi⟩ := RoundShellStraightening.exists_injective_normal_tube G
  let R := min r s
  have hR : 0<R := lt_min hr ht.1
  have hRr : R≤r := min_le_left _ _
  have hRs : R≤s := min_le_right _ _
  have hiR := hi.mono (prod_mono_right (Ioo_subset_Ioo (neg_le_neg hRr) hRr))
  have hreachR : HasReach (G.stereographicBoundaryParam n hn '' closedBall 0 1) R := by
    rw [hpatch]
    exact fun z hz => hreach z (thickening_mono hRs S hz)
  obtain ⟨w₀,hw₀,_,hseed⟩ := G.exists_adaptive_patch_round_isotopy N n hn (hc.mono hRr) hiR hR hreachR
  let v := min w w₀
  have hv : 0<v := lt_min hw hw₀
  obtain ⟨η,hη,hηb,_,href⟩ := hseed v hv (min_le_right _ _)
    (min (σ/32) (v/32768)) (lt_min (by positivity) (by positivity))
  rw [hpatch] at href
  have hlevel := SmoothDistanceLevelShift.roundifiable_of_le hS hne s hreach hv
    (min_le_left _ _) hws hη (hηb.trans (min_le_right _ _)) href
  have hfinal := SmoothDistanceKernel.roundifiable hS hne s hreach hw hws hσ hσw hη
    (hηb.trans (min_le_left _ _)) hlevel
  obtain ⟨_,_,hround⟩ := hfinal
  obtain ⟨b,hb,_,H,_,_,_,hclosed,_,_⟩ := hround 1 zero_lt_one
  refine ⟨(SmoothDiskEmbedding.round (G.stereographicBoundaryParam n hn 0) b hb).postcompose (H 1).symm,?_⟩
  rw [SmoothDiskEmbedding.postcompose_image,SmoothDiskEmbedding.round_image,←hclosed]
  exact (H 1).symm_image_image _

private theorem sublevel_tame (D : SmoothDiskEmbedding d) {S : Set (Ambient d)}
    (hS : IsCompact S) {s w σ κ : ℝ} (hreach : HasReach S s)
    (hw : 0<w) (hws : w≤s/8) (hσ : 0<σ) (hσw : σ≤w/64)
    (hκ : 0<κ) (hκw : κ≤w/128) (him : D.image=smoothDistanceSublevel S w σ hσ) :
    D.IsTameBoundary κ := by
  have hreg := fun (x : Ambient d) (hx : smoothDistance S σ hσ x=w) =>
    smoothDistance_level_regular hS s hreach hw hws σ hσ hσw hx
  apply D.isTameBoundary_of_boundary_eq_level (contDiff_smoothDistance S σ hσ)
    (fun x hx => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hreg x hx).1)
    (D.boundaryMap_range_eq_frontier.trans (by
      rw [him]
      exact frontier_smoothDistanceSublevel hS s hreach hw hws σ hσ hσw)) hκ
  · intro x hx v
    have h := (fderiv ℝ (SmoothLevel.normal (smoothDistance S σ hσ)) x).le_opNorm v
    have h' := mul_le_mul_of_nonneg_right (hreg x hx).2.2 (norm_nonneg v)
    calc
      _ ≤ κ*((32/w)*‖v‖) := mul_le_mul_of_nonneg_left (h.trans h') hκ.le
      _ = (κ*32/w)*‖v‖ := by ring
      _ ≤ 1*‖v‖ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mpr (by linarith)) (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  · exact (smoothDistanceLevel_normalMap_injOn hS s hreach hw hws σ hσ hσw).mono
      (prod_mono_right (Ioo_subset_Ioo (neg_le_neg hκw) hκw))

/-- Both holes are actual smooth closed disks at a single site-free cutting
level. Their physical collars fit in the two separated input components. -/
theorem exists_cap_disk_pair {s a : ℝ} (ha : 0<a) (has : a≤s/4)
    (ht : F.IsTameBoundary s) (hΓ : ∀ u, HasReach (F.boundaryMap '' rim i u) s)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s≤dist p q)
    (sites : Set (Ambient d)) (hcount : sites.Countable) :
    ∃ w ∈ Ioo (a/4) (a/3), ∃ D : Bool → SmoothDiskEmbedding d,
      (∀ u, (D u).image = {x | QuarterNeighborhood.definingFunction (capImage F i u) a ha x≤w} ∧
        (D u).IsTameBoundary (a/512) ∧
        Disjoint (frontier (D u).image) sites ∧ HasReach (frontier (D u).image) (a/512) ∧
        cthickening (a/5) (capImage F i u) ⊆ (D u).image ∧
        thickening (a/4) (D u).image ⊆ thickening a (capImage F i u)) ∧
      ∀ x ∈ thickening (a/4) (D false).image, ∀ y ∈ thickening (a/4) (D true).image,
        s/2 < dist x y := by
  obtain ⟨w,hw,hbuffers⟩ := smooth_cap_buffers F i ha has ht hΓ sites hcount
  have hd (u : Bool) := cap_sublevel_disk F i ht u (hΓ u) (w:=w)
    (by linarith [hw.1]) (by linarith [hw.2]) (QuarterNeighborhood.radius_pos ha)
    (by unfold QuarterNeighborhood.radius; linarith [hw.1])
  choose D hD using hd
  refine ⟨w,hw,D,fun u => ?_,?_⟩
  · obtain ⟨_,_,hfree,hreach,_,hin,hout⟩ := hbuffers u
    have hc : IsCompact (capImage F i u) := by
      rw [←cap_stereographic F i u]
      exact (isCompact_closedBall _ _).image (F.contDiff_stereographicBoundaryParam _ _).continuous
    have hT := sublevel_tame (D u) hc (cap_reach F i ht u (hΓ u))
      (by linarith [hw.1] : 0<w) (by linarith [hw.2]) (QuarterNeighborhood.radius_pos ha)
      (by unfold QuarterNeighborhood.radius; linarith [hw.1])
      (by positivity : 0<a/512) (by linarith [hw.1]) (hD u)
    rw [hD u]
    exact ⟨rfl,hT,hfree,hreach,hin,hout⟩
  · intro x hx y hy
    rw [hD false] at hx
    rw [hD true] at hy
    have hxy := input_clearance F i hsep ((hbuffers false).2.2.2.2.2.2 hx)
      ((hbuffers true).2.2.2.2.2.2 hy)
    linarith

end ExtendibilityPaper.SectionNine.StandardMerging

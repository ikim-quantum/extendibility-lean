import ExtendibilityPaper.SectionNine.BridgeCappedDiskPlacement
import ExtendibilityPaper.SectionNine.BridgeSpineCompression

/-! Straightening a capped bridge: two disjoint smooth disk images in the
interior of a filled disk may be put in any prescribed position together. -/
noncomputable section
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
private abbrev unitChart : OpenPartialHomeomorph (Ambient d) (Ambient d) := .univUnitBall

/-- Move an embedded closed disk into the coordinates of an open ambient chart. -/
private theorem disk_in_chart (e : OpenPartialHomeomorph (Ambient d) (Ambient d))
    (smooth : ContDiffOn ℝ ∞ e e.source) (inverse : ContDiffOn ℝ ∞ e.symm e.target)
    (F : SmoothDiskEmbedding d) (inside : F.image ⊆ e.target) :
    ∃ L : SmoothDiskEmbedding d, L.image = e.symm '' F.image := by
  have hm (x : RoundBall.Source d) : F.map x ∈ e.target := inside ⟨x,rfl⟩
  have hs := inverse.contMDiffOn.comp_contMDiff F.map.contMDiff hm
  let L : SmoothDiskEmbedding d := {
    map := ⟨e.symm ∘ F.map,hs⟩
    injective := fun x y h => F.injective (e.symm.injOn (hm x) (hm y) h)
    differential_injective := by
      intro x
      have eq : e ∘ (e.symm ∘ F.map) = F.map := funext (fun y => e.right_inv (hm y))
      have hi := F.differential_injective x
      have der := (smooth.contDiffAt (e.open_source.mem_nhds (e.map_target (hm x)))).contMDiffAt
      rw [←eq,mfderiv_comp x (der.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))] at hi
      exact fun v w h => hi (congrArg (mfderiv (𝓡 d) (𝓡 d) e _) h) }
  exact ⟨L,range_comp e.symm F.map⟩

private theorem unit_ball_pair_placement (hd : 2≤d) (F G : Bool → SmoothDiskEmbedding d)
    (inside : ∀ i, (F i).image ⊆ ball 0 1) (inside' : ∀ i, (G i).image ⊆ ball 0 1)
    (apart : Disjoint (F false).image (F true).image) (apart' : Disjoint (G false).image (G true).image) :
    ∃ A : Ambient d ≃ₘ[ℝ] Ambient d, A '' closedBall 0 1 = closedBall 0 1 ∧
      ∀ i, A '' (F i).image=(G i).image := by
  let e := unitChart (d:=d)
  have se : ContDiffOn ℝ ∞ e e.source := OpenPartialHomeomorph.contDiff_univUnitBall.contDiffOn
  have si : ContDiffOn ℝ ∞ e.symm e.target := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
  choose L hL using fun i => disk_in_chart e se si (F i) (inside i)
  choose M hM using fun i => disk_in_chart e se si (G i) (inside' i)
  have apartLift {X Y : Set (Ambient d)} (hx : X ⊆ e.target) (hy : Y ⊆ e.target) (dis : Disjoint X Y) :
      Disjoint (e.symm '' X) (e.symm '' Y) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,xm,rfl⟩ ⟨y,ym,eq⟩
    exact disjoint_left.mp dis xm (e.symm.injOn (hy ym) (hx xm) eq ▸ ym)
  obtain ⟨D,K,hK,fix,first,last⟩ := supported_disk_pair_placement hd (L false) (L true) (M false) (M true)
    (by rw [hL,hL]; exact apartLift (inside _) (inside _) apart)
    (by rw [hM,hM]; exact apartLift (inside' _) (inside' _) apart')
  have both i : D '' (e.symm '' (F i).image) = e.symm '' (G i).image := by
    rw [← hL,← hM]; cases i <;> assumption
  have uk : K ⊆ e.source := subset_univ _
  let A := SmoothChartSupportedMotion.ambientDiffeomorph e D hK uk fix se si
  have outside (x : Ambient d) (hx : x ∉ ball 0 1) : A x=x := by
    apply SmoothChartSupportedMotion.ambientDiffeomorph_fixed
    rintro ⟨y,hy,rfl⟩; exact hx (e.map_source (uk hy))
  refine ⟨A,SmoothDiffeomorphMovingHoledBallImages.image_closedBall (fun _ : ℝ => A) 0 0 1 outside,?_⟩
  intro i
  have undo {X : Set (Ambient d)} (sub : X ⊆ e.target) : e '' (e.symm '' X)=X := by
    rw [image_image]; exact (image_congr fun x hx => e.right_inv (sub hx)).trans (image_id X)
  have track : A '' (F i).image=e '' (D '' (e.symm '' (F i).image)) := by
    conv_lhs => rw [← undo (inside i)]
    rw [← image_comp A e,← image_comp e D]
    exact image_congr fun x _ => SmoothChartSupportedMotion.ambientDiffeomorph_apply e D hK uk fix se si (mem_univ x)
  rw [track,both,undo (inside' i)]

private theorem normalize_body (B : SmoothDiskEmbedding d) :
    ∃ A : Ambient d ≃ₘ[ℝ] Ambient d, A '' B.image=closedBall 0 1 := by
  obtain ⟨_,_,_,J,_,_,_,_,eq,_⟩ := ((FilledDiskExterior.roundifiable B).change_center 0).exists_prescribed_radius zero_lt_one
  exact ⟨J 1,eq⟩

/-- A single global diffeomorphism matches both filled bodies and both labeled
caps. The only placement hypotheses are disjointness and strict containment. -/
theorem capped_pair_placement (hd : 2≤d) (B B' : SmoothDiskEmbedding d) (F G : Bool → SmoothDiskEmbedding d)
    (inside : ∀ i, (F i).image ⊆ interior B.image) (inside' : ∀ i, (G i).image ⊆ interior B'.image)
    (apart : Disjoint (F false).image (F true).image) (apart' : Disjoint (G false).image (G true).image) :
    ∃ A : Ambient d ≃ₘ[ℝ] Ambient d, A '' B.image=B'.image ∧ ∀ i, A '' (F i).image=(G i).image := by
  obtain ⟨J,p⟩ := normalize_body B
  obtain ⟨K,q⟩ := normalize_body B'
  have contain (B : SmoothDiskEmbedding d) (X : Set (Ambient d)) (A : Ambient d ≃ₘ[ℝ] Ambient d)
      (eq : A '' B.image=closedBall 0 1) (sub : X ⊆ interior B.image) : A '' X ⊆ ball 0 1 := by
    apply (image_mono sub).trans
    change A.toHomeomorph '' interior B.image ⊆ _
    rw [A.toHomeomorph.image_interior]; change interior (A '' B.image) ⊆ _
    rw [eq,interior_closedBall _ one_ne_zero]
  obtain ⟨D,body,caps⟩ := unit_ball_pair_placement hd (fun i => (F i).postcompose J) (fun i => (G i).postcompose K)
    (fun i => by rw [SmoothDiskEmbedding.postcompose_image]; exact contain B _ J p (inside i))
    (fun i => by rw [SmoothDiskEmbedding.postcompose_image]; exact contain B' _ K q (inside' i))
    (by
      simp only [SmoothDiskEmbedding.postcompose_image]
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
      exact disjoint_left.mp apart hx (J.injective h ▸ hy))
    (by
      simp only [SmoothDiskEmbedding.postcompose_image]
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
      exact disjoint_left.mp apart' hx (K.injective h ▸ hy))
  let A := (J.trans D).trans K.symm
  have move {X Y : Set (Ambient d)} (eq : D '' (J '' X)=K '' Y) : A '' X=Y := by
    change (K.symm ∘ D ∘ J) '' X=Y
    rw [image_comp,image_comp,eq,←image_comp]
    exact (show K.symm ∘ K=id from funext K.symm_apply_apply) ▸ image_id Y
  refine ⟨A,move (by rw [p,q,body]),fun i => move ?_⟩
  simpa only [SmoothDiskEmbedding.postcompose_image] using caps i
end ExtendibilityPaper.SectionNine.BridgeSpine

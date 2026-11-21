import ExtendibilityPaper.SectionNine.FilledDiskExterior
import ExtendibilityPaper.SectionNine.FiberDiskContraction
import ExtendibilityPaper.SectionNine.RoundShellStraighteningRetraction
import ExtendibilityPaper.Geometry.SmoothDiskAmbientDiffeomorph
import ExtendibilityPaper.Geometry.SmoothDiskRegularClosed
import ExtendibilityPaper.Geometry.SmoothDiskLinking
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A small inward motion of the marked sphere extends to a compactly
supported ambient isotopy. The moved filled disk is determined by its
parametrized sphere and hence agrees with the strict material subdisk. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped Manifold ContDiff NNReal Pointwise unitInterval
namespace ExtendibilityPaper.SectionNine.FilledDiskExterior
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem eventually_lipschitz_slice {v : ℝ → Ambient d → Ambient d}
    (hv : ContDiff ℝ ∞ (Function.uncurry v)) (hzero : ∀ x, v 0 x=0)
    {K : Set (Ambient d)} (hK : IsCompact K) (hfix : ∀ t x, x∉K → v t x=0) :
    ∀ᶠ t in 𝓝 (0:ℝ), LipschitzWith (1/2 : ℝ≥0) (v t) := by
  let D (p : ℝ × Ambient d) := fderiv ℝ (v p.1) p.2
  have hfamily : ContDiff ℝ ∞ (fun q : (ℝ×Ambient d)×Ambient d => v q.1.1 q.2) :=
    hv.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hD : ContDiff ℝ 0 D := hfamily.fderiv contDiff_snd (by simp)
  let W := {p : ℝ×Ambient d | ‖D p‖ < 1/2}
  have hW : IsOpen W := isOpen_lt hD.continuous.norm continuous_const
  have hbase : ({0} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    obtain rfl : t=0 := ht
    change ‖fderiv ℝ (v 0) x‖<1/2
    rw [funext hzero]
    simp
  obtain ⟨U,V,hU,_,ht,hx,hUV⟩ := generalized_tube_lemma isCompact_singleton hK hW hbase
  filter_upwards [hU.mem_nhds (ht (mem_singleton (0:ℝ)))] with t htU
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    ((hv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
  intro x
  change ‖fderiv ℝ (v t) x‖₊ ≤ 1/2
  by_cases h : x∈K
  · exact (show ‖D (t,x)‖<1/2 from hUV ⟨htU,hx h⟩).le
  · have heq : v t =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h] with y hy
      exact hfix t y hy
    rw [heq.fderiv_eq (𝕜 := ℝ)]
    simp

omit [NeZero d] in
private theorem small_slice {v : ℝ → Ambient d → Ambient d}
    (hv : ContDiff ℝ ∞ (Function.uncurry v)) (hzero : ∀ x, v 0 x=0)
    {K : Set (Ambient d)} (hK : IsCompact K) (hfix : ∀ t x, x∉K → v t x=0) :
    ∃ t>0, LipschitzWith (1/2 : ℝ≥0) (v t) := by
  have h := (eventually_lipschitz_slice hv hzero hK hfix).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  exact (hpos.and h).exists

private def scaleAt (t : ℝ) : I :=
  ⟨(1+t^2)⁻¹,(inv_pos.mpr (by positivity)).le,(inv_le_one₀ (by positivity)).mpr (by nlinarith [sq_nonneg t])⟩

private theorem smooth_scaleAt : ContDiff ℝ ∞ (fun t => (scaleAt t).val) :=
  (contDiff_const.add (contDiff_id.pow 2)).inv (fun _ => by positivity)

private theorem scaleAt_pos (t : ℝ) : 0<(scaleAt t).val := inv_pos.mpr (by positivity)

private def movingSphere (F : SmoothDiskEmbedding d) (t : ℝ) (n : RoundBall.Boundary d) :=
  F.map (BridgeDisk.shrinkSource (scaleAt t) (RoundBall.boundaryInclusion d n))

private theorem smooth_movingSphere (F : SmoothDiskEmbedding d) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d-1))) (𝓡 d) ∞ (Function.uncurry (movingSphere F)) := by
  apply F.map.contMDiff.comp
  apply (RoundBall.contMDiff_iff_coe d).mpr
  exact (smooth_scaleAt.contMDiff.comp contMDiff_fst).smul
    ((RoundBall.contMDiff_boundary_coe d).comp contMDiff_snd)

private theorem movingSphere_zero (F : SmoothDiskEmbedding d) (n : RoundBall.Boundary d) :
    movingSphere F 0 n = F.boundaryMap n := by
  apply congrArg F.map
  apply Subtype.ext
  change (1+(0:ℝ)^2)⁻¹ • (n:Ambient d) = n.val
  simp

/-- A smooth boundary projection over a physical neighborhood suffices
to realize one nonzero material contraction by a supported ambient isotopy. -/
theorem exists_inward_motion (F : SmoothDiskEmbedding d)
    (U : Set (Ambient d)) (π : Ambient d → RoundBall.Boundary d)
    (hU : IsOpen U) (hBU : range F.boundaryMap ⊆ U)
    (hπ : ContMDiffOn (𝓡 d) (𝓡 (d-1)) ∞ π U)
    (hπb : ∀ n, π (F.boundaryMap n)=n) :
    ∃ (s : I) (hs : 0<s.val), s.val<1 ∧ ∃ K : Set (Ambient d), IsCompact K ∧
      ∃ J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d,
        ContDiff ℝ ∞ (fun p : ℝ×Ambient d => J p.1 p.2) ∧
        (∀ x,J 0 x=x) ∧ (∀ t x, x∉K → J t x=x) ∧
        ∀ n, J 1 (F.boundaryMap n)=(BridgeDisk.shrink F s hs).boundaryMap n := by
  let S := range F.boundaryMap
  obtain ⟨δ,hδ,hK⟩ := F.isCompact_boundary.exists_cthickening_subset_open hU hBU
  let K := cthickening δ S
  have hc : IsCompact K := F.isCompact_boundary.cthickening
  have hsub : S ⊆ interior K := interior_maximal (thickening_subset_cthickening δ S) isOpen_thickening
    |>.trans' (self_subset_thickening hδ _)
  obtain ⟨χ,hχ,hχout,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 d)
    (n:=⊤) F.isCompact_boundary.isClosed hsub
  let v (t : ℝ) (x : Ambient d) := χ x • (movingSphere F t (π x)-F.boundaryMap (π x))
  have hfix (t : ℝ) (x : Ambient d) (hx : x∉K) : v t x=0 := by simp [v,hχout x hx]
  have hv : ContDiff ℝ ∞ (Function.uncurry v) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hx : p.2∈U
    · have hsnd : ContMDiffAt 𝓘(ℝ,ℝ×Ambient d) (𝓡 d) ∞ Prod.snd p := contDiff_snd.contMDiff.contMDiffAt
      have hfst : ContMDiffAt 𝓘(ℝ,ℝ×Ambient d) 𝓘(ℝ,ℝ) ∞ Prod.fst p := contDiff_fst.contMDiff.contMDiffAt
      have hπx := (hπ.contMDiffAt (hU.mem_nhds hx)).comp p hsnd
      apply ContMDiffAt.contDiffAt
      exact (χ.contMDiff.contMDiffAt.comp p hsnd).smul
        (((smooth_movingSphere F).contMDiffAt.comp p (hfst.prodMk hπx)).sub
          (F.boundaryMap.contMDiff.contMDiffAt.comp p hπx))
    · have hpc : p∈Prod.snd ⁻¹' Kᶜ := fun h => hx (hK h)
      apply (contDiffAt_const (c := (0 : Ambient d))).congr_of_eventuallyEq
      filter_upwards [(hc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hpc] with q hq
      exact hfix q.1 q.2 hq
  obtain ⟨t,ht,hlip⟩ := small_slice hv (fun x => by simp [v,movingSphere_zero]) hc hfix
  let g (x : Ambient d) := x+v t x
  have hg : ContDiff ℝ ∞ g := contDiff_id.add (hv.comp (contDiff_const.prodMk contDiff_id))
  have hgLip : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x) := by simpa [g] using hlip
  obtain ⟨J,hJ,_,hJ0,hJ1,hJfix⟩ := SmoothNearIdentityIsotopy.exists_isotopy g
    (by norm_num : (1/2 : ℝ≥0)<1) hgLip hg
  refine ⟨scaleAt t,scaleAt_pos t,(inv_lt_one₀ (by positivity)).mpr (by nlinarith [sq_pos_of_pos ht]),
    K,hc,J,hJ,hJ0,fun u x hx => hJfix u x (by simp [g,hfix t x hx]),?_⟩
  intro n
  rw [hJ1]
  have hχb : χ (F.boundaryMap n)=1 := hχ.self_of_nhdsSet _ ⟨n,rfl⟩
  simp only [g,v,hχb,hπb,one_smul,add_sub_cancel,movingSphere]
  simpa only [add_comm (F.boundaryMap n),sub_add_cancel] using
    (show F.map (BridgeDisk.shrinkSource (scaleAt t) (RoundBall.boundaryInclusion d n)) =
      (BridgeDisk.shrink F (scaleAt t) (scaleAt_pos t)).boundaryMap n from rfl)

private theorem shrink_images (F : SmoothDiskEmbedding d) (s : I) (hs : 0<s.val) :
    (BridgeDisk.shrink F s hs).image=F.ambientMap '' closedBall 0 s.val ∧
      interior (BridgeDisk.shrink F s hs).image=F.ambientMap '' ball 0 s.val := by
  let G := BridgeDisk.shrink F s hs
  have himg (V : Set (Ambient d)) (hV : V⊆closedBall 0 1) :
      G.ambientMap '' V=F.ambientMap '' (s.val • V) := by
    rw [← image_smul, image_image]
    apply image_congr
    intro x hx
    rw [G.ambientMap_of_mem (hV hx)]
    exact (F.ambientMap_coe (BridgeDisk.shrinkSource s ⟨x,hV hx⟩)).symm
  constructor
  · rw [←G.ambientMap_image_closedBall,himg _ (Subset.refl _),smul_unitClosedBall_of_nonneg s.property.1]
  · rw [←G.ambientMap_image_ball,himg _ ball_subset_closedBall,smul_unitBall_of_pos hs]

/-- The filled side is determined by the *parametrized* sphere. This uses
the proved homotopy-interior characterization and regular closedness. -/
private theorem same_image_of_boundary (F G : SmoothDiskEmbedding d)
    (h : ∀ n,F.boundaryMap n=G.boundaryMap n) : F.image=G.image := by
  have hb : F.boundaryContinuous=G.boundaryContinuous := ContinuousMap.ext h
  rw [← F.closure_interior_image, ← G.closure_interior_image,
    F.interior_image_eq_homotopyInterior, G.interior_image_eq_homotopyInterior,hb]

/-- Starting from a boundary projection on an open neighborhood, roundify
the entire closed disk and its actual interior by a smooth ambient isotopy. -/
theorem roundifiable_of_boundary_retraction (F : SmoothDiskEmbedding d)
    (U : Set (Ambient d)) (π : Ambient d → RoundBall.Boundary d)
    (hU : IsOpen U) (hBU : range F.boundaryMap ⊆ U)
    (hπ : ContMDiffOn (𝓡 d) (𝓡 (d-1)) ∞ π U)
    (hπb : ∀ n, π (F.boundaryMap n)=n) :
    SmoothRoundIsotopy.Roundifiable F.image (interior F.image) (F.ambientMap 0) := by
  obtain ⟨s,hs,hs₁,K,hK,J,hJ,hJ0,hJfix,hb⟩ := exists_inward_motion F U π hU hBU hπ hπb
  let G := BridgeDisk.shrink F s hs
  have himage : J 1 '' F.image = G.image :=
    (F.postcompose_image (J 1)).symm.trans (same_image_of_boundary (F.postcompose (J 1)) G hb)
  have hinterior := congrArg interior himage
  change interior ((J 1).toHomeomorph '' F.image) = interior G.image at hinterior
  rw [←(J 1).toHomeomorph.image_interior] at hinterior
  obtain ⟨hG,hGO⟩ := shrink_images F s hs
  have hr := roundifiable_subdisk F hs hs₁
  change G.image=_ at hG
  change interior G.image=_ at hGO
  rw [←hG,←hGO] at hr
  apply SmoothRoundIsotopy.of_image hr (fun t => (J t).symm)
    (SmoothDiffeomorphFamilyInverse.contDiff_inverse_family J hJ)
  · intro x; apply (J 0).injective
    change J 0 ((J 0).symm x)=J 0 x
    rw [Diffeomorph.apply_symm_apply,hJ0]
  · exact hK
  · intro t x hx; apply (J t).injective
    change J t ((J t).symm x)=J t x
    rw [Diffeomorph.apply_symm_apply,hJfix t x hx]
  · rw [←himage,image_image]
    simp
  · rw [←hinterior,image_image]
    simp

/-- Any smoothly embedded closed disk in Euclidean space admits a
compactly supported smooth ambient isotopy onto an arbitrarily small round
disk. The center is the image of the material center. -/
theorem roundifiable (F : SmoothDiskEmbedding d) :
    SmoothRoundIsotopy.Roundifiable F.image (interior F.image) (F.ambientMap 0) := by
  obtain ⟨U,π,hU,hBU,hπ,hπb⟩ := RoundShellStraightening.exists_smooth_boundary_retraction F
  exact roundifiable_of_boundary_retraction F U π hU hBU hπ hπb

end ExtendibilityPaper.SectionNine.FilledDiskExterior

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_inward_motion,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.roundifiable_of_boundary_retraction,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.roundifiable] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

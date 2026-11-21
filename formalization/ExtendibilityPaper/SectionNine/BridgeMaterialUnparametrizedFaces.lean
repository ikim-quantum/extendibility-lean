import ExtendibilityPaper.SectionNine.BridgeMaterialEndParameters
import ExtendibilityPaper.SectionNine.BridgeDiskHomeomorphismRim

/-! For the topological classification it suffices that the attaching
disks in the ends are smooth as unparametrized sets. The identification
used by the material tube need only be continuous. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
variable {f a h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
local notation "D" => RoundBall.Source m
local notation "V" => Ambient (m+1)

/-- Disk coordinates with the same image differ by a homeomorphism of their
domains. Equality of the two marked rims then follows from the topology. -/
private theorem match_same_disk {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (a h : D → Y) (ca : Continuous a) (ch : Continuous h) (ia : Injective a)
    (ih : Injective h) (same : range a = range h) :
    ∃ u : D ≃ₜ D, ∀ x, a x = h (u x) := by
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A := (ca.isClosedEmbedding ia).isEmbedding.toHomeomorph
  let H := (ch.isClosedEmbedding ih).isEmbedding.toHomeomorph
  let u := (A.trans (Homeomorph.setCongr same)).trans H.symm
  refine ⟨u,fun x => ?_⟩
  exact congrArg Subtype.val (H.apply_symm_apply ((Homeomorph.setCongr same) (A x))).symm

omit [NeZero m] in
theorem PiecePresentation.continuous_end_face {X : Bool → SmoothDiskEmbedding (m+1)}
    (P : PiecePresentation f a X W) (i : Bool) (cf : Continuous (f i)) : Continuous (a i) := by
  let k := P.mid ∘ RoundBall.boundaryInclusion (m+1) ∘ f i
  have ck : Continuous k := P.continuous_mid.comp ((RoundBall.contMDiff_boundaryInclusion _).continuous.comp cf)
  have hits (x : D) : k x ∈ P.ann i := (P.meet i _).mpr ⟨x,rfl⟩
  apply IsInducing.subtypeVal.continuous_iff.mpr
  have eq : Subtype.val ∘ a i = P.coord i ∘ k := funext (fun x => (P.face i x).symm)
  rw [eq]
  exact (P.continuousOn_coord i).comp_continuous ck hits

theorem PiecePresentation.same_end_face_sets
    (P : PiecePresentation f a (fun _ => refModelHole m) W)
    (cf : ∀ i, Continuous (f i)) (ifc : ∀ i, Injective (f i))
    (smooth : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (h i)) (inj : ∀ i, Injective (h i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (h i) x))
    (same : ∀ i, range (a i) = range (h i)) :
    ∃ (L : Bool → V ≃ₜ V) (Q : PiecePresentation f h (fun _ => refModelHole m) W),
      (∀ i x, ‖L i x‖=‖x‖) ∧ Q.mid = P.mid ∧ Q.ann = P.ann ∧
      (∀ i, Q.coord i = L i ∘ P.coord i) ∧
      ∀ i r, Q.ann i ∩ (fun x => ‖Q.coord i x‖) ⁻¹' r = P.ann i ∩ (fun x => ‖P.coord i x‖) ⁻¹' r := by
  choose u hu using fun i => match_same_disk (a i) (h i) (P.continuous_end_face i (cf i))
    (smooth i).continuous (P.injective_end ifc i) (inj i) (same i)
  have eq : a = fun i x => h i (u i x) := funext (fun i => funext (hu i))
  subst a
  exact PiecePresentation.normalize_end_parameters u (fun i => CapHandle.disk_homeomorph_rim (u i))
    P smooth inj regular

/-- Actual material source, with both outer labels. The input face maps of
the ends need no differentiability in the tube parameters; their images
must be smooth embedded disks. The material tube map itself is continuous. -/
theorem unparametrized_material_topology [T2Space W]
    (P : PiecePresentation f a (fun _ => refModelHole m) W)
    (smooth : ∀ v ∈ [f,h], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (v i))
    (inj : ∀ v ∈ [f,h], ∀ i, Injective (v i))
    (regular : ∀ v ∈ [f,h], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (v i) x))
    (same : ∀ i, range (a i) = range (h i)) :
    ∃ j : W → V, IsEmbedding j ∧ range j = closedBall (0:V) 1 \
      (interior (refPhysicalHole m false).image ∪ interior (refPhysicalHole m true).image) ∧
      (∀ i, j '' (P.ann i ∩ (fun x => ‖P.coord i x‖) ⁻¹' {(1/2:ℝ)}) =
        frontier (refPhysicalHole m i).image) ∧
      j '' range P.mid = ThreeDiskReference.mid (refPole m).val := by
  obtain ⟨L,Q,norm,mid,ann,coords,layers⟩ := P.same_end_face_sets (fun i => (smooth f (by simp) i).continuous)
    (inj f (by simp)) (smooth h (by simp)) (inj h (by simp)) (regular h (by simp)) same
  let X := fun _ : Bool => refModelHole m
  obtain ⟨A,-,-,emb,body,bdy,-,middle,_⟩ := punctured_attachment_presentation f h smooth inj regular
    Q.disjoint_faces X (fun _ => refModelHole_inside)
  letI : T2Space (Attachment f h) := A.isEmbedding_ballPoint.t2Space
  let E := Q.homeomorph (inj f (by simp)) (fun _ => refModelHole_inside)
  refine ⟨A.ballPoint ∘ Q.point,A.isEmbedding_ballPoint.comp (Q.isClosedEmbedding_point (inj f (by simp))).isEmbedding,?_,?_,?_⟩
  · have eq : A.ballPoint ∘ Q.point = A.puncturedPoint X ∘ E := rfl
    rw [eq,E.surjective.range_comp,body,SmoothDiskEmbedding.round_image]
  · intro i
    have b : frontier (refModelHole m).image = sphere (0:V) (1/2) := by
      rw [refModelHole,SmoothDiskEmbedding.round_image,frontier_closedBall _ (by norm_num : (1/2:ℝ)≠0)]
    have lab : Q.ann i ∩ Q.coord i ⁻¹' frontier (refModelHole m).image =
        P.ann i ∩ (fun x => ‖P.coord i x‖) ⁻¹' {(1/2:ℝ)} := by
      rw [←layers i {(1/2:ℝ)},b]
      ext x
      exact and_congr_right (fun _ => mem_sphere_zero_iff_norm)
    rw [←lab,image_comp,Q.image_label (fun _ => refModelHole_inside)]
    exact bdy i
  · rw [←mid,image_comp,Q.image_mid]
    exact middle

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.unparametrized_material_topology do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"

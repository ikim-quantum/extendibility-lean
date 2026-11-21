import ExtendibilityPaper.SectionNine.BridgeParametrizedFacePair
import ExtendibilityPaper.SectionNine.BridgeOpenHemisphereCharts
import ExtendibilityPaper.SectionNine.BridgeCapMatchedAttachment

/-! Simultaneous matching of the parametrized attaching faces of three disks.

The middle disk has two disjoint marked faces. Each of the two end disks
has one. A single diffeomorphism of the middle disk matches its two
faces up to orthogonal changes of parameter. The diffeomorphism of
each end disk can be chosen to realize exactly the same parameter change
on its side of the attachment. Both equations hold on product collars.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-- A middle disk with two arbitrary labeled disjoint parametrized boundary
disks can be matched to any other. -/
theorem match_parametrized_face_pairs (f g : Bool → RoundBall.Source m → S)
    (sf : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (injf : ∀ i, Injective (f i))
    (regf : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (sg : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (g i)) (injg : ∀ i, Injective (g i))
    (regg : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (g i) x))
    (apartg : Disjoint (range (g false)) (range (g true))) :
    ∃ (A : V ≃ₘ[ℝ] V) (O : Bool → E ≃ₗᵢ[ℝ] E),
      (∀ x, ‖A x‖ = ‖x‖) ∧ EqOn A id (closedBall 0 (1/2)) ∧
      ∀ i x (r : ℝ), 3/4 ≤ r →
        A (r • (f i x).val) = r • (g i (faceParameter (O i) x)).val := by
  let p := RoundBall.boundaryBasepoint (m+1)
  obtain ⟨e,_,all,se,si,disj,caps,_⟩ := exists_open_hemisphere_charts p
  exact match_parametrized_faces_in_charts f g sf injf regf apartf sg injg regg apartg p e
    (fun i => caps i (1/2) (by norm_num) (by norm_num)) all se
    (fun i => (si i).contMDiffOn) disj

/-- Each filled end can absorb any prescribed orthogonal parameter change,
including a reflection. -/
theorem match_single_face_with_parameter (f g : RoundBall.Source m → S)
    (sf : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (injf : Injective f)
    (regf : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x))
    (sg : ContMDiff (𝓡∂ m) (𝓡 m) ∞ g) (injg : Injective g)
    (regg : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) g x))
    (O : E ≃ₗᵢ[ℝ] E) :
    ∃ A : V ≃ₘ[ℝ] V, (∀ x, ‖A x‖ = ‖x‖) ∧
      ∀ x (r : ℝ), 3/4 ≤ r → A (r • (f x).val) = r • (g (faceParameter O x)).val := by
  let p := RoundBall.boundaryBasepoint (m+1)
  obtain ⟨A,normA,placeA⟩ := match_attaching_face f sf injf regf p
  obtain ⟨B,normB,placeB⟩ := match_attaching_face g sg injg regg p
  obtain ⟨R,hR⟩ := match_cap_frames p p O
  refine ⟨(A.trans R.toContinuousLinearEquiv.toDiffeomorph).trans B.symm,?_,?_⟩
  · intro x
    change ‖B.symm (R (A x))‖ = ‖x‖
    rw [←normB (B.symm _),B.apply_symm_apply,R.norm_map,normA]
  · intro x r hr
    apply B.injective
    change B (B.symm (R (A (r • (f x).val)))) = B (r • (g (faceParameter O x)).val)
    rw [B.apply_symm_apply,placeA x hr,placeB _ hr,map_smul,hR,map_smul]
    rfl

/-- Four attaching maps, with no relative framing condition: a map on the
middle disk and a map on each filled end induce identical changes of face
parameter on both sides of each gluing. -/
theorem match_attachment_diagrams
    (f g h k : Bool → RoundBall.Source m → S)
    (smooth : ∀ u ∈ [f,g,h,k], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i))
    (inj : ∀ u ∈ [f,g,h,k], ∀ i, Injective (u i))
    (reg : ∀ u ∈ [f,g,h,k], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (apartg : Disjoint (range (g false)) (range (g true))) :
    ∃ (A : V ≃ₘ[ℝ] V) (B : Bool → V ≃ₘ[ℝ] V) (O : Bool → E ≃ₗᵢ[ℝ] E),
      (∀ x, ‖A x‖ = ‖x‖) ∧ (∀ i x, ‖B i x‖ = ‖x‖) ∧
      ∀ i x (r : ℝ), 3/4 ≤ r →
        A (r • (f i x).val) = r • (g i (faceParameter (O i) x)).val ∧
        B i (r • (h i x).val) = r • (k i (faceParameter (O i) x)).val := by
  obtain ⟨A,O,normA,_,placeA⟩ := match_parametrized_face_pairs f g
    (smooth _ (by simp)) (inj _ (by simp)) (reg _ (by simp)) apartf
    (smooth _ (by simp)) (inj _ (by simp)) (reg _ (by simp)) apartg
  choose B normB placeB using fun i => match_single_face_with_parameter (h i) (k i)
    (smooth h (by simp) i) (inj h (by simp) i) (reg h (by simp) i)
    (smooth k (by simp) i) (inj k (by simp) i) (reg k (by simp) i) (O i)
  exact ⟨A,B,O,normA,normB,fun i x r hr => ⟨placeA i x r hr,placeB i x r hr⟩⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.match_attachment_diagrams] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.match_attachment_diagrams

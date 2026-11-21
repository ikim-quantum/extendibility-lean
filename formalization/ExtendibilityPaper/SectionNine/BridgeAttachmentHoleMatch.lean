import ExtendibilityPaper.SectionNine.BridgeAttachmentDiagramMatch

/-! Matching the attaching diagram while retaining both holes of the bridge.

The change of coordinates on a filled end can take an arbitrary smooth
interior hole to another one without changing its action near the
attaching face. This recovers the original annular pieces and their
labeled boundary components after the disk diagrams have been matched.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry

private theorem compact_inside_radius {d : ℕ} {K : Set (Ambient d)}
    (hc : IsCompact K) (inside : K ⊆ ball 0 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ K ⊆ ball 0 t := by
  by_cases ne : K.Nonempty
  · obtain ⟨q,hq,largest⟩ := hc.exists_isMaxOn ne continuous_norm.continuousOn
    have small := mem_ball_zero_iff.mp (inside hq)
    refine ⟨(‖q‖+1)/2,by positivity,by linarith,fun x hx => mem_ball_zero_iff.mpr ?_⟩
    exact (largest hx).trans_lt (by linarith)
  · exact ⟨1/2,by norm_num,by norm_num,fun _ hx => (ne ⟨_,hx⟩).elim⟩

section Hole
variable {d : ℕ} [NeZero d]
local notation "V" => Ambient d

/-- A diffeomorphism that straightens a strictly interior hole, supported
away from a whole collar of the boundary of its containing ball. -/
private theorem straighten_hole (F : SmoothDiskEmbedding d) (inside : F.image ⊆ ball 0 1) :
    ∃ (A : V ≃ₘ[ℝ] V) (t : ℝ), 0 < t ∧ t < 1 ∧
      (∀ x, t ≤ ‖x‖ → A x = x) ∧ A '' F.image = closedBall 0 (1/2) := by
  obtain ⟨H,K,hK,small,_,_,fix,hit⟩ := confined_rounding F (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1/2:ℝ) < 1) inside
  obtain ⟨t,ht,lt,sub⟩ := compact_inside_radius hK small
  exact ⟨H 1,t,ht,lt,fun x hx => fix 1 x (fun h => (mem_ball_zero_iff.mp (sub h)).not_ge hx),hit⟩

/-- Change a filled-end match in its interior so that it sends the
specified hole, annulus and marked hole boundary to their counterparts.
The old map is unchanged on a neighborhood of the whole attaching sphere. -/
theorem match_interior_hole (F G : SmoothDiskEmbedding d)
    (insideF : F.image ⊆ ball 0 1) (insideG : G.image ⊆ ball 0 1)
    (B : V ≃ₘ[ℝ] V) (normB : ∀ x, ‖B x‖ = ‖x‖) :
    ∃ (C : V ≃ₘ[ℝ] V) (t : ℝ), 0 < t ∧ t < 1 ∧
      (∀ x, t ≤ ‖x‖ → C x = B x) ∧ C '' F.image = G.image ∧
      C '' (closedBall 0 1 \ interior F.image) = closedBall 0 1 \ interior G.image ∧
      C '' frontier F.image = frontier G.image := by
  obtain ⟨J,a,ha,la,fixedJ,JF⟩ := straighten_hole F insideF
  obtain ⟨K,b,hb,lb,fixedK,KG⟩ := straighten_hole G insideG
  let C := (J.trans B).trans K.symm
  let t := max a b
  have lt : t < 1 := max_lt la lb
  have agree (x : V) (h : t ≤ ‖x‖) : C x = B x := by
    change K.symm (B (J x)) = B x
    rw [fixedJ x ((le_max_left a b).trans h)]
    exact K.injective ((K.apply_symm_apply _).trans (fixedK (B x) (by rw [normB]; exact (le_max_right a b).trans h)).symm)
  have ballB (R : ℝ) : B '' closedBall 0 R = closedBall 0 R := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa only [mem_closedBall_zero_iff,normB] using hx
    · intro hy
      exact ⟨B.symm y,mem_closedBall_zero_iff.mpr (by
        rw [←normB (B.symm y),B.apply_symm_apply]; exact mem_closedBall_zero_iff.mp hy),B.apply_symm_apply y⟩
  have holes : C '' F.image = G.image := by
    change (K.symm ∘ B ∘ J) '' F.image = G.image
    rw [image_comp,image_comp,JF,ballB,←KG]
    exact K.toEquiv.symm_image_image _
  have ballC : C '' closedBall 0 1 = closedBall 0 1 := by
    have outside : C '' (closedBall 0 1)ᶜ = B '' (closedBall 0 1)ᶜ :=
      image_congr (fun x hx => agree x (lt.le.trans (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))).le))
    have cBij : Bijective (C : V → V) := C.bijective
    have bBij : Bijective (B : V → V) := B.bijective
    rw [image_compl_eq cBij,image_compl_eq bBij,ballB] at outside
    exact compl_injective outside
  have inG : C '' interior F.image = interior G.image := by
    change C.toHomeomorph '' interior F.image = _
    rw [C.toHomeomorph.image_interior]
    exact congrArg interior holes
  have frG : C '' frontier F.image = frontier G.image := by
    change C.toHomeomorph '' frontier F.image = _
    rw [C.toHomeomorph.image_frontier]
    exact congrArg frontier holes
  refine ⟨C,t,ha.trans_le (le_max_left a b),lt,agree,holes,?_,frG⟩
  have cInj : Injective (C : V → V) := C.injective
  rw [image_sdiff cInj,ballC,inG]

end Hole

section Diagram
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-- The original annular pieces, their marked outer boundaries (the
boundaries of the holes in the capped model), and both attaching maps
are matched simultaneously by three diffeomorphisms. -/
theorem match_punctured_attachment_diagrams (f g h k : Bool → RoundBall.Source m → S)
    (smooth : ∀ u ∈ [f,g,h,k], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (u i))
    (inj : ∀ u ∈ [f,g,h,k], ∀ i, Injective (u i))
    (reg : ∀ u ∈ [f,g,h,k], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (u i) x))
    (apartf : Disjoint (range (f false)) (range (f true)))
    (apartg : Disjoint (range (g false)) (range (g true)))
    (F G : Bool → SmoothDiskEmbedding (m+1))
    (insideF : ∀ i, (F i).image ⊆ ball 0 1) (insideG : ∀ i, (G i).image ⊆ ball 0 1) :
    ∃ (A : V ≃ₘ[ℝ] V) (C : Bool → V ≃ₘ[ℝ] V) (O : Bool → E ≃ₗᵢ[ℝ] E) (t : ℝ),
      0 < t ∧ t < 1 ∧ (∀ z, ‖A z‖ = ‖z‖) ∧
      (∀ i, C i '' (closedBall 0 1 \ interior (F i).image) = closedBall 0 1 \ interior (G i).image ∧
        C i '' frontier (F i).image = frontier (G i).image) ∧
      ∀ i x (r : ℝ), t ≤ r →
        A (r • (f i x).val) = r • (g i (faceParameter (O i) x)).val ∧
        C i (r • (h i x).val) = r • (k i (faceParameter (O i) x)).val := by
  obtain ⟨A,B,O,normA,normB,place⟩ :=
    match_attachment_diagrams f g h k smooth inj reg apartf apartg
  choose C u pos small eq _ annulus label using fun i =>
    match_interior_hole (F i) (G i) (insideF i) (insideG i) (B i) (normB i)
  let t := max (3/4 : ℝ) (max (u false) (u true))
  have tpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) (le_max_left ..)
  have tsmall : t < 1 := max_lt (by norm_num) (max_lt (small false) (small true))
  refine ⟨A,C,O,t,tpos,tsmall,normA,fun i => ⟨annulus i,label i⟩,?_⟩
  intro i x r hr
  obtain ⟨left,right⟩ := place i x r ((le_max_left ..).trans hr)
  have fit : u i ≤ max (u false) (u true) := by
    cases i
    · exact le_max_left ..
    · exact le_max_right ..
  refine ⟨left,(eq i _ ?_).trans right⟩
  rw [norm_smul,Real.norm_of_nonneg (tpos.le.trans hr),
    mem_sphere_zero_iff_norm.mp (h i x).property,mul_one]
  exact fit.trans ((le_max_right ..).trans hr)

end Diagram
end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.match_punctured_attachment_diagrams] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"

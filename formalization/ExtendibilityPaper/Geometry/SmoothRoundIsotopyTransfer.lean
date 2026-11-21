import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-! # Transfer of exact supported roundification

The enclosing support ball precedes every requested final radius. An actual
compactly supported smooth motion transfers this property to its image by
composing its inverse with the original roundification. No inverse-family
regularity, new deformation, or compatibility of quantum states is assumed.
-/
noncomputable section
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothRoundIsotopy
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact simultaneous roundification of a closed body and its specified
open interior, with one exterior support radius chosen before the final size. -/
def Roundifiable (S O:Set E) (c:E) : Prop :=
  ∃ B:ℝ, 0<B ∧ ∀ ε:ℝ, 0<ε →
    ∃ r:ℝ, 0<r ∧ r<ε ∧ ∃ H:ℝ→E ≃ₘ[ℝ] E,
      ContDiff ℝ ∞ (fun p:ℝ×E=>H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p:ℝ×E=>(H p.1).symm p.2) ∧
      (∀x,H 0 x=x) ∧ H 1 '' S=closedBall c r ∧ H 1 '' O=ball c r ∧
      (∀u x,x∉ball c B→H u x=x)

variable [FiniteDimensional ℝ E]

/-- The same center and exact closed/strict images survive an actual
compactly supported smooth change of the body. -/
theorem of_image {S O T V K:Set E} {c:E} (hround:Roundifiable S O c)
    (I:ℝ→E ≃ₘ[ℝ] E) (hI:ContDiff ℝ ∞ (fun p:ℝ×E=>I p.1 p.2))
    (hI0:∀x,I 0 x=x) (hK:IsCompact K)
    (hfix:∀u x,x∉K→I u x=x) (hS:I 1 '' S=T) (hO:I 1 '' O=V) :
    Roundifiable T V c := by
  obtain ⟨B,hB,hround⟩:=hround
  obtain ⟨b,hb,hcover⟩:=hK.isBounded.subset_ball_lt 0 c
  have hIi:=SmoothDiffeomorphFamilyInverse.contDiff_inverse_family I hI
  refine ⟨max B b,hB.trans_le (le_max_left _ _),?_⟩
  intro ε hε
  obtain ⟨r,hr,hrε,J,hJ,_,hJ0,hJS,hJO,hJfix⟩:=hround ε hε
  let H:ℝ→E ≃ₘ[ℝ] E:=fun u=>(I u).symm.trans (J u)
  have hH:ContDiff ℝ ∞ (fun p:ℝ×E=>H p.1 p.2):=
    hJ.comp (contDiff_fst.prodMk hIi)
  refine ⟨r,hr,hrε,H,hH,SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H hH,?_,?_,?_,?_⟩
  · intro x
    have hi:(I 0).symm x=x:=by
      apply (I 0).injective
      change I 0 ((I 0).symm x)=I 0 x
      rw [Diffeomorph.apply_symm_apply,hI0]
    change J 0 ((I 0).symm x)=x
    rw [hi,hJ0]
  · calc
      H 1 '' T=H 1 '' (I 1 '' S):=congrArg (fun A=>H 1 '' A) hS.symm
      _=J 1 '' S:=by
        rw [image_image]
        apply image_congr
        intro x _
        change J 1 ((I 1).symm (I 1 x))=J 1 x
        rw [Diffeomorph.symm_apply_apply]
      _=closedBall c r:=hJS
  · calc
      H 1 '' V=H 1 '' (I 1 '' O):=congrArg (fun A=>H 1 '' A) hO.symm
      _=J 1 '' O:=by
        rw [image_image]
        apply image_congr
        intro x _
        change J 1 ((I 1).symm (I 1 x))=J 1 x
        rw [Diffeomorph.symm_apply_apply]
      _=ball c r:=hJO
  · intro u x hx
    have hxK:x∉K:=fun h=>hx (ball_subset_ball (le_max_right B b) (hcover h))
    have hix:(I u).symm x=x:=by
      apply (I u).injective
      change I u ((I u).symm x)=I u x
      rw [Diffeomorph.apply_symm_apply,hfix u x hxK]
    change J u ((I u).symm x)=x
    rw [hix]
    exact hJfix u x (fun h=>hx (ball_subset_ball (le_max_left B b) h))

end ExtendibilityPaper.Geometry.SmoothRoundIsotopy
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.Roundifiable,
      ``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.of_image] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

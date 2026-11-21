import ExtendibilityPaper.Geometry.SmoothRoundIsotopyTransfer
import ExtendibilityPaper.Geometry.CompactTranslationIsotopy

/-! # Changing the exact terminal round center

The translation motion is chosen once, before the requested final radius.
The same closed and open body are then roundified at any desired center,
without an assumption that an existing deformation preserves that center.
-/
noncomputable section
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothRoundIsotopy
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem image_closedBall_of_translation {p q:E} (I:E ≃ₘ[ℝ] E)
    (hI:∀x∈closedBall p 1,I x=x+(q-p)) {r:ℝ} (hr:r≤1) :
    I '' closedBall p r=closedBall q r := by
  have hd (x:E):dist (x+(q-p)) q=dist x p:=by
    simp only [dist_eq_norm]
    congr 1
    abel
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [hI x (closedBall_subset_closedBall hr hx)]
    simpa only [mem_closedBall,hd] using hx
  · intro hz
    let x:=z-(q-p)
    have hxe:x+(q-p)=z:=sub_add_cancel z (q-p)
    have hx:x∈closedBall p r:=by
      rw [mem_closedBall,←hd,hxe]
      exact hz
    exact ⟨x,hx,(hI x (closedBall_subset_closedBall hr hx)).trans hxe⟩

/-- An actual compactly supported translation changes the terminal center.
Its support and the enlarged common exterior ball are fixed before ε. -/
theorem Roundifiable.change_center {S O:Set E} {p:E}
    (hround:Roundifiable S O p) (q:E) : Roundifiable S O q := by
  obtain ⟨B,hB,hround⟩:=hround
  obtain ⟨b,hb,I,hI,hIi,hI0,hI1,hIfix⟩:=CompactTranslationIsotopy.exists_isotopy p q
  let C:=max B b+dist p q
  have hC:0<C:=lt_of_lt_of_le (hB.trans_le (le_max_left B b))
    (le_add_of_nonneg_right dist_nonneg)
  have hBC:ball p B⊆ball q C:=by
    intro x hx
    have hh:=dist_triangle x p q
    have hx':dist x p<B:=hx
    change dist x q<C
    dsimp [C]
    linarith [le_max_left B b]
  have hbC:ball p b⊆ball q C:=by
    intro x hx
    have hh:=dist_triangle x p q
    have hx':dist x p<b:=hx
    change dist x q<C
    dsimp [C]
    linarith [le_max_right B b]
  refine ⟨C,hC,?_⟩
  intro ε hε
  obtain ⟨r,hr,hrsmall,J,hJ,_,hJ0,hJS,hJO,hJfix⟩:=hround (min ε 1) (lt_min hε zero_lt_one)
  have hrε:r<ε:=hrsmall.trans_le (min_le_left _ _)
  have hr1:r≤1:=(hrsmall.trans_le (min_le_right _ _)).le
  have hIclosed:I 1 '' closedBall p r=closedBall q r:=image_closedBall_of_translation (I 1) hI1 hr1
  have hIopen:I 1 '' ball p r=ball q r:=by
    have hi:=congrArg interior hIclosed
    change interior ((I 1).toHomeomorph '' closedBall p r)=interior (closedBall q r) at hi
    rw [←(I 1).toHomeomorph.image_interior,interior_closedBall p hr.ne',interior_closedBall q hr.ne'] at hi
    exact hi
  let H:ℝ→E ≃ₘ[ℝ] E:=fun u=>(J u).trans (I u)
  have hH:ContDiff ℝ ∞ (fun z:ℝ×E=>H z.1 z.2):=hI.comp (contDiff_fst.prodMk hJ)
  refine ⟨r,hr,hrε,H,hH,SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H hH,?_,?_,?_,?_⟩
  · intro x
    change I 0 (J 0 x)=x
    rw [hJ0,hI0]
  · calc
      H 1 '' S=I 1 '' (J 1 '' S):=by rw [image_image]; rfl
      _=closedBall q r:=by rw [hJS,hIclosed]
  · calc
      H 1 '' O=I 1 '' (J 1 '' O):=by rw [image_image]; rfl
      _=ball q r:=by rw [hJO,hIopen]
  · intro u x hx
    change I u (J u x)=x
    rw [hJfix u x (fun h=>hx (hBC h)),hIfix u x (fun h=>hx (hbC h))]

end ExtendibilityPaper.Geometry.SmoothRoundIsotopy
open Lean Elab Command in
run_cmd do
  let decl:=``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.Roundifiable.change_center
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"

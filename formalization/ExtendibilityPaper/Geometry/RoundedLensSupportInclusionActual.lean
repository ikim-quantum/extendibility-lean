import ExtendibilityPaper.Geometry.RoundedLensSupportInclusion
import ExtendibilityPaper.Geometry.RawGraphLensTopology
import ExtendibilityPaper.Geometry.SmoothedReplacementConstants

/-! # The rounded body lies in the literal original support

The raw interior, its closure and its original-sheet frontier are identified
by the raw graph topology. No support or interior containment is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace ExtendibilityPaper.Geometry
variable {d : ℕ} {ρ : ℝ} (hρ : 0<ρ)
variable {f g : Ambient d → Ambient d×ℝ}
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)
include hρ hfg horder

/-- Every exterior point of the rounded filled body is within the proved
b+2ρ distance of an original sheet point. -/
theorem smoothedRoundedLens_exterior_near_original_sheets {η b : ℝ} (hη : 0<η) (hb : 0≤b)
    {p : WithLp 2 (Ambient d×ℝ)}
    (hp : p∈smoothedRoundedLens d ρ hρ f g hf hg η b) (houtside : p∉rawGraphInterior hf hg) :
    ∃q∈WithLp.toLp 2 '' (f '' closedBall (0:Ambient d) 1 ∪ g '' closedBall (0:Ambient d) 1),
      dist p q≤b+2*ρ := by
  obtain ⟨q,hq,hd⟩ := smoothedRoundedLens_near_raw hρ hf hg hfg horder hη hb hp
  have hqc : q∈closure (rawGraphInterior hf hg) := by
    rw [rawGraphInterior_closure hf hg hfg horder]
    exact hq
  obtain ⟨z,hz,hzd⟩ := exists_frontier_dist_le_of_not_mem houtside hqc
  rw [rawGraphInterior_frontier hf hg hfg horder] at hz
  exact ⟨z,hz,hzd.trans hd⟩

/-- Full support localization, with the open-neighborhood convention and
literal original lower and upper sheets retained. -/
theorem smoothedRoundedLens_support_subset_original {η b a : ℝ}
    (hη : 0<η) (hb : 0≤b) (ha : 0<a) :
    smoothedRoundedLens d ρ hρ f g hf hg η b ∪
      thickening a {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p=0} ⊆
    rawGraphInterior hf hg ∪ thickening (a+(b+2*ρ))
      (WithLp.toLp 2 '' (f '' closedBall (0:Ambient d) 1 ∪ g '' closedBall (0:Ambient d) 1)) := by
  have hh := support_subset_interior_union_thickening_frontier
    (K:=smoothedRoundedLens d ρ hρ f g hf hg η b) (U:=rawGraphInterior hf hg)
    (L:={p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p=0}) (ε:=b+2*ρ) ha
    (fun _ hp => (show smoothedRoundedLensFunction d ρ hρ f g hf hg η b _=0 from hp).le)
    (fun q hq => by
      obtain ⟨z,hz,hd⟩ := smoothedRoundedLens_near_raw hρ hf hg hfg horder hη hb hq
      refine ⟨z,?_,hd⟩
      rw [rawGraphInterior_closure hf hg hfg horder]
      exact hz)
  simpa only [rawGraphInterior_frontier hf hg hfg horder] using hh

omit hρ in
/-- With the fixed normalized scales, the entire new support fits strictly
inside the original thickness budget for every a≤c_d t. -/
theorem normalizedRoundedLens_support_subset_original {t a : ℝ} (ht : 0<t)
    (ha : 0<a) (hat : a≤smoothedReplacementConstant d*t) :
    smoothedRoundedLens d (t/32) (by positivity) f g hf hg (t/32) (t/4) ∪
      thickening a {p | smoothedRoundedLensFunction d (t/32) (by positivity)
        f g hf hg (t/32) (t/4) p=0} ⊆
    rawGraphInterior hf hg ∪ thickening t
      (WithLp.toLp 2 '' (f '' closedBall (0:Ambient d) 1 ∪ g '' closedBall (0:Ambient d) 1)) := by
  apply (smoothedRoundedLens_support_subset_original (show 0<t/32 by positivity)
    hf hg hfg horder (show 0<t/32 by positivity) (show 0≤t/4 by positivity) ha).trans
  apply union_subset_union (Subset.refl _)
  apply thickening_mono
  have hc := mul_le_mul_of_nonneg_right (smoothedReplacementConstant_le_eighth d) ht.le
  linarith

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.smoothedRoundedLens_exterior_near_original_sheets,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_support_subset_original,
      ``ExtendibilityPaper.Geometry.normalizedRoundedLens_support_subset_original] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

import ExtendibilityPaper.Geometry.SmoothDistanceDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The actual smoothed level as a continuous normal graph

The proven derivative approximation makes smoothed distance strictly
increasing along each short original normal ray. Its actual crossing is
therefore unique and varies continuously with the original level point.
-/

noncomputable section
open Set Metric MeasureTheory Topology Filter
open scoped ContDiff

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}
variable (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
  {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4)
  (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)

include hreach hw hwR hρw

/-- The actual smoothed derivative in the original normal direction stays
uniformly positive on the whole crossing interval. -/
theorem fderiv_smoothDistance_normal_ge_quarter {x : E} (hx : infDist x S = w)
    {t : ℝ} (ht : t ∈ Icc (-(2*ρ)) (2*ρ)) :
    (1/4 : ℝ) ≤ fderiv ℝ (smoothDistance S ρ hρ)
      (x+t • NearestPoint.levelNormal hS R w x) (NearestPoint.levelNormal hS R w x) := by
  let n := NearestPoint.levelNormal hS R w x
  let z := x+t • n
  have hn : ‖n‖ = 1 := NearestPoint.norm_levelNormal hS R hw (by linarith) hx
  have hne : n = NearestPoint.distanceNormal hS R x := by
    simp only [n,NearestPoint.levelNormal,NearestPoint.distanceNormal,hx]
  have htz : dist z x = |t| := by
    simp only [z,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs]
  have htAbs : |t| ≤ 2*ρ := abs_le.mpr ht
  have hz : z ∈ closedBall x (w/16) := mem_closedBall.mpr (htz.trans_le (by linarith))
  have hbase := NearestPoint.fderiv_infDist_vertical_ge_half hS R hreach hw hwR hx
    (closedBall_subset_closedBall (by linarith : w/16 ≤ w/8) hz)
  rw [← hne] at hbase
  have he := fderiv_smoothDistance_error_le hS R hreach hw hwR hx ρ hρ (by linarith) hz
  have heval := (fderiv ℝ (smoothDistance S ρ hρ) z-
    fderiv ℝ (fun y : E => infDist y S) z).le_opNorm n
  rw [hn,mul_one] at heval
  have herror : |fderiv ℝ (smoothDistance S ρ hρ) z n-
      fderiv ℝ (fun y : E => infDist y S) z n| ≤ 4*ρ/w := heval.trans he
  have hsmall : 4*ρ/w ≤ (1/16 : ℝ) := (div_le_iff₀ hw).mpr (by linarith)
  have hlow := (abs_le.mp (herror.trans hsmall)).1
  change (1/4 : ℝ) ≤ fderiv ℝ (smoothDistance S ρ hρ) z n
  linarith

/-- Strict monotonicity is proved for the actual smoothed function on each
original normal segment, rather than assumed as graph data. -/
theorem strictMonoOn_smoothDistance_normal {x : E} (hx : infDist x S = w) :
    StrictMonoOn (fun t : ℝ => smoothDistance S ρ hρ
      (x+t • NearestPoint.levelNormal hS R w x)) (Icc (-(2*ρ)) (2*ρ)) := by
  have hc : Continuous (fun t : ℝ => smoothDistance S ρ hρ
      (x+t • NearestPoint.levelNormal hS R w x)) :=
    (contDiff_smoothDistance S ρ hρ).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
  intro t ht
  have ht' : t ∈ Icc (-(2*ρ)) (2*ρ) := interior_subset ht
  have hs : HasFDerivAt (smoothDistance S ρ hρ)
      (fderiv ℝ (smoothDistance S ρ hρ) (x+t • NearestPoint.levelNormal hS R w x))
      (x+t • NearestPoint.levelNormal hS R w x) :=
    ((contDiff_smoothDistance S ρ hρ).differentiable (by norm_num) _).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x+t • NearestPoint.levelNormal hS R w x)
      (NearestPoint.levelNormal hS R w x) t := by
    simpa only [one_smul,id_eq] using
      ((hasDerivAt_id t).smul_const (NearestPoint.levelNormal hS R w x)).const_add x
  have hd := hs.comp_hasDerivAt t hl
  simp only [Function.comp_def] at hd
  rw [hd.deriv]
  linarith [fderiv_smoothDistance_normal_ge_quarter hS R hreach hw hwR ρ hρ hρw hx ht']

/-- Each original level point has exactly one short normal offset on the
actual smoothed level. -/
theorem existsUnique_smoothDistance_level_on_normal {x : E} (hx : infDist x S = w) :
    ∃! t : ℝ,t ∈ Icc (-(2*ρ)) (2*ρ) ∧
      smoothDistance S ρ hρ (x+t • NearestPoint.levelNormal hS R w x) = w := by
  obtain ⟨t,ht,he⟩ := exists_smoothDistance_level_on_normal hS R hreach ρ hρ
    (by linarith : 2*ρ < w) (by linarith : w+2*ρ < R) hx
  refine ⟨t,⟨ht,he⟩,?_⟩
  intro s hs
  exact (strictMonoOn_smoothDistance_normal hS R hreach hw hwR ρ hρ hρw hx).injOn
    hs.1 ht (hs.2.trans he.symm)

/-- The actual, uniquely specified normal displacement of the smoothed level. -/
def smoothDistanceNormalHeight (x : {x : E | infDist x S = w}) : Icc (-(2*ρ)) (2*ρ) :=
  ⟨(existsUnique_smoothDistance_level_on_normal hS R hreach hw hwR ρ hρ hρw x.property).choose,
    (existsUnique_smoothDistance_level_on_normal hS R hreach hw hwR ρ hρ hρw x.property).choose_spec.1.1⟩

theorem smoothDistanceNormalHeight_spec (x : {x : E | infDist x S = w}) :
    smoothDistance S ρ hρ (x.val+
      (smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw x).val •
        NearestPoint.levelNormal hS R w x.val) = w :=
  (existsUnique_smoothDistance_level_on_normal hS R hreach hw hwR ρ hρ hρw x.property).choose_spec.1.2

theorem smoothDistanceNormalHeight_unique (x : {x : E | infDist x S = w})
    {t : ℝ} (ht : t ∈ Icc (-(2*ρ)) (2*ρ))
    (he : smoothDistance S ρ hρ (x.val+t • NearestPoint.levelNormal hS R w x.val) = w) :
    (smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw x).val = t := by
  exact (existsUnique_smoothDistance_level_on_normal hS R hreach hw hwR ρ hρ hρw x.property).unique
    ⟨(smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw x).property,
      smoothDistanceNormalHeight_spec hS R hreach hw hwR ρ hρ hρw x⟩ ⟨ht,he⟩

/-- The actual chosen height satisfies the sharper approximation bound `ρ`. -/
theorem abs_smoothDistanceNormalHeight_le (x : {x : E | infDist x S = w}) :
    |(smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw x).val| ≤ ρ := by
  let t := (smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw x).val
  have ht := (smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw x).property
  have hts : t ∈ Ioo (-w) (R-w) := ⟨by dsimp [t]; linarith [ht.1],by dsimp [t]; linarith [ht.2]⟩
  have hd := (NearestPoint.level_offset_spec hS R hreach hw (by linarith) x.property hts).1
  have he := smoothDistance_error_le S ρ hρ (x.val+t • NearestPoint.levelNormal hS R w x.val)
  rw [smoothDistanceNormalHeight_spec hS R hreach hw hwR ρ hρ hρw x,hd] at he
  simpa only [sub_add_cancel_left,abs_neg] using he

/-- Continuity follows from the closed graph of the actual level equation
and the compact fixed height interval. -/
theorem continuous_smoothDistanceNormalHeight :
    Continuous (smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw) := by
  apply continuous_of_isClosed_graph
  have hgraph : (smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw).graph =
      {p : {x : E | infDist x S = w} × Icc (-(2*ρ)) (2*ρ) |
        smoothDistance S ρ hρ (p.1.val+p.2.val • NearestPoint.levelNormal hS R w p.1.val) = w} := by
    ext p
    change smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw p.1 = p.2 ↔
      smoothDistance S ρ hρ (p.1.val+p.2.val • NearestPoint.levelNormal hS R w p.1.val) = w
    constructor
    · intro he
      simpa only [he] using smoothDistanceNormalHeight_spec hS R hreach hw hwR ρ hρ hρw p.1
    · intro he
      exact Subtype.ext (smoothDistanceNormalHeight_unique hS R hreach hw hwR ρ hρ hρw p.1 p.2.property he)
  rw [hgraph]
  have hn : Continuous (fun x : {x : E | infDist x S = w} => NearestPoint.levelNormal hS R w x.val) :=
    (NearestPoint.lipschitzOnWith_levelNormal hS R (by linarith) hreach hw (by linarith)).continuousOn.domRestrict
  apply isClosed_eq ((contDiff_smoothDistance S ρ hρ).continuous.comp ?_) continuous_const
  exact (continuous_subtype_val.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul (hn.comp continuous_fst))

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.fderiv_smoothDistance_normal_ge_quarter,
      ``ExtendibilityPaper.Geometry.strictMonoOn_smoothDistance_normal,
      ``ExtendibilityPaper.Geometry.existsUnique_smoothDistance_level_on_normal,
      ``ExtendibilityPaper.Geometry.smoothDistanceNormalHeight_spec,
      ``ExtendibilityPaper.Geometry.smoothDistanceNormalHeight_unique,
      ``ExtendibilityPaper.Geometry.abs_smoothDistanceNormalHeight_le,
      ``ExtendibilityPaper.Geometry.continuous_smoothDistanceNormalHeight] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

import ExtendibilityPaper.Geometry.TameGrowthSourceGate

/-!
# Two-micro margins in arbitrary controlled physical charts

The argument uses only a global two-Lipschitz coordinate inverse and a
two-Lipschitz inverse estimate for the graph's shifted vertical coordinates
inside a box. It therefore applies independently of any immersed-region
construction, while retaining the exact physical metric neighborhoods.
-/

noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry.TameGrowth

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The local inverse bound expressed in coordinates whose vertical zero
is the graph sheet. This is a quantitative hypothesis on the actual chart. -/
def SlabInverseBound (e : (X × ℝ) ≃ₜ Y) (w : X → ℝ) (base : X)
    (radius depth : ℝ) : Prop :=
  ∀ p q : X × ℝ,
    p.1 ∈ closedBall base radius → |w p.1+p.2| ≤ depth →
    q.1 ∈ closedBall base radius → |w q.1+q.2| ≤ depth →
    dist p q ≤ 2*dist (e (p.1,w p.1+p.2)) (e (q.1,w q.1+q.2))

/-- Actual distance less than `micro` from the sheet implies vertical
residual less than `2*micro`. The global inverse first puts both points
inside the box where the slab estimate applies. -/
theorem physicalSheet_inverse_margin_of_slab
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    (w : X → ℝ) {base : X} {radius depth s micro : ℝ}
    (hslab : SlabInverseBound e w base radius depth)
    (hmicro : 0 < micro) (hsize : s+2*micro ≤ radius)
    (hheight : ∀ u ∈ closedBall base s, |w u| ≤ depth-2*micro)
    {x : Y} (hx : x ∈ thickening micro (e '' graphSheet (closedBall base s) w)) :
    (e.symm x).1 ∈ closedBall base radius ∧ |(e.symm x).2| ≤ depth ∧
      |(e.symm x).2-w (e.symm x).1| < 2*micro := by
  let p := e.symm x
  obtain ⟨z,⟨q,hq,rfl⟩,hxq⟩ := mem_thickening_iff.mp hx
  have hqbase : q.1 ∈ closedBall base s := hq.1
  have hqheight : q.2 = w q.1 := hq.2
  have hinv := hinverse.dist_le_mul x (e q)
  change dist p (e.symm (e q)) ≤ (2 : ℝ)*dist x (e q) at hinv
  rw [e.symm_apply_apply] at hinv
  have hdist : dist p q < 2*micro := hinv.trans_lt (by linarith)
  have hfst : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have hsnd : |p.2-q.2| ≤ dist p q := le_max_right _ _
  have hqheightBound : |q.2| ≤ depth-2*micro := by rw [hqheight]; exact hheight _ hqbase
  have hpbase : p.1 ∈ closedBall base radius := by
    have hbase : dist q.1 base ≤ s := hqbase
    change dist p.1 base ≤ radius
    linarith [dist_triangle p.1 q.1 base]
  have hpheight : |p.2| ≤ depth := by
    have htriangle : |p.2| ≤ |p.2-q.2|+|q.2| := by
      simpa only [sub_add_cancel] using abs_add_le (p.2-q.2) q.2
    linarith
  have hqbaseFull : q.1 ∈ closedBall base radius :=
    closedBall_subset_closedBall (by linarith) hqbase
  have hqheightFull : |q.2| ≤ depth := by linarith
  have hslab' := hslab (p.1,p.2-w p.1) (q.1,0)
    hpbase (by simpa using hpheight) hqbaseFull
    (by simpa only [add_zero,← hqheight] using hqheightFull)
  have hpimage : e (p.1,w p.1+(p.2-w p.1)) = x := by
    rw [show w p.1+(p.2-w p.1) = p.2 by ring]
    exact e.apply_symm_apply x
  have hqimage : e (q.1,w q.1+0) = e q := by rw [add_zero,← hqheight]
  rw [hpimage,hqimage] at hslab'
  have hres : |p.2-w p.1| ≤ dist (p.1,p.2-w p.1) (q.1,(0 : ℝ)) := by
    simpa only [Prod.dist_eq,Real.dist_eq,sub_zero] using
      (le_max_right (dist p.1 q.1) |p.2-w p.1|)
  exact ⟨hpbase,hpheight,hres.trans_lt (hslab'.trans_lt (by linarith))⟩

/-- The physical lower neighborhood is in the image of the two-micro
upper-buffered lower subgraph. -/
theorem physical_lower_neighborhood_subset_of_slab
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    (lower : X → ℝ) {base : X} {radius depth s micro : ℝ}
    (hslab : SlabInverseBound e lower base radius depth)
    (hmicro : 0 < micro) (hsize : s+2*micro ≤ radius)
    (hheight : ∀ u ∈ closedBall base s, |lower u| ≤ depth-2*micro) :
    thickening micro (e '' graphSheet (closedBall base s) lower) ⊆
      e '' subgraph (fun u => lower u+2*micro) := by
  intro x hx
  have hmargin := (physicalSheet_inverse_margin_of_slab e hinverse lower hslab hmicro hsize hheight hx).2.2
  refine ⟨e.symm x,?_,e.apply_symm_apply x⟩
  change (e.symm x).2 ≤ lower (e.symm x).1+2*micro
  linarith [(abs_lt.mp hmargin).2]

/-- The lower-buffered upper subgraph avoids the physical upper-sheet
neighborhood, with the same exact two-micro margin. -/
theorem physical_buffered_subgraph_disjoint_of_slab
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    (upper : X → ℝ) {base : X} {radius depth s micro : ℝ}
    (hslab : SlabInverseBound e upper base radius depth)
    (hmicro : 0 < micro) (hsize : s+2*micro ≤ radius)
    (hheight : ∀ u ∈ closedBall base s, |upper u| ≤ depth-2*micro) :
    Disjoint (e '' subgraph (fun u => upper u-2*micro))
      (thickening micro (e '' graphSheet (closedBall base s) upper)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨p,hp,rfl⟩ hx
  have hmargin := (physicalSheet_inverse_margin_of_slab e hinverse upper hslab hmicro hsize hheight hx).2.2
  rw [e.symm_apply_apply] at hmargin
  change p.2 ≤ upper p.1-2*micro at hp
  linarith [(abs_lt.mp hmargin).1]

/-- The copied chart-parameter gate input satisfies its buffered lower
subgraph condition without any immersed-region hypotheses. -/
theorem physicalGraphGate_parameter_input_of_slab
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    (lower upper : X → ℝ) {base : X} {radius depth s micro : ℝ}
    (hslab : SlabInverseBound e lower base radius depth)
    (hmicro : 0 < micro) (hsize : s+2*micro ≤ radius)
    (hheight : ∀ u ∈ closedBall base s, |lower u| ≤ depth-2*micro) :
    ((physicalGraphGate e (closedBall base s) lower upper micro).preimage e).input ⊆
      subgraph (fun u => lower u+2*micro) := by
  intro p hp
  have hmargin := (physicalSheet_inverse_margin_of_slab e hinverse lower hslab hmicro hsize hheight hp).2.2
  rw [e.symm_apply_apply] at hmargin
  change p.2 ≤ lower p.1+2*micro
  linarith [(abs_lt.mp hmargin).2]

/-- The copied chart-parameter gate output includes the buffered upper
subgraph on its support. -/
theorem physicalGraphGate_parameter_output_of_slab
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    (lower upper : X → ℝ) {base : X} {radius depth s micro : ℝ}
    (hslab : SlabInverseBound e upper base radius depth)
    (hmicro : 0 < micro) (hsize : s+2*micro ≤ radius)
    (hheight : ∀ u ∈ closedBall base s, |upper u| ≤ depth-2*micro) :
    subgraph (fun u => upper u-2*micro) ∩
        ((physicalGraphGate e (closedBall base s) lower upper micro).preimage e).support ⊆
      ((physicalGraphGate e (closedBall base s) lower upper micro).preimage e).output := by
  rintro p ⟨hp,hsupport⟩
  refine ⟨hsupport,?_⟩
  intro hforbidden
  exact Set.disjoint_left.mp
    (physical_buffered_subgraph_disjoint_of_slab e hinverse upper hslab hmicro hsize hheight)
    ⟨p,hp,rfl⟩ hforbidden

end ExtendibilityPaper.Geometry.TameGrowth

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameGrowth.physicalSheet_inverse_margin_of_slab,
      ``ExtendibilityPaper.Geometry.TameGrowth.physicalGraphGate_parameter_input_of_slab,
      ``ExtendibilityPaper.Geometry.TameGrowth.physicalGraphGate_parameter_output_of_slab] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

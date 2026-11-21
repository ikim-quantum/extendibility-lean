import ExtendibilityPaper.SectionNine.BridgeFrameShaveAnnulus

/-! Stationary-end shortening. At either endpoint a marked embedded
annulus shrinks to an arbitrarily thin full product collar, while its
outer filling and a neighborhood of the actual outer face stay fixed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N}

theorem shorten_material_end (a : MarkedAnnularEnd f) {w : ℝ} (hw : 0<w) (hw1 : w≤1) :
    ∃ b : ℝ → MarkedAnnularEnd f, (∀ t, (b t).outer=a.outer) ∧
      (∀ z, (b 0).mark z=a.mark z) ∧
      (∀ t z, 1-w/2≤z.2.val → (b t).mark z=a.mark z) ∧
      (∀ t, range (b t).mark=a.mark '' {z | Real.smoothTransition t*(1-w)≤z.2.val}) ∧
      (range (b 1).mark=a.mark '' {z | 1-w≤z.2.val}) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
        (fun z : ℝ × RoundAnnulus.Source d => (b z.1).annulus.map z.2) := by
  let h (x : Ambient d) := (1-w)*Real.smoothTransition (4-‖x‖^2)
  have sh : ContDiff ℝ ∞ h := contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))
  have value (n : RoundBall.Boundary d) : h n.val=1-w := by
    have nn : ‖n.val‖=1 := mem_sphere_zero_iff_norm.mp n.property
    simp only [h,nn,one_pow]
    rw [Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ)≤4-1),mul_one]
  have hsup : EqOn h (fun _ => 0) (closedBall (0:Ambient d) 2)ᶜ := by
    intro x hx
    have hn : 2<‖x‖ := lt_of_not_ge (fun hx' => hx (mem_closedBall_zero_iff.mpr hx'))
    unfold h; rw [Real.smoothTransition.zero_of_nonpos (by nlinarith),mul_zero]
  obtain ⟨D⟩ := shave_annular_coordinates_below h sh _ (isCompact_closedBall 0 2) hsup
    (by linarith : 1-w<1-w/2) (by linarith : 1-w/2≤1)
    (fun x => ⟨mul_nonneg (sub_nonneg.mpr hw1) (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right (sub_nonneg.mpr hw1) (Real.smoothTransition.le_one _)⟩)
  let b (t : ℝ) := D.endAt a t
  have occ (t : ℝ) : range (b t).mark=a.mark '' {z | Real.smoothTransition t*(1-w)≤z.2.val} := by
    change range (a.mark ∘ D.map t)=_
    rw [range_comp,D.occupied]
    simp only [value]
  refine ⟨b,fun _ => rfl,fun z => congrArg a.mark (D.start z),fun t z hz => D.protected_collar _ t z hz,occ,?_,?_⟩
  · simpa only [Real.smoothTransition.one,one_mul] using occ 1
  · exact a.annulus.map.contMDiff.comp D.smooth

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.shorten_material_end

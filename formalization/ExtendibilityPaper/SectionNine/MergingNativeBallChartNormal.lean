import ExtendibilityPaper.SectionNine.BridgeCapTubeFacesCollar

/-!
# The normal derivative of a sided transition across a flat face

`normal_derivative_pos_of_sided` is the calculus step for comparing two flat
coordinate systems at a face. A smooth map `C` of `ℝ × Ambient m`, defined
near the closed unit disk of the zero hyperplane, has a differentiable left
inverse `G` there, maps the closed disk onto itself and, over the closed
disk, sends the nonpositive side to the nonpositive side. Then at every
point of the closed disk, rim included, the differential of `C` maps the
tangent directions of the hyperplane into the hyperplane and the normal
derivative of the first coordinate is positive.

The transition is not assumed to fix the disk pointwise and nothing is
assumed about the sides outside the closed disk. At the rim the sign is
obtained by continuity from the points sent to the open disk, which are
dense because `G` is continuous on the closed disk.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m

/-- **The normal derivative of a sided transition is positive on the whole
closed face.** -/
theorem normal_derivative_pos_of_sided {C G : P → P} {U : Set P} (hU : IsOpen U)
    (hFU : ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U) (hC : ContDiffOn ℝ ∞ C U)
    (dG : ∀ y ∈ closedBall (0:E) 1, DifferentiableAt ℝ G (C (0,y)))
    (left : ∀ y ∈ closedBall (0:E) 1, ∀ᶠ p in 𝓝 ((0:ℝ),y), G (C p) = p)
    (contG : ContinuousOn (fun x : E => (G (0,x)).2) (closedBall 0 1))
    (right : ∀ x ∈ closedBall (0:E) 1, ∃ y ∈ closedBall (0:E) 1,
      G (0,x) = (0,y) ∧ C (0,y) = (0,x))
    (back : ∀ y ∈ closedBall (0:E) 1, ∃ x ∈ closedBall (0:E) 1,
      C (0,y) = (0,x) ∧ G (0,x) = (0,y))
    (side : ∀ p ∈ U, p.1 ≤ 0 → (C p).2 ∈ closedBall (0:E) 1 → (C p).1 ≤ 0) :
    ∀ y ∈ closedBall (0:E) 1, (∀ w : E, (fderiv ℝ C (0,y) (0,w)).1 = 0) ∧
      0 < (fderiv ℝ C (0,y) (1,0)).1 := by
  have hF : ∀ y ∈ closedBall (0:E) 1, ((0:ℝ),y) ∈ U := fun y hy => hFU ⟨rfl,hy⟩
  have diff : ∀ y ∈ closedBall (0:E) 1, DifferentiableAt ℝ C (0,y) := fun y hy =>
    (hC.contDiffAt (hU.mem_nhds (hF y hy))).differentiableAt (by simp)
  have contD : ContinuousOn (fderiv ℝ C) U := hC.continuousOn_fderiv_of_isOpen hU (by simp)
  have contv (v : P) :
      ContinuousOn (fun y : E => (fderiv ℝ C (0,y) v).1) (closedBall 0 1) := by
    have inc : ContinuousOn (fun y : E => ((0:ℝ),y)) (closedBall 0 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h1 : ContinuousOn (fun y : E => fderiv ℝ C (0,y)) (closedBall 0 1) :=
      contD.comp inc (fun y hy => hF y hy)
    exact continuous_fst.comp_continuousOn (h1.clm_apply continuousOn_const)
  -- the tangent directions of the hyperplane stay in the hyperplane
  have tangentOpen : ∀ y ∈ ball (0:E) 1, ∀ w : E, (fderiv ℝ C (0,y) (0,w)).1 = 0 := by
    intro y hy w
    have hyc := ball_subset_closedBall hy
    have zero : (fun z : E => (C (0,z)).1) =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      obtain ⟨x,-,e,-⟩ := back z (ball_subset_closedBall hz)
      rw [e]
    have inner : HasFDerivAt (fun z : E => C (0,z))
        ((fderiv ℝ C (0,y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
      HasFDerivAt.comp (g := C) (f := fun z : E => ((0:ℝ),z)) y (diff y hyc).hasFDerivAt
        (hasFDerivAt_prodMk_right (0:ℝ) y)
    have d1 : HasFDerivAt (fun z : E => (C (0,z)).1)
        ((ContinuousLinearMap.fst ℝ ℝ E).comp
          ((fderiv ℝ C (0,y)).comp (ContinuousLinearMap.inr ℝ ℝ E))) y :=
      HasFDerivAt.comp (g := fun q : P => q.1) (f := fun z : E => C (0,z)) y
        (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt inner
    have d2 : HasFDerivAt (fun z : E => (C (0,z)).1) (0 : E →L[ℝ] ℝ) y :=
      (hasFDerivAt_const (0:ℝ) y).congr_of_eventuallyEq zero
    have eq := congrArg (fun L : E →L[ℝ] ℝ => L w) (d1.unique d2)
    simpa using eq
  have tangent : ∀ y ∈ closedBall (0:E) 1, ∀ w : E, (fderiv ℝ C (0,y) (0,w)).1 = 0 := by
    intro y hy w
    have closed : IsClosed (closedBall (0:E) 1 ∩
        (fun y : E => (fderiv ℝ C (0,y) (0,w)).1) ⁻¹' {0}) :=
      (contv (0,w)).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
    have sub : ball (0:E) 1 ⊆ closedBall (0:E) 1 ∩
        (fun y : E => (fderiv ℝ C (0,y) (0,w)).1) ⁻¹' {0} :=
      fun z hz => ⟨ball_subset_closedBall hz,tangentOpen z hz w⟩
    have all := closure_minimal sub closed
    rw [closure_ball (0:E) one_ne_zero] at all
    exact (all hy).2
  -- the differential is injective, so the normal derivative is not zero
  have nonzero : ∀ y ∈ closedBall (0:E) 1, (fderiv ℝ C (0,y) (1,0)).1 ≠ 0 := by
    intro y hy zero
    have inv : (fderiv ℝ G (C (0,y))).comp (fderiv ℝ C (0,y)) = ContinuousLinearMap.id ℝ P := by
      have h1 : HasFDerivAt (G ∘ C) ((fderiv ℝ G (C (0,y))).comp (fderiv ℝ C (0,y))) (0,y) :=
        HasFDerivAt.comp (g := G) (f := C) (0,y) (dG y hy).hasFDerivAt (diff y hy).hasFDerivAt
      have h2 : HasFDerivAt (G ∘ C) (ContinuousLinearMap.id ℝ P) (0,y) :=
        (hasFDerivAt_id ((0:ℝ),y)).congr_of_eventuallyEq (left y hy)
      exact h1.unique h2
    have inj : Injective (fderiv ℝ C (0,y)) := by
      intro u w h
      have eu : fderiv ℝ G (C (0,y)) (fderiv ℝ C (0,y) u) = u := by
        have := congrArg (fun L : P →L[ℝ] P => L u) inv
        simpa using this
      have ew : fderiv ℝ G (C (0,y)) (fderiv ℝ C (0,y) w) = w := by
        have := congrArg (fun L : P →L[ℝ] P => L w) inv
        simpa using this
      rw [← eu,← ew,h]
    have surj : Surjective (fderiv ℝ C (0,y) : P →ₗ[ℝ] P) :=
      LinearMap.injective_iff_surjective.mp inj
    obtain ⟨p,hp⟩ := surj ((1:ℝ),(0:E))
    have split : p = p.1 • ((1:ℝ),(0:E)) + ((0:ℝ),p.2) := by
      ext <;> simp
    have value : fderiv ℝ C (0,y) p =
        p.1 • fderiv ℝ C (0,y) (1,0) + fderiv ℝ C (0,y) (0,p.2) := by
      conv_lhs => rw [split]
      rw [map_add,map_smul]
    have first := congrArg Prod.fst (value.symm.trans hp)
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,zero,mul_zero,tangent y hy p.2,
      add_zero] at first
    exact zero_ne_one first
  -- the sign at points sent to the open disk
  have signOpen : ∀ y ∈ closedBall (0:E) 1, ∀ x ∈ ball (0:E) 1, C (0,y) = (0,x) →
      0 ≤ (fderiv ℝ C (0,y) (1,0)).1 := by
    intro y hy x hx eq
    let g : ℝ → ℝ := fun s => (C (s,y)).1
    have line : HasDerivAt (fun s : ℝ => (s,y)) ((1:ℝ),(0:E)) 0 :=
      (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) y)
    have dC : HasDerivAt (fun s : ℝ => C (s,y)) (fderiv ℝ C (0,y) (1,0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := C) (f := fun s : ℝ => (s,y)) 0 (diff y hy).hasFDerivAt
        line
    have dg : HasDerivAt g (fderiv ℝ C (0,y) (1,0)).1 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun q : P => q.1) (f := fun s : ℝ => C (s,y)) 0
        (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt dC
    have g0 : g 0 = 0 := by
      change (C (0,y)).1 = 0
      rw [eq]
    have contLine : ContinuousAt (fun s : ℝ => (s,y)) 0 := line.continuousAt
    have inU : ∀ᶠ s in 𝓝 (0:ℝ), (s,y) ∈ U :=
      contLine.preimage_mem_nhds (hU.mem_nhds (hF y hy))
    have inBall : ∀ᶠ s in 𝓝 (0:ℝ), (C (s,y)).2 ∈ ball (0:E) 1 := by
      have cont : ContinuousAt (fun s : ℝ => (C (s,y)).2) 0 :=
        continuous_snd.continuousAt.comp dC.continuousAt
      apply cont.preimage_mem_nhds
      apply isOpen_ball.mem_nhds
      rw [eq]
      exact hx
    have neg : ∀ᶠ s in 𝓝[<] (0:ℝ), 0 ≤ slope g 0 s := by
      filter_upwards [nhdsWithin_le_nhds inU,nhdsWithin_le_nhds inBall,self_mem_nhdsWithin]
        with s hsU hsB hs
      have hs0 : s < 0 := hs
      have le : g s ≤ 0 := side (s,y) hsU hs0.le (ball_subset_closedBall hsB)
      rw [slope_def_field,g0,sub_zero,sub_zero]
      exact div_nonneg_of_nonpos le hs0.le
    have tend : Tendsto (slope g 0) (𝓝[<] (0:ℝ)) (𝓝 (fderiv ℝ C (0,y) (1,0)).1) :=
      (hasDerivAt_iff_tendsto_slope.mp dg).mono_left
        (nhdsWithin_mono _ (fun s hs => ne_of_lt hs))
    exact ge_of_tendsto tend neg
  -- density of those points and continuity
  have sign : ∀ y ∈ closedBall (0:E) 1, 0 ≤ (fderiv ℝ C (0,y) (1,0)).1 := by
    intro y hy
    have closed : IsClosed (closedBall (0:E) 1 ∩
        (fun y : E => (fderiv ℝ C (0,y) (1,0)).1) ⁻¹' Ici 0) :=
      (contv (1,0)).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici
    obtain ⟨x,hx,eq,inv⟩ := back y hy
    have hxc : x ∈ closure (ball (0:E) 1) := by
      rw [closure_ball (0:E) one_ne_zero]
      exact hx
    have mem := ((contG x hx).mono ball_subset_closedBall).mem_closure_image hxc
    have val : (G (0,x)).2 = y := by rw [inv]
    change (G (0,x)).2 ∈ closure ((fun x : E => (G (0,x)).2) '' ball (0:E) 1) at mem
    rw [val] at mem
    have sub : (fun x : E => (G (0,x)).2) '' ball (0:E) 1 ⊆ closedBall (0:E) 1 ∩
        (fun y : E => (fderiv ℝ C (0,y) (1,0)).1) ⁻¹' Ici 0 := by
      rintro _ ⟨x',hx',rfl⟩
      obtain ⟨y',hy',e1,e2⟩ := right x' (ball_subset_closedBall hx')
      change (G (0,x')).2 ∈ _
      rw [e1]
      exact ⟨hy',signOpen y' hy' x' hx' e2⟩
    exact (closure_minimal sub closed mem).2
  intro y hy
  exact ⟨tangent y hy,lt_of_le_of_ne (sign y hy) (nonzero y hy).symm⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.normal_derivative_pos_of_sided] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.normal_derivative_pos_of_sided

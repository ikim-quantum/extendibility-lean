import ExtendibilityPaper.SectionNine.BridgeConcreteHandleInstanceRounding

/-! A coordinatewise monotone buffered rounding of a reentrant corner adds
material. This identifies which of the two handle attachment constructions
the monotone-chart recognition theorem applies to. -/
noncomputable section
open Set Function Metric
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.StandardMerging

/-- The two partial derivative tests give monotonicity for the product order. -/
theorem monotone_corner_profile {ψ : ℝ × ℝ → ℝ} (sm : ContDiff ℝ ∞ ψ)
    (h : ∀ z, 0 ≤ fderiv ℝ ψ z (1,0) ∧ 0 ≤ fderiv ℝ ψ z (0,1)) :
    Monotone ψ := by
  have along₁ (b t : ℝ) : HasDerivAt (fun s : ℝ => ψ (s,b)) (fderiv ℝ ψ (t,b) (1,0)) t :=
    ((sm.differentiable (by simp) (t,b)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t b))
  have along₂ (a t : ℝ) : HasDerivAt (fun s : ℝ => ψ (a,s)) (fderiv ℝ ψ (a,t) (0,1)) t :=
    ((sm.differentiable (by simp) (a,t)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))
  intro x y hxy
  have hx : Monotone (fun s : ℝ => ψ (s,x.2)) :=
    monotone_of_deriv_nonneg (fun t => (along₁ x.2 t).differentiableAt)
      (fun t => (along₁ x.2 t).deriv ▸ (h (t,x.2)).1)
  have hy : Monotone (fun s : ℝ => ψ (y.1,s)) :=
    monotone_of_deriv_nonneg (fun t => (along₂ y.1 t).differentiableAt)
      (fun t => (along₂ y.1 t).deriv ▸ (h (y.1,t)).2)
  exact (hx hxy.1).trans (hy hxy.2)

/-- A point of the raw corner in the inner half-disk is dominated by one
of the two axis points of radius one half. Both axis points belong to the
rounded body by the buffer. -/
theorem raw_corner_subset_profile {ψ : ℝ × ℝ → ℝ} (mono : Monotone ψ)
    (buffer : ∀ z : Ambient 2, 1/2 ≤ ‖z‖ → ‖z‖ ≤ 1 →
      (ψ (z 0,z 1) ≤ 0 ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    (z : Ambient 2) (unit : ‖z‖ ≤ 1) (raw : z 0 ≤ 0 ∨ z 1 ≤ 0) : ψ (z 0,z 1) ≤ 0 := by
  by_cases outer : 1/2 ≤ ‖z‖
  · exact (buffer z outer unit).mpr raw
  have coord (i : Fin 2) : z i ≤ 1/2 := by
    have b : |z i| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z i
    exact ((le_abs_self _).trans b).trans (le_of_not_ge outer)
  have axis (i : Fin 2) : ‖EuclideanSpace.single i (1/2:ℝ)‖ = 1/2 := by
    simp
  rcases raw with left|right
  · have p := (buffer (EuclideanSpace.single 1 (1/2)) (by rw [axis]) (by rw [axis]; norm_num)).mpr
      (Or.inl (by simp))
    have q : ψ (0,1/2) ≤ 0 := by simpa [PiLp.single_apply] using p
    exact (mono (show (z 0,z 1) ≤ ((0,1/2):ℝ × ℝ) from ⟨left,coord 1⟩)).trans q
  · have p := (buffer (EuclideanSpace.single 0 (1/2)) (by rw [axis]) (by rw [axis]; norm_num)).mpr
      (Or.inr (by simp))
    have q : ψ (1/2,0) ≤ 0 := by simpa [PiLp.single_apply] using p
    exact (mono (show (z 0,z 1) ≤ ((1/2,0):ℝ × ℝ) from ⟨coord 0,right⟩)).trans q

/-- The containment transfers through *any* chart in which both bodies
have the stated germ, independently of the parametrization of the rim. -/
theorem raw_body_subset_monotone_rounding {X Y : Type*} (κ : Y × Ambient 2 → X)
    {raw rounded : Set X} {ψ : ℝ × ℝ → ℝ} (mono : Monotone ψ)
    (buffer : ∀ z : Ambient 2, 1/2 ≤ ‖z‖ → ‖z‖ ≤ 1 →
      (ψ (z 0,z 1) ≤ 0 ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    (before : ∀ y z, ‖z‖ ≤ 1 → (κ (y,z) ∈ raw ↔ z 0 ≤ 0 ∨ z 1 ≤ 0))
    (after : ∀ y z, ‖z‖ ≤ 1 → (κ (y,z) ∈ rounded ↔ ψ (z 0,z 1) ≤ 0))
    (off : ∀ x, x ∉ κ '' (univ ×ˢ closedBall 0 1) → x ∈ raw → x ∈ rounded) :
    raw ⊆ rounded := by
  intro x hx
  by_cases inChart : x ∈ κ '' (univ ×ˢ closedBall 0 1)
  · obtain ⟨⟨y,z⟩,hz,rfl⟩ := inChart
    have unit := mem_closedBall_zero_iff.mp hz.2
    exact (after y z unit).mpr (raw_corner_subset_profile mono buffer z unit ((before y z unit).mp hx))
  · exact off x inChart hx

/-- The explicit groove removes an actual point of the raw handle.
Consequently its profile cannot have both partial derivatives nonnegative
in any corner coordinates in which the stated buffer is retained. -/
theorem concrete_groove_omits_handle_point (m : ℕ) [NeZero m] :
    ¬ handleBody m ⊆ ConcreteHandle.profileBody m (1/8) (ConcreteHandle.grooveSq (1/8)) := by
  let t : ℝ := 3 - 1/1024
  let x := EuclideanSpace.single (0 : Fin m) (2-(t/3)^2)
  have hx : ‖x‖ = 2-(t/3)^2 := by norm_num [x,t,PiLp.norm_single]
  have inside : (t,x) ∈ handleBody m := by
    rw [handleBody_slice]
    norm_num [t,hx]
  have arg : (ConcreteHandle.wallSq t-ConcreteHandle.capSq t)/((1/8:ℝ)/4)-1 ≤ -1/2 := by
    norm_num [ConcreteHandle.wallSq,ConcreteHandle.capSq,t]
  intro sub
  rcases sub inside with hh|hh
  · have h : ‖x‖^2 ≤ ConcreteHandle.grooveSq (1/8) t := hh.2
    have half := softStep_add_neg 0
    rw [neg_zero] at half
    have less := monotone_softStep (le_trans arg (by norm_num : (-1:ℝ)/2 ≤ 0))
    have gap : 0 < ConcreteHandle.wallSq t-ConcreteHandle.capSq t := by
      norm_num [ConcreteHandle.wallSq,ConcreteHandle.capSq,t]
    rw [hx,ConcreteHandle.grooveSq] at h
    change ConcreteHandle.wallSq t ≤ _ at h
    nlinarith [mul_pos gap (by linarith : 0 < 1-softStep ((ConcreteHandle.wallSq t-ConcreteHandle.capSq t)/((1/8:ℝ)/4)-1))]
  · have h : 2*(1/8:ℝ) ≤ abs (|t|-3) := hh.1
    norm_num [t] at h

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.monotone_corner_profile,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.raw_body_subset_monotone_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.concrete_groove_omits_handle_point] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.concrete_groove_omits_handle_point

import ExtendibilityPaper.SectionNine.BridgeCapBoundaryLocalRounding

/-! First exit along the fibres of a product.

A set in a product `Y × ℝ` is relatively closed in a box over an open base.
At each of its frontier points in the box it is, as a germ, the nonpositive
set of a smooth function whose derivative in the fibre direction is
positive there. Every fibre of the box meets the set and its complement.

Then every fibre meets the set in an initial segment. Its endpoint is the
only frontier point on the fibre and depends smoothly on the base point.
Neither a defining function on the box nor uniqueness of the crossing is
assumed. The fibre direction is the only direction tested. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
private theorem vertical_continuous (y : Y) : Continuous (fun s : ℝ => ((y,s) : Y × ℝ)) :=
  continuous_const.prodMk continuous_id

omit [FiniteDimensional ℝ Y] in
/-- At a zero with positive fibre derivative the fibre passes from the set
to its complement. -/
theorem vertical_crossing {A : Set (Y × ℝ)} {ψ : Y × ℝ → ℝ} {y : Y} {τ : ℝ}
    (dψ : DifferentiableAt ℝ ψ (y,τ)) (zero : ψ (y,τ)=0)
    (loc : ∀ᶠ z in 𝓝 (y,τ), (z∈A ↔ ψ z≤0)) (up : 0<fderiv ℝ ψ (y,τ) (0,1)) :
    (∀ᶠ s in 𝓝[<] τ, (y,s)∈A) ∧ ∀ᶠ s in 𝓝[>] τ, (y,s)∉A := by
  have dg : HasDerivAt (fun s : ℝ => ψ (y,s)) (fderiv ℝ ψ (y,τ) (0,1)) τ := by
    have h := (dψ.hasFDerivAt.comp τ (hasFDerivAt_prodMk_right (𝕜:=ℝ) y τ)).hasDerivAt
    simpa [Function.comp_def] using h
  have slopePos : ∀ᶠ s in 𝓝[≠] τ, 0<slope (fun s : ℝ => ψ (y,s)) τ s :=
    (hasDerivAt_iff_tendsto_slope.mp dg).eventually (lt_mem_nhds up)
  have locLine : ∀ᶠ s in 𝓝 τ, ((y,s)∈A ↔ ψ (y,s)≤0) :=
    (vertical_continuous y).continuousAt.eventually loc
  constructor
  · filter_upwards [slopePos.filter_mono (nhdsWithin_mono _ fun s (hs : s<τ) => hs.ne),
      self_mem_nhdsWithin,locLine.filter_mono nhdsWithin_le_nhds] with s hs lt mem
    have lt' : s<τ := lt
    rw [slope_def_field,zero,sub_zero] at hs
    apply mem.mpr
    by_contra pos
    exact (not_le.mpr hs) (div_nonpos_of_nonneg_of_nonpos (le_of_lt (not_le.mp pos))
      (sub_neg.mpr lt').le)
  · filter_upwards [slopePos.filter_mono (nhdsWithin_mono _ fun s (hs : τ < s) => hs.ne'),
      self_mem_nhdsWithin,locLine.filter_mono nhdsWithin_le_nhds] with s hs gt mem
    have gt' : τ < s := gt
    rw [slope_def_field,zero,sub_zero] at hs
    have pos := (div_pos_iff_of_pos_right (sub_pos.mpr gt')).mp hs
    exact fun h => (not_le.mpr pos) (mem.mp h)

/-- First exit along the fibres of a box. The set is relatively closed in
the box, has a local defining function with positive fibre derivative at
each of its frontier points there, and every fibre meets it and its
complement. The exit time lies in the fibre interval, is smooth, cuts each
fibre into the part inside and the part outside, and is the only frontier
point on its fibre. -/
theorem fibre_exit {A : Set (Y × ℝ)} {Γ : Set Y} (openΓ : IsOpen Γ) {lo hi : ℝ}
    (closed : ∀ y∈Γ, ∀ τ∈Ioo lo hi, (y,τ)∈closure A → (y,τ)∈A)
    (sign : ∀ y∈Γ, ∀ τ∈Ioo lo hi, (y,τ)∈frontier A → ∃ ψ : Y × ℝ → ℝ,
      ContDiffAt ℝ ∞ ψ (y,τ) ∧ (∀ᶠ z in 𝓝 (y,τ), (z∈A ↔ ψ z≤0)) ∧ 0<fderiv ℝ ψ (y,τ) (0,1))
    (inside : ∀ y∈Γ, ∃ τ∈Ioo lo hi, (y,τ)∈A) (outside : ∀ y∈Γ, ∃ τ∈Ioo lo hi, (y,τ)∉A) :
    ∃ a : Y → ℝ, (∀ y∈Γ, a y∈Ioo lo hi) ∧ (∀ y∈Γ, ContDiffAt ℝ ∞ a y) ∧
      (∀ y∈Γ, ∀ τ∈Ioo lo hi, ((y,τ)∈A ↔ τ≤a y)) ∧
      ∀ y∈Γ, ∀ τ∈Ioo lo hi, ((y,τ)∈frontier A ↔ τ=a y) := by
  classical
  let S (y : Y) : Set ℝ := {τ | τ∈Ioo lo hi ∧ (y,τ)∈A}
  let a (y : Y) := sSup (S y)
  have zeroAt {y : Y} (hy : y∈Γ) {τ : ℝ} (hτ : τ∈Ioo lo hi) (fr : (y,τ)∈frontier A)
      {ψ : Y × ℝ → ℝ} (cont : ContinuousAt ψ (y,τ)) (loc : ∀ᶠ z in 𝓝 (y,τ), (z∈A ↔ ψ z≤0)) :
      ψ (y,τ)=0 := by
    apply le_antisymm (loc.self_of_nhds.mp (closed y hy τ hτ fr.1))
    by_contra neg
    have near : ∀ᶠ z in 𝓝 ((y,τ) : Y × ℝ), z∈A := by
      filter_upwards [cont.eventually (Iio_mem_nhds (not_le.mp neg)),loc] with z lt mem
      exact mem.mpr (le_of_lt lt)
    exact fr.2 (mem_interior_iff_mem_nhds.mpr near)
  have cross {y : Y} (hy : y∈Γ) {τ : ℝ} (hτ : τ∈Ioo lo hi) (fr : (y,τ)∈frontier A) :
      (∀ᶠ s in 𝓝[<] τ, (y,s)∈A) ∧ ∀ᶠ s in 𝓝[>] τ, (y,s)∉A := by
    obtain ⟨ψ,smooth,loc,up⟩ := sign y hy τ hτ fr
    exact vertical_crossing (smooth.differentiableAt (by simp))
      (zeroAt hy hτ fr smooth.continuousAt loc) loc up
  have front {y : Y} {τ : ℝ} (mem : (y,τ)∈A) (out : ∃ᶠ s in 𝓝 τ, (y,s)∉A) :
      (y,τ)∈frontier A := by
    refine ⟨subset_closure mem,fun inner => out ?_⟩
    exact ((vertical_continuous y).continuousAt.eventually_mem
      (isOpen_interior.mem_nhds inner)).mono (fun _ h => not_not.mpr (interior_subset h))
  have down {y : Y} (hy : y∈Γ) {τ₀ τ₁ : ℝ} (h₀ : τ₀∈S y) (h₁ : τ₁∈Ioo lo hi) (le : τ₁≤τ₀) :
      (y,τ₁)∈A := by
    by_contra out
    let T : Set ℝ := {s | τ₁ ≤ s ∧ s ≤ τ₀ ∧ (y,s)∈A}
    have neT : T.Nonempty := ⟨τ₀,le,le_rfl,h₀.2⟩
    have bddT : BddBelow T := ⟨τ₁,fun s hs => hs.1⟩
    have lower : τ₁ ≤ sInf T := le_csInf neT fun s hs => hs.1
    have upper : sInf T≤τ₀ := csInf_le bddT ⟨le,le_rfl,h₀.2⟩
    have box : sInf T∈Ioo lo hi := ⟨h₁.1.trans_le lower,upper.trans_lt h₀.1.2⟩
    have memA : (y,sInf T)∈A := closed y hy _ box
      (map_mem_closure (vertical_continuous y) (csInf_mem_closure neT bddT) fun s hs => hs.2.2)
    have lt : τ₁ < sInf T := lt_of_le_of_ne lower (fun eq => out (by rw [eq]; exact memA))
    have gap : ∀ s∈Ioo τ₁ (sInf T), (y,s)∉A := fun s hs mem =>
      (not_le.mpr hs.2) (csInf_le bddT ⟨hs.1.le,hs.2.le.trans upper,mem⟩)
    have fr : (y,sInf T)∈frontier A := front memA
      (((eventually_of_mem (Ioo_mem_nhdsLT lt) gap).frequently).filter_mono nhdsWithin_le_nhds)
    obtain ⟨s,ins,hs⟩ := ((cross hy box fr).1.and (Ioo_mem_nhdsLT lt)).exists
    exact gap s hs ins
  have bdd (y : Y) : BddAbove (S y) := ⟨hi,fun τ hτ => hτ.1.2.le⟩
  have top {y : Y} (hy : y∈Γ) : a y∈S y := by
    obtain ⟨τi,hi₁,hi₂⟩ := inside y hy
    obtain ⟨τo,ho₁,ho₂⟩ := outside y hy
    have ne : (S y).Nonempty := ⟨τi,hi₁,hi₂⟩
    have below : ∀ τ∈S y, τ≤τo := fun τ hτ => by
      by_contra h
      exact ho₂ (down hy hτ ho₁ (not_le.mp h).le)
    have box : a y∈Ioo lo hi :=
      ⟨hi₁.1.trans_le (le_csSup (bdd y) ⟨hi₁,hi₂⟩),(csSup_le ne below).trans_lt ho₁.2⟩
    exact ⟨box,closed y hy _ box
      (map_mem_closure (vertical_continuous y) (csSup_mem_closure ne (bdd y)) fun s hs => hs.2)⟩
  have iff {y : Y} (hy : y∈Γ) {τ : ℝ} (hτ : τ∈Ioo lo hi) : (y,τ)∈A ↔ τ≤a y :=
    ⟨fun mem => le_csSup (bdd y) ⟨hτ,mem⟩,fun le => down hy (top hy) hτ le⟩
  have edge {y : Y} (hy : y∈Γ) : (y,a y)∈frontier A := by
    apply front (top hy).2
    have beyond : ∀ s∈Ioo (a y) hi, (y,s)∉A := fun s hs mem =>
      (not_le.mpr hs.1) ((iff hy ⟨(top hy).1.1.trans hs.1,hs.2⟩).mp mem)
    exact ((eventually_of_mem (Ioo_mem_nhdsGT (top hy).1.2) beyond).frequently).filter_mono
      nhdsWithin_le_nhds
  have unique {y : Y} (hy : y∈Γ) {τ : ℝ} (hτ : τ∈Ioo lo hi) (fr : (y,τ)∈frontier A) :
      τ=a y := by
    have le : τ≤a y := (iff hy hτ).mp (closed y hy τ hτ fr.1)
    by_contra ne
    obtain ⟨s,out,hs⟩ := ((cross hy hτ fr).2.and
      (Ioo_mem_nhdsGT (lt_of_le_of_ne le ne))).exists
    exact out ((iff hy ⟨hτ.1.trans hs.1,hs.2.trans (top hy).1.2⟩).mpr hs.2.le)
  have smoothA (y₀ : Y) (hy : y₀∈Γ) : ContDiffAt ℝ ∞ a y₀ := by
    have hτ : a y₀∈Ioo lo hi := (top hy).1
    have fr := edge hy
    obtain ⟨ψ,smooth,loc,up⟩ := sign y₀ hy (a y₀) hτ fr
    have zero : ψ (y₀,a y₀)=0 := zeroAt hy hτ fr smooth.continuousAt loc
    let z : Y × ℝ := (y₀,a y₀)
    let L := fderiv ℝ ψ z ∘L ContinuousLinearMap.inr ℝ Y ℝ
    let c := fderiv ℝ ψ z (0,1)
    have cne : c≠0 := up.ne'
    have hL : L=c • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp [L,c]
    have inv : L.IsInvertible := by
      apply ContinuousLinearMap.IsInvertible.of_inverse (g:=c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      · ext; simp [hL,smul_smul,cne]
      · ext; simp [hL,smul_smul,cne]
    let g := smooth.implicitFunction (by simp) inv
    have sg : ContDiffAt ℝ ∞ g y₀ := smooth.contDiffAt_implicitFunction (by simp) inv
    have base : g y₀=a y₀ := smooth.implicitFunction_apply_self (by simp) inv
    have tend : Tendsto (fun y : Y => ((y,g y) : Y × ℝ)) (𝓝 y₀) (𝓝 (y₀,a y₀)) := by
      have h : ContinuousAt (fun y : Y => ((y,g y) : Y × ℝ)) y₀ :=
        continuousAt_id.prodMk sg.continuousAt
      have h' : Tendsto (fun y : Y => ((y,g y) : Y × ℝ)) (𝓝 y₀) (𝓝 (y₀,g y₀)) := h
      rwa [base] at h'
    have near : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ ψ w :=
      ((smooth.of_le (show (1:WithTop ℕ∞)≤∞ by simp)).eventually (by simp)).mono
        (fun w h => h.differentiableAt (by simp))
    have slopeCont : ContinuousAt (fun w : Y × ℝ => fderiv ℝ ψ w ((0:Y),(1:ℝ))) z :=
      ((smooth.fderiv_right (m:=0) (by simp)).continuousAt).clm_apply continuousAt_const
    have slopePos : ∀ᶠ w in 𝓝 z, 0<fderiv ℝ ψ w ((0:Y),(1:ℝ)) :=
      slopeCont.eventually (Ioi_mem_nhds up)
    have inBox : ∀ᶠ y in 𝓝 y₀, g y∈Ioo lo hi :=
      sg.continuousAt.eventually (by rw [base]; exact isOpen_Ioo.mem_nhds hτ)
    apply sg.congr_of_eventuallyEq
    filter_upwards [smooth.eventually_apply_implicitFunction (by simp) inv,openΓ.mem_nhds hy,
      inBox,tend.eventually near,tend.eventually slopePos,tend.eventually loc.eventually_nhds,
      tend.eventually loc] with y eq hyΓ box dy slope locy memy
    have zy : ψ (y,g y)=0 := eq.trans zero
    have insideA : (y,g y)∈A := memy.mpr zy.le
    have fry : (y,g y)∈frontier A := front insideA
      (((vertical_crossing dy zy locy slope).2.frequently).filter_mono nhdsWithin_le_nhds)
    exact (unique hyΓ box fry).symm
  exact ⟨a,fun y hy => (top hy).1,smoothA,fun y hy τ hτ => iff hy hτ,
    fun y hy τ hτ => ⟨unique hy hτ,fun h => h ▸ edge hy⟩⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.vertical_crossing,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.fibre_exit] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.fibre_exit

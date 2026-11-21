import ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBallPath
import ExtendibilityPaper.Geometry.SmoothHoledBallConfinedPlacement
import ExtendibilityPaper.Geometry.TameRelativeConfinedDilation
import ExtendibilityPaper.Geometry.TameRelativeFamilyStart
import ExtendibilityPaper.Geometry.TamePointMapExt

/-! Actual initial endpoint restoration at the original prescribed radius.
The confined correction and amplified middle motion use one canonical
reference, including its full closed outer collar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall
open TameParameterSpace TameRelative
variable {d : ℕ} [NeZero d]

theorem exists_initial_restored_relative_path
    (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (g : Ambient d→ℝ)
    (hH : ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2))
    (hg : ContDiff ℝ ∞ g) {a B : ℝ} {c : Ambient d} (hB : 0<B)
    (hhole : {z | g z≤a} ⊆ ball c B)
    (hreg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
    (hfix : ∀t∈Icc (0:ℝ) 1, ∀z, z∉ball c B → H t z=z)
    (hzero : ∀z, H 0 z=z) {Q : ℝ} (hQ : 0<Q)
    (htube : InjOn (NormalTube.normalMap Subtype.val
      (fun z : {z:Ambient d // g z=a} => SmoothLevel.normal g z.val))
      (univ ×ˢ Ioo (-Q) Q))
    (hshape : ∀z:Ambient d, g z=a → ∀v:Ambient d,
      fderiv ℝ g z v=0 → Q*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖) :
    ∃A : ℝ, ∃hA : 0<A, B+Q<A ∧ ∃s : ℝ, ∃hs : 1≤s,
      ∃L : ℝ, 2*s*A+2*Q<L ∧ ∃hL : 0<L,
        ∃hholeL : {z | g z≤a} ⊆ ball c L,
          let reg₀ := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
          letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg₀
          letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg₀
          letI := SmoothHoledBall.source_isManifold hg hL hholeL reg₀
          letI := SmoothHoledBall.boundary_isManifold hg hL hholeL reg₀
          ∃ref : Reference (SmoothHoledBall.immersedRegion hg hL hholeL reg₀).boundary Q
              (SmoothHoledBall.outerBoundary g a c L),
            (∀x, ref.base.f.map x=x.val) ∧
            ref.base.f.map '' ref.collar.region={x:Ambient d | L-Q≤dist x c ∧ dist x c≤L} ∧
            ∃q₁ : Region ref, ∃γ : Path (Region.basePoint ref) q₁,
              (∀x, q₁.val.f.map x=ConfinedDilation.isotopy c hA hs 1 (H 1 x.val)) ∧
              (∀u x, L-Q≤dist x.val c → (γ u).val.f.map x=x.val) := by
  obtain ⟨A,hA,hBA,s,hs,L,hgap,hL,hholeL,p₀,p₁,γ,hγ,hγfixed⟩ :=
    exists_fixedSource_amplified_path H g hH hg hB hhole hreg hfix hQ
  let reg₀ := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
  letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg₀
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg₀
  letI := SmoothHoledBall.source_isManifold hg hL hholeL reg₀
  letI := SmoothHoledBall.boundary_isManifold hg hL hholeL reg₀
  have hsA : 0<s*A := mul_pos (zero_lt_one.trans_le hs) hA
  have hQL : Q<L := by nlinarith
  have hBL : B≤L-2*Q := by nlinarith
  have hdepth : {z | g z=a} ⊆ closedBall c (L-2*Q) :=
    fun z hz => (hhole hz.le).le.trans hBL
  let ref := SmoothHoledBall.relativeReference hg hL hholeL reg₀ hQ hQL hdepth htube hshape
  let K := (SmoothHoledBall.outerBoundary g a c L)ᶜ
  have hK : IsClopen K := SmoothHoledBall.isClopen_movingBoundary hg hL hholeL
  have hplace : ref.base.ConfinedCollarPlacement K c A s :=
    SmoothHoledBall.point_confinedCollarPlacement hg hL hholeL reg₀ hQ hQL.le hdepth
      htube hshape hhole hBA hA hs (by nlinarith)
  have hfixed : SmoothHoledBall.outerBoundary g a c L ⊆ Kᶜ := by simp [K]
  let qD := (Region.basePoint ref).confinedDilationAt K c hA hs hplace hK hfixed 1
  let δ := (Region.basePoint ref).confinedDilationPath K c hA hs hplace hK hfixed
  have hp₀ : p₀=qD.val := by
    apply Point.eq_of_map_eq
    intro x
    have hh := hγ 0 x
    rw [γ.source,Real.smoothTransition.zero_of_nonpos (by norm_num),hzero] at hh
    exact hh
  let γ' : Path qD.val p₁ := hp₀ ▸ γ
  have hγ' (u : unitInterval) : γ' u=γ u := by subst p₀; rfl
  obtain ⟨q₁,hq₁,ε,hε⟩ := ref.lift_path_from_region qD γ' (by
    intro u n hn
    rw [hγ']
    apply hγfixed
    change L-Q≤dist n.val c
    change dist n.val c=L at hn
    linarith)
  refine ⟨A,hA,hBA,s,hs,L,hgap,hL,hholeL,ref,(fun _ => rfl),?_,q₁,δ.trans ε,?_,?_⟩
  · exact SmoothHoledBall.relativeReference_region_image hg hL hholeL reg₀ hQ hQL hdepth htube hshape
  · intro x
    rw [hq₁]
    have hh := hγ 1 x
    rw [γ.target,Real.smoothTransition.one_of_one_le (by norm_num)] at hh
    exact hh
  · intro u x hx
    rw [Path.trans_apply]
    split_ifs
    · change ConfinedDilation.isotopy c hA hs _ x.val=x.val
      apply ConfinedDilation.isotopy_exterior
      nlinarith
    · rw [hε,hγ']
      exact hγfixed _ x hx

end ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_initial_restored_relative_path
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"

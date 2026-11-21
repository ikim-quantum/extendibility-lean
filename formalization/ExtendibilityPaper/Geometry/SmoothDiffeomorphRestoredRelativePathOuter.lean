import ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBallOuter
import ExtendibilityPaper.Geometry.SmoothDiffeomorphRestoredRelativePath

/-! One amplification and one threshold suffice for every larger outer ball.
Both endpoint corrections are genuine paths at the original radius, and
all paths fix the whole original closed outer collar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall
open TameParameterSpace TameRelative SmoothDiffeomorphMovingHoledBall
open SmoothDiffeomorphTransportedLevel
variable {d : ℕ} [NeZero d]

theorem exists_fixedSource_amplified_path_all_outer
    (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (g : Ambient d→ℝ)
    (hH : ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2))
    (hg : ContDiff ℝ ∞ g) {a B : ℝ} {c : Ambient d} (hB : 0<B)
    (hhole : {z | g z≤a} ⊆ ball c B)
    (hreg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
    (hfix : ∀t∈Icc (0:ℝ) 1, ∀z, z∉ball c B → H t z=z)
    {Q : ℝ} (hQ : 0<Q) :
    ∃A : ℝ, ∃hA : 0<A, B+Q<A ∧ ∃s : ℝ, ∃hs : 1≤s,
      ∃L₀ : ℝ, 0<L₀ ∧ ∀L : ℝ, L₀≤L → 2*s*A+2*Q<L ∧ ∃hL : 0<L,
        ∃hholeL : {z | g z≤a} ⊆ ball c L,
          let reg₀ := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
          letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg₀
          letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg₀
          letI := SmoothHoledBall.source_isManifold hg hL hholeL reg₀
          letI := SmoothHoledBall.boundary_isManifold hg hL hholeL reg₀
          ∃p₀ p₁ : Point (SmoothHoledBall.immersedRegion hg hL hholeL reg₀).boundary Q,
            ∃γ : Path p₀ p₁,
              (∀u x, (γ u).f.map x=ConfinedDilation.isotopy c hA hs 1
                (H (Real.smoothTransition u.val) x.val)) ∧
              (∀u x, L-Q≤dist x.val c → (γ u).f.map x=x.val) := by
  obtain ⟨A,hA,hBA,s,hs,L₀,hL₀,houter⟩ :=
    exists_fixedSource_amplification_all_outer H g hH hg isCompact_Icc hB hhole hreg hfix hQ
  refine ⟨A,hA,hBA,s,hs,L₀,hL₀,?_⟩
  intro L hlarge
  obtain ⟨hgap,hL,hholeL,htame,hfixed,_hlevels⟩ := houter L hlarge
  let reg₀ := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg₀
  let := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg₀
  let := SmoothHoledBall.source_isManifold hg hL hholeL reg₀
  let := SmoothHoledBall.boundary_isManifold hg hL hholeL reg₀
  let f₀ := SmoothHoledBall.immersedRegion hg hL hholeL reg₀
  let F := ConfinedDilation.postcomposeFamily H c hA hs
  have hF : ContDiff ℝ ∞ (fun p : ℝ×Ambient d => F p.1 p.2) :=
    ConfinedDilation.contDiff_postcomposeFamily H c hA hs hH
  have ht : ∀t∈Icc (0:ℝ) 1, (f₀.postcompose (F t)).IsTame Q := htame
  refine ⟨hgap,hL,hholeL,
    TameClampedAmbientFamily.point f₀ F ht 0,TameClampedAmbientFamily.point f₀ F ht 1,
    TameClampedAmbientFamily.path f₀ F hF ht,?_,?_⟩
  · exact fun _ _ => rfl
  · intro u x hx
    exact hfixed _ (SmoothDiffeomorphClampedFamily.parameter_mem u.val) x.val hx


theorem exists_initial_restored_relative_path_all_outer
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
      ∃L₀ : ℝ, 0<L₀ ∧ ∀L : ℝ, L₀≤L → 2*s*A+2*Q<L ∧ ∃hL : 0<L,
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
  obtain ⟨A,hA,hBA,s,hs,L₀,hL₀,houter⟩ :=
    exists_fixedSource_amplified_path_all_outer H g hH hg hB hhole hreg hfix hQ
  refine ⟨A,hA,hBA,s,hs,L₀,hL₀,?_⟩
  intro L hlarge
  obtain ⟨hgap,hL,hholeL,p₀,p₁,γ,hγ,hγfixed⟩ := houter L hlarge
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
  refine ⟨hgap,hL,hholeL,ref,(fun _ => rfl),?_,q₁,δ.trans ε,?_,?_⟩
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


theorem exists_restored_relative_path_all_outer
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
      fderiv ℝ g z v=0 → Q*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖)
    (htube₁ : InjOn (NormalTube.normalMap Subtype.val
      (fun z : {z:Ambient d // SmoothDiffeomorphTransportedLevel.function H g 1 z=a} =>
        SmoothLevel.normal (SmoothDiffeomorphTransportedLevel.function H g 1) z.val))
      (univ ×ˢ Ioo (-Q) Q))
    (hshape₁ : ∀z:Ambient d, SmoothDiffeomorphTransportedLevel.function H g 1 z=a → ∀v:Ambient d,
      fderiv ℝ (SmoothDiffeomorphTransportedLevel.function H g 1) z v=0 →
      Q*‖fderiv ℝ (SmoothLevel.normal (SmoothDiffeomorphTransportedLevel.function H g 1)) z v‖≤‖v‖) :
    ∃A : ℝ, ∃_hA : 0<A, B+Q<A ∧ ∃s : ℝ, ∃_hs : 1≤s,
      ∃L₀ : ℝ, 0<L₀ ∧ ∀L : ℝ, L₀≤L → 2*s*A+2*Q<L ∧ ∃hL : 0<L,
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
              (∀x, q₁.val.f.map x=H 1 x.val) ∧
              (∀u x, L-Q≤dist x.val c → (γ u).val.f.map x=x.val) := by
  obtain ⟨A,hA,hBA,s,hs,L₀,hL₀,houter⟩ :=
    exists_initial_restored_relative_path_all_outer H g hH hg hB hhole hreg hfix hzero hQ htube hshape
  refine ⟨A,hA,hBA,s,hs,L₀,hL₀,?_⟩
  intro L hlarge
  obtain ⟨hgap,hL,hholeL,ref,href,hcollar,qD,γ,hend,hγfixed⟩ := houter L hlarge
  let reg₀ := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
  letI := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg₀
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg₀
  letI := SmoothHoledBall.source_isManifold hg hL hholeL reg₀
  letI := SmoothHoledBall.boundary_isManifold hg hL hholeL reg₀
  have hsA : 0<s*A := mul_pos (zero_lt_one.trans_le hs) hA
  have hQL : Q<L := by nlinarith
  have hBL : B≤L-2*Q := by nlinarith
  have ht1 : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hfixL : ∀t∈Icc (0:ℝ) 1, ∀z, z∉ball c L → H t z=z := by
    intro t ht z hz
    apply hfix t ht z
    intro hzB
    apply hz
    change dist z c<L
    change dist z c<B at hzB
    linarith
  let g₁ := function H g 1
  have hg₁ : ContDiff ℝ ∞ g₁ := contDiff_function H g hg 1
  have hhole₁ := hole_subset_ball H g hholeL hfixL 1 ht1
  have hsmall₁ := hole_subset_ball H g hhole hfix 1 ht1
  have hreg₁ := level_regular H g hg hreg 1
  letI := SmoothHoledBall.sourceChartedSpace hg₁ hL hhole₁ hreg₁
  letI := SmoothHoledBall.boundaryChartedSpace hg₁ hL hhole₁ hreg₁
  have hdepth₁ : {z | g₁ z=a} ⊆ closedBall c (L-2*Q) :=
    fun z hz => (hsmall₁ hz.le).le.trans hBL
  let p₁ := SmoothHoledBall.point hg₁ hL hhole₁ hreg₁ hQ hQL.le hdepth₁ htube₁ hshape₁
  let e := sourceReparametrization H g hg hL hholeL hreg hfixL 1 ht1
  let p := e.point p₁
  let K₁ := (SmoothHoledBall.outerBoundary g₁ a c L)ᶜ
  let K := e.boundary ⁻¹' K₁
  have hplace₁ : p₁.ConfinedCollarPlacement K₁ c A s :=
    SmoothHoledBall.point_confinedCollarPlacement hg₁ hL hhole₁ hreg₁ hQ hQL.le hdepth₁
      htube₁ hshape₁ hsmall₁ hBA hA hs (by nlinarith)
  have hplace : p.ConfinedCollarPlacement K c A s := e.confinedCollarPlacement p₁ K₁ c hplace₁
  have hK : IsClopen K :=
    (SmoothHoledBall.isClopen_movingBoundary hg₁ hL hhole₁).preimage e.boundary.continuous
  have houter := sourceReparametrization_preimage_outerBoundary H g hg hL hholeL hreg hfixL 1 ht1
  have hfixed : SmoothHoledBall.outerBoundary g a c L ⊆ Kᶜ := by
    change SmoothHoledBall.outerBoundary g a c L ⊆ (e.boundary ⁻¹' K₁)ᶜ
    simpa only [K₁,preimage_compl,compl_compl] using houter.symm.subset
  have hpmap (x : SmoothHoledBall.Source g a c L) : p.f.map x=H 1 x.val := rfl
  obtain ⟨q₁,hq₁,δ,hδ⟩ := ref.restore_confined_endpoint qD p K c hA hs hplace hK hfixed (by
    intro n hn
    rw [hpmap,href]
    apply hfix 1 ht1
    change ¬dist n.val c<B
    change dist n.val c=L at hn
    rw [hn]
    linarith) (by intro x; rw [hpmap]; exact hend x)
  refine ⟨hgap,hL,hholeL,ref,href,hcollar,q₁,γ.trans δ,?_,?_⟩
  · intro x
    rw [hq₁,hpmap]
  · intro u x hx
    rw [Path.trans_apply]
    split_ifs
    · exact hγfixed _ x hx
    · rw [hδ,hpmap,hfix 1 ht1 x.val (by change ¬dist x.val c<B; linarith)]
      apply ConfinedDilation.isotopy_exterior
      nlinarith


end ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall
open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_fixedSource_amplified_path_all_outer,
    ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_initial_restored_relative_path_all_outer,
    ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_restored_relative_path_all_outer] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

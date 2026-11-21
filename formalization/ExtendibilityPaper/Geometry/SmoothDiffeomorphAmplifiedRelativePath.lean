import ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBallPath
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallReference

/-! # Prescribed-radius relative paths for the amplified hole family

The reference, its entire embedded closed outer collar, the continuous
relative family and its path are all constructed on the original source.
The endpoints are the amplified original endpoints. Restoring either endpoint
requires its separate original-radius confined correction.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall
open TameParameterSpace TameRelative SmoothDiffeomorphMovingHoledBall
open SmoothDiffeomorphTransportedLevel
variable {d : ℕ} [NeZero d]

theorem exists_amplified_relative_path
    (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (g : Ambient d→ℝ)
    (hH : ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2))
    (hg : ContDiff ℝ ∞ g) {a B : ℝ} {c : Ambient d} (hB : 0<B)
    (hhole : {z | g z≤a} ⊆ ball c B)
    (hreg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
    (hfix : ∀t∈Icc (0:ℝ) 1, ∀z, z∉ball c B → H t z=z)
    {Q : ℝ} (hQ : 0<Q) :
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
            ref.base.f.map '' ref.collar.region={x:Ambient d | L-Q≤dist x c ∧ dist x c≤L} ∧
            ∃q₁ : Region ref, ∃γ : Path (Region.basePoint ref) q₁,
              (∀u x, (γ u).val.f.map x=ConfinedDilation.isotopy c hA hs 1
                (H (Real.smoothTransition u.val) x.val)) ∧
              (∀u x, L-Q≤dist x.val c → (γ u).val.f.map x=x.val) := by
  obtain ⟨A,hA,hBA,s,hs,L,hgap,hL,hholeL,htame,hfixed,hlevels⟩ :=
    exists_fixedSource_amplification H g hH hg isCompact_Icc hB hhole hreg hfix hQ
  let reg₀ := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg₀
  let := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg₀
  let := SmoothHoledBall.source_isManifold hg hL hholeL reg₀
  let := SmoothHoledBall.boundary_isManifold hg hL hholeL reg₀
  let f₀ := SmoothHoledBall.immersedRegion hg hL hholeL reg₀
  let F := ConfinedDilation.postcomposeFamily H c hA hs
  have hF : ContDiff ℝ ∞ (fun p : ℝ×Ambient d => F p.1 p.2) :=
    ConfinedDilation.contDiff_postcomposeFamily H c hA hs hH
  have hFfix : ∀t∈Icc (0:ℝ) 1, ∀z, z∉ball c L → F t z=z := by
    intro t ht z hz
    change ¬dist z c<L at hz
    exact hfixed t ht z (by linarith [not_lt.mp hz])
  have ht0 : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hsA : 0<s*A := mul_pos (zero_lt_one.trans_le hs) hA
  have hQL : Q<L := by nlinarith
  have hdepth : s*A≤L-2*Q := by nlinarith
  have hd := hlevels 0 ht0
  have hdeep : {z | function F g 0 z=a} ⊆ closedBall c (L-2*Q) :=
    fun z hz => (hd.2.2.2.2 hz.le).le.trans hdepth
  obtain ⟨ref,href,hcollar⟩ := exists_reference_at_radius F g hg hL hholeL hreg hFfix 0 ht0
    hQ hQL hdeep hd.2.2.1 hd.2.2.2.1
  have ht : ∀t∈Icc (0:ℝ) 1, (f₀.postcompose (F t)).IsTame Q := htame
  let p := TameClampedAmbientFamily.point f₀ F ht
  have hp : Continuous p := TameClampedAmbientFamily.continuous_point f₀ F hF ht
  have hp0 : p 0=ref.base := by
    apply Point.eq_of_immersion_eq
    rw [TameClampedAmbientFamily.point_zero_f]
    exact href.symm
  have hbase_map (x : SmoothHoledBall.Source g a c L) : ref.base.f.map x=F 0 x.val :=
    congrArg (fun f => f.map x) href
  have hpfix : ∀u n, n∈SmoothHoledBall.outerBoundary g a c L →
      (p u).f.map (f₀.boundary.inclusion n)=ref.base.f.map (f₀.boundary.inclusion n) := by
    intro u n hn
    rw [hbase_map]
    change F (Real.smoothTransition u) n.val=F 0 n.val
    have hout : L-Q≤dist n.val c := by change dist n.val c=L at hn; linarith
    rw [hfixed _ (SmoothDiffeomorphClampedFamily.parameter_mem u) _ hout,hfixed _ ht0 _ hout]
  obtain ⟨q,hq,heq⟩ := ref.covers_fixed_boundary_family p hp 0 hp0 hpfix
  have hq0 : q 0=Region.basePoint ref := Subtype.ext ((heq 0).trans hp0)
  let γ : Path (Region.basePoint ref) (q 1) := {
    toFun u := q u.val
    continuous_toFun := hq.comp continuous_subtype_val
    source' := hq0
    target' := rfl }
  refine ⟨A,hA,hBA,s,hs,L,hgap,hL,hholeL,ref,hcollar,q 1,γ,?_,?_⟩
  · intro u x
    change (q u.val).val.f.map x=_
    rw [heq]
    rfl
  · intro u x hx
    change (q u.val).val.f.map x=_
    rw [heq]
    exact hfixed _ (SmoothDiffeomorphClampedFamily.parameter_mem u.val) x.val hx

end ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_amplified_relative_path
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"

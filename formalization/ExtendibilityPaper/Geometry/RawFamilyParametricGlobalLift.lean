import ExtendibilityPaper.Geometry.RawFamilyParametricNormalLift
import ExtendibilityPaper.Geometry.RawFamilyParametricGluing
import ExtendibilityPaper.Geometry.RawFamilyLocalNormalLiftSmooth

/-! The actual local parameter-dependent normal lifts glue over the compact
parameter--boundary product. The gluing retains both source labels, and its
single positive width comes from compactness of that product. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped NNReal ContDiff Manifold

namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
  [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [CompactSpace P] [T2Space P]

/-- One jointly continuous normal strip is constructed for the whole
compact family. The open relation records exactly which physical source
sheet is used at every parameter and boundary label. -/
theorem exists_uniform_parametric_normal_lift
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N) (hb : ∀ p, f.boundary = (g p).boundary)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : P × M => (g p.1).map p.2)) :
    ∃ (ε : ℝ) (L : (P × N) × ℝ → M) (W : Set ((P × N) × M)),
      0 < ε ∧ IsOpen W ∧
      (∀ p n, ((p, n), (g p).boundary.inclusion n) ∈ W) ∧
      (∀ p n, InjOn (g p).map {m | ((p, n), m) ∈ W}) ∧
      ContinuousOn L (univ ×ˢ Ico 0 ε) ∧
      (∀ p n, L ((p, n), 0) = (g p).boundary.inclusion n) ∧
      ∀ p n, ∀ t ∈ Ico 0 ε,
        ((p, n), L ((p, n), t)) ∈ W ∧ L ((p, n), t) ∈ u.chart.target ∧
        (g p).map (L ((p, n), t)) =
          (g p).boundaryMap n - t • (u.inducedNormal hR (g p) (hb p)).map n := by
  let F : P × M → P × Ambient d := fun p => (p.1, (g p.1).map p.2)
  have hFc : Continuous F := continuous_fst.prodMk hF.continuous
  let b : P × N → P × M := fun p => (p.1, f.boundary.inclusion p.2)
  have hbc : Continuous b := continuous_fst.prodMk
    (f.boundary.inclusion.contMDiff.continuous.comp continuous_snd)
  let ray : (P × N) × ℝ → P × Ambient d := fun p =>
    (p.1.1, (g p.1.1).boundaryMap p.1.2 -
      p.2 • (u.inducedNormal hR (g p.1.1) (hb p.1.1)).map p.1.2)
  have hi : ∀ pn : P × N, ∃ V : Set (P × M), IsOpen V ∧ b pn ∈ V ∧ InjOn F V := by
    rintro ⟨p, n⟩
    obtain ⟨U, W, O, ε, L, hU, hpU, _, _, hO, hnO, _, _, hinj, _, _⟩ :=
      u.exists_local_parametric_normal_lift hR g hb hF p n
    refine ⟨U ×ˢ O, hU.prod hO, ⟨hpU, hnO⟩, ?_⟩
    intro x hx y hy he
    have he' : (x.1, (g x.1).map x.2) = (y.1, (g y.1).map y.2) := he
    obtain ⟨hparam, hphys⟩ := Prod.mk.inj he'
    apply Prod.ext hparam
    apply hinj x.1 hx.1 hx.2 hy.2
    simpa only [hparam] using hphys
  have hlocal : ∀ pn : P × N, ∃ (V : Set (P × N)) (ε : ℝ)
      (J : (P × N) × ℝ → P × M), IsOpen V ∧ pn ∈ V ∧ 0 < ε ∧
      ContinuousOn J (V ×ˢ Ico 0 ε) ∧ (∀ x ∈ V, J (x, 0) = b x) ∧
      ∀ x ∈ V, ∀ t ∈ Ico 0 ε, F (J (x, t)) = ray (x, t) := by
    rintro ⟨p, n⟩
    obtain ⟨U, W, O, ε, L, hU, hpU, hW, hnW, _, _, hε, hL, _, hzero, hphys⟩ :=
      u.exists_local_parametric_normal_lift hR g hb hF p n
    refine ⟨U ×ˢ W, ε, fun q => (q.1.1, L q), hU.prod hW, ⟨hpU, hnW⟩,
      hε, ((continuous_fst.comp continuous_fst).continuousOn.prodMk hL), ?_, ?_⟩
    · intro q hq
      change (q.1, L (q, 0)) = (q.1, f.boundary.inclusion q.2)
      apply Prod.ext
      · rfl
      · exact (hzero q.1 hq.1 q.2 hq.2).trans (by rw [← hb q.1])
    · intro q hq t ht
      exact Prod.ext rfl (hphys q.1 hq.1 q.2 hq.2 t ht).2
  have hbmargin : ∀ pn : P × N, b pn ∈ (univ : Set P) ×ˢ u.chart.target := by
    intro pn
    refine ⟨mem_univ _, ?_⟩
    change f.boundary.inclusion pn.2 ∈ u.chart.target
    rw [← u.boundary_eq]
    exact u.chart.map_source (u.boundary_mem_source hR pn.2)
  obtain ⟨ε, J, W₀, hε, hW₀, hWzero, hWinj, hJ, hJzero, hJphys⟩ :=
    exists_uniform_continuous_inward_lift_at_boundary F hFc b hbc hi ray
      (univ ×ˢ u.chart.target) (isOpen_univ.prod u.chart.open_target) hbmargin hlocal
  let L : (P × N) × ℝ → M := fun q => (J q).2
  let W : Set ((P × N) × M) :=
    (fun q : (P × N) × M => (q.1, (q.1.1, q.2))) ⁻¹' W₀
  have hWo : IsOpen W := hW₀.preimage
    (continuous_fst.prodMk ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  refine ⟨ε, L, W, hε, hWo, ?_, ?_, hJ.snd, ?_, ?_⟩
  · intro p n
    have hh := hWzero (p, n)
    simpa only [W, b, mem_preimage, hb p] using hh
  · intro p n m hm m' hm' he
    have hh := hWinj (p, n) hm hm' (show F (p, m) = F (p, m') from Prod.ext rfl he)
    exact (Prod.mk.inj hh).2
  · intro p n
    have hh := congrArg Prod.snd (hJzero (p, n))
    simpa only [L, b, hb p] using hh
  · intro p n t ht
    have hh := hJphys (p, n) t ht
    have hparam : (J ((p, n), t)).1 = p := (Prod.mk.inj hh.2.2).1
    have hphysical : (g p).map (L ((p, n), t)) =
        (g p).boundaryMap n - t • (u.inducedNormal hR (g p) (hb p)).map n := by
      have he := (Prod.mk.inj hh.2.2).2
      change (g (J ((p, n), t)).1).map (J ((p, n), t)).2 = _ at he
      simpa only [hparam, L] using he
    refine ⟨?_, hh.2.1.2, hphysical⟩
    change ((p, n), (p, (J ((p, n), t)).2)) ∈ W₀
    have heqJ : J ((p, n), t) = (p, (J ((p, n), t)).2) := Prod.ext hparam rfl
    have hmember := hh.1
    rw [heqJ] at hmember
    exact hmember

/-- The same common continuous strip is smooth in the source variables
for every family member. Smoothness is derived from the exact physical
equation and the reference source chart. -/
theorem exists_uniform_parametric_smooth_normal_lift
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N) (hb : ∀ p, f.boundary = (g p).boundary)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : P × M => (g p.1).map p.2)) :
    ∃ (ε : ℝ) (L : (P × N) × ℝ → M), 0 < ε ∧
      ContinuousOn L (univ ×ˢ Ico 0 ε) ∧
      (∀ p, ContMDiffOn ((𝓡 (d - 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ d) ∞
        (fun z : N × ℝ => L ((p, z.1), z.2)) (univ ×ˢ Ico 0 ε)) ∧
      (∀ p n, L ((p, n), 0) = (g p).boundary.inclusion n) ∧
      ∀ p n, ∀ t ∈ Ico 0 ε, L ((p, n), t) ∈ u.chart.target ∧
        (g p).map (L ((p, n), t)) =
          (g p).boundaryMap n - t • (u.inducedNormal hR (g p) (hb p)).map n := by
  obtain ⟨ε, L, W, hε, _, _, _, hL, hzero, hphys⟩ :=
    u.exists_uniform_parametric_normal_lift hR g hb hF
  refine ⟨ε, L, hε, hL, ?_, hzero, fun p n t ht => (hphys p n t ht).2⟩
  intro p
  have hLc : ContinuousOn (fun z : N × ℝ => L ((p, z.1), z.2)) (univ ×ˢ Ico 0 ε) :=
    hL.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨mem_univ _, hz.2⟩)
  exact u.contMDiffOn_normal_lift hR (g p) (hb p) isOpen_univ hLc
    (fun z hz => (hphys p z.1 z.2 hz.2).2.1)
    (fun z hz => (hphys p z.1 z.2 hz.2).2.2)

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_parametric_normal_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_parametric_smooth_normal_lift] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

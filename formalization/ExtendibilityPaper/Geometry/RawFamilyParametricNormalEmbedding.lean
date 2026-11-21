import ExtendibilityPaper.Geometry.RawFamilyParametricGlobalLift
import ExtendibilityPaper.Geometry.RawFamilyParametricNormalTube
import ExtendibilityPaper.Geometry.RawFamilyGlobalNormalEmbedding

/-! Compactness promotes the actual local normal-ray inverse estimates
to a common source-injective strip for the entire raw smooth family. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped NNReal ContDiff Manifold

namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
  [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [CompactSpace P] [T2Space P]

/-- One positive width makes every actual source lift injective, while
retaining joint continuity and smoothness of each source slice. -/
theorem exists_uniform_parametric_injective_normal_lift
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N) (hb : ∀ p, f.boundary = (g p).boundary)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : P × M => (g p.1).map p.2)) :
    ∃ (ε : ℝ) (L : (P × N) × ℝ → M), 0 < ε ∧
      ContinuousOn L (univ ×ˢ Ico 0 ε) ∧
      (∀ p, ContMDiffOn ((𝓡 (d - 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ d) ∞
        (fun z : N × ℝ => L ((p, z.1), z.2)) (univ ×ˢ Ico 0 ε)) ∧
      (∀ p, InjOn (fun z : N × ℝ => L ((p, z.1), z.2)) (univ ×ˢ Ico 0 ε)) ∧
      (∀ p n, L ((p, n), 0) = (g p).boundary.inclusion n) ∧
      ∀ p n, ∀ t ∈ Ico 0 ε, L ((p, n), t) ∈ u.chart.target ∧
        (g p).map (L ((p, n), t)) =
          (g p).boundaryMap n - t • (u.inducedNormal hR (g p) (hb p)).map n := by
  obtain ⟨ε, L, hε, hLc, hLs, hzero, hphys⟩ :=
    u.exists_uniform_parametric_smooth_normal_lift hR g hb hF
  obtain ⟨κ, hκ, hcurv⟩ := u.exists_uniform_inducedNormal_curvatureBound hR g hb hF
  let ν : ∀ p, (g p).UnitNormal := fun p => u.inducedNormal hR (g p) (hb p)
  have hB : ContMDiff (IP.prod (𝓡 (d - 1))) (𝓡 d) ∞
      (fun q : P × N => (g q.1).boundaryMap q.2) := by
    have hh := hF.comp (contMDiff_fst.prodMk (f.boundary.inclusion.contMDiff.comp contMDiff_snd))
    convert hh using 1
    funext q
    change (g q.1).map ((g q.1).boundary.inclusion q.2) =
      (g q.1).map (f.boundary.inclusion q.2)
    rw [hb q.1]
  have hN := u.contMDiff_inducedNormal_joint hR g hb hF
  let F : P × M → P × Ambient d := fun p => (p.1, (g p.1).map p.2)
  let b : P × N → P × M := fun p => (p.1, (g p.1).boundary.inclusion p.2)
  let ray : (P × N) × ℝ → P × Ambient d := fun q =>
    (q.1.1, (g q.1.1).boundaryMap q.1.2 - q.2 • (ν q.1.1).map q.1.2)
  let J : (P × N) × ℝ → P × M := fun q => (q.1.1, L q)
  have hbi : Function.Injective b := by
    rintro ⟨p, n⟩ ⟨q, m⟩ he
    have he' : (p, (g p).boundary.inclusion n) = (q, (g q).boundary.inclusion m) := he
    have hpq := (Prod.mk.inj he').1
    subst q
    exact Prod.ext rfl ((g p).boundary.embedding.injective (Prod.mk.inj he').2)
  have hJc : ContinuousOn J (univ ×ˢ Ico 0 ε) :=
    (continuous_fst.comp continuous_fst).continuousOn.prodMk hLc
  have hlocal : ∀ pn : P × N, ∃ U, IsOpen U ∧ (pn, (0 : ℝ)) ∈ U ∧ InjOn ray U := by
    rintro ⟨p, n⟩
    obtain ⟨V, hV, hnV, hinj⟩ :=
      WorkingCollar.signedNormalTube_eventually_injOn_open g ν hB hN p hκ (hcurv p) n
    obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp hinj
    let W : Set ((P × N) × ℝ) :=
      {q | q.1.1 ∈ U} ∩ (fun q : (P × N) × ℝ => (q.1.2, q.2)) ⁻¹' V
    have hWo : IsOpen W :=
      (hU.preimage (continuous_fst.comp continuous_fst)).inter
        (hV.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    refine ⟨W, hWo, ⟨hpU, hnV⟩, ?_⟩
    rintro ⟨⟨q, m⟩, t⟩ hq ⟨⟨q', m'⟩, t'⟩ hq' he
    have he' : (q, (g q).boundaryMap m - t • (ν q).map m) =
        (q', (g q').boundaryMap m' - t' • (ν q').map m') := he
    have hpq := (Prod.mk.inj he').1
    subst q'
    have hnm : (m, t) = (m', t') := hUsub hq.1 hq.2 hq'.2 (Prod.mk.inj he').2
    exact Prod.ext (Prod.ext rfl (Prod.mk.inj hnm).1) (Prod.mk.inj hnm).2
  obtain ⟨δ, hδ, hδε, hJi⟩ := exists_injective_inward_strip F b hbi ray hε J hJc
    (fun pn => Prod.ext rfl (hzero pn.1 pn.2))
    (fun pn t ht => Prod.ext rfl (hphys pn.1 pn.2 t ht).2) hlocal
  have hsub : (univ : Set (P × N)) ×ˢ Ico 0 δ ⊆ univ ×ˢ Ico 0 ε :=
    fun q hq => ⟨hq.1, hq.2.1, hq.2.2.trans_le hδε⟩
  refine ⟨δ, L, hδ, hLc.mono hsub, ?_, ?_, hzero, ?_⟩
  · intro p
    exact (hLs p).mono (fun q hq => ⟨hq.1, hq.2.1, hq.2.2.trans_le hδε⟩)
  · intro p q hq q' hq' he
    have hh := hJi (show ((p, q.1), q.2) ∈ univ ×ˢ Ico 0 δ from ⟨mem_univ _, hq.2⟩)
      (show ((p, q'.1), q'.2) ∈ univ ×ˢ Ico 0 δ from ⟨mem_univ _, hq'.2⟩)
      (show J ((p, q.1), q.2) = J ((p, q'.1), q'.2) from Prod.ext rfl he)
    exact Prod.ext (congrArg (fun z : (P × N) × ℝ => z.1.2) hh) (Prod.mk.inj hh).2
  · intro p n t ht
    exact hphys p n t ⟨ht.1, ht.2.trans_le hδε⟩

/-- A single closed source strip embeds for every member of the compact
family; it is jointly continuous before taking any parameter slice. -/
theorem exists_uniform_parametric_closed_normal_embedding
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : P → ImmersedRegion d M N) (hb : ∀ p, f.boundary = (g p).boundary)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : P × M => (g p.1).map p.2)) :
    ∃ (ε : ℝ) (L : (P × N) × ℝ → M), 0 < ε ∧
      ContinuousOn L (univ ×ˢ Icc 0 ε) ∧
      (∀ p, ContMDiffOn ((𝓡 (d - 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ d) ∞
        (fun z : N × ℝ => L ((p, z.1), z.2)) (univ ×ˢ Icc 0 ε)) ∧
      (∀ p, IsClosedEmbedding (fun z : N × Icc (0 : ℝ) ε => L ((p, z.1), z.2))) ∧
      (∀ p n, L ((p, n), 0) = (g p).boundary.inclusion n) ∧
      ∀ p n, ∀ t ∈ Icc 0 ε, L ((p, n), t) ∈ u.chart.target ∧
        (g p).map (L ((p, n), t)) =
          (g p).boundaryMap n - t • (u.inducedNormal hR (g p) (hb p)).map n := by
  obtain ⟨ε, L, hε, hLc, hLs, hLi, hzero, hphys⟩ :=
    u.exists_uniform_parametric_injective_normal_lift hR g hb hF
  have hsub : (univ : Set (P × N)) ×ˢ Icc 0 (ε / 2) ⊆ univ ×ˢ Ico 0 ε := by
    intro q hq
    exact ⟨hq.1, hq.2.1, hq.2.2.trans_lt (half_lt_self hε)⟩
  have hsub' : (univ : Set N) ×ˢ Icc 0 (ε / 2) ⊆ univ ×ˢ Ico 0 ε := by
    intro q hq
    exact ⟨hq.1, hq.2.1, hq.2.2.trans_lt (half_lt_self hε)⟩
  refine ⟨ε / 2, L, half_pos hε, hLc.mono hsub, fun p => (hLs p).mono hsub', ?_, hzero, ?_⟩
  · intro p
    have hc : Continuous (fun z : N × Icc (0 : ℝ) (ε / 2) => L ((p, z.1), z.2)) :=
      (hLs p).continuousOn.comp_continuous
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        (fun z => hsub' ⟨mem_univ _, z.2.property⟩)
    apply hc.isClosedEmbedding
    intro z z' he
    have hh := hLi p (hsub' (show (z.1, z.2.val) ∈ univ ×ˢ Icc 0 (ε / 2) from
      ⟨mem_univ _, z.2.property⟩))
      (hsub' (show (z'.1, z'.2.val) ∈ univ ×ˢ Icc 0 (ε / 2) from
        ⟨mem_univ _, z'.2.property⟩)) he
    exact Prod.ext (Prod.mk.inj hh).1 (Subtype.ext (Prod.mk.inj hh).2)
  · intro p n t ht
    exact hphys p n t ⟨ht.1, ht.2.trans_lt (half_lt_self hε)⟩

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_parametric_injective_normal_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_parametric_closed_normal_embedding] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

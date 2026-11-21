import ExtendibilityPaper.SectionNine.BridgeMaterialPrescribedRecut
import ExtendibilityPaper.SectionNine.BridgeShellCompactRim

/-! The prescribed cut on the source of a material bridge, along a whole
compact contact set.

`compact_annulus_rim_normal_form` describes a material annulus `A` near the
compact set `D` of boundary points of the bridge on its inner sphere: in the
inward collar `(n,t)` of the bridge, with `n` on the boundary and depth
`t ≥ 0`, the point lies in `A` exactly when `-rimHeight n ≤ t`. The height
vanishes on `D` and the contact is tangential there.

A radial parameter `ρ` on the boundary of the bridge is given. It is
continuous, nonpositive only on `D`, and at boundary points with small
positive `ρ` the bridge does not touch the inner sphere. Nothing else is
assumed of it here.

Then there is `δ > 0` such that for every rim radius `ρ₀ > 0` and width
`w > 0` with `ρ₀ + 2w ≤ δ` the cut `k = prescribedCut ρ₀ w c ρ rimHeight` has
a margin `c > 0`, and the enlarged end piece `A'`, which is `A` together with
the collar points over `ρ < ρ₀ + 2w` of depth at least `-k`, satisfies, on a
neighborhood `U` of `D` containing `ρ ≤ δ`:

* a collar point `(n,t)` lies in `A'` exactly when `-k n ≤ t`;
* `rimHeight ≤ k`, so `A ⊆ A'`, and `A'` differs from `A` only in the collar
  over `ρ < ρ₀ + 2w`;
* over `ρ ≤ δ` the cut vanishes exactly on `ρ = ρ₀`, is negative exactly on
  `ρ₀ < ρ` and positive exactly on `ρ < ρ₀`, so the new rim is the level
  `ρ = ρ₀` and the new face lies over `ρ₀ ≤ ρ`;
* for `ρ ≤ ρ₀ + w` the cut is the profile `-c * rise ((ρ - ρ₀)/w)` of `ρ`
  alone, and for `ρ₀ + 2w ≤ ρ` it is the height;
* the cut is smooth on `U` when `ρ` is.

The chart statement of `prescribedCut_wedge_chart` then gives the wedge
normal form at every point of the new rim where `ρ` has nonzero
differential. The construction of `ρ` from a smooth attaching disk in the
inner sphere, by projection along the normals of the bridge, is not done
here. -/

noncomputable section
open Set Metric Filter Function Topology
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar
open ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)

/-- The cut with a prescribed rim along the whole compact contact set, and
the enlarged end piece in the source of the bridge. -/
theorem exists_prescribed_recut_source {A : Set M} (hA : IsCompact A) (inj : InjOn p.f.map A)
    {F : Set (Ambient d)} (G : SmoothDiskEmbedding d)
    (shell : p.f.map '' A = F \ interior G.image)
    {s : ℝ} (tame : G.IsTameBoundary s) {D : Set N} (hD : IsCompact D)
    (onA : ∀ n∈D, b.inclusion n∈A) (inF : ∀ n∈D, p.f.map (b.inclusion n)∈interior F)
    (touch : ∀ n∈D, p.f.map (b.inclusion n)∈frontier G.image)
    (ρ : N → ℝ) (cρ : Continuous ρ) (inside : ∀ n, ρ n ≤ 0 → n ∈ D)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (free : ∀ n, 0 < ρ n → ρ n ≤ δ₀ → p.f.map (b.inclusion n) ∉ frontier G.image) :
    ∃ (U : Set N) (ε δ : ℝ), IsOpen U ∧ D ⊆ U ∧ 0 < ε ∧ ε < R ∧ 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ n, ρ n ≤ δ → n ∈ U) ∧
      (∀ n ∈ U, ∀ t ∈ Ico 0 ε,
        p.collar.chart (n,inwardHalf t)∈A ↔ -rimHeight p G n≤t) ∧
      ∀ ρ₀ w : ℝ, 0 < ρ₀ → 0 < w → ρ₀ + 2*w ≤ δ →
        ∃ (c : ℝ) (A' : Set M), 0 < c ∧ A ⊆ A' ∧
          A' ⊆ A ∪ (fun q : N × ℝ => p.collar.chart (q.1,inwardHalf q.2)) ''
            {q | q.1 ∈ U ∧ ρ q.1 < ρ₀ + 2*w ∧ 0 ≤ q.2 ∧ q.2 < ε} ∧
          (∀ n ∈ U, ∀ t ∈ Ico 0 ε, p.collar.chart (n,inwardHalf t)∈A' ↔
            -prescribedCut ρ₀ w c ρ (rimHeight p G) n≤t) ∧
          (∀ n ∈ U, rimHeight p G n ≤ prescribedCut ρ₀ w c ρ (rimHeight p G) n ∧
            (ρ n < ρ₀ + 2*w →
              rimHeight p G n < prescribedCut ρ₀ w c ρ (rimHeight p G) n)) ∧
          (∀ n, ρ n ≤ δ → (prescribedCut ρ₀ w c ρ (rimHeight p G) n = 0 ↔ ρ n = ρ₀) ∧
            (prescribedCut ρ₀ w c ρ (rimHeight p G) n < 0 ↔ ρ₀ < ρ n) ∧
            (0 < prescribedCut ρ₀ w c ρ (rimHeight p G) n ↔ ρ n < ρ₀)) ∧
          (∀ n, ρ n ≤ ρ₀ + w →
            prescribedCut ρ₀ w c ρ (rimHeight p G) n = -c * rise ((ρ n - ρ₀)/w)) ∧
          (∀ n, ρ₀ + 2*w ≤ ρ n →
            prescribedCut ρ₀ w c ρ (rimHeight p G) n = rimHeight p G n) ∧
          (ContMDiffOn (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ ρ U →
            ContMDiffOn (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (prescribedCut ρ₀ w c ρ (rimHeight p G)) U) := by
  let : CompactSpace N := b.compactSpace
  obtain ⟨-,U,openU,DU,smoothU,ε,hε,εR,form⟩ :=
    compact_annulus_rim_normal_form p hA inj G shell tame hD onA inF touch
  -- A level of the radial parameter below which the boundary is in `U`.
  obtain ⟨δ₁,hδ₁,sub₁⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ n, ρ n < δ₁ → n ∈ U := by
    rcases (Uᶜ).eq_empty_or_nonempty with empty | ne
    · exact ⟨1,one_pos,fun n _ => by
        by_contra out
        have : n ∈ Uᶜ := out
        rw [empty] at this
        exact this⟩
    · obtain ⟨n₀,hn₀,low⟩ := openU.isClosed_compl.isCompact.exists_isMinOn ne cρ.continuousOn
      have pos : 0 < ρ n₀ := by
        by_contra no
        exact hn₀ (DU (inside n₀ (not_lt.mp no)))
      exact ⟨ρ n₀,pos,fun n hn => by
        by_contra out
        exact absurd (low out) (not_le.mpr hn)⟩
  obtain ⟨δ,hδ⟩ : ∃ δ : ℝ, δ = min (δ₁/2) δ₀ := ⟨_,rfl⟩
  have δpos : 0 < δ := hδ ▸ lt_min (half_pos hδ₁) hδ₀
  have δle : δ ≤ δ₀ := hδ ▸ min_le_right _ _
  have δlt : δ < δ₁ := by
    have : δ ≤ δ₁/2 := hδ ▸ min_le_left _ _
    linarith
  have inU (n : N) (hn : ρ n ≤ δ) : n ∈ U := sub₁ n (lt_of_le_of_lt hn δlt)
  have nonpos (n : N) (hn : n ∈ U) : rimHeight p G n ≤ 0 := (form n hn).2.1
  have annulus (n : N) (hn : n ∈ U) (t : ℝ) (ht : t ∈ Ico 0 ε) :
      p.collar.chart (n,inwardHalf t)∈A ↔ -rimHeight p G n≤t := (form n hn).2.2.2 t ht
  -- On the tube side the height is strictly negative.
  have negative (n : N) (pos : 0 < ρ n) (small : ρ n ≤ δ) : rimHeight p G n < 0 := by
    have hn := inU n small
    refine lt_of_le_of_ne (nonpos n hn) fun zero => ?_
    have at0 := ((form n hn).2.2.1 0 (by simpa using hε)).2.2
    have point : rimOffset p n 0 = p.f.map (b.inclusion n) := by
      simp [rimOffset,ImmersedRegion.boundaryMap,p.boundary_eq]
    rw [point] at at0
    exact free n pos (small.trans δle) (at0.mpr zero)
  refine ⟨U,ε,δ,openU,DU,hε,εR,δpos,δle,inU,annulus,?_⟩
  intro ρ₀ w hρ₀ hw fit
  let K : Set N := {n | ρ₀ ≤ ρ n ∧ ρ n ≤ ρ₀ + 2*w}
  have closedK : IsClosed K :=
    (isClosed_le continuous_const cρ).inter (isClosed_le cρ continuous_const)
  have KU : K ⊆ U := fun n hn => inU n (hn.2.trans fit)
  obtain ⟨c,hc,margin⟩ := exists_margin (h := rimHeight p G) closedK.isCompact
    (smoothU.continuousOn.mono KU)
    (fun n hn => negative n (lt_of_lt_of_le hρ₀ hn.1) (hn.2.trans fit))
  let k : N → ℝ := prescribedCut ρ₀ w c ρ (rimHeight p G)
  have above (n : N) (hn : n ∈ U) : rimHeight p G n ≤ k n ∧ (ρ n < ρ₀ + 2*w →
      rimHeight p G n < k n) :=
    prescribedCut_ge hw hc n (nonpos n hn) fun lo hi => margin n ⟨lo,hi⟩
  let lift : N × ℝ → M := fun q => p.collar.chart (q.1,inwardHalf q.2)
  let A' : Set M := A ∪ lift '' {q | q.1 ∈ U ∧ ρ q.1 < ρ₀ + 2*w ∧ 0 ≤ q.2 ∧ q.2 < ε ∧ -k q.1 ≤ q.2}
  have inSource (n : N) (t : ℝ) (ht : t ∈ Ico 0 ε) :
      (n,inwardHalf t) ∈ p.collar.chart.source := by
    rw [p.collar.source_eq]
    have value : ImmersedRegion.collarParameter (n,inwardHalf t) = t := by
      simp [ImmersedRegion.collarParameter,max_eq_right ht.1]
    change ImmersedRegion.collarParameter (n,inwardHalf t) < R
    rw [value]
    exact ht.2.trans εR
  have depth {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (eq : inwardHalf t = inwardHalf t') :
      t = t' := by
    have coord := congrArg (fun z : EuclideanHalfSpace 1 => z.val 0) eq
    simpa only [inwardHalf_coord,max_eq_right ht,max_eq_right ht'] using coord
  refine ⟨c,A',hc,subset_union_left,?_,?_,above,?_,
    fun n hn => prescribedCut_of_le hw hn,fun n hn => prescribedCut_of_ge hw hn,?_⟩
  · rintro x (hx | ⟨q,⟨qU,qρ,q0,qε,-⟩,rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨q,⟨qU,qρ,q0,qε⟩,rfl⟩
  · intro n hn t ht
    constructor
    · rintro (old | ⟨q,⟨qU,-,q0,qε,qk⟩,eq⟩)
      · have le := (annulus n hn t ht).mp old
        linarith [(above n hn).1]
      · have same := p.collar.chart.injOn (inSource q.1 q.2 ⟨q0,qε⟩) (inSource n t ht) eq
        have e₁ : q.1 = n := congrArg Prod.fst same
        have e₂ : q.2 = t := depth q0 ht.1 (congrArg Prod.snd same)
        rw [←e₁,←e₂]
        exact qk
    · intro le
      rcases lt_or_ge (ρ n) (ρ₀ + 2*w) with near | far
      · exact Or.inr ⟨(n,t),⟨hn,near,ht.1,ht.2,le⟩,rfl⟩
      · have eq : prescribedCut ρ₀ w c ρ (rimHeight p G) n = rimHeight p G n :=
          prescribedCut_of_ge hw far
        rw [eq] at le
        exact Or.inl ((annulus n hn t ht).mpr le)
  · intro n small
    exact prescribedCut_sign hw hc n fun big =>
      negative n (by linarith) small
  · intro smoothρ
    have model : ContDiff ℝ ∞ (fun q : ℝ × ℝ => cutValue c ((q.1 - ρ₀)/w) q.2) :=
      (contDiff_cutValue c).comp
        (((contDiff_fst.sub contDiff_const).div_const w).prodMk contDiff_snd)
    have comp : ContMDiffOn (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞
        ((fun q : ℝ × ℝ => cutValue c ((q.1 - ρ₀)/w) q.2) ∘
          fun n : N => (ρ n,rimHeight p G n)) U :=
      model.contMDiff.comp_contMDiffOn (smoothρ.prodMk_space smoothU)
    exact comp.congr fun n _ => rfl

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.exists_prescribed_recut_source] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.exists_prescribed_recut_source

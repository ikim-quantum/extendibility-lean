import ExtendibilityPaper.SectionNine.BridgeMaterialFootProjection
import ExtendibilityPaper.SectionNine.BridgeMaterialPrescribedRecutRim

/-! A radial parameter on the boundary of a material bridge, transported
from the inner sphere of an annulus by the foot map.

The marked attaching face is given on the inner sphere by a function `r`,
continuous on the sphere: the open face is where `r > 0`, its rim is where
`r = 0`, and the free part of the sphere is where `r ≤ 0`. Two conditions
tie it to the material:

* every boundary point of the bridge which lies in the annulus and on the
  inner sphere has `r ≤ 0`;
* every point of the sphere with `r ≤ 0` is such a boundary point.

So the contact set `D` of the bridge with the sphere is the whole free part
`r ≤ 0` of the sphere. It is not the rim: the rim `r = 0` is the frontier of
the contact set in the sphere, and all statements here are made near the
whole of `D`.

The transported parameter is `ρ = r ∘ rimFoot` near `D`, cut off at a
positive level and constant beyond. It is continuous on the whole boundary,
`ρ ≤ 0` exactly on `D`, and where `0 < ρ ≤ δ₀` the bridge does not touch the
sphere. The sign is that of `r`: negative on the free side, positive over
the face. These are the hypotheses of `exists_prescribed_recut_source`, which
then gives the cut with rim `ρ = ρ₀` with no radial parameter supplied on the
boundary of the bridge. -/

noncomputable section
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar
open ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)

/-- The radial parameter of a marked face on the inner sphere, transported
to the boundary of the bridge by the foot map. -/
theorem exists_rim_radial_parameter {A : Set M} (hA : IsCompact A) (inj : InjOn p.f.map A)
    {F : Set (Ambient d)} (G : SmoothDiskEmbedding d)
    (shell : p.f.map '' A = F \ interior G.image)
    {s : ℝ} (tame : G.IsTameBoundary s) (nested : G.image ⊆ interior F)
    (r : Ambient d → ℝ) (cr : ContinuousOn r (frontier G.image))
    (freeSide : ∀ n, b.inclusion n ∈ A → p.f.map (b.inclusion n) ∈ frontier G.image →
      r (p.f.map (b.inclusion n)) ≤ 0)
    (faceSide : ∀ σ ∈ frontier G.image, r σ ≤ 0 →
      ∃ n, b.inclusion n ∈ A ∧ p.f.map (b.inclusion n) = σ) :
    ∃ (ρ : N → ℝ) (δ₀ : ℝ) (W U : Set N) (ε : ℝ),
      Continuous ρ ∧ 0 < δ₀ ∧ IsOpen W ∧ W ⊆ U ∧ RimNormalForm p A G U ε ∧
      ContMDiffOn (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p G) U ∧
      IsCompact {n | b.inclusion n ∈ A ∧ p.f.map (b.inclusion n) ∈ frontier G.image} ∧
      (∀ n, ρ n ≤ 0 ↔ b.inclusion n ∈ A ∧ p.f.map (b.inclusion n) ∈ frontier G.image) ∧
      (∀ n, 0 < ρ n → ρ n ≤ δ₀ → p.f.map (b.inclusion n) ∉ frontier G.image) ∧
      (∀ n, ρ n < 2*δ₀ → n ∈ W) ∧
      ∀ n ∈ W, ρ n = r (rimFoot p G n) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  let D : Set N := {n | b.inclusion n ∈ A ∧ p.f.map (b.inclusion n) ∈ frontier G.image}
  have incl : Continuous b.inclusion := b.inclusion.contMDiff.continuous
  have closedD : IsClosed D := (hA.isClosed.preimage incl).inter
    (isClosed_frontier.preimage (p.f.map.contMDiff.continuous.comp incl))
  have compactD : IsCompact D := closedD.isCompact
  obtain ⟨U,ε,X,DU,smoothU⟩ := exists_rimNormalForm p hA inj G shell tame compactD
    (fun n hn => hn.1) (fun n hn => nested (G.isClosed_image.frontier_subset hn.2))
    (fun n hn => hn.2)
  have injU := X.rimFoot_injOn p inj
  have contR : ContinuousOn (fun n => r (rimFoot p G n)) U :=
    cr.comp (X.continuousOn_rimFoot p) fun n hn => X.rimFoot_mem_frontier p hn
  have onD (n : N) (hn : n ∈ D) : rimFoot p G n = p.f.map (b.inclusion n) :=
    rimFoot_of_height_zero p ((X.height_zero_iff_frontier p (DU hn)).mpr hn.2)
  -- Off the contact set the transported parameter is positive.
  have contact (n : N) (hn : n ∈ U) (le : r (rimFoot p G n) ≤ 0) : n ∈ D := by
    obtain ⟨n',inA,eq⟩ := faceSide _ (X.rimFoot_mem_frontier p hn) le
    have hn' : n' ∈ D := ⟨inA,eq ▸ X.rimFoot_mem_frontier p hn⟩
    have same : rimFoot p G n' = rimFoot p G n := (onD n' hn').trans eq
    rw [←injU (DU hn') hn same]
    exact hn'
  obtain ⟨V,openV,DV,closV,-⟩ := exists_open_between_and_isCompact_closure compactD X.isOpen DU
  obtain ⟨μ,hμ,far⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ n ∈ frontier V, μ ≤ r (rimFoot p G n) := by
    rcases (frontier V).eq_empty_or_nonempty with empty | ne
    · exact ⟨1,one_pos,fun n hn => by rw [empty] at hn; exact absurd hn (notMem_empty n)⟩
    · have sub : frontier V ⊆ U := frontier_subset_closure.trans closV
      obtain ⟨n₀,hn₀,low⟩ :=
        (isClosed_frontier (s := V)).isCompact.exists_isMinOn ne (contR.mono sub)
      have pos : 0 < r (rimFoot p G n₀) := by
        by_contra no
        have inD := contact n₀ (sub hn₀) (not_lt.mp no)
        exact hn₀.2 (openV.interior_eq.symm ▸ DV inD)
      exact ⟨_,pos,fun n hn => low hn⟩
  classical
  let ρ : N → ℝ := fun n => if n ∈ V then min (r (rimFoot p G n)) μ else μ
  have cρ : Continuous ρ := by
    refine continuous_if (fun n hn => ?_) ?_ continuousOn_const
    · exact min_eq_right (far n hn)
    · exact continuous_min.comp_continuousOn ((contR.mono closV).prodMk continuousOn_const)
  let W : Set N := V ∩ {n | r (rimFoot p G n) < μ}
  have openW : IsOpen W :=
    (contR.mono (subset_closure.trans closV)).isOpen_inter_preimage openV isOpen_Iio
  have WU : W ⊆ U := fun n hn => closV (subset_closure hn.1)
  have onW (n : N) (hn : n ∈ W) : ρ n = r (rimFoot p G n) := by
    have hV : n ∈ V := hn.1
    have lt : r (rimFoot p G n) < μ := hn.2
    simp only [ρ,hV,↓reduceIte]
    exact min_eq_left lt.le
  have small (n : N) (lt : ρ n < μ) : n ∈ W := by
    by_cases hV : n ∈ V
    · have val : ρ n = min (r (rimFoot p G n)) μ := by simp only [ρ,hV,↓reduceIte]
      rw [val] at lt
      exact ⟨hV,(min_lt_iff.mp lt).resolve_right (lt_irrefl μ)⟩
    · have val : ρ n = μ := by simp only [ρ,hV,↓reduceIte]
      rw [val] at lt
      exact absurd lt (lt_irrefl μ)
  refine ⟨ρ,μ/2,W,U,ε,cρ,half_pos hμ,openW,WU,X,smoothU,compactD,fun n => ⟨fun le => ?_,
    fun hn => ?_⟩,fun n pos le onSphere => ?_,fun n lt => small n (by linarith),onW⟩
  · have hW := small n (by linarith)
    rw [onW n hW] at le
    exact contact n (WU hW) le
  · have val : r (rimFoot p G n) ≤ 0 := by
      rw [onD n hn]
      exact freeSide n hn.1 hn.2
    have hW : n ∈ W := ⟨DV hn,lt_of_le_of_lt val hμ⟩
    rw [onW n hW]
    exact val
  · have hW := small n (by linarith)
    have zero := (X.height_zero_iff_frontier p (WU hW)).mpr onSphere
    have inA := (X.height_zero_iff_mem p (WU hW)).mp zero
    have val := freeSide n inA onSphere
    rw [onW n hW,rimFoot_of_height_zero p zero] at pos
    linarith

/-- The cut with a prescribed rim for a marked attaching face on the inner
sphere. No radial parameter on the boundary of the bridge is supplied: it is
`r ∘ rimFoot` near the contact set. For every rim radius `ρ₀ > 0` and width
`w > 0` with `ρ₀ + 2w ≤ δ` the enlarged end piece `A'` is described in the
inward collar by the cut `k`, which vanishes exactly on `ρ = ρ₀`, is a
function of `ρ` alone for `ρ ≤ ρ₀ + w` and is the height for
`ρ₀ + 2w ≤ ρ`. -/
theorem exists_prescribed_recut_of_marked_face {A : Set M} (hA : IsCompact A)
    (inj : InjOn p.f.map A) {F : Set (Ambient d)} (G : SmoothDiskEmbedding d)
    (shell : p.f.map '' A = F \ interior G.image)
    {s : ℝ} (tame : G.IsTameBoundary s) (nested : G.image ⊆ interior F)
    (r : Ambient d → ℝ) (cr : ContinuousOn r (frontier G.image))
    (freeSide : ∀ n, b.inclusion n ∈ A → p.f.map (b.inclusion n) ∈ frontier G.image →
      r (p.f.map (b.inclusion n)) ≤ 0)
    (faceSide : ∀ σ ∈ frontier G.image, r σ ≤ 0 →
      ∃ n, b.inclusion n ∈ A ∧ p.f.map (b.inclusion n) = σ) :
    ∃ (ρ : N → ℝ) (ε δ : ℝ), Continuous ρ ∧ 0 < ε ∧ 0 < δ ∧
      (∀ n, ρ n ≤ 0 ↔ b.inclusion n ∈ A ∧ p.f.map (b.inclusion n) ∈ frontier G.image) ∧
      (∀ n, ρ n ≤ δ → ρ n = r (rimFoot p G n) ∧ rimFoot p G n ∈ frontier G.image) ∧
      ∀ ρ₀ w : ℝ, 0 < ρ₀ → 0 < w → ρ₀ + 2*w ≤ δ →
        ∃ (c : ℝ) (A' : Set M), 0 < c ∧ A ⊆ A' ∧
          (∀ n, ρ n ≤ δ → ∀ t ∈ Ico 0 ε, p.collar.chart (n,inwardHalf t)∈A' ↔
            -prescribedCut ρ₀ w c ρ (rimHeight p G) n≤t) ∧
          (∀ n, ρ n ≤ δ → (prescribedCut ρ₀ w c ρ (rimHeight p G) n = 0 ↔ ρ n = ρ₀) ∧
            (prescribedCut ρ₀ w c ρ (rimHeight p G) n < 0 ↔ ρ₀ < ρ n) ∧
            (0 < prescribedCut ρ₀ w c ρ (rimHeight p G) n ↔ ρ n < ρ₀)) ∧
          (∀ n, ρ n ≤ ρ₀ + w →
            prescribedCut ρ₀ w c ρ (rimHeight p G) n = -c * rise ((ρ n - ρ₀)/w)) ∧
          (∀ n, ρ₀ + 2*w ≤ ρ n →
            prescribedCut ρ₀ w c ρ (rimHeight p G) n = rimHeight p G n) := by
  obtain ⟨ρ,δ₀,W,U,ε₀,cρ,hδ₀,-,WU,X,-,compactD,iffD,free,small,onW⟩ :=
    exists_rim_radial_parameter p hA inj G shell tame nested r cr freeSide faceSide
  obtain ⟨U',ε,δ,-,-,hε,-,δpos,δle,inU',-,recut⟩ :=
    exists_prescribed_recut_source p hA inj G shell tame compactD (fun n hn => hn.1)
      (fun n hn => nested (G.isClosed_image.frontier_subset hn.2)) (fun n hn => hn.2)
      ρ cρ (fun n le => (iffD n).mp le) hδ₀ free
  refine ⟨ρ,ε,δ,cρ,hε,δpos,iffD,fun n hn => ?_,fun ρ₀ w hρ₀ hw fit => ?_⟩
  · have hW := small n (by linarith)
    exact ⟨onW n hW,X.rimFoot_mem_frontier p (WU hW)⟩
  · obtain ⟨c,A',hc,sub,-,mem,-,sign,near,beyond,-⟩ := recut ρ₀ w hρ₀ hw fit
    exact ⟨c,A',hc,sub,fun n hn => mem n (inU' n hn),sign,near,beyond⟩

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.exists_rim_radial_parameter,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.exists_prescribed_recut_of_marked_face] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.exists_prescribed_recut_of_marked_face

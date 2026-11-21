import ExtendibilityPaper.SectionNine.BridgeSpineCompression
import ExtendibilityPaper.SectionNine.BridgeFramePrecomposeCaps

/-! Pull a compression of the round source back along source coordinates.
The physical bridge immersion is independent of those coordinates and
may have coincident physical ends. -/
noncomputable section
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- Compression in any open neighborhood on the actual material source.
Only the auxiliary source coordinate map must be injective. Every time
slice is a smooth self-embedding with injective differential, and its
composition with the given physical map is a regular family fixing both
outer collars pointwise. -/
theorem compress_material_source (j f : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r) (U : Set M) (openU : IsOpen U)
    (contains : j.map ⁻¹' (closedBall u a ∪ closedBall v a ∪ segment ℝ u v) ⊆ U) :
    ∃ (e : ℝ → M → M) (g : ℝ → ImmersedRegion d M N),
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡∂ d) ∞ (uncurry e) ∧
      (∀ t, IsEmbedding (e t)) ∧ (∀ t x, Injective (mfderiv (𝓡∂ d) (𝓡∂ d) (e t) x)) ∧
      (∀ x, e 0 x=x) ∧ (∀ t, EqOn (e t) id (j.map ⁻¹' (closedBall u a ∪ closedBall v a))) ∧
      range (e 1) ⊆ U ∧
      (∀ t, (g t).boundary=f.boundary) ∧ (∀ t x, (g t).map x=f.map (e t x)) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (g z.1).map z.2) ∧
      (∀ t, EqOn (g t).map f.map (j.map ⁻¹' (closedBall u a ∪ closedBall v a))) := by
  let O := (j.map '' Uᶜ)ᶜ
  have oO : IsOpen O := (openU.isClosed_compl.isCompact.image j.map.contMDiff.continuous).isClosed.isOpen_compl
  have inside : roundSource u v r ∩ (closedBall u a ∪ closedBall v a ∪ segment ℝ u v) ⊆ O := by
    rintro _ ⟨_,h⟩ ⟨x,hx,rfl⟩
    exact hx (contains h)
  obtain ⟨F,sF,start,fix,stay,finish⟩ := compress_round_source_into u v hu hv sep hr hra ha O oO inside
  have inModel (x : M) : j.map x∈roundSource u v r := model ▸ mem_range_self x
  have lift (t : ℝ) (x : M) : ∃ y : M, j.map y=F t (j.map x) := by
    change F t (j.map x)∈range j.map
    rw [model]
    exact stay t (inModel x)
  choose e he using lift
  have emb := (j.map.contMDiff.continuous.isClosedEmbedding ij).isEmbedding
  have placed : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => F z.1 (j.map z.2)) :=
    sF.contMDiff.comp (contMDiff_fst.prodMk_space (j.map.contMDiff.comp contMDiff_snd))
  have eq : j.map ∘ uncurry e = fun z : ℝ × M => F z.1 (j.map z.2) := funext (fun z => he z.1 z.2)
  have sm := smooth_parameter_lift (𝓘(ℝ,ℝ).prod (𝓡∂ d)) j
    (emb.continuous_iff.mpr (eq ▸ placed.continuous)) (eq ▸ placed)
  have slice (t : ℝ) : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (e t) :=
    sm.comp ((contMDiff_const (c:=t)).prodMk contMDiff_id)
  have reg (t : ℝ) (x : M) : Injective (mfderiv (𝓡∂ d) (𝓡∂ d) (e t) x) := by
    have same : j.map ∘ e t = F t ∘ j.map := funext (he t)
    have hi : Injective (mfderiv (𝓡∂ d) (𝓡 d) (F t ∘ j.map) x) := by
      rw [mfderiv_comp x ((F t).contMDiff.mdifferentiableAt (by simp)) (j.map.contMDiff.mdifferentiableAt (by simp))]
      exact ((F t).mfderivToContinuousLinearEquiv (by simp) (j.map x)).injective.comp (j.differential_injective x)
    rw [←same,mfderiv_comp x (j.map.contMDiff.mdifferentiableAt (by simp)) ((slice t).mdifferentiableAt (by simp))] at hi
    exact fun _ _ h => hi (congrArg (mfderiv (𝓡∂ d) (𝓡 d) j.map (e t x)) h)
  have fixed (t : ℝ) {x : M} (hx : j.map x ∈ closedBall u a ∪ closedBall v a) : e t x=x :=
    ij ((he t x).trans (fix t hx))
  refine ⟨e,fun t => sourceComposition f (e t) (slice t) (reg t),sm,?_,reg,
    fun x => ij ((he 0 x).trans (start _)),fun t _ hx => fixed t hx,?_,fun _ => rfl,
    fun _ _ => rfl,f.map.contMDiff.comp sm,fun t _ hx => congrArg f.map (fixed t hx)⟩
  · intro t
    apply ((slice t).continuous.isClosedEmbedding _).isEmbedding
    intro x y h
    exact ij ((F t).injective ((he t x).symm.trans ((congrArg j.map h).trans (he t y))))
  · rintro _ ⟨x,rfl⟩
    by_contra out
    exact finish (inModel x) ⟨_,out,he 1 x⟩

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.compress_material_source do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

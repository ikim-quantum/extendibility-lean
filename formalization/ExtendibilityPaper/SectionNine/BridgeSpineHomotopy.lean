import ExtendibilityPaper.SectionNine.BridgeSpineSource
import ExtendibilityPaper.SectionNine.BridgeFrameJoin

/-! A local comparison on a neighborhood of the spine suffices. Compress
both endpoints using the same material embedding, compare on its image, and
undo the compression. Only the labeled end collars have to be tracked. -/
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- The extension preserves every intermediate pair of collar maps, up to
a common change of time, including any allowed overlap or clearance. -/
theorem extend_spine_homotopy (j f g : ImmersedRegion d M N) (ij : Injective j.map)
    (bg : g.boundary=f.boundary)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r) (U : Set M) (openU : IsOpen U)
    (contains : j.map ⁻¹' (closedBall u a ∪ closedBall v a ∪ segment ℝ u v) ⊆ U)
    (H : ℝ → M → Ambient d)
    (smooth : ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (uncurry H) (univ ×ˢ U))
    (regular : ∀ t x, x∈U → Injective (mfderiv (𝓡∂ d) (𝓡 d) (H t) x))
    (left : EqOn (H 0) f.map U) (right : EqOn (H 1) g.map U) :
    ∃ F : ℝ → ImmersedRegion d M N,
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (F z.1).map z.2) ∧
      (∀ x, (F 0).map x=f.map x) ∧ (∀ x, (F 1).map x=g.map x) ∧
      ∀ t, (F t).boundary=f.boundary ∧ ∃ s∈Icc (0:ℝ) 1,
        EqOn (F t).map (H s) (j.map ⁻¹' (closedBall u a ∪ closedBall v a)) := by
  obtain ⟨e,L,se,_,re,start,fix,small,bL,act,sL,_⟩ :=
    compress_material_source j f ij u v hu hv sep hr hra ha model U openU contains
  have es (t : ℝ) : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (e t) :=
    se.comp ((contMDiff_const (c:=t)).prodMk contMDiff_id)
  have into (x : M) : e 1 x∈U := small (mem_range_self x)
  have sm : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun z : ℝ × M => H z.1 (e 1 z.2)) := by
    intro z
    exact ((smooth _ ⟨mem_univ _,into z.2⟩).contMDiffAt ((isOpen_univ.prod openU).mem_nhds
      ⟨mem_univ _,into z.2⟩)).comp z ((contMDiff_fst.prodMk ((es 1).comp contMDiff_snd)).contMDiffAt)
  have slice (t : ℝ) : ContMDiff (𝓡∂ d) (𝓡 d) ∞ (H t ∘ e 1) :=
    sm.comp ((contMDiff_const (c:=t)).prodMk contMDiff_id)
  let C (t : ℝ) : ImmersedRegion d M N := {
    boundary := f.boundary
    map := ⟨_,slice t⟩
    differential_injective := fun x => by
      have st := (smooth (t,e 1 x) ⟨mem_univ _,into x⟩).contMDiffAt
        ((isOpen_univ.prod openU).mem_nhds ⟨mem_univ _,into x⟩)
      have sh : ContMDiffAt (𝓡∂ d) (𝓡 d) ∞ (H t) (e 1 x) :=
        st.comp _ ((contMDiff_const (c:=t)).prodMk contMDiff_id).contMDiffAt
      change Injective (mfderiv (𝓡∂ d) (𝓡 d) (H t ∘ e 1) x)
      rw [mfderiv_comp _ (sh.mdifferentiableAt (by simp)) ((es 1).mdifferentiableAt (by simp))]
      exact (regular t _ (into x)).comp (re 1 x) }
  let R (t : ℝ) := sourceComposition g (e (1-t)) (es _) (re _)
  have sr : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (R z.1).map z.2) :=
    g.map.contMDiff.comp (se.comp ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd))
  obtain ⟨B,sB,B₀,B₁,whichB⟩ := join_material_paths L C sL sm (fun x => (act 1 x).trans (left (into x)).symm)
  obtain ⟨F,sF,F₀,F₁,whichF⟩ := join_material_paths B R sB sr (fun x => by
    rw [B₁]; change H 1 (e 1 x)=g.map (e (1-0) x); simpa using right (into x))
  refine ⟨F,sF,fun x => by rw [F₀,B₀,act,start],fun x => by
    rw [F₁]; change g.map (e (1-1) x)=_; simp [start],?_⟩
  let A := j.map ⁻¹' (closedBall u a ∪ closedBall v a)
  have sub : A ⊆ U := fun _ hx => contains (Or.inl hx)
  intro t
  obtain ⟨w,hw,h|h⟩ := whichF t
  · obtain ⟨s,hs,q|q⟩ := whichB w
    · rw [h,q]; exact ⟨bL s,0,⟨le_rfl,zero_le_one⟩,fun x hx =>
        (act s x).trans ((congrArg f.map (fix s hx)).trans (left (sub hx)).symm)⟩
    · rw [h,q]; exact ⟨rfl,s,hs,fun x hx => congrArg (H s) (fix 1 hx)⟩
  · rw [h]; exact ⟨bg,1,⟨zero_le_one,le_rfl⟩,fun x hx =>
      (congrArg g.map (fix (1-w) hx)).trans (right (sub hx)).symm⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.extend_spine_homotopy do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

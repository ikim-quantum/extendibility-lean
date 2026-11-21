import ExtendibilityPaper.SectionNine.ReverseCutPhysicalHandle

/-! The attaching faces of the handle presentation of a cut doubled source.

Each attaching face of `physicalHandlePresentation`, the part of an annular
piece approached by the tube, is the image of the closed unit disk under
the smooth embedding of `exists_smooth_material_face`. Its physical
parametrization is the zero slice of the collar chart. At the face point
with parameter `x` the cylinder coordinate of the tube has the limit
`(portSign i, x)`. So the cylinder coordinate extends continuously to the
closed faces, with the port value as axial coordinate and the parameter of
the face as transverse coordinate, rim included. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.Geometry ReverseActualArmSource
open ExtendibilityPaper.SectionNine.BridgeSpine ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

variable {m : ℕ} {P : SheetPair (m+1)} {G I : Bool → SmoothDiskEmbedding (m+1)}
  {Θ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)} {M : Bool → Set (Ambient (m+1))}
  {col : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {h : Ambient (m+1) → ℝ × Ambient m}

/-- The attaching face of end `i` is a smoothly embedded closed disk in the
source, over the zero slice of the collar chart, and the cylinder
coordinate of the tube tends to `(portSign i, x)` at its point with
parameter `x`. -/
theorem physicalHandlePresentation_face [NeZero m] (S : SourceCut P G I Θ M)
    (C : ∀ k, FaceCollar (I k) Θ (M k) (col k)) (H : MiddleCoordinate Θ M col h) (i : Bool) :
    letI := P.atlas.chartedSpace
    ∃ j : RoundBall.Source m → P.Source, ContMDiff (𝓡∂ m) (𝓡∂ (m+1)) ∞ j ∧ Injective j ∧
      (∀ x, Injective (mfderiv (𝓡∂ m) (𝓡∂ (m+1)) j x)) ∧
      range j = annulus P I i ∩ closure (tube P I) ∧
      (∀ x, P.physical (j x) = col i (0,x.val)) ∧
      ∀ x, Tendsto (fun y => h (P.physical y)) (𝓝[tube P I] (j x)) (𝓝 (portSign i,x.val)) := by
  let _ := P.atlas.chartedSpace
  have : NeZero (m+1-1) := ‹NeZero m›
  obtain ⟨j,sj,ij,rj,rng,phys⟩ := exists_smooth_material_face S (C i)
  refine ⟨j,sj,ij,rj,rng,phys,fun x => ?_⟩
  have hp : j x ∈ annulus P I i ∩ closure (tube P I) := rng ▸ mem_range_self x
  obtain ⟨x',hx',eq,back,germ⟩ := collar_germ_at_seam S C H i hp
  have same : x' = x.val := by
    have e : col i (0,x.val) = col i (0,x') := (phys x).symm.trans eq
    have sx : ((0:ℝ),x.val) ∈ (col i).source := (C i).cover ⟨rfl,x.property⟩
    have sx' : ((0:ℝ),x') ∈ (col i).source := (C i).cover ⟨rfl,hx'⟩
    exact (congrArg Prod.snd ((col i).injOn sx sx' e)).symm
  subst same
  have lim : Tendsto (fun y => (portSign i * (1 + ((col i).symm (P.physical y)).1),
      ((col i).symm (P.physical y)).2)) (𝓝[tube P I] (j x)) (𝓝 (portSign i * (1 + 0),x.val)) :=
    ((tendsto_const_nhds.add (continuous_fst.continuousAt.tendsto.comp back)).const_mul _).prodMk_nhds
      (continuous_snd.continuousAt.tendsto.comp back)
  rw [add_zero,mul_one] at lim
  refine lim.congr' ?_
  filter_upwards [germ] with y hy
  exact hy.2.symm

end ExtendibilityPaper.SectionNine.ReverseArmSourceCut

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.physicalHandlePresentation_face
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmSourceCut.physicalHandlePresentation_face

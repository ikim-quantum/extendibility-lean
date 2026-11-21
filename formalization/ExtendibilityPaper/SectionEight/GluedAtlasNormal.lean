import ExtendibilityPaper.SectionEight.GluedTameness

/-! Smooth parametrization of the surviving faces by their original boundary
points, with the inherited outward normal and its quantitative curvature bound. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionEight
open Set Topology Filter Geometry Geometry.ImmersedRegion Geometry.ImmersedHalfSpaceAtlas
open scoped Manifold ContDiff

variable {d : ℕ} [NeZero d]
variable {M S M' S' N : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [T2Space M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M S} {g : ImmersedRegion d M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R r : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (hr : 0 < r) (hrR : r < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))

local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "F" => Glued.physicalMap l k f.map g.map agree
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' hr hrR agree opposite
local notation "D" => (retainedFace j hj ⊕ retainedFace j' hj')

theorem retainedFace_compact : CompactSpace (retainedFace j hj) :=
  isCompact_iff_compactSpace.mp hj.isOpen_range.isClosed_compl.isCompact

def retainedInclusion : D → Glued l k := Sum.elim
  (fun z => Glued.left l k (f.boundary.inclusion z.val))
  (fun z => Glued.right l k (g.boundary.inclusion z.val))

theorem retainedInclusion_embedding : IsEmbedding (retainedInclusion (f := f) (g := g) j j' hj hj') := by
  let hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  let hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  letI := Glued.hausdorff l k hl hk
  letI := retainedFace_compact j hj
  letI := retainedFace_compact j' hj'
  have hL : Continuous (fun z : retainedFace j hj => Glued.left l k (f.boundary.inclusion z.val)) := (Glued.closedEmbedding_left l k hl.continuous hk).continuous.comp
    (f.boundary.inclusion.contMDiff.continuous.comp continuous_subtype_val)
  have hR : Continuous (fun z : retainedFace j' hj' => Glued.right l k (g.boundary.inclusion z.val)) := (Glued.closedEmbedding_right l k hl hk.continuous).continuous.comp
    (g.boundary.inclusion.contMDiff.continuous.comp continuous_subtype_val)
  apply (hL.sumElim hR).isClosedEmbedding _ |>.isEmbedding
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (Subtype.ext (f.boundary.embedding.injective (Glued.left_injective l k he)))
  · obtain ⟨z,hz,_⟩ := (Glued.left_eq_right_iff l k).mp he
    exact (x.property ⟨z,f.boundary.embedding.injective hz⟩).elim
  · obtain ⟨z,_,hz⟩ := (Glued.left_eq_right_iff l k).mp he.symm
    exact (x.property ⟨z,g.boundary.embedding.injective hz⟩).elim
  · exact congrArg Sum.inr (Subtype.ext (g.boundary.embedding.injective (Glued.right_injective l k he)))

theorem retainedInclusion_range :
    range (retainedInclusion (f := f) (g := g) j j' hj hj') =
      Glued.left l k '' (range f.boundary.inclusion \ range l) ∪
      Glued.right l k '' (range g.boundary.inclusion \ range k) := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    cases z with
    | inl a =>
      exact Or.inl ⟨_,⟨⟨a.val,rfl⟩,fun ⟨z,hz⟩ => a.property ⟨z,f.boundary.embedding.injective hz⟩⟩,rfl⟩
    | inr a =>
      exact Or.inr ⟨_,⟨⟨a.val,rfl⟩,fun ⟨z,hz⟩ => a.property ⟨z,g.boundary.embedding.injective hz⟩⟩,rfl⟩
  · rintro (⟨_,⟨⟨z,rfl⟩,hz⟩,rfl⟩|⟨_,⟨⟨z,rfl⟩,hz⟩,rfl⟩)
    · exact ⟨.inl ⟨z,fun ⟨w,hw⟩ => hz ⟨w,congrArg f.boundary.inclusion hw⟩⟩,rfl⟩
    · exact ⟨.inr ⟨z,fun ⟨w,hw⟩ => hz ⟨w,congrArg g.boundary.inclusion hw⟩⟩,rfl⟩

private theorem subtype_deriv_injective {T : Type*} [TopologicalSpace T]
    [ChartedSpace (Ambient (d-1)) T] (V : TopologicalSpace.Opens T) (x : V) :
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (Subtype.val : V → T) x) := by
  classical
  let q : T → V := fun y => if hy : y ∈ V then ⟨y,hy⟩ else x
  have he : Subtype.val ∘ q =ᶠ[𝓝 x.val] id := by
    filter_upwards [V.isOpen.mem_nhds x.property] with y hy
    change y ∈ V at hy
    simp [q,hy]
  have hs : ContMDiffAt (𝓡 (d-1)) (𝓡 (d-1)) ∞ q x.val :=
    (ContMDiffAt.subtypeVal_comp_iff V q x.val).mp (contMDiffAt_id.congr_of_eventuallyEq he)
  have h := mfderiv_comp x (hs.mdifferentiableAt (by simp))
    (contMDiff_subtype_val (I := 𝓡 (d-1)) (n := ∞) |>.mdifferentiableAt (by simp))
  have hq : q ∘ (Subtype.val : V → T) = id := funext fun y => by simp [q,y.property]
  rw [hq,mfderiv_id] at h
  intro a b hab
  exact (congrArg (fun P : TangentSpace (𝓡 (d-1)) x →L[ℝ] _ => P a) h).trans
    ((congrArg (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) q x.val) hab).trans
      (congrArg (fun P : TangentSpace (𝓡 (d-1)) x →L[ℝ] _ => P b) h).symm)

section SumDerivatives
variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']
  [ChartedSpace (Ambient (d-1)) T] [ChartedSpace (Ambient (d-1)) T']
variable {P : T → Ambient d} {Q : T' → Ambient d}
private theorem sum_deriv_left (hp : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ P)
    (hq : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ Q) (x : T) :
    mfderiv (𝓡 (d-1)) (𝓡 d) (Sum.elim P Q) (.inl x) = mfderiv (𝓡 (d-1)) (𝓡 d) P x := by
  have h := mfderiv_comp x ((hp.sumElim hq).mdifferentiableAt (by simp) (x := Sum.inl x))
    (ContMDiff.inl (I := 𝓡 (d-1)) (n := ∞) |>.mdifferentiableAt (by simp))
  rw [mfderiv_sumInl (p := Sum.inl x)] at h
  apply ContinuousLinearMap.ext; intro a; exact congrArg (fun P : TangentSpace (𝓡 (d-1)) x →L[ℝ] Ambient d => P a) h.symm
private theorem sum_deriv_right (hp : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ P)
    (hq : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ Q) (x : T') :
    mfderiv (𝓡 (d-1)) (𝓡 d) (Sum.elim P Q) (.inr x) = mfderiv (𝓡 (d-1)) (𝓡 d) Q x := by
  have h := mfderiv_comp x ((hp.sumElim hq).mdifferentiableAt (by simp) (x := Sum.inr x))
    (ContMDiff.inr (I := 𝓡 (d-1)) (n := ∞) |>.mdifferentiableAt (by simp))
  rw [mfderiv_sumInr] at h
  apply ContinuousLinearMap.ext; intro a; exact congrArg (fun P : TangentSpace (𝓡 (d-1)) x →L[ℝ] Ambient d => P a) h.symm
end SumDerivatives

private def faceMap (P : S → Ambient d) (Q : S' → Ambient d) : D → Ambient d :=
  Sum.elim (P ∘ Subtype.val) (Q ∘ Subtype.val)

private theorem faceMap_smooth {P : S → Ambient d} {Q : S' → Ambient d}
    (hP : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ P) (hQ : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ Q) :
    ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (faceMap j j' hj hj' P Q) :=
  (hP.comp contMDiff_subtype_val).sumElim (hQ.comp contMDiff_subtype_val)

private theorem faceMap_deriv_left {P : S → Ambient d} {Q : S' → Ambient d}
    (hP : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ P) (hQ : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ Q)
    (x : retainedFace j hj) :
    mfderiv (𝓡 (d-1)) (𝓡 d) (faceMap j j' hj hj' P Q) (.inl x) =
      (mfderiv (𝓡 (d-1)) (𝓡 d) P x.val).comp
      (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (Subtype.val : retainedFace j hj → S) x) :=
  (sum_deriv_left (hP.comp contMDiff_subtype_val) (hQ.comp contMDiff_subtype_val) x).trans
    (mfderiv_comp x (hP.mdifferentiableAt (by simp)) (contMDiff_subtype_val (n := ∞) |>.mdifferentiableAt (by simp)))

private theorem faceMap_deriv_right {P : S → Ambient d} {Q : S' → Ambient d}
    (hP : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ P) (hQ : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ Q)
    (x : retainedFace j' hj') :
    mfderiv (𝓡 (d-1)) (𝓡 d) (faceMap j j' hj hj' P Q) (.inr x) =
      (mfderiv (𝓡 (d-1)) (𝓡 d) Q x.val).comp
      (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (Subtype.val : retainedFace j' hj' → S') x) :=
  (sum_deriv_right (hP.comp contMDiff_subtype_val) (hQ.comp contMDiff_subtype_val) x).trans
    (mfderiv_comp x (hQ.mdifferentiableAt (by simp)) (contMDiff_subtype_val (n := ∞) |>.mdifferentiableAt (by simp)))

local notation "I₀" => retainedInclusion (f := f) (g := g) j j' hj hj'

def parametrizedGluedRegion :
    letI := (A).chartedSpace
    ImmersedRegion d (Glued l k) D := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  have hinc := retainedInclusion_embedding (f := f) (g := g) j j' hj hj'
  have hp := faceMap_smooth j j' hj hj' f.boundaryMap.contMDiff g.boundaryMap.contMDiff
  have hphys : F ∘ I₀ = faceMap j j' hj hj' f.boundaryMap g.boundaryMap := by funext x; cases x <;> rfl
  have hs : ContMDiff (𝓡 (d-1)) (𝓡∂ d) ∞ I₀ := (A).contMDiff_of_physical hinc.continuous (hphys ▸ hp)
  refine {map := ⟨F,(A).contMDiff_physical (A).continuous_physical⟩
          differential_injective := (A).mfderiv_physical_injective (A).continuous_physical
          boundary := {inclusion := ⟨I₀,hs⟩
                       embedding := hinc
                       range_eq := (retainedInclusion_range (f := f) (g := g) j j' hj hj').trans
                         (immersedGlued_boundary u v hc hc' j j' hj hj' hr hrR agree opposite).symm
                       differential_injective := ?_}}
  intro x a b hab
  have h := mfderiv_comp x ((A).contMDiff_physical (A).continuous_physical |>.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  have h' := congrArg (mfderiv (𝓡∂ d) (𝓡 d) F (I₀ x)) hab
  change ((mfderiv (𝓡∂ d) (𝓡 d) F (I₀ x)).comp (mfderiv (𝓡 (d-1)) (𝓡∂ d) I₀ x)) a = ((mfderiv (𝓡∂ d) (𝓡 d) F (I₀ x)).comp (mfderiv (𝓡 (d-1)) (𝓡∂ d) I₀ x)) b at h'
  rw [←h,hphys] at h'
  change mfderiv (𝓡 (d-1)) (𝓡 d) (faceMap j j' hj hj' f.boundaryMap g.boundaryMap) x a = _ at h'
  cases x with
  | inl x =>
    rw [faceMap_deriv_left j j' hj hj' f.boundaryMap.contMDiff g.boundaryMap.contMDiff] at h'
    exact subtype_deriv_injective _ x (f.boundaryDerivative_injective _ h')
  | inr x =>
    rw [faceMap_deriv_right j j' hj hj' f.boundaryMap.contMDiff g.boundaryMap.contMDiff] at h'
    exact subtype_deriv_injective _ x (g.boundaryDerivative_injective _ h')

local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' hr hrR agree opposite

private theorem parametrized_boundaryMap :
    letI := (A).chartedSpace
    ((G₀).boundaryMap : D → Ambient d) = faceMap j j' hj hj' f.boundaryMap g.boundaryMap := by
  funext x; cases x <;> rfl

private abbrev faceDerivative {T : Type*} [TopologicalSpace T] [ChartedSpace (Ambient (d-1)) T]
    (P : T → Ambient d) (x : T) : TangentSpace (𝓡 (d-1)) x →L[ℝ] Ambient d :=
  mfderiv (𝓡 (d-1)) (𝓡 d) P x

def retainedUnitNormal :
    letI := (A).chartedSpace
    (G₀).UnitNormal := by
  letI := (A).chartedSpace
  refine {map := ⟨faceMap j j' hj hj' n.map n'.map, faceMap_smooth j j' hj hj' n.map.contMDiff n'.map.contMDiff⟩
          norm_one := ?_
          orthogonal := ?_}
  · rintro (x|x)
    · exact n.norm_one _
    · exact n'.norm_one _
  · have hb := parametrized_boundaryMap u v hc hc' j j' hj hj' hr hrR agree opposite
    intro x w
    change inner ℝ (faceDerivative (G₀).boundaryMap x w : Ambient d) _ = 0
    rw [hb]
    unfold faceDerivative
    cases x with
    | inl x =>
      change inner ℝ ((faceDerivative (faceMap j j' hj hj' f.boundaryMap g.boundaryMap) (Sum.inl x)) w : Ambient d) _ = _
      unfold faceDerivative
      rw [faceMap_deriv_left j j' hj hj' f.boundaryMap.contMDiff g.boundaryMap.contMDiff]
      exact n.orthogonal _ _
    | inr x =>
      change inner ℝ ((faceDerivative (faceMap j j' hj hj' f.boundaryMap g.boundaryMap) (Sum.inr x)) w : Ambient d) _ = _
      unfold faceDerivative
      rw [faceMap_deriv_right j j' hj hj' f.boundaryMap.contMDiff g.boundaryMap.contMDiff]
      exact n'.orthogonal _ _

theorem retainedCurvature :
    letI := (A).chartedSpace
    (G₀).CurvatureBound (retainedUnitNormal u v hc hc' j j' hj hj' hr hrR agree opposite) R := by
  letI := (A).chartedSpace
  intro x w
  change R * ‖(faceDerivative (faceMap j j' hj hj' n.map n'.map) x w : Ambient d)‖ ≤ ‖(faceDerivative (G₀).boundaryMap x w : Ambient d)‖
  unfold faceDerivative
  rw [parametrized_boundaryMap u v hc hc' j j' hj hj' hr hrR agree opposite]
  rcases x with x|x
  · change R * ‖(faceDerivative (faceMap j j' hj hj' n.map n'.map) (.inl x) w : Ambient d)‖ ≤
      ‖(faceDerivative (faceMap j j' hj hj' f.boundaryMap g.boundaryMap) (.inl x) w : Ambient d)‖
    unfold faceDerivative
    rw [faceMap_deriv_left j j' hj hj' n.map.contMDiff n'.map.contMDiff,
      faceMap_deriv_left j j' hj hj' f.boundaryMap.contMDiff g.boundaryMap.contMDiff]
    exact hc _ _
  · change R * ‖(faceDerivative (faceMap j j' hj hj' n.map n'.map) (.inr x) w : Ambient d)‖ ≤
      ‖(faceDerivative (faceMap j j' hj hj' f.boundaryMap g.boundaryMap) (.inr x) w : Ambient d)‖
    unfold faceDerivative
    rw [faceMap_deriv_right j j' hj hj' n.map.contMDiff n'.map.contMDiff,
      faceMap_deriv_right j j' hj hj' f.boundaryMap.contMDiff g.boundaryMap.contMDiff]
    exact hc' _ _

end ExtendibilityPaper.SectionEight

import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportFixed

/-! The two material annuli as a single smooth disjoint-union source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli.MaterialSum
open Geometry TameParameterSpace WorkingCollar
variable {X Y : Type*}

def tag (i : Bool) (x : X) : X ⊕ X := if i then Sum.inr x else Sum.inl x
def fold : X ⊕ X → X := Sum.elim id id
def merge (f : Bool → X → Y) : X ⊕ X → Y := Sum.elim (f false) (f true)

@[simp] theorem fold_tag (i : Bool) (x : X) : fold (tag i x)=x := by cases i <;> rfl
@[simp] theorem merge_tag (f : Bool → X → Y) (i : Bool) (x : X) :
    merge f (tag i x)=f i x := by cases i <;> rfl
theorem tag_surj (z : X⊕X) : ∃ (i : Bool) (x : X), tag i x=z := by
  cases z with
  | inl x => exact ⟨false,x,rfl⟩
  | inr x => exact ⟨true,x,rfl⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem tagged_nhds (i : Bool) (x : X) : ∀ᶠ z in 𝓝 (tag i x), tag i (fold z)=z := by
  have ho : IsOpen (range (tag (X:=X) i)) := by cases i <;> first | exact isOpen_range_inl | exact isOpen_range_inr
  filter_upwards [ho.mem_nhds (mem_range_self x)] with z hz
  obtain ⟨a,rfl⟩ := hz
  rw [fold_tag]

section Manifold
variable {E F HX HY : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace HX] [TopologicalSpace HY] {I : ModelWithCorners ℝ E HX} {J : ModelWithCorners ℝ F HY}
  [ChartedSpace HX X] [ChartedSpace HY Y]

theorem smooth_tag (i : Bool) : ContMDiff I I ∞ (tag (X:=X) i) := by
  cases i
  · exact ContMDiff.inl
  · exact ContMDiff.inr

theorem smooth_fold : ContMDiff I I ∞ (fold (X:=X)) := contMDiff_id.sumElim contMDiff_id

theorem smooth_merge {f : Bool → X → Y} (hf : ∀ i,ContMDiff I J ∞ (f i)) :
    ContMDiff I J ∞ (merge f) := (hf false).sumElim (hf true)

theorem derivative_tag (i : Bool) (x : X) :
    mfderiv I I (tag (X:=X) i) x=ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  cases i
  · exact mfderiv_sumInl (p:=(Sum.inl x : X⊕X))
  · exact mfderiv_sumInr

theorem derivative_on_tag {f : X⊕X → Y} (hf : ContMDiff I J ∞ f) (i : Bool) (x : X) :
    mfderiv I J f (tag i x)=mfderiv I J (f ∘ tag i) x := by
  have h := mfderiv_comp x (hf.mdifferentiableAt (by simp))
    ((smooth_tag (I:=I) i).mdifferentiableAt (by simp))
  rw [derivative_tag,ContinuousLinearMap.comp_id] at h
  exact h.symm

end Manifold

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable (b : SmoothBoundary d M N) {R : ℝ}

def boundary : SmoothBoundary d (M⊕M) (N⊕N) where
  inclusion := ⟨merge (fun i => tag i ∘ b.inclusion),
    smooth_merge (fun i => (smooth_tag i).comp b.inclusion.contMDiff)⟩
  embedding := by
    letI : CompactSpace N := b.compactSpace
    apply IsClosedEmbedding.isEmbedding
    apply Continuous.isClosedEmbedding
    · exact (smooth_merge (fun i => (smooth_tag i).comp b.inclusion.contMDiff)).continuous
    · rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (b.embedding.injective (Sum.inl.inj h))
      · exact False.elim (Sum.inl_ne_inr h)
      · exact False.elim (Sum.inr_ne_inl h)
      · exact congrArg Sum.inr (b.embedding.injective (Sum.inr.inj h))
  range_eq := by
    rw [ModelWithCorners.boundary_disjointUnion,←b.range_eq]
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      cases x with
      | inl x => exact Or.inl ⟨_,⟨x,rfl⟩,rfl⟩
      | inr x => exact Or.inr ⟨_,⟨x,rfl⟩,rfl⟩
    · rintro (⟨_,⟨x,rfl⟩,rfl⟩|⟨_,⟨x,rfl⟩,rfl⟩)
      · exact ⟨Sum.inl x,rfl⟩
      · exact ⟨Sum.inr x,rfl⟩
  differential_injective := by
    intro z
    obtain ⟨i,x,rfl⟩ := tag_surj z
    let f := merge (fun i => tag i ∘ b.inclusion)
    have hf : ContMDiff (𝓡 (d-1)) (𝓡∂ d) ∞ f := smooth_merge (fun i => (smooth_tag i).comp b.inclusion.contMDiff)
    change Function.Injective (mfderiv _ _ f (tag i x))
    rw [derivative_on_tag hf i x,show f ∘ tag i=tag i ∘ b.inclusion from funext (merge_tag (fun i => tag i ∘ b.inclusion) i)]
    rw [mfderiv_comp x ((smooth_tag i).mdifferentiableAt (by simp)) (b.inclusion.contMDiff.mdifferentiableAt (by simp)),
      derivative_tag,ContinuousLinearMap.id_comp]
    exact b.differential_injective x

variable {b}

def region (p : Bool → Point b R) : ImmersedRegion d (M⊕M) (N⊕N) where
  boundary := boundary b
  map := ⟨merge (fun i => (p i).f.map),smooth_merge (fun i => (p i).f.map.contMDiff)⟩
  differential_injective := by
    intro z
    obtain ⟨i,x,rfl⟩ := tag_surj z
    change Function.Injective (mfderiv _ _ (merge (fun i => (p i).f.map)) _)
    rw [derivative_on_tag (smooth_merge (fun i => (p i).f.map.contMDiff)) i x,
      show merge (fun i => (p i).f.map) ∘ tag i=(p i).f.map from funext (merge_tag _ i)]
    exact (p i).f.differential_injective x

theorem boundaryMap_tag (p : Bool → Point b R) (i : Bool) (x : N) :
    (region p).boundaryMap (tag i x)=(p i).f.boundaryMap x := by
  change merge (fun i => (p i).f.map) (merge (fun i => tag i ∘ b.inclusion) (tag i x))=_
  rw [merge_tag,Function.comp_apply,merge_tag]
  change (p i).f.map (b.inclusion x)=(p i).f.map ((p i).f.boundary.inclusion x)
  rw [(p i).boundary_eq]

theorem boundaryDerivative_tag (p : Bool → Point b R) (i : Bool) (x : N) :
    (region p).boundaryDerivative (tag i x)=(p i).f.boundaryDerivative x := by
  change mfderiv _ _ _ _=_
  rw [derivative_on_tag (region p).boundaryMap.contMDiff i x,
    show (region p).boundaryMap ∘ tag i=(p i).f.boundaryMap from funext (boundaryMap_tag p i)]

def normal (p : Bool → Point b R) : (region p).UnitNormal where
  map := ⟨merge (fun i => (p i).normal.map),smooth_merge (fun i => (p i).normal.map.contMDiff)⟩
  norm_one := by
    intro z
    obtain ⟨i,x,rfl⟩ := tag_surj z
    change ‖merge (fun i => (p i).normal.map) (tag i x)‖=1
    rw [merge_tag,(p i).normal.norm_one]
  orthogonal := by
    intro z v
    obtain ⟨i,x,rfl⟩ := tag_surj z
    rw [boundaryDerivative_tag]
    change inner ℝ ((p i).f.boundaryDerivative x v) (merge (fun i => (p i).normal.map) (tag i x))=0
    rw [merge_tag]; exact (p i).normal.orthogonal x v

theorem curvature (p : Bool → Point b R) : (region p).CurvatureBound (normal p) R := by
  intro z v
  obtain ⟨i,x,rfl⟩ := tag_surj z
  have hD : (normal p).derivative (tag i x)=(p i).normal.derivative x := by
    exact (derivative_on_tag (normal p).map.contMDiff i x).trans (by
      rw [show (normal p).map ∘ tag i=(p i).normal.map from funext (merge_tag (fun i => (p i).normal.map) i)])
  rw [hD,boundaryDerivative_tag]
  exact (p i).curvature x v

end ExtendibilityPaper.SectionNine.MovingAnnuli.MaterialSum

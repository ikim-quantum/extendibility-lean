import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportSumCollar

/-! The two material annuli as a single smooth disjoint-union source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli.MaterialSum
open Geometry TameParameterSpace WorkingCollar

section
variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

theorem continuous_merge {f : Bool → P × X → Y} (hf : ∀ i,Continuous (f i)) :
    Continuous (fun z : P × (X⊕X) => merge (fun i x => f i (z.1,x)) z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,z⟩
  obtain ⟨i,x,rfl⟩ := tag_surj z
  have hfold : Continuous (fold (X:=X)) := continuous_id.sumElim continuous_id
  apply ((hf i).comp (continuous_id.prodMap hfold)).continuousAt.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto (t,tag i x)).eventually (tagged_nhds i x)] with z hz
  change merge (fun i x => f i (z.1,x)) z.2=f i (z.1,fold z.2)
  nth_rw 1 [←hz]
  exact merge_tag _ _ _

variable {E F HX HY : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace HX] [TopologicalSpace HY] {I : ModelWithCorners ℝ E HX} {J : ModelWithCorners ℝ F HY}
  [ChartedSpace HX X] [ChartedSpace HY Y] [IsManifold I ∞ X] [IsManifold J ∞ Y]

private theorem tangent_fold (i : Bool) (x : X) (v : TangentSpace I x) :
    tangentMap I I fold ⟨tag i x,v⟩=⟨x,v⟩ := by
  have hD := derivative_on_tag (smooth_fold (I:=I) (X:=X)) i x
  rw [show fold ∘ tag i=id from funext (fold_tag i),mfderiv_id] at hD
  change (⟨fold (tag i x),mfderiv I I fold (tag i x) v⟩ : TangentBundle I X)=_
  rw [hD]
  exact congrArg (fun y : X => (⟨y,v⟩ : TangentBundle I X)) (fold_tag i x)

theorem continuous_tangent_merge (f : Bool → P → X → Y)
    (hs : ∀ i t,ContMDiff I J ∞ (f i t))
    (hf : ∀ i,Continuous (fun z : P × TangentBundle I X => tangentMap I J (f i z.1) z.2)) :
    Continuous (fun z : P × TangentBundle I (X⊕X) =>
      tangentMap I J (merge (fun i => f i z.1)) z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,⟨z,v⟩⟩
  obtain ⟨i,x,rfl⟩ := tag_surj z
  let B (z : P × TangentBundle I (X⊕X)) := z.2.1
  have hB : Continuous B := (FiberBundle.continuous_proj E _).comp continuous_snd
  have ht := (smooth_fold (I:=I) (X:=X)).continuous_tangentMap (by simp)
  apply ((hf i).comp (continuous_id.prodMap ht)).continuousAt.congr_of_eventuallyEq
  have hloc := (hB.tendsto (t,⟨tag i x,v⟩)).eventually (tagged_nhds i x)
  filter_upwards [hloc] with z hz
  rcases z with ⟨t,⟨z,w⟩⟩
  change tag i (fold z)=z at hz
  generalize hx : fold z=y at hz
  subst z
  change tangentMap I J (merge (fun i => f i t)) ⟨tag i y,w⟩=
    tangentMap I J (f i t) (tangentMap I I fold ⟨tag i y,w⟩)
  rw [tangent_fold]
  have hD := derivative_on_tag (smooth_merge (fun i => hs i t)) i y
  rw [show merge (fun i => f i t) ∘ tag i=f i t from funext (merge_tag _ i)] at hD
  simp only [tangentMap,hD]
  exact congrArg (fun z : Y => (⟨z,mfderiv I J (f i t) y w⟩ : TangentBundle J Y)) (merge_tag _ i y)

end
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}


/-- The actual two moving tame points give a single continuous tame point
on the disjoint union, including the tangent coordinate of its unit normal. -/
theorem continuous_point {P : Type*} [TopologicalSpace P] (p : Bool → P → Point b R)
    (hp : ∀ i, Continuous (p i)) : Continuous (fun t => point (fun i => p i t)) := by
  letI : CompactSpace N := b.compactSpace
  letI : LocallyCompactSpace (TangentBundle (𝓡∂ d) M) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡∂ d).tangent
  letI : LocallyCompactSpace (TangentBundle (𝓡 (d-1)) N) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 (d-1)).tangent
  apply Point.continuous_of_uncurry
  · exact continuous_merge (fun i => ((Point.continuous_mapContinuous.comp (hp i)).comp continuous_fst).eval continuous_snd)
  · exact continuous_tangent_merge (fun i t => (p i t).f.map) (fun i t => (p i t).f.map.contMDiff)
      (fun i => ((Point.continuous_tangentContinuous.comp (hp i)).comp continuous_fst).eval continuous_snd)
  · exact continuous_merge (fun i => ((Point.continuous_normalContinuous.comp (hp i)).comp continuous_fst).eval continuous_snd)
  · exact continuous_tangent_merge (fun i t => (p i t).normal.map) (fun i t => (p i t).normal.map.contMDiff)
      (fun i => ((Point.continuous_normalTangentContinuous.comp (hp i)).comp continuous_fst).eval continuous_snd)

end ExtendibilityPaper.SectionNine.MovingAnnuli.MaterialSum

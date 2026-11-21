import ExtendibilityPaper.SectionNine.BridgeFrameWeakMaterialPath
import ExtendibilityPaper.SectionNine.BridgeFrameOuterLabel
import ExtendibilityPaper.SectionNine.BridgeFrameTrackedPath

/-! A regular homotopy tracking only the labeled outer faces gives a
fixed-scale readout path on both *full* endpoint annuli. The two original
decompositions may have different inner rims on the same material source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N]
  {f : ImmersedRegion d M N} {Q δ : ℝ}

theorem full_readouts_of_tracked_faces {U V : Set M} {F D : Set (Ambient d)}
    (P : TrackedMaterialPath f U V F D δ)
    (H : Bool → TameParameterSpace.Point f.boundary Q)
    (endpoint : ∀ e, (H e).f=P.region (readoutEndpoint e).val)
    (a : (e : Bool) → Bool → MarkedAnnularEnd (P.region (readoutEndpoint e).val))
    (T : Bool → Set M) (closed : ∀ e, IsClosed (T e))
    (apart : ∀ e i, Disjoint (a e i).source (a e (!i)).source)
    (cover : ∀ e i x, x∈(a e i).source ∨ x∈(a e (!i)).source ∨ x∈T e)
    (seam : ∀ e i x, x∈(a e i).source ∩ T e → ∃ n, x=(a e i).mark (n,0))
    (boundaryFace : ∀ i, (a false i).outerSource ⊆ range f.boundary.inclusion)
    (component : ∀ i, IsOpen (f.boundary.inclusion ⁻¹' (a false i).outerSource))
    (sameFace : ∀ i, (a true i).outerSource=(a false i).outerSource)
    (left : (a false false).outerSource ⊆ U) (right : (a false true).outerSource ⊆ V)
    (firstFill : F=(a false false).outer.image) (lastFill : D=(a false true).outer.image)
    (hδ : 0≤δ)
    (endGap : ∀ x∈(a true false).outer.image, ∀ y∈(a true true).outer.image, δ≤dist x y)
    (original : ∀ e i, TameParameterSpace.Point (a e i).annulus.boundary Q)
    (hOrig : ∀ e i, (original e i).f=(a e i).annulus)
    (fullTube : ∀ e i, InjOn (WorkingCollar.normalTube (original e i).f (original e i).normal)
      (univ ×ˢ Ioo (-Q) Q)) :
    ∃ γ : C(unitInterval,TameReadout f.boundary Q (δ/2)),
      (∀ e, (γ (readoutEndpoint e)).val.1=H e) ∧
      ∀ e i, range ((γ (readoutEndpoint e)).val.2.2 i)=(a e i).source := by
  let g (t : unitInterval) := P.region t.val
  have gs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (g z.1).map z.2) :=
    P.smooth.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
  have ep0 : (H false).f=P.region 0 := endpoint false
  have normal := (H false).normal
  rw [ep0] at normal
  have labelExists (i : Bool) := (a false i).outer_label normal
    (by rw [P.boundary]; exact boundaryFace i) (by rw [P.boundary]; exact component i)
  choose j sj rj oj lab using labelExists
  have labels (i : Bool) (n : RoundBall.Boundary d) : f.boundary.inclusion (j i n)=(a false i).mark (n,1) := by
    rw [←P.boundary 0]; exact lab i n
  have tagged (i : Bool) : range (f.boundary.inclusion ∘ j i)=(a false i).outerSource :=
    congrArg range (funext (labels i))
  have facets : Disjoint (range (j false)) (range (j true)) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have eq := (labels false x).symm.trans ((congrArg f.boundary.inclusion hy.symm).trans (labels true y))
    exact disjoint_left.mp (apart false false) (mem_range_self (x,1)) ⟨(y,1),eq.symm⟩
  let motion (i : Bool) := if i then P.last else P.first
  have track (i : Bool) (t : unitInterval) (n : RoundBall.Boundary d) :
      (g t).boundaryMap (j i n)=motion i t ((a false i).annulus.map (n,1)) := by
    change (P.region t.val).map ((P.region t.val).boundary.inclusion (j i n))=_
    rw [P.boundary,labels,←(a false i).physical]
    change _=motion i t ((P.region 0).map _)
    rw [P.start]
    cases i
    · exact P.at_first t _ (left (mem_range_self n))
    · exact P.at_last t _ (right (mem_range_self n))
  have inj (i : Bool) (t : unitInterval) : Injective ((g t).boundaryMap ∘ j i) := by
    intro n m eq
    change (g t).boundaryMap (j i n)=(g t).boundaryMap (j i m) at eq
    rw [track,track] at eq
    exact congrArg Prod.fst ((a false i).embedded ((motion i t).injective eq))
  have gap (t : unitInterval) (n m : RoundBall.Boundary d) : δ≤dist ((g t).boundaryMap (j false n)) ((g t).boundaryMap (j true m)) := by
    rw [track,track]
    exact P.gap _ t.property _ (mem_image_of_mem _ (firstFill.symm.subset ((a false false).contained (mem_range_self (n,1)))))
      _ (mem_image_of_mem _ (lastFill.symm.subset ((a false true).contained (mem_range_self (m,1)))))
  have initialGap := P.gap 0 (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  rw [show (P.first 0 : Ambient d → Ambient d)=id from funext P.first_start,
    show (P.last 0 : Ambient d → Ambient d)=id from funext P.last_start,image_id,image_id] at initialGap
  have same : (H false).f=f := by
    have hb := (H false).boundary_eq
    have hm : (H false).f.map=f.map := ContMDiffMap.ext (fun x => (congrArg (fun k : ImmersedRegion d M N => k.map x) ep0).trans (P.start x))
    cases hh : (H false).f
    cases f
    simp only [hh] at hb hm
    cases hb
    cases hm
    rfl
  have collarExists : ∃ v : f.UnitNormal, Nonempty (f.InnerNormalCollar v Q) := by
    rw [←same]
    exact ⟨(H false).normal,⟨(H false).collar⟩⟩
  obtain ⟨v,⟨collar⟩⟩ := collarExists
  obtain ⟨E,γ,hhost,hmarks,_⟩ := tame_material_path_of_weak_deformation j sj rj (fun i => (oj i).isOpen_range)
    (fun i => (oj i).injective) facets collar (H false).positive g (fun t => (P.boundary _).symm) gs inj a T closed apart cover seam
    (fun e i => by change range ((P.region _).boundary.inclusion ∘ j i)=_; rw [P.boundary,tagged]; cases e; rfl; exact (sameFace i).symm)
    hδ gap (fun e => by cases e; exact fun x hx y hy => initialGap x (firstFill.symm.subset hx) y (lastFill.symm.subset hy); exact endGap)
    (H false).positive H endpoint original hOrig fullTube
  refine ⟨γ,hhost,?_⟩
  intro e i
  have eq : ((γ (readoutEndpoint e)).val.2.2 i : RoundAnnulus.Source d → M)=(a e i).mark ∘ E e i :=
    funext (hmarks e i)
  rw [eq]
  exact (show Surjective (E e i) from (E e i).surjective).range_comp _

end ExtendibilityPaper.SectionNine.BridgeSpine

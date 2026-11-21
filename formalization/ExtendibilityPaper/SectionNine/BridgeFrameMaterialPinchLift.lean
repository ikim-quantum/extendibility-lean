import ExtendibilityPaper.SectionNine.BridgeFrameMiddlePinch
import ExtendibilityPaper.SectionNine.BridgeFrameRawHandle

/-! A contraction of the closed material profile lifts to a continuous
self-map of the original whole source that fixes both marked annuli.
Only the representative chart is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [CompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : HandleCharts (d:=d) M V}

theorem lift_material_profile (S : HandlePieces f C) (G : ℝ → ℝ × V → ℝ × V)
    (hg : Continuous (uncurry G)) (maps : ∀ t, MapsTo (G t) (C.chart '' S.tube) (C.chart '' S.tube))
    (left : ∀ t x, x∈S.left∩S.tube → G t (C.chart x)=C.chart x)
    (right : ∀ t x, x∈S.right∩S.tube → G t (C.chart x)=C.chart x) :
    ∃ K : ℝ → M → M, Continuous (uncurry K) ∧ (∀ t x, x∈S.left∪S.right → K t x=x) ∧
      ∀ t x, x∈S.tube → K t x∈S.tube ∧ C.chart (K t x)=G t (C.chart x) := by
  classical
  letI : CompactSpace S.tube := isCompact_iff_compactSpace.mp S.closed_tube.isCompact
  let e := Equiv.Set.imageOfInjOn C.chart S.tube S.tube_chart
  have he : Continuous (e : S.tube → C.chart '' S.tube) :=
    (continuousOn_iff_continuous_restrict.mp S.continuous_tube).subtype_mk _
  let A := he.homeoOfEquivCompactToT2
  have hA (z : S.tube) : (A z).val=C.chart z.val := rfl
  let K (t : ℝ) (x : M) := if hx : x∈S.tube then
    (A.symm ⟨G t (C.chart x),maps t (mem_image_of_mem _ hx)⟩).val else x
  have kt (t : ℝ) (x : M) (hx : x∈S.tube) : K t x∈S.tube ∧ C.chart (K t x)=G t (C.chart x) := by
    let y : C.chart '' S.tube := ⟨_,maps t (mem_image_of_mem _ hx)⟩
    have h := congrArg Subtype.val (A.apply_symm_apply y)
    change C.chart (A.symm y).val=G t (C.chart x) at h
    exact ⟨by simpa only [K,dite_eq_left hx] using (A.symm y).property,by simpa only [K,dite_eq_left hx] using h⟩
  have kc (t : ℝ) (x : M) (hx : x∈S.left∪S.right) : K t x=x := by
    by_cases ht : x∈S.tube
    · rcases hx with l|r
      · exact S.tube_chart (kt t x ht).1 ht ((kt t x ht).2.trans (left t x ⟨l,ht⟩))
      · exact S.tube_chart (kt t x ht).1 ht ((kt t x ht).2.trans (right t x ⟨r,ht⟩))
    · simp [K,ht]
  let T := (univ : Set ℝ) ×ˢ S.tube
  let B := (univ : Set ℝ) ×ˢ (S.left∪S.right)
  have tubeCont : ContinuousOn (uncurry K) T := by
    apply continuousOn_iff_continuous_restrict.mpr
    let map (x : T) : C.chart '' S.tube := ⟨G x.val.1 (C.chart x.val.2),maps _ (mem_image_of_mem _ x.property.2)⟩
    have co : Continuous (fun x : T => (⟨x.val.2,x.property.2⟩ : S.tube)) := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have cm : Continuous map := (hg.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuousOn_iff_continuous_restrict.mp S.continuous_tube).comp co))).subtype_mk _
    apply (continuous_subtype_val.comp (A.symm.continuous.comp cm)).congr
    intro x; simp [K,uncurry,map,x.property.2]
  have capCont : ContinuousOn (uncurry K) B := continuous_snd.continuousOn.congr (fun x hx => kc _ _ hx.2)
  have union : T∪B=univ := eq_univ_iff_forall.mpr (fun z => by
    rcases S.cover z.2 with h|h|h
    · exact Or.inr ⟨mem_univ _,.inl h⟩
    · exact Or.inr ⟨mem_univ _,.inr h⟩
    · exact Or.inl ⟨mem_univ _,h⟩)
  exact ⟨K,continuousOn_univ.mp (union ▸ tubeCont.union_of_isClosed capCont (isClosed_univ.prod S.closed_tube)
    (isClosed_univ.prod (S.closed_left.union S.closed_right))),kc,kt⟩

end ExtendibilityPaper.SectionNine.BridgeFrame

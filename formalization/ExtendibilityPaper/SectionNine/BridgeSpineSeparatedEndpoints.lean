import ExtendibilityPaper.SectionNine.BridgeSpineStandardConnection
import ExtendibilityPaper.SectionNine.BridgeSpineTamePlacement

/-! Whole-bridge comparison on independently charted sources with independently
located physical ends and a positive lower bound on their clearance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] {b : SmoothBoundary d M N} {R δ : ℝ}
  {j : ImmersedRegion d M N} {p : Point b R} {u v : Ambient d} {r : ℝ} {F : Bool → SmoothDiskEmbedding d}

private def pushLabels (L : OuterFaceLabels j p u v r F) (A : Ambient d ≃ₘ[ℝ] Ambient d)
    (q : Point b R) (map : ∀ x, q.f.map x=A (p.f.map x)) (G : Bool → SmoothDiskEmbedding d)
    (images : ∀ i, A '' (F i).image=(G i).image) : OuterFaceLabels j q u v r G := by
  have atRim (n : N) : q.f.boundaryMap n=A (p.f.boundaryMap n) := by
    change q.f.map (q.f.boundary.inclusion n)=A (p.f.map (p.f.boundary.inclusion n))
    rw [q.boundary_eq,p.boundary_eq,map]
  refine ⟨L.label,L.continuous,L.open_range,L.material,?_,?_,?_⟩
  · intro i
    rw [show q.f.boundaryMap ∘ L.label i=A ∘ p.f.boundaryMap ∘ L.label i from funext (fun x => atRim _),
      range_comp,L.face,←images]
    exact A.toHomeomorph.image_frontier _
  · intro i x y h
    apply L.embedded i
    exact A.injective ((atRim _).symm.trans (h.trans (atRim _)))
  · intro i n
    apply inward_ray_of_material_side q.collar q.positive
    have occ := material_side_of_inward_rays p.collar p.positive (L.label i) (L.open_range i) (F i)
      (L.face i) (L.inward i) n
    rw [p.boundary_eq] at occ
    rw [q.boundary_eq]
    filter_upwards [occ] with x hx
    rw [map,←images]
    exact mem_image_of_mem _ hx

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
private theorem placeEndpoint (L : OuterFaceLabels j p u v r F) (A : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (s : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => A z.1 z.2)) (start : ∀ x, A 0 x=x)
    (host : ∀ t, (p.f.postcompose (A t)).IsTame R) (disks : ∀ i t, ((F i).postcompose (A t)).IsTameBoundary R)
    (gap : ∀ t, ∀ x∈A t '' (F false).image, ∀ y∈A t '' (F true).image, δ≤dist x y) :
    ∃ q : Point b R, StandardConnection L.label δ p q ∧ ∀ x, q.f.map x=A 1 (p.f.map x) := by
  let H (t : ℝ) := Point.ofTame (p.f.postcompose (A t)) p.boundary_eq (host t)
  refine ⟨H 1,⟨H,Point.eq_of_map_eq _ _ (fun x => start _),rfl,p.f.contMDiff_postcompose_family A s,?_⟩,fun _ => rfl⟩
  intro t
  let G (i) := (F i).postcompose (A t)
  let P := pushLabels L (A t) (H t) (fun _ => rfl) G (fun i => ((F i).postcompose_image _).symm)
  refine ⟨G,fun i => ⟨disks i t,P.embedded i,P.face i,P.inward i⟩,?_⟩
  simpa only [G,SmoothDiskEmbedding.postcompose_image] using gap t

variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M'] {b' : SmoothBoundary d M' N'}

/-- The physical fillings at the two endpoints may have unrelated shapes, sizes
and locations. The material inputs are independent charts onto the same ball
with two round holes, together with the labeled inward outer faces. -/
theorem separated_charted_bridge_deformation (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (p : Point b R) (q : Point b' R) (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (model' : range k.map=roundSource u v r)
    (F G : Bool → SmoothDiskEmbedding d) (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (G i).IsTameBoundary R)
    (a : OuterFaceLabels j p u v r F) (c : OuterFaceLabels k q u v r G)
    {δ : ℝ} (hδ : 0<δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(G false).image, ∀ y∈(G true).image, δ≤dist x y) :
    ∃ e : SmoothBoundaryReparametrization b b',
      (∀ i, e.boundary '' range (a.label i)=range (c.label i)) ∧ StandardConnection a.label δ p (e.point q) := by
  obtain ⟨w,z,⟨A,sA,A₀,A₁,A₂,gA⟩,⟨B,sB,B₀,B₁,B₂,gB⟩⟩ :=
    common_round_fillings hd _ _ _ _ hδ gap gap'
  obtain ⟨l,lh,left⟩ := tame_ambient_placement p F ft A sA A₀ gA
  obtain ⟨m,mh,right⟩ := tame_ambient_placement q G gt B sB B₀ gB
  let K := max l m
  have Kp : 0<K := zero_lt_one.trans_le (lh.trans (le_max_left ..))
  obtain ⟨U,sU,U₀,U₁,hu',du,ug⟩ := left K (le_max_left ..)
  obtain ⟨V,sV,V₀,V₁,hv',dv,vg⟩ := right K (le_max_right ..)
  obtain ⟨p',lp,pm⟩ := placeEndpoint a U sU U₀ hu' du ug
  obtain ⟨q',rq,qm⟩ := placeEndpoint c V sV V₀ hv' dv vg
  let w' (i : Bool) := if i then z else w
  let D (i : Bool) := SmoothDiskEmbedding.round (K • (w' i).center) (K*(w' i).radius) (mul_pos Kp (w' i).positive)
  have imageEnd (S : Bool → SmoothDiskEmbedding d) (J X : Ambient d ≃ₘ[ℝ] Ambient d)
      (h : ∀ x, X x=K • J x) (h₀ : J '' (S false).image=w.filled) (h₁ : J '' (S true).image=z.filled) (i : Bool) :
      X '' (S i).image=(D i).image := by
    have eq : (X : Ambient d → Ambient d)=(fun y : Ambient d => K • y) ∘ J := funext h
    have filled : J '' (S i).image=(w' i).filled := by cases i <;> assumption
    rw [eq,image_comp,filled]
    change (fun y : Ambient d => K • y) '' closedBall _ _=_
    rw [Metric.smul_image_closedBall Kp.ne',Real.norm_of_nonneg Kp.le,SmoothDiskEmbedding.round_image]
  have imU := imageEnd F (A 1) (U 1) U₁ A₁ A₂
  have imV := imageEnd G (B 1) (V 1) V₁ B₁ B₂
  let ap := pushLabels a (U 1) p' pm D imU
  let cq := pushLabels c (V 1) q' qm D imV
  have tame (i : Bool) : (D i).IsTameBoundary R := by
    apply tame_boundary_of_same_range ((F i).postcompose (U 1)) _ _ (du i 1)
    rw [(D i).boundaryMap_range_eq_frontier,SmoothDiskEmbedding.boundaryMap_range_eq_frontier,
      SmoothDiskEmbedding.postcompose_image,imU]
  have dg : ∀ x∈(D false).image, ∀ y∈(D true).image, δ≤dist x y := by
    simpa only [imU] using ug 1
  obtain ⟨e,H,T,labels,start,finish,smooth,std,clear⟩ :=
    independently_charted_bridge_deformation hd j k p' q' ij ik u v hu hv sep hr hl model model' D tame ap cq
      hδ.le dg (fun _ => ⟨_,_,_,_,mul_pos Kp w.positive,mul_pos Kp z.positive,
        SmoothDiskEmbedding.round_image ..,SmoothDiskEmbedding.round_image ..⟩)
  have middle : StandardConnection a.label δ p' (e.point q') :=
    ⟨H,start,finish,smooth,fun t => ⟨fun i => T i t,fun i => std i t,clear t⟩⟩
  exact ⟨e,labels,(lp.trans middle).trans (rq.symm.relabel e (fun i => (a.embedded i).of_comp) labels)⟩

end ExtendibilityPaper.SectionNine.BridgeSpine

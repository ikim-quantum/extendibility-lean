import ExtendibilityPaper.SectionNine.ReversePhysicalTrimParent
import ExtendibilityPaper.SectionNine.RoundShellStraighteningMaterial

/-! Cut the actual physical annulus along a parallel sphere. The whole
enclosed cut body is a smooth disk. Its complement in the starting disk
and the readout annulus left inside it are computed as material sets. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open Set Function Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry WorkingCollar
variable {d : ℕ} [NeZero d]
private abbrev CutAnn (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)

variable (B : CutAnn d) (hb : B.boundary=RoundAnnulus.boundary d) (bi : Injective B.map)
  (F : SmoothDiskEmbedding d) (sub : range B.map⊆F.image)
  (out : range F.boundaryMap=range (fun n : RoundBall.Boundary d => B.map (n,1)))
  {ν : B.UnitNormal} {R : ℝ} (u : B.InnerNormalCollar ν R) (hc : B.CurvatureBound ν R)

def discardedNormalBand (δ : ℝ) : Set (Ambient d) :=
  {x | ∃ (n : RoundBall.Boundary d) (t : ℝ), 0≤t ∧ t<δ ∧ B.boundaryMap (Sum.inr n)-t • ν.map (Sum.inr n)=x}

include hb bi sub out hc u in
theorem exists_occupied_cut_body {δ : ℝ} (hδ : 0<δ) (hδR : δ<R) :
    ∃ (hole cut : SmoothDiskEmbedding d) (ret : CutAnn d), Injective ret.map ∧
      range hole.boundaryMap=range (fun n : RoundBall.Boundary d => B.map (n,0)) ∧
      range cut.boundaryMap=range (fun n : RoundBall.Boundary d => B.boundaryMap (Sum.inr n)-δ • ν.map (Sum.inr n)) ∧
      cut.image=F.image \ discardedNormalBand B (ν:=ν) δ ∧
      range B.map=F.image \ interior hole.image ∧
      range ret.map=range B.map \ discardedNormalBand B (ν:=ν) δ ∧
      range ret.map=cut.image \ interior hole.image ∧
      hole.image⊆cut.image ∧ cut.image⊆F.image ∧
      ∃ (μ : ret.UnitNormal) (_ : ret.InnerNormalCollar μ ((R-δ)/3)),
        ret.CurvatureBound μ (R-δ) ∧ ret.boundary=B.boundary ∧
          (∀n, μ.map n=ν.map n) ∧
          (∀n : RoundBall.Boundary d, ret.boundaryMap (.inr n)=B.boundaryMap (.inr n)-δ • ν.map (.inr n)) := by
  let Z : Set (RoundAnnulus.Boundary d) := range (Sum.inr : RoundBall.Boundary d→RoundAnnulus.Boundary d)
  let slab := {p : RoundAnnulus.Boundary d×EuclideanHalfSpace 1 |
    p.1∈Z ∧ ImmersedRegion.collarParameter p<δ}
  have hcδ (p : RoundAnnulus.Boundary d×EuclideanHalfSpace 1) (hp : p∈slab) : p∈u.chart.source := by
    rw [u.source_eq]; exact hp.2.trans hδR
  have shallow : B.map '' (u.chart '' slab)=discardedNormalBand B (ν:=ν) δ := by
    ext x
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      obtain ⟨n,hn⟩ := hp.1
      exact ⟨n,_,ImmersedRegion.collarParameter_nonneg p,hp.2,
        by rw [u.normal_formula p (hcδ p hp),hn]⟩
    · rintro ⟨n,t,ht,htδ,rfl⟩
      let p : RoundAnnulus.Boundary d×EuclideanHalfSpace 1 := (.inr n,inwardHalf t)
      have hd : ImmersedRegion.collarParameter p=t := max_eq_right ht
      have hp : p∈slab := ⟨mem_range_self _,hd.trans_lt htδ⟩
      exact ⟨u.chart p,⟨p,hp,rfl⟩,by rw [u.normal_formula p (hcδ p hp),hd]⟩
  obtain ⟨G,hface,hGF,hB⟩ := RoundShellStraightening.exists_material_hole B bi F sub out
  have notShallow (n : RoundBall.Boundary d) : (n,(0:I))∉u.chart '' slab := by
    rintro ⟨p,hp,he⟩
    have face : u.chart (Sum.inl n,0)=(n,(0:I)) := by rw [u.boundary_eq,hb]; rfl
    have eq := u.chart.injOn (hcδ p hp) (show (Sum.inl n,0)∈u.chart.source by
      rw [u.source_eq]; exact hδ.trans hδR) (he.trans face.symm)
    have hz : (Sum.inl n : RoundAnnulus.Boundary d)∈Z := by
      change (Sum.inl n, (0 : EuclideanHalfSpace 1)).1∈Z
      rw [←eq]
      exact hp.1
    obtain ⟨_,bad⟩ := hz
    cases bad
  have safe : Disjoint G.image (discardedNormalBand B (ν:=ν) δ) := by
    apply Set.disjoint_left.mpr
    intro x hG hx
    rw [←shallow] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have hann : B.map y∈range B.map := mem_range_self _
    rw [hB] at hann
    have hbnd : B.map y∈range G.boundaryMap := by
      rw [G.boundaryMap_range_eq_frontier,G.isClosed_image.frontier_eq]
      exact ⟨hG,hann.2⟩
    rw [hface] at hbnd
    obtain ⟨n,hn⟩ := hbnd
    exact notShallow n ((bi hn).symm ▸ hy)
  let width := (R-δ)/3
  obtain ⟨k,B',ν',v,emb,hk,hbound,hphys,hnorm,hcurv,marked,fixed,_,_,_⟩ := exists_trimmed_parent u hc Z
    isClopen_range_inr hδ (w:=width) (b:=(δ+width+R)/2) (by dsimp [width]; linarith)
    (by dsimp [width]; linarith) (by dsimp [width]; linarith)
  have him : range B'.map=range B.map \ discardedNormalBand B (ν:=ν) δ := by
    change range (B'.map : RoundAnnulus.Source d → Ambient d)=_
    have eq : (B'.map : RoundAnnulus.Source d → Ambient d)=B.map ∘ k := funext hphys
    have dk : selectedDeepOriginal u Zᶜ δ=(u.chart '' slab)ᶜ := by
      simp [selectedDeepOriginal,slab]
    rw [eq,range_comp,hk,dk,←shallow]
    ext x
    constructor
    · rintro ⟨m,hm,rfl⟩
      exact ⟨mem_range_self _,fun ⟨q,hq,eq⟩ => hm (bi eq ▸ hq)⟩
    · rintro ⟨⟨m,rfl⟩,hm⟩
      exact ⟨m,fun hz => hm ⟨m,hz,rfl⟩,rfl⟩
  have hb' : Injective B'.map := fun x y he => emb.injective (bi ((hphys x).symm.trans (he.trans (hphys y))))
  have hout' (n : RoundBall.Boundary d) : B'.map (n,1)=B.boundaryMap (.inr n)-δ • ν.map (.inr n) := by
    have := marked (Sum.inr n) (mem_range_self _)
    change B'.map (B'.boundary.inclusion (.inr n))=_ at this
    rwa [hbound,hb] at this
  have hin' (n : RoundBall.Boundary d) : B'.map (n,0)=B.map (n,0) := by
    have := fixed (Sum.inl n) (by rintro ⟨_,h⟩; cases h)
    change B'.map (B'.boundary.inclusion (.inl n))=B.map (B.boundary.inclusion (.inl n)) at this
    rwa [hbound,hb] at this
  have adj : Disjoint (interior G.image) (range B'.map) :=
    Set.disjoint_left.mpr fun x hx h => ((hB ▸ ((him ▸ h).1)).2 hx)
  obtain ⟨G',hf,hi⟩ := FilledDiskExterior.exists_one_sided_occupied_filling B' hb' G
    (by rw [hface]; exact congrArg range (funext fun n => (hin' n).symm)) adj
  have union : G.image ∪ range B.map=F.image := by
    rw [hB]
    exact Set.Subset.antisymm (Set.union_subset (hGF.trans interior_subset) sdiff_subset)
      fun x hx => by by_cases h : x∈G.image; exact Or.inl h; exact Or.inr ⟨hx,fun k => h (interior_subset k)⟩
  have cutim : G'.image=F.image \ discardedNormalBand B (ν:=ν) δ := by
    rw [hi,him,←union]
    ext x
    have sep : x∈G.image → x∉discardedNormalBand B (ν:=ν) δ := fun h => Set.disjoint_left.mp safe h
    simp only [mem_union,mem_sdiff]
    tauto
  refine ⟨G,G',B',hb',hface,hf.trans (congrArg range (funext hout')),cutim,hB,him,?_,
    hi ▸ subset_union_left,cutim ▸ sdiff_subset,ν',v,hcurv,hbound,hnorm,fun n => marked _ (mem_range_self n)⟩
  rw [him,cutim,hB]
  ext x
  simp only [Set.mem_sdiff]
  tauto

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_occupied_cut_body do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"

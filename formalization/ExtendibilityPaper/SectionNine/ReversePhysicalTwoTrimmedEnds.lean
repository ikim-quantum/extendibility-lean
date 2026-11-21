import ExtendibilityPaper.SectionNine.ReversePhysicalTrimWorking
import ExtendibilityPaper.SectionNine.ReversePhysicalTrimSiteFree
import ExtendibilityPaper.SectionNine.ReversePhysicalSignedCut

/-! The two cuts of Proposition 9.12 can use one site-free depth near
one quarter of the macroscopic scale. Their entire signed Section 8
strips then have explicit representatives in the old bridge. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false
open Set Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry WorkingCollar TameParameterSpace TameStateFamily ImmersedConstraints SectionEight ExtensionSide ExtensionPair
variable {d : ℕ} [NeZero d] {M N A : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 [TopologicalSpace A] [CompactSpace A]
 {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R a : ℝ}
 (u : f.InnerNormalCollar normal R) (hc : f.CurvatureBound normal R)
 (H : AmbientSpinSystem (Ambient d)) (hR : 0<R) (ha : 0<a) (haw : a<R/8)
local notation "oldP" => pointOfCollar u hc hR
local notation "old" => workingSource H (oldP) a ha.le (show a<R by linarith)
local notation "W" => (R/8)
local notation "O" => original f.boundary a

/-- The raw objects of one trimmed presentation and the exact action
of its inclusion on the original body and the whole signed gluing band. -/
structure TrimmedBridgeEnd (j : A ↪ N) (δ : ℝ) where
  g : ImmersedRegion d M N
  ν : g.UnitNormal
  v : g.InnerNormalCollar ν W
  cv : g.CurvatureBound ν W
  e : SourceEmbedding (workingSource H (pointOfCollar v cv (by positivity)) a ha.le haw) (old)
  F : M→M
  embedded : IsClosedEmbedding e.map
  material_embedded : IsClosedEmbedding F
  material_range : range F=selectedDeepOriginal u (range j)ᶜ δ
  original : ∀ x, e.map (WorkingCollar.original g.boundary a x)=O (F x)
  track : ∀ p : Slab A a, e.map (rightCutPoint v j p)=O (u.chart (j p.1,inwardHalf (δ+p.2.val)))
  witness : ∀ r, 0<r → MapsTo e.map (witnessRegion g.boundary a r) (witnessRegion f.boundary a r)
  buffer : ∀ U, (oldP).HasDataBuffer U a → (pointOfCollar v cv (by positivity)).HasDataBuffer U a
  material : ∀ x, g.map x=f.map (F x)
  normal_eq : ∀n, ν.map n=normal.map n
  marked : ∀z, g.boundaryMap (j z)=f.boundaryMap (j z)-δ • normal.map (j z)
  site_free : ∀z i, g.boundaryMap (j z)≠H.position i
  collar_eq : ∀ p, v.chart p=u.chart p
  fixes : ∀y,y∉u.chart '' {p | p.1∈range j ∧ ImmersedRegion.collarParameter p≤R/2} → F y=y

/-- Any requested accuracy about the nominal quarter-depth can be achieved
at both cuts simultaneously, while keeping the common tameness scale R/8. -/
theorem exists_two_trimmed_ends (j : Bool→(A↪N)) (hj : ∀i,IsOpenEmbedding (j i))
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ∈Ioo (3*R/16) (5*R/16), |δ-R/4|<ε ∧
      ∀i, Nonempty (TrimmedBridgeEnd u hc H hR ha haw (j i) δ) := by
  let r := min ε (R/16)
  have hr : 0<r := lt_min hε (by positivity)
  have hrR : r≤R/16 := min_le_right .. 
  have hrε : r≤ε := min_le_left ..
  obtain ⟨δ,hd,free⟩ := exists_site_free_trim_depth u H
    (l:=R/4-r) (hi:=R/4+r) (by linarith) (by linarith) (by linarith)
  have hδ : δ∈Ioo (3*R/16) (5*R/16) := ⟨by linarith [hd.1],by linarith [hd.2]⟩
  refine ⟨δ,hδ,(abs_lt.mpr ⟨by linarith [hd.1],by linarith [hd.2]⟩),?_⟩
  intro i
  let Z := range (j i)
  have hZ : IsClopen Z := ⟨(isCompact_range (hj i).continuous).isClosed,(hj i).isOpen_range⟩
  obtain ⟨g,ν,v,cv,e,F,emb,embF,im,eo,ez,_,ew,buf,gF,nν,gz,_,cc,fix,shift⟩ :=
    exists_trimmed_working_parent u hc Z hZ (b:=R/2) (δ:=δ) (w:=R/8) (by linarith [hδ.1])
      (by positivity) (by linarith [hδ.2]) (by linarith) ha.le (by linarith [hδ.1]) haw H
  refine ⟨⟨g,ν,v,cv,e,F,emb,embF,im,eo,?_,ew,buf,gF,nν,fun z => gz _ (mem_range_self z),
    fun z k => (gz _ (mem_range_self z)).symm ▸ free (j i z) k,cc,fix⟩⟩
  intro p
  unfold rightCutPoint
  split
  · rename_i ht
    rw [eo,cc,shift (j i p.1,inwardHalf p.2.val) (mem_range_self _)]
    · change O (u.chart (j i p.1,inwardHalf (max 0 p.2.val+δ)))=_
      rw [max_eq_right ht,add_comm]
    · change max 0 p.2.val≤R/8
      rw [max_eq_right ht]
      exact p.2.property.2.trans haw.le
  · rename_i ht
    let s : Icc (-a) 0 := ⟨p.2.val,p.2.property.1,le_of_not_ge ht⟩
    change e.map (outer g.boundary a (j i p.1,s))=_
    exact ez _ (mem_range_self _)

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_two_trimmed_ends do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"

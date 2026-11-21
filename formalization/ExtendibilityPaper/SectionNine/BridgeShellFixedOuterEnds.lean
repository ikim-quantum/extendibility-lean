import ExtendibilityPaper.SectionNine.BridgeShellPairedDeformation
import ExtendibilityPaper.SectionNine.BridgeFrameOuterTube
import ExtendibilityPaper.SectionNine.BridgeSpineOuterMarks
import ExtendibilityPaper.SectionNine.BridgeFrameWholeSourceNarrow
import ExtendibilityPaper.SectionNine.BridgeGeometricHalfCollar

/-! # Straightening both rims with the marked outer balls fixed

The protection of the outer boundaries follows from nesting of the inner
fillings and disjointness of the material annuli. One pair of shorter
annuli, with the original angular labels and original outer fillings,
serves at all times. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar BridgeFrame
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)

private theorem shell_injective (e : MarkedAnnularEnd p.f) : InjOn p.f.map e.source := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
  rw [e.physical,e.physical] at eq
  exact congrArg e.mark (e.embedded eq)

private theorem shell_range (e : MarkedAnnularEnd p.f) :
    p.f.map '' e.source=range e.annulus.map := by
  rw [MarkedAnnularEnd.source,←range_comp]
  exact congrArg range (funext e.physical)

/-- The short annuli do not depend on time. All their physical points,
their labels and their entire filled outer balls are preserved. -/
theorem straighten_bridge_rims_fixing_ends (E : Bool → MarkedAnnularEnd p.f)
    (apart : Disjoint (E false).source (E true).source)
    (onBoundary : ∀ i, (E i).outerSource⊆range b.inclusion)
    {η : ℝ} (hη : 0<η) :
    ∃ G : Bool → SmoothDiskEmbedding d,
      (∀ i, range (G i).boundaryMap=range (fun n => (E i).annulus.map (n,0)) ∧
        (G i).image ⊆ interior (E i).outer.image ∧
        range (E i).annulus.map=(E i).outer.image \ interior (G i).image) ∧
    ∃ (ε : ℝ) (_ : 0<ε) (path : unitInterval → Point p.f.boundary ε) (V : Bool → Set N) (ρ : ℝ)
      (short : Bool → MarkedAnnularEnd p.f), Continuous path ∧ (∀ x, (path 0).f.map x=p.f.map x) ∧
      (∀ i, (short i).outer=(E i).outer ∧ ∀ n, (short i).mark (n,1)=(E i).mark (n,1)) ∧
      (∀ t i, ∃ S : MarkedAnnularEnd (path t).f, S.outer=(E i).outer ∧ S.mark=(short i).mark ∧
        ∀ x∈S.source, (path t).f.map x=p.f.map x) ∧
      (∀ i, IsOpen (V i) ∧ shellContacts p (E i).source (G i)⊆V i) ∧ Disjoint (V false) (V true) ∧
      0<ρ ∧ ρ<R ∧ ρ<η ∧ ∀ i n, n∈V i → ∀ u : ℝ, 0≤u → u<ρ →
        let y := (path 1).f.map (p.collar.chart (n,inwardHalf u))
        (y∈(G i).image ↔ u=0) ∧ y∉interior (G i).image ∧ (y∈frontier (G i).image ↔ u=0) := by
  choose G inner nested shell using fun i => RoundShellStraightening.exists_material_hole (E i).annulus
    (E i).embedded (E i).outer (E i).contained (E i).outer_face
  have radius (i) : ∃ s, (G i).IsTameBoundary s := by
    obtain ⟨s,_,ht⟩ := uniform_outer_tube (I:=𝓡∂ 1) (fun _ : unitInterval => G i)
      ((G i).map.contMDiff.comp contMDiff_snd)
    exact ⟨s,ht 0⟩
  choose s tame using radius
  refine ⟨G,fun i => ⟨inner i,nested i,shell i⟩,?_⟩
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  let D i := shellContacts p (E i).source (G i)
  let J (i : Bool) := b.inclusion ⁻¹' (E i).outerSource
  have clD (i) : IsClosed (D i) := ((E i).compact_source.isClosed.preimage b.inclusion.contMDiff.continuous).inter
    (isClosed_frontier.preimage (p.f.map.contMDiff.continuous.comp b.inclusion.contMDiff.continuous))
  have clJ (i) : IsClosed (J i) := by
    have h : Continuous (fun n : RoundBall.Boundary d => (E i).mark (n,1)) :=
      (E i).mark.continuous.comp (continuous_id.prodMk continuous_const)
    exact (isCompact_range h).isClosed.preimage b.inclusion.contMDiff.continuous
  have same (i) : Disjoint (D i) (J i) := by
    apply Set.disjoint_left.mpr
    rintro n hn ⟨v,hv⟩
    have outer : p.f.map (b.inclusion n)∈frontier (E i).outer.image := by
      rw [←(E i).outer.boundaryMap_range_eq_frontier,(E i).outer_face,←hv,(E i).physical]
      exact mem_range_self v
    exact outer.2 (nested i ((G i).isClosed_image.frontier_subset hn.2))
  have occ (i) {n} (hn : n∈J i) : b.inclusion n∈(E i).source := by
    obtain ⟨v,hv⟩ := hn
    exact ⟨(v,1),hv⟩
  have cross₁ : Disjoint (D false) (J true) := Set.disjoint_left.mpr
    (fun _ h k => Set.disjoint_left.mp apart h.1 (occ true k))
  have cross₂ : Disjoint (D true) (J false) := Set.disjoint_left.mpr
    (fun _ h k => Set.disjoint_left.mp apart (occ false k) h.1)
  have disj : Disjoint (D false∪D true) (J false∪J true) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨same false,cross₁⟩,
      disjoint_union_right.mpr ⟨cross₂,same true⟩⟩
  obtain ⟨O,L,openO,openL,Dsub,Jsub,sep⟩ := normal_separation ((clD false).union (clD true))
    ((clJ false).union (clJ true)) disj
  have allowed (i) : D i ⊆ O := by cases i <;> first | exact subset_union_left.trans Dsub | exact subset_union_right.trans Dsub
  obtain ⟨ε,hε,path,V,ρ,cont,neigh,apartV,pos,below,band,start,_,fix,finish⟩ :=
    standard_bridge_two_shell_deformation p (fun i => (E i).source) (fun i => (E i).compact_source)
      (fun i => shell_injective p (E i)) apart (fun i => (E i).outer.image) G nested
      (fun i => (shell_range p (E i)).trans (shell i)) tame openO allowed hη
  let B := GeometricCollar.materialBand p L R
  have openB : IsOpen B := GeometricCollar.isOpen_materialBand p openL le_rfl
  have protect (t) (x) (hx : x∈B) : (path t).f.map x=p.f.map x := by
    obtain ⟨q,⟨inside,depth⟩,rfl⟩ := hx
    exact fix t q (by rw [p.collar.source_eq]; exact depth)
      (Or.inl (fun h => Set.disjoint_left.mp sep h inside))
  have face (i) (v : RoundBall.Boundary d) : (E i).mark (v,1)∈B := by
    obtain ⟨n,hn⟩ := onBoundary i (mem_range_self v)
    have hit : n∈J i := ⟨v,hn.symm⟩
    have inL : n∈L := Jsub (by cases i <;> first | exact Or.inl hit | exact Or.inr hit)
    have h := GeometricCollar.mem_materialBand (p:=p) inL (le_refl (0:ℝ)) p.positive
    simpa only [inwardHalf_eq_zero (le_refl 0),p.collar.boundary_eq,p.boundary_eq,hn] using h
  choose short ball mark within using fun i => shorten_inside_neighborhood (E i) openB (face i)
  refine ⟨ε,hε,path,V,ρ,short,cont,start,fun i => ⟨ball i,mark i⟩,?_,
    fun i => ⟨(neigh i).1,(neigh i).2.1⟩,apartV,pos,below,band,finish⟩
  intro t i
  let S : MarkedAnnularEnd (path t).f := {
    short i with physical := fun z => (protect t _ (within i (mem_range_self z))).trans ((short i).physical z) }
  exact ⟨S,ball i,rfl,fun x hx => protect t x (within i hx)⟩
end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.straighten_bridge_rims_fixing_ends

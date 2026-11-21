import ExtendibilityPaper.SectionNine.ReversePhysicalChartedProposition
import ExtendibilityPaper.SectionNine.BridgeBuriedVacuum
import ExtendibilityPaper.SectionNine.ReverseBuriedChannelProposition

/-! Proposition 9.12 on physical arms with an unmarked presentation of the bridge. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar TameParameterSpace TameStateFamily SectionEight
open ImmersedConstraints TameRelative MicroRecipe FiniteSystem FiniteLocalAxioms LocalPurifiabilityEntropy Matrix ImmersedStateRecovery
open BridgeFrame BridgeSpine GeometricCollar
universe u
variable {n₀ : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n₀+2)) M]
 [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((n₀+2)-1)) N] [IsManifold (𝓡∂ (n₀+2)) ∞ M]
 [IsManifold (𝓡 ((n₀+2)-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion (n₀+2) M N} {ν : f.UnitNormal} {R r : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2)))
 (hR : 0<R) (hr : 0<r) (hs : r≤(MainScales.constants (n₀+2)).macroscopic*(R/8))
private abbrev UnmarkedAnn (k : ℕ) [NeZero k] := ImmersedRegion k (RoundAnnulus.Source k) (RoundAnnulus.Boundary k)

variable
    (K : SmoothDiskEmbedding (n₀+2)) (A : UnmarkedAnn (n₀+2))
    (haB : A.boundary=RoundAnnulus.boundary (n₀+2)) (injA : Injective A.map) (tameA : A.IsTame R)
    (insideFace : range K.boundaryMap=range (fun n : RoundBall.Boundary (n₀+2) => A.map (n,0)))
    (adjacent : Disjoint (interior K.image) (range A.map))
    (B : Bool→UnmarkedAnn (n₀+2)) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary (n₀+2))
    (bi : ∀i,Injective (B i).map) (tb : ∀i,(B i).IsTame R)
    (embedded : ∀i,MovingOuterCollar (B i) R (2*r))
    (m n : Bool→C(RoundAnnulus.Source (n₀+2),M)) (pa : ∀i x,f.map (m i x)=A.map x)
    (pb : ∀i x,f.map (n i x)=(B i).map x)
    (rim : ∀i,range (fun z : RoundBall.Boundary (n₀+2) => m i (z,1))=
      range (fun z : RoundBall.Boundary (n₀+2) => n i (z,1)))
    (b c e : Set M) (core : f.map '' (b∪c∪e)⊆K.image)
    (left : range (n false)=range (m false)∪(b∪c)) (right : range (n true)=range (m true)∪(c∪e))
    (separate : b∩e⊆c)
    (glueL : range (m false)∩(b∪c∪e)⊆range (fun z : RoundBall.Boundary (n₀+2) => m false (z,0))∩b)
    (glueR : range (m true)∩(b∪c∪e)⊆range (fun z : RoundBall.Boundary (n₀+2) => m true (z,0))∩e)
    (p : FiniteLocalAxioms.Configuration H.Site) (disksites : ∀i,i∈p.support ↔ H.position i∈K.image)
    (bsite : ∀i∈p.B,H.position i∈f.map '' b) (csite : ∀i,i∈p.C ↔ H.position i∈f.map '' c)
    (dsite : ∀i∈p.D,H.position i∈f.map '' e)
    (sep : Disjoint (range (m false)) (range (m true)))
    {micro : ℝ} (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants (n₀+2)).microscopic*r) 
    (F : SmoothDiskEmbedding (n₀+2)) (ft : F.IsTameBoundary R)
    (inside : range A.map⊆F.image) (outer : range F.boundaryMap=range (fun z => A.map (z,1)))
    (tubeClosed : IsClosed (b∪c∪e))
    (cover : ∀x, x∈range (m false) ∨ x∈range (m true) ∨ x∈b∪c∪e)

include u hc hR hr hs haB injA tameA insideFace adjacent hb bi tb embedded pa pb rim core
  left right separate glueL glueR disksites bsite csite dsite sep hμ hmicro inside outer tubeClosed cover in
/-- Reverse extendibility from the physical vacuum on the two interior gluing
slabs. The common filling has an inward collar at the original radius. Each
readout arm has its own exterior collar of width `2*r`. -/
theorem reverse_extendible_of_inward_arm_geometry
    (tame : F.toImmersedRegion.IsTame R)
    (material : PuncturedPresentation (n₀+2) M N)
    (σ : GlobalState H.siteBasis) (extendible : MicroExtendible H σ micro r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (σ.state p.support)) := by
  let P := pointOfCollar u hc hR
  let E (i : Bool) : MarkedAnnularEnd P.f := ⟨A,injA,m i,pa i,F,inside,outer⟩
  have disjointEnds (i : Bool) : Disjoint (E i).source (E (!i)).source := by
    cases i
    · exact sep
    · exact sep.symm
  have decomp (i : Bool) (x : M) : x∈(E i).source ∨ x∈(E (!i)).source ∨ x∈b∪c∪e := by
    cases i
    · exact cover x
    · rcases cover x with a|a|a
      · exact Or.inr (Or.inl a)
      · exact Or.inl a
      · exact Or.inr (Or.inr a)
  have seam (i : Bool) (x : M) (hx : x∈(E i).source∩(b∪c∪e)) : ∃ z, x=(E i).mark (z,0) := by
    cases i
    · obtain ⟨z,eq⟩ := (glueL hx).1
      exact ⟨z,eq.symm⟩
    · obtain ⟨z,eq⟩ := (glueR hx).1
      exact ⟨z,eq.symm⟩
  have near i := outer_face_in_source_interior (E i) (E (!i)) tubeClosed (disjointEnds i) (decomp i) (seam i)
  have onBoundary (i : Bool) := (E i).outerSource_on_boundary (near i)
  have clopen (i : Bool) : IsClopen (f.boundary.inclusion ⁻¹' (E i).outerSource) := by
    obtain ⟨j,emb,label,_⟩ := (E i).exposed_boundary_label P (near i)
    have eq : f.boundary.inclusion ⁻¹' (E i).outerSource = range j := by
      ext x
      constructor
      · rintro ⟨z,hz⟩
        exact ⟨z,f.boundary.embedding.injective ((label z).trans hz)⟩
      · rintro ⟨z,rfl⟩
        exact ⟨z,(label z).symm⟩
    rw [eq]
    exact ⟨(isCompact_range emb.continuous).isClosed,emb.isOpen_range⟩
  let marks i := f.boundary.inclusion ⁻¹' (E i).outerSource
  let band i := buriedBand P (marks i) (R/32) (7*R/16)
  apply reverse_extendible_of_global_cut_shell_vacuum u hc H hR hr hs K A haB injA tameA insideFace adjacent
    B hb bi tb embedded m n pa pb onBoundary (fun i _ hit => (clopen i).connectedComponent_subset hit)
    rim b c e core left right separate glueL glueR p disksites bsite csite dsite sep hμ hmicro σ extendible band
  · intro i
    apply ContainsCollarDepths.cut_window hR hr hs
    apply containsCollarDepths_of_point u hc hR (by positivity) (by linarith)
    intro n hn t ht
    exact mem_buriedBand hn (by linarith only [hR,ht.1]) (by linarith only [hR,ht.1]) ht.2.le
  · obtain ⟨g,_,window⟩ := Point.exists_uniform_dataGuard (fun _ : Unit => P)
      continuous_const (by positivity : 0≤8*r)
    refine ⟨g,fun z hz => ?_⟩
    have buf : P.HasDataBuffer (closedBall 0 z) (8*r) :=
      (window ()).mono (closedBall_subset_closedBall hz)
    exact buried_unmarked_pair_witness P material E sep near (fun _ => tame)
      hr hμ hs H σ extendible hmicro step D dim isBounded_closedBall buf

include u hc hR hr hs haB injA tameA insideFace adjacent hb bi tb embedded pa pb rim core
  left right separate glueL glueR disksites bsite csite dsite sep hμ hmicro ft inside outer tubeClosed cover in
/-- From an unmarked smooth presentation of the material and the two
physical readout annuli, the original BCDE marginal is reverse extendible. -/
theorem reverse_extendible_of_unmarked_arm_geometry
    (material : PuncturedPresentation (n₀+2) M N)
    (σ : GlobalState H.siteBasis) (extendible : MicroExtendible H σ micro r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (σ.state p.support)) := by
  have tame : F.toImmersedRegion.IsTame R := by
    obtain ⟨hpos,normal,curv,inj⟩ := ft
    exact F.isTame_of_normalTube normal hpos curv inj
  exact reverse_extendible_of_inward_arm_geometry u hc H hR hr hs K A haB injA tameA insideFace
    adjacent B hb bi tb embedded m n pa pb rim b c e core left right separate glueL glueR p disksites
    bsite csite dsite sep hμ hmicro F inside outer tubeClosed cover tame material
    σ extendible step D dim

end ExtendibilityPaper.SectionNine.ReversePhysical
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_inward_arm_geometry
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_unmarked_arm_geometry

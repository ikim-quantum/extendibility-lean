import ExtendibilityPaper.SectionNine.ReversePhysicalGlobalProposition
import ExtendibilityPaper.SectionNine.BridgeChartedPhysicalNonemptiness
import ExtendibilityPaper.SectionNine.BridgeMarkedOuterFaces

/-! # Proposition 9.12 on a marked physical bridge with a chart of its material source -/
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
private abbrev Ann (k : ℕ) [NeZero k] := ImmersedRegion k (RoundAnnulus.Source k) (RoundAnnulus.Boundary k)

include u hc hR hr hs in
/-- The quantum conclusion of Proposition 9.12 for its two material arms.
The chart locates the two outer spheres in an auxiliary copy of the
two-holed ball. Both physical annuli map to the same shell. -/
theorem reverse_extendible_of_charted_arm_geometry
    (K : SmoothDiskEmbedding (n₀+2)) (A : Ann (n₀+2))
    (haB : A.boundary=RoundAnnulus.boundary (n₀+2)) (injA : Injective A.map) (tameA : A.IsTame R)
    (insideFace : range K.boundaryMap=range (fun n : RoundBall.Boundary (n₀+2) => A.map (n,0)))
    (adjacent : Disjoint (interior K.image) (range A.map))
    (B : Bool→Ann (n₀+2)) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary (n₀+2))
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
    (k : ImmersedRegion (n₀+2) M N) (ik : Injective k.map)
    (l h : Geometry.Ambient (n₀+2)) (hl : ‖l‖≤1) (hh : ‖h‖≤1) (apart : 2≤dist l h)
    {s : ℝ} (pos : 0<s) (small : s<1/2) (model : range k.map=roundSource l h s)
    (holes : ∀ i, range (fun z : RoundBall.Boundary (n₀+2) => m i (z,1))=
      k.map ⁻¹' closedBall (if i then h else l) s)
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
  obtain ⟨L,labels⟩ := labels_of_marked_annuli k P l h s E tubeClosed disjointEnds decomp seam holes
  have onBoundary i := (E i).outerSource_on_boundary
    (outer_face_in_source_interior (E i) (E (!i)) tubeClosed (disjointEnds i) (decomp i) (seam i))
  have clopen (i : Bool) : IsClopen (f.boundary.inclusion ⁻¹' (E i).outerSource) := by
    rw [←labels]
    exact ⟨(isCompact_range (L.continuous i)).isClosed,L.open_range i⟩
  have state := charted_bridge_physical_nonempty P l h hl hh apart pos small k ik model (fun _ => F)
    (fun _ => ft) L (le_refl 0) (fun x _ y _ => dist_nonneg (x:=x) (y:=y)) hr hμ hs H σ
    extendible hmicro step D dim
  have marks : (fun i => range (L.label i))=(fun i => f.boundary.inclusion ⁻¹' (E i).outerSource) :=
    funext labels
  apply reverse_extendible_of_global_half_collars u hc H hR hr hs K A haB injA tameA insideFace adjacent
    B hb bi tb embedded m n pa pb onBoundary (fun i _ hit => (clopen i).connectedComponent_subset hit)
    rim b c e core left right separate glueL glueR p disksites bsite csite dsite sep hμ hmicro σ extendible
  have result := state.1
  rw [marks] at result
  exact result
end ExtendibilityPaper.SectionNine.ReversePhysical
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_charted_arm_geometry

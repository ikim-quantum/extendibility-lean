import ExtendibilityPaper.SectionNine.ReversePhysicalProposition
import ExtendibilityPaper.SectionNine.ReversePhysicalGlobalSector

/-! The global-state form of Proposition 9.12 uses the original separate
bridge sector and the actual BCDE marginal of the ambient state. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar SmoothHoledBall TameParameterSpace TameStateFamily SectionEight
open ImmersedConstraints TameRelative MicroRecipe FiniteSystem FiniteLocalAxioms LocalPurifiabilityEntropy Matrix ImmersedStateRecovery
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R r : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (H : AmbientSpinSystem (Ambient d))
 (hR : 0<R) (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*(R/8))
local notation "Q" => (R/8)
local notation "a" => (8*r)
local notation "ha" => (show 0<a by positivity)
local notation "haQ" => (MainScales.constants_working_width_lt hr hs)
local notation "o" => workingSource H (pointOfCollar u hc hR) a (ha).le (show a<R by linarith only [haQ,hR])
local notation "ι" => WorkingCollar.original f.boundary a
local notation "W" => witnessRegion f.boundary a (2*r)
private abbrev Ann (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)


theorem reverse_extendible_of_global_bridge_sector
    (K : SmoothDiskEmbedding d) (A : Ann d)
    (haB : A.boundary=RoundAnnulus.boundary d) (injA : Injective A.map) (tameA : A.IsTame R)
    (insideFace : range K.boundaryMap=range (fun n : RoundBall.Boundary d => A.map (n,0)))
    (adjacent : Disjoint (interior K.image) (range A.map))
    (B : Bool→Ann d) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary d)
    (bi : ∀i,Injective (B i).map) (tb : ∀i,(B i).IsTame R)
    (embedded : ∀i,MovingOuterCollar (B i) R (2*r))
    (m n : Bool→C(RoundAnnulus.Source d,M)) (pa : ∀i x,f.map (m i x)=A.map x)
    (pb : ∀i x,f.map (n i x)=(B i).map x)
    (face : ∀i,range (fun z : RoundBall.Boundary d => m i (z,1))⊆range f.boundary.inclusion)
    (whole : ∀i z,f.boundary.inclusion z∈range (fun w : RoundBall.Boundary d => m i (w,1)) →
      ∀x∈connectedComponent z,f.boundary.inclusion x∈range (fun w : RoundBall.Boundary d => m i (w,1)))
    (rim : ∀i,range (fun z : RoundBall.Boundary d => m i (z,1))=
      range (fun z : RoundBall.Boundary d => n i (z,1)))
    (b c e : Set M) (core : f.map '' (b∪c∪e)⊆K.image)
    (left : range (n false)=range (m false)∪(b∪c)) (right : range (n true)=range (m true)∪(c∪e))
    (separate : b∩e⊆c)
    (glueL : range (m false)∩(b∪c∪e)⊆range (fun z : RoundBall.Boundary d => m false (z,0))∩b)
    (glueR : range (m true)∩(b∪c∪e)⊆range (fun z : RoundBall.Boundary d => m true (z,0))∩e)
    (p : FiniteLocalAxioms.Configuration H.Site) (disksites : ∀i,i∈p.support ↔ H.position i∈K.image)
    (bsite : ∀i∈p.B,H.position i∈f.map '' b) (csite : ∀i,i∈p.C ↔ H.position i∈f.map '' c)
    (dsite : ∀i∈p.D,H.position i∈f.map '' e)
    (sep : Disjoint (range (m false)) (range (m true)))
    {micro : ℝ} (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r) 
    (σ : GlobalState H.siteBasis)
    (localA : ∀ q∈standardScheduledConfigurations d micro r,∀ hq : Bornology.IsBounded q.support,
      (q.ambientConfiguration H hq).GlobalReferenceExtendible H.siteBasis σ)
    (bridge : ∀ (hA : ∀i,ι '' range (m i)⊆visibleRegion f.boundary a)
      (hi : ∀i,InjOn (o).map (ι '' range (m i))),
      let hb (i : Bool) : Bornology.IsBounded ((o).map '' (ι '' range (m i))) :=
        (isCompact_range (o).continuous_map).isBounded.subset (image_subset_range ..)
      let vac (i : Bool) := (FiniteEmbeddedWitness.fromPhysical (o) (hi i) (hb i)).mapState
        (σ.state (H.regionSites ((o).map '' (ι '' range (m i))) (hb i)))
      ∃ rho : (o).RegionState (visibleRegion f.boundary a), rho∈SigmaSeparate (o)
        (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
        (visibleRegion_subset_witnessRegion f.boundary a (by positivity : 0<2*r))
        ((MainScales.constants_reference_le_data hr hs).trans (by linarith only [hR]))
        (hA false) (hA true) (exists_separate_anchor (o)
          (Set.disjoint_image_of_injective (original_injective f.boundary a) sep) (vac false) (vac true)).choose) :
    ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (σ.state p.support)) := by
  obtain ⟨g,_,native⟩ := reverse_extendible_of_bridge_sector u hc H hR hr hs K A haB injA tameA insideFace adjacent
    B hb bi tb embedded m n pa pb face whole rim b c e core left right separate glueL glueR p disksites bsite csite dsite sep
    hμ hmicro
  let U := closedBall (0 : Ambient d) g
  have hU : Bornology.IsBounded U := isBounded_closedBall
  let state := σ.state (H.regionSites U hU)
  have now := native hU state Subset.rfl (finiteLocal_of_global σ hU _ localA)
  obtain ⟨hp,hp'⟩ := now (by
    intro hA hi hu
    obtain ⟨rho,hρ⟩ := bridge hA hi
    refine ⟨rho,?_⟩
    simp only [state,global_to_source (o) σ hU]
    exact global_separate_subset_finite (o) σ hU _ _ _ _ _ hρ)
  have refEq : p.reference H.siteBasis hp state = σ.state p.support := σ.consistent hp
  exact (congrArg (fun st => ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState st))
    refEq).mp hp'

/-- Proposition 9.12 on the two geometric half-collars of the original bridge. -/
theorem reverse_extendible_of_global_half_collars
    (K : SmoothDiskEmbedding d) (A : Ann d)
    (haB : A.boundary=RoundAnnulus.boundary d) (injA : Injective A.map) (tameA : A.IsTame R)
    (insideFace : range K.boundaryMap=range (fun n : RoundBall.Boundary d => A.map (n,0)))
    (adjacent : Disjoint (interior K.image) (range A.map))
    (B : Bool→Ann d) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary d)
    (bi : ∀i,Injective (B i).map) (tb : ∀i,(B i).IsTame R)
    (embedded : ∀i,MovingOuterCollar (B i) R (2*r))
    (m n : Bool→C(RoundAnnulus.Source d,M)) (pa : ∀i x,f.map (m i x)=A.map x)
    (pb : ∀i x,f.map (n i x)=(B i).map x)
    (face : ∀i,range (fun z : RoundBall.Boundary d => m i (z,1))⊆range f.boundary.inclusion)
    (whole : ∀i z,f.boundary.inclusion z∈range (fun w : RoundBall.Boundary d => m i (w,1)) →
      ∀x∈connectedComponent z,f.boundary.inclusion x∈range (fun w : RoundBall.Boundary d => m i (w,1)))
    (rim : ∀i,range (fun z : RoundBall.Boundary d => m i (z,1))=
      range (fun z : RoundBall.Boundary d => n i (z,1)))
    (b c e : Set M) (core : f.map '' (b∪c∪e)⊆K.image)
    (left : range (n false)=range (m false)∪(b∪c)) (right : range (n true)=range (m true)∪(c∪e))
    (separate : b∩e⊆c)
    (glueL : range (m false)∩(b∪c∪e)⊆range (fun z : RoundBall.Boundary d => m false (z,0))∩b)
    (glueR : range (m true)∩(b∪c∪e)⊆range (fun z : RoundBall.Boundary d => m true (z,0))∩e)
    (p : FiniteLocalAxioms.Configuration H.Site) (disksites : ∀i,i∈p.support ↔ H.position i∈K.image)
    (bsite : ∀i∈p.B,H.position i∈f.map '' b) (csite : ∀i,i∈p.C ↔ H.position i∈f.map '' c)
    (dsite : ∀i∈p.D,H.position i∈f.map '' e)
    (sep : Disjoint (range (m false)) (range (m true)))
    {micro : ℝ} (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r) 
    (σ : GlobalState H.siteBasis)
    (localA : ∀ q∈standardScheduledConfigurations d micro r,∀ hq : Bornology.IsBounded q.support,
      (q.ambientConfiguration H hq).GlobalReferenceExtendible H.siteBasis σ)
    (bridge : GeometricCollar.GlobalSeparateSectorNonempty (H:=H) σ (pointOfCollar u hc hR)
      (ha).le (show a<R by linarith only [haQ,hR]) hr
      ((MainScales.constants_reference_le_data hr hs).trans (by linarith only [hR]))
      (fun i => f.boundary.inclusion ⁻¹' range (fun z : RoundBall.Boundary d => m i (z,1)))) :
    ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (σ.state p.support)) := by
  obtain ⟨g,_,read⟩ := reverse_extendible_of_bridge_sector_or_collar u hc H hR hr hs
    K A haB injA tameA insideFace adjacent B hb bi tb embedded m n pa pb face whole rim b c e core
    left right separate glueL glueR p disksites bsite csite dsite sep hμ hmicro
  let P := pointOfCollar u hc hR
  obtain ⟨t,_,window⟩ := Point.exists_uniform_dataGuard (fun _ : Unit => P)
    continuous_const (show 0≤a by positivity)
  let U := closedBall (0 : Ambient d) (max g t)
  have hU : Bornology.IsBounded U := isBounded_closedBall
  have buf : P.HasDataBuffer U a := (window ()).mono (closedBall_subset_closedBall (le_max_right g t))
  have localState := (GeometricCollar.separateSectorNonempty_window_iff_global σ P _ _ hr _ _ hU buf).mpr bridge
  obtain ⟨sub,rev⟩ := read hU (σ.state (H.regionSites U hU))
    (closedBall_subset_closedBall (le_max_left g t)) (finiteLocal_of_global σ hU _ localA) (Or.inr localState)
  have eq : p.reference H.siteBasis sub (σ.state (H.regionSites U hU))=σ.state p.support := σ.consistent sub
  exact (congrArg (fun st => ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState st)) eq).mp rev

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_global_bridge_sector do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"

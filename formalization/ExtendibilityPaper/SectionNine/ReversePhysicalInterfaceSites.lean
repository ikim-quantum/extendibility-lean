import ExtendibilityPaper.SectionNine.ReversePhysicalGlobalProposition

/-! The two B,D material closures may meet in empty space.  Adding their
intersection to the common set preserves both arms and their spin labels. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Set
variable {X E I : Type*} [DecidableEq I]
theorem exists_central_material (p : FiniteLocalAxioms.Configuration I) (pos : I→E) (f : X→E) (B C D : Set X)
    (common : ∀i,i∈p.C ↔ pos i∈f '' C)
    (left : ∀i,pos i∈f '' B → i∈p.B∪p.C) (right : ∀i,pos i∈f '' D → i∈p.C∪p.D) :
    ∃ S : Set X, B∩D⊆S ∧ B∪S=B∪C ∧ S∪D=C∪D ∧ B∪S∪D=B∪C∪D ∧
      ∀i,i∈p.C ↔ pos i∈f '' S := by
  let S := C∪(B∩D)
  have l : B∪S=B∪C := by ext; simp only [S,mem_union,mem_inter_iff]; tauto
  have r : S∪D=C∪D := by ext; simp only [S,mem_union,mem_inter_iff]; tauto
  refine ⟨S,subset_union_right,l,r,congrArg (·∪D) l,?_⟩
  intro i
  rw [show f '' S=f '' C∪f '' (B∩D) from image_union f C (B∩D)]
  refine ⟨fun h => Or.inl ((common i).mp h),?_⟩
  rintro (c|h)
  · exact (common i).mpr c
  · obtain ⟨x,hx,he⟩ := h
    rcases Finset.mem_union.mp (left i ⟨x,hx.1,he⟩) with b|c
    · exact (Finset.mem_union.mp (right i ⟨x,hx.2,he⟩)).resolve_right (Finset.disjoint_left.mp p.disjoint_BD b)
    · exact c
end ExtendibilityPaper.SectionNine.ReversePhysical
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


theorem reverse_extendible_of_material_site_labels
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
    (glueL : range (m false)∩(b∪c∪e)⊆range (fun z : RoundBall.Boundary d => m false (z,0))∩b)
    (glueR : range (m true)∩(b∪c∪e)⊆range (fun z : RoundBall.Boundary d => m true (z,0))∩e)
    (p : FiniteLocalAxioms.Configuration H.Site) (disksites : ∀i,i∈p.support ↔ H.position i∈K.image)
    (bsite : ∀i∈p.B,H.position i∈f.map '' b) (csite : ∀i,i∈p.C ↔ H.position i∈f.map '' c)
    (dsite : ∀i∈p.D,H.position i∈f.map '' e)
    (leftLabels : ∀i,H.position i∈f.map '' b → i∈p.B∪p.C)
    (rightLabels : ∀i,H.position i∈f.map '' e → i∈p.C∪p.D)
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
  obtain ⟨middle,overlap,hl,hr',ha',shared⟩ := exists_central_material p H.position f.map b c e csite leftLabels rightLabels
  exact reverse_extendible_of_global_bridge_sector u hc H hR hr hs K A haB injA tameA insideFace adjacent B hb bi tb
    embedded m n pa pb face whole rim b middle e (ha'.symm ▸ core) (hl.symm ▸ left) (hr'.symm ▸ right)
    overlap (ha'.symm ▸ glueL) (ha'.symm ▸ glueR) p disksites bsite shared dsite sep hμ hmicro σ localA bridge

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_material_site_labels do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"

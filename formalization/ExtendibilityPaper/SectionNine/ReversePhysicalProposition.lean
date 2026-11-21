import ExtendibilityPaper.SectionNine.ReversePhysicalActualPair
import ExtendibilityPaper.SectionNine.ReversePhysicalCollarPair
import ExtendibilityPaper.SectionNine.ReversePhysicalActualEnclosure
import ExtendibilityPaper.SectionNine.ReversePhysicalFiniteRadius
import ExtendibilityPaper.SectionNine.ReversePhysicalBoundaryComponents
import ExtendibilityPaper.SectionNine.ReversePhysicalMaterialIncidence

/-! Proposition 9.12 on a finite physical domain. An original-radius
separate bridge state and local extendibility suffice on a guard chosen
from the marked material and its two embedded readout collars. -/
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


theorem reverse_extendible_of_bridge_sector_or_collar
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
    {micro : ℝ} (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r) :
    ∃ b>0, ∀ {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU),
      closedBall 0 b⊆U → FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r) →
      ((∀ (hA : ∀i,ι '' range (m i)⊆visibleRegion f.boundary a)
        (hi : ∀i,InjOn (o).map (ι '' range (m i))) (hu : ∀i,(o).map '' (ι '' range (m i))⊆U),
        ∃ rhoOld : (o).RegionState (visibleRegion f.boundary a), rhoOld∈SigmaSeparate (o)
          (BallDataOn.ofFiniteState (R:=R) hU σ) (visibleRegion_subset_witnessRegion f.boundary a (by positivity : 0<2*r))
          ((MainScales.constants_reference_le_data hr hs).trans (by linarith only [hR]))
          (hA false) (hA true) (exists_separate_anchor (o) (Set.disjoint_image_of_injective (original_injective f.boundary a) sep)
            ((FiniteEmbeddedWitness.toSource (o) (hi false) hU (hu false)).mapState σ)
            ((FiniteEmbeddedWitness.toSource (o) (hi true) hU (hu true)).mapState σ)).choose) ∨
       GeometricCollar.SeparateSectorNonempty hU σ (pointOfCollar u hc hR) (ha).le
         (show a<R by linarith only [haQ,hR]) hr
         ((MainScales.constants_reference_le_data hr hs).trans (by linarith only [hR]))
         (fun i => f.boundary.inclusion ⁻¹' range (fun z : RoundBall.Boundary d => m i (z,1)))) →
      ∃ hsup : p.support⊆H.regionSites U hU,
        ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (p.reference H.siteBasis hsup σ)) := by
  let v (i : Bool) : C(RoundBall.Boundary d,M) :=
    ⟨fun z => m i (z,1),(m i).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have vi (i) : Injective (v i) := by
    intro x y he
    have e := congrArg f.map he
    change f.map (m i (x,1))=f.map (m i (y,1)) at e
    rw [pa,pa] at e
    exact congrArg Prod.fst (injA e)
  choose j hj ra using fun i => exists_mark_of_boundary_components f.boundary (v i) (vi i) (face i) (whole i)
  let w (i : Bool) : C(RoundBall.Boundary d,M) :=
    ⟨fun z => n i (z,1),(n i).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have wi (i) : Injective (w i) := by
    intro x y he
    have h := congrArg f.map he
    change f.map (n i (x,1))=f.map (n i (y,1)) at h
    rw [pb,pb] at h
    exact congrArg Prod.fst (bi i h)
  have wf (i) : range (w i)⊆range f.boundary.inclusion := (rim i) ▸ face i
  have wc (i z) (hz : f.boundary.inclusion z∈range (w i)) (x) (hx : x∈connectedComponent z) :
      f.boundary.inclusion x∈range (w i) := (rim i) ▸ whole i z ((rim i).symm ▸ hz) x hx
  choose k hk rb using fun i => exists_mark_of_boundary_components f.boundary (w i) (wi i) (wf i) (wc i)
  have marks (i) : range (k i)=range (j i) := by
    apply Set.image_injective.mpr f.boundary.embedding.injective
    rw [←range_comp,←range_comp,show f.boundary.inclusion ∘ k i=w i from funext (rb i),
      show f.boundary.inclusion ∘ j i=v i from funext (ra i)]
    exact (rim i).symm
  obtain ⟨inter,inc,attach,leftCore,rightCore⟩ := material_arm_incidence b c e
    (fun i => range (m i)) (fun i => range (fun z : RoundBall.Boundary d => m i (z,0)))
    (fun i => range (n i)) left right sep separate glueL glueR
  have im (i) : f.map '' range (n i)=range (B i).map := by
    rw [←range_comp]
    exact congrArg range (funext (pb i))
  have aim (i) : f.map '' range (m i)=range A.map := by
    rw [←range_comp]
    exact congrArg range (funext (pa i))
  have inside (i) : range (B i).map⊆K.image∪range A.map := by
    rw [←im]
    cases i
    · rw [left,image_union,aim]
      exact union_subset subset_union_right ((image_mono (subset_union_left : b∪c⊆b∪c∪e)).trans (core.trans subset_union_left))
    · rw [right,image_union,aim]
      apply union_subset subset_union_right
      exact (image_mono (show c∪e⊆b∪c∪e by intro x hx; rcases hx with h|h; exact Or.inl (Or.inr h); exact Or.inr h)).trans
        (core.trans subset_union_left)
  have outer (i) : range (fun z : RoundBall.Boundary d => A.map (z,1))=range (fun z => (B i).map (z,1)) := by
    have same := congrArg (fun t : Set M => f.map '' t) (rim i)
    simpa only [←range_comp,Function.comp_def,pa,pb] using same
  have central (i) : i∈p.C ↔ H.position i∈f.map '' (range (n false)∩range (n true)) := by
    rw [inter]
    exact csite i
  have bcsites (i) (hi : i∈p.B∪p.C) : H.position i∈range (B false).map := by
    rw [←im]
    apply image_mono leftCore
    rw [image_union]
    exact (Finset.mem_union.mp hi).elim (fun h => Or.inl (bsite i h)) (fun h => Or.inr ((csite i).mp h))
  have cdsites (i) (hi : i∈p.C∪p.D) : H.position i∈range (B true).map := by
    rw [←im]
    apply image_mono rightCore
    rw [image_union]
    exact (Finset.mem_union.mp hi).elim (fun h => Or.inl ((csite i).mp h)) (fun h => Or.inr (dsite i h))
  obtain ⟨F,S,hQ,L,g,body,front,far,cover,phys,cap⟩ :=
    exists_enclosed_pair K A B injA insideFace adjacent hb bi tb inside outer embedded ⟨f.map,f.map.contMDiff.continuous⟩
  obtain ⟨oldGuard,hOld,buffer⟩ := Point.exists_uniform_dataGuard (fun _ : Unit => pointOfCollar u hc hR)
    continuous_const (show 0≤a by positivity)
  let b := max oldGuard g
  refine ⟨b,hOld.trans_le (le_max_left ..),?_⟩
  intro U hU σ enough extendible state
  have raw := (closedBall_subset_closedBall (show oldGuard≤b from le_max_left ..)).trans enough
  have guard := (closedBall_subset_closedBall (show g≤b from le_max_right ..)).trans enough
  have old := (buffer ()).mono raw
  rcases state with state|collar
  · apply reverse_from_marked_bridge u hc H hR hr hs F K.image A haB injA tameA body front B hb bi tb
      (fun i => front.trans (outer i)) j k hj hk marks m n pa pb ra rb inc attach S 0 L g far cover phys p disksites
      central bcsites cdsites hU σ guard (cap.trans guard) old hμ hmicro extendible
      (Set.disjoint_image_of_injective (original_injective f.boundary a) sep)
    intro hA hi hu
    obtain ⟨rho,hρ⟩ := state hA hi hu
    exact ⟨rho,separate_on_buffered_radius (o) hU σ hr (MainScales.constants_reference_le_data hr hs)
      (by linarith only [hR]) old _ _ _ _ hρ⟩
  · let ends i := f.boundary.inclusion ⁻¹' range (fun z : RoundBall.Boundary d => m i (z,1))
    have labels (i) : range (j i)=ends i := by
      have material : f.boundary.inclusion '' range (j i)=range (fun z : RoundBall.Boundary d => m i (z,1)) := by
        rw [←range_comp]; exact congrArg range (funext (ra i))
      dsimp only [ends]
      rw [←material,preimage_image_eq _ f.boundary.embedding.injective]
    apply reverse_from_collar_strips u hc H hR hr hs F K.image A haB injA tameA body front B hb bi tb
      (fun i => front.trans (outer i)) j k hj hk marks m n pa pb ra rb inc attach S 0 L g far cover phys p disksites
      central bcsites cdsites hU σ guard (cap.trans guard) old hμ hmicro extendible
      (fun i => GeometricCollar.halfCollar (pointOfCollar u hc hR) (ends i))
    · intro i δ hd
      rw [←labels]
      exact collarStrip_subset_halfCollar u hc hR (j i) (by linarith only [hd.2,haQ,hr])
    · exact half_collar_pair_witness u hc H hR hr hs hU σ old ends collar

theorem reverse_extendible_of_bridge_sector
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
    {micro : ℝ} (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r) :
    ∃ b>0, ∀ {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU),
      closedBall 0 b⊆U → FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r) →
      (∀ (hA : ∀i,ι '' range (m i)⊆visibleRegion f.boundary a)
        (hi : ∀i,InjOn (o).map (ι '' range (m i))) (hu : ∀i,(o).map '' (ι '' range (m i))⊆U),
        ∃ rhoOld : (o).RegionState (visibleRegion f.boundary a), rhoOld∈SigmaSeparate (o)
          (BallDataOn.ofFiniteState (R:=R) hU σ) (visibleRegion_subset_witnessRegion f.boundary a (by positivity : 0<2*r))
          ((MainScales.constants_reference_le_data hr hs).trans (by linarith only [hR]))
          (hA false) (hA true) (exists_separate_anchor (o) (Set.disjoint_image_of_injective (original_injective f.boundary a) sep)
            ((FiniteEmbeddedWitness.toSource (o) (hi false) hU (hu false)).mapState σ)
            ((FiniteEmbeddedWitness.toSource (o) (hi true) hU (hu true)).mapState σ)).choose) →
      ∃ hsup : p.support⊆H.regionSites U hU,
        ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (p.reference H.siteBasis hsup σ)) := by
  obtain ⟨guard,pos,read⟩ := reverse_extendible_of_bridge_sector_or_collar u hc H hR hr hs
    K A haB injA tameA insideFace adjacent B hb bi tb embedded m n pa pb face whole rim b c e core
    left right separate glueL glueR p disksites bsite csite dsite sep hμ hmicro
  exact ⟨guard,pos,fun hU σ buf ext state => read hU σ buf ext (Or.inl state)⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_bridge_sector do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"

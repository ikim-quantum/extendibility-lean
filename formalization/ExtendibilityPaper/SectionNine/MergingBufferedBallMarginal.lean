import ExtendibilityPaper.SectionNine.MergingBufferedRetainedSheet
import ExtendibilityPaper.SectionNine.MergingEmbeddedBallMarginal

/-! The actual spin occurrences on the buffered retained sheet. A physical
readout disk fitting inside this sheet determines the whole BC marginal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open _root_.ExtendibilityPaper.Geometry ImmersedConstraints FiniteEmbeddedWitness
universe u
variable {d : ℕ} [NeZero d] {T S K Wn D : Set (Ambient d)} {r₀ : ℝ}
    (Q : Overlap T S K Wn D r₀) (H : AmbientSpinSystem.{0,u} (Ambient d))

/-- The microscopic source has the same point occurrences as the quotient. -/
def physicalSource : Source H Q.Bridge where
  map := Q.phys
  continuous_map := Q.continuous_phys
  locally_injective x := ⟨(Q.sheet x).dom,(Q.sheet x).isOpen_dom,(Q.sheet x).mem_dom,(Q.sheet x).injOn⟩

/-- A retained subset and its disk are specified in ambient coordinates.
The actual partial trace reads the preferred occurrences of the section. -/
theorem selected_disk_marginal {V : Set (Ambient d)} (f : C(↥V,Q.Bridge)) (right : ∀ x,Q.phys (f x)=x.val)
    {R r micro : ℝ} (F : SmoothDiskEmbedding d) (tame : F.IsTameBoundary R)
    (room : thickening (2*r) F.image ⊆ V) (σ : GlobalState H.siteBasis) (hr : 0<r) (hm : 0 < micro)
    (small : micro≤(MainScales.constants d).microscopic*r) (hs : r≤(MainScales.constants d).macroscopic*R)
    (admit : MicroRecipe.Admission.IsReferenceExtendible (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
      (MicroRecipe.standardScheduledConfigurations d micro r))
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (buffer : ∀ x∈thickening (2*r) F.image, ball x R⊆U)
    (γ : (physicalSource Q H).RegionState univ)
    (consistent : γ∈informationConvexOn (physicalSource Q H)
      (BallDataOn.ofFiniteState hU (σ.state (H.regionSites U hU))) univ univ Subset.rfl r
      (MainScales.constants_reference_le_data hr hs))
    (B : Set (Ambient d)) (retain : B⊆F.image) :
    let J := f '' (Subtype.val ⁻¹' B)
    ∃ (inj : InjOn Q.phys J) (sub : Q.phys '' J⊆U),
      ((physicalSource Q H).restriction (subset_univ J)).mapState γ =
        (toSource (physicalSource Q H) inj hU sub).mapState (σ.state (H.regionSites U hU)) := by
  intro J
  let emb := IsEmbedding.of_comp f.continuous Q.continuous_phys
    ((show Q.phys ∘ f=Subtype.val from funext right) ▸ IsEmbedding.subtypeVal)
  let e := emb.toHomeomorph
  have onRange : (fun z : range f => Q.phys z.val)=Subtype.val ∘ e.symm := by
    funext z
    rw [Function.comp_apply,←right (e.symm z)]
    exact congrArg Q.phys (congrArg Subtype.val (e.apply_symm_apply z)).symm
  have er : IsEmbedding (fun z : range f => Q.phys z.val) := onRange ▸ IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have all : Q.phys '' (range f∩univ)=V := by
    rw [inter_univ,←range_comp,show Q.phys ∘ f=Subtype.val from funext right,Subtype.range_coe]
  have fit : F.image⊆thickening (2*r) F.image := self_subset_thickening (by positivity) _
  refine embedded_ball_marginal (physicalSource Q H) (A:=univ) (B:=univ) (K:=range f) Subset.rfl er F tame
    (all.symm ▸ room) (all.symm ▸ fit.trans room) σ hr hm small hs admit hU buffer γ consistent
    (image_subset_range f _) (subset_univ J) ?_
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  change Q.phys (f z)∈F.image
  rw [right]
  exact retain hz

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.selected_disk_marginal

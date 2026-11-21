import ExtendibilityPaper.SectionNine.MergingReadoutWitnessDisk

/-! The BC readout of Theorem 9.16 on the selected sheet. A tame disk between
BC and a neighborhood of the physical readout region has its entire open
witness neighborhood in the domain of the retained section. Every subset of
the disk then has the reference marginal on its selected occurrences. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall MaterialCollar
open ImmersedConstraints FiniteEmbeddedWitness
universe u
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s b c : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "T" => roundedTubeBody F i ν hs tube b c
local notation "K" => ⋃ j,windowCore F i ν hs tube j b
local notation "Wn" => ⋃ j,faceWindow F i ν hs tube j b
variable {a : ℝ}
local notation "Γ" => F.boundaryMap '' band i
variable (O I : Bool → SmoothDiskEmbedding d)
local notation "S" => ⋃ j,(O j).image \ interior (I j).image

/-- The exterior attachment, its retained section, the witness buffer and
the reference marginal of every subset of the readout disk. The disk is any
tame disk within `e` of the physical readout region of cap height `h` and
band clearance `m`. The host contains the open `ρ`-neighborhood of the
filled sphere. -/
theorem readout_disk_marginal {D₀ : Set (Ambient d)} {r₀ : ℝ} (Q : Overlap T S K Wn D₀ r₀)
    (sheet : HasBufferedRetainedSheet F i ν hs tube (a:=a) O I Q)
    {Y : Set (Ambient d)} (compact : IsCompact Y) (contain : ∀ j,(O j).image⊆Y)
    {ρ e h m R r micro : ℝ} (hY : thickening ρ F.image ⊆ Y)
    (X : SmoothDiskEmbedding d) (tame : X.IsTameBoundary R)
    (outer : X.image ⊆ cthickening e (readoutBody F i h m)) (he : 0 ≤ e) (hh : 0 ≤ h)
    (fit : 2*r+e+h ≤ ρ) (margin : a/2+2*r+e ≤ m)
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (σ : GlobalState H.siteBasis) (hr : 0<r)
    (hm : 0 < micro) (small : micro≤(MainScales.constants d).microscopic*r)
    (hsR : r≤(MainScales.constants d).macroscopic*R)
    (admit : MicroRecipe.Admission.IsReferenceExtendible (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
      (MicroRecipe.standardScheduledConfigurations d micro r))
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U)
    (buffer : ∀ x∈thickening (2*r) X.image, ball x R⊆U) :
    let old := Y \ ⋃ j,interior (O j).image
    let V := Y \ thickening (a/2) Γ
    ∃ Q' : Overlap T (S ∪ old) K Wn D₀ r₀, IsExteriorGluing Q Q' (⋃ j,frontier (O j).image) ∧
    ∃ f : C(↥V,Q'.Bridge), IsEmbedding f ∧ (∀ x,Q'.phys (f x)=x.val) ∧
      (∀ (x : ↥V) (ht : x.val∈T),f x=Q'.tubePoint ⟨x.val,ht⟩) ∧
      (∀ (x : ↥V),x.val∉T → f x∈range Q'.annulusPoint) ∧
      thickening (2*r) X.image ⊆ V ∧
      ∀ (γ : (physicalSource Q' H).RegionState univ),
        γ∈informationConvexOn (physicalSource Q' H)
          (BallDataOn.ofFiniteState hU (σ.state (H.regionSites U hU))) univ univ Subset.rfl r
          (MainScales.constants_reference_le_data hr hsR) →
        ∀ J : Set (Ambient d), J⊆X.image →
          ∃ (inj : InjOn Q'.phys (f '' (Subtype.val ⁻¹' J)))
            (sub : Q'.phys '' (f '' (Subtype.val ⁻¹' J))⊆U),
            ((physicalSource Q' H).restriction (subset_univ (f '' (Subtype.val ⁻¹' J)))).mapState γ =
              (toSource (physicalSource Q' H) inj hU sub).mapState (σ.state (H.regionSites U hU)) := by
  intro old V
  obtain ⟨Q',glued,f,emb,phys,preferred,rest,-⟩ := sheet Y compact contain
  have room : thickening (2*r) X.image ⊆ V := readout_room F i he hh outer hY fit margin
  refine ⟨Q',glued,f,emb,phys,preferred,rest,room,fun γ consistent J retain => ?_⟩
  exact selected_disk_marginal Q' H f phys X tame room σ hr hm small hsR admit hU buffer γ
    consistent J retain

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.readout_disk_marginal

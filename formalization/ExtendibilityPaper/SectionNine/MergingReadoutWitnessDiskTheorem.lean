import ExtendibilityPaper.SectionNine.MergingReadoutWitnessDiskSmooth

/-! The BC readout of Theorem 9.16 from the smoothed physical readout
region. Reach of the closed physical region and one round thin reference
neighborhood give a tame disk containing BC whose open witness neighborhood
lies on the selected sheet, and hence the reference marginal of every
subset of that disk. -/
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

/-- The tame readout disk. Its image is the smoothed readout region, it
contains B and C, and it lies within `w+σ` of the physical region. -/
theorem exists_readout_disk {h w σ ρ v η R : ℝ} (hσ : 0 < σ)
    (reach : HasReach (readoutBody F i h h) ρ) (hne : (readoutBody F i h h).Nonempty)
    (hh : 0 < h) (hha : h ≤ a) (gap : a-h ≤ w-σ) (hw : 0 < w) (hwρ : w ≤ ρ/8)
    (hσw : σ ≤ w/1024) (hv : 0 < v) (hvw : v ≤ w) (hη : 0 < η) (hηv : η ≤ v/32768)
    (hησ : η ≤ σ/32) (hR : 0 < R) (hRw : R ≤ w/128) {center : Ambient d}
    (seed : SmoothRoundIsotopy.Roundifiable {z | smoothDistance (readoutBody F i h h) η hη z ≤ v}
      {z | smoothDistance (readoutBody F i h h) η hη z<v} center) :
    ∃ X : SmoothDiskEmbedding d, X.image=readoutSublevel F i h w σ hσ ∧ X.IsTameBoundary R ∧
      (configuration F i a).B ∪ (configuration F i a).C ⊆ X.image ∧
      X.image ⊆ cthickening (w+σ) (readoutBody F i h h) := by
  obtain ⟨X,image,tame⟩ := readoutSublevel_disk F i hσ reach hne hw hwρ hσw hv hvw hη hηv hησ seed
  exact ⟨X,image,tame.mono hR hRw,image ▸ output_subset_readoutSublevel F i hσ hh hha gap,
    image ▸ readoutSublevel_subset F i hσ hne⟩

/-- The exterior attachment, the retained section and the reference
marginal on the selected occurrences of every subset of the readout disk,
in particular of BC. -/
theorem readout_marginal_of_reach {D₀ : Set (Ambient d)} {r₀ : ℝ} (Q : Overlap T S K Wn D₀ r₀)
    (sheet : HasBufferedRetainedSheet F i ν hs tube (a:=a) O I Q)
    {Y : Set (Ambient d)} (compact : IsCompact Y) (contain : ∀ j,(O j).image⊆Y)
    {ρY h w σ ρ v η R r micro : ℝ} (hY : thickening ρY F.image ⊆ Y) (hσ : 0 < σ)
    (reach : HasReach (readoutBody F i h h) ρ) (hne : (readoutBody F i h h).Nonempty)
    (hh : 0 < h) (hha : h ≤ a) (gap : a-h ≤ w-σ) (hw : 0 < w) (hwρ : w ≤ ρ/8)
    (hσw : σ ≤ w/1024) (hv : 0 < v) (hvw : v ≤ w) (hη : 0 < η) (hηv : η ≤ v/32768)
    (hησ : η ≤ σ/32) (hR : 0 < R) (hRw : R ≤ w/128) {center : Ambient d}
    (seed : SmoothRoundIsotopy.Roundifiable {z | smoothDistance (readoutBody F i h h) η hη z ≤ v}
      {z | smoothDistance (readoutBody F i h h) η hη z<v} center)
    (fit : 2*r+(w+σ)+h ≤ ρY) (margin : a/2+2*r+(w+σ) ≤ h)
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (σ₀ : GlobalState H.siteBasis) (hr : 0 < r)
    (hm : 0 < micro) (small : micro ≤ (MainScales.constants d).microscopic*r)
    (hsR : r ≤ (MainScales.constants d).macroscopic*R)
    (admit : MicroRecipe.Admission.IsReferenceExtendible (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ₀)
      (MicroRecipe.standardScheduledConfigurations d micro r))
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U)
    (buffer : ∀ x∈thickening (2*r) (readoutSublevel F i h w σ hσ), ball x R⊆U) :
    ∃ X : SmoothDiskEmbedding d, X.image=readoutSublevel F i h w σ hσ ∧ X.IsTameBoundary R ∧
      (configuration F i a).B ∪ (configuration F i a).C ⊆ X.image ∧
    let old := Y \ ⋃ j,interior (O j).image
    let V := Y \ thickening (a/2) Γ
    ∃ Q' : Overlap T (S ∪ old) K Wn D₀ r₀, IsExteriorGluing Q Q' (⋃ j,frontier (O j).image) ∧
    ∃ f : C(↥V,Q'.Bridge), IsEmbedding f ∧ (∀ x,Q'.phys (f x)=x.val) ∧
      (∀ (x : ↥V) (ht : x.val∈T),f x=Q'.tubePoint ⟨x.val,ht⟩) ∧
      (∀ (x : ↥V),x.val∉T → f x∈range Q'.annulusPoint) ∧
      thickening (2*r) X.image ⊆ V ∧
      ∀ (γ : (physicalSource Q' H).RegionState univ),
        γ∈informationConvexOn (physicalSource Q' H)
          (BallDataOn.ofFiniteState hU (σ₀.state (H.regionSites U hU))) univ univ Subset.rfl r
          (MainScales.constants_reference_le_data hr hsR) →
        ∀ J : Set (Ambient d), J⊆X.image →
          ∃ (inj : InjOn Q'.phys (f '' (Subtype.val ⁻¹' J)))
            (sub : Q'.phys '' (f '' (Subtype.val ⁻¹' J))⊆U),
            ((physicalSource Q' H).restriction (subset_univ (f '' (Subtype.val ⁻¹' J)))).mapState γ =
              (toSource (physicalSource Q' H) inj hU sub).mapState (σ₀.state (H.regionSites U hU)) := by
  obtain ⟨X,image,tame,inner,outer⟩ := exists_readout_disk F i (a:=a) hσ reach hne hh hha gap hw hwρ
    hσw hv hvw hη hηv hησ hR hRw seed
  exact ⟨X,image,tame,inner,readout_disk_marginal F i ν hs tube O I Q sheet compact contain hY X tame
    outer (by linarith) hh.le fit margin H σ₀ hr hm small hsR admit hU (image ▸ buffer)⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_readout_disk
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.readout_marginal_of_reach

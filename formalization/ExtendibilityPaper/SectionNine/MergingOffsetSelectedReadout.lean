import ExtendibilityPaper.SectionNine.MergingOffsetSelectedReadoutRoom
import ExtendibilityPaper.SectionNine.MergingReadoutWitnessDiskMarginal

/-! The B and C marginals of Theorem 9.16 on the selected sheet, from the
physical data. For a sphere tame at `s₁` with rims of reach `s₁`, caps
separated by `s₁` and thickness `a ≤ s₁/640`, the smoothed offset readout
body with trench radius `a` and lobe height `a ≤ h ≤ 11a/10` is the image
of a tame smooth disk `X` containing B and C. Its open `2r`-neighborhood
lies in the domain of the retained section, and every subset of `X.image`,
in particular B, C and their union, has the reference marginal on its
selected occurrences. No reach, seed or disk is assumed. The working
region `U` is any bounded set containing the open
`(2r+w+κ+h+R)`-neighborhood of the filled sphere. -/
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

/-- **The B and C readout on the selected sheet, from the physical data.** -/
theorem offset_readout_marginal {D₀ : Set (Ambient d)} {r₀ : ℝ} (Q : Overlap T S K Wn D₀ r₀)
    (sheet : HasBufferedRetainedSheet F i ν hs tube (a:=a) O I Q)
    {Y : Set (Ambient d)} (compact : IsCompact Y) (contain : ∀ j,(O j).image⊆Y)
    {s₁ ρ h w κ R r micro : ℝ} (hY : thickening ρ F.image ⊆ Y)
    (P : ReachIsotopy.Physical F i s₁ a) (wide : 640*a ≤ s₁) (hah : a ≤ h)
    (hhigh : h ≤ 11*a/10) (hw : 0 < w) (hwa : w ≤ a/4096) (hκ : 0 < κ) (hκw : κ ≤ w/1024)
    (hR : 0 < R) (hRw : R ≤ w/128) (fit : 2*r+(w+κ)+h ≤ ρ) (margin : 2*r+(w+κ) ≤ a/4)
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (σ : GlobalState H.siteBasis) (hr : 0<r)
    (hm : 0 < micro) (small : micro≤(MainScales.constants d).microscopic*r)
    (hsR : r≤(MainScales.constants d).macroscopic*R)
    (admit : MicroRecipe.Admission.IsReferenceExtendible (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
      (MicroRecipe.standardScheduledConfigurations d micro r))
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U)
    (collar : thickening (2*r+(w+κ)+h+R) F.image ⊆ U) :
    ∃ X : SmoothDiskEmbedding d,
      X.image=smoothDistanceSublevel
        ((F.image ∪ cthickening h (capPair F i)) \
          thickening a (ReadoutSeed.offsetBand F i (a/5))) w κ hκ ∧
      X.IsTameBoundary R ∧ (configuration F i a).B ⊆ X.image ∧
      (configuration F i a).C ⊆ X.image ∧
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
  have ha := P.ha
  obtain ⟨X,image,tame,hB,hC,outer,-,balls⟩ := ReadoutSeed.offset_readout_inputs F i P wide hah
    hhigh hw hwa hκ hκw hR hRw hr.le hY fit margin
  exact ⟨X,image,tame,hB,hC,readout_disk_marginal F i ν hs tube O I Q sheet compact contain hY X
    tame outer (by linarith) (by linarith) fit (by linarith) H σ hr hm small hsR admit hU
    (fun x hx => (balls x hx).trans collar)⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.offset_readout_marginal

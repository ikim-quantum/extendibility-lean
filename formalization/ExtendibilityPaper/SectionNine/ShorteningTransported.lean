import ExtendibilityPaper.SectionNine.ShorteningChains

/-! The fixed-target shortening readouts for the actual transported seed and
the actual global arm chain, from a common geometric occurrence presentation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionNine.TransportedSeed
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameSelectedQuantumChart
open FiniteSystem TameStateFamily TameSelectedTransportReadoutPath TameSelectedNearbyChannel
universe u v w vH wH uA
variable {n : ℕ}
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n+2)) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((n+2)-1)) N]
variable [IsManifold (𝓡∂ (n+2)) ∞ M] [IsManifold (𝓡 ((n+2)-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {MH : Type vH} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace (n+2)) MH]
variable {NH : Type wH} [TopologicalSpace NH] [ChartedSpace (Geometry.Ambient ((n+2)-1)) NH]
variable [IsManifold (𝓡∂ (n+2)) ∞ MH] [IsManifold (𝓡 ((n+2)-1)) ∞ NH]
variable [CompactSpace MH] [T2Space MH]
variable {b : SmoothBoundary (n+2) M N} {bH : SmoothBoundary (n+2) MH NH} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n+2))} {U X₀ : Set (Geometry.Ambient (n+2))}

variable {P : Type*} [TopologicalSpace P]
variable {f : Point bH R} {KH : Set NH} {hr : 0<r} {micro : ℝ}
variable {host : P → BufferedRelativePoint f KH (8*r) U} (hhost : Continuous host)
variable (hU : Bornology.IsBounded U) (g : GlobalState H.siteBasis)
variable (hmicro : 0<micro) (hsmall : micro ≤ (MainScales.constants (n+2)).microscopic*r)
variable (hscale : r ≤ (MainScales.constants (n+2)).macroscopic*R) (hKH : IsClopen KH)
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R := R) hU (g.state (H.regionSites U hU)))
  (standardScheduledConfigurations (n+2) micro r))

variable {ι : Type*} {K : ι → Set N} {X : ι → Set (Geometry.Ambient (n+2))}
variable (hK : ∀ i, IsClopen (K i)) (hX : ∀ i, Bornology.IsBounded (X i))
variable (hXU : ∀ i, X i ⊆ U)
variable (Y : ∀ i, Family (b := b) (H := H) (X₀ := X i) (hr := hr)
  (hw := MainScales.constants_working_width_lt hr hscale) host (K i))

open TameSelectedEmbeddedReferencePath MovingAnnuli ImmersedConstraints

open DoubledReadoutRecovery Hairpin ExistenceSmallCMI MarkovTensor
variable {p q : P} (γ : Path p q)
variable (hp : EmbeddedIn (H := H) (X₀ := U) KH hr (MainScales.constants_working_width_lt hr hscale) (host p).val)
variable {W t : ℝ} (hw : 0 ≤ W) (obs : ℕ → Finset H.Site)
variable (behind : ∀ z x, x ∈ obs z → H.position x 0 ≤ firstCenter W z-W/2)
variable (m k : ℕ) {Z : Type*} [Fintype Z] [DecidableEq Z]
variable (F : Factors (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).localBasis (Basis H.siteBasis (outputSites H W t m k)) Z (Prefix (fun j => Basis H.siteBasis (linkSites H W t m j)) k))
variable (hF : F.support ⊆ (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).regionSites (visibleRegion bH (8*r)))
open Retraction
local notation "src" => terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale
local notation "data₀" => BallDataOn.ofFiniteState (R:=R) hU (g.state (H.regionSites U hU))
local notation "ref₀" => g.state (H.regionSites U hU)
local notation "hrR" => MainScales.constants_reference_le_data hr hscale
local notation "Orig" => visibleRegion bH (8*r)
local notation "Aₛ" => Basis H.siteBasis (outputSites H W t m k)
local notation "Bₛ" => Prefix (fun j => Basis H.siteBasis (linkSites H W t m j)) k
local notation "Cₛ" => Basis H.siteBasis (obs m)

include hK hX in
/-- Section 9.11's readouts at a given weak link. All remaining matching
conditions are on sets, basis coordinates, source embeddings, and geometry.
The input marginal, joint vacuum, local reference equations, and all channels
come from the single global density and the supplied tame deformation. -/
theorem transported_shortening_readouts
    {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {I J Ks L : Finset H.Site} (hj : Disjoint I J) (hl : Disjoint I L) (hk : Ks ⊆ J)
    (u₀ : Basis H.siteBasis I ≃ D) (v₀ : Basis H.siteBasis J ≃ E × Bₛ × Cₛ)
    (cut : Aₛ ≃ D × E) (newF : Factors (src).localBasis D Z (Basis H.siteBasis L))
    (rawSites : I ∪ J = prefixSites (obs m) (linkSites H W t m) k ∪ outputSites H W t m k)
    (rawMatch : rawLabels cut hj u₀ v₀ = (DoubledReadoutRecovery.basisCast rawSites).trans (chainLabels hw obs behind m k))
    {Out Prot V Vx A12 : Set (Completion bH (8*r))} (emb : InjOn (src).map Out) (hOut : (src).map '' Out ⊆ U)
    (heOut : newF.rightSites = (src).regionSites Out)
    (hphys : H.regionSites ((src).map '' Out) (hU.subset hOut) = I ∪ L)
    (newLabels : ((unionSplit hl).trans (u₀.prodCongr (Equiv.refl _))).trans
        (newF.rightCoordinates'.symm.trans (DoubledReadoutRecovery.basisCast heOut)) =
        (DoubledReadoutRecovery.basisCast hphys).symm.trans (FiniteEmbeddedWitness.basisEquiv src emb (hU.subset hOut)).symm)
    (hV : V ⊆ Vx) (hA : A12 ⊆ V)
    {S : Finset (src).Occurrence} (hs : F.leftSites = newF.leftSites ∪ S)
    (hd : Disjoint newF.leftSites S) (e : Basis (src).localBasis S ≃ E)
    (capLabels : F.leftCoordinates'.trans (cutLabels cut) =
        (DoubledReadoutRecovery.basisCast hs).trans ((unionSplit hd).trans (newF.leftCoordinates'.prodCongr e)))
    (disk : SmoothDiskEmbedding (n+2)) (ν : disk.toImmersedRegion.UnitNormal)
    {reach : ℝ} (hreach₀ : 0<reach)
    (hinj : InjOn (WorkingCollar.normalTube disk.toImmersedRegion ν) (univ ×ˢ Ioo (-reach) reach))
    (i : ι) {T : Set (Completion bH (8*r))}
    (hT : T ⊆ (Y i).visibleImage q) (he : F.rightSites = (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).regionSites T)
    (himage : H.regionSites ((terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale).map '' T)
      (hU.subset ((image_mono hT).trans (((Y i).visibleImage_enclosed q).trans (hXU i)))) =
      retainedArmSites (S := H) (W := W) (r := t) m k)
    (labels : ((F.rightCoordinates'.symm.trans (DoubledReadoutRecovery.basisCast he)).trans
      (FiniteEmbeddedWitness.basisEquiv (terminalSource (hr := hr) (host := host) (q := q) (H := H) hscale) (((Y i).visibleImage_embedded q).mono hT)
        (hU.subset ((image_mono hT).trans (((Y i).visibleImage_enclosed q).trans (hXU i)))))).symm =
      (DoubledReadoutRecovery.basisCast himage).trans (retainedArmCoordinates hw obs behind m k))
    (ann : ι) (ha : A12 ⊆ (Y ann).visibleImage q)
    {p₀ num : ℕ} (hn : 2 ≤ num) (hg : MicroExtendible H g micro 1)
    (hcurv : disk.toImmersedRegion.CurvatureBound ν reach) (hreach : W/10 ≤ reach)
    (hp₀ : 256 ≤ (p₀:ℝ)*advance n) (hw₀ : 64*(p₀:ℝ) ≤ W)
    (hμ' : micro ≤ 1/(294912*((2*depth n : ℕ):ℝ)^2))
    (complete : ∀ x, stripStart W (3*W+W/p₀)-2 ≤ x 0 →
      (x ∈ disk.image ↔ x ∈ Retraction.tube n t W p₀ (advance n) (3*W+W/p₀)))
    (hI : ∀ i∈I, H.position i 0 ≤ 5*W/4)
    (hin : ∀ i, i∈Ks ↔ H.position i ∈ Retraction.tube n t W p₀ (advance n) (((num:ℝ)+1)*W) ∧ 5*W/4 < H.position i 0)
    (hout : ∀ i, i∈L ↔ H.position i ∈ finalTube n t W (advance n) ∧ 5*W/4 < H.position i 0)
    (target : (src).regionSites Vx ⊆ newF.support) (cover : Vx ⊆ Prot ∪ Out)
    (hPO : Prot ⊆ Orig) (hPL : (src).regionSites Prot ⊆ newF.leftSites) (hAP : A12 ⊆ Prot)
    {a b : ℝ} (gap : 2*r≤b-a) (seam : ∀ x∈frontier Out, x∈Vx → (src).map x 0 ≤ a)
    (hprotected : ∀ x∈Out, x∈Vx → (src).map x 0 < b → x∈Prot) :
    Nonempty (HairpinReadouts src data₀ hV hrR hA
      (exists_joint_anchor src A12 ((FiniteEmbeddedWitness.toSource src (((Y ann).visibleImage_embedded q).mono ha)
        hU ((image_mono ha).trans (((Y ann).visibleImage_enclosed q).trans (hXU ann)))).mapState ref₀)).choose
      (physicalElongated (r := t) g hw obs behind m k)
      (hairpinSeed hhost hU ref₀ hmicro hsmall hscale hKH hdata γ hp F hF)) := by
  let τ := terminal hhost hU ref₀ hmicro hsmall hscale hKH hdata γ hp
  have hτ : IsConsistentOn src data₀ Orig r hrR τ := by
    obtain ⟨ξ,hξ,hte⟩ := transported_mem hhost hU ref₀ hmicro hsmall hscale hKH hdata γ hp
    let sub := visibleRegion_subset_selectedWitnessRegion bH (8*r) KH (2*r)
    change ((src).restriction sub).mapState ξ = τ at hte
    rw [←hte]
    exact IsConsistentOn.restrict src data₀ hξ sub
  have hraw := physicalElongated_raw hw obs behind m k hj cut u₀ v₀ rawSites rawMatch g
  have hsrc := matched_source_marginal hhost hU g hmicro hsmall hscale hKH hdata hK hX hXU Y γ hp
    hw obs behind m k F hF i hT he himage labels
  rw [←hraw] at hsrc
  have hjoint := transported_subregion hhost hU ref₀ hmicro hsmall hscale hKH hdata hK hX hXU Y γ hp ann ha
  let incl := ha.trans ((Y ann).large_visible q)
  change ((src).restriction incl).mapState τ = _ at hjoint
  have sol := physical_readouts_of_shortening src hU g hrR hj hl hk u₀ v₀ cut newF emb hOut heOut
    hphys newLabels hV hA F hF hs hd e capLabels disk ν hreach₀ hinj hn hg hcurv hreach hp₀ hw₀
    hmicro hμ' complete hI hin hout τ hτ incl hsrc target cover hPO hPL hAP gap seam hprotected
  rw [hjoint,hraw] at sol
  exact sol

end ExtendibilityPaper.SectionNine.TransportedSeed

import ExtendibilityPaper.SectionNine.MergingPhysicalFiberSpectator
import ExtendibilityPaper.SectionSeven.ArbitraryBall
import ExtendibilityPaper.SectionNine.ReversePhysicalReadout

/-!
# The two fibers of the merging theorem are the upstream singleton fibers

`merges_of_host_readouts` takes two arbitrary subsingleton sets of states.
Here they are the admissible fibers of the earlier sections, and their
uniqueness is no longer a hypothesis.

* The ball fiber on `X` is the set `TameNearbyBidirectional.states` of the
  information convex of an immersed region `pX`, read through a site-label
  equivalence `eX`. It is a singleton by `ArbitraryBall.existsUnique`, from a
  smooth regular homotopy of `pX` to an embedding onto a round ball.
* The annulus fiber on `P × (Z ∪ Ā)` is `ReversePhysical.physicalFiber`, the
  relative fiber of a reference annulus with fixed outer collar state `τ`,
  read through `eZ`. It is a singleton by
  `ReversePhysical.physicalFiber_subsingleton`, which is
  `terminal_relative_fiber_eq_singleton` on physical labels.

The inputs that remain are the two label equivalences, the geometric data of
the two uniqueness theorems, and the four memberships of the host readouts in
these fibers. The memberships are stated on the host state and on the host
attachment; the purifying system `P × Ā` does not appear.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open Set Metric Topology Matrix
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative MicroRecipe
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily TameNearbyBidirectional
open MarkovTensor FiniteSystem LocalPurifiabilityEntropy

universe u

/-- The preimage of a set with exactly one element under a relabeling has at
most one element. -/
theorem subsingleton_preimage_of_existsUnique {X R : Type*} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (e : X ≃ R) {F : Set (QState R)} (h : ∃! ρ, ρ ∈ F) :
    (relabel e ⁻¹' F).Subsingleton := by
  intro a ha b hb
  exact ImmersedConstraints.relabel_injective e (h.unique ha hb)

variable {d : ℕ} [NeZero d]
variable {MX NX : Type*} [TopologicalSpace MX] [TopologicalSpace NX]
  [ChartedSpace (EuclideanHalfSpace d) MX] [ChartedSpace (Ambient (d-1)) NX]
  [IsManifold (𝓡∂ d) ∞ MX] [IsManifold (𝓡 (d-1)) ∞ NX] [CompactSpace MX] [T2Space MX]
variable {MZ NZ : Type*} [TopologicalSpace MZ] [TopologicalSpace NZ]
  [ChartedSpace (EuclideanHalfSpace d) MZ] [ChartedSpace (Ambient (d-1)) NZ]
  [IsManifold (𝓡∂ d) ∞ MZ] [IsManifold (𝓡 (d-1)) ∞ NZ] [CompactSpace MZ] [T2Space MZ]
variable {bX : SmoothBoundary d MX NX} {bZ : SmoothBoundary d MZ NZ} {fixed : Set NZ}
variable {AH : AmbientSpinSystem.{0,u} (Ambient d)}

/-- The ball fiber on physical labels. -/
def ballFiber {R r : ℝ} (data : BallData AH R) (hr : 0 < r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R) (pX : Point bX R)
    {X : Type*} [Fintype X] [DecidableEq X] (eX : X ≃ OriginalBasis (H := AH) pX) :
    Set (QState X) :=
  relabel eX ⁻¹' states data hr (MainScales.constants_working_width_lt hr hscale)
    (MainScales.constants_reference_le_data hr hscale) pX

/-- The ball fiber is a singleton as soon as the region is regularly
homotopic to an embedded round ball. This is `ArbitraryBall.existsUnique`. -/
theorem ballFiber_subsingleton {R r micro : ℝ} (data : BallData AH R) (hr : 0 < r)
    (hmicro : 0 < micro) (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (pX : Point bX R) (g : unitInterval → ImmersedRegion d MX NX) (h₀ : g 0 = pX.f)
    (hsmooth : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun x : unitInterval × MX => (g x.1).map x.2))
    (hinj : Function.Injective (g 1).map) (center : Ambient d) (radius : ℝ) (hradius : 0 < radius)
    (hround : range (g 1).map = Metric.closedBall center radius)
    {X : Type*} [Fintype X] [DecidableEq X] (eX : X ≃ OriginalBasis (H := AH) pX) :
    (ballFiber data hr hscale pX eX).Subsingleton :=
  subsingleton_preimage_of_existsUnique eX
    (SectionSeven.ArbitraryBall.existsUnique data hr hmicro hsmall hscale hdata pX g h₀ hsmooth
      hinj center radius hradius hround)

/-- Theorem 9.16 with both uniqueness statements supplied by the earlier
sections. The ball fiber is that of the region `pX` and the annulus fiber is
the relative fiber of the reference annulus `ref`, both read through
site-label equivalences. In the physical application the sites are those of
the ambient spin system, `Ω = AH.Site` and `H = AH.siteBasis`. -/
theorem merges_of_upstream_fibers
    {Ω : Type*} [DecidableEq Ω] (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
    {Ω' : Type*} [DecidableEq Ω'] (p : Ω' → Ω)
    {B C D E K L₀ S Y : Finset Ω} {W : Finset Ω'}
    (P : Type*) [Fintype P] [DecidableEq P]
    (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E)) (hDE : Disjoint D E)
    (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ Y) (ρ : QState (P × Basis H Y)) (pure : IsPure ρ)
    (hK : K ⊆ B) (hKL : K ⊆ L₀) (hSL : Disjoint S L₀) (hbig : S ∪ L₀ ⊆ B ∪ E)
    (hSL₁ : Disjoint S (L₀ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))))
    (hbigY : S ∪ (L₀ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))) ⊆ Y)
    (attach : QChannel (Basis H S) (Basis (fun j => H (p j)) W))
    {V : Finset Ω'} (hV : V ⊆ W) (injV : Set.InjOn p (V : Set Ω'))
    (imgV : V.image p = (B \ K) ∪ C)
    {VX : Finset Ω'} {LX : Finset Ω} (hVX : V ⊆ VX) (hXW : VX ⊆ W)
    (injX : Set.InjOn p (VX : Set Ω')) (hKX : K ⊆ LX) (hLX : LX ⊆ L₀)
    (hdX : Disjoint (VX.image p) LX) (hXU : VX.image p ∪ LX ⊆ B ∪ (C ∪ (D ∪ E)))
    {VZ : Finset Ω'} {LZ : Finset Ω} (hVZ : ∀ j ∈ V, p j ∈ B → j ∈ VZ) (hZW : VZ ⊆ W)
    (injZ : Set.InjOn p (VZ : Set Ω')) (hKZ : K ⊆ LZ) (hLZ : LZ ⊆ L₀)
    (hdZ : Disjoint (VZ.image p) LZ) (hZU : VZ.image p ∪ LZ ⊆ B ∪ (C ∪ (D ∪ E)))
    (hdFull : Disjoint (VZ.image p) (LZ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))))
    (hZY : VZ.image p ∪ (LZ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))) ⊆ Y)
    -- the ball: reference data, the region, and its regular homotopy to a round ball
    {R r micro : ℝ} (data : BallData AH R) (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (pX : Point bX R) (g : unitInterval → ImmersedRegion d MX NX) (h₀ : g 0 = pX.f)
    (hsmooth : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun x : unitInterval × MX => (g x.1).map x.2))
    (hinj : Function.Injective (g 1).map) (center : Ambient d) (radius : ℝ) (hradius : 0 < radius)
    (hround : range (g 1).map = Metric.closedBall center radius)
    (eX : Basis H (VX.image p ∪ LX) ≃ OriginalBasis (H := AH) pX)
    -- the annulus: the reference with fixed outer collar and its terminal path
    {Q rZ microZ : ℝ} (ref : Reference bZ Q fixed) {c : Ambient d} {len : ℝ} {hQ : 0 < Q}
    {hlen : 4*Q ≤ len} (path : RoundTerminalPath ref c len hQ hlen)
    (hrZ : 0 < rZ) (hsZ : rZ ≤ (MainScales.constants d).macroscopic*Q)
    {G : Set (Ambient d)} (hG : Bornology.IsBounded G) (σG : AH.RegionState G hG)
    (hmicroZ : 0 < microZ) (hsmallZ : microZ ≤ (MainScales.constants d).microscopic*rZ)
    (hguard : closedBall 0 path.guard.radius ⊆ G)
    (hσG : FiniteSource.IsExtendible hG σG (standardScheduledConfigurations d microZ rZ))
    (eZ : (P × Basis H (VZ.image p ∪ (LZ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))))) ≃
      (P × OriginalBasis (H := AH) ref.base))
    (τ : QState (P × FixedBasis AH ref))
    -- the four memberships, on the host state and the host attachment
    (gluedBall : (occReadout H p hXW (hLX.trans Finset.subset_union_left) injX rfl
      hdX).mapState ((attachOn H hSL₁ hbigY attach).mapState
        ((QChannel.traceLeft P _).mapState ρ)) ∈ ballFiber data hr hscale pX eX)
    (referenceBall : (restriction (H := H) (hXU.trans hUY)).mapState
      ((QChannel.traceLeft P _).mapState ρ) ∈ ballFiber data hr hscale pX eX)
    (gluedAnnulus : ((occReadout H p hZW
      (Finset.union_subset_union hLZ (Finset.Subset.refl _)) injZ rfl hdFull).ancilla P).mapState
        (((attachOn H hSL₁ hbigY attach).ancilla P).mapState ρ) ∈
      ReversePhysical.physicalFiber ref (BallDataOn.ofFiniteState hG σG) hrZ hsZ eZ τ)
    (referenceAnnulus : ((restriction (H := H) hZY).ancilla P).mapState ρ ∈
      ReversePhysical.physicalFiber ref (BallDataOn.ofFiniteState hG σG) hrZ hsZ eZ τ) :
    Merges (hostReference H P hB hC hDE hUY ρ)
      (mergingChannel H (fun j => H (p j)) hK
        (hB.mono_right Finset.subset_union_left)
        (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
        (hSL.mono_right hKL) ((Finset.union_subset_union (Finset.Subset.refl S) hKL).trans hbig)
        attach hV (sheetLabels H p injV imgV)) := by
  have ballUnique := ballFiber_subsingleton data hr hmicro hsmall hscale hdata pX g h₀ hsmooth
    hinj center radius hradius hround eX
  have annulusUnique := ReversePhysical.physicalFiber_subsingleton ref path hrZ hsZ hG σG
    hmicroZ hsmallZ hguard hσG eZ τ
  exact merges_of_host_readouts H p P hB hC hDE hUY ρ pure hK hKL hSL hbig hSL₁ hbigY
    attach hV injV imgV hVX hXW injX hKX hLX hdX hXU hVZ hZW injZ hKZ hLZ hdZ hZU hdFull hZY
    _ _ ballUnique annulusUnique gluedBall referenceBall gluedAnnulus referenceAnnulus

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.ballFiber_subsingleton,
      ``ExtendibilityPaper.SectionNine.StandardMerging.merges_of_upstream_fibers] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

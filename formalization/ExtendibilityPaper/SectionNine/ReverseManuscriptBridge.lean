import ExtendibilityPaper.SectionNine.ReversePhysicalUnmarkedProposition
import ExtendibilityPaper.SectionNine.BridgeManuscriptDeformingBridgesRoundRegion

/-! Proposition 9.12 (reverse extendibility from a bridge) with the revised
definition of a bridge.

The bridge is an immersion `f` of a compact source `M`, tame at radius `R`:
it has the curvature bound `hc` and the inner normal collar `u`. By the
revised definition its source has an unmarked round chart
(`HasRoundChart`), or is diffeomorphic to an actual round region. This
replaces the punctured presentation of the earlier statement. It is the only
input on the smooth type of the source.

The geometric hypotheses are those of the proposition.

* `K` is the ball `BCDE`.
* `A` is the annulus with inner face `∂K` (`insideFace`), outside `K`
  (`adjacent`), tame at `R`. `F` is the ball `ABCDE`: it contains `A`, its
  boundary is the outer face of `A`, and it is a tame region at `R`.
* `m i` are the two copies `A_i` of `A` in the source, with `f ∘ m i = A`.
  They are disjoint (`sep`).
* `b`, `c`, `e` are the pieces `B`, `C`, `D` of the tube in the source. They
  are mapped into `K` (`core`), their union is closed, `b` and `e` meet only
  in `c` (`separate`), and with the two copies of `A` they cover the source.
  The copy `A_1` meets the tube only on its inner face and in `b`, and `A_2`
  only on its inner face and in `e` (`glueL`, `glueR`).
* `B i` are the annuli `A_1BC` and `A_2CD`, tame at `R`, with embedded outer
  collars of width `2r` (`embedded`), marked in the source by `n i` with the
  same outer sphere as `A_i` (`rim`) and ranges `A_1 ∪ b ∪ c`, `A_2 ∪ c ∪ e`.
* `p` is the configuration of spins: its support is the set of sites in
  `K`, its part `C` the sites in the image of `c`, and its parts `B`, `D`
  lie in the images of `b`, `e`.

The conclusion is for the marginal of the global state `σ` on the support
of `p`, in its coordinates `B × C × D × E`: it is reverse extendible. The
definition tests the canonical purification, and
`manuscript_reverse_recovery_on_purification` gives the recovery channel
for every purification, of any dimension.

The two outer balls of this bridge coincide, so only the separate sector of
Theorem 9.11 is used. No two-sided tube of an outer sphere is needed here:
the outer ball enters through its inward collar alone. The cut windows in
the two arms and the data buffer around the bridge are constructed in the
proof of `reverse_extendible_of_inward_arm_geometry` and are not
hypotheses. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 1024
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
private abbrev ManuscriptAnn (k : ℕ) [NeZero k] :=
  ImmersedRegion k (RoundAnnulus.Source k) (RoundAnnulus.Boundary k)

variable
    (K : SmoothDiskEmbedding (n₀+2)) (A : ManuscriptAnn (n₀+2))
    (haB : A.boundary=RoundAnnulus.boundary (n₀+2)) (injA : Injective A.map) (tameA : A.IsTame R)
    (insideFace : range K.boundaryMap=range (fun n : RoundBall.Boundary (n₀+2) => A.map (n,0)))
    (adjacent : Disjoint (interior K.image) (range A.map))
    (B : Bool→ManuscriptAnn (n₀+2)) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary (n₀+2))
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
    (F : SmoothDiskEmbedding (n₀+2)) (tame : F.toImmersedRegion.IsTame R)
    (inside : range A.map⊆F.image) (outer : range F.boundaryMap=range (fun z => A.map (z,1)))
    (tubeClosed : IsClosed (b∪c∪e))
    (cover : ∀x, x∈range (m false) ∨ x∈range (m true) ∨ x∈b∪c∪e)

include u hc hR hr hs haB injA tameA insideFace adjacent hb bi tb embedded pa pb rim core
  left right separate glueL glueR disksites bsite csite dsite sep hμ hmicro tame inside outer
  tubeClosed cover in
/-- **Proposition 9.12.** The marginal of the global state on `BCDE` is
reverse extendible. The source of the bridge has an unmarked round chart. -/
theorem manuscript_reverse_extendible (round : HasRoundChart (n₀+2) M)
    (σ : GlobalState H.siteBasis) (extendible : MicroExtendible H σ micro r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ReverseExtendible
      ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (σ.state p.support)) := by
  obtain ⟨material⟩ := round.nonempty_presentation f.boundary
  exact reverse_extendible_of_inward_arm_geometry u hc H hR hr hs K A haB injA tameA insideFace
    adjacent B hb bi tb embedded m n pa pb rim b c e core left right separate glueL glueR p
    disksites bsite csite dsite sep hμ hmicro F inside outer tubeClosed cover tame material
    σ extendible step D dim

include u hc hR hr hs haB injA tameA insideFace adjacent hb bi tb embedded pa pb rim core
  left right separate glueL glueR disksites bsite csite dsite sep hμ hmicro tame inside outer
  tubeClosed cover in
/-- Proposition 9.12 with the assumption on the source as stated: it is
diffeomorphic, as a smooth manifold with boundary, to an actual round region
with arbitrary centers and radii. -/
theorem manuscript_reverse_extendible_of_diffeomorph (Rg : RoundRegion (n₀+2))
    (Φ : Diffeomorph (𝓡∂ (n₀+2)) (𝓡∂ (n₀+2)) M Rg.Source ∞)
    (σ : GlobalState H.siteBasis) (extendible : MicroExtendible H σ micro r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ReverseExtendible
      ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (σ.state p.support)) :=
  manuscript_reverse_extendible u hc H hR hr hs K A haB injA tameA insideFace adjacent B hb bi
    tb embedded m n pa pb rim b c e core left right separate glueL glueR p disksites bsite csite
    dsite sep hμ hmicro F tame inside outer tubeClosed cover (Rg.hasRoundChart_of_diffeomorph Φ)
    σ extendible step D dim

include u hc hR hr hs haB injA tameA insideFace adjacent hb bi tb embedded pa pb rim core
  left right separate glueL glueR disksites bsite csite dsite sep hμ hmicro tame inside outer
  tubeClosed cover in
/-- Proposition 9.12 for an arbitrary purification of the marginal on
`BCDE`, with purifying system `Z` of any dimension: the reverse recovery
channel exists for it. -/
theorem manuscript_reverse_recovery_on_purification (round : HasRoundChart (n₀+2) M)
    (σ : GlobalState H.siteBasis) (extendible : MicroExtendible H σ micro r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth n₀ : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D)
    {Z : Type*} [Fintype Z] [DecidableEq Z]
    (ψ : QState (Z × FiniteSystem.Basis H.siteBasis p.B × FiniteSystem.Basis H.siteBasis p.C ×
      FiniteSystem.Basis H.siteBasis p.D × FiniteSystem.Basis H.siteBasis p.E))
    (pure : IsPure ψ)
    (marginal : partialTraceLeft ψ.val =
      ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (σ.state p.support)).val) :
    ReverseRecoveryOn ψ :=
  (reverseExtendible_iff_on_purification _ ψ pure marginal).mp
    (manuscript_reverse_extendible u hc H hR hr hs K A haB injA tameA insideFace adjacent B hb
      bi tb embedded m n pa pb rim b c e core left right separate glueL glueR p disksites bsite
      csite dsite sep hμ hmicro F tame inside outer tubeClosed cover round σ extendible step D
      dim)

end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReversePhysical.manuscript_reverse_extendible,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.manuscript_reverse_extendible_of_diffeomorph,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.manuscript_reverse_recovery_on_purification] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.manuscript_reverse_extendible
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.manuscript_reverse_extendible_of_diffeomorph
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.manuscript_reverse_recovery_on_purification

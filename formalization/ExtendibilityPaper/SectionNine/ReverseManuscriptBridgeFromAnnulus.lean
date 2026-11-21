import ExtendibilityPaper.SectionNine.ReverseManuscriptBridge
import ExtendibilityPaper.SectionNine.ReverseAnnulusOuterFilling
import ExtendibilityPaper.SectionNine.ReverseBrouwer

/-! Proposition 9.12 from the annulus alone: the outer ball `ABCDE` is not a
hypothesis.

`ReverseAnnulusOuterFilling.exists_manuscript_outer_ball` constructs, from
the ball `K = BCDE` and the tame annulus `A` with inner face `∂K` lying
outside `K`, a smooth disk `F` which contains `A`, has the outer face of `A`
as its boundary and is a tame region at the radius of `A`. This is the ball
`F = ABCDE` of the proof in the manuscript. With it the hypotheses `F`,
`tame`, `inside`, `outer` of `manuscript_reverse_extendible` are removed.

The microscopic scale enters through the single bound
`micro ≤ (microscopic/4) * r`, with `microscopic` the constant of the
dimension. It gives both the bound `micro ≤ microscopic * r` and the step
bound of the circuits (`ReverseBrouwer.step_of_fourfold`).

`manuscript_reverse_from_annulus` has both conclusions for the one disk
`F`: the marginal of the global state on the exact support `BCDE` is reverse
extendible, and for every purification of that marginal, with a purifying
system of any dimension, the reverse recovery channel exists.

On the remaining hypotheses.

* The collars. `embedded i` asks that the outward normal map of the annulus
  `A_1BC`, resp. `A_2CD`, be injective on its inner sphere times `[0,2r)`,
  together with an inner collar at `R`. The manuscript asks for an embedded
  outer `2r_1`-collar of the annulus. That implies the condition here by
  `movingOuterCollar_of_embedded_completion`. Nothing is asked along the
  outer sphere.
* The sites. The support of the configuration is the set of sites in the
  closed ball `K`, and its part `C` is the set of sites in the image of
  `c`. The parts `B` and `D` are only required to lie in the images of `b`
  and `e`, and `E` is the rest of the support. The partition by regions of
  the manuscript is the case in which `B` and `D` are all remaining sites of
  those images.
* The separation `b ∩ e ⊆ c`. The regions `B`, `C`, `D`, `E` of
  Definition 9.1 are disjoint, so `B` and `D` do not meet; the hypothesis
  here also allows them to meet inside `C`.
* The annuli `A`, `A_1BC`, `A_2CD` are given as injective immersions of the
  round annulus `S × [0,1]` with its standard boundary, the face `S × {0}`
  being the inner sphere. This is the form in which the compact embedded
  product annuli of the manuscript are supplied. -/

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
universe u w
variable {n₀ : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n₀+2)) M]
 [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((n₀+2)-1)) N] [IsManifold (𝓡∂ (n₀+2)) ∞ M]
 [IsManifold (𝓡 ((n₀+2)-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion (n₀+2) M N} {ν : f.UnitNormal} {R r : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2)))
 (hR : 0<R) (hr : 0<r) (hs : r≤(MainScales.constants (n₀+2)).macroscopic*(R/8))
private abbrev AnnulusRegion (k : ℕ) [NeZero k] :=
  ImmersedRegion k (RoundAnnulus.Source k) (RoundAnnulus.Boundary k)

variable
    (K : SmoothDiskEmbedding (n₀+2)) (A : AnnulusRegion (n₀+2))
    (haB : A.boundary=RoundAnnulus.boundary (n₀+2)) (injA : Injective A.map) (tameA : A.IsTame R)
    (insideFace : range K.boundaryMap=range (fun n : RoundBall.Boundary (n₀+2) => A.map (n,0)))
    (adjacent : Disjoint (interior K.image) (range A.map))
    (B : Bool→AnnulusRegion (n₀+2)) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary (n₀+2))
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
    {micro : ℝ} (hμ : 0 < micro)
    (microScale : micro≤((MainScales.constants (n₀+2)).microscopic/4)*r)
    (tubeClosed : IsClosed (b∪c∪e))
    (cover : ∀x, x∈range (m false) ∨ x∈range (m true) ∨ x∈b∪c∪e)

include u hc hR hr hs haB injA tameA insideFace adjacent hb bi tb embedded pa pb rim core
  left right separate glueL glueR disksites bsite csite dsite sep hμ microScale tubeClosed cover in
/-- **Proposition 9.12 from the annulus.** The outer ball is constructed from
`K` and `A`. For that one ball, the marginal of the global state on `BCDE`
is reverse extendible, and every purification of it has a reverse recovery
channel. -/
theorem manuscript_reverse_from_annulus (round : HasRoundChart (n₀+2) M)
    (σ : GlobalState H.siteBasis) (extendible : MicroExtendible H σ micro r)
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ReverseExtendible
        ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (σ.state p.support)) ∧
      ∀ (Z : Type w) [Fintype Z] [DecidableEq Z]
        (ψ : QState (Z × FiniteSystem.Basis H.siteBasis p.B × FiniteSystem.Basis H.siteBasis p.C ×
          FiniteSystem.Basis H.siteBasis p.D × FiniteSystem.Basis H.siteBasis p.E)),
        IsPure ψ →
        partialTraceLeft ψ.val = ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState
          (σ.state p.support)).val →
        ReverseRecoveryOn ψ := by
  have four : 4*micro ≤ (MainScales.constants (n₀+2)).microscopic*r := by
    linarith only [microScale]
  have hmicro : micro ≤ (MainScales.constants (n₀+2)).microscopic*r := by
    linarith only [four,hμ]
  have step := ReverseBrouwer.step_of_fourfold four
  obtain ⟨F,tame,inside,outer,-⟩ :=
    ReverseAnnulusOuterFilling.exists_manuscript_outer_ball K A haB injA tameA insideFace adjacent
  have main := manuscript_reverse_extendible u hc H hR hr hs K A haB injA tameA insideFace
    adjacent B hb bi tb embedded m n pa pb rim b c e core left right separate glueL glueR p
    disksites bsite csite dsite sep hμ hmicro F tame inside outer tubeClosed cover round σ
    extendible step D dim
  exact ⟨main,fun Z _ _ ψ pure marginal =>
    (reverseExtendible_iff_on_purification _ ψ pure marginal).mp main⟩

include u hc hR hr hs haB injA tameA insideFace adjacent hb bi tb embedded pa pb rim core
  left right separate glueL glueR disksites bsite csite dsite sep hμ microScale tubeClosed cover in
/-- Proposition 9.12 from the annulus: reverse extendibility of the marginal
of the global state on `BCDE`. -/
theorem manuscript_reverse_extendible_from_annulus (round : HasRoundChart (n₀+2) M)
    (σ : GlobalState H.siteBasis) (extendible : MicroExtendible H σ micro r)
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    ReverseExtendible
      ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (σ.state p.support)) :=
  (manuscript_reverse_from_annulus.{u,0} u hc H hR hr hs K A haB injA tameA insideFace adjacent
    B hb bi tb embedded m n pa pb rim b c e core left right separate glueL glueR p disksites
    bsite csite dsite sep hμ microScale tubeClosed cover round σ extendible D dim).1

include u hc hR hr hs haB injA tameA insideFace adjacent hb bi tb embedded pa pb rim core
  left right separate glueL glueR disksites bsite csite dsite sep hμ microScale tubeClosed cover in
/-- Proposition 9.12 from the annulus, for an arbitrary purification of the
marginal on `BCDE`. -/
theorem manuscript_reverse_recovery_from_annulus (round : HasRoundChart (n₀+2) M)
    (σ : GlobalState H.siteBasis) (extendible : MicroExtendible H σ micro r)
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D)
    {Z : Type w} [Fintype Z] [DecidableEq Z]
    (ψ : QState (Z × FiniteSystem.Basis H.siteBasis p.B × FiniteSystem.Basis H.siteBasis p.C ×
      FiniteSystem.Basis H.siteBasis p.D × FiniteSystem.Basis H.siteBasis p.E))
    (pure : IsPure ψ)
    (marginal : partialTraceLeft ψ.val =
      ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (σ.state p.support)).val) :
    ReverseRecoveryOn ψ :=
  (manuscript_reverse_from_annulus.{u,w} u hc H hR hr hs K A haB injA tameA insideFace adjacent
    B hb bi tb embedded m n pa pb rim b c e core left right separate glueL glueR p disksites
    bsite csite dsite sep hμ microScale tubeClosed cover round σ extendible D dim).2 Z ψ pure
    marginal

end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReversePhysical.manuscript_reverse_from_annulus,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.manuscript_reverse_extendible_from_annulus,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.manuscript_reverse_recovery_from_annulus] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.manuscript_reverse_from_annulus
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.manuscript_reverse_extendible_from_annulus
#print axioms ExtendibilityPaper.SectionNine.ReversePhysical.manuscript_reverse_recovery_from_annulus

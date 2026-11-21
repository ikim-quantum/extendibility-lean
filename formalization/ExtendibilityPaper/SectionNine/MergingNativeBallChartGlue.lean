import ExtendibilityPaper.SectionNine.MergingNativeBallChart

/-!
# The reduction of the global injection of the merging material

`NativeBallChart.glue` applies `BridgeSpine.DiskTube.glue_ball_middle` to
the native merging material with

* the middle piece `nativeMiddle Q Dm.image` and its ball chart
  `ballChart Q Ψ`,
* the two closed ends `nativeCuspEnd j`,
* the polar collars of the ball about the two face poles.

The hypotheses `closedT`, `closedA`, `cover`, `apart`, `sb`, `rb`, `ib`
and `ball` of that theorem are discharged by `NativeBallChart` and by the
smoothness and regularity of the ball chart. What remains as hypotheses is
exactly the rest of its list: end charts `a j` on the closed ends, the
statement `cut` for the whole contact, the neighborhoods `N j`, the
transitions `C j` with `transition`, and `endOff`, `sepA`.

This is a reduction and not a construction: the end charts are inputs
here. It records which hypotheses of the gluing theorem are proved for the
actual material and which are not.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
variable {b c r : ℝ} (O I : Bool → SmoothDiskEmbedding (m+1))
variable (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c)
      (⋃ j, (O j).image \ interior (I j).image)
      (⋃ j, windowCore F i ν hs tube j b) (⋃ j, faceWindow F i ν hs tube j b)
      (⋃ j, {x | reentrantTrench F (F.outwardNormal ν hs tube)
        (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x ≤ 0} ∩ faceWindow F i ν hs tube j b) r)

/-- **The gluing theorem for a ball middle on the native merging
material**, with its middle and cover hypotheses discharged. -/
theorem NativeBallChart.glue {Dm : SmoothDiskEmbedding (m+1)}
    {ch : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))} {pole₀ : Sph}
    {ρ' : ℝ} {hρ' : 0 < ρ'} {Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)}
    (B : NativeBallChart F i ν hs tube O I Q Dm ch pole₀ hρ' Ψ)
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) {a : Bool → Q.Bridge → V}
    (ia : ∀ j, InjOn (a j) (nativeCuspEnd F i ν hs tube O I Q Dm.image j))
    {N : Bool → Set P} (hN : ∀ j, IsOpen (N j))
    (hFN : ∀ j, ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ N j)
    (hNs : ∀ j, ∀ p ∈ N j, -1 < p.1)
    (sepN : Disjoint
      (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ false) ρ' hρ' ''
        N false)
      (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ true) ρ' hρ' ''
        N true))
    (cut : ∀ j, ∀ x ∈ nativeCuspEnd F i ν hs tube O I Q Dm.image j ∩ nativeMiddle Q Dm.image,
      ∃ y ∈ closedBall (0:E) 1, ballChart Q Ψ x =
        BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ' (0,y))
    {U : Bool → Set P} (hU : ∀ j, IsOpen (U j))
    (hFU : ∀ j, ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U j)
    {C : Bool → P → P} (hC : ∀ j, ContDiffOn ℝ ∞ (C j) (U j))
    (hfix : ∀ j, ∀ x : E, ((0:ℝ),x) ∈ U j → C j (0,x) = (0,x))
    (hpos : ∀ j, ∀ x ∈ closedBall (0:E) 1, 0 < (fderiv ℝ (C j) (0,x) (1,0)).1)
    (transition : ∀ j,
      ∀ x ∈ nativeCuspEnd F i ν hs tube O I Q Dm.image j ∩ nativeMiddle Q Dm.image,
      ∀ᶠ y in 𝓝 x, a j y =
        BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ'
          (C j ((BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ'
            hρ').symm (ballChart Q Ψ y))))
    (endOff : ∀ j, ∀ x ∈ nativeCuspEnd F i ν hs tube O I Q Dm.image j,
      x ∉ nativeMiddle Q Dm.image → 1 < ‖a j x‖)
    (sepA : Disjoint (a false '' nativeCuspEnd F i ν hs tube O I Q Dm.image false)
      (a true '' nativeCuspEnd F i ν hs tube O I Q Dm.image true)) :
    letI := A.chartedSpace
    (∀ j, ∀ x ∈ nativeCuspEnd F i ν hs tube O I Q Dm.image j,
      ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,V) ∞ (a j) x) →
    (∀ j, ∀ x ∈ nativeCuspEnd F i ν hs tube O I Q Dm.image j,
      Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,V) (a j) x)) →
    ∃ g : Q.Bridge → V, ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,V) ∞ g ∧ Injective g ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,V) g x)) ∧
      (∀ j, ∀ x ∈ nativeCuspEnd F i ν hs tube O I Q Dm.image j, g x = a j x) ∧
      range g = a false '' nativeCuspEnd F i ν hs tube O I Q Dm.image false ∪
        closedBall (0:V) 1 ∪ a true '' nativeCuspEnd F i ν hs tube O I Q Dm.image true := by
  let := A.chartedSpace
  intro sa ra
  obtain ⟨g,sg,inj,reg,onA,-,rng⟩ := BridgeSpine.DiskTube.glue_ball_middle
    (T := nativeMiddle Q Dm.image)
    (A := fun j => nativeCuspEnd F i ν hs tube O I Q Dm.image j)
    (b := ballChart Q Ψ) (a := a) B.closed_middle B.closed_end B.cover B.apart
    (fun x _ => (contMDiff_ballChart A) x) sa
    (fun x _ => ballChart_regular A x) ra B.injOn_middle ia B.ball
    (fun j => BridgeSpine.TubeFaces.facePole pole₀ j) (ρ := fun _ => ρ') (fun _ => hρ')
    hN hFN hNs sepN cut hU hFU hC hfix hpos transition endOff sepA
  exact ⟨g,sg,inj,reg,onA,rng⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeBallChart.glue] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeBallChart.glue

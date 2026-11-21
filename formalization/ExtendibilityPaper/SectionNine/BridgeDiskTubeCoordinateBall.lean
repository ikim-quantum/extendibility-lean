import ExtendibilityPaper.SectionNine.BridgeDiskTubeCoordinateMiddle
import ExtendibilityPaper.SectionNine.BridgeCapTubeFacesCollar

/-! The cap-and-glue criterion for a middle piece parametrized by the round
ball.

The middle piece `T` of the source has a chart `b` whose image is the closed
unit ball. This is the form in which a smooth middle disk of a tube is
given after `straighten_face_pair_caps`: its two contact faces lie in two
caps of the unit sphere. The flat coordinates at face `i` are the polar
collar `polarCollar (q i) (ρ i)` of the ball over the stereographic chart at
the pole `q i`, so the face is in the closed unit disk of the zero section
and the ball is the nonpositive side. That the ball fills its side is
automatic.

The two ends have arbitrary charts `a i`, related to `b` near the faces by
transitions in polar coordinates which fix the sphere pointwise there and
have positive radial derivative. An end point off the middle is sent
outside the ball. The source then has one injective immersion which is the
end chart on each closed end and whose image is the closed unit ball
together with the two end images. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
variable {m : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-- The polar collar has radius one plus its level. -/
theorem norm_polarCollar (q : Sph) {ρ : ℝ} (hρ : 0 < ρ) {p : P} (hp : -1 < p.1) :
    ‖polarCollar q ρ hρ p‖ = 1 + p.1 := by
  rw [polarCollar_apply,norm_smul,Real.norm_of_nonneg (by linarith),
    mem_sphere_zero_iff_norm.mp ((chartAt E q).symm (ρ • p.2)).property,mul_one]

/-- The cap-and-glue criterion for a middle piece whose chart image is the
closed unit ball, with the polar collars of the ball as flat coordinates at
the two contact faces. -/
theorem glue_ball_middle {T : Set M} {A : Bool → Set M} (closedT : IsClosed T)
    (closedA : ∀ i, IsClosed (A i)) (cover : ∀ x, x ∈ T ∨ ∃ i, x ∈ A i)
    (apart : Disjoint (A false) (A true)) {b : M → V} {a : Bool → M → V}
    (sb : ∀ x ∈ T, ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,V) ∞ b x)
    (sa : ∀ i, ∀ x ∈ A i, ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,V) ∞ (a i) x)
    (rb : ∀ x ∈ T, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,V) b x))
    (ra : ∀ i, ∀ x ∈ A i, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,V) (a i) x))
    (ib : InjOn b T) (ia : ∀ i, InjOn (a i) (A i))
    (ball : b '' T = closedBall (0:V) 1)
    (q : Bool → Sph) {ρ : Bool → ℝ} (hρ : ∀ i, 0 < ρ i)
    {N : Bool → Set P} (hN : ∀ i, IsOpen (N i))
    (hFN : ∀ i, ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ N i)
    (hNs : ∀ i, ∀ p ∈ N i, -1 < p.1)
    (sepN : Disjoint (polarCollar (q false) (ρ false) (hρ false) '' N false)
      (polarCollar (q true) (ρ true) (hρ true) '' N true))
    (cut : ∀ i, ∀ x ∈ A i ∩ T, ∃ y ∈ closedBall (0:E) 1,
      b x = polarCollar (q i) (ρ i) (hρ i) (0,y))
    {U : Bool → Set P} (hU : ∀ i, IsOpen (U i))
    (hFU : ∀ i, ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U i)
    {C : Bool → P → P} (hC : ∀ i, ContDiffOn ℝ ∞ (C i) (U i))
    (hfix : ∀ i, ∀ x : E, ((0:ℝ),x) ∈ U i → C i (0,x) = (0,x))
    (hpos : ∀ i, ∀ x ∈ closedBall (0:E) 1, 0 < (fderiv ℝ (C i) (0,x) (1,0)).1)
    (transition : ∀ i, ∀ x ∈ A i ∩ T, ∀ᶠ y in 𝓝 x,
      a i y = polarCollar (q i) (ρ i) (hρ i)
        (C i ((polarCollar (q i) (ρ i) (hρ i)).symm (b y))))
    (endOff : ∀ i, ∀ x ∈ A i, x ∉ T → 1 < ‖a i x‖)
    (sepA : Disjoint (a false '' A false) (a true '' A true)) :
    ∃ j : M → V, ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,V) ∞ j ∧ Injective j ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,V) j x)) ∧
      (∀ i, ∀ x ∈ A i, j x = a i x) ∧
      (∀ x ∈ T, (∀ i, b x ∉ polarCollar (q i) (ρ i) (hρ i) '' N i) → j x = b x) ∧
      range j = a false '' A false ∪ closedBall (0:V) 1 ∪ a true '' A true := by
  let χ (i : Bool) : OpenPartialHomeomorph P V := polarCollar (q i) (ρ i) (hρ i)
  have src (i : Bool) (p : P) (hp : -1 < p.1) : p ∈ (χ i).source := ⟨hp,mem_univ _⟩
  have lvl (i : Bool) (p : P) (hp : p ∈ (χ i).source) : -1 < p.1 := hp.1
  obtain ⟨j,sj,inj,reg,onA,onT,rng⟩ := glue_face_matched_middle closedT closedA cover apart
    sb sa rb ra ib ia χ (fun i => (contDiff_polarCollar (q i) (hρ i)).contDiffOn)
    (fun i => contDiffOn_polarCollar_symm (q i) (hρ i)) hN hFN
    (fun i p hp => src i p (hNs i p hp)) sepN
    (fun i x hx => by
      obtain ⟨y,hy,eq⟩ := cut i x hx
      exact ⟨(0,y),⟨rfl,hy⟩,eq⟩)
    (fun i p hp inB => by
      rw [ball,mem_closedBall_zero_iff,norm_polarCollar (q i) (hρ i) (lvl i p hp)] at inB
      linarith)
    (fun i p hp neg => by
      rw [ball,mem_closedBall_zero_iff,norm_polarCollar (q i) (hρ i) (hNs i p hp)]
      linarith)
    hU hFU hC hfix hpos transition
    (fun i x hx out inB => by
      rw [ball,mem_closedBall_zero_iff] at inB
      linarith [endOff i x hx out])
    sepA
  exact ⟨j,sj,inj,reg,onA,onT,by rw [rng,ball]⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.norm_polarCollar,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.glue_ball_middle] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.glue_ball_middle

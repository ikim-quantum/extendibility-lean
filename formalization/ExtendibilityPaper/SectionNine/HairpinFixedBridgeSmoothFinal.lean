import ExtendibilityPaper.SectionNine.HairpinFixedBridgeSmoothTame
import ExtendibilityPaper.SectionNine.HairpinFixedBridgeJoined

/-! One fixed shape carrying both structures. The same normalized shape has
the buffered material realized in every joined long-arm and shortening
source, and has width at most one, so that it carries the smooth tame
normalized bridge of `BridgeShape.exists_tame_bridge_point`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry MovingAnnuli SectionEight
open ImmersedConstraints Set Metric Topology Real
universe u

/-- The shape of the buffered bridge material may be taken of width at
most one. Every statement about the smooth tame bridge then applies to
this same shape. -/
theorem exists_fixed_smooth_bridge_shape (d : ℕ) :
    ∃ (S : BridgeShape d) (η : ℝ) (hη : 0<η), S.w≤1 ∧
      (∀ b∈S.window, ∃ σ : C(closedBall (S.shapeMap b) η,S.Material),
        (∀ p, S.shapeMap (σ p)=p.val) ∧ σ ⟨S.shapeMap b,mem_closedBall_self hη.le⟩=b) ∧
      ∀ ρ Wmin : ℝ, ∃ M : PhysicalModel.{u} d, Wmin≤M.W ∧ 2*ρ≤(4*M.W)*η ∧ M.K=S.K ∧
        M.rad=(4*M.W)*S.q ∧
        ∀ {len : ℝ} (hl : 0≤len)
          (F : UniformFinger d M.R M.ε (terminalLength (4*M.W) M.K len)
            (terminalLength_nonneg (mul_pos (by norm_num) M.positive) M.bound hl))
          (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)),
          Nonempty (BridgeRealization S (mul_pos (by norm_num) M.positive) M.bound hl F H
            M.templateBound M.separated M.epsilon_pos.le (advance_bounds d).1.le) := by
  obtain ⟨S,hw,physical⟩ := exists_bridgeShape.{u} d (wmax:=1) one_pos
  obtain ⟨η,hη,hbuf⟩ := S.exists_window_buffer
  refine ⟨S,η,hη,hw,hbuf,?_⟩
  intro ρ Wmin
  obtain ⟨M,hW,hMK,hMq⟩ := physical (max Wmin (ρ/(2*η)))
  have hρ : 2*ρ≤(4*M.W)*η := by
    have h := (div_le_iff₀ (by positivity : 0<2*η)).mp ((le_max_right _ _).trans hW)
    nlinarith [M.positive,hη]
  refine ⟨M,(le_max_left _ _).trans hW,hρ,hMK,hMq,?_⟩
  intro len hl F H
  exact exists_bridgeRealization S _ M.bound hl F H M.templateBound M.separated M.epsilon_pos.le
    (advance_bounds d).1.le (by linarith [M.wide,(advance_bounds d).2]) hMK hMq

end ExtendibilityPaper.SectionNine.HairpinJoin
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinJoin.exists_fixed_smooth_bridge_shape] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

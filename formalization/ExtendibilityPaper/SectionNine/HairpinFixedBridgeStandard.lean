import ExtendibilityPaper.SectionNine.HairpinFixedBridgeJoined
import ExtendibilityPaper.Quantum.ImmersedSourceConsistency

/-! The fixed material bridge in the joined long-arm and shortening source.
One shape, one compact material and one positive collar width are chosen
before the scale. At every large scale and every arm length the material
is a closed embedded sub-source of the joined source. Every lifted ball of
the prescribed radius through a bridge point stays inside it, and local
consistency restricts to it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder Geometry MovingAnnuli SectionEight
open ImmersedConstraints Set Metric Topology Real
variable {d : ℕ} {S : BridgeShape d} {R ε s K len r c : ℝ}
variable {hs : 0<s} {hK : 1≤K} {hl : 0≤len}
variable {F : UniformFinger d R ε (terminalLength s K len) (terminalLength_nonneg hs hK hl)}
variable {H : AmbientSpinSystem (Hairpin.Ambient d)}
variable {hb : ∀ x : RoundAnnulus.Source (d+2), ‖(template d).map x‖≤K}
variable {hsep : s*(K+2)<r} {hε : 0≤ε} {hc : 0≤c}
local notation "Src" => retainedSource hs hK hl F (r:=r) H
local notation "Arms" => retainedArms hs hK hl F (r:=r)
local notation "Tube" => Retraction.finalTube d r (s/4) c
local notation "injQ" => retained_injOn hs hK hl F H hb hsep hε
local notation "lft" => toProximal Src Arms Tube (s/16) (3*s/16)
local notation "rgt" => toDistal Src Arms Tube (s/16) (3*s/16) injQ
local notation "joined" => terminalJoinedSource hs hK hl F H hb hsep hε hc

variable (hs hK hl F H hb hsep hε) in
/-- The joined material is Hausdorff: both cuts are closed embeddings. -/
theorem terminalJoined_t2 (hc : 0≤c) : T2Space (Glued lft rgt) := by
  let : CompactSpace (retained hs hK hl F r) := isCompact_iff_compactSpace.mp (retained_compact hs hK hl F)
  have hQ := retainedArms_closed hs hK hl F (r:=r)
  have hT := finalTube_compact (d:=d) r (s/4) c hc
  exact Glued.hausdorff lft rgt (proximal_closedEmbedding Src hQ hT) (distal_closedEmbedding Src hQ hT injQ)

namespace BridgeRealization
variable (B : BridgeRealization S hs hK hl F H hb hsep hε hc)

theorem isClosedEmbedding : IsClosedEmbedding B.map :=
  let := terminalJoined_t2 hs hK hl F H hb hsep hε hc
  B.continuous.isClosedEmbedding B.injective

/-- The dilated bridge material as an occurrence source in its own right.
Local injectivity is inherited from the joined source. -/
def source : Source H S.Material where
  map b := s • S.shapeMap b
  continuous_map := S.continuous_shapeMap.const_smul s
  locally_injective := by
    intro b
    obtain ⟨U,hU,hbU,hi⟩ := (joined).locally_injective (B.map b)
    exact ⟨B.map ⁻¹' U,hU.preimage B.continuous,hbU,fun a ha e he h =>
      B.injective (hi ha he (by rw [B.physical,B.physical]; exact h))⟩

@[simp] theorem source_map (b : S.Material) : B.source.map b=s • S.shapeMap b := rfl

/-- The embedding of sources, preserving every physical position. -/
def sourceEmbedding :
    letI := terminalJoined_compact hs hK hl F H hb hsep hε hc
    SourceEmbedding B.source joined :=
  letI := terminalJoined_compact hs hK hl F H hb hsep hε hc
  ⟨B.map,B.injective,B.physical⟩

/-- Any locally consistent state of the joined source restricts to a
locally consistent state on the fixed bridge material, on every window. -/
theorem consistent_restrict {U : Set (Hairpin.Ambient d)} {D ρ : ℝ} (data : BallDataOn H U D)
    (hρ : ρ≤D) (V : Set S.Material) :
    letI := terminalJoined_compact hs hK hl F H hb hsep hε hc
    ∀ τ : (joined).RegionState (B.map '' V), IsConsistentOn joined data (B.map '' V) ρ hρ τ →
      IsConsistentOn B.source data V ρ hρ ((B.sourceEmbedding.fromTarget V).mapState τ) := by
  let := terminalJoined_compact hs hK hl F H hb hsep hε hc
  intro τ hτ
  exact (B.sourceEmbedding.isConsistentOn_fromTarget_iff B.isClosedEmbedding.isEmbedding data V hρ τ).mp hτ

/-- A normalized collar section dilates to a section of the joined source,
through the image of the same material point and inside the embedded
bridge material. -/
theorem exists_ball_section {η : ℝ} (hη : 0<η) {b : S.Material}
    (σ : C(closedBall (S.shapeMap b) η,S.Material)) (hσ : ∀ p, S.shapeMap (σ p)=p.val)
    (hσb : σ ⟨S.shapeMap b,mem_closedBall_self hη.le⟩=b) {ρ : ℝ} (hρ : ρ≤s*η) :
    ∃ τ : C(closedBall (s • S.shapeMap b) ρ,Glued lft rgt), (∀ p, (joined).map (τ p)=p.val) ∧
      (∀ p, τ p∈range B.map) ∧ ∀ h₀ : 0≤ρ, τ ⟨s • S.shapeMap b,mem_closedBall_self h₀⟩=B.map b := by
  have hin (p : closedBall (s • S.shapeMap b) ρ) : s⁻¹ • p.val∈closedBall (S.shapeMap b) η := by
    have h := mem_closedBall.mp p.property
    have eq : S.shapeMap b=s⁻¹ • (s • S.shapeMap b) := by rw [smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
    rw [mem_closedBall]
    nth_rewrite 2 [eq]
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    rw [inv_mul_le_iff₀ hs]
    linarith
  let m : closedBall (s • S.shapeMap b) ρ → closedBall (S.shapeMap b) η := fun p => ⟨s⁻¹ • p.val,hin p⟩
  have hm : Continuous m := (continuous_subtype_val.const_smul s⁻¹).subtype_mk _
  refine ⟨⟨fun p => B.map (σ (m p)),B.continuous.comp (σ.continuous.comp hm)⟩,?_,fun p => ⟨_,rfl⟩,?_⟩
  · intro p
    change (joined).map (B.map (σ (m p)))=p.val
    rw [B.physical,hσ]
    change s • (s⁻¹ • p.val)=p.val
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  · intro h₀
    change B.map (σ (m _))=B.map b
    congr 1
    refine (congrArg σ (Subtype.ext ?_)).trans hσb
    change s⁻¹ • (s • S.shapeMap b)=S.shapeMap b
    rw [smul_smul,inv_mul_cancel₀ hs.ne',one_smul]

/-- The entire buffered collar. A lifted ball of the joined source that
passes through a point of the bridge is contained in the embedded bridge
material, as soon as its diameter is at most the dilated collar width. -/
theorem patch_subset_range {η : ℝ} (hη : 0<η) {b : S.Material}
    (σ : C(closedBall (S.shapeMap b) η,S.Material)) (hσ : ∀ p, S.shapeMap (σ p)=p.val)
    (hσb : σ ⟨S.shapeMap b,mem_closedBall_self hη.le⟩=b) {ρ : ℝ} (hρ : 2*ρ≤s*η)
    {center : Hairpin.Ambient d} (β : BallSection joined center ρ) (hb' : B.map b∈β.patch) :
    β.patch ⊆ range B.map := by
  have := terminalJoined_t2 hs hK hl F H hb hsep hε hc
  obtain ⟨x₀,hx₀⟩ := hb'
  have hx₀v : x₀.val=s • S.shapeMap b := by
    rw [←β.right_inverse x₀,hx₀,B.physical]
  have hρ₀ : 0<ρ := lt_of_le_of_lt dist_nonneg (mem_ball.mp x₀.property)
  obtain ⟨τ,hτ,hτr,hτb⟩ := B.exists_ball_section hη σ hσ hσb hρ
  have hin (p : ball center ρ) : p.val∈closedBall (s • S.shapeMap b) (2*ρ) := by
    rw [mem_closedBall,←hx₀v]
    linarith [dist_triangle p.val center x₀.val,mem_ball.mp p.property,mem_ball'.mp x₀.property]
  let m : ball center ρ → closedBall (s • S.shapeMap b) (2*ρ) := fun p => ⟨p.val,hin p⟩
  have hm : Continuous m := continuous_subtype_val.subtype_mk _
  have : PreconnectedSpace (ball center ρ) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball center ρ).isPreconnected
  have eq : β.section=fun p => τ (m p) := by
    apply (T2Space.isSeparatedMap (joined).map).eq_of_comp_eq (joined).locally_injective
      β.continuous_section (τ.continuous.comp hm) _ x₀
    · rw [hx₀,←hτb (by linarith)]
      congr 1
      exact Subtype.ext hx₀v.symm
    · funext p
      change (joined).map (β.section p)=(joined).map (τ (m p))
      rw [β.right_inverse,hτ]
  rintro _ ⟨p,rfl⟩
  rw [eq]
  exact hτr _

/-- Every reference query of the joined source whose branch meets the
bridge has its whole patch in the embedded bridge material. -/
theorem query_subset_range {η : ℝ} (hη : 0<η)
    (hbuf : ∀ b∈S.window, ∃ σ : C(closedBall (S.shapeMap b) η,S.Material),
      (∀ p, S.shapeMap (σ p)=p.val) ∧ σ ⟨S.shapeMap b,mem_closedBall_self hη.le⟩=b)
    {ρ D : ℝ} (hρ : 2*ρ≤s*η) (U : Set (Hairpin.Ambient d)) (V : Set (Glued lft rgt)) :
    letI := terminalJoined_compact hs hK hl F H hb hsep hε hc
    ∀ q : ReferenceQuery joined U V D ρ, (q.branch.patch ∩ B.map '' S.window).Nonempty →
      q.branch.patch ⊆ range B.map := by
  let := terminalJoined_compact hs hK hl F H hb hsep hε hc
  rintro q ⟨_,hq,b,hbw,rfl⟩
  obtain ⟨σ,hσ,hσb⟩ := hbuf b hbw
  exact B.patch_subset_range hη σ hσ hσb hρ q.branch hq

end BridgeRealization

universe u
/-- **The fixed standard bridge with its entire collar.** The shape `S`,
its compact material `S.Material` with normalized physical map `S.shapeMap`,
the bridge `S.window` and the collar width `η` are fixed first. Through
every bridge point the normalized map has a continuous section over the
whole closed `η`-ball. Then for any prescribed radius `ρ` and lower bound
on the width there is one physical model such that, for every arm length,
every uniform finger and every spin system, the material is realized in
the joined long-arm and shortening source by a single continuous injective
map which dilates the normalized physical map. -/
theorem exists_fixed_buffered_bridge_material (d : ℕ) :
    ∃ (S : BridgeShape d) (η : ℝ) (hη : 0<η),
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
  obtain ⟨S,_,physical⟩ := exists_bridgeShape.{u} d (wmax:=1) one_pos
  obtain ⟨η,hη,hbuf⟩ := S.exists_window_buffer
  refine ⟨S,η,hη,hbuf,?_⟩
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
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinJoin.exists_bridgeShape,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.collar_glued,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.exists_window_buffer,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.exists_bridgeRealization,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeRealization.consistent_restrict,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeRealization.patch_subset_range,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeRealization.query_subset_range,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.collar_image,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.shapeMap_window,
      ``ExtendibilityPaper.SectionNine.HairpinJoin.exists_fixed_buffered_bridge_material] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

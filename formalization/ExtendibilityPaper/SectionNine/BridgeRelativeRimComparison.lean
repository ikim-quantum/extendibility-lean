import ExtendibilityPaper.SectionNine.BridgeDiagonalRimFamilyGerm
import ExtendibilityPaper.SectionNine.BridgeSphericalCornerProfileDiagonal

/-! Comparison of an attachment's rounding with a groove on that
very attachment. The ambient change fixes both distal holes pointwise.
Its support lies in the unit normal disks of the two spherical rims. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open _root_.ExtendibilityPaper.Geometry SphericalCorner DiagonalCorner ReferenceFillet
namespace RelativeRim

variable {n : ℕ}
local notation "X" => ℝ × Ambient (n+1)
local notation "Y" => sphere (0 : Ambient (n+1)) 1 ⊕ sphere (0 : Ambient (n+1)) 1
local notation "D" => Ambient 2
attribute [local instance] SphericalCorner.finrankFact

/-- Description of the occupied set on the two rim charts in the
physical wall and cap coordinates. -/
structure Graph (Ω : Set X) where
  height : Y × ℝ → ℝ
  smooth : ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ height
  width : ℝ
  small : width ≤ 1/8
  support : ∀ y s, width ≤ |s| → height (y,s) = |s|
  size : ∀ y s, |s| ≤ width → |height (y,s)| ≤ 1/4
  inside : ∀ (y : Y) (z : D), ‖z‖ ≤ 1 →
    (chart n (y,z) ∈ Ω ↔ diagH z ≤ height (y,diagS z))
  outside : ∀ p ∉ chart n '' (univ ×ˢ closedBall (0:D) 1), p ∈ Ω ↔ p ∈ handleBody (n+1)

private def subgraph (B : Y × ℝ → ℝ) : Set (Y × D) := {p | diagH p.2 ≤ B (p.1,diagS p.2)}

private theorem changeToReference {Ω : Set X} (A : Graph Ω) :
    ∃ T : Diffeomorph ((𝓡 n).prod 𝓘(ℝ,D)) ((𝓡 n).prod 𝓘(ℝ,D)) (Y × D) (Y × D) ∞,
      (∀ p, 3/4 ≤ ‖p.2‖ → T p = p) ∧
      ∀ p, p ∈ subgraph A.height ↔ diagH (T p).2 ≤ refProfile (1/8) (diagS (T p).2) := by
  obtain ⟨T,-,fixed,still,cut⟩ := exists_rim_family_change A.smooth A.small A.support A.size
  exact ⟨T,fixed,fun p => by rw [still p]; exact (cut p).symm⟩

/-- Any two such occupied sets agree up to an ambient diffeomorphism
supported in the two chart disks. The profiles may differ on either rim. -/
theorem change {Ω Ω' : Set X} (A : Graph Ω) (B : Graph Ω') :
    ∃ H : X ≃ₘ[ℝ] X, H '' Ω = Ω' ∧
      ∀ p ∉ chart n '' (univ ×ˢ closedBall (0:D) 1), H p = p := by
  obtain ⟨T,fixedT,testT⟩ := changeToReference A
  obtain ⟨S,fixedS,testS⟩ := changeToReference B
  let E := T.trans S.symm
  let K := (univ : Set Y) ×ˢ closedBall (0:D) 1
  have unit : K ⊆ (chart n).source := fun _ h =>
    closedBall_subset_source ⟨h.1,closedBall_subset_closedBall (by norm_num) h.2⟩
  have fixed (p : Y × D) (hp : p ∉ K) : E p = p := by
    have far : 3/4 ≤ ‖p.2‖ := by
      by_contra! near
      exact hp ⟨mem_univ _,mem_closedBall_zero_iff.mpr (by linarith)⟩
    change S.symm (T p) = p
    rw [fixedT p far]
    exact S.injective ((S.apply_symm_apply p).trans (fixedS p far).symm)
  have stay (p : Y × D) (hp : p ∈ K) : E p ∈ K := by
    by_contra outside
    exact outside ((E.injective (fixed (E p) outside)).symm ▸ hp)
  have test (p : Y × D) : p ∈ subgraph A.height ↔ E p ∈ subgraph B.height := by
    rw [testT,testS]
    change _ ↔ diagH (S (S.symm (T p))).2 ≤ refProfile (1/8) (diagS (S (S.symm (T p))).2)
    rw [S.apply_symm_apply]
  obtain ⟨H,moves,off⟩ := exists_transplant_manifold_diffeomorph (chart n)
    contMDiffOn_chart contMDiffOn_chart_symm (isCompact_univ.prod (isCompact_closedBall (0:D) 1))
    unit E fixed
  have physical (x : X) : x ∈ Ω ↔ H x ∈ Ω' := by
    by_cases member : x ∈ chart n '' K
    · obtain ⟨p,hp,rfl⟩ := member
      rw [moves p (unit hp)]
      exact (A.inside p.1 p.2 (mem_closedBall_zero_iff.mp hp.2)).trans
        ((test p).trans (B.inside (E p).1 (E p).2 (mem_closedBall_zero_iff.mp (stay p hp).2)).symm)
    · rw [off x member]
      exact (A.outside x member).trans (B.outside x member).symm
  refine ⟨H,?_,off⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (physical x).mp hx
  · intro hy
    exact ⟨H.symm y,(physical _).mpr (by rwa [H.apply_symm_apply]),H.apply_symm_apply y⟩

/-- The ordinary subtractive groove gives the second graph in the
comparison, including the sign where the groove cuts into the tube. -/
def groove {δ : ℝ} (hδ : 0 < δ) (small : δ ≤ 1/2400) :
    Graph (ConcreteHandle.profileBody (n+1) δ (ConcreteHandle.grooveSq δ)) := by
  obtain ⟨smooth,half,support,size,-,-,-,-,inside,outside⟩ := groove_diagonal_data (n:=n) hδ small
  exact ⟨fun p => bodyGraph δ (ConcreteHandle.grooveSq δ) 1 p.2,
    smooth.contMDiff.comp contMDiff_snd,_,half,fun _ => support,fun _ => size,inside,outside⟩

/-- The comparison uses a reference groove on the given attachment, with
its entire rounding zone in any prescribed neighborhood of the rims.
The ambient map taking the material body to this rounding fixes the two
marked holes pointwise. -/
theorem changeToAttachment {F G : Bool → SmoothDiskEmbedding ((n+1)+1)}
    {charts : Bool → OpenPartialHomeomorph (ℝ × Ambient (n+1)) (Ambient ((n+1)+1))}
    {S : StandardAttachment F G charts} (round : S.Round) {Ω : Set X} (A : Graph Ω)
    {U : Set X} (openU : IsOpen U) (rims : attachingRims (n+1) ⊆ U) :
    ∃ (R : RimRounding S) (H : X ≃ₘ[ℝ] X), R.zone ⊆ U ∧ H '' Ω = R.capped ∧
      ∀ i, EqOn H id (S.placement i '' closedBall 0 (1/2)) := by
  obtain ⟨b,hb,chooseR⟩ := ConcreteHandle.profile_rounding_at_small_widths round
    ConcreteHandle.grooveSq (fun _ pos small => ConcreteHandle.grooveSq_profile pos small) openU rims
  let δ := min b (1/2400)
  have pos : 0 < δ := lt_min hb (by norm_num)
  obtain ⟨R,body,zone⟩ := chooseR δ pos (min_le_left _ _)
  obtain ⟨H,moves,off⟩ := change A (groove pos (min_le_right _ _))
  refine ⟨R,H,zone,moves.trans body.symm,?_⟩
  intro i x hx
  apply off
  intro inside
  have big := (S.holes_away i hx).1
  have inTwo : x ∈ chart n '' (univ ×ˢ closedBall (0:D) 2) :=
    image_mono (prod_mono_right (closedBall_subset_closedBall (by norm_num))) inside
  have window := (image_closedBall_two_subset inTwo).1
  change abs (abs x.1 - 3) ≤ 1/25 at window
  linarith [le_abs_self (|x.1|-3)]

/-- With the holes removed, the same change takes the given material to
the rounded handle and fixes the marked holes pointwise. A local defining
function transverse to the diagonal at each boundary point suffices. -/
theorem changePuncturedOfGerm {F G : Bool → SmoothDiskEmbedding ((n+1)+1)}
    {charts : Bool → OpenPartialHomeomorph (ℝ × Ambient (n+1)) (Ambient ((n+1)+1))}
    {S : StandardAttachment F G charts} (round : S.Round) {Ω : Set X} (closed : IsClosed Ω)
    {a : ℝ} (pos : 0 ≤ a) (small : a < 1/8)
    (raw : ∀ p ∉ chart n '' (univ ×ˢ diagCore a), p ∈ Ω ↔ p ∈ handleBody (n+1))
    (transverse : ∀ (y : Y) (z : D), z ∈ diagCore a → chart n (y,z) ∈ frontier Ω →
      ∃ φ : X → ℝ, ContDiffAt ℝ ∞ φ (chart n (y,z)) ∧
        (∀ᶠ p in 𝓝 (chart n (y,z)), p ∈ Ω ↔ φ p ≤ 0) ∧
        0 < deriv (fun t : ℝ => φ (chart n (y,z + t • diagUp))) 0)
    {U : Set X} (openU : IsOpen U) (rims : attachingRims (n+1) ⊆ U) :
    ∃ (R : RimRounding S) (H : X ≃ₘ[ℝ] X), R.zone ⊆ U ∧ H '' Ω = R.capped ∧
      H '' (Ω \ (interior (S.hole false) ∪ interior (S.hole true))) = R.body ∧
      ∀ i, EqOn H id (S.hole i) := by
  obtain ⟨B,sB,support,size,inside⟩ := exists_profile_of_transverse_germ (chart n)
    contMDiffOn_chart contMDiffOn_chart_symm closedBall_subset_source chart_raw pos small closed
    raw transverse
  have charted : Graph Ω := ⟨B,sB,1/8,le_rfl,support,size,inside,fun x hx =>
    raw x (fun h => hx (image_mono (prod_mono_right (diagCore_subset_unit small.le)) h))⟩
  obtain ⟨R,H,zone,cap,fix⟩ := changeToAttachment round charted openU rims
  have keep (i : Bool) : H '' interior (S.hole i) = interior (S.hole i) := by
    have h : EqOn H id (interior (S.hole i)) := (fix i).mono interior_subset
    exact h.image_eq.trans (image_id _)
  refine ⟨R,H,zone,cap,?_,fix⟩
  rw [image_sdiff (f:=⇑H) H.injective,cap,image_union,keep,keep]
  rfl

end RelativeRim
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RelativeRim.change,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RelativeRim.changeToAttachment,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RelativeRim.changePuncturedOfGerm] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RelativeRim.changePuncturedOfGerm

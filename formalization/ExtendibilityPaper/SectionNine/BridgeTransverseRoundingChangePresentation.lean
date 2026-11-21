import ExtendibilityPaper.SectionNine.BridgeTransverseRoundingChangeReference
import ExtendibilityPaper.SectionNine.BridgeHandleUnmarkedRecognition

/-! The unmarked two-holed disk from a corner smoothing in its own collar.

The capped body of a standard handle presentation is tested in a flow box
at the two rims. At each frontier point of the capped body in the box the
derivative of a local defining function along the fibre direction is
positive. The fibre direction is outward for the wall and cap functions.
The capped body agrees with the capped handle off a compact part of the
box which contains the rim zone. The fibre direction need not be radial in
the handle chart and no radial test is made on the capped body. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {f : ImmersedRegion (m+1) M N}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

namespace StandardHandlePresentation

/-- The capped body is a disk when it is transverse to an admissible flow
box at the rims. The identification with the reference body is supported
in the box, so it is the identity off the rim bands, in particular on the
two labeled holes. The disk realization of the reference body is global. -/
theorem disk_of_flow_box [NeZero m] [T2Space M] [CompactSpace M]
    (A : StandardHandlePresentation f) {σ : ℝ} (hσ : 0<σ) (small : σ ≤ 1/8)
    (κ : OpenPartialHomeomorph (Y × ℝ) P) (sκ : ContDiffOn ℝ ∞ κ κ.source)
    (sκ' : ContDiffOn ℝ ∞ κ.symm κ.target) {Γ : Set Y} (openΓ : IsOpen Γ) {lo hi : ℝ}
    (box : Γ ×ˢ Ioo lo hi⊆κ.source)
    (band : ∀ z∈Γ ×ˢ Ioo lo hi, abs (|(κ z).1|-3)<2*σ)
    (admissible : ∀ z∈Γ ×ˢ Ioo lo hi, 0<fderiv ℝ wallFun (κ z) (fderiv ℝ κ z (0,1)) ∧
      0<fderiv ℝ capFun (κ z) (fderiv ℝ κ z (0,1)))
    {C : Set Y} (compactC : IsCompact C) (subC : C⊆Γ) {lo' hi' : ℝ} (hlo : lo<lo')
    (hmid : lo' ≤ hi') (hhi : hi'<hi)
    (rim : ∀ q : P, abs (|q.1|-3)<σ → abs (‖q.2‖^2-1) ≤ 3*σ → q∈κ '' (C ×ˢ Icc lo' hi'))
    (sign : ∀ y∈Γ, ∀ τ∈Ioo lo hi, κ (y,τ)∈frontier A.cappedBody → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ (κ (y,τ)) ∧ (∀ᶠ q in 𝓝 (κ (y,τ)), (q∈A.cappedBody ↔ φ q≤0)) ∧
        0<fderiv ℝ φ (κ (y,τ)) (fderiv ℝ κ (y,τ) (0,1)))
    (start : ∀ y∈Γ, ∃ τ∈Ioo lo lo', κ (y,τ)∈A.cappedBody)
    (finish : ∀ y∈Γ, ∃ τ∈Ioo hi' hi, κ (y,τ)∉A.cappedBody)
    (agree : ∀ p, p∉κ '' (C ×ˢ Icc lo' hi') → (p∈A.cappedBody ↔ p∈handleBody m)) :
    ∃ (H : P ≃ₘ[ℝ] P) (Z : V ≃ₘ[ℝ] P), (∀ p : P, 2*σ ≤ abs (|p.1|-3) → H p=p) ∧
      H '' A.cappedBody=referenceBody m σ ∧ Z '' closedBall 0 1=referenceBody m σ ∧
      (Z.trans H.symm) '' closedBall 0 1=A.cappedBody := by
  obtain ⟨H,K,Z,-,-,-,off,image,disk,body⟩ := disk_of_admissible_flow_box hσ small κ sκ sκ'
    openΓ box band admissible compactC subC hlo hmid hhi rim A.compact_cappedBody.isClosed
    sign start finish agree
  exact ⟨H,Z,off,image,disk,body⟩

/-- The unmarked two-holed disk presentation of the source from a corner
smoothing which is transverse to an admissible flow box at the rims. -/
theorem puncturedPresentation_of_flow_box [NeZero m] [T2Space M] [CompactSpace M]
    (A : StandardHandlePresentation f) {σ : ℝ} (hσ : 0<σ) (small : σ ≤ 1/8)
    (κ : OpenPartialHomeomorph (Y × ℝ) P) (sκ : ContDiffOn ℝ ∞ κ κ.source)
    (sκ' : ContDiffOn ℝ ∞ κ.symm κ.target) {Γ : Set Y} (openΓ : IsOpen Γ) {lo hi : ℝ}
    (box : Γ ×ˢ Ioo lo hi⊆κ.source)
    (band : ∀ z∈Γ ×ˢ Ioo lo hi, abs (|(κ z).1|-3)<2*σ)
    (admissible : ∀ z∈Γ ×ˢ Ioo lo hi, 0<fderiv ℝ wallFun (κ z) (fderiv ℝ κ z (0,1)) ∧
      0<fderiv ℝ capFun (κ z) (fderiv ℝ κ z (0,1)))
    {C : Set Y} (compactC : IsCompact C) (subC : C⊆Γ) {lo' hi' : ℝ} (hlo : lo<lo')
    (hmid : lo' ≤ hi') (hhi : hi'<hi)
    (rim : ∀ q : P, abs (|q.1|-3)<σ → abs (‖q.2‖^2-1) ≤ 3*σ → q∈κ '' (C ×ˢ Icc lo' hi'))
    (sign : ∀ y∈Γ, ∀ τ∈Ioo lo hi, κ (y,τ)∈frontier A.cappedBody → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ (κ (y,τ)) ∧ (∀ᶠ q in 𝓝 (κ (y,τ)), (q∈A.cappedBody ↔ φ q≤0)) ∧
        0<fderiv ℝ φ (κ (y,τ)) (fderiv ℝ κ (y,τ) (0,1)))
    (start : ∀ y∈Γ, ∃ τ∈Ioo lo lo', κ (y,τ)∈A.cappedBody)
    (finish : ∀ y∈Γ, ∃ τ∈Ioo hi' hi, κ (y,τ)∉A.cappedBody)
    (agree : ∀ p, p∉κ '' (C ×ˢ Icc lo' hi') → (p∈A.cappedBody ↔ p∈handleBody m)) :
    Nonempty (PuncturedPresentation (m+1) M N) := by
  obtain ⟨H,Z,-,-,-,body⟩ := A.disk_of_flow_box hσ small κ sκ sκ' openΓ box band admissible
    compactC subC hlo hmid hhi rim sign start finish agree
  exact A.puncturedPresentation_of_disk ⟨Z.trans H.symm,body⟩

end StandardHandlePresentation
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.disk_of_flow_box,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_flow_box] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_flow_box

import ExtendibilityPaper.SectionNine.BridgeHandleUnmarkedRecognitionRim
import ExtendibilityPaper.SectionNine.BridgeUnmarkedFilledDeformation

/-! Lemma 9.4 at the original radius for two bridges given by standard
handle presentations.

The unmarked source presentations of `unmarked_filled_bridge_deformation`
are derived from the handle attachments. The marked annular ends which
carry the physical outer fillings are separate data. No relation between
them and the annular pieces of the handle presentations is imposed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame
variable {m : ℕ} [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N] [IsManifold (𝓡∂ (m+1)) ∞ M]
  [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (m+1)) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient ((m+1)-1)) N'] [IsManifold (𝓡∂ (m+1)) ∞ M']
  [IsManifold (𝓡 ((m+1)-1)) ∞ N'] [CompactSpace M'] [T2Space M']
variable {b : SmoothBoundary (m+1) M N} {b' : SmoothBoundary (m+1) M' N'} {R δ : ℝ}

/-- The whole-bridge deformation at the original tame radius and clearance
for two bridges whose sources have standard handle presentations with disk
capped bodies. -/
theorem handle_presented_bridge_deformation (p : Point b R) (q : Point b' R)
    (A : CapHandle.StandardHandlePresentation p.f) (A' : CapHandle.StandardHandlePresentation q.f)
    (disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=A.cappedBody)
    (disk' : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=A'.cappedBody)
    (a : Bool → MarkedAnnularEnd p.f) (c : Bool → MarkedAnnularEnd q.f)
    (apart : Disjoint (a false).source (a true).source) (apart' : Disjoint (c false).source (c true).source)
    (near : ∀ i n, (a i).mark (n,1)∈interior (a i).source)
    (near' : ∀ i n, (c i).mark (n,1)∈interior (c i).source)
    (tame : ∀ i, (a i).outer.toImmersedRegion.IsTame R) (tame' : ∀ i, (c i).outer.toImmersedRegion.IsTame R)
    (pos : 0≤δ) (gap : ∀ x∈(a false).outer.image, ∀ y∈(a true).outer.image, δ≤dist x y)
    (gap' : ∀ x∈(c false).outer.image, ∀ y∈(c true).outer.image, δ≤dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary (m+1) → N),
      (∀ i, range (labels i)=b.inclusion ⁻¹' (a i).outerSource) ∧
      (∀ i, e.boundary '' range (labels i)=b'.inclusion ⁻¹' (c i).outerSource) ∧
      FilledOuterConnection labels δ p (e.point q) := by
  obtain ⟨P⟩ := A.puncturedPresentation_of_disk disk
  obtain ⟨Q⟩ := A'.puncturedPresentation_of_disk disk'
  have hd : 2 ≤ m+1 := by have := NeZero.pos m; omega
  exact unmarked_filled_bridge_deformation hd p q P Q a c apart apart' near near' tame tame' pos gap gap'

/-- The same deformation from the local tests on the free boundaries of
the two tubes at their rim heights. -/
theorem rim_transversal_bridge_deformation (p : Point b R) (q : Point b' R)
    (A : CapHandle.StandardHandlePresentation p.f) (A' : CapHandle.StandardHandlePresentation q.f)
    {ε ε' : ℝ} (hε : 0<ε) (small : ε≤1/16) (hε' : 0<ε') (small' : ε'≤1/16)
    (tubeFull : ∀ z∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, (|z.1|≤1-ε ∨ ‖z.2‖≤1-ε) →
      z∈A.attachment.coord '' A.attachment.tube)
    (tubeFull' : ∀ z∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, (|z.1|≤1-ε' ∨ ‖z.2‖≤1-ε') →
      z∈A'.attachment.coord '' A'.attachment.tube)
    (transverse : ∀ t x, 3-8*ε < |t| → |t|≤3 → (t,x)∈frontier A.cappedBody →
      ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ z in 𝓝 (t,x), (z∈A.cappedBody ↔ φ z≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x)
    (transverse' : ∀ t x, 3-8*ε' < |t| → |t|≤3 → (t,x)∈frontier A'.cappedBody →
      ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ z in 𝓝 (t,x), (z∈A'.cappedBody ↔ φ z≤0)) ∧ 0<fderiv ℝ (fun y => φ (t,y)) x x)
    (a : Bool → MarkedAnnularEnd p.f) (c : Bool → MarkedAnnularEnd q.f)
    (apart : Disjoint (a false).source (a true).source) (apart' : Disjoint (c false).source (c true).source)
    (near : ∀ i n, (a i).mark (n,1)∈interior (a i).source)
    (near' : ∀ i n, (c i).mark (n,1)∈interior (c i).source)
    (tame : ∀ i, (a i).outer.toImmersedRegion.IsTame R) (tame' : ∀ i, (c i).outer.toImmersedRegion.IsTame R)
    (pos : 0≤δ) (gap : ∀ x∈(a false).outer.image, ∀ y∈(a true).outer.image, δ≤dist x y)
    (gap' : ∀ x∈(c false).outer.image, ∀ y∈(c true).outer.image, δ≤dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary (m+1) → N),
      (∀ i, range (labels i)=b.inclusion ⁻¹' (a i).outerSource) ∧
      (∀ i, e.boundary '' range (labels i)=b'.inclusion ⁻¹' (c i).outerSource) ∧
      FilledOuterConnection labels δ p (e.point q) :=
  handle_presented_bridge_deformation p q A A'
    (A.disk_of_rim_transversal hε small tubeFull transverse)
    (A'.disk_of_rim_transversal hε' small' tubeFull' transverse')
    a c apart apart' near near' tame tame' pos gap gap'

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.handle_presented_bridge_deformation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.rim_transversal_bridge_deformation] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.rim_transversal_bridge_deformation

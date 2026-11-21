import ExtendibilityPaper.SectionNine.BridgePhysicalAttachingFaceHeight
import ExtendibilityPaper.SectionNine.BridgeMaterialFootProjectionRadial

/-! A prescribed cut of a material bridge from the physical attaching disk
and the incidence of its free side with the material boundary. -/
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar
open ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut
variable {m : ℕ} [NeZero m] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (m+1-1)) N]
  [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 (m+1-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary (m+1) M N} {R : ℝ}
local notation "V" => Ambient (m+1)

theorem exists_recut_from_physical_attaching_disk (p : Point b R)
    {A : Set M} (hA : IsCompact A) (inj : InjOn p.f.map A) {F : Set V}
    (G : SmoothDiskEmbedding (m+1)) (shell : p.f.map '' A = F \ interior G.image)
    {s : ℝ} (tame : G.IsTameBoundary s) (nested : G.image ⊆ interior F)
    {u : RoundBall.Source m → V}
    (smooth : ContMDiff (𝓡∂ m) (𝓡 (m+1)) ∞ u) (one : Injective u)
    (regular : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 (m+1)) u x))
    (onSphere : range u ⊆ frontier G.image)
    (contact : ∀ x, (∃ n, b.inclusion n ∈ A ∧ p.f.map (b.inclusion n) = G.boundaryMap x) ↔
      x ∉ interior (G.boundaryMap ⁻¹' range u)) :
    ∃ (h : V → ℝ) (ρ : N → ℝ) (ε δ : ℝ), ContDiff ℝ ∞ h ∧ Continuous ρ ∧ 0 < ε ∧ 0 < δ ∧
      (∀ x, 0 < h (G.boundaryMap x) ↔ x ∈ interior (G.boundaryMap ⁻¹' range u)) ∧
      (∀ n, ρ n ≤ 0 ↔ b.inclusion n ∈ A ∧ p.f.map (b.inclusion n) ∈ frontier G.image) ∧
      (∀ n, ρ n ≤ δ → ρ n = h (rimFoot p G n) ∧ rimFoot p G n ∈ frontier G.image) ∧
      ∀ r w : ℝ, 0 < r → 0 < w → r + 2*w ≤ δ →
        ∃ (c : ℝ) (A' : Set M), 0 < c ∧ A ⊆ A' ∧
          (∀ n, ρ n ≤ δ → ∀ t ∈ Ico 0 ε, p.collar.chart (n,inwardHalf t) ∈ A' ↔
            -prescribedCut r w c ρ (rimHeight p G) n ≤ t) ∧
          (∀ n, ρ n ≤ δ → (prescribedCut r w c ρ (rimHeight p G) n = 0 ↔ ρ n = r) ∧
            (prescribedCut r w c ρ (rimHeight p G) n < 0 ↔ r < ρ n) ∧
            (0 < prescribedCut r w c ρ (rimHeight p G) n ↔ ρ n < r)) ∧
          (∀ n, ρ n ≤ r+w → prescribedCut r w c ρ (rimHeight p G) n = -c * rise ((ρ n-r)/w)) ∧
          (∀ n, r+2*w ≤ ρ n → prescribedCut r w c ρ (rimHeight p G) n = rimHeight p G n) := by
  obtain ⟨f,eq,sf,inf,rf⟩ := TubeFaces.physical_face_sphere_parameters G smooth one regular onSphere
  obtain ⟨h,_,sh,_,_,openFace,_,_,_⟩ := TubeFaces.physical_attaching_face_height G f sf inf rf
  have pre : G.boundaryMap ⁻¹' range u = range f := by
    rw [←eq,range_comp,preimage_image_eq _ G.boundaryMap_injective]
  have pos (x) : 0 < h (G.boundaryMap x) ↔ x ∈ interior (G.boundaryMap ⁻¹' range u) := by
    rw [pre,openFace]
    rfl
  have get (z : V) (hz : z ∈ frontier G.image) : ∃ x, G.boundaryMap x = z := by
    rwa [← G.boundaryMap_range_eq_frontier] at hz
  obtain ⟨ρ,ε,δ,cρ,e0,d0,sign,values,cuts⟩ :=
    exists_prescribed_recut_of_marked_face p hA inj G shell tame nested h sh.continuous.continuousOn
      (fun n hn onFace => by
        obtain ⟨x,hx⟩ := get _ onFace
        rw [←hx]
        exact le_of_not_gt fun hp => (contact x).mp ⟨n,hn,hx.symm⟩ ((pos x).mp hp))
      (fun z hz nonpos => by
        obtain ⟨x,rfl⟩ := get z hz
        exact (contact x).mpr (fun hi => (not_lt_of_ge nonpos) ((pos x).mpr hi)))
  exact ⟨h,ρ,ε,δ,sh,cρ,e0,d0,pos,sign,values,cuts⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.SectionNine.BridgeSpine.exists_recut_from_physical_attaching_disk do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "Unexpected axiom {ax}"

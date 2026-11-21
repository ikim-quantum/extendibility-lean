import ExtendibilityPaper.SectionNine.BridgeCapRimArcRounding
import ExtendibilityPaper.SectionNine.BridgeCapFreeArcEscape

/-! Rim roundings by arcs without the escape hypothesis.

`arc_rounding_correction`, `disk_of_arc_isotopy` and
`disk_of_arc_common_direction` assume that the first arc in every
transverse half-plane encloses nothing. By `escapes_of_regular_arc` this
holds for every regular embedded arc, so the hypothesis is removed. The
statements below are the three statements with that hypothesis deleted and
nothing else changed. The arc of each half-plane is treated by itself, so
nothing is chosen continuously in the direction of the half-plane. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace

namespace RimArc

section Polar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "P" => ℝ × E
local notation "T" => E × ℝ × ℝ

/-- The first arc of an isotopy of regular embedded arcs encloses nothing,
in every transverse half-plane. -/
theorem escape_of_arc_isotopy {γ : ℝ × E × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) {S : ℝ}
    (embedded : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → InjOn (fun s => γ (τ,θ,s)) (Icc (-S) S))
    (regular : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, velocity γ (τ,θ,s)≠0)
    (θ : E) (hθ : ‖θ‖=1) (q : ℝ × ℝ) (hq : q∉(fun s => γ (0,θ,s)) '' Icc (-S) S) :
    ∃ R : Set (ℝ × ℝ), IsPreconnected R ∧ q∈R ∧
      Disjoint R ((fun s => γ (0,θ,s)) '' Icc (-S) S) ∧ ¬ Bornology.IsBounded R :=
  escapes_of_regular_family smooth 0 θ (embedded 0 (left_mem_Icc.mpr zero_le_one) θ hθ)
    (regular 0 (left_mem_Icc.mpr zero_le_one) θ hθ) q hq

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- `arc_rounding_correction` without the escape hypothesis. -/
theorem arc_rounding_correction_free {γ : ℝ × E × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) {S : ℝ}
    (hS : 1≤S)
    (embedded : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → InjOn (fun s => γ (τ,θ,s)) (Icc (-S) S))
    (regular : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, velocity γ (τ,θ,s)≠0)
    (ends : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, 1 < |s| →
      γ (τ,θ,s)=γ (0,θ,s))
    {N : Set T} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-1:ℝ) 1, (θ,γ (τ,θ,s))∈N)
    (positive : ∀ q∈N, 0<q.2.2) {Ω₀ Ω₁ : Set P} {F : Set T} (compactF : IsCompact F)
    (FN : F⊆N)
    (agree : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, 0≤q.2 → (θ,q)∉F →
      ((q.1,q.2 • θ)∈Ω₁ ↔ (q.1,q.2 • θ)∈Ω₀))
    (front₀ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₀ θ) →
      ∃ s∈Icc (-S) S, γ (0,θ,s)=q)
    (front₁ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₁ θ) →
      ∃ s∈Icc (-S) S, γ (1,θ,s)=q)
    (in₀ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, γ (0,θ,s)∈slice Ω₀ θ)
    (in₁ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, γ (1,θ,s)∈slice Ω₁ θ) :
    ∃ (Θ : P ≃ₘ[ℝ] P) (K : Set T), Θ '' Ω₀=Ω₁ ∧ IsCompact K ∧ K⊆N ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x)) ∧
      ∀ (t : ℝ) (x : E), x≠0 → (dir x,t,‖x‖)∉K → Θ (t,x)=(t,x) :=
  arc_rounding_correction smooth hS embedded regular ends openN track positive compactF FN agree
    front₀ front₁ in₀ in₁ (escape_of_arc_isotopy smooth embedded regular)

end Polar

variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)
local notation "T" => Ambient m × ℝ × ℝ
variable [NeZero m]

/-- `disk_of_arc_isotopy` without the escape hypothesis. The first body is
a boundary-local rounding in the fixed coordinates, and the second body is
related to it by an isotopy of regular embedded arcs in the transverse
half-planes, fixed in the two end collars. Nothing else is assumed about
the arcs. -/
theorem disk_of_arc_isotopy_free (Ω₀ Ω₁ : Set P) (compact : IsCompact Ω₀) {δ : ℝ} (hd : 0<δ)
    (small : δ≤1/4)
    (outside : ∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω₀ ↔ (t,x)∈handleBody m))
    (center : ∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior Ω₀)
    (boundary : ∀ t x, abs (|t|-3)<2*δ → (t,x)∈frontier Ω₀ → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ (t,x) ∧ (∀ᶠ q in 𝓝 (t,x), (q∈Ω₀ ↔ φ q≤0)) ∧
      0<fderiv ℝ (fun y => φ (t,y)) x x)
    {γ : ℝ × E × ℝ → ℝ × ℝ} (smooth : ContDiff ℝ ∞ γ) {S : ℝ} (hS : 1≤S)
    (embedded : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → InjOn (fun s => γ (τ,θ,s)) (Icc (-S) S))
    (regular : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, velocity γ (τ,θ,s)≠0)
    (ends : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, 1 < |s| →
      γ (τ,θ,s)=γ (0,θ,s))
    {N : Set T} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-1:ℝ) 1, (θ,γ (τ,θ,s))∈N)
    (positive : ∀ q∈N, 0<q.2.2) (inBand : ∀ q∈N, abs (|q.2.1|-3)<δ)
    {F : Set T} (compactF : IsCompact F) (FN : F⊆N)
    (agree : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, 0≤q.2 → (θ,q)∉F →
      ((q.1,q.2 • θ)∈Ω₁ ↔ (q.1,q.2 • θ)∈Ω₀))
    (front₀ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₀ θ) →
      ∃ s∈Icc (-S) S, γ (0,θ,s)=q)
    (front₁ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₁ θ) →
      ∃ s∈Icc (-S) S, γ (1,θ,s)=q)
    (in₀ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, γ (0,θ,s)∈slice Ω₀ θ)
    (in₁ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, γ (1,θ,s)∈slice Ω₁ θ) :
    (∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1=Ω₁ ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m)) ∧
    IsCompact Ω₁ ∧ (∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω₁ ↔ (t,x)∈handleBody m)) ∧
    ∃ Θ : P ≃ₘ[ℝ] P, Θ '' Ω₀=Ω₁ ∧ (∀ t x, δ≤abs (|t|-3) → Θ (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x)) ∧
      ∀ q : P, abs (|q.1|-3)<2*δ → q∈frontier Ω₁ → ∃ φ : P → ℝ,
        ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ z in 𝓝 q, (z∈Ω₁ ↔ φ z≤0)) ∧
        0<fderiv ℝ φ q (fderiv ℝ Θ (Θ.symm q) (0,(Θ.symm q).2)) :=
  disk_of_arc_isotopy Ω₀ Ω₁ compact hd small outside center boundary smooth hS embedded regular
    ends openN track positive inBand compactF FN agree front₀ front₁ in₀ in₁
    (escape_of_arc_isotopy smooth embedded regular)

/-- `disk_of_arc_common_direction` without the escape hypothesis. -/
theorem disk_of_arc_common_direction_free (Ω₀ Ω₁ : Set P) (compact : IsCompact Ω₀) {δ : ℝ}
    (hd : 0<δ) (small : δ≤1/4)
    (outside : ∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω₀ ↔ (t,x)∈handleBody m))
    (center : ∀ t, abs (|t|-3)<2*δ → (t,(0:E))∈interior Ω₀)
    (boundary : ∀ t x, abs (|t|-3)<2*δ → (t,x)∈frontier Ω₀ → ∃ φ : P → ℝ,
      ContDiffAt ℝ ∞ φ (t,x) ∧ (∀ᶠ q in 𝓝 (t,x), (q∈Ω₀ ↔ φ q≤0)) ∧
      0<fderiv ℝ (fun y => φ (t,y)) x x)
    {α β : E × ℝ → ℝ × ℝ} (sα : ContDiff ℝ ∞ α) (sβ : ContDiff ℝ ∞ β) {S : ℝ} (hS : 1≤S)
    (direction : ∀ θ : E, ‖θ‖=1 → ∃ l : ℝ × ℝ →L[ℝ] ℝ, ∀ s∈Icc (-S) S,
      0<l (fderiv ℝ α (θ,s) (0,1)) ∧ 0<l (fderiv ℝ β (θ,s) (0,1)))
    (ends : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, 1 < |s| → α (θ,s)=β (θ,s))
    {N : Set T} (openN : IsOpen N)
    (track : ∀ τ∈Icc (0:ℝ) 1, ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-1:ℝ) 1,
      (θ,(1-τ) • α (θ,s)+τ • β (θ,s))∈N)
    (positive : ∀ q∈N, 0<q.2.2) (inBand : ∀ q∈N, abs (|q.2.1|-3)<δ)
    {F : Set T} (compactF : IsCompact F) (FN : F⊆N)
    (agree : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, 0≤q.2 → (θ,q)∉F →
      ((q.1,q.2 • θ)∈Ω₁ ↔ (q.1,q.2 • θ)∈Ω₀))
    (front₀ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₀ θ) →
      ∃ s∈Icc (-S) S, α (θ,s)=q)
    (front₁ : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, (θ,q)∈N → q∈frontier (slice Ω₁ θ) →
      ∃ s∈Icc (-S) S, β (θ,s)=q)
    (in₀ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, α (θ,s)∈slice Ω₀ θ)
    (in₁ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, β (θ,s)∈slice Ω₁ θ) :
    (∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1=Ω₁ ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m)) ∧
    IsCompact Ω₁ ∧ (∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω₁ ↔ (t,x)∈handleBody m)) ∧
    ∃ Θ : P ≃ₘ[ℝ] P, Θ '' Ω₀=Ω₁ ∧ (∀ t x, δ≤abs (|t|-3) → Θ (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → Θ (t,x)=(t,x)) ∧
      ∀ q : P, abs (|q.1|-3)<2*δ → q∈frontier Ω₁ → ∃ φ : P → ℝ,
        ContDiffAt ℝ ∞ φ q ∧ (∀ᶠ z in 𝓝 q, (z∈Ω₁ ↔ φ z≤0)) ∧
        0<fderiv ℝ φ q (fderiv ℝ Θ (Θ.symm q) (0,(Θ.symm q).2)) := by
  have step (τ : ℝ) (hτ : τ∈Icc (0:ℝ) 1) (θ : E) (hθ : ‖θ‖=1) :=
    segment_isotopy sα sβ (direction θ hθ) (ends θ hθ) hτ
  have zero (θ : E) : (fun s => segment α β (0,θ,s))=fun s => α (θ,s) :=
    funext fun s => segment_zero α β θ s
  refine disk_of_arc_common_direction Ω₀ Ω₁ compact hd small outside center boundary sα sβ hS
    direction ends openN track positive inBand compactF FN agree front₀ front₁ in₀ in₁
    fun θ hθ q hq => ?_
  rw [←zero θ] at hq ⊢
  exact escape_of_arc_isotopy (smooth_segment sα sβ) (fun τ hτ θ hθ => (step τ hτ θ hθ).1)
    (fun τ hτ θ hθ => (step τ hτ θ hθ).2.1) θ hθ q hq

end RimArc
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

import ExtendibilityPaper.SectionNine.BridgeCapRimArcPolar
import ExtendibilityPaper.SectionNine.BridgeCapRimIsotopyRounding

/-! Rim roundings by arcs: the original-to-corrected implication.

The first body is a boundary-local rounding of the capped handle in the
fixed coordinates. The second body is described only by arcs in the
transverse half-planes near the two rims, together with an isotopy of
regular embedded arcs from the arcs of the first body, or with a common
increasing direction in each half-plane, in which case no isotopy is given.
Then the second body is the image of the first under a diffeomorphism
supported in the seam bands and off the axis. It is a disk and passes the
derivative test in corrected coordinates, although its frontier may fold
over the fixed transverse rays. No map of the planes and no test direction
for the second body is supplied. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)
local notation "T" => Ambient m × ℝ × ℝ

namespace RimArc
variable [NeZero m]

/-- The original-to-corrected implication. The first body is a
boundary-local rounding in the fixed coordinates. The second body is
related to it by an isotopy of arcs in the transverse half-planes, as in
`arc_rounding_correction`, with the window inside the two seam bands. Then
the second body is the image of the first under a diffeomorphism supported
in the bands and off the axis. It is a disk with the same reference chart,
it agrees with the capped handle off the bands, and it passes the
derivative test in the corrected coordinates. No map of the planes and no
test direction for the second body is supplied. -/
theorem disk_of_arc_isotopy (Ω₀ Ω₁ : Set P) (compact : IsCompact Ω₀) {δ : ℝ} (hd : 0<δ)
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
    (in₁ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, γ (1,θ,s)∈slice Ω₁ θ)
    (escape : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, q∉(fun s => γ (0,θ,s)) '' Icc (-S) S →
      ∃ R : Set (ℝ × ℝ), IsPreconnected R ∧ q∈R ∧
        Disjoint R ((fun s => γ (0,θ,s)) '' Icc (-S) S) ∧ ¬ Bornology.IsBounded R) :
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
  obtain ⟨Θ,K,image,-,KN,⟨η,hη,axis⟩,fixed⟩ := arc_rounding_correction smooth hS embedded regular
    ends openN track positive compactF FN agree front₀ front₁ in₀ in₁ escape
  subst image
  have band (t : ℝ) (x : E) (far : δ≤abs (|t|-3)) : Θ (t,x)=(t,x) := by
    by_cases zero : x=0
    · subst zero
      exact axis t 0 (by rw [norm_zero]; exact hη.le)
    · exact fixed t x zero fun mem => (not_lt.mpr far) (inBand _ (KN mem))
  refine ⟨disk_of_supported_image Θ rfl band ⟨η,hη,axis⟩
    (disk_of_boundary_local_rounding Ω₀ compact hd small outside center boundary),
    compact.image Θ.continuous,fun t x far => ?_,Θ,rfl,band,⟨η,hη,axis⟩,
    corrected_boundary_of_image Θ hd band boundary⟩
  rw [←outside t x far]
  constructor
  · rintro ⟨y,hy,eq⟩
    have same : y=(t,x) := Θ.injective (eq.trans (band t x far).symm)
    exact same ▸ hy
  · intro h
    exact ⟨(t,x),h,band t x far⟩

/-- The original-to-corrected implication without a given isotopy. The
first body is a boundary-local rounding whose slices are bounded in the
window by the arcs `α`, and the slices of the second body are bounded by
the arcs `β`. In every transverse half-plane some linear functional has
positive derivative along both arcs, and the arcs agree in the end collars.
The functional may depend on the half-plane in any way. Then the conclusion
of `disk_of_arc_isotopy` holds, the isotopy being the straight segment
between the two arcs. -/
theorem disk_of_arc_common_direction (Ω₀ Ω₁ : Set P) (compact : IsCompact Ω₀) {δ : ℝ}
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
    (in₁ : ∀ θ : E, ‖θ‖=1 → ∀ s∈Icc (-S) S, β (θ,s)∈slice Ω₁ θ)
    (escape : ∀ θ : E, ‖θ‖=1 → ∀ q : ℝ × ℝ, q∉(fun s => α (θ,s)) '' Icc (-S) S →
      ∃ R : Set (ℝ × ℝ), IsPreconnected R ∧ q∈R ∧
        Disjoint R ((fun s => α (θ,s)) '' Icc (-S) S) ∧ ¬ Bornology.IsBounded R) :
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
  exact disk_of_arc_isotopy Ω₀ Ω₁ compact hd small outside center boundary
    (smooth_segment sα sβ) hS (fun τ hτ θ hθ => (step τ hτ θ hθ).1)
    (fun τ hτ θ hθ => (step τ hτ θ hθ).2.1) (fun τ hτ θ hθ => (step τ hτ θ hθ).2.2) openN track
    positive inBand compactF FN agree
    (fun θ hθ q hq fr => by
      obtain ⟨s,hs,eq⟩ := front₀ θ hθ q hq fr
      exact ⟨s,hs,(segment_zero α β θ s).trans eq⟩)
    (fun θ hθ q hq fr => by
      obtain ⟨s,hs,eq⟩ := front₁ θ hθ q hq fr
      exact ⟨s,hs,(segment_one α β θ s).trans eq⟩)
    (fun θ hθ s hs => by
      rw [segment_zero]
      exact in₀ θ hθ s hs)
    (fun θ hθ s hs => by
      rw [segment_one]
      exact in₁ θ hθ s hs)
    (fun θ hθ q hq => by
      rw [zero θ] at hq ⊢
      exact escape θ hθ q hq)

end RimArc
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

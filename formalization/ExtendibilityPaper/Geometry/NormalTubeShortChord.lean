import ExtendibilityPaper.Geometry.TameGrowthNormalFrame
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-! A quantitative separation criterion for global normal-tube injectivity.
Equal perturbed normal points can only come from a short chord of the
original hypersurface. Requiring each such pair to occur in one verified
local normal chart then excludes collisions between different charts.
This isolates the global separation obligation in uniform smoothing. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry

variable {N E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform position control confines every new normal-tube collision to
an old short chord. Unit length may be weakened to normal norm at most one. -/
theorem normalTube_collision_short_chord (F₀ F₁ n : N → E)
    {ε h δ : ℝ}
    (hclose : ∀ x,dist (F₁ x) (F₀ x) ≤ ε) (hn : ∀ x,‖n x‖ ≤ 1)
    (hscale : 2*ε+2*h < δ) {x y : N} {t s : ℝ}
    (ht : |t| ≤ h) (hs : |s| ≤ h)
    (heq : F₁ x + t • n x = F₁ y + s • n y) :
    dist (F₀ x) (F₀ y) < δ := by
  have hnorm (z : N) (u : ℝ) (hu : |u| ≤ h) : ‖u • n z‖ ≤ h := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      |u| * ‖n z‖ ≤ |u| * 1 := mul_le_mul_of_nonneg_left (hn z) (abs_nonneg u)
      _ ≤ h := by simpa using hu
  have hx : dist (F₀ x) (F₁ x+t • n x) ≤ ε+h := by
    calc
      _ ≤ dist (F₀ x) (F₁ x) + dist (F₁ x) (F₁ x+t • n x) := dist_triangle _ _ _
      _ ≤ ε+h := add_le_add (by simpa [dist_comm] using hclose x)
        (by simpa [dist_eq_norm] using hnorm x t ht)
  have hy : dist (F₁ y+s • n y) (F₀ y) ≤ ε+h := by
    calc
      _ ≤ dist (F₁ y+s • n y) (F₁ y) + dist (F₁ y) (F₀ y) := dist_triangle _ _ _
      _ ≤ ε+h := by
        have hy' : dist (F₁ y+s • n y) (F₁ y) ≤ h := by
          simpa [dist_eq_norm] using hnorm y s hs
        linarith [hclose y]
  have hxy := dist_triangle (F₀ x) (F₁ x+t • n x) (F₀ y)
  rw [heq] at hx hxy
  linarith

/-- Local injectivity in charts covering every possible short chord gives
global injectivity. The position and scale bounds prove that each possible
collision is covered; no compactness or assumed global separation conclusion
is used. The local chart premise can be supplied by explicit graph estimates. -/
theorem normalTube_injOn_of_short_chord_charts (F₀ F₁ n : N → E)
    {ε h δ : ℝ}
    (hclose : ∀ x,dist (F₁ x) (F₀ x) ≤ ε) (hn : ∀ x,‖n x‖ ≤ 1)
    (hscale : 2*ε+2*h < δ)
    {ι : Type*} {V : ι → Type*} (chart : ∀ i,V i → N) (domain : ∀ i,Set (V i))
    (hcover : ∀ x y,dist (F₀ x) (F₀ y) < δ →
      ∃ i v w,v ∈ domain i ∧ w ∈ domain i ∧ chart i v=x ∧ chart i w=y)
    (hlocal : ∀ i,InjOn
      (fun p : V i × ℝ => F₁ (chart i p.1) + p.2 • n (chart i p.1))
      (domain i ×ˢ Icc (-h) h)) :
    InjOn (fun p : N × ℝ => F₁ p.1 + p.2 • n p.1) (univ ×ˢ Icc (-h) h) := by
  rintro ⟨x,t⟩ ht ⟨y,s⟩ hs heq
  have hchord := normalTube_collision_short_chord F₀ F₁ n hclose hn hscale
    (abs_le.mpr ht.2) (abs_le.mpr hs.2) heq
  obtain ⟨i,v,w,hv,hw,rfl,rfl⟩ := hcover x y hchord
  have hp : (v,t) = (w,s) := hlocal i ⟨hv,ht.2⟩ ⟨hw,hs.2⟩ heq
  have hvw : v = w := congrArg Prod.fst hp
  have hts : t = s := congrArg Prod.snd hp
  exact Prod.ext (congrArg (chart i) hvw) hts

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.normalTube_collision_short_chord,
      ``ExtendibilityPaper.Geometry.normalTube_injOn_of_short_chord_charts] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

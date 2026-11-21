import ExtendibilityPaper.SectionEleven.TranslatedAnnulus
import ExtendibilityPaper.Geometry.TamePointMapExt
import ExtendibilityPaper.Geometry.TameRelativeBuffer
import ExtendibilityPaper.Geometry.RoundAnnulusSelectedRegions

/-! A fixed-boundary path between a round shell with a concentric hole and
a shell with an eccentric hole, at the prescribed tame scale. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionEleven
open Geometry TameParameterSpace TameRelative RoundAnnulus

variable {d : ℕ} [NeZero d]

/-- Canonical concentric shell point indexed by the radius of its hole. -/
def shellPoint (center : Ambient d) {L R s : ℝ} (hR : 0 < R) (hs : R ≤ s) (hL : s+2*R ≤ L) :
    Point (boundary d) R :=
  point d center L (L-s) R (by linarith) (by linarith) hR (by linarith) (by linarith)

private theorem shellPoint_boundary (c : Ambient d) {L R s : ℝ}
    (hR : 0 < R) (hs : R ≤ s) (hL : s+2*R ≤ L) (n : RoundAnnulus.Boundary d) :
    dist ((shellPoint c hR hs hL).f.boundaryMap n) c =
      Sum.elim (fun _ => L) (fun _ => s) n := by
  rw [show (shellPoint c hR hs hL).f.boundaryMap n = radialBoundaryMap d c L (L-s) n from
    congrFun (immersion_boundaryMap d c L (L-s) (by linarith) (by linarith)) n]
  cases n <;> simp only [radialBoundaryMap, Sum.elim_inl, Sum.elim_inr, dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, RoundBall.RadialCollar.norm_sphere, mul_one]
  · exact abs_of_pos (by linarith)
  · rw [abs_of_pos (by linarith)]; ring

variable (c₀ c₁ : Ambient d) {R s₀ s₁ a : ℝ} (hR : 0 < R)
variable (hs₀ : R ≤ s₀) (hs₁ : R ≤ s₁) (ha : a < R)

include ha in
/-- Both endpoint maps are specified on their full working completions.
The supports of the ambient motion may be enlarged before the outer radius
is chosen, so an arbitrary displacement is allowed. -/
theorem exists_round_path :
    ∃ (L : ℝ) (hL : 4*R ≤ L) (h₀ : s₀+2*R ≤ L) (h₁ : s₁+2*R ≤ L),
      ∃ e : Ambient d ≃ₘ[ℝ] Ambient d,
        (∀ z ∈ closedBall c₀ (s₁+R), e z = z+(c₁-c₀)) ∧
        (∀ z, L ≤ dist z c₀ → e z = z) ∧
        ∃ p q : BufferedRegion (terminalReference d c₀ L R hR hL) a univ,
          Nonempty (Path p q) ∧
          p.val.val = shellPoint c₀ hR hs₀ h₀ ∧
          q.val.val.completedMap a = e ∘ (shellPoint c₀ hR hs₁ h₁).completedMap a := by
  obtain ⟨S,hS,I,hI,hI0,hInner,hOuter⟩ := exists_round_translation c₀ c₁ (s₁+R+1)
  let L := max (max (4*R) (s₀+2*R)) (max (s₁+2*R) (S+R+1))
  have hL : 4*R ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have h₀ : s₀+2*R ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have h₁ : s₁+2*R ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hSL : S+R < L := lt_of_lt_of_le (by linarith : S+R < S+R+1)
    ((le_max_right _ _).trans (le_max_right _ _))
  let F := terminalReference d c₀ L R hR hL
  have concentric (s : ℝ) (hs : R ≤ s) (h : s+2*R ≤ L) :
      ∃ p : Region F, p.val = shellPoint c₀ hR hs h ∧ Nonempty (Path (Region.basePoint F) p) := by
    obtain ⟨p,hp,γ,_⟩ := exists_relative_width_path d c₀ L R (L-s) hR (by linarith) (by linarith) hL
    exact ⟨p, Point.eq_of_map_eq _ _ hp, ⟨γ⟩⟩
  obtain ⟨p₀,hp₀,⟨γ₀⟩⟩ := concentric s₀ hs₀ h₀
  obtain ⟨p₁,hp₁,⟨γ₁⟩⟩ := concentric s₁ hs₁ h₁
  let p := shellPoint c₀ hR hs₁ h₁
  let δ (u : ℝ) := Real.smoothTransition u • (c₁-c₀)
  let f (u : ℝ) := translatedPoint p c₀ (δ u) L s₁ (s₁+R+1) S (I u)
    (by linarith) hSL (hInner u) (hOuter u) (shellPoint_boundary c₀ hR hs₁ h₁)
  have hf : Continuous f := Point.continuous_of_jointly_smooth_immersion _
    (p.f.contMDiff_postcompose_family I hI)
  have hf₀ : f 0 = p₁.val := by
    rw [hp₁]
    apply Point.eq_of_map_eq
    intro x
    exact hI0 (p.f.map x)
  have hfixed : ∀ u n, n ∈ fixedOuter d →
      (f u).f.map ((boundary d).inclusion n) = F.base.f.map ((boundary d).inclusion n) := by
    rintro u _ ⟨n,rfl⟩
    change I u (physicalMap d c₀ L (L-s₁) (outerInclusion d n)) =
      physicalMap d c₀ L (2*R) (outerInclusion d n)
    simp only [physicalMap_outer]
    apply hOuter
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (show 0 < L by linarith), RoundBall.RadialCollar.norm_sphere, mul_one]
    linarith
  obtain ⟨g,hg,hgf,hg0⟩ := F.covers_fixed_boundary_family_from_region p₁ f hf 0 hf₀ hfixed
  let γ : Path p₁ (g 1) := ⟨⟨fun t => g t.val, hg.comp continuous_subtype_val⟩, hg0, rfl⟩
  let path := (γ₀.symm.trans γ₁).trans γ
  refine ⟨L,hL,h₀,h₁,I 1,?_,?_,_,_,⟨path.map (BufferedRegion.continuous_ofGlobal F a)⟩,hp₀,?_⟩
  · intro z hz
    simpa only [Real.smoothTransition.one, one_smul] using hInner 1 z
      (closedBall_subset_closedBall (by linarith : s₁+R ≤ s₁+R+1) hz)
  · intro z hz
    exact hOuter 1 z (by rw [mem_ball]; linarith)
  · change (g 1).val.completedMap a = _
    rw [hgf]
    funext x
    exact translatedPoint_completedMap p c₀ (δ 1) L s₁ (s₁+R+1) S (I 1)
      (by linarith) hSL (hInner 1) (hOuter 1) (shellPoint_boundary c₀ hR hs₁ h₁) ha x

end ExtendibilityPaper.SectionEleven

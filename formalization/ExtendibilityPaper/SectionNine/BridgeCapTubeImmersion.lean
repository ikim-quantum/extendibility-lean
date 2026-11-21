import ExtendibilityPaper.SectionNine.BridgeCapRimExtension
import ExtendibilityPaper.Geometry.SmoothDiskCoordinates

/-! Global smooth extension of an immersion of the closed disk.

A smooth map of the closed unit ball, as a manifold with boundary, into
Euclidean space of the same dimension is the restriction of a smooth map of
the whole space. If the given map is an immersion, the extension has
invertible derivative at every point of the closed ball, the sphere
included. Injectivity of the map is not used anywhere, so the disk may
cross itself. The extension is patched from the one-sided local extensions
at the points of the sphere. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeImmersion
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
local notation "X" => Ambient d

/-- The ambient representative of a map of the closed ball. Its values
outside the ball are not used. -/
def ambient (h : RoundBall.Source d → X) (z : X) : X := h (RoundBall.sourceRetraction d z)

omit [NeZero d] in
@[simp] theorem ambient_coe (h : RoundBall.Source d → X) (x : RoundBall.Source d) :
    ambient h x.val=h x := by
  simp only [ambient,RoundBall.sourceRetraction_coe]

omit [NeZero d] in
theorem ambient_of_mem (h : RoundBall.Source d → X) {z : X} (hz : z∈closedBall (0:X) 1) :
    ambient h z=h ⟨z,hz⟩ := ambient_coe h ⟨z,hz⟩

theorem contDiffOn_ambient {h : RoundBall.Source d → X} (sm : ContMDiff (𝓡∂ d) (𝓡 d) ∞ h) :
    ContDiffOn ℝ ∞ (ambient h) (closedBall 0 1) :=
  (sm.comp_contMDiffOn (RoundBall.contMDiffOn_sourceRetraction d)).contDiffOn

/-- At every point of the closed ball the ambient representative of an
immersion has an invertible derivative within the ball. -/
theorem ambient_derivative {h : RoundBall.Source d → X} (sm : ContMDiff (𝓡∂ d) (𝓡 d) ∞ h)
    (imm : ∀ x, Injective (mfderiv (𝓡∂ d) (𝓡 d) h x)) {z : X} (hz : z∈closedBall (0:X) 1) :
    ∃ e : X ≃L[ℝ] X, HasFDerivWithinAt (ambient h) (e : X →L[ℝ] X) (closedBall 0 1) z := by
  let A := mfderivWithin (𝓡 d) (𝓡∂ d) (RoundBall.sourceRetraction d) (closedBall 0 1) z
  let B := mfderiv (𝓡∂ d) (𝓡 d) h (RoundBall.sourceRetraction d z)
  let D : X →L[ℝ] X := B.comp A
  have hA := ((RoundBall.contMDiffOn_sourceRetraction d z hz).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt
  have hB := (sm.mdifferentiableAt (x := RoundBall.sourceRetraction d z) (by simp)).hasMFDerivAt
  have hD : HasFDerivWithinAt (ambient h) D (closedBall 0 1) z :=
    (hB.comp_hasMFDerivWithinAt z hA).hasFDerivWithinAt
  have hDi : Injective D :=
    (imm (RoundBall.sourceRetraction d z)).comp
      (RoundBall.mfderivWithin_sourceRetraction_injective d hz)
  let e := (D.toLinearMap.linearEquivOfInjective hDi rfl).toContinuousLinearEquiv
  refine ⟨e,?_⟩
  convert hD using 1
  ext v
  rfl

omit [NeZero d] in
/-- A map which is smooth on the closed unit ball is the restriction of a
smooth map of the whole space. -/
theorem smooth_extension {f : X → X} (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ∃ g : X → X, ContDiff ℝ ∞ g ∧ EqOn g f (closedBall 0 1) := by
  classical
  let B := closedBall (0:X) 1
  let t (x : X) : Set X := if x∈B then {f x} else univ
  have convex (x : X) : Convex ℝ (t x) := by
    by_cases h : x∈B <;> simp [t,h,convex_singleton,convex_univ]
  have loc (x : X) : ∃ U∈𝓝 x, ∃ g : X → X,
      ContMDiffOn (𝓡 d) (𝓡 d) ∞ g U ∧ ∀ y∈U, g y∈t y := by
    by_cases hx : x∈B
    · obtain ⟨U,hU,hxU,g,sg,agree⟩ : ∃ U : Set X, IsOpen U ∧ x∈U ∧
          ∃ g : X → X, ContDiffOn ℝ ∞ g U ∧ EqOn g f (U ∩ B) := by
        by_cases hi : x∈ball (0:X) 1
        · exact ⟨_,isOpen_ball,hi,_,hf.mono ball_subset_closedBall,fun _ _ => rfl⟩
        · exact RimExtension.exists_local_extension_at_sphere
            (le_antisymm (mem_closedBall_zero_iff.mp hx)
              (le_of_not_gt (fun h => hi (mem_ball_zero_iff.mpr h)))) hf
      refine ⟨U,hU.mem_nhds hxU,g,sg.contMDiffOn,fun y hy => ?_⟩
      by_cases h : y∈B
      · simpa [t,h] using agree ⟨hy,h⟩
      · simp [t,h]
    · refine ⟨Bᶜ,isClosed_closedBall.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,?_⟩
      intro y hy
      simp [t,show y∉B from hy]
  obtain ⟨g,mem⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 d) convex loc
  exact ⟨g,g.contMDiff.contDiff,fun x hx => by simpa [t,show x∈B from hx] using mem x⟩

/-- An immersion of the closed disk into Euclidean space of the same
dimension extends to a smooth map of the whole space, with invertible
derivative at every point of the closed disk. The immersion need not be
injective. -/
theorem immersion_extension {h : RoundBall.Source d → X} (sm : ContMDiff (𝓡∂ d) (𝓡 d) ∞ h)
    (imm : ∀ x, Injective (mfderiv (𝓡∂ d) (𝓡 d) h x)) :
    ∃ g : X → X, ContDiff ℝ ∞ g ∧ (∀ x : RoundBall.Source d, g x.val=h x) ∧
      ∀ z∈closedBall (0:X) 1, (fderiv ℝ g z).IsInvertible := by
  obtain ⟨g,sg,agree⟩ := smooth_extension (contDiffOn_ambient sm)
  let B := closedBall (0:X) 1
  have uniq : UniqueDiffOn ℝ B := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [show B=closedBall (0:X) 1 from rfl,interior_closedBall _ one_ne_zero]
    exact ⟨0,mem_ball_self zero_lt_one⟩)
  refine ⟨g,sg,fun x => (agree x.property).trans (ambient_coe h x),?_⟩
  intro z hz
  obtain ⟨L,hL⟩ := ambient_derivative sm imm hz
  have hg : HasFDerivWithinAt g L.toContinuousLinearMap B z := hL.congr agree (agree hz)
  exact ⟨L,(hg.fderivWithin (uniq z hz)).symm.trans
    (sg.differentiable (by simp) z |>.fderivWithin (uniq z hz))⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeImmersion

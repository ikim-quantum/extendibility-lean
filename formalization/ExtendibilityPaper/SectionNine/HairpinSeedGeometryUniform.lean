import ExtendibilityPaper.SectionNine.HairpinSeedGeometryCoreCylinder
import ExtendibilityPaper.Geometry.TameFamilyAmplification
import ExtendibilityPaper.Geometry.TamePointMapExt

/-! All three observations of one material annulus use the same fixed
positive native scale and the same embedded-completion margin, chosen
before the terminal length. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin TameParameterSpace
variable {d : ℕ} {R ε ell : ℝ}

structure UniformFinger (d : ℕ) (R ε ell : ℝ) (he : 0≤ell) where
  host : unitInterval→Point (RoundAnnulus.boundary (d+2)) R
  arm : unitInterval→Point (RoundBall.boundary (d+2)) R
  ring : Point (RoundAnnulus.boundary (d+2)) R
  host_cont : Continuous host
  arm_cont : Continuous arm
  host_phys : ∀ t,(host t).f=inserted d (mul_nonneg he (Real.smoothTransition.nonneg t.val))
  arm_phys : ∀ t,(arm t).f=(core d (mul_nonneg he (Real.smoothTransition.nonneg t.val))).toImmersedRegion
  ring_phys : ring.f=markedRing d
  host_initial_embedded : ∀ w, 0≤w → w≤ε → Function.Injective ((host 0).completedMap w)
  arm_embedded : ∀ t w, 0≤w → w≤ε → Function.Injective ((arm t).completedMap w)
  ring_embedded : ∀ w, 0≤w → w≤ε → Function.Injective (ring.completedMap w)

private theorem initial_map (he : 0≤ell) (x : RoundAnnulus.Source (d+2)) :
    (inserted d (mul_nonneg he (Real.smoothTransition.nonneg (0:ℝ)))).map x=(template d).map x := by
  simp only [Real.smoothTransition.zero,mul_zero]
  exact inserted_zero x

/-- In particular, the embedded readout scale precedes the length as well
as the host's own curvature and normal-collar scale. -/
theorem exists_uniform_finger (d : ℕ) :
    ∃ R : ℝ, 0<R ∧ ∃ ε : ℝ,0<ε ∧ ε<R ∧ ∀ ell (he : 0≤ell), Nonempty (UniformFinger d R ε ell he) := by
  obtain ⟨s,hs,H⟩ := exists_common_host_track d
  obtain ⟨v,hv,w,hw,_,A⟩ := exists_core_track d
  let b := RoundAnnulus.collar (d+2) (shellCenter d) 9 5 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e,he,ν,hc,hu⟩ := b.exists_isTame_of_compact_source zero_lt_one (markedRing d) rfl
  let P : Point (RoundAnnulus.boundary (d+2)) e := ⟨markedRing d,rfl,ν,he,hc,hu⟩
  have hPr : Function.Injective P.f.map :=
    (templateChart d).injective.comp (RoundAnnulus.physicalMap_injective (d+2) (shellCenter d) 9 (5/2) (by norm_num) (by norm_num))
  obtain ⟨q,hq,_,hQ⟩ := P.exists_small_embedded_completion hPr
  obtain ⟨I,_,hI⟩ := H 0 le_rfl
  have hIx (x : RoundAnnulus.Source (d+2)) : (I 0).f.map x=(template d).map x := by rw [hI]; exact initial_map le_rfl x
  have hIt : Function.Injective (I 0).f.map := by
    intro x y hxy; apply initial_injective; rw [inserted_zero,inserted_zero,←hIx,←hIx]; exact hxy
  obtain ⟨z,hz,_,hZ⟩ := (I 0).exists_small_embedded_completion hIt
  let R := min s (min v e)
  have hR : 0<R := lt_min hs (lt_min hv he)
  have h₁ : R≤s := min_le_left _ _
  have h₂ : R≤v := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : R≤e := (min_le_right _ _).trans (min_le_right _ _)
  let ε := min (R/2) (min w (min q z))
  have hε : 0<ε := lt_min (by positivity) (lt_min hw (lt_min hq hz))
  have hεw : ε≤w := (min_le_right _ _).trans (min_le_left _ _)
  have hεq : ε≤q := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεz : ε≤z := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨R,hR,ε,hε,(min_le_left _ _).trans_lt (by linarith),?_⟩
  intro ell hell
  obtain ⟨f,hf,hphys⟩ := H ell hell
  obtain ⟨g,hg,hgphys,hgi⟩ := A ell hell
  have hid : f 0=I 0 := Point.eq_of_map_eq _ _ (fun x => by rw [hphys,hIx]; exact initial_map hell x)
  exact ⟨⟨fun t => (f t).restrictScale hR h₁,fun t => (g t).restrictScale hR h₂,P.restrictScale hR h₃,
    (Point.continuous_restrictScale hR h₁).comp hf,(Point.continuous_restrictScale hR h₂).comp hg,hphys,hgphys,rfl,
    fun a ha ha' => by rw [Point.restrictScale_completedMap,hid]; exact (hZ _ ha (ha'.trans hεz)).injective,
    fun t a ha ha' => hgi t _ ha (ha'.trans hεw),fun a ha ha' => (hQ _ ha (ha'.trans hεq)).injective⟩⟩

namespace UniformFinger
variable {he : 0≤ell} (F : UniformFinger d R ε ell he)
theorem host_arm (t : unitInterval) (y : RoundBall.Source (d+2)) :
    (F.host t).f.map (coreOccurrence d y)=(F.arm t).f.map y := by
  rw [F.host_phys,F.arm_phys]; exact inserted_core _ y

theorem host_ring (t : unitInterval) (x : RoundAnnulus.Source (d+2)) :
    (F.host t).f.map (ringOccurrence d x)=F.ring.f.map x := by
  rw [F.host_phys,F.ring_phys]; exact inserted_ring _ x

theorem initial (x : RoundAnnulus.Source (d+2)) : (F.host 0).f.map x=(template d).map x := by
  rw [F.host_phys]; exact initial_map he x

end UniformFinger
end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.exists_uniform_finger,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.UniformFinger.host_arm,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.UniformFinger.host_ring] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

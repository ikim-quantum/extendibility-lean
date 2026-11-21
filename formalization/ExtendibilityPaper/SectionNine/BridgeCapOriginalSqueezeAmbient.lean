import ExtendibilityPaper.SectionNine.BridgeCapOriginalSqueezeRim

/-! The ambient squeeze toward a rim, preserving the two physical disks.

A smooth chart of the physical space whose source contains the band of
radius `2 * B` around the rim carries the squeeze of the collar
coordinates to an ambient diffeomorphism. It is the identity outside the
chart image of that band. If the chart flattens the inner disk on the
band, the inner disk is preserved. If the chart image of the band lies in
the outer disk, the outer disk is preserved, since the support stays away
from its complement. The chart image of the band of radius `B` is carried
into the chart image of the band of radius `k * B`.

Every open set of the collar coordinates containing the rim contains a
band of positive radius. Hence the squeeze reaches any prescribed
neighborhood of the whole rim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}

/-- The band of radius zero is the rim. -/
theorem rimBand_zero_subset : rimBand m 0 ⊆ {0} ×ˢ sphere (0:Ambient m) 1 := by
  intro p hp
  have zero : rimCoord p=0 := norm_le_zero_iff.mp hp
  have re := congrArg Complex.re zero
  have im := congrArg Complex.im zero
  rw [rimCoord_re,Complex.zero_re] at re
  rw [rimCoord_im,Complex.zero_im] at im
  exact ⟨re,mem_sphere_zero_iff_norm.mpr (by linarith)⟩

/-- An open set containing the rim contains a band of positive radius. -/
theorem exists_rimBand_subset {O : Set (ℝ × Ambient m)} (op : IsOpen O) (rim : rimBand m 0 ⊆ O) :
    ∃ r, 0<r ∧ rimBand m r ⊆ O := by
  let K := rimBand m 1 \ O
  have cK : IsCompact K := (isCompact_rimBand 1).diff op
  rcases K.eq_empty_or_nonempty with em|ne
  · refine ⟨1,one_pos,fun p hp => ?_⟩
    by_contra out
    have : p∈K := ⟨hp,out⟩
    rw [em] at this
    exact this
  · obtain ⟨p₀,hp₀,least⟩ := cK.exists_isMinOn ne
      (continuous_rimCoord.norm.continuousOn (s:=K))
    have pos : 0<‖rimCoord p₀‖ := by
      apply lt_of_le_of_ne (norm_nonneg _)
      intro zero
      exact hp₀.2 (rim (show ‖rimCoord p₀‖≤0 by rw [←zero]))
    refine ⟨min 1 (‖rimCoord p₀‖/2),lt_min one_pos (by linarith),fun p hp => ?_⟩
    by_contra out
    have inK : p∈K := ⟨rimBand_mono (min_le_left _ _) hp,out⟩
    have lower : ‖rimCoord p₀‖≤‖rimCoord p‖ := least inK
    have upper : ‖rimCoord p‖≤‖rimCoord p₀‖/2 := le_trans hp (min_le_right _ _)
    linarith

section Ambient
variable (e : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
  (se : ContDiffOn ℝ ∞ e e.source) (sie : ContDiffOn ℝ ∞ e.symm e.target)
  {B k : ℝ} (hB : 0<B) (hB2 : 2*B<1) (hk : 0<k) (hk1 : k≤1)
  (src : rimBand m (2*B) ⊆ e.source)

/-- The ambient squeeze toward the rim in the chart `e`. -/
def rimAmbient : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1) :=
  SmoothChartSupportedMotion.ambientDiffeomorph e (rimSqueeze hB hk hk1 hB2)
    (isCompact_rimBand (2*B)) src (fun _ far => rimSqueeze_fixed hB hk hk1 hB2 far) se sie

theorem rimAmbient_chart {p : ℝ × Ambient m} (hp : p∈e.source) :
    rimAmbient e se sie hB hB2 hk hk1 src (e p)=e (rimSqueeze hB hk hk1 hB2 p) :=
  SmoothChartSupportedMotion.ambientDiffeomorph_apply e (rimSqueeze hB hk hk1 hB2)
    (isCompact_rimBand (2*B)) src (fun _ far => rimSqueeze_fixed hB hk hk1 hB2 far) se sie hp

/-- The ambient squeeze is the identity outside the chart image of the
band of radius `2 * B`. -/
theorem rimAmbient_fixed {y : Ambient (m+1)} (hy : y∉e '' rimBand m (2*B)) :
    rimAmbient e se sie hB hB2 hk hk1 src y=y :=
  SmoothChartSupportedMotion.ambientDiffeomorph_fixed e (rimSqueeze hB hk hk1 hB2)
    (isCompact_rimBand (2*B)) src (fun _ far => rimSqueeze_fixed hB hk hk1 hB2 far) se sie hy

private theorem image_eq_of_mem_iff (ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))
    {A : Set (Ambient (m+1))} (h : ∀ y, ψ y∈A ↔ y∈A) : ψ '' A=A := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩; exact (h y).mpr hy
  · intro hz
    exact ⟨ψ.symm z,(h _).mp (by rwa [ψ.apply_symm_apply]),ψ.apply_symm_apply z⟩

/-- A set which the chart flattens on the band, as the closed lower half
space of the normal coordinate, is preserved. -/
theorem rimAmbient_image_flat {A : Set (Ambient (m+1))}
    (flat : ∀ p∈rimBand m (2*B), (e p∈A ↔ p.1≤0)) :
    rimAmbient e se sie hB hB2 hk hk1 src '' A=A := by
  apply image_eq_of_mem_iff
  intro y
  by_cases hy : y∈e '' rimBand m (2*B)
  · obtain ⟨p,hp,rfl⟩ := hy
    rw [rimAmbient_chart e se sie hB hB2 hk hk1 src (src hp),
      flat _ (rimSqueeze_mem hB hk hk1 hB2 hp),flat p hp,rimSqueeze_fst_nonpos]
  · rw [rimAmbient_fixed e se sie hB hB2 hk hk1 src hy]

/-- A set containing the chart image of the band is preserved. -/
theorem rimAmbient_image_superset {A : Set (Ambient (m+1))}
    (inside : e '' rimBand m (2*B) ⊆ A) :
    rimAmbient e se sie hB hB2 hk hk1 src '' A=A := by
  apply image_eq_of_mem_iff
  intro y
  by_cases hy : y∈e '' rimBand m (2*B)
  · obtain ⟨p,hp,rfl⟩ := hy
    rw [rimAmbient_chart e se sie hB hB2 hk hk1 src (src hp)]
    exact iff_of_true (inside ⟨_,rimSqueeze_mem hB hk hk1 hB2 hp,rfl⟩) (inside ⟨p,hp,rfl⟩)
  · rw [rimAmbient_fixed e se sie hB hB2 hk hk1 src hy]

/-- The chart image of the band of radius `B` is carried into the chart
image of the band of radius `k * B`. -/
theorem rimAmbient_core {p : ℝ × Ambient m} (hp : p∈rimBand m B) :
    rimAmbient e se sie hB hB2 hk hk1 src (e p)∈e '' rimBand m (k*B) :=
  ⟨_,rimSqueeze_core_mem hB hk hk1 hB2 hp,
    (rimAmbient_chart e se sie hB hB2 hk hk1 src
      (src (rimBand_mono (by linarith) hp))).symm⟩

end Ambient
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.exists_rimBand_subset,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.rimAmbient,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.rimAmbient_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.rimAmbient_fixed,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.rimAmbient_image_flat,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.rimAmbient_image_superset,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.rimAmbient_core] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

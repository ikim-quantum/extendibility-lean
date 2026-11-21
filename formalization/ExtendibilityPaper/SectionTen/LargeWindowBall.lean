import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-! A union of equal open balls whose centers lie strictly less than
one radius from a common point is an ambient image of an open ball.
The radius bound depends only on the enclosing radius of the centers. -/
noncomputable section
open Set Metric Filter Bornology
open scoped Topology Pointwise NNReal
namespace ExtendibilityPaper.SectionTen.LargeWindow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuous_rescale {s t : Set E} (hs : s ∈ 𝓝 0) (ht : t ∈ 𝓝 0)
    (hbt : IsVonNBounded ℝ t) (hcs : Continuous (gauge s)) (hct : Continuous (gauge t)) :
    Continuous (gaugeRescale s t) := by
  have hta := absorbent_nhds_zero (𝕜:=ℝ) ht
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt,gaugeRescale_zero]
    nth_rewrite 2 [←comap_gauge_nhds_zero hbt ht]
    simp only [tendsto_comap_iff,Function.comp_def,gauge_gaugeRescale _ hta hbt]
    exact tendsto_gauge_nhds_zero hs
  · exact ((hcs.continuousAt).div hct.continuousAt ((gauge_pos hta hbt).2 hx).ne').smul continuousAt_id

theorem thickening_is_ball_at_zero {K : Set E} (hne : K.Nonempty) {b L : ℝ}
    (hb : 0≤b) (hK : K ⊆ closedBall 0 b) (hL : b<L) :
    ∃ e : E ≃ₜ E, e '' ball 0 1 = thickening L K := by
  let U := thickening L K
  let δ : ℝ≥0 := ⟨L-b,by linarith⟩
  have hδ : 0<δ := (sub_pos.mpr hL : (0:ℝ)<L-b)
  have inner (y : E) (hy : y∈K) : ball 0 (δ:ℝ) ⊆ ball y L := by
    intro x hx
    obtain hx' := mem_ball.mp hx
    have hy' := mem_closedBall.mp (hK hy)
    have h := dist_triangle x 0 y
    rw [dist_comm 0 y] at h
    change dist x 0 < L-b at hx'
    exact (show dist x y<L by linarith)
  have incl (y : E) (hy : y∈K) : ball y L ⊆ U := fun x hx => mem_thickening_iff.mpr ⟨y,hy,hx⟩
  obtain ⟨y₀,hy₀⟩ := hne
  have hU : U ∈ 𝓝 0 := Filter.mem_of_superset (ball_mem_nhds _ hδ) ((inner _ hy₀).trans (incl _ hy₀))
  have hUb : Bornology.IsBounded U := (isBounded_closedBall.subset hK).thickening
  have hvon : IsVonNBounded ℝ U := (NormedSpace.isVonNBounded_iff ℝ).mpr hUb
  have absb (y : E) (hy : y∈K) : Absorbent ℝ (ball y L) := (absorbent_ball_zero hδ).mono (inner _ hy)
  have hcont : Continuous (gauge U) := by
    apply LipschitzWith.continuous (K:=δ⁻¹)
    apply LipschitzWith.of_le_add_mul
    intro x y
    apply sub_le_iff_le_add.mp
    apply le_csInf (absorbent_nhds_zero (𝕜:=ℝ) hU).gauge_set_nonempty
    rintro a ⟨ha,z,hz,he⟩
    obtain ⟨c,hc,hzc⟩ := mem_thickening_iff.mp hz
    have h₁ := gauge_mono (absb c hc) (incl c hc) x
    have h₂ := ((convex_ball c L).lipschitzWith_gauge hδ (inner c hc)).dist_le_mul x y
    have h₃ : gauge (ball c L) y ≤ a := gauge_le_of_mem ha.le ⟨z,hzc,he⟩
    have h₄ := (le_abs_self (gauge (ball c L) x-gauge (ball c L) y)).trans (Real.dist_eq .. ▸ h₂)
    linarith
  have gauge_iff (x : E) : gauge U x < 1 ↔ x∈U := by
    refine ⟨?_,gauge_lt_one_of_mem_of_isOpen isOpen_thickening⟩
    intro hx
    obtain ⟨a,ha,ha',z,hz,he⟩ := exists_lt_of_gauge_lt (absorbent_nhds_zero hU) hx
    obtain ⟨c,hc,hzc⟩ := mem_thickening_iff.mp hz
    have h := (gauge_le_of_mem (s:=ball c L) ha.le ⟨z,hzc,he⟩).trans_lt ha'
    have h0 : (0:E)∈ball c L := inner _ hc (mem_ball_self hδ)
    exact incl _ hc (setOfPred_gauge_lt_one_subset_self (convex_ball c L) h0 (absb _ hc) h)
  let B := ball (0:E) 1
  have hB : B ∈ 𝓝 0 := ball_mem_nhds _ zero_lt_one
  have hbB : IsVonNBounded ℝ B := (NormedSpace.isVonNBounded_iff ℝ).mpr isBounded_ball
  have hBcont : Continuous (gauge B) := continuous_gauge (convex_ball _ _) hB
  let e : E ≃ₜ E := ⟨gaugeRescaleEquiv B U (absorbent_nhds_zero hB) hbB (absorbent_nhds_zero hU) hvon,
    continuous_rescale hB hU hvon hBcont hcont,continuous_rescale hU hB hbB hcont hBcont⟩
  refine ⟨e,?_⟩
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image,←gauge_iff]
  change x ∈ B ↔ gauge U (gaugeRescale B U x)<1
  rw [gauge_gaugeRescale _ (absorbent_nhds_zero hU) hvon,gauge_unit_ball]
  simp [B]

end ExtendibilityPaper.SectionTen.LargeWindow

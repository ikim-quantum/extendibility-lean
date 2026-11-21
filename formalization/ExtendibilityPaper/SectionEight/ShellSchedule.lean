import ExtendibilityPaper.SectionEight.ShellStep
import ExtendibilityPaper.Geometry.CircuitFilter

/-! The positive one-radius growth schedule for the oriented shells in
Proposition 6.11 as used by Theorem 8.6. All gates have their physical
reference ball in the three-shell witness. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.TameGrowth Geometry.MicroRecipe Set Metric Topology
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N]
  [CompactSpace N] [T2Space N] {f : ImmersedRegion d M N} {n : f.UnitNormal} {R r : ℝ}

theorem positive_shell_schedule (hc : f.CurvatureBound n R) {micro : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) (hμ : 0 < micro)
    (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) :
    ∃ C : Circuit (N × ℝ), C.Transforms {z | z.2 ≤ 0} {z | z.2 ≤ r} ∧
      ∀ L ∈ C, ∀ i, ShellRealization f n micro r (L.gate i) := by
  let m := packingBound d 32
  let a := macroNetScale r
  let growth := scheduleGrowth m a
  let passes := 12288*m
  have hm : 1 ≤ m := one_le_packingBound_thirtyTwo d
  have hR : 0 < R := by linarith
  have bud : micro ≤ scheduleMicro m a := by simpa only [a,m,scheduleMicro_macroNetScale_eq] using hmax
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm))
  have hp : (passes : ℝ)*growth = r := by
    dsimp only [passes,growth,a]
    rw [scheduleGrowth_macroNetScale_eq,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have hscale' : 128*r ≤ R := by linarith
  obtain ⟨ha,hnet,haR,_⟩ := macroNetScale_budgets hr hscale'
  obtain ⟨hg,hma,_,_,hslope,hdep,hsize,_⟩ := macro_schedule_budgets hm hr hscale' hμ.le bud
  change 0 < growth at hg
  have hsmall : 2*a < R/8 := by dsimp [a,macroNetScale]; linarith
  letI : MetricSpace N := f.boundaryMetric R hR
  obtain ⟨centers,graph,color,_,_,sep,_,_,total,overlap,_,_,_,_,_,_⟩ :=
    hc.exists_source_coordinate_partition hR ha hnet
  let Y (k : ℕ) := {z : N × ℝ | z.2 ≤ (k:ℝ)*growth}
  have hpass (k : Fin passes) : ∃ C : Circuit (N × ℝ),
      C.length = m ∧ C.Transforms (Y k.val) (Y (k.val+1)) ∧
      ∀ L ∈ C, ∀ j, ShellRealization f n micro r (L.gate j) := by
    let s := (k.val : ℝ)*growth
    have hlo : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hg.le
    have hs : s ≤ r := hp ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.isLt.le) hg.le
    have hdepth : |s| + growth + 4*m*micro + 4*micro ≤ R/32 := by
      rw [abs_of_nonneg hlo]
      change growth+4*m*micro+4*micro ≤ (r/12)/512 at hdep
      linarith
    obtain ⟨C,hlen,hrun,hgate⟩ := exists_shifted_source_coordinate_circuit hc hR
      (fun i : centers => (i:N)) graph color ha hg.le hμ hsmall hma hsize hslope hdepth haR total overlap sep
    refine ⟨C,hlen,?_,?_⟩
    · simpa only [Y,s,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hrun
    · intro L hL j
      obtain ⟨i,he,_⟩ := hgate L hL j
      rw [he]
      exact shifted_gate_three_shells hc hR _ graph color hm hr hscale hμ bud ⟨hlo,hs⟩ total overlap sep i
  obtain ⟨C,_,hrun,hgate⟩ := Circuit.exists_passes_with_property Y passes m
    (ShellRealization f n micro r) hpass
  refine ⟨C,?_,hgate⟩
  simpa only [Y,Nat.cast_zero,zero_mul,hp] using hrun

end ExtendibilityPaper.SectionEight

import ExtendibilityPaper.Quantum.TameStateFamily
import Mathlib.Order.Interval.Set.Infinite

/-! A compact immersed source has finitely many original spin
occurrences. Hence a single depth in any prescribed interior interval
avoids spin sites at all boundary components simultaneously. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry Geometry.WorkingCollar ImmersedConstraints
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
 (u : f.InnerNormalCollar normal R) (H : AmbientSpinSystem (Ambient d))

include u in
/-- Source occurrences count every branch even when the immersion meets
a spin several times. Their inward depths give a finite exceptional set. -/
theorem finite_bad_trim_depths : ∃ B : Finset ℝ, ∀ δ∈Ioo (0:ℝ) R, δ∉B →
    ∀ n i, f.boundaryMap n-δ • normal.map n ≠ H.position i := by
  classical
  let s : Source H M := ⟨f.map,f.map.contMDiff.continuous,f.isLocallyInjective⟩
  letI : Fintype s.Occurrence := s.occurrenceFintype
  let dep (i : s.Occurrence) := ImmersedRegion.collarParameter (u.chart.symm i.val.2)
  refine ⟨Finset.univ.image dep,?_⟩
  intro δ hδ hgood n i he
  let p : N×EuclideanHalfSpace 1 := (n,inwardHalf δ)
  have hd : ImmersedRegion.collarParameter p=δ := max_eq_right hδ.1.le
  have hs : p∈u.chart.source := by rw [u.source_eq]; exact hd.trans_lt hδ.2
  let j : s.Occurrence := ⟨(i,u.chart p),by change f.map (u.chart p)=_; rw [u.normal_formula p hs,hd]; exact he⟩
  apply hgood
  refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩
  change ImmersedRegion.collarParameter (u.chart.symm (u.chart p))=δ
  rw [u.chart.left_inv hs,hd]

include u in
theorem exists_site_free_trim_depth {l hi : ℝ} (hl : 0≤l) (hlt : l<hi) (hh : hi≤R) :
    ∃ δ∈Ioo l hi, ∀ n i, f.boundaryMap n-δ • normal.map n ≠ H.position i := by
  obtain ⟨B,good⟩ := finite_bad_trim_depths u H
  obtain ⟨δ,hδ,avoid⟩ := not_subset_iff_exists_mem_notMem.mp
    (show ¬Ioo l hi⊆(B:Set ℝ) from fun h => Ioo_infinite hlt (B.finite_toSet.subset h))
  exact ⟨δ,hδ,good δ ⟨hl.trans_lt hδ.1,hδ.2.trans_le hh⟩ avoid⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_site_free_trim_depth do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"

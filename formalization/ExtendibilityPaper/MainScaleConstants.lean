import ExtendibilityPaper.MainScales

/-! One positive dimension-only choice used by both global-state existence
and tame transport. The extra factor two reserves a data ball for the
positive round seed; every previously established transport budget follows. -/
noncomputable section
namespace ExtendibilityPaper

structure ScaleConstants where
  microscopic : ℝ
  macroscopic : ℝ
  microscopic_pos : 0 < microscopic
  macroscopic_pos : 0 < macroscopic

namespace MainScales

def constants (d : ℕ) : ScaleConstants where
  microscopic := microscopic d
  macroscopic := macroscopic d/2
  microscopic_pos := microscopic_pos d
  macroscopic_pos := div_pos (macroscopic_pos d) (by norm_num)

theorem constants_transport_bound {d : ℕ} {r R : ℝ} (hr : 0<r)
    (h : r ≤ (constants d).macroscopic*R) : r ≤ macroscopic d*R := by
  change r ≤ (macroscopic d/2)*R at h
  have hm := macroscopic_pos d
  have hR : 0<R := by nlinarith
  nlinarith

theorem constants_reference_le_data {d : ℕ} {r R : ℝ} (hr : 0<r)
    (h : r ≤ (constants d).macroscopic*R) : r ≤ R :=
  reference_le_data hr (constants_transport_bound hr h)

theorem constants_working_width_lt {d : ℕ} {r R : ℝ} (hr : 0<r)
    (h : r ≤ (constants d).macroscopic*R) : 8*r < R :=
  working_width_lt hr (constants_transport_bound hr h)

end MainScales
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.MainScales.constants,
      ``ExtendibilityPaper.MainScales.constants_transport_bound,
      ``ExtendibilityPaper.MainScales.constants_reference_le_data,
      ``ExtendibilityPaper.MainScales.constants_working_width_lt] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

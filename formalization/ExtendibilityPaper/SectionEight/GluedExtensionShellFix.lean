import ExtendibilityPaper.SectionEight.GluedExtensionShellSlices

noncomputable section
namespace ExtendibilityPaper.SectionEight.ShellReadout
open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω] {K : Ω → Type*} [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
  {J T I S W : Finset Ω} (hJ : J ⊆ W) (hT : T ⊆ W) (hd : Disjoint J T)
  (hi : I ⊆ S) (hs : S ⊆ T) (F : QChannel (Basis K I) (Basis K S))

theorem slice_fixed (ρ : QState (Basis K W))
    (hh : (F.ancilla (Basis K J)).mapState (((restriction (hi.trans hs)).ancilla (Basis K J)).mapState
      (slice hJ hT hd ρ)) = ((restriction hs).ancilla (Basis K J)).mapState (slice hJ hT hd ρ)) :
    let θ := slice hJ (hs.trans hT) (hd.mono_right hs) ρ
    (F.ancilla (Basis K J)).mapState (((restriction hi).ancilla (Basis K J)).mapState θ) = θ := by
  simpa only [slice_restrict] using hh

theorem sliceWith_fixed (Z : Type*) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × Basis K W))
    (hh : (F.ancilla (Z × Basis K J)).mapState (((restriction (hi.trans hs)).ancilla (Z × Basis K J)).mapState
      (sliceWith hJ hT hd Z ρ)) = ((restriction hs).ancilla (Z × Basis K J)).mapState (sliceWith hJ hT hd Z ρ)) :
    let θ := sliceWith hJ (hs.trans hT) (hd.mono_right hs) Z ρ
    (F.ancilla (Z × Basis K J)).mapState (((restriction hi).ancilla (Z × Basis K J)).mapState θ) = θ := by
  simpa only [sliceWith_restrict] using hh
end ExtendibilityPaper.SectionEight.ShellReadout

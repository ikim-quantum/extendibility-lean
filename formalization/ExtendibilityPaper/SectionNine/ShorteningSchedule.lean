import ExtendibilityPaper.SectionNine.ConeChain
import ExtendibilityPaper.SectionNine.RetractionTube

/-! The nested axial truncations in the shortening circuit. The first
removal is near the transition of the profile. All later possible removals
are above the old boundary, and the newly grown strip survives to the next
pass. Heights are measured in units of the microscopic radius r₁. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Set Geometry
variable {N : Type*}
def baseKept (ax : N → ℝ → ℝ) (q c : ℝ) : Set (N × ℝ) :=
  {z | z.2 ≤ 0 ∧ (z.2 ≤ -c/6 ∨ ax z.1 0 < q ∨ q+7 ≤ ax z.1 0)}

def facing (ax : N → ℝ → ℝ) (q c : ℝ) (m : ℕ) : Set (N × ℝ) :=
  {z | q+8*m ≤ ax z.1 (c*m)}

def stage (ax : N → ℝ → ℝ) (q c : ℝ) (m : ℕ) : Set (N × ℝ) :=
  baseKept ax q c ∪ ({z | z.2 ≤ c*m} ∩ facing ax q c m)

theorem stage_zero (ax : N → ℝ → ℝ) (q c : ℝ) : stage ax q c 0 = {z | z.2 ≤ 0} := by
  ext z
  simp only [stage,baseKept,facing,mem_union,mem_inter_iff,mem_setOf_eq,Nat.cast_zero,mul_zero,add_zero]
  grind

/-- A full Section 5 layer at a parallel surface can start from precisely
the old retained stage. The height and support estimates suffice. -/
theorem pass_on_stage (ax : N → ℝ → ℝ) {q c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (m : ℕ)
    (hax : ∀ n, |ax n (c*(m+1:ℕ))-ax n (c*m)| ≤ c)
    {C : Circuit (N × ℝ)} (hne : C ≠ []) {Y : Set (N × ℝ)}
    (hC : C.Transforms {z | z.2 ≤ c*m} Y)
    (hadd : ∀ z, q+8*m+4 ≤ ax z.1 (c*m) → z.2 ≤ c*m+c → z ∈ Y)
    (hlow : ∀ z, z.2 ≤ c*m-c/6 → z ∈ Y)
    (hs : ∀ L ∈ C, ∀ j, (L.gate j).support ⊆ facing ax q c m) :
    C.Transforms (stage ax q c m) (stage ax q c (m+1)) := by
  let V := facing ax q c m
  let K := baseKept ax q c \ V
  have hg := (Hairpin.restrict_run hC V hs).union_untouched (K := K)
    (fun L hL j => Set.disjoint_left.mpr (fun _ h h' => h.2 (hs L hL j h')))
  apply (hg.mono_source hne ?_).mono_target hne
  · rintro z (hz | hz)
    · by_cases hv : z ∈ V
      · refine Or.inl ⟨?_,hv⟩
        rcases m with _ | m
        · obtain ⟨ht,ht'|hx|hx⟩ := hz
          · apply hlow; simp; linarith
          · change q+8*(0:ℕ) ≤ ax z.1 (c*(0:ℕ)) at hv
            simp at hv
            exact False.elim (hx.not_ge hv)
          · apply hadd
            · simp; linarith
            · simp; linarith
        · apply hlow
          have ht : z.2 ≤ 0 := hz.1
          push_cast
          nlinarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) m)]
      · exact Or.inr ⟨hz,hv⟩
    · have hnext : q+8*(m+1:ℕ) ≤ ax z.1 (c*(m+1:ℕ)) := hz.2
      have ht : z.2 ≤ c*(m+1:ℕ) := hz.1
      have hx := (abs_le.mp (hax z.1)).2
      have hh : q+8*m+4 ≤ ax z.1 (c*m) := by push_cast at hnext hx; linarith
      refine Or.inl ⟨hadd z hh (by push_cast at ht; linarith),?_⟩
      change q+8*m ≤ ax z.1 (c*m)
      linarith
  · rintro z (hz|hz)
    · exact Or.inr hz
    · exact Or.inl hz.1

end ExtendibilityPaper.SectionNine.Retraction

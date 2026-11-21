import ExtendibilityPaper.SectionNine.HairpinRoundedPorts

/-! An actual compact annular end with the rounded outgoing port. The
only artificial cut lies at the far end of its cylindrical overlap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Geometry Hairpin HairpinSeedGeometry Metric Set
variable {d : ℕ}

def portLip (d : ℕ) (η w b : ℝ) : Set (Hairpin.Ambient d) :=
  attachmentChart d '' ((closedBall 0 (2*w) ×ˢ Icc 0 b) ∩ {z | 0≤roundedFace η w z})

def annularEnd (d : ℕ) (η w b : ℝ) :=
  range (innerRing d).map ∪ portLip d η w b

theorem portLip_compact (d : ℕ) (η w b : ℝ) : IsCompact (portLip d η w b) :=
  (((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (roundedFace_smooth η w).continuous)).image (attachmentChart d).continuous

theorem annularEnd_compact (d : ℕ) (η w b : ℝ) : IsCompact (annularEnd d η w b) :=
  (isCompact_range (innerRing d).map.contMDiff.continuous).union (portLip_compact d η w b)

theorem portLip_iff {η w b : ℝ} (v : PortPlane d) (h : ℝ) :
    attachmentChart d (v,h)∈portLip d η w b ↔ ‖v‖≤2*w ∧ h∈Icc 0 b ∧ 0≤roundedFace η w (v,h) := by
  have he : attachmentChart d (v,h)∈portLip d η w b ↔
      (v,h)∈((closedBall 0 (2*w) ×ˢ Icc 0 b) ∩ {z | 0≤roundedFace η w z}) := by
    constructor
    · rintro ⟨z,hz,eq⟩
      exact (attachmentChart d).injective eq ▸ hz
    · exact fun hz => ⟨(v,h),hz,rfl⟩
  rw [he]
  simp [and_assoc]

/-- On the full annular attachment patch, including the outer rim of the
added lip, the material agrees with a regular smooth sublevel. -/
theorem annularEnd_local {η w b : ℝ} (hη : 0<η) (hηw : η≤w^2) (hw : 0<w)
    (v : PortPlane d) (h : ℝ) (hb : h≤b)
    (hring : attachmentChart d (v,h)∈range (innerRing d).map ↔ h≤0) :
    attachmentChart d (v,h)∈annularEnd d η w b ↔ portFunction d η w (attachmentChart d (v,h))≤0 := by
  change (_ ∈ range (innerRing d).map ∨ _ ∈ portLip d η w b) ↔ _
  rw [hring,portLip_iff]
  simp only [portFunction,(attachmentChart d).symm_apply_apply,neg_nonpos]
  constructor
  · rintro (hh|⟨_,_,hh⟩)
    · exact roundedFace_contains hη _ (Or.inl hh)
    · exact hh
  · intro hh
    by_cases hle : h≤0
    · exact Or.inl hle
    · refine Or.inr ⟨?_,⟨(le_of_not_ge hle),hb⟩,hh⟩
      by_contra! hlarge
      have hs := (sq_lt_sq₀ (by positivity : 0≤2*w) (norm_nonneg v)).mpr hlarge
      have hplanar := (roundedFace_planar hη (v,h) (by
        change w^2+2*η≤‖v‖^2
        nlinarith [sq_nonneg w])).mp hh
      exact hle hplanar

/-- The original annulus already supplies all local charts outside the
closed lip, even if the handle crosses its physical image elsewhere. -/
theorem annularEnd_away {η w b : ℝ} :
    EqOn (fun y : Hairpin.Ambient d => y∈annularEnd d η w b)
      (fun y => y∈range (innerRing d).map) (portLip d η w b)ᶜ := by
  intro y hy
  exact propext (or_iff_left hy)

/-- In the outgoing overlap the same end is exactly the solid transverse disk. -/
theorem annularEnd_cylinder {η w b : ℝ} (hη : 0<η) (hηw : η≤w^2) (hw : 0<w)
    (v : PortPlane d) (h : ℝ) (hl : 2*η≤h) (hb : h≤b)
    (hring : attachmentChart d (v,h)∈range (innerRing d).map ↔ h≤0) :
    attachmentChart d (v,h)∈annularEnd d η w b ↔ ‖v‖≤w := by
  rw [annularEnd_local hη hηw hw v h hb hring]
  simp only [portFunction,(attachmentChart d).symm_apply_apply,neg_nonpos]
  exact (roundedFace_cylindrical hη (v,h) hl).trans (sq_le_sq₀ (norm_nonneg v) hw.le)

end ExtendibilityPaper.SectionNine.HairpinJoin

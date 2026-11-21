import ExtendibilityPaper.SectionNine.BridgeFrameProfileChange

/-! Only the interior quotient and two endpoint germs are needed for a
smooth change between different axial width profiles. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry

/-- One-sided smooth positive extensions of the width quotient at both
attachments glue to its smooth interior values. -/
theorem extend_width_quotient (q : ℝ→ℝ) (hq : ContDiffOn ℝ ∞ q (Ioo 0 1))
    (pos : ∀ s∈Icc (0:ℝ) 1, 0<q s)
    (l r : ℝ→ℝ) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    (lp : ∀ s, 0<l s) (rp : ∀ s, 0<r s)
    (hn : q=ᶠ[𝓝[Icc 0 1] 0] l) (hf : q=ᶠ[𝓝[Icc 0 1] 1] r) :
    ∃ u : ℝ→ℝ, ContDiff ℝ ∞ u ∧ (∀ s,0<u s) ∧ EqOn u q (Icc 0 1) := by
  let u (s : ℝ) := if s<0 then l s else if 1<s then r s else q s
  have mid : EqOn u q (Icc 0 1) := fun s hs => by simp [u,not_lt.mpr hs.1,not_lt.mpr hs.2]
  refine ⟨u,contDiff_iff_contDiffAt.mpr (fun s => ?_),fun s => ?_,mid⟩
  · rcases lt_trichotomy s 0 with below|zero|above
    · exact hl.contDiffAt.congr_of_eventuallyEq (by filter_upwards [Iio_mem_nhds below] with t ht; change t<0 at ht; simp [u,ht])
    · subst s
      apply hl.contDiffAt.congr_of_eventuallyEq
      filter_upwards [eventually_nhdsWithin_iff.mp hn,Iio_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht ht'
      by_cases h : t<0
      · simp [u,h]
      · let hi : t∈Icc (0:ℝ) 1 := ⟨le_of_not_gt h,ht'.le⟩
        exact (mid hi).trans (ht hi)
    · rcases lt_trichotomy s 1 with below|one|above'
      · apply ((hq s ⟨above,below⟩).contDiffAt (isOpen_Ioo.mem_nhds ⟨above,below⟩)).congr_of_eventuallyEq
        filter_upwards [isOpen_Ioo.mem_nhds ⟨above,below⟩] with t ht using mid ⟨ht.1.le,ht.2.le⟩
      · subst s; apply hr.contDiffAt.congr_of_eventuallyEq
        filter_upwards [eventually_nhdsWithin_iff.mp hf,Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht ht'
        change 0<t at ht'
        by_cases h : 1<t
        · simp [u,not_lt.mpr ht'.le,h]
        · let hi : t∈Icc (0:ℝ) 1 := ⟨ht'.le,le_of_not_gt h⟩
          exact (mid hi).trans (ht hi)
      · apply hr.contDiffAt.congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds above'] with t ht
        change 1<t at ht
        simp [u,not_lt.mpr (zero_le_one.trans ht.le),ht]
  · by_cases h : s<0
    · simpa [u,h] using lp s
    · by_cases h' : 1<s
      · simpa [u,h,h'] using rp s
      · simpa [u,h,h'] using pos s ⟨le_of_not_gt h,le_of_not_gt h'⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

private theorem change_section (w v u : ℝ→ℝ) (pos : ∀ s, 0<u s) (I : Set ℝ) (hw : ∀ s∈I, v s=u s*w s) :
    radialScale (V:=V) u '' {z : ℝ × V | z.1∈I ∧ ‖z.2‖∈Icc 0 (w z.1)}=
      {z : ℝ × V | z.1∈I ∧ ‖z.2‖∈Icc 0 (v z.1)} := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩; refine ⟨hy.1,norm_nonneg _,?_⟩
    change ‖u y.1 • y.2‖≤v y.1
    rw [hw _ hy.1,norm_smul,Real.norm_eq_abs,abs_of_pos (pos _)]
    exact mul_le_mul_of_nonneg_left hy.2.2 (pos _).le
  · intro hz
    refine ⟨(z.1,(u z.1)⁻¹ • z.2),⟨hz.1,norm_nonneg _,?_⟩,Prod.ext rfl (smul_inv_smul₀ (pos _).ne' _)⟩
    change ‖(u z.1)⁻¹ • z.2‖≤w z.1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos _)),inv_mul_le_iff₀ (pos _)]
    exact (hw _ hz.1) ▸ hz.2.2

private theorem change_face (w v u : ℝ→ℝ) (pos : ∀ s, 0<u s) (j : ℝ) (hw : v j=u j*w j) :
    radialScale (V:=V) u '' {z : ℝ × V | z.1=j ∧ ‖z.2‖∈Icc 0 (w j)}=
      {z : ℝ × V | z.1=j ∧ ‖z.2‖∈Icc 0 (v j)} := by
  apply (change_section (V:=V) (fun _ => w j) (fun _ => v j) u pos {j} _)
  rintro s rfl; exact hw

variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} {a b : MarkedAnnularEnd f}

theorem MaterialBridgeChart.change_radius {w v : ℝ→ℝ} (B : MaterialBridgeChart a b (radiusProfile w) V)
    (u : ℝ→ℝ) (hu : ContDiff ℝ ∞ u) (hp : ∀ s, 0<u s) (hw : ∀ s∈Icc (0:ℝ) 1, v s=u s*w s) :
    Nonempty (MaterialBridgeChart a b (radiusProfile v) V) :=
  B.reprofile u hu hp (change_section w v u hp _ hw) (change_face w v u hp 0 (hw _ ⟨le_rfl,zero_le_one⟩))
    (change_face w v u hp 1 (hw _ ⟨zero_le_one,le_rfl⟩))

end ExtendibilityPaper.SectionNine.BridgeFrame

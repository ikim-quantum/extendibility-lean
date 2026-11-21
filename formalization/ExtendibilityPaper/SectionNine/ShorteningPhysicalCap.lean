import ExtendibilityPaper.SectionNine.ShorteningBentChart

/-! Smooth filled caps in the physical coordinates of a hairpin. The material
parameter runs over [-2,2], beyond both joints at ±√2. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Set Metric Real
open scoped Manifold ContDiff RealInnerProductSpace
variable {d : ℕ}

private def composeDisk (F : SmoothDiskEmbedding (d+2)) (g : Hairpin.Ambient d → Hairpin.Ambient d)
    (hg : ContDiff ℝ ∞ g) (hi : InjOn g F.image)
    (hd : ∀ x ∈ F.image, Function.Injective (fderiv ℝ g x)) : SmoothDiskEmbedding (d+2) where
  map := ⟨g ∘ F.map,hg.contMDiff.comp F.map.contMDiff⟩
  injective := fun x y he => F.injective (hi (mem_range_self x) (mem_range_self y) he)
  differential_injective := by
    intro x
    change Function.Injective (mfderiv _ _ (g ∘ F.map) x)
    rw [mfderiv_comp x (hg.contMDiff.mdifferentiableAt (by simp)) (F.map.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact (hd _ (mem_range_self x)).comp (F.differential_injective x)

def physicalCapMap (d : ℕ) (x : Hairpin.Ambient d) :=
  Hairpin.bendChart d 0 1 ((2:ℝ) • x)

private theorem twice_transverse (x : Hairpin.Ambient d) :
    Hairpin.transverse d ((2:ℝ) • x) = (2:ℝ) • Hairpin.transverse d x := by
  simp [Hairpin.transverse,Hairpin.plane,smul_sub,smul_smul]

private theorem injective_on_strip {δ : ℝ}
    (hδ : ∀ x y : ℝ, ∀ z : Hairpin.Ambient d,
      dist z (Hairpin.core d 0 1 x) ≤ δ → dist z (Hairpin.core d 0 1 y) ≤ δ →
      ⟪Hairpin.core d 0 1 x-z,deriv (Hairpin.core d 0 1) x⟫=0 →
      ⟪Hairpin.core d 0 1 y-z,deriv (Hairpin.core d 0 1) y⟫=0 → x=y) :
    InjOn (Hairpin.bendChart d 0 1) {x | ‖Hairpin.transverse d x‖ ≤ δ} := by
  intro x hx y hy he
  let n (z : Hairpin.Ambient d) := Hairpin.normalFrame (z 0) (Hairpin.transverse d z)
  have hn (z : Hairpin.Ambient d) :
      ⟪n z,deriv (Hairpin.core d 0 1) (z 0)⟫=0 := by
    dsimp only [n]
    rw [Hairpin.normalFrame_coordinates]
    simp [Hairpin.transverse]
  have hd (z : Hairpin.Ambient d) : dist (Hairpin.bendChart d 0 1 z) (Hairpin.core d 0 1 (z 0)) =
      ‖Hairpin.transverse d z‖ := by simp [Hairpin.bendChart,dist_eq_norm,Hairpin.normalFrame_norm]
  have hp (z : Hairpin.Ambient d) : ⟪Hairpin.core d 0 1 (z 0)-Hairpin.bendChart d 0 1 z,
      deriv (Hairpin.core d 0 1) (z 0)⟫=0 := by
    change ⟪_ - (_+n z),_⟫=0
    simp [hn]
  have hax := hδ (x 0) (y 0) (Hairpin.bendChart d 0 1 x)
    ((hd x).trans_le hx) (he ▸ (hd y).trans_le hy) (hp x) (he ▸ hp y)
  change Hairpin.core d 0 1 (x 0)+n x = Hairpin.core d 0 1 (y 0)+n y at he
  rw [hax] at he
  have hh := add_left_cancel he
  unfold n at hh
  rw [hax] at hh
  have htrans := Hairpin.normalFrame_injective _ hh
  simpa [Hairpin.transverse,hax] using htrans

/-- A dimension-dependent radius works for every smooth material profile.
On the protected material interval the physical sections have exactly the
given radius after accounting for the factor two in the core chart. -/
theorem exists_marked_physicalCap (d : ℕ) :
    ∃ δ > 0, ∀ {a : ℝ} (ha : 0 < a) (ha' : a < 1) {R : ℝ → ℝ}
      (hR : ContDiff ℝ ∞ R) (hpos : ∀ t, 0 < R t) (_ : ∀ t, R t ≤ δ),
      ∃ F : SmoothDiskEmbedding (d+2),
        ∀ x, F.map x = physicalCapMap d ((materialCap ha ha' hR hpos).map x) := by
  obtain ⟨s,hs,hreg⟩ := Hairpin.bendChart_uniform_regular d (-2) 2
  obtain ⟨k,hk,hk'⟩ := Hairpin.unit_normal_radius d
  let δ := min s k/2
  refine ⟨δ,div_pos (lt_min hs hk) (by norm_num),?_⟩
  intro a ha ha' R hR hpos hsmall
  let D : SmoothDiskEmbedding (d+2) := materialCap ha ha' hR hpos
  let g := physicalCapMap d
  have hg : ContDiff ℝ ∞ g := (Hairpin.smooth_bendChart d 0 1).comp
    (f := fun x => (2:ℝ) • x) (by fun_prop)
  have hen (x : Hairpin.Ambient d) (hx : x ∈ D.image) :
      ‖Hairpin.transverse d ((2:ℝ) • x)‖ ≤ min s k := by
    have hh := (materialCap_enclosed ha ha' hR hpos hx).2.trans (hsmall _)
    rw [twice_transverse,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    dsimp [δ] at hh
    linarith
  have hj : InjOn g D.image := by
    intro x hx y hy he
    apply smul_right_injective (Hairpin.Ambient d) (by norm_num : (2:ℝ) ≠ 0)
    exact injective_on_strip hk' ((hen _ hx).trans (min_le_right _ _)) ((hen _ hy).trans (min_le_right _ _)) he
  have hD (x : Hairpin.Ambient d) (hx : x ∈ D.image) : Function.Injective (fderiv ℝ g x) := by
    let double := (2:ℝ) • ContinuousLinearMap.id ℝ (Hairpin.Ambient d)
    have hx' := (materialCap_enclosed ha ha' hR hpos hx).1
    have hax : ((2:ℝ) • x) 0 ∈ Icc (-2:ℝ) 2 := by
      obtain ⟨hl,hu⟩ := abs_le.mp hx'
      change -2 ≤ 2*x 0 ∧ 2*x 0 ≤ 2
      constructor <;> linarith
    change Function.Injective (fderiv ℝ (Hairpin.bendChart d 0 1 ∘ double) x)
    rw [fderiv_comp x ((Hairpin.smooth_bendChart d 0 1).differentiable (by simp) _) double.differentiableAt,
      double.fderiv]
    exact (hreg _ hax ((hen _ hx).trans (min_le_left _ _))).comp
      (smul_right_injective (Hairpin.Ambient d) (by norm_num : (2:ℝ)≠0))
  exact ⟨composeDisk D g hg hj hD,fun _ => rfl⟩

theorem exists_physicalCap (d : ℕ) :
    ∃ δ > 0, ∀ {a : ℝ} (ha : 0 < a) (ha' : a < 1) {R : ℝ → ℝ}
      (hR : ContDiff ℝ ∞ R) (hpos : ∀ t, 0 < R t) (_ : ∀ t, R t ≤ δ),
      ∃ F : SmoothDiskEmbedding (d+2),
        F.image = physicalCapMap d '' (materialCap ha ha' hR hpos).image := by
  obtain ⟨δ,hδ,h⟩ := exists_marked_physicalCap d
  refine ⟨δ,hδ,?_⟩
  intro a ha ha' R hR hpos hb
  obtain ⟨F,hF⟩ := h ha ha' hR hpos hb
  exact ⟨F,(congrArg range (funext hF)).trans (range_comp (physicalCapMap d) (materialCap ha ha' hR hpos).map)⟩

/-- Translate and dilate a capped disk to physical length units. -/
theorem cap_affine_image (D : SmoothDiskEmbedding (d+2)) (L : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ F : SmoothDiskEmbedding (d+2), F.image = (fun x => Hairpin.plane d L 0+r • x) '' D.image := by
  let e (x : Hairpin.Ambient d) := Hairpin.plane d L 0+r • x
  have he : ContDiff ℝ ∞ e := by unfold e; fun_prop
  have hin : Function.Injective e := fun x y h => smul_right_injective _ hr.ne' (add_left_cancel h)
  have hreg (x : Hairpin.Ambient d) : Function.Injective (fderiv ℝ e x) := by
    let f := r • ContinuousLinearMap.id ℝ (Hairpin.Ambient d)
    have hd : HasFDerivAt e f x := f.hasFDerivAt.const_add _
    rw [hd.fderiv]
    exact smul_right_injective _ hr.ne'
  refine ⟨composeDisk D e he hin.injOn (fun x _ => hreg x),?_⟩
  exact range_comp e D.map

end ExtendibilityPaper.SectionNine.Retraction

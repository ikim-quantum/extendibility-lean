import ExtendibilityPaper.Geometry.SmoothDiskInteriorSupportedMotion

/-! Shrinking an arbitrary smooth embedded disk in material coordinates
preserves its original physical enclosure and all pairwise clearances. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeDisk
open Geometry
variable {d : ℕ} [NeZero d]

def center : RoundBall.Source d := ⟨0, mem_closedBall_self (by norm_num)⟩

def shrinkSource (s : I) (x : RoundBall.Source d) : RoundBall.Source d :=
  ⟨s.val • x.val, by
    have hx : ‖x.val‖≤1 := by simpa only [mem_closedBall, dist_zero_right] using x.property
    simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1] using
      (mul_le_mul s.property.2 hx (norm_nonneg x.val) zero_le_one)⟩

omit [NeZero d] in
theorem continuous_shrinkSource :
    Continuous (fun z : I×RoundBall.Source d => shrinkSource z.1 z.2) :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem smooth_shrinkSource (s : I) :
    ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (shrinkSource (d:=d) s) := by
  apply (RoundBall.contMDiff_iff_coe d).mpr
  exact (contMDiff_const : ContMDiff (𝓡∂ d) 𝓘(ℝ,ℝ) ∞ (fun _ : RoundBall.Source d => s.val)).smul
    (RoundBall.contMDiff_coe d)

theorem shrinkSource_derivative_injective (s : I) (hs : 0<s.val) (x : RoundBall.Source d) :
    Function.Injective (mfderiv (𝓡∂ d) (𝓡∂ d) (shrinkSource s) x) := by
  let c := fun z : RoundBall.Source d => z.val
  have h := mfderiv_comp x ((RoundBall.contMDiff_coe d).mdifferentiableAt (by simp))
    ((smooth_shrinkSource s).mdifferentiableAt (by simp))
  have he : c ∘ shrinkSource s = RoundBall.physicalMap d 0 s.val := by
    funext z
    change s.val • z.val = (0 : Ambient d) + s.val • z.val
    rw [zero_add]
  change mfderiv (𝓡∂ d) (𝓡 d) (c ∘ shrinkSource s) x = _ at h
  rw [he] at h
  intro v w hvw
  apply (RoundBall.immersion d 0 s.val hs).differential_injective x
  change (mfderiv (𝓡∂ d) (𝓡 d) (RoundBall.physicalMap d 0 s.val) x) v =
    (mfderiv (𝓡∂ d) (𝓡 d) (RoundBall.physicalMap d 0 s.val) x) w
  rw [h]
  exact congrArg (mfderiv (𝓡∂ d) (𝓡 d) c (shrinkSource s x)) hvw

def shrink (F : SmoothDiskEmbedding d) (s : I) (hs : 0<s.val) : SmoothDiskEmbedding d where
  map := ⟨fun x => F.map (shrinkSource s x), F.map.contMDiff.comp (smooth_shrinkSource s)⟩
  injective := F.injective.comp (fun _ _ h => Subtype.ext
    (smul_right_injective (Ambient d) hs.ne' (congrArg Subtype.val h)))
  differential_injective x := by
    change Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (F.map ∘ shrinkSource s) x)
    rw [mfderiv_comp x (F.map.contMDiff.mdifferentiableAt (by simp))
        ((smooth_shrinkSource s).mdifferentiableAt (by simp))]
    exact (F.differential_injective _).comp (shrinkSource_derivative_injective s hs x)

theorem shrink_subset (F : SmoothDiskEmbedding d) (s : I) (hs : 0<s.val) :
    (shrink F s hs).image ⊆ F.image := by
  rintro _ ⟨x,rfl⟩
  exact ⟨shrinkSource s x,rfl⟩

theorem shrink_at_one (F : SmoothDiskEmbedding d) (x : RoundBall.Source d) :
    (shrink F 1 (by norm_num)).map x = F.map x := by
  apply congrArg F.map
  exact Subtype.ext (one_smul ℝ _)

theorem shrink_clearance (F G : SmoothDiskEmbedding d) {δ : ℝ}
    (hδ : ∀ x∈F.image, ∀y∈G.image, δ≤dist x y)
    (s t : I) (hs : 0<s.val) (ht : 0<t.val) :
    ∀ x∈(shrink F s hs).image, ∀ y∈(shrink G t ht).image, δ≤dist x y :=
  fun _ hx _ hy => hδ _ (shrink_subset F s hs hx) _ (shrink_subset G t ht hy)

/-- The shrink fits in every prescribed physical neighborhood of the
material center at a strictly positive scale. -/
theorem exists_shrink_in_ball (F : SmoothDiskEmbedding d) {r : ℝ} (hr : 0<r) :
    ∃ ε : ℝ, 0<ε ∧ ε<1 ∧ ∀ (s : I) (hs : 0<s.val), s.val≤ε →
      (shrink F s hs).image ⊆ ball (F.map center) r := by
  have hc := Metric.continuousAt_iff.mp (F.map.contMDiff.continuous.continuousAt (x := center)) r hr
  obtain ⟨δ,hδ,hsmall⟩ := hc
  let ε := min (δ/2) (1/2)
  refine ⟨ε,lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro s hs hε y hy
  obtain ⟨x,rfl⟩ := hy
  apply hsmall
  have hx : ‖x.val‖≤1 := by simpa only [mem_closedBall, dist_zero_right] using x.property
  change dist (s.val • x.val) 0 < δ
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.le]
  exact (mul_le_of_le_one_right hs.le hx).trans_lt
    (hε.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))

end ExtendibilityPaper.SectionNine.BridgeDisk

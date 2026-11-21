import ExtendibilityPaper.SectionNine.BridgeFrameTracking
import ExtendibilityPaper.SectionNine.BridgeFrameCoreExtension
import ExtendibilityPaper.Geometry.SmoothLocalAffineStraightening

/-! Parametrized shrinking of a marked disk in an open chart. The motion
on the entire disk is specified pointwise, including the rim. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {m : ℕ}
local notation "E" => Ambient m

/-- Shrink any closed subdisk contained in a smooth open disk chart. An
ambient isotopy implements the original chart's material coordinates at
every point, and has compact support inside the chart target. -/
theorem shrink_parametrized_disk (e : OpenPartialHomeomorph E E)
    (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target)
    {r k : ℝ} (hk : 0<k) (small : k≤1) (inside : closedBall 0 r ⊆ e.source) :
    ∃ (K : Set E) (H : ℝ → E ≃ₘ[ℝ] E), IsCompact K ∧ K ⊆ e.target ∧
      ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t∈Icc (0:ℝ) 1, EqOn (H t) id Kᶜ) ∧
      ∀ x∈closedBall 0 r, H 1 (e x)=e (k • x) := by
  let B := closedBall (0:E) r
  let T := e '' B
  have Bc : IsCompact B := isCompact_closedBall _ _
  have Tc : IsCompact T := Bc.image_of_continuousOn (e.continuousOn.mono inside)
  have sub : T ⊆ e.target := image_subset_iff.mpr (fun x hx => e.map_source (inside hx))
  obtain ⟨δ,hδ,hK⟩ := Tc.exists_cthickening_subset_open e.open_target sub
  let K := cthickening δ T
  have compactK : IsCompact K := Tc.cthickening
  have intK : T ⊆ interior K := (self_subset_thickening hδ _).trans
    (interior_maximal (thickening_subset_cthickening δ _) isOpen_thickening)
  obtain ⟨χ,sχ,_,hχ,one⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) isOpen_interior Tc.isClosed intK
  obtain ⟨F,sF,U,_,BU,_,eqF⟩ := smooth_extension_at_compact Bc e.open_source inside e
    (fun _ hx => se.contDiffAt (e.open_source.mem_nhds hx))
  obtain ⟨J,sJ,V,_,TV,_,eqJ⟩ := smooth_extension_at_compact Tc e.open_target sub e.symm
    (fun _ hx => si.contDiffAt (e.open_target.mem_nhds hx))
  let a (t : ℝ) := 1 + Real.smoothTransition t * (k-1)
  have sa : ContDiff ℝ ∞ a := contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have interval (t : ℝ) : a t ∈ Icc k 1 := by
    dsimp [a]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one t))
      (sub_nonneg.mpr small),mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg t) (sub_nonpos.mpr small)]
  have pos (t : ℝ) := hk.trans_le (interval t).1
  have scale (t : ℝ) {x : E} (hx : x∈B) : a t • x ∈ B := by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg (pos t).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (interval t).2).trans (mem_closedBall_zero_iff.mp hx)
  let G (t u : ℝ) (z : E) := z + χ z • (F ((a u/a t) • J z)-F (J z))
  have sg : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × E => G p.1.1 p.1.2 p.2) := by
    have st : ContDiff ℝ ∞ (fun z : (ℝ×ℝ)×E => a z.1.1) := sa.comp (contDiff_fst.comp contDiff_fst)
    have su : ContDiff ℝ ∞ (fun z : (ℝ×ℝ)×E => a z.1.2) := sa.comp (contDiff_snd.comp contDiff_fst)
    exact contDiff_snd.add ((sχ.comp contDiff_snd).smul
      ((sF.comp ((su.div st (fun p => (pos p.1.1).ne')).smul (sJ.comp contDiff_snd))).sub ((sF.comp sJ).comp contDiff_snd)))
  have fixed (t u : ℝ) (z : E) (hz : z∉K) : G t u z=z := by
    have h : χ z=0 := notMem_support.mp (hχ ▸ fun hi => hz (interior_subset hi))
    simp [G,h]
  obtain ⟨L,_,cover⟩ := compactK.isBounded.subset_ball_lt 0 0
  let P (t : ℝ) : B ⊕ (Kᶜ : Set E) → E := Sum.elim (fun x => e (a t • x.val)) Subtype.val
  obtain ⟨H,sH,start,track⟩ := realize_increments G P sg (fun t x => by simp [G,(pos t).ne']) L
    (fun t u x hx => fixed t u x (fun h => (not_lt_of_ge hx.le) (mem_ball_zero_iff.mp (cover h))))
    (by
      intro t _ u _ z
      cases z with
      | inr x => exact fixed t u x x.property
      | inl x =>
        let y := a t • x.val
        have yB : y∈B := scale t x.property
        have fy : e y∈T := ⟨y,yB,rfl⟩
        have jy : J (e y)=y := (eqJ (TV fy)).trans (e.left_inv (inside yB))
        have rescale : (a u/a t) • y=a u • x.val := by rw [show y=a t • x.val from rfl,smul_smul,div_mul_cancel₀ _ (pos t).ne']
        change e y+χ (e y) • (F ((a u / a t) • J (e y))-F (J (e y))) = e (a u • x.val)
        rw [(one _).mp fy,jy,rescale,eqF (BU yB),eqF (BU (scale u x.property)),one_smul]
        abel)
  refine ⟨K,H,compactK,hK,sH,start,fun t ht x hx => track t ht (Sum.inr ⟨x,hx⟩),?_⟩
  intro x hx
  simpa [P,a] using track 1 ⟨zero_le_one,le_rfl⟩ (Sum.inl ⟨x,hx⟩)

end ExtendibilityPaper.SectionNine.BridgeSpine

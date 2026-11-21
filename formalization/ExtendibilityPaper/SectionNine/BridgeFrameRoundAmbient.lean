import ExtendibilityPaper.SectionNine.BridgeFrameRoundPair
import ExtendibilityPaper.SectionNine.BridgeFrameTracking

/-! Place two separated round marked annuli using a single actual smooth
ambient isotopy. The entire original tube is carried by the same maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ}

/-- For strictly positive clearance there is a single whole-space
diffeomorphism at every time; its endpoint matches both shells and their
designated inner attaching points. No choice of material tube is involved. -/
theorem place_round_pair_ambient (hd : 2≤d) (e f e' f' : RoundMarkedEnd d) {δ : ℝ} (hδ : 0<δ)
    (hsep : ∀ x∈e.filled, ∀ y∈f.filled, δ≤dist x y)
    (hsep' : ∀ x∈e'.filled, ∀ y∈f'.filled, δ≤dist x y) :
    ∃ A : ℝ → Ambient d ≃ₘ[ℝ] Ambient d, ContDiff ℝ ∞ (fun z : ℝ × Ambient d => A z.1 z.2) ∧
      (∀ x, A 0 x=x) ∧ A 1 e.mark=e'.mark ∧ A 1 f.mark=f'.mark ∧
      A 1 '' e.filled=e'.filled ∧ A 1 '' f.filled=f'.filled ∧
      A 1 '' e.shell=e'.shell ∧ A 1 '' f.shell=f'.shell ∧
      ∀ t∈Icc (0:ℝ) 1, ∀ x∈A t '' e.filled, ∀ y∈A t '' f.filled, δ≤dist x y := by
  have dis {E F : Set (Ambient d)} (h : ∀ x∈E, ∀ y∈F, δ≤dist x y) : Disjoint E F := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (not_le_of_gt hδ) (by simpa using h x hx x hy)
  obtain ⟨P,Q,_,hclear⟩ := place_round_pair hd e f e' f' hδ.le
    ((dis hsep).mono interior_subset interior_subset) ((dis hsep').mono interior_subset interior_subset)
    hsep hsep'
  obtain ⟨A,hA,hA₀,h⟩ := simultaneous_tracking P.family Q.family (isCompact_closedBall e.center e.radius)
    (isCompact_closedBall f.center f.radius) P.smooth Q.smooth (fun t _ => dis (hclear t))
  have he (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : EqOn (A t) (P.family t) e.filled :=
    fun x hx => by simpa only [P.start] using (h _ ht).1 x hx
  have hf (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : EqOn (A t) (Q.family t) f.filled :=
    fun x hx => by simpa only [Q.start] using (h _ ht).2 x hx
  have hm (a : RoundMarkedEnd d) : a.mark∈a.filled := by
    change dist a.mark a.center≤a.radius
    rw [a.at_inner]; linarith [a.positive]
  have h1 : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨A,hA,hA₀,(he 1 h1 (hm e)).trans P.marked,(hf 1 h1 (hm f)).trans Q.marked,
    (he 1 h1).image_eq.trans P.filling,(hf 1 h1).image_eq.trans Q.filling,
    ((he 1 h1).mono sdiff_subset).image_eq.trans P.shell,((hf 1 h1).mono sdiff_subset).image_eq.trans Q.shell,?_⟩
  intro t ht
  rw [(he t ht).image_eq,(hf t ht).image_eq]
  exact hclear t

end ExtendibilityPaper.SectionNine.BridgeFrame

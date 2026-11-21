import ExtendibilityPaper.SectionNine.BridgeFrameWidth
import ExtendibilityPaper.SectionNine.BridgeFramePorts

/-! Shrink an already flat material attachment to any smaller positive
width with the material cap itself and its physical filling fixed as sets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem thin_labelled_flat_cap (heights : Set ℝ) (p : E) (B : (ℝ × V) ≃L[ℝ] E) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hst : ∀ k∈Icc (0:ℝ) 1, MapsTo (compress k) K K)
    {U F S : Set E} (hU : IsOpen U) (hUF : U⊆F)
    (hin : (fun z => p+B z) '' K⊆U)
    (hside : ∀ x∈U, x∈S ↔ (B.symm (x-p)).1∈heights)
    (l : ℝ → ℝ) (hl : ContDiff ℝ ∞ l) (hp : ∀ t, 0<l t) (hl₀ : l 0=1)
    (hle : ∀ t∈Icc (0:ℝ) 1, l t≤1) :
    ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧ (∀ x, H 0 x=x) ∧
      ∀ t∈Icc (0:ℝ) 1, (∀ z∈K, H t (p+B z)=p+B (compress (l t) z)) ∧
        H t '' F=F ∧ H t '' S=S ∧ ∀ x∉U, H t x=x := by
  let A (z : ℝ × V) := p+B z
  let h (x : E) := (B.symm (x-p)).1
  let y (x : E) := (B.symm (x-p)).2
  have hA : Continuous A := continuous_const.add B.continuous
  have hc := hK.image hA
  obtain ⟨R,_,hR⟩ := hc.isBounded.subset_ball_lt 0 0
  obtain ⟨χ,hχ,_,hs,hval⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    (hU.inter isOpen_ball) hc.isClosed (subset_inter hin hR)
  let G (a b : ℝ) (x : E) := x+B (0,(χ x*(l b/l a-1)) • y x)
  let P (t : ℝ) : K ⊕ ↥(Uᶜ) → E := Sum.elim (fun z => A (compress (l t) z.val)) Subtype.val
  have hzero (x : E) (hx : x∉U∩ball 0 R) : χ x=0 := notMem_support.mp (hs ▸ hx)
  have hy : ContDiff ℝ ∞ y := contDiff_snd.comp (B.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have hG : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => G z.1.1 z.1.2 z.2) := by
    have hr : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => l z.1.2/l z.1.1) :=
      (hl.comp (contDiff_snd.comp contDiff_fst)).div (hl.comp (contDiff_fst.comp contDiff_fst)) (fun z => (hp _).ne')
    exact contDiff_snd.add (B.contDiff.comp (contDiff_const.prodMk (((hχ.comp contDiff_snd).mul
      (hr.sub contDiff_const)).smul (hy.comp contDiff_snd))))
  obtain ⟨H,hH,h₀,hlabel,ht⟩ := realize_increments_preserving h G P hG
    (fun a x => by simp [G,(hp a).ne']) R
    (fun a b x hx => by simp [G,hzero x (fun hh => (not_lt_of_ge hx.le) (by simpa using hh.2))])
    (fun a b x => by
      change (B.symm ((x+B (0,(χ x*(l b/l a-1)) • y x))-p)).1=_
      rw [show x+B (0,(χ x*(l b/l a-1)) • y x)-p=(x-p)+B (0,(χ x*(l b/l a-1)) • y x) by abel,
        map_add,B.symm_apply_apply]
      simp [h])
    (by
      intro a ha b _ z
      cases z with
      | inl z =>
        have hz := hst _ ⟨(hp a).le,hle a ha⟩ z.property
        have hχ₁ := (hval _).mp (mem_image_of_mem A hz)
        change A (compress (l a) z.val)+B (0,(χ (A (compress (l a) z.val))*(l b/l a-1)) •
          y (A (compress (l a) z.val)))=A (compress (l b) z.val)
        rw [hχ₁,one_mul]
        simp only [A,y,add_sub_cancel_left,B.symm_apply_apply,compress,add_assoc,←map_add]
        congr 2
        apply Prod.ext (by simp)
        change l a • z.val.2 + (l b/l a-1) • (l a • z.val.2)=l b • z.val.2
        rw [smul_smul,←add_smul]
        congr 1
        field_simp [(hp a).ne']
        ring
      | inr z => simp [P,G,hzero z.val (fun h => z.property h.1)])
  refine ⟨H,hH,h₀,?_⟩
  intro t hi
  have hfix (x : E) (hx : x∉U) : H t x=x := ht _ hi (Sum.inr ⟨x,hx⟩)
  have hUH := image_eq_of_fixed_exterior (show U⊆U from Subset.rfl) (H t) hfix
  have hs' (x : E) : H t x∈S ↔ x∈S := by
    by_cases hx : x∈U
    · have hm : H t x∈U := hUH ▸ mem_image_of_mem (H t) hx
      rw [hside _ hm,hside _ hx]
      change h (H t x)∈heights ↔ h x∈heights
      rw [hlabel]
    · rw [hfix _ hx]
  refine ⟨fun z hz => ?_,image_eq_of_fixed_exterior hUF (H t) hfix,?_,hfix⟩
  · simpa [P,A,compress,hl₀] using ht t hi (Sum.inl ⟨z,hz⟩)
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact (hs' _).mpr hz
    · intro hx
      obtain ⟨z,rfl⟩ := (H t).surjective x
      exact ⟨z,(hs' _).mp hx,rfl⟩

theorem thin_flat_cap (p : E) (B : (ℝ × V) ≃L[ℝ] E) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hst : ∀ k∈Icc (0:ℝ) 1, MapsTo (compress k) K K)
    {U F S : Set E} (hU : IsOpen U) (hUF : U⊆F)
    (hin : (fun z => p+B z) '' K⊆U)
    (hside : ∀ x∈U, x∈S ↔ (B.symm (x-p)).1≤0)
    (l : ℝ → ℝ) (hl : ContDiff ℝ ∞ l) (hp : ∀ t, 0<l t) (hl₀ : l 0=1)
    (hle : ∀ t∈Icc (0:ℝ) 1, l t≤1) :
    ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧ (∀ x, H 0 x=x) ∧
      ∀ t∈Icc (0:ℝ) 1, (∀ z∈K, H t (p+B z)=p+B (compress (l t) z)) ∧
        H t '' F=F ∧ H t '' S=S ∧ ∀ x∉U, H t x=x :=
  thin_labelled_flat_cap (Iic 0) p B hK hst hU hUF hin hside l hl hp hl₀ hle

end ExtendibilityPaper.SectionNine.BridgeFrame

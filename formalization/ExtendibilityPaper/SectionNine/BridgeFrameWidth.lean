import ExtendibilityPaper.SectionNine.BridgeFrameInverse

/-! Physical realization of transverse thinning on a whole embedded
attachment chart, supported inside its own filled end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def compress (k : ℝ) (z : ℝ × V) : ℝ × V := (z.1,k • z.2)

omit [CompleteSpace V] in
theorem smooth_compress : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × V) => compress z.1 z.2) :=
  (contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))

/-- A compact marked port may be thinned by any smooth strictly positive
width schedule. The entire ambient cap is carried by diffeomorphisms
fixing everything outside the prescribed open support. -/
theorem thin_port {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g) {K : Set (ℝ × V)}
    (hK : IsCompact K) (hi : InjOn g K) (hr : ∀ x∈K, (fderiv ℝ g x).IsInvertible)
    (hst : ∀ k∈Icc (0:ℝ) 1, MapsTo (compress k) K K)
    {U : Set E} (hU : IsOpen U) (hinside : g '' K⊆U)
    (l : ℝ → ℝ) (hl : ContDiff ℝ ∞ l) (hp : ∀ t, 0<l t) (hl₀ : l 0=1)
    (hle : ∀ t∈Icc (0:ℝ) 1, l t≤1) :
    ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧
      (∀ x, H 0 x=x) ∧ ∀ t∈Icc (0:ℝ) 1,
      (∀ x∈K, H t (g x)=g (compress (l t) x)) ∧ ∀ x∉U, H t x=x := by
  obtain ⟨j,hj,hjg⟩ := compact_sheet_inverse hg hK hi hr
  have hc := hK.image hg.continuous
  obtain ⟨R,_,hR⟩ := hc.isBounded.subset_ball_lt 0 0
  obtain ⟨χ,hχ,_,hs,hval⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (hU.inter (isOpen_ball (x:= (0:E)) (ε:=R))) hc.isClosed (subset_inter hinside hR)
  let G (a b : ℝ) (x : E) := x + χ x • (g (compress (l b/l a) (j x)) - g (j x))
  let P (t : ℝ) : K ⊕ ↥(Uᶜ) → E := Sum.elim (fun z => g (compress (l t) z.val)) Subtype.val
  have hzero (x : E) (hx : x∉U∩ball 0 R) : χ x=0 := notMem_support.mp (hs ▸ hx)
  have hG : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => G z.1.1 z.1.2 z.2) := by
    have hl' : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => l z.1.2/l z.1.1) :=
      (hl.comp (contDiff_snd.comp contDiff_fst)).div (hl.comp (contDiff_fst.comp contDiff_fst))
        (fun z => (hp z.1.1).ne')
    exact contDiff_snd.add ((hχ.comp contDiff_snd).smul
      ((hg.comp (smooth_compress.comp (hl'.prodMk (hj.comp contDiff_snd)))).sub
        (hg.comp (hj.comp contDiff_snd))))
  obtain ⟨H,hH,h₀,h⟩ := realize_increments G P hG (fun a x => by simp [G,compress,(hp a).ne']) R
    (fun a b x hx => by simp [G,hzero x (fun h => (not_lt_of_ge hx.le) (by simpa using h.2))])
    (by
      intro a ha b _ z
      cases z with
      | inl z =>
        have hz := hst _ ⟨(hp a).le,hle a ha⟩ z.property
        have hχ' := (hval _).mp (mem_image_of_mem g hz)
        simp only [P,Sum.elim_inl,G,hχ',one_smul,hjg _ hz]
        simp [compress,smul_smul,(hp a).ne']
      | inr z => simp [P,G,hzero z.val (fun h => z.property h.1)])
  refine ⟨H,hH,h₀,fun t ht => ⟨fun x hx => ?_,fun x hx => h t ht (Sum.inr ⟨x,hx⟩)⟩⟩
  simpa [P,compress,hl₀] using h t ht (Sum.inl ⟨x,hx⟩)

end ExtendibilityPaper.SectionNine.BridgeFrame

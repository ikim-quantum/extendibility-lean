import ExtendibilityPaper.SectionNine.BridgeFrameConjugate

/-! Width reduction at an entire curved material port, preserving its
original occupied cap and outer filling exactly at every intermediate time. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A side description in a neighborhood of the full marked collar
allows transverse contraction in its original curved coordinates. The
support stays inside any prescribed open part of its filling. -/
theorem thin_labelled_curved_cap (heights : Set ℝ) {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g) {K : Set (ℝ × V)}
    (hK : IsCompact K) (hi : InjOn g K) (hr : ∀ z∈K, (fderiv ℝ g z).IsInvertible)
    (hst : ∀ k∈Icc (0:ℝ) 1, MapsTo (compress k) K K)
    {W : Set (ℝ × V)} (hW : IsOpen W) (hKW : K⊆W)
    {U F S : Set E} (hU : IsOpen U) (hUF : U⊆F) (hin : g '' K⊆U)
    (hside : ∀ z∈W, g z∈S ↔ z.1∈heights)
    (l : ℝ → ℝ) (hl : ContDiff ℝ ∞ l) (hp : ∀ t, 0<l t) (hl₀ : l 0=1)
    (hle : ∀ t∈Icc (0:ℝ) 1, l t≤1) :
    ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧ (∀ x, H 0 x=x) ∧
      ∀ t, (∀ z∈K, H t (g z)=g (compress (l (Real.smoothTransition t)) z)) ∧
        H t '' F=F ∧ H t '' S=S ∧ ∀ x∉U, H t x=x := by
  let Reg := {x | (fderiv ℝ g x).IsInvertible}
  have hReg : IsOpen Reg := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hg.continuous_fderiv (by simp))
  obtain ⟨O,hO,hKO,hOi⟩ := hi.exists_isOpen_superset hK (fun _ _ => hg.continuous.continuousAt)
    (fun x hx => by
      obtain ⟨B,hB⟩ := hr x hx
      have hd : HasFDerivAt g B.toContinuousLinearMap x := hB ▸ (hg.differentiable (by simp) x).hasFDerivAt
      let e := hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
      exact ⟨e.source,e.open_source.mem_nhds (hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)),e.injOn⟩)
  obtain ⟨C,hC,hKC,hCO⟩ := exists_compact_between hK ((hO.inter hReg).inter (hW.inter (hU.preimage hg.continuous)))
    (fun x hx => ⟨⟨hKO hx,hr x hx⟩,hKW hx,hin (mem_image_of_mem _ hx)⟩)
  obtain ⟨L,hL,hKL,hLC⟩ := exists_compact_between hK isOpen_interior hKC
  let Side := {z : ℝ × V | z.1∈heights}
  obtain ⟨D,hD,hD₀,hDt⟩ := thin_labelled_flat_cap heights (0:ℝ × V) (ContinuousLinearEquiv.refl ℝ (ℝ × V)) hK hst
    (U:=interior L) (F:=univ) (S:=Side) isOpen_interior (subset_univ _)
    (by simpa using hKL) (fun x _ => by simp [Side]) l hl hp hl₀ hle
  let G (t : ℝ) := D (Real.smoothTransition t)
  have htime (t : ℝ) : Real.smoothTransition t∈Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hG : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × V) => G z.1 z.2) :=
    hD.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hfix (t : ℝ) (x : ℝ × V) (hx : x∉L) : G t x=x :=
    (hDt _ (htime t)).2.2.2 _ (fun hi => hx (interior_subset hi))
  obtain ⟨H,hH,hHfix,hHt⟩ := transport_chart_motion hg hC
    (hOi.mono (fun x hx => (hCO hx).1.1)) (fun x hx => (hCO hx).1.2) hL hLC G hG hfix
  have hGL (t : ℝ) : G t '' L=L := image_eq_of_fixed_exterior (Subset.rfl (s:=L)) _ (hfix t)
  have hLS : L⊆C := hLC.trans interior_subset
  have hLU : g '' L⊆U := by rintro _ ⟨x,hx,rfl⟩; exact (hCO (hLS hx)).2.2
  refine ⟨H,hH,?_,?_⟩
  · intro x
    by_cases hx : x∈g '' L
    · obtain ⟨z,hz,rfl⟩ := hx
      rw [hHt _ _ (hLS hz)]
      simp [G,hD₀]
    · exact hHfix _ _ hx
  · intro t
    have hfixU (x : E) (hx : x∉U) : H t x=x := hHfix _ _ (fun hh => hx (hLU hh))
    have hds : G t '' Side=Side := (hDt _ (htime t)).2.2.1
    have hmem (z : ℝ × V) : G t z∈Side ↔ z∈Side := by
      conv_lhs => rw [←hds]
      exact (G t).injective.mem_set_image
    refine ⟨?_,image_eq_of_fixed_exterior hUF _ hfixU,?_,hfixU⟩
    · intro z hz
      rw [hHt _ _ (interior_subset (hKC hz))]
      exact congrArg g (by simpa [G] using (hDt _ (htime t)).1 z hz)
    · have hS (x : E) : H t x∈S ↔ x∈S := by
        by_cases hx : x∈g '' L
        · obtain ⟨z,hz,rfl⟩ := hx
          have hgL : G t z∈L := hGL t ▸ mem_image_of_mem (G t) hz
          rw [hHt _ _ (hLS hz),hside _ (hCO (hLS hgL)).2.1,hside _ (hCO (hLS hz)).2.1]
          exact hmem z
        · rw [hHfix _ _ hx]
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩; exact (hS _).2 hy
      · intro hx
        obtain ⟨y,rfl⟩ := (H t).surjective x
        exact ⟨y,(hS _).1 hx,rfl⟩

theorem thin_curved_cap {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g) {K : Set (ℝ × V)}
    (hK : IsCompact K) (hi : InjOn g K) (hr : ∀ z∈K, (fderiv ℝ g z).IsInvertible)
    (hst : ∀ k∈Icc (0:ℝ) 1, MapsTo (compress k) K K)
    {W : Set (ℝ × V)} (hW : IsOpen W) (hKW : K⊆W)
    {U F S : Set E} (hU : IsOpen U) (hUF : U⊆F) (hin : g '' K⊆U)
    (hside : ∀ z∈W, g z∈S ↔ z.1≤0)
    (l : ℝ → ℝ) (hl : ContDiff ℝ ∞ l) (hp : ∀ t, 0<l t) (hl₀ : l 0=1)
    (hle : ∀ t∈Icc (0:ℝ) 1, l t≤1) :
    ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧ (∀ x, H 0 x=x) ∧
      ∀ t, (∀ z∈K, H t (g z)=g (compress (l (Real.smoothTransition t)) z)) ∧
        H t '' F=F ∧ H t '' S=S ∧ ∀ x∉U, H t x=x :=
  thin_labelled_curved_cap (Iic 0) hg hK hi hr hst hW hKW hU hUF hin hside l hl hp hl₀ hle

end ExtendibilityPaper.SectionNine.BridgeFrame

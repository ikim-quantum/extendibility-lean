import ExtendibilityPaper.SectionNine.BridgeFrameCoreExtension
import ExtendibilityPaper.SectionNine.BridgeFrameSmoothSource

/-! Glue the inward and outward halves of an interior core chart in the
original material manifold. Its inverse is selected on compact sheets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty X]

theorem continuousOn_compact_sheet_inverse {S : Set X} (hs : IsCompact S) {p : X→Y}
    (hc : ContinuousOn p S) (hi : InjOn p S) : ContinuousOn (invFunOn p S) (p '' S) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let E := Equiv.Set.imageOfInjOn p S hi
  have ce : Continuous (E : S → p '' S) := (continuousOn_iff_continuous_restrict.mp hc).subtype_mk _
  let A := ce.homeoOfEquivCompactToT2
  apply continuousOn_iff_continuous_restrict.mpr
  apply (continuous_subtype_val.comp A.symm.continuous).congr
  rintro ⟨_,x,hx,rfl⟩
  have eq : A ⟨x,hx⟩=⟨p x,mem_image_of_mem _ hx⟩ := rfl
  change (A.symm ⟨p x,_⟩).val=invFunOn p S (p x)
  rw [←eq,A.symm_apply_apply,hi.leftInvOn_invFunOn hx]

variable {V M : Type*} [NormedAddCommGroup V] [TopologicalSpace M]

/-- Closed pasting in the relative topology of an arbitrary working set. -/
theorem paste_three_axial_sheets (O : Set (ℝ × V)) (l u r : ℝ × V → M)
    (hl : ContinuousOn l {z∈O | z.1≤0}) (hu : ContinuousOn u {z∈O | z.1∈Icc (0:ℝ) 1})
    (hr : ContinuousOn r {z∈O | 1≤z.1}) (h₀ : ∀ z∈O, z.1=0 → l z=u z)
    (h₁ : ∀ z∈O, z.1=1 → r z=u z) :
    ∃ v : ℝ × V → M, ContinuousOn v O ∧ EqOn v l {z∈O | z.1≤0} ∧
      EqOn v u {z∈O | z.1∈Icc (0:ℝ) 1} ∧ EqOn v r {z∈O | 1≤z.1} := by
  let w (z : ℝ × V) := if z.1<0 then l z else if 1<z.1 then r z else u z
  have left : EqOn w l {z∈O | z.1≤0} := by
    intro z hz; rcases lt_or_eq_of_le hz.2 with hn|heq
    · simp [w,hn]
    · simp [w,heq,h₀ z hz.1 heq]
  have right : EqOn w r {z∈O | 1≤z.1} := by
    intro z hz; rcases lt_or_eq_of_le hz.2 with hn|heq
    · simp [w,hn,not_lt.mpr (zero_le_one.trans hz.2)]
    · simp [w,heq.symm,h₁ z hz.1 heq.symm]
  have mid : EqOn w u {z∈O | z.1∈Icc (0:ℝ) 1} := by
    intro z hz; simp [w,not_lt.mpr hz.2.1,not_lt.mpr hz.2.2]
  refine ⟨w,continuousOn_iff_continuous_restrict.mpr ?_,left,mid,right⟩
  let h (z : O) := z.val.1
  have ch : Continuous h := continuous_fst.comp continuous_subtype_val
  let A := h ⁻¹' Iic 0
  let B := h ⁻¹' Icc 0 1
  let D := h ⁻¹' Ici 1
  have ca : ContinuousOn (O.restrict w) A := (hl.congr left).comp continuous_subtype_val.continuousOn (fun z hz => ⟨z.property,hz⟩)
  have cb : ContinuousOn (O.restrict w) B := (hu.congr mid).comp continuous_subtype_val.continuousOn (fun z hz => ⟨z.property,hz⟩)
  have cc : ContinuousOn (O.restrict w) D := (hr.congr right).comp continuous_subtype_val.continuousOn (fun z hz => ⟨z.property,hz⟩)
  have cover : A∪B∪D=univ := eq_univ_iff_forall.mpr (fun z => by
    rcases le_total (h z) 0 with h₀|h₀
    · exact .inl (.inl h₀)
    · rcases le_total (h z) 1 with h₁|h₁
      · exact .inl (.inr ⟨h₀,h₁⟩)
      · exact .inr h₁)
  exact continuousOn_univ.mp (cover ▸ (ca.union_of_isClosed cb (isClosed_Iic.preimage ch) (isClosed_Icc.preimage ch)).union_of_isClosed cc
    ((isClosed_Iic.preimage ch).union (isClosed_Icc.preimage ch)) (isClosed_Ici.preimage ch))

variable {d : ℕ} [NeZero d] [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous local sheet of a smooth physical immersion has the smooth
structure read from its physical parametrization. -/
theorem smooth_open_lift (f : ImmersedRegion d M N) {g : V→Ambient d} {j : V→M} {O : Set V}
    (hc : ContinuousOn j O) (ho : IsOpen O) (hg : ContDiff ℝ ∞ g) (he : EqOn (f.map ∘ j) g O) :
    ContMDiffOn 𝓘(ℝ,V) (𝓡∂ d) ∞ j O := by
  let U : TopologicalSpace.Opens V := ⟨O,ho⟩
  have c : Continuous (fun x : U => j x) := continuousOn_iff_continuous_restrict.mp hc
  have hsm : ContMDiff 𝓘(ℝ,V) (𝓡 d) ∞ (fun x : U => f.map (j x)) :=
    (hg.contMDiff.comp contMDiff_subtype_val).congr (fun x => he x.property)
  have sm := smooth_parameter_lift 𝓘(ℝ,V) f c hsm
  intro x hx
  exact (contMDiffAt_subtype_iff.mp (sm ⟨x,hx⟩)).contMDiffWithinAt

end ExtendibilityPaper.SectionNine.BridgeFrame

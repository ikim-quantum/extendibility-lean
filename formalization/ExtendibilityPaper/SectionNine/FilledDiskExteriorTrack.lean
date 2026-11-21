import ExtendibilityPaper.SectionNine.FilledDiskExteriorSlice
import ExtendibilityPaper.SectionNine.FilledDiskExteriorCollar

/-! Transport of the actual marked spheres of a smooth one-sided annulus
by Euclidean diffeomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped Manifold ContDiff unitInterval NNReal
namespace ExtendibilityPaper.SectionNine.FilledDiskExterior
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

private abbrev Mark := RoundBall.Boundary d → Ambient d

private def Carries (b c : Mark (d:=d)) : Prop :=
  ∃ e : Ambient d ≃ₘ[ℝ] Ambient d, ∀ n, e (b n)=c n

omit [NeZero d] in
private theorem carries_refl (b : Mark (d:=d)) : Carries b b :=
  ⟨Diffeomorph.refl (𝓡 d) (Ambient d) ∞,fun _ => rfl⟩

omit [NeZero d] in
private theorem carries_trans {a b c : Mark (d:=d)}
    (hab : Carries a b) (hbc : Carries b c) : Carries a c := by
  obtain ⟨e,he⟩ := hab
  obtain ⟨f,hf⟩ := hbc
  exact ⟨e.trans f,fun n => (congrArg f (he n)).trans (hf n)⟩

omit [NeZero d] in
private theorem carries_symm {a b : Mark (d:=d)} (h : Carries a b) : Carries b a := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm,fun n => (congrArg e.symm (he n).symm).trans (e.symm_apply_apply _)⟩

private theorem locally_carries (b : ℝ → Mark (d:=d))
    (hb : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d-1))) (𝓡 d) ∞ (Function.uncurry b))
    (t : ℝ) (U : Set (Ambient d)) (π : Ambient d → RoundBall.Boundary d)
    (hU : IsOpen U) (hBU : range (b t) ⊆ U)
    (hπ : ContMDiffOn (𝓡 d) (𝓡 (d-1)) ∞ π U) (hπb : ∀ n, π (b t n)=n) :
    ∀ᶠ u in 𝓝 t, Carries (b t) (b u) := by
  have hbt : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (b t) :=
    hb.comp (contMDiff_const.prodMk contMDiff_id)
  let S := range (b t)
  have hS : IsCompact S := isCompact_range hbt.continuous
  obtain ⟨δ,hδ,hK⟩ := hS.exists_cthickening_subset_open hU hBU
  let K := cthickening δ S
  have hc : IsCompact K := hS.cthickening
  have hsub : S ⊆ interior K := interior_maximal (thickening_subset_cthickening δ S) isOpen_thickening
    |>.trans' (self_subset_thickening hδ _)
  obtain ⟨χ,hχ,hχout,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 d)
    (n:=⊤) hS.isClosed hsub
  let v (h : ℝ) (x : Ambient d) := χ x • (b (t+h) (π x)-b t (π x))
  have hfix (h : ℝ) (x : Ambient d) (hx : x∉K) : v h x=0 := by simp [v,hχout x hx]
  have hv : ContDiff ℝ ∞ (Function.uncurry v) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hx : p.2∈U
    · have hsnd : ContMDiffAt 𝓘(ℝ,ℝ×Ambient d) (𝓡 d) ∞ Prod.snd p := contDiff_snd.contMDiff.contMDiffAt
      have hfst : ContMDiffAt 𝓘(ℝ,ℝ×Ambient d) 𝓘(ℝ,ℝ) ∞ (fun q => t+q.1) p :=
        (contDiff_const.add contDiff_fst).contMDiff.contMDiffAt
      have hπx := (hπ.contMDiffAt (hU.mem_nhds hx)).comp p hsnd
      apply ContMDiffAt.contDiffAt
      exact (χ.contMDiff.contMDiffAt.comp p hsnd).smul
        ((hb.contMDiffAt.comp p (hfst.prodMk hπx)).sub (hbt.contMDiffAt.comp p hπx))
    · have hpc : p∈Prod.snd ⁻¹' Kᶜ := fun h => hx (hK h)
      apply (contDiffAt_const (c := (0 : Ambient d))).congr_of_eventuallyEq
      filter_upwards [(hc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hpc] with q hq
      exact hfix q.1 q.2 hq
  have hsmall := eventually_lipschitz_slice hv (fun x => by simp [v]) hc hfix
  have ht : Tendsto (fun u => u-t) (𝓝 t) (𝓝 0) := by
    have h : ContinuousAt (fun u : ℝ => u-t) t := continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using h.tendsto
  filter_upwards [ht hsmall] with u hlip
  let g (x : Ambient d) := x+v (u-t) x
  have hg : ContDiff ℝ ∞ g := contDiff_id.add (hv.comp (contDiff_const.prodMk contDiff_id))
  have hgLip : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x) := by simpa [g] using hlip
  obtain ⟨J,_,_,_,hJ1,_⟩ := SmoothNearIdentityIsotopy.exists_isotopy g
    (by norm_num : (1/2 : ℝ≥0)<1) hgLip hg
  refine ⟨J 1,fun n => ?_⟩
  have hχb : χ (b t n)=1 := hχ.self_of_nhdsSet _ ⟨n,rfl⟩
  rw [hJ1]
  simp [g,v,hχb,hπb,add_comm t,add_comm (b t n)]

private def timeDepth (t : ℝ) : I :=
  ⟨Real.smoothTransition t,Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The closed slab's two marked boundary embeddings are carried into
each other by a smooth ambient diffeomorphism. All slice retractions are
constructed from the original one-sided immersion. -/
theorem exists_one_sided_transfer
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (ha : Function.Injective A.map) :
    ∃ e : Ambient d ≃ₘ[ℝ] Ambient d, ∀ n : RoundBall.Boundary d,
      e (A.map (n,0))=A.map (n,1) := by
  let b (t : ℝ) (n : RoundBall.Boundary d) := A.map (n,timeDepth t)
  have htime : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ timeDepth :=
    contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨(Real.smoothTransition.contDiff (n:=⊤)).continuous.subtype_mk _,
      Real.smoothTransition.contDiff.contMDiff⟩
  have hb : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d-1))) (𝓡 d) ∞ (Function.uncurry b) :=
    A.map.contMDiff.comp ((ProductHalfSpaceModel.contMDiff_toHalfSpace d (RoundAnnulus.Source d)).comp
      (contMDiff_snd.prodMk (htime.comp contMDiff_fst)))
  have hl (t : ℝ) : ∀ᶠ u in 𝓝 t, Carries (b t) (b u) := by
    obtain ⟨U,π,hU,hBU,hπ,hπb⟩ := exists_slice_retraction A ha (timeDepth t)
    exact locally_carries b hb t U π hU hBU hπ hπb
  let S := {t : ℝ | Carries (b 0) (b t)}
  have hO : IsOpen S := isOpen_iff_mem_nhds.mpr (fun t ht =>
    (hl t).mono fun _ hu => carries_trans ht hu)
  have hC : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr (fun t ht =>
    (hl t).mono fun _ hu h => ht (carries_trans h (carries_symm hu)))
  have hall := (show IsClopen S from ⟨isOpen_compl_iff.mp hC,hO⟩).eq_univ
    ⟨0,carries_refl _⟩
  have hend : (1:ℝ)∈S := hall ▸ mem_univ _
  have h0 : timeDepth 0=0 := Subtype.ext (Real.smoothTransition.zero_of_nonpos le_rfl)
  have h1 : timeDepth 1=1 := Subtype.ext (Real.smoothTransition.one_of_one_le le_rfl)
  simpa only [S,mem_ofPred_eq,Carries,b,h0,h1] using hend

/-- Transfer of an actual filled disk through a one-sided smooth annulus.
Only the incoming boundary images need to agree. -/
theorem exists_one_sided_filling
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (ha : Function.Injective A.map) (F : SmoothDiskEmbedding d)
    (hin : range F.boundaryMap=range (fun n => A.map (n,0))) :
    ∃ G : SmoothDiskEmbedding d, range G.boundaryMap=range (fun n => A.map (n,1)) := by
  obtain ⟨e,he⟩ := exists_one_sided_transfer A ha
  refine ⟨F.postcompose e,?_⟩
  change range (e ∘ F.boundaryMap)=_
  rw [range_comp,hin,←range_comp]
  exact congrArg range (funext he)

end ExtendibilityPaper.SectionNine.FilledDiskExterior
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_one_sided_transfer,
      ``ExtendibilityPaper.SectionNine.FilledDiskExterior.exists_one_sided_filling] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

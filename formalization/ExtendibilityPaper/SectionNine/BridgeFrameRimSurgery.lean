import ExtendibilityPaper.SectionNine.BridgeFrameSlidingRim
import ExtendibilityPaper.SectionNine.BridgeFrameAssembly

/-! Replace a smooth attachment rim on one sheet of a material bridge,
keeping all other material sheets and the protected outer collars fixed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The sheet boundary in this hypothesis is the frontier of a material
chart, where the replacement must already be the identity. Other physical
sheets can cross the entire support. -/
theorem replace_material_rim (f : ImmersedRegion d M N) (φ : Ambient d ≃ₘ[ℝ] V × ℝ)
    (U : Set M) (openU : IsOpen U) (O : Set (V × ℝ)) (openO : IsOpen O)
    (clear : ∀ x∈frontier U, φ (f.map x)∉closure O)
    (g h : V → ℝ) (sg : ContDiff ℝ ∞ g) (sh : ContDiff ℝ ∞ h) (K : Set V) (compact : IsCompact K)
    (eq : EqOn h g Kᶜ) (track : ∀ t∈Icc (0:ℝ) 1, ∀ x∈K, (x,rimHeight g h t x)∈O)
    (body : (φ ∘ f.map) '' U ∩ O=belowRim g ∩ O) :
    ∃ q : ℝ → ImmersedRegion d M N, (∀ t, (q t).boundary=f.boundary) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (q z.1).map z.2) ∧
      (∀ x, (q 0).map x=f.map x) ∧
      (∀ t x, x∉U ∨ φ (f.map x)∉O → (q t).map x=f.map x) ∧
      (∀ t, (φ ∘ (q t).map) '' U ∩ O=belowRim (rimHeight g h (Real.smoothTransition t)) ∩ O) ∧
      (φ ∘ (q 1).map) '' U ∩ O=belowRim h ∩ O := by
  obtain ⟨D,sD,_,start,fix,_,_,_,slide⟩ := slide_rim g h sg sh K compact eq O openO track
  let C := closure U ∩ (φ ∘ f.map) ⁻¹' closure O
  have closedC : IsClosed C := isClosed_closure.inter (isClosed_closure.preimage (φ.continuous.comp f.map.contMDiff.continuous))
  have cU : C⊆U := by
    intro x hx
    by_contra out
    exact clear _ (show x∈frontier U from ⟨hx.1,fun hi => out (interior_subset hi)⟩) hx.2
  let F (t : ℝ) := (φ.trans (D t)).trans φ.symm
  have sF : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => F z.1 z.2) :=
    φ.symm.contMDiff.contDiff.comp (sD.comp (contDiff_fst.prodMk (φ.contMDiff.contDiff.comp contDiff_snd)))
  have outside (t : ℝ) (x : M) (hx : x∈U) (hc : x∉C) : F t (f.map x)=f.map x := by
    change φ.symm (D t (φ (f.map x)))=f.map x
    have hout : φ (f.map x)∉O := fun ho => hc ⟨subset_closure hx,subset_closure ho⟩
    rw [fix t (φ (f.map x)) hout,φ.symm_apply_apply]
  let sets : Bool → Set M := fun i => if i then U else Cᶜ
  let G (i : Bool) (t : ℝ) (x : M) := if i then F t (f.map x) else f.map x
  obtain ⟨q,bq,sq,act⟩ := glue_material_maps f sets
    (fun i => by cases i; exact closedC.isOpen_compl; exact openU)
    (fun x => by by_cases hx : x∈C; exact ⟨true,cU hx⟩; exact ⟨false,hx⟩) G
    (fun i => by cases i; exact (f.map.contMDiff.comp contMDiff_snd).contMDiffOn
                 exact (f.contMDiff_postcompose_family F sF).contMDiffOn)
    (fun i t x hx => by cases i; exact f.differential_injective x; exact (f.postcompose (F t)).differential_injective x)
    (fun i j t x hi hj => by cases i <;> cases j; exact rfl; exact (outside _ _ hj hi).symm; exact outside _ _ hi hj; rfl)
  have onU (t : ℝ) (x : M) (hx : x∈U) : φ ((q t).map x)=D t (φ (f.map x)) := by
    rw [act true t x hx]
    exact φ.apply_symm_apply _
  have fixed (t : ℝ) (x : M) (hx : x∉U ∨ φ (f.map x)∉O) : (q t).map x=f.map x := by
    by_cases hu : x∈U
    · exact φ.injective ((onU t x hu).trans (fix _ _ (hx.resolve_left (not_not.mpr hu))))
    · exact act false t x (fun hc => hu (cU hc))
  have image_eq (t : ℝ) : (φ ∘ (q t).map) '' U=D t '' ((φ ∘ f.map) '' U) := by
    rw [image_image]
    exact image_congr (fun x hx => onU t x hx)
  have invariant (t : ℝ) (S : Set (V × ℝ)) : D t '' S ∩ O = D t '' (S∩O) := by
    ext z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,inside⟩
      exact ⟨x,⟨hx,by by_contra out; rw [fix _ _ out] at inside; exact out inside⟩,rfl⟩
    · rintro ⟨x,⟨hx,inside⟩,rfl⟩
      refine ⟨mem_image_of_mem _ hx,?_⟩
      by_contra out
      exact out (((D t).injective (fix t _ out)).symm ▸ inside)
  have occ (t : ℝ) : (φ ∘ (q t).map) '' U ∩ O=belowRim (rimHeight g h (Real.smoothTransition t)) ∩ O := by
    rw [image_eq,invariant,body,←invariant,slide]
  refine ⟨q,bq,sq,fun x => ?_,fixed,occ,?_⟩
  · by_cases hu : x∈U
    · exact φ.injective ((onU 0 x hu).trans (start _))
    · exact fixed 0 x (.inl hu)
  · rw [occ,Real.smoothTransition.one,show rimHeight g h 1=h by funext x; simp [rimHeight]]

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.replace_material_rim

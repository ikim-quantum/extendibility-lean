import ExtendibilityPaper.SectionNine.ShorteningIteration
import ExtendibilityPaper.SectionNine.Endpoint

/-! The physical shortening channel is amplified on each protected proximal
collar. The shortening circuit and both partial traces act on the distal
sites, including when an arbitrary exterior reference is entangled with
the protected collar. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.Retraction
open Set Metric Geometry Geometry.TameGrowth Geometry.MicroRecipe Hairpin FiniteSystem GeometricCircuitRecovery

theorem tube_bounded {d : ℕ} {r w p c len : ℝ} (hc : 0≤c) :
    Bornology.IsBounded (tube d r w p c len) := by
  apply Bornology.IsBounded.union
  · apply (isBounded_closedBall (x := (0 : Hairpin.Ambient d)) (r := |len|+|r|+w/2)).subset
    rintro x ⟨hax,y,hy,hr⟩
    have hy' : |y|=|r| := by rcases hy with rfl|h <;> simp_all
    have hχ := (bounds (w := w) (p := p) (len := len) (x := x 0) hc).2
    have h := norm_add_le (x-plane d (x 0) y) (plane d (x 0) y)
    rw [sub_add_cancel] at h
    have hh := norm_add_le ((x 0) • EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ))
      (y • EuclideanSpace.single (1 : Fin (d+2)) (1:ℝ))
    change ‖plane d (x 0) y‖ ≤ _ at hh
    simp only [norm_smul,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_one,mul_one,hy',abs_of_nonneg hax.1] at hh
    simpa [mem_closedBall] using (show ‖x‖ ≤ |len|+|r|+w/2 by linarith [hax.2,le_abs_self len])
  · let K := normalDisk d 0 r (-Real.sqrt 2) (Real.sqrt 2) (w/2-c)
    letI : CompactSpace K := isCompact_iff_compactSpace.mp (normalDisk_compact ..)
    let f := fun z : K => shift d len (core d 0 r z.val.1 + z.val.2)
    have hf : Continuous f := continuous_const.add (((core_smooth d 0 r).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).add (continuous_snd.comp continuous_subtype_val))
    apply (isCompact_univ.image hf).isBounded.subset
    rintro _ ⟨z,⟨⟨y,_,rfl⟩,_⟩,rfl⟩
    exact ⟨y,trivial,rfl⟩

private def footprint {E : Type*} : Circuit E → Set E
  | [] => ∅
  | L::C => (⋃ j, (L.gate j).support) ∪ footprint C

private theorem mem_footprint {E : Type*} (C : Circuit E) (x : E) :
    x ∈ footprint C ↔ ∃ L ∈ C, ∃ j, x ∈ (L.gate j).support := by
  induction C with
  | nil => simp [footprint]
  | cons L C ih => simp [footprint,ih]

private theorem footprint_bounded {d : ℕ} {micro cut : ℝ} {C : Circuit (Hairpin.Ambient d)}
    (hg : LocalGates d micro cut C) : Bornology.IsBounded (footprint C) := by
  induction C with
  | nil => exact Bornology.isBounded_empty
  | cons L C ih =>
    apply Bornology.IsBounded.union
    · apply Bornology.isBounded_iUnion.mpr
      intro j
      obtain ⟨cfg,_,he,⟨z,_,hz⟩,_⟩ := hg L (by simp) j
      rw [he]
      exact isBounded_ball.subset hz
    · exact ih (fun L hL => hg L (List.mem_cons_of_mem _ hL))

/-- Compile a circuit on its actual bounded distal support. This provides
a single quantum channel and its exact identity with every disjoint finite
set of physical spectators. -/
theorem distal_recovery {d : ℕ} {H : AmbientSpinSystem (Hairpin.Ambient d)}
    (g : GlobalState H.siteBasis) {micro cut : ℝ} (hext : MicroExtendible H g micro 1)
    {S Y Z : Set (Hairpin.Ambient d)} (hS : Bornology.IsBounded S) (hY : Bornology.IsBounded Y)
    (hZ : Z ⊆ Y) {C : Circuit (Hairpin.Ambient d)} (hC : C.Transforms S Y)
    (hg : LocalGates d micro cut C) {p : ℝ} (hp : p<cut) :
    ∃ (V : Set (Hairpin.Ambient d)) (hb : Bornology.IsBounded V),
      (∀ x∈V, p<x 0) ∧ S ∩ {x | p<x 0} ⊆ V ∧ Z ∩ {x | p<x 0} ⊆ V ∧
      ∃ T : QChannel (Basis H.siteBasis (sites (H := H) hb S)) (Basis H.siteBasis (sites (H := H) hb Z)),
        ∀ D : Finset H.Site, ∀ hD : Disjoint D (H.regionSites V hb),
          (T.ancilla (Basis H.siteBasis D)).mapState (jointState g (hD.mono_right (sites_subset hb S))) =
            jointState g (hD.mono_right (sites_subset hb Z)) := by
  let V := (footprint C ∪ S ∪ Y) ∩ {x | p<x 0}
  have hb : Bornology.IsBounded V := ((footprint_bounded hg).union hS |>.union hY).subset inter_subset_left
  have hγ (L) (hL : L∈C) (j) {x} (hx : x ∈ (L.gate j).support) : x ∈ V := by
    obtain ⟨cfg,_,he,_,hs⟩ := hg L hL j
    refine ⟨Or.inl (Or.inl ((mem_footprint C x).mpr ⟨L,hL,j,hx⟩)),hp.trans_le ?_⟩
    exact hs x (by change x ∈ cfg.toGate.support; rw [←he]; exact hx)
  have hlocal := locallyRecoverable_of_circuit (H := H) hb _ _ (hext.finiteSource hb) hC (by
    intro L hL j
    obtain ⟨cfg,hcfg,he,_,_⟩ := hg L hL j
    exact ⟨⟨cfg,hcfg,fun x hx => hγ L hL j (by rw [he]; exact hx)⟩,he⟩)
  have hZY : sites (H := H) hb Z ⊆ sites (H := H) hb Y := by
    intro j hj
    rw [GeometricCircuitRecovery.mem_sites] at hj ⊢
    exact ⟨hj.1,hZ hj.2⟩
  obtain ⟨T,hT⟩ := protected_joint_of_recoverable g _ _ hlocal
  refine ⟨V,hb,fun _ h => h.2,fun x h => ⟨Or.inl (Or.inr h.1),h.2⟩,
    fun x h => ⟨Or.inr (hZ h.1),h.2⟩,(restriction (H := H.siteBasis) hZY).comp T,?_⟩
  intro D hD
  rw [QChannel.mapState_ancilla_comp,hT D hD]
  unfold jointState
  rw [←g.consistent (Finset.union_subset_union (Finset.Subset.refl D) hZY)]
  apply QState.ext
  exact (restriction_union_subregion (hD.mono_right (sites_subset hb Y)) hZY _).symm

end ExtendibilityPaper.SectionNine.Retraction

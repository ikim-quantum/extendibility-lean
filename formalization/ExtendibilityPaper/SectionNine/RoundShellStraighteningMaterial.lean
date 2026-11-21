import ExtendibilityPaper.SectionNine.RoundShellStraighteningNesting
import ExtendibilityPaper.SectionNine.RoundShellStraighteningConfined
import ExtendibilityPaper.SectionNine.FilledDiskExteriorOneSided

/-! Simultaneous smooth straightening of the entire physical annulus from an
outer filling and the original marked product alone. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.RoundShellStraightening
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
private abbrev Ann (d : ℕ) [NeZero d] :=
  ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)

private theorem avoids_inner_interior (A : Ann d) (ha : Function.Injective A.map)
    (F G : SmoothDiskEmbedding d) (hGF : G.image ⊆ interior F.image)
    (houter : range F.boundaryMap = range (fun n => A.map (n,1)))
    (hinner : range G.boundaryMap = range (fun n => A.map (n,0))) :
    Disjoint (interior G.image) (range A.map) := by
  apply Set.disjoint_left.mpr
  rintro _ h ⟨⟨n,s⟩,rfl⟩
  by_cases hs : s=0
  · subst s
    have hb : A.map (n,0) ∈ frontier G.image := by
      rw [←G.boundaryMap_range_eq_frontier,hinner]
      exact ⟨n,rfl⟩
    exact hb.2 h
  let ray (t : I) := A.map (n,max t s)
  have hc : Continuous ray := A.map.contMDiff.continuous.comp
    (continuous_const.prodMk (continuous_id.max continuous_const))
  have ha' (t : I) : ray t ∉ range G.boundaryMap := by
    rw [hinner]
    rintro ⟨m,hm⟩
    have he : (0:I)=max t s := congrArg Prod.snd (ha hm)
    exact hs (le_antisymm (he ▸ le_max_right t s) bot_le)
  have hsub : range ray ⊆ interior G.image ∪ G.imageᶜ := by
    rintro _ ⟨t,rfl⟩
    by_cases ht : ray t∈G.image
    · exact Or.inl (G.image_diff_boundary_subset_interior ⟨ht,ha' t⟩)
    · exact Or.inr ht
  obtain hh | hh := (isPreconnected_range hc).subset_or_subset isOpen_interior
    G.isClosed_image.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hsub
  · have hb : A.map (n,1) ∈ frontier F.image := by
      rw [←F.boundaryMap_range_eq_frontier,houter]
      exact ⟨n,rfl⟩
    exact hb.2 (hGF (interior_subset (by simpa [ray,max_eq_left (show s≤1 from le_top)] using hh (mem_range_self (1:I)))))
  · have hh' := hh (mem_range_self (0:I))
    exact hh' (by simpa [ray] using interior_subset h)

/-- From the outer filling alone, the incoming material sphere has a
smooth filling, and its open interior is precisely the missing part of the shell. -/
theorem exists_material_hole (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (ha : Function.Injective A.map) (F : SmoothDiskEmbedding d) (hsub : range A.map ⊆ F.image)
    (houter : range F.boundaryMap=range (fun n => A.map (n,1))) :
    ∃ G : SmoothDiskEmbedding d, range G.boundaryMap=range (fun n => A.map (n,0)) ∧
      G.image ⊆ interior F.image ∧ range A.map=F.image \ interior G.image := by
  obtain ⟨e,he⟩ := FilledDiskExterior.exists_one_sided_transfer A ha
  let G := F.postcompose e.symm
  have hin : range G.boundaryMap = range (fun n => A.map (n,0)) := by
    change range (e.symm ∘ F.boundaryMap)=_
    rw [range_comp,houter,←range_comp]
    exact congrArg range (funext fun n => e.symm_apply_eq.mpr (he n).symm)
  have hb : range G.boundaryMap ⊆ interior F.image := by
    rw [hin]
    rintro _ ⟨n,rfl⟩
    apply F.image_diff_boundary_subset_interior
    refine ⟨hsub ⟨_,rfl⟩,?_⟩
    rw [houter]
    rintro ⟨m,hm⟩
    exact one_ne_zero (congrArg (fun p : RoundAnnulus.Source d => p.2.val) (ha hm))
  have hGF := disk_inside_of_boundary_inside F G hb
  have hd := avoids_inner_interior A ha F G hGF houter hin
  obtain ⟨F',hF',hUnion⟩ := FilledDiskExterior.exists_one_sided_occupied_filling A ha G hin hd
  have hid : F.image = F'.image := FilledDiskExterior.compact_body_of_disk_frontier F'
    F.isCompact_image F.interior_image_nonempty (by rw [←F.boundaryMap_range_eq_frontier,houter,hF'])
  refine ⟨G,hin,hGF,Subset.antisymm (fun x hx => ⟨hsub hx,fun hi => Set.disjoint_left.mp hd hi hx⟩) ?_⟩
  rintro x ⟨hx,hn⟩
  rw [hid,hUnion] at hx
  obtain hg | hm := hx
  · have hf : x∈frontier G.image := ⟨subset_closure hg,hn⟩
    rw [←G.boundaryMap_range_eq_frontier,hin] at hf
    obtain ⟨n,rfl⟩ := hf
    exact ⟨_,rfl⟩
  · exact hm

/-- One ambient isotopy shrinks and rounds the original material annulus,
with no independent filling or radial parametrization of its hole. -/
theorem exists_confined_material_annulus
    (A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (ha : Function.Injective A.map) (F : SmoothDiskEmbedding d) (hsub : range A.map ⊆ F.image)
    (houter : range F.boundaryMap=range (fun n => A.map (n,1))) :
    ∃ (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (c : Ambient d) (r : ℝ), 0<r ∧
      ContDiff ℝ ∞ (fun p : ℝ × Ambient d => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Ambient d => (H p.1).symm p.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t, H t '' F.image ⊆ F.image) ∧
      H 1 '' F.image=closedBall c r ∧
      range (H 1 ∘ A.map)=closedBall c r \ ball c (r/2) ∧
      range (fun n => H 1 (A.map (n,1)))=sphere c r ∧
      range (fun n => H 1 (A.map (n,0)))=sphere c (r/2) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞
        (fun p : ℝ × RoundAnnulus.Source d => H p.1 (A.map p.2)) ∧
      ∀ t, IsEmbedding (H t ∘ A.map) ∧
        ∀ x, Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (H t ∘ A.map) x) := by
  obtain ⟨G,hinner,hGF,hA⟩ := exists_material_hole A ha F hsub houter
  obtain ⟨H,c,r,hr,hs,hi,h₀,hc,hF,hG,hend⟩ := exists_confined_annulus_motion F G hGF
  obtain ⟨hT,hrT⟩ := regular_material_track (𝓡∂ d) H hs A.map A.map.contMDiff
    (A.map.contMDiff.continuous.isClosedEmbedding ha).isEmbedding A.differential_injective
  have face (D : SmoothDiskEmbedding d) (b : I) (R : ℝ) (hR : 0<R)
      (hf : range D.boundaryMap=range (fun n => A.map (n,b)))
      (hD : H 1 '' D.image=closedBall c R) :
      range (fun n => H 1 (A.map (n,b)))=sphere c R := by
    change range (H 1 ∘ (fun n => A.map (n,b)))=_
    rw [range_comp,←hf,D.boundaryMap_range_eq_frontier]
    change (H 1).toHomeomorph '' frontier D.image=_
    rw [(H 1).toHomeomorph.image_frontier]
    change frontier (H 1 '' D.image)=_
    rw [hD,frontier_closedBall _ hR.ne']
  exact ⟨H,c,r,hr,hs,hi,h₀,hc,hF,by rw [range_comp,hA,hend],
    face F 1 r hr houter hF,face G 0 (r/2) (half_pos hr) hinner hG,hT,hrT⟩

end ExtendibilityPaper.SectionNine.RoundShellStraightening

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.RoundShellStraightening.exists_material_hole,
      ``ExtendibilityPaper.SectionNine.RoundShellStraightening.exists_confined_material_annulus] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

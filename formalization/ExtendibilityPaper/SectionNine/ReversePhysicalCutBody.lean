import ExtendibilityPaper.SectionNine.ReversePhysicalCutSheet

/-! A filled cut body separates the cap from the retained portion of the
bridge. Their common physical boundary is precisely the marked gluing
sphere. The actual round fixed collar lies on the cap side. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open SectionEight ExtendibilityPaper.Geometry TameParameterSpace TameRelative
variable {d : ℕ} [NeZero d]

section Mark
variable {M M' N X : Type*} [TopologicalSpace M] [CompactSpace M]
  [TopologicalSpace M'] [TopologicalSpace X]
/-- The cap and the retained bridge piece are given by their material
occupied sets on opposite sides of the cut. A choice of smooth boundary
markings for the hole is unnecessary. -/
theorem exists_cut_body_mark (l : N ↪ M) (r : N ↪ M')
    (f : C(M,Ambient d)) (g : C(M',Ambient d)) (agree : ∀z, f (l z)=g (r z))
    (D H : SmoothDiskEmbedding d) {c : Ambient d} {L : ℝ}
    (cap : range f=closedBall c L \ interior D.image)
    (cut : range (f ∘ l)=range D.boundaryMap) (ret : Set M') (hret : IsCompact ret)
    (hb : g '' ret=D.image \ interior H.image) (hr : range r⊆ret)
    (hf : Function.Injective f) (hg : InjOn g ret) (p : C(X,Ambient d))
    (hp : range p⊆closedBall c L \ interior H.image) :
    ∃ j : C(X,Glued l r), (∀x, Glued.physicalMap l r f g agree (j x)=p x) ∧
      (∀x, p x∉interior D.image → j x∈range (Glued.left l r)) ∧
      (∀x y, f y=p x → j x=Glued.left l r y) ∧
      ∀x y, y∈ret → g y=p x → j x=Glued.right l r y := by
  have cross : range f∩g '' ret⊆range (f ∘ l) := by
    rw [cap,hb,cut,D.boundaryMap_range_eq_frontier,D.isClosed_image.frontier_eq]
    exact fun _ h => ⟨h.2.1,h.1.2⟩
  have cover : range p⊆range f ∪ g '' ret := by
    rw [cap,hb]
    intro z hz
    have h := hp hz
    by_cases hD : z∈interior D.image
    · exact Or.inr ⟨interior_subset hD,h.2⟩
    · exact Or.inl ⟨h.1,hD⟩
  obtain ⟨j,hj,hleft,hright⟩ := exists_retained_glued_mark l r f g agree ret hret hf hg hr cross p cover
  refine ⟨j,hj,?_,hleft,hright⟩
  intro x hx
  obtain ⟨y,hy⟩ := (show p x∈range f by rw [cap]; exact ⟨(hp (mem_range_self x)).1,hx⟩)
  exact ⟨y,(hleft x y hy).symm⟩
end Mark

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}

/-- Every point of the outer closed fixed collar lies outside the material
cut body once the round enclosure leaves the macroscopic buffer. -/
theorem fixed_collar_outside_cut (p : Point b R) (K : ClosedFixedNormalCollar p fixed)
    (c : Ambient d) (L : ℝ) (hround : ∀n∈fixed, dist (p.f.boundaryMap n) c=L)
    (D : Set (Ambient d)) (hdeep : D⊆ball c (L-R)) :
    Disjoint (p.f.map '' K.region) D := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,⟨⟨n,t⟩,rfl⟩,rfl⟩ hD
  have h := hdeep hD
  have hnear : dist (p.f.boundaryMap n.val) (p.f.map (K.map (n,t)))=t.val := by
    have hbd : p.f.map (b.inclusion n.val)=p.f.boundaryMap n.val := by
      change _=p.f.map (p.f.boundary.inclusion n.val); rw [p.boundary_eq]
    rw [K.normal_formula]
    change dist (p.f.boundaryMap n.val) (p.f.map (b.inclusion n.val)-t.val • p.normal.map n.val)=_
    rw [hbd]
    rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg t.property.1,p.normal.norm_one,mul_one]
  have htri := dist_triangle (p.f.boundaryMap n.val) (p.f.map (K.map (n,t))) c
  rw [hround n.val n.property,hnear] at htri
  change dist (p.f.map (K.map (n,t))) c<L-R at h
  linarith [t.property.2]

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for d in #[``ExtendibilityPaper.SectionNine.ReversePhysical.exists_cut_body_mark,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.fixed_collar_outside_cut] do
    for ax in ←Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax}"

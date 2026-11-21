import ExtendibilityPaper.SectionNine.BridgeFrameRimSurgery

/-! Arbitrary smooth rim graphs that meet on a compact rim can be made
identical on a neighborhood of that rim through a stationary outer host
deformation, irrespective of their order of contact. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem repair_rim_germ (f : ImmersedRegion d M N) (φ : Ambient d ≃ₘ[ℝ] V × ℝ)
    (U : Set M) (openU : IsOpen U) (O : Set (V × ℝ)) (openO : IsOpen O)
    (clear : ∀ x∈frontier U, φ (f.map x)∉closure O)
    (g h : V → ℝ) (sg : ContDiff ℝ ∞ g) (sh : ContDiff ℝ ∞ h)
    (C : Set V) (compact : IsCompact C) (same : EqOn g h C) (inside : ∀ x∈C, (x,g x)∈O)
    (body : (φ ∘ f.map) '' U ∩ O=belowRim g ∩ O) :
    ∃ (W : Set V) (q : ℝ → ImmersedRegion d M N), IsOpen W ∧ C⊆W ∧
      (∀ t, (q t).boundary=f.boundary) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (q z.1).map z.2) ∧
      (∀ x, (q 0).map x=f.map x) ∧ (∀ t x, x∉U ∨ φ (f.map x)∉O → (q t).map x=f.map x) ∧
      (φ ∘ (q 1).map) '' U ∩ (O∩(W ×ˢ univ))=belowRim h ∩ (O∩(W ×ˢ univ)) := by
  let F (p : V×ℝ) := (p.1,rimHeight g h p.2 p.1)
  have cF : Continuous F := continuous_fst.prodMk ((sg.continuous.comp continuous_fst).add
    (continuous_snd.mul ((sh.continuous.comp continuous_fst).sub (sg.continuous.comp continuous_fst))))
  obtain ⟨S,T,sOpen,_,cS,iT,st⟩ := generalized_tube_lemma compact (isCompact_Icc (a:=(0:ℝ)) (b:=1)) (openO.preimage cF)
    (fun p hp => by
      obtain ⟨x,t⟩ := p
      change (x,g x+t*(h x-g x))∈O
      simpa only [←same hp.1,sub_self,mul_zero,add_zero] using inside x hp.1)
  obtain ⟨a,ha,hK⟩ := compact.exists_cthickening_subset_open sOpen cS
  let K := cthickening a C
  have near : C⊆interior K := (self_subset_thickening ha C).trans (interior_maximal (thickening_subset_cthickening a C) isOpen_thickening)
  obtain ⟨χ,one,off,unit⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,V) (n:=⊤) compact.isClosed near
  let H (x : V) := g x+χ x*(h x-g x)
  have sH : ContDiff ℝ ∞ H := sg.add (χ.contMDiff.contDiff.mul (sh.sub sg))
  have out : EqOn H g Kᶜ := fun x hx => by simp [H,off x hx]
  have hit (t : ℝ) (ht : t∈Icc 0 1) (x : V) (hx : x∈K) : (x,rimHeight g H t x)∈O := by
    have tχ : t*χ x∈Icc 0 1 := ⟨mul_nonneg ht.1 (unit x).1,(mul_le_of_le_one_right ht.1 (unit x).2).trans ht.2⟩
    have hm := st (show (x,t*χ x)∈S ×ˢ T from ⟨hK hx,iT tχ⟩)
    change (x,g x+(t*χ x)*(h x-g x))∈O at hm
    convert! hm using 2
    unfold rimHeight H; ring
  obtain ⟨q,bd,smooth,start,fixed,_,occ⟩ := replace_material_rim f φ U openU O openO clear g H sg sH K compact.cthickening out hit body
  obtain ⟨W,op,Wc,cut⟩ := mem_nhdsSet_iff_exists.mp one
  have localEq (x : V) (hx : x∈W) : H x=h x := by
    have one : χ x=1 := cut hx
    simp [H,one]
  refine ⟨W,q,op,Wc,bd,smooth,start,fixed,?_⟩
  ext z
  change (z∈(φ ∘ (q 1).map) '' U ∧ z∈O ∧ z∈W ×ˢ univ) ↔ z∈belowRim h ∧ z∈O ∧ z∈W ×ˢ univ
  constructor
  · rintro ⟨src,inO,hw⟩
    have sub : z∈belowRim H ∩ O := occ ▸ ⟨src,inO⟩
    exact ⟨(show z.2≤h z.1 from (localEq z.1 hw.1) ▸ (show z.2≤H z.1 from sub.1)),inO,hw⟩
  · rintro ⟨src,inO,hw⟩
    have sub : z∈belowRim H := by change z.2≤H z.1; rw [localEq _ hw.1]; exact src
    have inSource : z∈(φ ∘ (q 1).map) '' U ∩ O := occ.symm ▸ ⟨sub,inO⟩
    exact ⟨inSource.1,inO,hw⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.repair_rim_germ

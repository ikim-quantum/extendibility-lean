import ExtendibilityPaper.SectionNine.ReversePhysicalHoleFace

/-! The manuscript's embedded outer collar on the moving physical face
gives an injective open strip into the missing disk at precisely its stated width. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

theorem missing_strip_of_outer_collar (f : ImmersedRegion d M N) {R w : ℝ} (hR : 0<R)
    {ν : f.UnitNormal} (u : f.InnerNormalCollar ν R) (face : Set N) (ho : IsOpen face)
    {g : Ambient d→ℝ} (hg : ContDiff ℝ ∞ g) {a : ℝ}
    (reg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
    (hface : f.boundaryMap '' face={z | g z=a}) (hside : ∀x : M, a≤g (f.map x))
    (houter : InjOn (NormalTube.normalMap f.boundaryMap ν.map) (face ×ˢ Ico 0 w)) :
    InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z=a} => z.val)
      (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioc (-w) 0) := by
  have hnrm := hole_face_normal f hR u face ho hg reg hface hside
  rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ he
  obtain ⟨n,hn,hx⟩ := (show x.val∈f.boundaryMap '' face by rw [hface]; exact x.property)
  obtain ⟨m,hm,hy⟩ := (show y.val∈f.boundaryMap '' face by rw [hface]; exact y.property)
  have he' : NormalTube.normalMap f.boundaryMap ν.map (n,-t)=NormalTube.normalMap f.boundaryMap ν.map (m,-s) := by
    change x.val+t • SmoothLevel.normal g x.val = y.val+s • SmoothLevel.normal g y.val at he
    rw [←hx,←hy,hnrm n hn,hnrm m hm,smul_neg,smul_neg] at he
    simpa only [NormalTube.normalMap,neg_smul] using he
  have heq := houter (x₁:=(n,-t)) (x₂:=(m,-s))
    ⟨hn,by constructor <;> linarith [ht.1,ht.2]⟩ ⟨hm,by constructor <;> linarith [hs.1,hs.2]⟩ he'
  exact Prod.ext (Subtype.ext (hx.symm.trans ((congrArg f.boundaryMap (congrArg Prod.fst heq)).trans hy)))
    (neg_injective (congrArg Prod.snd heq))

omit [NeZero d] in
theorem missing_strip_mem_hole {g : Ambient d→ℝ} (hg : ContDiff ℝ ∞ g) {a w : ℝ}
    (reg : ∀z, g z=a → 0<‖fderiv ℝ g z‖)
    (hi : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z=a} => z.val)
      (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioc (-w) 0))
    (n : {z : Ambient d | g z=a}) {t : ℝ} (ht : t∈Ioo (-w) 0) :
    g (n.val+t • SmoothLevel.normal g n.val)<a := by
  have h := SmoothLevel.value_lt_of_hasDerivAt_pos_of_no_return
    (h:=fun u : ℝ => g (n.val+u • SmoothLevel.normal g n.val))
    (hg.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    (SmoothLevel.hasDerivAt_normal_offset hg (reg _ n.property)) (reg _ n.property) ht.2 (by
      intro u hu he
      have hz : g (n.val+u • SmoothLevel.normal g n.val)=a := by
        simpa only [zero_smul,add_zero,(show g n.val=a from n.property)] using he
      let z : {z : Ambient d | g z=a} := ⟨_,hz⟩
      have hit := hi (x₁:=(n,u)) (x₂:=(z,0))
        ⟨trivial,ht.1.trans_le hu.1,hu.2.le⟩ ⟨trivial,ht.1.trans ht.2,le_rfl⟩
        (by simp [NormalTube.normalMap,z])
      exact hu.2.ne (congrArg Prod.snd hit))
  simpa only [zero_smul,add_zero,(show g n.val=a from n.property)] using h

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.missing_strip_of_outer_collar,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.missing_strip_mem_hole] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

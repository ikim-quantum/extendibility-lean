import ExtendibilityPaper.Geometry.SmoothNormalInverse
import ExtendibilityPaper.Geometry.SmoothNormalGraphFiber
import ExtendibilityPaper.Geometry.SmoothNormalReparametrizationInverse
import ExtendibilityPaper.Geometry.NormalGraphAmbientHomeomorph
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-! # Smooth ambient realization of a compact regular-level normal graph

The scalar fiber map is the actual mollified shift, conjugated by the
canonical nearest-point normal collar and extended by the identity. Its
ambient smoothness follows from the proved smooth nearest coordinates and
local ambient extensions of the height. This lemma is independent of any
disk parametrization of the level.
-/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.Geometry.SmoothLevel
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {f:E→ℝ} {a r:ℝ} (hf:ContDiff ℝ ∞ f)
  (hK:IsCompact {x|f x=a}) (hreg:∀x,f x=a→0<‖fderiv ℝ f x‖) (hr:0<r)
  (hinj:InjOn (NormalTube.normalMap (Subtype.val:{x:E//f x=a}→E)
    (fun x=>normal f x.val)) (univ ×ˢ Ioo (-r) r))
  (h:{x:E//f x=a}→ℝ) (hh:Continuous h) (hbound:∀x,|h x|≤r/4)

/-- The genuine continuous variable-height motion on the normal tube. -/
def graphTubeMotion : thickening r {x|f x=a} ≃ₜ thickening r {x|f x=a} :=
  let e:=compactLevelNormalHomeomorph hf hK hreg hinj
  e.symm.trans ((SmoothNormalReparametrization.graphFiberHomeomorph (half_pos hr)
    h hh (fun x=>by linarith [hbound x]) r (by linarith)).trans e)

theorem graphTubeMotion_apply (z:thickening r {x|f x=a}) :
    (graphTubeMotion hf hK hreg hr hinj h hh hbound z).val =
      let p:=(compactLevelNormalHomeomorph hf hK hreg hinj).symm z
      p.1.val+SmoothNormalReparametrization.reparametrize (half_pos hr) (h p.1) p.2.val •
        normal f p.1.val := rfl

theorem graphTubeMotion_fixed (z:thickening r {x|f x=a})
    (hz:z.val∉cthickening (5*r/8) {x|f x=a}) :
    graphTubeMotion hf hK hreg hr hinj h hh hbound z=z := by
  let e:=compactLevelNormalHomeomorph hf hK hreg hinj
  let p:=e.symm z
  have he : p.1.val+p.2.val • normal f p.1.val=z.val :=
    congrArg Subtype.val (e.apply_symm_apply z)
  have hp : 5*r/8≤|p.2.val| := by
    by_contra hn
    apply hz
    apply thickening_subset_cthickening
    apply mem_thickening_iff.mpr
    refine ⟨p.1.val,p.1.property,?_⟩
    rw [←he]
    simpa only [dist_eq_norm,add_sub_cancel_left,norm_smul,
      norm_normal f (hreg p.1.val p.1.property),Real.norm_eq_abs,mul_one]
      using lt_of_not_ge hn
  apply Subtype.ext
  rw [graphTubeMotion_apply]
  change p.1.val+SmoothNormalReparametrization.reparametrize (half_pos hr) (h p.1) p.2.val •
    normal f p.1.val=z.val
  rw [SmoothNormalReparametrization.reparametrize_eq_self (half_pos hr) (h p.1) (by linarith)]
  exact he

/-- Extension by the identity has a fixed closed support strictly inside the tube. -/
def graphMotion : E ≃ₜ E :=
  NormalGraph.extendByIdentityHomeomorph isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' hr (by linarith : 5*r/8<r) _)
    (graphTubeMotion hf hK hreg hr hinj h hh hbound)
    (graphTubeMotion_fixed hf hK hreg hr hinj h hh hbound)

theorem graphMotion_apply_mem {z:E} (hz:z∈thickening r {x|f x=a}) :
    graphMotion hf hK hreg hr hinj h hh hbound z=
      (graphTubeMotion hf hK hreg hr hinj h hh hbound ⟨z,hz⟩).val :=
  NormalGraph.extendByIdentityHomeomorph_apply_mem _ _ _ _ _ hz

theorem graphMotion_fixed {z:E} (hz:z∉cthickening (5*r/8) {x|f x=a}) :
    graphMotion hf hK hreg hr hinj h hh hbound z=z := by
  by_cases ht:z∈thickening r {x|f x=a}
  · rw [graphMotion_apply_mem hf hK hreg hr hinj h hh hbound ht,
      graphTubeMotion_fixed hf hK hreg hr hinj h hh hbound ⟨z,ht⟩ hz]
  · exact NormalGraph.extendByIdentityHomeomorph_apply_not_mem _ _ _ _ _ ht

theorem graphMotion_symm_fixed {z:E} (hz:z∉cthickening (5*r/8) {x|f x=a}) :
    (graphMotion hf hK hreg hr hinj h hh hbound).symm z=z := by
  apply (graphMotion hf hK hreg hr hinj h hh hbound).injective
  rw [Homeomorph.apply_symm_apply,graphMotion_fixed hf hK hreg hr hinj h hh hbound hz]

theorem graphMotion_apply_offset (x:{x:E//f x=a}) (t:ℝ) (ht:|t|<r) :
    graphMotion hf hK hreg hr hinj h hh hbound (x.val+t • normal f x.val)=
      x.val+SmoothNormalReparametrization.reparametrize (half_pos hr) (h x) t • normal f x.val := by
  let e:=compactLevelNormalHomeomorph hf hK hreg hinj
  let p:{x:E//f x=a} × Ioo (-r) r := (x,⟨t,abs_lt.mp ht⟩)
  change graphMotion hf hK hreg hr hinj h hh hbound (e p).val=_
  rw [graphMotion_apply_mem hf hK hreg hr hinj h hh hbound (e p).property,
    graphTubeMotion_apply]
  change (e.symm (e p)).1.val+SmoothNormalReparametrization.reparametrize (half_pos hr)
    (h (e.symm (e p)).1) (e.symm (e p)).2.val • normal f (e.symm (e p)).1.val=_
  rw [e.symm_apply_apply]

theorem graphMotion_apply_level (x:{x:E//f x=a}) :
    graphMotion hf hK hreg hr hinj h hh hbound x.val=x.val+h x • normal f x.val := by
  simpa only [zero_smul,add_zero,SmoothNormalReparametrization.reparametrize_zero] using
    graphMotion_apply_offset hf hK hreg hr hinj h hh hbound x 0 (by simpa using hr)

/-- Literal forward expression in the actual smooth nearest coordinates. -/
theorem graphMotion_formula {z:E} (hz:z∈thickening r {x|f x=a}) :
    graphMotion hf hK hreg hr hinj h hh hbound z=
      let c:=nearestNormalCoordinates hK r z
      c.1+SmoothNormalReparametrization.reparametrize (half_pos hr)
        (h ⟨c.1,(nearestNormalCoordinates_spec hf hK hreg hz).1⟩) c.2 • normal f c.1 := by
  rw [graphMotion_apply_mem hf hK hreg hr hinj h hh hbound hz,graphTubeMotion_apply]
  simp only [nearestNormalCoordinates_eq_homeomorph_symm hf hK hreg hinj ⟨z,hz⟩]

/-- Literal inverse expression in the same nearest coordinates. -/
theorem graphMotion_symm_formula {z:E} (hz:z∈thickening r {x|f x=a}) :
    (graphMotion hf hK hreg hr hinj h hh hbound).symm z=
      let c:=nearestNormalCoordinates hK r z
      c.1+SmoothNormalReparametrization.inverse (half_pos hr)
        (h ⟨c.1,(nearestNormalCoordinates_spec hf hK hreg hz).1⟩) c.2 • normal f c.1 := by
  let e:=compactLevelNormalHomeomorph hf hK hreg hinj
  let p:=e.symm ⟨z,hz⟩
  let scalar:=SmoothNormalReparametrization.homeomorph (half_pos hr) (h p.1)
    (by linarith [hbound p.1])
  have hs:|scalar.symm p.2.val|<r := by
    apply (SmoothNormalReparametrization.abs_reparametrize_lt_iff_of_support_le (half_pos hr)
      (h p.1) (by linarith [hbound p.1]) (by linarith : 5*(r/2)/4≤r) _).mp
    change |scalar (scalar.symm p.2.val)|<r
    rw [Homeomorph.apply_symm_apply]
    exact abs_lt.mpr p.2.property
  simp only [nearestNormalCoordinates_eq_homeomorph_symm hf hK hreg hinj ⟨z,hz⟩]
  apply (graphMotion hf hK hreg hr hinj h hh hbound).injective
  rw [Homeomorph.apply_symm_apply]
  rw [SmoothNormalReparametrization.inverse_eq_homeomorph (half_pos hr) (h p.1)
    (by linarith [hbound p.1])]
  change z=graphMotion hf hK hreg hr hinj h hh hbound
    (p.1.val+scalar.symm p.2.val • normal f p.1.val)
  rw [graphMotion_apply_offset hf hK hreg hr hinj h hh hbound p.1 _ hs]
  change z=p.1.val+scalar (scalar.symm p.2.val) • normal f p.1.val
  rw [Homeomorph.apply_symm_apply]
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)).symm

/-- The image of the whole central level is exactly the literal graph. -/
theorem graphMotion_image_level :
    graphMotion hf hK hreg hr hinj h hh hbound '' {x:E|f x=a}=
      Set.range (fun x:{x:E//f x=a}=>x.val+h x • normal f x.val) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,(graphMotion_apply_level hf hK hreg hr hinj h hh hbound ⟨x,hx⟩).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,graphMotion_apply_level hf hK hreg hr hinj h hh hbound x⟩

/-- A zero height gives the identity on the entire ambient space. -/
theorem graphMotion_zero (hzero:∀x,h x=0) (z:E) :
    graphMotion hf hK hreg hr hinj h hh hbound z=z := by
  by_cases hz:z∈thickening r {x|f x=a}
  · rw [graphMotion_apply_mem hf hK hreg hr hinj h hh hbound hz,graphTubeMotion_apply]
    simp only [hzero,SmoothNormalReparametrization.reparametrize,zero_mul,add_zero]
    exact congrArg Subtype.val ((compactLevelNormalHomeomorph hf hK hreg hinj).apply_symm_apply ⟨z,hz⟩)
  · exact NormalGraph.extendByIdentityHomeomorph_apply_not_mem _ _ _ _ _ hz

variable (hcurv:∀x,f x=a → r * ‖fderiv ℝ (normal f) x‖≤1)
  (hlocal:∀x:{x:E//f x=a},∃ψ:E→ℝ,ψ x.val=h x ∧ ContDiffAt ℝ ∞ ψ x.val ∧
    ∀ᶠy in 𝓝 x.val,∀hy:f y=a,h ⟨y,hy⟩=ψ y)

include hinj hcurv hlocal in
private theorem contDiffAt_graph_formula {z:E} (hz:z∈thickening r {x|f x=a})
    {g:ℝ×ℝ→ℝ}
    (hg:ContDiffAt ℝ ∞ g
      (h ⟨(nearestNormalCoordinates hK r z).1,(nearestNormalCoordinates_spec hf hK hreg hz).1⟩,
        (nearestNormalCoordinates hK r z).2)) :
    ∃ψ:E→ℝ, ContDiffAt ℝ ∞ ψ (nearestNormalCoordinates hK r z).1 ∧
      ContDiffAt ℝ ∞ (fun y=>
        let c:=nearestNormalCoordinates hK r y
        c.1+g (ψ c.1,c.2) • normal f c.1) z ∧
      ∀ᶠy in 𝓝 z,∀hy:y∈thickening r {x|f x=a},
        h ⟨(nearestNormalCoordinates hK r y).1,(nearestNormalCoordinates_spec hf hK hreg hy).1⟩=
          ψ (nearestNormalCoordinates hK r y).1 := by
  let C:=nearestNormalCoordinates hK r
  have hs:=nearestNormalCoordinates_spec hf hK hreg hz
  have hc:ContDiffAt ℝ ∞ C z :=
    (contDiffOn_nearestNormalCoordinates hf hK hreg hinj hcurv).contDiffAt
      (isOpen_thickening.mem_nhds hz)
  obtain ⟨ψ,hψx,hψ,hψeq⟩:=hlocal ⟨(C z).1,hs.1⟩
  refine ⟨ψ,hψ,?_,?_⟩
  · have hn0:ContDiffAt ℝ ∞ (normal f) (C z).1 :=
      contDiffAt_normal hf (hreg _ hs.1)
    have hn:ContDiffAt ℝ ∞ (fun y=>normal f (C y).1) z := by
      simpa only [Function.comp_def] using (ContDiffAt.comp z hn0 hc.fst)
    have hgg:ContDiffAt ℝ ∞ g (ψ (C z).1,(C z).2) := by simpa only [hψx] using hg
    exact hc.fst.add ((hgg.comp z ((hψ.comp z hc.fst).prodMk hc.snd)).smul hn)
  · filter_upwards [hc.fst.continuousAt.eventually hψeq] with y hy
    intro hyt
    exact hy (nearestNormalCoordinates_spec hf hK hreg hyt).1

include hcurv hlocal in
theorem contDiff_graphMotion : ContDiff ℝ ∞ (graphMotion hf hK hreg hr hinj h hh hbound) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz:z∈thickening r {x|f x=a}
  · obtain ⟨ψ,_,hp,he⟩:=contDiffAt_graph_formula hf hK hreg hinj h hcurv hlocal hz
      (SmoothNormalReparametrization.contDiff_reparametrize (half_pos hr)).contDiffAt
    apply hp.congr_of_eventuallyEq
    filter_upwards [he,isOpen_thickening.mem_nhds hz] with y hy hyt
    rw [graphMotion_formula hf hK hreg hr hinj h hh hbound hyt]
    dsimp only
    rw [hy hyt]
  · have hzK:z∉cthickening (5*r/8) {x|f x=a} :=
      fun h=>hz (cthickening_subset_thickening' hr (by linarith : 5*r/8<r) _ h)
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hzK] with y hy
    exact graphMotion_fixed hf hK hreg hr hinj h hh hbound hy

include hcurv hlocal in
theorem contDiff_graphMotion_symm : ContDiff ℝ ∞ (graphMotion hf hK hreg hr hinj h hh hbound).symm := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz:z∈thickening r {x|f x=a}
  · obtain ⟨ψ,_,hp,he⟩:=contDiffAt_graph_formula hf hK hreg hinj h hcurv hlocal hz
      (SmoothNormalReparametrization.contDiffAt_inverse (half_pos hr)
        (by dsimp; linarith [hbound ⟨(nearestNormalCoordinates hK r z).1,
          (nearestNormalCoordinates_spec hf hK hreg hz).1⟩]))
    apply hp.congr_of_eventuallyEq
    filter_upwards [he,isOpen_thickening.mem_nhds hz] with y hy hyt
    rw [graphMotion_symm_formula hf hK hreg hr hinj h hh hbound hyt]
    dsimp only
    rw [hy hyt]
  · have hzK:z∉cthickening (5*r/8) {x|f x=a} :=
      fun h=>hz (cthickening_subset_thickening' hr (by linarith : 5*r/8<r) _ h)
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hzK] with y hy
    exact graphMotion_symm_fixed hf hK hreg hr hinj h hh hbound hy

/-- A genuine global smooth diffeomorphism with the exact normal-graph image. -/
def graphDiffeomorph : E ≃ₘ[ℝ] E where
  toEquiv := (graphMotion hf hK hreg hr hinj h hh hbound).toEquiv
  contMDiff_toFun := (contDiff_graphMotion hf hK hreg hr hinj h hh hbound hcurv hlocal).contMDiff
  contMDiff_invFun := (contDiff_graphMotion_symm hf hK hreg hr hinj h hh hbound hcurv hlocal).contMDiff

@[simp] theorem graphDiffeomorph_apply (z:E) :
    graphDiffeomorph hf hK hreg hr hinj h hh hbound hcurv hlocal z=
      graphMotion hf hK hreg hr hinj h hh hbound z := rfl

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphTubeMotion,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphTubeMotion_apply,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphTubeMotion_fixed,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphMotion,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphMotion_apply_mem,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphMotion_fixed,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphMotion_symm_fixed,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphMotion_apply_offset,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphMotion_apply_level,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphMotion_formula,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphMotion_symm_formula,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphMotion_image_level,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphMotion_zero,
      ``ExtendibilityPaper.Geometry.SmoothLevel.contDiff_graphMotion,
      ``ExtendibilityPaper.Geometry.SmoothLevel.contDiff_graphMotion_symm,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphDiffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothLevel.graphDiffeomorph_apply] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

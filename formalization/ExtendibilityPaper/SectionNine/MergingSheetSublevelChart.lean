import ExtendibilityPaper.SectionNine.MergingMaterialCollarSheets
import ExtendibilityPaper.SectionNine.BridgeFrameRawGerm
import ExtendibilityPaper.SectionNine.BridgeFrameOneSidedLevel
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlasPullback

/-! Local physical charts on material sheets. A compact core supplies continuity
of the inverse, including at a sheet boundary. A regular scalar germ on a sheet
can be represented by a global submersion using its first order affine part. -/
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open Geometry ImmersedHalfSpaceAtlas

variable {d : ℕ} [NeZero d] {X : Type*} [TopologicalSpace X] {phys : X → Ambient d}
variable {p : X} {r : ℝ}

omit [NeZero d] in
/-- The material around the foot is homeomorphic to an open piece of any
ambient model agreeing there with its sheet. -/
theorem Sheet.chart_of_germ (S : Sheet phys p r) (hr : 0 < r) (hp : Continuous phys)
    (D : Set (Ambient d)) (germ : ∀ᶠ z in 𝓝 (phys p), z∈S.model ↔ z∈D) :
    ∃ e : OpenPartialHomeomorph X D, p∈e.source ∧ ∀ q∈e.source,(e q).val=phys q := by
  obtain ⟨U,eq,op,inU⟩ := _root_.eventually_nhds_iff.mp germ
  let B := ball (phys p) (r/2) ∩ U
  let A := S.dom ∩ phys ⁻¹' B
  let K := S.dom ∩ phys ⁻¹' closedBall (phys p) (r/2)
  have bOpen : IsOpen B := isOpen_ball.inter op
  have aOpen : IsOpen A := S.isOpen_dom.inter (bOpen.preimage hp)
  have hA : p∈A := ⟨S.mem_dom,mem_ball_self (half_pos hr),inU⟩
  letI : Nonempty A := ⟨⟨p,hA⟩⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (S.isCompact_core _ (by linarith))
  have incl : A⊆K := fun _ hx => ⟨hx.1,ball_subset_closedBall hx.2.1⟩
  let f (x : A) : D := ⟨phys x, (eq _ x.property.2.2).mp
    ((S.image_eq ▸ mem_image_of_mem phys x.property.1 : phys x∈ball (phys p) r ∩ S.model).2)⟩
  have embed : IsEmbedding f := by
    have core : IsEmbedding (fun x : K => phys x.val) :=
      ((hp.comp continuous_subtype_val).isClosedEmbedding (fun x y h => Subtype.ext (S.injOn x.property.1 y.property.1 h))).isEmbedding
    exact IsEmbedding.of_comp_iff (g := (Subtype.val : D → Ambient d)) IsEmbedding.subtypeVal |>.mp
      (core.comp (IsEmbedding.of_comp_iff (g := (Subtype.val : K → X)) IsEmbedding.subtypeVal |>.mp IsEmbedding.subtypeVal :
        IsEmbedding (Set.inclusion incl)))
  have im : range f=Subtype.val ⁻¹' B := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property.2
    · intro hz
      have b : z.val∈ball (phys p) r := ball_subset_ball (by linarith : r/2 ≤ r) hz.1
      obtain ⟨x,hx,hz'⟩ := S.image_eq.symm ▸ (show z.val∈ball (phys p) r ∩ S.model from ⟨b,(eq _ hz.2).mpr z.property⟩)
      exact ⟨⟨x,hx,(show phys x∈B from hz'.symm ▸ hz)⟩,Subtype.ext hz'⟩
  have emb : IsOpenEmbedding f := ⟨embed,im ▸ bOpen.preimage continuous_subtype_val⟩
  let a := aOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : A → X)
  let b := emb.toOpenPartialHomeomorph f
  refine ⟨a.symm.trans b,⟨a.map_source (show (⟨p,hA⟩ : A)∈a.source from mem_univ _),mem_univ _⟩,?_⟩
  intro q hq
  change phys (a.symm q).val=phys q
  exact congrArg phys (a.right_inv hq.1)

omit [NeZero d] in
/-- A regular scalar defining function near a point has the same germ as a
global submersion. Its differential at other points is unconstrained. -/
theorem submersion_of_regular_germ (f : Ambient d → ℝ) (x : Ambient d)
    (sf : ContDiff ℝ ∞ f) (reg : fderiv ℝ f x ≠ 0) :
    ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, fderiv ℝ g y ≠ 0) ∧ g=ᶠ[𝓝 x] f := by
  let L := fderiv ℝ f x
  obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! h
    exact reg (by ext v; exact h v)
  let w := (L v)⁻¹ • v
  have hw : L w=1 := by simp [w,hv]
  let k (z : Ambient d) := z + (f (x+z)-f x-L z) • w
  have sk : ContDiff ℝ ∞ k := contDiff_id.add (((sf.comp (contDiff_const.add contDiff_id)).sub contDiff_const).sub L.contDiff |>.smul contDiff_const)
  have k0 : k 0=0 := by simp [k]
  have dx : HasFDerivAt (fun z => f (x+z)) L 0 := by
    have df : HasFDerivAt f L (x+id (0:Ambient d)) := by simpa using (sf.differentiable (by simp) x).hasFDerivAt
    simpa [Function.comp_def] using df.comp 0 ((hasFDerivAt_id (0:Ambient d)).const_add x)
  have dk : HasFDerivAt k (ContinuousLinearMap.id ℝ (Ambient d)) 0 := by
    simpa [k,Pi.add_def] using (hasFDerivAt_id (0:Ambient d)).add (((dx.sub_const (f x)).sub L.hasFDerivAt).smul_const w)
  obtain ⟨e,he,_,_⟩ := BridgeFrame.global_representative_of_germ sk k0 (ContinuousLinearEquiv.refl ℝ _) dk
  refine ⟨fun z => f x + L (e (z-x)),contDiff_const.add (L.contDiff.comp (e.contDiff.comp (contDiff_id.sub contDiff_const))),?_,?_⟩
  · intro z
    obtain ⟨u,hu⟩ := (SmoothDiffeomorphFamilyInverse.diffeomorph_fderiv_bijective e (z-x)).2 w
    have de := ((e.contDiff.differentiable (by simp) (z-x)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x))
    have dz := (L.hasFDerivAt.comp z de).const_add (f x)
    intro h
    have h0 := DFunLike.congr_fun (dz.fderiv.symm.trans h) u
    simp [ContinuousLinearMap.comp_apply,hu,hw] at h0
  · have tend : Tendsto (fun z : Ambient d => z-x) (𝓝 x) (𝓝 0) := by
      have hh : Continuous (fun z : Ambient d => z-x) := by fun_prop
      simpa using hh.tendsto x
    filter_upwards [tend.eventually he] with z hz
    rw [hz]
    simp [k,hw,smul_eq_mul]

/-- The smooth regular sublevel germ of a sheet gives a genuine chart of
the physical projection at the original material point. -/
theorem Sheet.chart_at_regular_germ (S : Sheet phys p r) (hr : 0 < r) (hp : Continuous phys)
    (f : Ambient d → ℝ) (U : Set (Ambient d)) (uo : IsOpen U) (inU : phys p∈U)
    (sf : ContDiffOn ℝ ∞ f U) (reg : fderiv ℝ f (phys p) ≠ 0) (zero : f (phys p)=0)
    (hS : ∀ᶠ z in 𝓝 (phys p), z∈S.model ↔ f z≤0) :
    ∃ C : ChartData phys, p∈C.chart.source ∧ (C.chart p).val 0=0 := by
  obtain ⟨F,sF,hF⟩ := BridgeFrame.compact_extension_on_open uo (isCompact_singleton (x:=phys p))
    (singleton_subset_iff.mpr inU) sf
  have eqF : F=ᶠ[𝓝 (phys p)] f := by simpa using hF
  obtain ⟨g,sg,sub,eqg⟩ := submersion_of_regular_germ F (phys p) sF (by rw [eqF.fderiv_eq (𝕜:=ℝ)]; exact reg)
  have agree := eqg.trans eqF
  obtain ⟨e,he,hphys⟩ := S.chart_of_germ hr hp {z | g z ≤ 0} (by
    filter_upwards [hS,agree] with z hz he using he.symm ▸ hz)
  obtain ⟨C,hc,hb⟩ := exists_chartData_of_sublevel sg (fun x => norm_pos_iff.mpr (sub x)) e
    (fun q hq => (hphys q hq).symm) p he
  exact ⟨C,hc,hb.mpr (agree.self_of_nhds.trans zero)⟩

theorem Sheet.chart_at_interior (S : Sheet phys p r) (hr : 0 < r) (hp : Continuous phys)
    (hi : phys p∈interior S.model) :
    ∃ C : ChartData phys, p∈C.chart.source ∧ (C.chart p).val 0≠0 := by
  obtain ⟨e,he,hphys⟩ := S.chart_of_germ hr hp {z | (0:ℝ) ≤ 1} (by
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with z hz using ⟨fun _ => zero_le_one,fun _ => hz⟩)
  obtain ⟨C,hc,hb⟩ := exists_chartData_of_sublevel (f:=fun _ => (0:ℝ)) (a:=1) contDiff_const
    (fun x => (zero_ne_one x.property).elim) e (fun q hq => (hphys q hq).symm) p he
  exact ⟨C,hc,fun h => zero_ne_one (hb.mp h)⟩

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar

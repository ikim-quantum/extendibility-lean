import ExtendibilityPaper.Geometry.RawFamilyNormalLiftOpen

/-! Compactness shrinks the actual embedded closed strip to an open collar
image. The required boundary neighborhoods come from half-space coverage. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry

/-- An open piece of an embedded source has open image whenever its image
lies inside the ambient interior of the full embedded image. -/
theorem isOpenEmbedding_restrict_of_image_interior
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F:X→Y} (hF:IsEmbedding F) {S:Set X} (hS:IsOpen S)
    (hSI:F '' S ⊆ interior (range F)) : IsOpenEmbedding (S.domRestrict F) := by
  refine ⟨hF.comp IsEmbedding.subtypeVal,?_⟩
  obtain ⟨U,hU,he⟩ := hF.isInducing.image_eq_isOpen_inter_range hS
  have hi : F '' S=U ∩ interior (range F) := by
    apply Subset.antisymm
    · intro y hy
      exact ⟨(he ▸ hy).1,hSI hy⟩
    · intro y hy
      rw [he]
      exact ⟨hy.1,interior_subset hy.2⟩
  have hr : range (S.domRestrict F)=F '' S := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [hr,hi]
  exact hU.inter isOpen_interior

/-- A compact embedded closed strip whose zero section has ambient image
neighborhoods restricts to one open positive strip. -/
theorem exists_open_embedding_closed_strip
    {N M:Type*} [TopologicalSpace N] [CompactSpace N] [TopologicalSpace M]
    {ε:ℝ} (hε:0<ε) (F:N×Icc (0:ℝ) ε→M) (hF:IsEmbedding F)
    (hzero:∀n,range F∈𝓝 (F (n,⟨0,⟨le_rfl,hε.le⟩⟩))) :
    ∃δ:ℝ,0<δ ∧ δ<ε ∧
      IsOpenEmbedding (({p:N×Icc (0:ℝ) ε | (p.2:ℝ)<δ}).domRestrict F) := by
  let V := F ⁻¹' interior (range F)
  have hV : IsOpen V := isOpen_interior.preimage hF.continuous
  have hzeroV : (univ:Set N) ×ˢ ({⟨0,⟨le_rfl,hε.le⟩⟩}:Set (Icc (0:ℝ) ε)) ⊆ V := by
    rintro ⟨n,t⟩ ⟨_,ht⟩
    obtain rfl := mem_singleton_iff.mp ht
    exact mem_interior_iff_mem_nhds.mpr (hzero n)
  obtain ⟨B,T,_,hT,hB,hzeroT,hBT⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hV hzeroV
  obtain ⟨r,hr,hrT⟩ := Metric.mem_nhds_iff.mp
    (hT.mem_nhds (hzeroT (mem_singleton (⟨0,⟨le_rfl,hε.le⟩⟩:Icc (0:ℝ) ε))))
  refine ⟨min r (ε/2),lt_min hr (by positivity),(min_le_right _ _).trans_lt (by linarith),?_⟩
  apply isOpenEmbedding_restrict_of_image_interior hF
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  rintro _ ⟨p,hp,rfl⟩
  apply hBT
  refine ⟨hB (mem_univ _),hrT ?_⟩
  change dist (p.2:ℝ) 0<r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg p.2.property.1]
  exact hp.trans_le (min_le_left _ _)

namespace ImmersedRegion.InnerNormalCollar
variable {d:ℕ} [NeZero d]
variable {M:Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N:Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {f:ImmersedRegion d M N} {normal:f.UnitNormal} {R:ℝ}

/-- Literal half-space parameters agree homeomorphically with the shallow
part of a closed real-depth strip. -/
def normalLiftSourceClosedEquiv {a δ:ℝ} (hδa:δ≤a) :
    normalLiftSource (N:=N) δ ≃ₜ {p:N×Icc (0:ℝ) a | (p.2:ℝ)<δ} where
  toFun p := ⟨(p.val.1,⟨collarParameter p.val,collarParameter_nonneg p.val,p.property.le.trans hδa⟩),p.property⟩
  invFun p := ⟨(p.val.1,WorkingCollar.inwardHalf p.val.2.val),by
    change max 0 p.val.2.val<δ
    rw [max_eq_right p.val.2.property.1]
    exact p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact WorkingCollar.inwardHalf_of_half p.val.2
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact max_eq_right p.val.2.property.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_fst.comp continuous_subtype_val
    · apply Continuous.subtype_mk
      unfold collarParameter
      fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (WorkingCollar.continuous_inwardHalf.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))

variable [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [T2Space M]

/-- The actual raw normal lift has an open source embedding at some positive
width. Every premise is raw immersion data and one reference source collar. -/
theorem exists_open_normal_lift
    (u:f.InnerNormalCollar normal R) (hR:0<R)
    (g:ImmersedRegion d M N) (hb:f.boundary=g.boundary) :
    ∃(ε:ℝ)(L:N×ℝ→M),0<ε ∧
      ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡∂ d) ∞ L (univ ×ˢ Ico 0 ε) ∧
      IsOpenEmbedding ((normalLiftSource ε).domRestrict (normalLiftForward L)) ∧
      (∀n,L (n,0)=g.boundary.inclusion n) ∧
      ∀n,∀t∈Ico 0 ε,L (n,t)∈u.chart.target ∧
        g.map (L (n,t))=g.boundaryMap n-t • (u.inducedNormal hR g hb).map n := by
  obtain ⟨a,L,ha,hLs,hE,hzero,hphys⟩ := u.exists_uniform_closed_normal_embedding hR g hb
  have hsub : (univ:Set N) ×ˢ Ico 0 a ⊆ univ ×ˢ Icc 0 a :=
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.le⟩
  let F : N×Icc (0:ℝ) a→M := fun p => L (p.1,p.2)
  have hneigh (n:N) : range F∈𝓝 (F (n,⟨0,⟨le_rfl,ha.le⟩⟩)) := by
    have hn := u.normalLift_image_mem_nhds_boundary hR g hb ha L (hLs.mono hsub)
      (fun p hp => (hphys p.1 p.2 ⟨hp.2.1,hp.2.2.le⟩).1) hzero
      (fun n t ht => (hphys n t ⟨ht.1,ht.2.le⟩).2) n
    change range F∈𝓝 (L (n,0))
    rw [hzero]
    apply mem_of_superset hn
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(p.1,⟨p.2,hp.2.1,hp.2.2.le⟩),rfl⟩
  obtain ⟨δ,hδ,hδa,hopen⟩ := exists_open_embedding_closed_strip ha F hE.isEmbedding hneigh
  have hδsub : (univ:Set N) ×ˢ Ico 0 δ ⊆ univ ×ˢ Icc 0 a :=
    fun p hp => ⟨hp.1,hp.2.1,(hp.2.2.trans hδa).le⟩
  refine ⟨δ,L,hδ,hLs.mono hδsub,?_,hzero,?_⟩
  · exact hopen.comp (normalLiftSourceClosedEquiv (N:=N) hδa.le).isOpenEmbedding
  · intro n t ht
    exact hphys n t ⟨ht.1,(ht.2.trans hδa).le⟩

end ImmersedRegion.InnerNormalCollar
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.isOpenEmbedding_restrict_of_image_interior,
      ``ExtendibilityPaper.Geometry.exists_open_embedding_closed_strip,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftSourceClosedEquiv,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_open_normal_lift] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

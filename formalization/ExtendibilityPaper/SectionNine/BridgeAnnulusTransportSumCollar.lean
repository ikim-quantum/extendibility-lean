import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportSum

/-! The two material annuli as a single smooth disjoint-union source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli.MaterialSum
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}


variable (p : Bool → Point b R)

private def forward (z : (N⊕N) × EuclideanHalfSpace 1) : M⊕M :=
  merge (fun i x => tag i ((p i).collar.chart (x,z.2))) z.1

private def backward (z : M⊕M) : (N⊕N) × EuclideanHalfSpace 1 :=
  merge (fun i x => (tag i ((p i).collar.chart.symm x).1,((p i).collar.chart.symm x).2)) z

private def target (z : M⊕M) : Prop := merge (fun i x => x∈(p i).collar.chart.target) z

private theorem forward_smooth : ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞
    (forward p) {z | ImmersedRegion.collarParameter z<R} := by
  rintro ⟨n,t⟩ h
  obtain ⟨i,n,rfl⟩ := tag_surj n
  let u := (p i).collar
  have hm : (n,t)∈u.chart.source := by rw [u.source_eq]; exact h
  let g (z : (N⊕N) × EuclideanHalfSpace 1) := (fold z.1,z.2)
  have hg : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞ g :=
    (smooth_fold.comp contMDiff_fst).prodMk contMDiff_snd
  have he : g (tag i n,t)=(n,t) := Prod.ext (fold_tag i n) rfl
  have hm' : g (tag i n,t)∈u.chart.source := he ▸ hm
  apply ContMDiffAt.contMDiffWithinAt
  apply ((smooth_tag i).contMDiffAt.comp _ ((u.smooth.contMDiffAt (u.chart.open_source.mem_nhds hm')).comp _ hg.contMDiffAt)).congr_of_eventuallyEq
  have H := (continuous_fst.tendsto (tag i n,t)).eventually (tagged_nhds i n)
  filter_upwards [H] with z hz
  change merge _ z.1=tag i (u.chart (fold z.1,z.2))
  nth_rw 1 [←hz]
  exact merge_tag _ _ _

private theorem backward_smooth : ContMDiffOn (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
    (backward p) {z | target p z} := by
  intro z hz
  obtain ⟨i,x,rfl⟩ := tag_surj z
  let u := (p i).collar
  have hm : x∈u.chart.target := by simpa only [Set.mem_ofPred_eq,target,merge_tag] using hz
  have hm' : fold (tag i x)∈u.chart.target := by rw [fold_tag]; exact hm
  have hg := (u.smooth_symm.contMDiffAt (u.chart.open_target.mem_nhds hm')).comp _
    (smooth_fold (I:=𝓡∂ d)).contMDiffAt
  apply ContMDiffAt.contMDiffWithinAt
  apply (((smooth_tag i).contMDiffAt.comp _ (contMDiff_fst.contMDiffAt.comp _ hg)).prodMk (contMDiff_snd.contMDiffAt.comp _ hg)).congr_of_eventuallyEq
  filter_upwards [tagged_nhds i x] with z hz
  change merge _ z=(tag i (u.chart.symm (fold z)).1,(u.chart.symm (fold z)).2)
  nth_rw 1 [←hz]
  exact merge_tag _ _ _

private def collarChart : OpenPartialHomeomorph ((N⊕N) × EuclideanHalfSpace 1) (M⊕M) where
  toFun := forward p
  invFun := backward p
  source := {z | ImmersedRegion.collarParameter z<R}
  target := {z | target p z}
  open_source := isOpen_lt (by unfold ImmersedRegion.collarParameter; fun_prop) continuous_const
  open_target := isOpen_sum_iff.mpr ⟨(p false).collar.chart.open_target,(p true).collar.chart.open_target⟩
  continuousOn_toFun := (forward_smooth p).continuousOn
  continuousOn_invFun := (backward_smooth p).continuousOn
  map_source' := by
    rintro ⟨n,t⟩ h
    obtain ⟨i,n,rfl⟩ := tag_surj n
    have hn : (n,t)∈(p i).collar.chart.source := by rw [(p i).collar.source_eq]; exact h
    simpa only [mem_setOf_eq,target,forward,merge_tag] using (p i).collar.chart.map_source hn
  map_target' := by
    rintro z h
    obtain ⟨i,x,rfl⟩ := tag_surj z
    have hx : x∈(p i).collar.chart.target := by simpa only [mem_setOf_eq,target,merge_tag] using h
    have ht := (p i).collar.chart.map_target hx
    rw [(p i).collar.source_eq] at ht
    simpa only [mem_setOf_eq,backward,merge_tag,ImmersedRegion.collarParameter] using ht
  left_inv' := by
    rintro ⟨n,t⟩ h
    obtain ⟨i,n,rfl⟩ := tag_surj n
    have hn : (n,t)∈(p i).collar.chart.source := by rw [(p i).collar.source_eq]; exact h
    simp only [forward,backward,merge_tag,(p i).collar.chart.left_inv hn]
  right_inv' := by
    intro z h
    obtain ⟨i,x,rfl⟩ := tag_surj z
    have hx : x∈(p i).collar.chart.target := by simpa only [mem_setOf_eq,target,merge_tag] using h
    simp only [forward,backward,merge_tag,Prod.mk.eta,(p i).collar.chart.right_inv hx]

def collar : (region p).InnerNormalCollar (normal p) R where
  chart := collarChart p
  source_eq := rfl
  smooth := forward_smooth p
  smooth_symm := backward_smooth p
  boundary_eq := by
    intro n
    obtain ⟨i,n,rfl⟩ := tag_surj n
    change merge (fun i x => tag i ((p i).collar.chart (x,0))) (tag i n)=merge (fun i => tag i ∘ b.inclusion) (tag i n)
    simp only [merge_tag,Function.comp_apply,(p i).collar.boundary_eq,(p i).boundary_eq]
  normal_formula := by
    rintro ⟨n,t⟩ h
    obtain ⟨i,n,rfl⟩ := tag_surj n
    have hn : (n,t)∈(p i).collar.chart.source := by rw [(p i).collar.source_eq]; exact h
    change merge (fun i => (p i).f.map) (merge (fun i x => tag i ((p i).collar.chart (x,t))) (tag i n))=_ 
    rw [merge_tag,merge_tag,boundaryMap_tag]
    change (p i).f.map ((p i).collar.chart (n,t))=_ - _ • merge (fun i => (p i).normal.map) (tag i n)
    rw [merge_tag]
    exact (p i).collar.normal_formula (n,t) hn

def point : Point (boundary b) R :=
  ⟨region p,rfl,normal p,(p false).positive,curvature p,⟨collar p⟩⟩

end ExtendibilityPaper.SectionNine.MovingAnnuli.MaterialSum

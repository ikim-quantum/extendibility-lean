import ExtendibilityPaper.SectionNine.MergingWholeTrenchDisk

/-! Ambient continuation of compact regular bodies. The defining function
may be local to a neighborhood of their boundaries. -/
noncomputable section
open Set Filter Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging
open _root_.ExtendibilityPaper.Geometry

private theorem uniform_parameter {E : Type*} [TopologicalSpace E] {K : Set E} (hk : IsCompact K)
    {t : ℝ} {p : ℝ → E → Prop} (localP : ∀ x∈K, ∀ᶠ z : ℝ × E in 𝓝 (t,x), p z.1 z.2) :
    ∀ᶠ u in 𝓝 t, ∀ x∈K,p u x := by
  have h := hk.mem_prod_nhdsSet_of_forall (s:={z : ℝ × E | p z.1 z.2}) (l:=𝓝 t)
    (fun x hx => by rw [←nhds_prod_eq]; exact localP x hx)
  obtain ⟨A,ha,B,hb,sub⟩ := Filter.mem_prod_iff.mp h
  exact mem_of_superset ha (fun u hu x hx => sub (show (u,x)∈A ×ˢ B from ⟨hu,subset_of_mem_nhdsSet hb hx⟩))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {T : ℝ → Set E} {φ : ℝ → E → ℝ} {J : Set ℝ} {Ω K : Set E}

/-- A jointly smooth defining function with no critical point on its spatial
zero levels gives a local ambient diffeomorphism. The compact control set
only has to contain the region where membership can change. -/
theorem compact_level_family_step (op : IsOpen Ω) (time : IsOpen J)
    (smooth : ContDiffOn ℝ ∞ (Function.uncurry φ) (J ×ˢ Ω))
    {I : Set ℝ} (inside : I⊆J) (compact : ∀ t∈I, IsCompact (T t))
    (mem : ∀ t∈I,∀ x∈Ω, x∈T t ↔ φ t x≤0)
    (edge : ∀ t∈I, frontier (T t)={x | x∈Ω ∧ φ t x=0})
    (reg : ∀ t∈I,∀ x∈Ω, φ t x=0 → fderiv ℝ (φ t) x≠0)
    (hk : IsCompact K) (sub : K⊆Ω)
    (fixed : ∀ t∈I,∀ u∈I,∀ x∉K, x∈T u ↔ x∈T t) (t : ℝ) (ht : t∈I) :
    ∃ δ>0, ∀ u∈I, |u-t|<δ → ∃ D : E ≃ₘ[ℝ] E, D '' T t=T u := by
  let G := Function.uncurry φ
  have productOpen := time.prod op
  have atG {u x} (hu : u∈J) (hx : x∈Ω) : ContDiffAt ℝ ∞ G (u,x) :=
    smooth.contDiffAt (productOpen.mem_nhds ⟨hu,hx⟩)
  have sx {u x} (hu : u∈J) (hx : x∈Ω) : ContDiffAt ℝ ∞ (φ u) x :=
    (atG hu hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have derivative {z : ℝ × E} (hz : z∈J ×ˢ Ω) :
      fderiv ℝ (φ z.1) z.2 = (fderiv ℝ G z).comp L := by
    exact (((atG hz.1 hz.2).differentiableAt (by simp)).hasFDerivAt.comp z.2
      (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  have cd {x} (hx : x∈Ω) : ContinuousAt (fun z : ℝ × E => fderiv ℝ (φ z.1) z.2) (t,x) := by
    have loc := productOpen.mem_nhds (show (t,x)∈J ×ˢ Ω from ⟨inside ht,hx⟩)
    have cg := ((smooth.fderiv_of_isOpen productOpen (m:=0) (by simp)).continuousOn _ ⟨inside ht,hx⟩).continuousAt loc
    exact (cg.clm_comp continuousAt_const).congr (Filter.mem_of_superset loc fun z hz => (derivative hz).symm)
  let Z := frontier (T t)
  have zc : IsCompact Z := (compact t ht).of_isClosed_subset isClosed_frontier (compact t ht).isClosed.frontier_subset
  have sf : ContDiffOn ℝ ∞ (φ t) Ω := fun x hx => (sx (inside ht) hx).contDiffWithinAt
  obtain ⟨g,sg,body,zero,near⟩ := exists_global_defining op sf (compact t ht).isClosed zc
    (mem t ht) (edge t ht)
  have bodyEq : {x | g x≤0}=T t := Set.ext body
  have zeroEq : {x | g x=0}=Z := Set.ext zero
  obtain ⟨A,openA,contains,agree⟩ := mem_nhdsSet_iff_exists.mp near
  have zΩ : Z⊆Ω := fun x hx => (show x∈{x | x∈Ω ∧ φ t x=0} from (edge t ht) ▸ (show x∈frontier (T t) from hx)).1
  have dreg (x) (hx : g x=0) : 0<‖fderiv ℝ g x‖ := by
    have hit := (zero x).mp hx
    have germ : g=ᶠ[𝓝 x] φ t := near.filter_mono (nhds_le_nhdsSet hit)
    rw [germ.fderiv_eq]
    exact norm_pos_iff.mpr (reg t ht x (zΩ hit) (((edge t ht) ▸ hit).2))
  obtain ⟨ε,he,room⟩ := zc.exists_cthickening_subset_open (openA.inter op) (subset_inter contains zΩ)
  have cg : IsCompact {x | g x≤0} := bodyEq ▸ compact t ht
  obtain ⟨r,m,hr,small,hm,step⟩ := LevelStep.exists_data sg cg dreg he
  let K₁ := cthickening r Z
  have fits : K₁⊆A ∩ Ω := (cthickening_mono small Z).trans room
  have tubePt (x : E) (hx : g x=0) (v : ℝ) (hv : |v|<r) : x+v • SmoothLevel.normal g x∈K₁ := by
    apply mem_cthickening_of_dist_le _ x _ _ ((zero x).mp hx)
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,SmoothLevel.norm_normal g (dreg x hx),mul_one,Real.norm_eq_abs]
    exact hv.le
  have gradClose : ∀ᶠ u in 𝓝 t, ∀ x∈K₁, |φ u x-φ t x|<m ∧
      ‖fderiv ℝ (φ u) x-fderiv ℝ (φ t) x‖<m := by
    apply uniform_parameter zc.cthickening
    intro x hx
    have here := (fits hx).2
    have cv := (atG (inside ht) here).continuousAt
    have cx := (sx (inside ht) here).continuousAt
    have v := (cv.sub (cx.comp continuous_snd.continuousAt)).abs
    have contD := cd here
    have vertical : ContinuousAt (fun z : E => fderiv ℝ (φ t) z) x :=
      contD.comp (continuousAt_const.prodMk continuousAt_id)
    have w := (contD.sub (vertical.comp continuous_snd.continuousAt)).norm
    exact (v.eventually (gt_mem_nhds (by simpa [G] using hm))).and
      (w.eventually (gt_mem_nhds (by simpa using hm)))
  let K₂ := K \ thickening r Z
  have signClose : ∀ᶠ u in 𝓝 t, ∀ x∈K₂, 0<φ u x*φ t x := by
    apply uniform_parameter (hk.diff isOpen_thickening)
    intro x hx
    have here := sub hx.1
    have nonzero : φ t x≠0 := fun h => hx.2 (self_subset_thickening hr _ (by change x∈frontier (T t); rw [edge t ht]; exact ⟨here,h⟩))
    have cont := (atG (inside ht) here).continuousAt.mul
      ((sx (inside ht) here).continuousAt.comp continuous_snd.continuousAt)
    exact cont.eventually (lt_mem_nhds (mul_self_pos.mpr nonzero))
  obtain ⟨δ,hd,hball⟩ := Metric.mem_nhds_iff.mp (gradClose.and signClose)
  refine ⟨δ,hd,?_⟩
  intro u hu diff
  obtain ⟨variation,sgn⟩ := hball (show u∈ball t δ from by rwa [mem_ball,Real.dist_eq])
  have D : LevelStep.Data g (φ u) r (r/4) := by
    apply step
    intro x hx v hv
    let y := x+v • SmoothLevel.normal g x
    have h := tubePt x hx v hv
    have ay := (fits h).1
    have germ : g=ᶠ[𝓝 y] φ t := Filter.mem_of_superset (openA.mem_nhds ay) fun _ hy => agree hy
    exact ⟨sx (inside hu) (fits h).2,germ.self_of_nhds ▸ (variation y h).1.le,
      (show fderiv ℝ g y=fderiv ℝ (φ t) y from germ.fderiv_eq) ▸ (variation y h).2.le⟩
  refine ⟨LevelStep.isotopy D 1,?_⟩
  rw [←bodyEq]
  apply LevelStep.isotopy_one_image D
  · intro x hx v hv
    exact mem u hu _ (fits (tubePt x hx v hv)).2
  · intro x far
    rw [body]
    by_cases inK : x∈K
    · rw [mem u hu x (sub inK),mem t ht x (sub inK)]
      rw [zeroEq] at far
      rcases mul_pos_iff.mp (sgn x ⟨inK,far⟩) with h|h
      · exact iff_of_false (not_le.mpr h.1) (not_le.mpr h.2)
      · exact iff_of_true h.1.le h.2.le
    · exact fixed t ht u hu x inK

/-- A smooth family of regular sublevels contained in its compact initial
body gives an ambient diffeomorphism between the endpoint bodies. -/
theorem sublevel_family_diffeomorph {f : ℝ → E → ℝ} (smooth : ContDiff ℝ ∞ (Function.uncurry f))
    (compact₀ : IsCompact {x | f 0 x≤0})
    (nested : ∀ t∈Icc (0:ℝ) 1, {x | f t x≤0}⊆{x | f 0 x≤0})
    (reg : ∀ t∈Icc (0:ℝ) 1,∀ x, f t x=0 → fderiv ℝ (f t) x≠0) :
    ∃ D : E ≃ₘ[ℝ] E, D '' {x | f 0 x≤0}={x | f 1 x≤0} := by
  let T := fun t : ℝ => {x | f t x≤0}
  let I := Icc (0:ℝ) 1
  have cont (t : ℝ) : Continuous (f t) := smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have compact (t) (ht : t∈I) : IsCompact (T t) := compact₀.of_isClosed_subset
    (isClosed_le (cont t) continuous_const) (nested t ht)
  have edge (t) (ht : t∈I) : frontier (T t)={x | x∈(univ : Set E) ∧ f t x=0} := by
    simpa [T] using SmoothLevel.frontier_closedSublevel (cont t) (reg t ht)
  obtain ⟨D,map,_⟩ := exists_diffeomorph_of_local_steps (𝒯:=T) ∅ (by norm_num : (0:ℝ)≤1) (by
    intro t ht
    obtain ⟨δ,hd,step⟩ := compact_level_family_step (φ:=f) (J:=(univ : Set ℝ)) (Ω:=(univ : Set E))
      isOpen_univ isOpen_univ smooth.contDiffOn (subset_univ I) compact (fun _ _ _ _ => Iff.rfl) edge
      (fun t ht x _ => reg t ht x) compact₀ (subset_univ _) (fun t ht u hu x hx =>
        iff_of_false (fun hit => hx (nested u hu hit)) (fun hit => hx (nested t ht hit))) t ht
    refine ⟨δ,hd,fun u hu diff => ?_⟩
    obtain ⟨D,map⟩ := step u hu diff
    exact ⟨D,map,fun _ h => h.elim⟩)
  exact ⟨D,map⟩

end ExtendibilityPaper.SectionNine.StandardMerging
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.compact_level_family_step

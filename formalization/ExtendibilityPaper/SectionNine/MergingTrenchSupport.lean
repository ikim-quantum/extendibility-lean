import ExtendibilityPaper.SectionNine.MergingCapLatitude
import ExtendibilityPaper.SectionNine.MergingSmoothedCaps
import ExtendibilityPaper.Geometry.SmoothDiskOuterBoundary
import ExtendibilityPaper.Geometry.ThickeningFrontier

/-! Physical support of a trench cut in a merging configuration. The band
is open on the sphere, so the inclusion of its rim neighborhoods in the
erased region requires taking its closure before thickening. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- In dimension at least two each physical latitude rim has a point. -/
theorem physical_rim_nonempty (hd : 2≤d) (j : Bool) : (F.boundaryMap '' rim i j).Nonempty := by
  let := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨k,ne⟩ := exists_ne i
  let h : ℝ := if j then 1/2 else -1/2
  let v : Ambient d := EuclideanSpace.single i h + EuclideanSpace.single k (Real.sqrt (3/4))
  have hh : |h|^2=1/4 := by cases j <;> norm_num [h]
  have unit : ‖v‖=1 := by
    have sq : ‖v‖^2=1 := by
      rw [show ‖v‖^2=_ from norm_add_sq_real _ _]
      simp [EuclideanSpace.inner_single_left,ne.symm,hh,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      norm_num [div_pow]
    nlinarith [norm_nonneg v]
  let p : Boundary d := ⟨v,mem_sphere_zero_iff_norm.mpr unit⟩
  refine ⟨_,p,?_,rfl⟩
  change v i=h
  simp [v,ne.symm]

/-- At either latitude the open middle band approaches every rim point. -/
theorem rim_subset_closure_band (u : Bool) : rim i u ⊆ closure (band i) := by
  intro x hx
  let e := capAxis i u
  have he : ‖e‖=1 := capAxis_norm i u
  have height : ⟪e,x.val⟫_ℝ=1/2 := by
    cases u <;> simp_all [rim,e,capAxis,EuclideanSpace.inner_single_left]
    norm_num
  let v := hemisphereStereo e he x.val
  have back : inverseStereo e v=x.val :=
    inverseStereo_hemisphereStereo e he (mem_sphere_zero_iff_norm.mp x.property) (by linarith)
  have normv : ‖v‖^2=1/3 := by
    rw [←back,inverseStereo_inner e he,div_eq_iff (by positivity)] at height
    linarith
  let γ (t : ℝ) := inverseStereoSphere e he (t • v)
  have cont : Continuous γ := (contMDiff_inverseStereoSphere e he).continuous.comp
    (continuous_id.smul continuous_const)
  have one : γ 1=x := by
    change inverseStereoSphere e he ((1:ℝ) • v)=x
    rw [one_smul]
    exact Subtype.ext back
  rw [←one]
  apply closure_mono (s:=γ '' Ioo 1 (3/2)) _ (mem_closure_image cont.continuousAt (by
    rw [closure_Ioo (by norm_num : (1:ℝ)≠3/2)]
    exact ⟨le_rfl,by norm_num⟩))
  rintro _ ⟨t,ht,rfl⟩
  have tn := ht.1
  have tp := ht.2
  have ts : 1<t^2 := by nlinarith [mul_pos (sub_pos.mpr tn) (by linarith : 0<t+1)]
  have tl : t^2<3 := by nlinarith [mul_pos (sub_pos.mpr tp) (by linarith : 0<3/2+t)]
  have sq : ‖t • v‖^2=t^2/3 := by
    rw [norm_smul,mul_pow,normv,Real.norm_eq_abs,sq_abs]; ring
  have h := inverseStereo_inner e he (t • v)
  rw [sq] at h
  have pos : 0<⟪e,(γ t).val⟫_ℝ := by
    change 0<⟪e,inverseStereo e (t • v)⟫_ℝ
    rw [h]; exact div_pos (by linarith) (by positivity)
  have high : ⟪e,(γ t).val⟫_ℝ<1/2 := by
    change ⟪e,inverseStereo e (t • v)⟫_ℝ<1/2
    rw [h,div_lt_iff₀ (by positivity)]; linarith
  change ¬ ((γ t).val i ≤ -(1:ℝ)/2 ∨ (1:ℝ)/2 ≤ (γ t).val i)
  intro either
  cases u <;> simp [e,capAxis,EuclideanSpace.inner_single_left] at pos high <;>
    rcases either with low|top <;> linarith

/-- Any closed neighborhood strictly thinner than the physical thickness
around either rim is contained in the open erased set E. -/
theorem rim_buffer_subset_erased (u : Bool) {a h : ℝ} (ha : 0<a) (hh : h<a) :
    cthickening h (F.boundaryMap '' rim i u) ⊆ (configuration F i a).E := by
  have near := cthickening_subset_thickening' ha hh (F.boundaryMap '' rim i u)
  have inCap : F.boundaryMap '' rim i u ⊆ capPair F i := by
    rintro _ ⟨n,hn,rfl⟩
    cases u with
    | false => exact Or.inl ⟨n,(show n.val i = -1/2 from hn).le,rfl⟩
    | true => exact Or.inr ⟨n,(show n.val i = 1/2 from hn).ge,rfl⟩
  have inBand : F.boundaryMap '' rim i u ⊆ closure (F.boundaryMap '' band i) := by
    rintro _ ⟨n,hn,rfl⟩
    exact mem_closure_image F.boundaryMap.contMDiff.continuous.continuousAt
      (rim_subset_closure_band i u hn)
  intro x hx
  refine ⟨thickening_subset_of_subset a inCap (near hx),?_⟩
  rw [←thickening_closure]
  exact thickening_subset_of_subset a inBand (near hx)

/-- Two local modifications of the outer parallel ball. The predicates can
select different smoothings on the attached and free sides of either rim. -/
def trenchCuts (a : ℝ) (cut : Bool → Set (Ambient d)) : Set (Ambient d) :=
  (cthickening (3*a/4) (F.boundaryMap '' rim i false) ∩ cut false) ∪
  (cthickening (3*a/4) (F.boundaryMap '' rim i true) ∩ cut true)

def trenchedBody (a : ℝ) (cut : Bool → Set (Ambient d)) : Set (Ambient d) :=
  cthickening (a/2) F.image \ trenchCuts F i a cut

theorem closure_trenchCuts_subset_erased {a b : ℝ} (ha : 0<a) (gap : 3*b/4<a) (cut : Bool → Set (Ambient d)) :
    closure (trenchCuts F i b cut) ⊆ (configuration F i a).E := by
  let U (j : Bool) := cthickening (3*b/4) (F.boundaryMap '' rim i j)
  have sub : trenchCuts F i b cut ⊆ U false ∪ U true := union_subset_union inter_subset_left inter_subset_left
  exact (closure_minimal sub (isClosed_cthickening.union isClosed_cthickening)).trans
    (union_subset (rim_buffer_subset_erased F i false ha gap)
      (rim_buffer_subset_erased F i true ha gap))

theorem support_eq_thickening {a : ℝ} (ha : 0<a) :
    (configuration F i a).support=thickening a F.image := by
  rw [thickening_eq_interior_union_frontier F.isCompact_image ha,←F.boundaryMap_range_eq_frontier,
    ←patches_cover F i,thickening_union]
  ext x
  simp only [MicroRecipe.Configuration.support,configuration,mem_union,mem_sdiff,mem_inter_iff]
  tauto

/-- All of C survives, the body stays in BCDE, and every missing point
of the parallel ball lies in the actual erased region E. -/
theorem trenchedBody_regions {a b : ℝ} (hb : 0<b) (fit : b≤a) (cut : Bool → Set (Ambient d)) :
    (configuration F i a).C ⊆ trenchedBody F i b cut ∧
    trenchedBody F i b cut ⊆ (configuration F i a).support ∧
    cthickening (b/2) F.image \ trenchedBody F i b cut ⊆ (configuration F i a).E := by
  have ha := hb.trans_le fit
  have erased := closure_trenchCuts_subset_erased F i ha (by linarith : 3*b/4<a) cut
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have coreMem := (core F i a) ▸ hx
    refine ⟨closure_subset_cthickening _ _ (subset_closure (interior_subset coreMem.1)),?_⟩
    intro removed
    have inE := erased (subset_closure removed)
    exact (configuration F i a).disjoint_CE.le_bot ⟨hx,inE⟩
  · rw [support_eq_thickening F i ha]
    exact sdiff_subset.trans (cthickening_subset_thickening' ha (by linarith) _)
  · rintro x ⟨inside,missing⟩
    by_contra out
    exact missing ⟨inside,fun removed => out (erased (subset_closure removed))⟩

/-- Missing points of the two outer fillings are recovered by their
annuli unless they are in the physical erased region. -/
theorem annuli_fill_outside_erased {a b : ℝ} (hb : 0<b) (fit : b≤a)
    (cut : Bool → Set (Ambient d)) (outer inner : Bool → Set (Ambient d))
    (small : ∀ j, inner j ⊆ cthickening (b/2) (capImage F i j)) :
    ∀ j, outer j \ ((outer j \ interior (inner j)) ∪ trenchedBody F i b cut) ⊆
      (configuration F i a).E := by
  intro j x hx
  have hxI : x∈interior (inner j) := by
    by_contra miss
    exact hx.2 (Or.inl ⟨hx.1,miss⟩)
  have sub : capImage F i j ⊆ F.image := by
    rintro _ ⟨n,_,rfl⟩
    exact ⟨F.toImmersedRegion.boundary.inclusion n,rfl⟩
  exact (trenchedBody_regions F i hb fit cut).2.2
    ⟨cthickening_subset_of_subset _ sub (small j (interior_subset hxI)),fun h => hx.2 (Or.inr h)⟩

/-- Over the closure of B, every tube boundary point comes from the
unchanged outward parallel face of a cap. Its foot and all points of
the open band have a physical separation of at least the input thickness minus the offset depth. -/
theorem trenchedBody_boundary_of_away_band (ν : F.toImmersedRegion.UnitNormal) {s a b : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
    (hb : 0<b) (fit : b≤a) (small : a≤s/4) (cut : Bool → Set (Ambient d)) {x : Ambient d}
    (edge : x∈frontier (trenchedBody F i b cut)) (avoid : x∉thickening a (F.boundaryMap '' band i)) :
    ∃ (j : Bool) (p : Boundary d), p∈cap i j ∧ F.outerBoundaryMap ν hs tube (b/2) p=x ∧
      ∀ n∈band i, a-b/2≤dist (F.boundaryMap p) (F.boundaryMap n) := by
  have ha := hb.trans_le fit
  have original : x∈frontier (cthickening (b/2) F.image) := by
    rcases frontier_inter_subset _ _ edge with left|right
    · exact left.1
    · have h := right.2
      change x ∈ frontier (trenchCuts F i b cut)ᶜ at h
      rw [frontier_compl] at h
      exact (avoid ((closure_trenchCuts_subset_erased F i ha (by linarith : 3*b/4<a) cut (frontier_subset_closure h)).2)).elim
  rw [F.frontier_cthickening_image_eq_outerBoundary ν hs tube (by positivity) (by linarith)] at original
  obtain ⟨p,rfl⟩ := original
  have step : dist (F.outerBoundaryMap ν hs tube (b/2) p) (F.boundaryMap p)=b/2 := by
    rw [F.outerBoundaryMap_apply,dist_eq_norm,add_sub_cancel_left,norm_smul,
      (F.outwardNormal ν hs tube).norm_one,Real.norm_of_nonneg (by positivity),mul_one]
  have margin (n) (hn : n∈band i) : a-b/2 ≤ dist (F.boundaryMap p) (F.boundaryMap n) := by
    by_contra! near
    apply avoid
    exact mem_thickening_iff.mpr ⟨_,⟨n,hn,rfl⟩,lt_of_le_of_lt (dist_triangle _ (F.boundaryMap p) _)
      (by rw [step]; linarith)⟩
  have isin : p∈cap i false ∪ cap i true := by
    by_contra outside
    have h := margin p outside
    rw [dist_self] at h
    linarith
  rcases isin with h|h
  · exact ⟨false,p,h,rfl,margin⟩
  · exact ⟨true,p,h,rfl,margin⟩

theorem trenchedBody_boundary_over_B (ν : F.toImmersedRegion.UnitNormal) {s a b : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
    (hb : 0<b) (fit : b≤a) (small : a≤s/4) (cut : Bool → Set (Ambient d)) {x : Ambient d}
    (edge : x∈frontier (trenchedBody F i b cut)) (inB : x∈closure (configuration F i a).B) :
    ∃ (j : Bool) (p : Boundary d), p∈cap i j ∧ F.outerBoundaryMap ν hs tube (b/2) p=x ∧
      ∀ n∈band i, a-b/2≤dist (F.boundaryMap p) (F.boundaryMap n) := by
  apply trenchedBody_boundary_of_away_band F i ν hs tube hb fit small cut edge
  exact closure_minimal (fun _ h => h.2) isOpen_thickening.isClosed_compl inB

end ExtendibilityPaper.SectionNine.StandardMerging

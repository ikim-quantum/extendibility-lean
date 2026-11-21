import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportWidth
import ExtendibilityPaper.Geometry.NormalTubeNearestPoint
import ExtendibilityPaper.Geometry.WorkingCollarTransportedSigned
import ExtendibilityPaper.Geometry.WorkingCollarDeepCut

/-! Source-depth monotonicity for an embedded material region inside an
immersed host. Distinct sheets elsewhere in the host have no effect. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- Only material boundary points can occur on the ambient frontier. -/
theorem frontier_map_subset (p : Point b R) :
    frontier (range p.f.map) ⊆ range p.f.boundaryMap := by
  let a := R/2
  have ha : 0<a := half_pos p.positive
  have haR : a<R := half_lt_self p.positive
  let O := (range (outer b a))ᶜ
  have hO : IsOpen O := (outer_isClosedEmbedding b a).isClosed_range.isOpen_compl
  have hc := (isCompact_range p.f.map.contMDiff.continuous).isClosed
  intro y hy
  obtain ⟨x,rfl⟩ := hc.closure_eq ▸ hy.1
  by_contra hn
  let z := original b a x
  have hAvoid : z∈O := by
    rintro ⟨v,hv⟩
    have h := (original_eq_outer_iff b a x v).mp hv.symm
    apply hn
    refine ⟨v.1,?_⟩
    change p.f.map (p.f.boundary.inclusion v.1)=_
    rw [p.boundary_eq,←h.1]
  obtain ⟨e,hz,he⟩ := p.exists_interior_openPartialHomeomorph a ha haR z (neg_lt_zero.mpr ha)
  let V := O ∩ e.source
  have hV := e.isOpen_image_of_subset_source (hO.inter e.open_source) inter_subset_right
  apply hy.2
  refine (interior_maximal (s:=range p.f.map) (t:=e '' V) ?_ hV) ⟨z,⟨hAvoid,hz⟩,?_⟩
  · rintro _ ⟨w,⟨hw,_⟩,rfl⟩
    obtain ⟨v,rfl⟩ := cover_surjective b a w
    cases v with
    | inl m => exact ⟨m,by rw [←he]; exact (p.completedMap_original _ _).symm⟩
    | inr n => exact (hw ⟨n,rfl⟩).elim
  · rw [←he]; exact p.completedMap_original a x

/-- A physical ball of radius k stays in the embedded material when its
center is outside the material's open inward collar of depth k. -/
theorem ball_subset_of_deep (p : Point b R) {a k : ℝ} (hk : 0<k) (hka : k≤a)
    (haR : a<R) (hi : Function.Injective (p.completedMap a)) {x : M}
    (hx : x∈deepOriginal p.collar k) : ball (p.f.map x) k ⊆ range p.f.map := by
  letI : CompactSpace N := b.compactSpace
  have hfar (n : N) : k ≤ dist (p.f.map x) (p.f.boundaryMap n) := by
    by_contra! hclose
    have hth : p.f.map x∈thickening k (range p.f.boundaryMap) :=
      mem_thickening_iff.mpr ⟨_,⟨n,rfl⟩,hclose⟩
    rw [←p.f.image_normalTube_eq_thickening p.normal k] at hth
    obtain ⟨⟨m,t⟩,⟨_,ht⟩,hmt⟩ := hth
    let s : Icc (-k) k := ⟨-t,neg_le_neg ht.2.le,neg_le.mp ht.1.le⟩
    let w := p.signedStrip a k k hka (m,s)
    have he : w=original b a x := hi (by
      rw [p.completedMap_original,p.completedMap_signedStrip hka hk.le (hka.trans_lt haR)]
      change p.f.map (b.inclusion m) - (-t) • p.normal.map m = p.f.map x
      rw [neg_smul,sub_neg_eq_add]
      change p.f.map (p.f.boundary.inclusion m)+t • p.normal.map m=_ at hmt
      rwa [p.boundary_eq] at hmt)
    have hzero : min (-t) 0=0 := congrArg (fun z : Completion b a => z.val.2) he
    have hn : 0≤ -t := by rw [min_eq_right_iff] at hzero; exact hzero
    apply (mem_deepOriginal_iff p.collar k x).mp hx m (-t) hn (neg_lt.mp ht.1)
    exact congrArg (fun z : Completion b a => z.val.1) he
  let B := ball (p.f.map x) k
  let S := range p.f.map
  have hclosed : IsClosed S := (isCompact_range p.f.map.contMDiff.continuous).isClosed
  have hsub : B ⊆ interior S ∪ Sᶜ := by
    intro y hy
    by_cases hs : y∈S
    · left
      by_contra hn
      obtain ⟨n,hn⟩ := frontier_map_subset p (show y∈frontier S from ⟨subset_closure hs,hn⟩)
      exact (not_lt_of_ge (hfar n)) (by simpa only [hn,dist_comm] using (mem_ball.mp hy))
    · exact Or.inr hs
  obtain h | h := isPreconnected_ball.subset_or_subset isOpen_interior hclosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hsub
  · exact h.trans interior_subset
  · exact (h (mem_ball_self hk) (mem_range_self x)).elim

variable {MH : Type*} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type*} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH] [CompactSpace MH] [T2Space MH]
variable {bH : SmoothBoundary d MH NH}

/-- The material k-core occupies the host k-core. A shorter host normal
segment reaching outside the original host would lift inside the material
ball as well, contradicting uniqueness of the lift on the retained sheet. -/
theorem occurrence_deep (p : Point b R) (q : Point bH R) {a k : ℝ} (hk : 0<k)
    (hka : k≤a) (haR : a<R) (hi : Function.Injective (p.completedMap a))
    (j : C(M,MH)) (hj : ∀ x, q.f.map (j x)=p.f.map x) :
    MapsTo j (deepOriginal p.collar k) (deepOriginal q.collar k) := by
  intro x hx
  rw [mem_deepOriginal_iff]
  intro n t ht htk he
  let ε := (k-t)/2
  have hε : 0<ε := half_pos (sub_pos.mpr htk)
  have het : ε+t<k := by dsimp [ε]; linarith
  have hεR : ε<R := by linarith
  let S := Icc (-ε) t
  let start : S := ⟨t,(neg_nonpos.mpr hε.le).trans ht,le_rfl⟩
  let stop : S := ⟨-ε,le_rfl,(neg_nonpos.mpr hε.le).trans ht⟩
  let track (s : S) := q.signedStrip ε ε t le_rfl (n,s)
  have htrack : Continuous track := (q.continuous_signedStrip le_rfl ht (htk.trans (hka.trans_lt haR))).comp
    (continuous_const.prodMk continuous_id)
  let line (s : S) := q.f.map (bH.inclusion n)-s.val • q.normal.map n
  have hline : Continuous line := continuous_const.sub (continuous_subtype_val.smul continuous_const)
  have hmap (s : S) : q.completedMap ε (track s)=line s :=
    q.completedMap_signedStrip le_rfl ht (htk.trans (hka.trans_lt haR)) (n,s)
  have hstart : track start=original bH ε (j x) :=
    (q.signedStrip_of_nonneg ε ε t le_rfl (n,start) ht).trans (congrArg (original bH ε) he)
  have hbase : line start=p.f.map x := by
    rw [←hmap,hstart,q.completedMap_original,hj]
  have hball := ball_subset_of_deep p hk hka haR hi hx
  have him (s : S) : line s∈range p.f.map := by
    apply hball
    rw [mem_ball,←hbase,dist_eq_norm]
    change ‖(q.f.map (bH.inclusion n) - s.val • q.normal.map n) -
      (q.f.map (bH.inclusion n) - t • q.normal.map n)‖ < k
    rw [show (q.f.map (bH.inclusion n) - s.val • q.normal.map n) -
      (q.f.map (bH.inclusion n) - t • q.normal.map n) = (t-s.val) • q.normal.map n by rw [sub_smul]; abel,
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr s.property.2),q.normal.norm_one,mul_one]
    linarith [s.property.1]
  letI : Nonempty M := ⟨x⟩
  let source (s : S) := Function.invFun p.f.map (line s)
  have hsource (s : S) : p.f.map (source s)=line s := Function.invFun_eq (him s)
  have hp : Function.Injective p.f.map := by
    intro y z hh
    exact original_injective b a (hi (by simpa only [p.completedMap_original] using hh))
  have hcs : Continuous source := (p.f.map.contMDiff.continuous.isClosedEmbedding hp).isEmbedding.continuous_iff.mpr
    (hline.congr (fun s => (hsource s).symm))
  let alt (s : S) := original bH ε (j (source s))
  have hca : Continuous alt := (continuous_original bH ε).comp (j.continuous.comp hcs)
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hall : track=alt := (T2Space.isSeparatedMap (q.completedMap ε)).eq_of_comp_eq
    (q.completedMap_isLocallyInjective ε hε.le hεR) htrack hca (by
      funext s
      exact (hmap s).trans ((hsource s).symm.trans ((hj _).symm.trans (q.completedMap_original _ _).symm)))
    start (hstart.trans (congrArg (fun m => original bH ε (j m)) (hp ((hsource start).trans hbase)).symm))
  have hz := congrArg (fun y : Completion bH ε => y.val.2) (congrFun hall stop)
  change min (-ε) 0=0 at hz
  rw [min_eq_left (neg_nonpos.mpr hε.le)] at hz
  linarith

end ExtendibilityPaper.SectionNine.MovingAnnuli

import ExtendibilityPaper.SectionNine.MergingManuscriptExteriorErode
import ExtendibilityPaper.Geometry.SmoothDiskOpenNeighborhood

/-! The exterior core for the complementary region. For a smooth disk `F`
tame at `s`, the outer parallel hypersurface `outerLevel F c` at distance
`c` has reach `s-c` and lies at distance at least `c` from the boundary
sphere of `F`. It therefore plays, on the outside, the role of the inward
core in the trench theorem: for a compact `G` of positive reach on the
boundary sphere, the bodies
`{x | infDist x (outerLevel F c) ≤ h ∧ m ≤ infDist x G}` form a reach
path for `c-m ≤ h ≤ c+h₁`. Their eroded holes inside the window
`cthickening c F.image` form a reach path as well, and the first one is
exactly the outer parallel disk `cthickening (m-w₀) F.image`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout

/-- On a segment the distance to a set takes every intermediate value. -/
theorem exists_infDist_eq_between {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {z y : E} {c : ℝ} (hz : infDist z S ≤ c) (hy : c ≤ infDist y S) :
    ∃ k, infDist k S=c ∧ dist z k ≤ dist z y := by
  have cont : Continuous fun t : ℝ => infDist (z+t • (y-z)) S :=
    (continuous_infDist_pt S).comp (continuous_const.add (continuous_id.smul continuous_const))
  have mem : c∈Icc (infDist (z+(0:ℝ) • (y-z)) S) (infDist (z+(1:ℝ) • (y-z)) S) := by
    rw [zero_smul,add_zero,one_smul,add_sub_cancel]
    exact ⟨hz,hy⟩
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one cont.continuousOn mem
  refine ⟨_,e,?_⟩
  rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg ht.1,
    dist_comm,dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The outer parallel hypersurface at distance `c`. -/
def outerLevel (c : ℝ) : Set (Ambient d) := frontier (cthickening c F.image)

theorem isCompact_outerLevel (c : ℝ) : IsCompact (outerLevel F c) :=
  (F.isCompact_image.cthickening).of_isClosed_subset isClosed_frontier
    isClosed_cthickening.frontier_subset

variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

include tube in
theorem mem_outerLevel_iff {c : ℝ} (hc : 0 < c) (hcs : c < s) (neF : F.image.Nonempty)
    {k : Ambient d} : k∈outerLevel F c ↔ infDist k F.image=c := by
  rw [outerLevel,isClosed_cthickening.frontier_eq,F.interior_cthickening_image ν tube hc hcs,
    mem_diff,mem_thickening_iff_infDist_lt neF,not_lt]
  constructor
  · rintro ⟨le,ge⟩
    exact le_antisymm (ENNReal.toReal_le_of_le_ofReal hc.le (mem_cthickening_iff.mp le)) ge
  · intro e
    obtain ⟨p,hp,ep⟩ := F.isCompact_image.exists_infDist_eq_dist neF k
    exact ⟨mem_cthickening_of_dist_le k p c _ hp (by rw [←ep,e]),e.ge⟩

include tube in
theorem outerLevel_separated {c : ℝ} (hc : 0 < c) (hcs : c < s) {k g : Ambient d}
    (hk : k∈outerLevel F c) (hg : g∈F.image) : c ≤ dist k g := by
  rw [←(mem_outerLevel_iff F ν tube hc hcs ⟨g,hg⟩).mp hk]
  exact infDist_le_dist_of_mem hg

include hs tube in
theorem outerLevel_hasReach (curv : F.toImmersedRegion.CurvatureBound ν s) {c : ℝ}
    (hc : 0 ≤ c) (hcs : c ≤ s/4) : HasReach (outerLevel F c) (s-c) := by
  have habs : |c| ≤ s/4 := by
    rw [abs_of_nonneg hc]
    exact hcs
  have tame := F.smoothOuterDisk_isTameBoundary ν hs tube c habs curv
  have reach := (F.smoothOuterDisk ν hs tube c habs curv).frontier_hasReach tame
  rw [F.smoothOuterDisk_image ν hs tube c habs curv hc,abs_of_nonneg hc] at reach
  exact reach

include hs tube in
theorem normalRay_level (q : Boundary d) {t : ℝ} (ht0 : 0 ≤ t) (hts : t < s) :
    infDist (F.normalRay (F.outwardNormal ν hs tube) q t) F.image=t := by
  rw [F.infDist_image_normalRay ν hs tube q t (by rw [abs_of_nonneg ht0]; exact hts),
    max_eq_right ht0]

include hs tube in
theorem dist_normalRay (q : Boundary d) (t t' : ℝ) :
    dist (F.normalRay (F.outwardNormal ν hs tube) q t)
      (F.normalRay (F.outwardNormal ν hs tube) q t')=|t-t'| := by
  change dist (F.boundaryMap q+t • (F.outwardNormal ν hs tube).map q)
    (F.boundaryMap q+t' • (F.outwardNormal ν hs tube).map q)=_
  rw [dist_add_left,dist_eq_norm,←sub_smul,norm_smul,(F.outwardNormal ν hs tube).norm_one q,
    mul_one,Real.norm_eq_abs]

include hs tube in
/-- A point outside the disk and within `s` of it lies on the outward
normal ray of a boundary point, at height equal to its distance. -/
theorem exists_outer_ray {y : Ambient d} (out : y∉F.image) (near : infDist y F.image < s)
    (neF : F.image.Nonempty) :
    ∃ q : Boundary d, F.normalRay (F.outwardNormal ν hs tube) q (infDist y F.image)=y := by
  obtain ⟨p,hp,e⟩ := F.isCompact_image.exists_infDist_eq_dist neF y
  have pos : 0 < infDist y F.image := by
    rw [e]
    exact dist_pos.mpr fun eq => out (eq ▸ hp)
  have front := nearest_mem_frontier_of_notMem F.isClosed_image out hp e.symm
  rw [←F.boundaryMap_range_eq_frontier] at front
  have hz : y∈thickening s (range F.boundaryMap) :=
    mem_thickening_iff.mpr ⟨p,front,by rw [←e]; exact near⟩
  let E := F.outwardTubeProductHomeomorph ν hs tube
  let q := E.symm ⟨y,hz⟩
  have he : F.normalRay (F.outwardNormal ν hs tube) q.1 q.2.val=y :=
    congrArg Subtype.val (E.apply_symm_apply ⟨y,hz⟩)
  have ht : |q.2.val| < s := abs_lt.mpr q.2.property
  have height := F.infDist_image_normalRay ν hs tube q.1 q.2.val ht
  rw [he] at height
  have τpos : 0 < q.2.val := by
    by_contra neg
    rw [not_lt] at neg
    rw [max_eq_left neg] at height
    linarith
  rw [max_eq_right τpos.le] at height
  exact ⟨q.1,by rw [height]; exact he⟩

include hs tube in
/-- The point at height `t` on the same ray. -/
theorem exists_level_point {y : Ambient d} (out : y∉F.image) (near : infDist y F.image < s)
    (neF : F.image.Nonempty) {t : ℝ} (ht : 0 < t) (hts : t < s) :
    ∃ x, x∉F.image ∧ infDist x F.image=t ∧ dist y x=|infDist y F.image-t| := by
  obtain ⟨q,e⟩ := exists_outer_ray F ν hs tube out near neF
  have lev := normalRay_level F ν hs tube q ht.le hts
  have far := dist_normalRay F ν hs tube q (infDist y F.image) t
  rw [e] at far
  refine ⟨F.normalRay (F.outwardNormal ν hs tube) q t,fun mem => ?_,lev,far⟩
  rw [infDist_zero_of_mem mem] at lev
  linarith

include hs tube in
/-- Outside the disk and below the level, the level is reached along the
normal ray. -/
theorem infDist_outerLevel_le {c : ℝ} (hc : 0 < c) (hcs : c < s) {x : Ambient d}
    (out : x∉F.image) (le : infDist x F.image ≤ c) :
    infDist x (outerLevel F c) ≤ c-infDist x F.image := by
  have neF : F.image.Nonempty := ⟨_,F.boundary_subset_image ⟨boundaryBasepoint d,rfl⟩⟩
  obtain ⟨k,-,lev,far⟩ := exists_level_point F ν hs tube out (lt_of_le_of_lt le hcs) neF hc hcs
  rw [abs_of_nonpos (by linarith)] at far
  exact (infDist_le_dist_of_mem ((mem_outerLevel_iff F ν tube hc hcs neF).mpr lev)).trans
    (by linarith)

include hs tube in
/-- Boundary points are at distance at most `c` from the level. -/
theorem infDist_outerLevel_boundary {c : ℝ} (hc : 0 < c) (hcs : c < s) {b : Ambient d}
    (hb : b∈range F.boundaryMap) : infDist b (outerLevel F c) ≤ c := by
  obtain ⟨q,rfl⟩ := hb
  have neF : F.image.Nonempty := ⟨_,F.boundary_subset_image ⟨q,rfl⟩⟩
  have lev := normalRay_level F ν hs tube q hc.le hcs
  have far := dist_normalRay F ν hs tube q 0 c
  change dist (F.boundaryMap q+(0:ℝ) • (F.outwardNormal ν hs tube).map q) _=_ at far
  rw [zero_smul,add_zero,zero_sub,abs_neg,abs_of_pos hc] at far
  exact (infDist_le_dist_of_mem ((mem_outerLevel_iff F ν tube hc hcs neF).mpr lev)).trans far.le

include tube in
/-- Room for erosion in the window `cthickening c F.image`. -/
theorem outer_room {c w₀ : ℝ} (hc : 0 < c) (hcs : c < s) (neF : F.image.Nonempty)
    {X : Set (Ambient d)} (sub : {x : Ambient d | infDist x (outerLevel F c) ≤ w₀} ⊆ X) :
    ∀ z∈cthickening c F.image, 0 < infDist z X → closedBall z w₀ ⊆ cthickening c F.image := by
  intro z hz pos y hy
  by_contra out
  have low : infDist z F.image ≤ c :=
    ENNReal.toReal_le_of_le_ofReal hc.le (mem_cthickening_iff.mp hz)
  have high : c ≤ infDist y F.image := by
    by_contra lt
    rw [not_le] at lt
    obtain ⟨p,hp,ep⟩ := F.isCompact_image.exists_infDist_eq_dist neF y
    exact out (mem_cthickening_of_dist_le y p c _ hp (by rw [←ep]; exact lt.le))
  obtain ⟨k,lev,near⟩ := exists_infDist_eq_between low high
  have hk := (mem_outerLevel_iff F ν tube hc hcs neF).mpr lev
  have inX : z∈X := sub ((infDist_le_dist_of_mem hk).trans
    (near.trans (by rw [dist_comm]; exact mem_closedBall.mp hy)))
  rw [infDist_zero_of_mem inX] at pos
  exact lt_irrefl _ pos

variable {F ν} {G : Set (Ambient d)} {R m c h₁ ε μ ρ : ℝ}

theorem TrenchData.pos_c (H : TrenchData F ν s G R m c h₁ ε μ ρ) : 0 < c := by
  linarith [H.hm,H.hmc]

theorem TrenchData.c_lt (H : TrenchData F ν s G R m c h₁ ε μ ρ) : c < s := by
  linarith [H.hs,H.hcs]

theorem TrenchData.image_nonempty (H : TrenchData F ν s G R m c h₁ ε μ ρ) : F.image.Nonempty :=
  H.nonempty.mono (H.sub.trans F.isClosed_image.frontier_subset)

theorem TrenchData.outerLevel_nonempty (H : TrenchData F ν s G R m c h₁ ε μ ρ) :
    (outerLevel F c).Nonempty := by
  obtain ⟨g,hg⟩ := H.nonempty
  have hb : g∈range F.boundaryMap := by
    rw [F.boundaryMap_range_eq_frontier]
    exact H.sub hg
  by_contra empty
  rw [not_nonempty_iff_eq_empty] at empty
  have le := infDist_outerLevel_boundary F ν H.hs H.tube H.pos_c H.c_lt hb
  obtain ⟨q,rfl⟩ := hb
  have lev := normalRay_level F ν H.hs H.tube q H.pos_c.le H.c_lt
  have mem := (mem_outerLevel_iff F ν H.tube H.pos_c H.c_lt H.image_nonempty).mpr lev
  rw [empty] at mem
  exact mem

theorem TrenchData.outer_separated (H : TrenchData F ν s G R m c h₁ ε μ ρ) :
    ∀ k∈outerLevel F c, ∀ g∈G, c ≤ dist k g := fun _ hk _ hg =>
  outerLevel_separated F ν H.tube H.pos_c H.c_lt hk (F.isClosed_image.frontier_subset (H.sub hg))

theorem TrenchData.outer_reach (H : TrenchData F ν s G R m c h₁ ε μ ρ) :
    HasReach (outerLevel F c) R := fun x hx =>
  outerLevel_hasReach F ν H.hs H.tube H.curv H.pos_c.le H.hcs x (thickening_mono H.hRs _ hx)

/-- The lens levels over the outer hypersurface are transverse. -/
theorem TrenchData.outer_transverse (H : TrenchData F ν s G R m c h₁ ε μ ρ) :
    ∀ h∈Icc (c-m) (c+h₁), TransversePair (outerLevel F c) G R h m ε μ := by
  intro h hh
  have hm := H.hm
  have hmc := H.hmc
  have hε := H.hε
  have hεm := H.hεm
  have hm' : m ≤ h := by linarith [hh.1]
  apply TransversePair.of_separated (isCompact_outerLevel F c) H.compact H.outerLevel_nonempty
    H.nonempty H.hR H.outer_reach H.reachG (by linarith) (hh.2.trans H.hhR) hm H.hmR hε
    (by linarith) hεm H.hμ H.hμ1 H.pos_c.le H.outer_separated
  rw [abs_of_nonneg (by linarith : 0 ≤ h-m)]
  have sq : (h-m+2*ε)^2 ≤ (c+h₁-m+2*ε)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [hh.2]) 2
  have prod : (h+ε)*(m+ε) ≤ (c+h₁+ε)*(m+ε) :=
    mul_le_mul_of_nonneg_right (by linarith [hh.2]) (by linarith)
  have := mul_le_mul_of_nonneg_left prod (by positivity : 0 ≤ 4*μ^2)
  linarith [H.bound]

/-- The shell of half-width `c-m` around the outer hypersurface lies in
every lens level. -/
theorem TrenchData.shell_subset (H : TrenchData F ν s G R m c h₁ ε μ ρ) {h : ℝ}
    (hh : c-m ≤ h) :
    {x : Ambient d | infDist x (outerLevel F c) ≤ c-m} ⊆
      {x : Ambient d | infDist x (outerLevel F c) ≤ h ∧ m ≤ infDist x G} := by
  intro x hx
  refine ⟨le_trans hx hh,(le_infDist H.nonempty).mpr fun g hg => ?_⟩
  obtain ⟨k,hk,e⟩ := (isCompact_outerLevel F c).exists_infDist_eq_dist H.outerLevel_nonempty x
  have tri := dist_triangle k x g
  have sep := H.outer_separated k hk g hg
  have near : dist x k ≤ c-m := by
    rw [←e]
    exact hx
  rw [dist_comm k x] at tri
  linarith

/-- Points outside the disk between the levels `m` and `c` lie in every
lens level. -/
theorem TrenchData.outside_mem (H : TrenchData F ν s G R m c h₁ ε μ ρ) {h : ℝ} (hh : c-m ≤ h)
    {x : Ambient d} (out : x∉F.image) (low : m ≤ infDist x F.image)
    (high : infDist x F.image ≤ c) :
    x∈{x : Ambient d | infDist x (outerLevel F c) ≤ h ∧ m ≤ infDist x G} :=
  H.shell_subset hh ((infDist_outerLevel_le F ν H.hs H.tube H.pos_c H.c_lt out high).trans
    (by linarith))

/-- **The anchor.** The eroded hole of the first lens level is the outer
parallel disk. -/
theorem TrenchData.outer_anchor (H : TrenchData F ν s G R m c h₁ ε μ ρ) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hwm : w₀ ≤ m) :
    eroded (cthickening c F.image)
      {x : Ambient d | infDist x (outerLevel F c) ≤ c-m ∧ m ≤ infDist x G} w₀=
      cthickening (m-w₀) F.image := by
  have hc := H.pos_c
  have hcs := H.c_lt
  have hm := H.hm
  have hmc := H.hmc
  have neF := H.image_nonempty
  have neX : {x : Ambient d | infDist x (outerLevel F c) ≤ c-m ∧ m ≤ infDist x G}.Nonempty := by
    obtain ⟨k,hk⟩ := H.outerLevel_nonempty
    exact ⟨k,H.shell_subset le_rfl (by
      change infDist k (outerLevel F c) ≤ c-m
      rw [infDist_zero_of_mem hk]
      linarith)⟩
  ext z
  constructor
  · rintro ⟨hz,far⟩
    by_contra notMem
    have big : m-w₀ < infDist z F.image := by
      by_contra le
      rw [not_lt] at le
      obtain ⟨p,hp,ep⟩ := F.isCompact_image.exists_infDist_eq_dist neF z
      exact notMem (mem_cthickening_of_dist_le z p _ _ hp (by rw [←ep]; exact le))
    have out : z∉F.image := fun mem => by
      rw [infDist_zero_of_mem mem] at big
      linarith
    have top : infDist z F.image ≤ c :=
      ENNReal.toReal_le_of_le_ofReal hc.le (mem_cthickening_iff.mp hz)
    have close : infDist z {x : Ambient d | infDist x (outerLevel F c) ≤ c-m ∧ m ≤ infDist x G} <
        w₀ := by
      by_cases level : m ≤ infDist z F.image
      · rw [infDist_zero_of_mem (H.outside_mem le_rfl out level top)]
        exact hw₀
      · rw [not_le] at level
        obtain ⟨x,outx,lev,dx⟩ := exists_level_point F ν H.hs H.tube out (lt_of_le_of_lt top hcs)
          neF hm (by linarith)
        rw [abs_of_nonpos (by linarith)] at dx
        exact lt_of_le_of_lt (infDist_le_dist_of_mem (H.outside_mem le_rfl outx lev.ge
          (by rw [lev]; linarith))) (by linarith)
    linarith
  · intro hz
    have small : infDist z F.image ≤ m-w₀ :=
      ENNReal.toReal_le_of_le_ofReal (by linarith) (mem_cthickening_iff.mp hz)
    refine ⟨cthickening_mono (by linarith) _ hz,(le_infDist neX).mpr ?_⟩
    rintro x ⟨hx,-⟩
    obtain ⟨k,hk,e⟩ := (isCompact_outerLevel F c).exists_infDist_eq_dist H.outerLevel_nonempty x
    have lev := (mem_outerLevel_iff F ν H.tube hc hcs neF).mp hk
    have l1 := infDist_le_infDist_add_dist (s:=F.image) (x:=k) (y:=x)
    have l2 := infDist_le_infDist_add_dist (s:=F.image) (x:=x) (y:=z)
    rw [dist_comm k x,←e] at l1
    rw [dist_comm x z] at l2
    linarith

/-- The lens path over the outer hypersurface. -/
theorem TrenchData.outer_path (H : TrenchData F ν s G R m c h₁ ε μ ρ) :
    ReachPath (fun t =>
      {x : Ambient d | infDist x (outerLevel F c) ≤ c-m+t*(c+h₁-(c-m)) ∧ m ≤ infDist x G}) ρ
      (4*(c+h₁-(c-m))/μ) := by
  have ne : {x : Ambient d | infDist x (outerLevel F c) ≤ c-m ∧ m ≤ infDist x G}.Nonempty := by
    obtain ⟨k,hk⟩ := H.outerLevel_nonempty
    exact ⟨k,H.shell_subset le_rfl (by
      change infDist k (outerLevel F c) ≤ c-m
      rw [infDist_zero_of_mem hk]
      linarith [H.hm,H.hmc])⟩
  exact lens_reachPath (h₀:=c-m) (h₁:=c+h₁) (by linarith [H.hm,H.h₁0]) H.outer_transverse ne
    H.hρ H.hρμ H.hρR H.hρε H.hρh H.hρm

/-- **The eroded lens path.** -/
theorem TrenchData.outer_eroded_path (H : TrenchData F ν s G R m c h₁ ε μ ρ) {w₀ : ℝ}
    (hw₀ : 0 < w₀) (hwρ : w₀ < ρ) (hwm : w₀ ≤ m) :
    ReachPath (fun t => eroded (cthickening c F.image)
      {x : Ambient d | infDist x (outerLevel F c) ≤ c-m+t*(c+h₁-(c-m)) ∧ m ≤ infDist x G} w₀)
      (w₀/2) (4*(c+h₁-(c-m))/μ) := by
  have hm := H.hm
  have hmc := H.hmc
  have gap : 0 ≤ c+h₁-(c-m) := by linarith [H.h₁0]
  apply ReachPath.erode H.outer_path ?_ F.isCompact_image.cthickening hw₀ hwρ
  · intro t ht
    apply outer_room F ν H.tube H.pos_c H.c_lt H.image_nonempty
    intro x hx
    exact H.shell_subset (by nlinarith [ht.1])
      (show infDist x (outerLevel F c) ≤ c-m from
        (show infDist x (outerLevel F c) ≤ w₀ from hx).trans (by linarith))
  · obtain ⟨g,hg⟩ := H.nonempty
    refine ⟨g,self_subset_cthickening _ (F.isClosed_image.frontier_subset (H.sub hg)),?_⟩
    have neB := H.outer_path.nonempty 1 ⟨zero_le_one,le_rfl⟩
    refine (le_infDist neB).mpr ?_
    rintro x ⟨-,hx⟩
    rw [dist_comm]
    exact hwm.trans (hx.trans (infDist_le_dist_of_mem hg))
  · rintro t - t' - le x ⟨hx,hG⟩
    exact ⟨hx.trans (by nlinarith),hG⟩

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.outerLevel_hasReach,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.TrenchData.outer_anchor,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.TrenchData.outer_eroded_path] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"

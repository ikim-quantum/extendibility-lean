import ExtendibilityPaper.SectionNine.MergingPhysicalOverlap
import ExtendibilityPaper.SectionNine.MergingWholeTrenchCollar
import ExtendibilityPaper.SectionNine.MergingMaterialCollarAnnulus

/-! Normal translations on the actual tube and its two rounded attachment windows. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall MaterialCollar

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s b c : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "Wn" => faceWindow F i ν hs tube
local notation "level" => fun j => reentrantTrench F outN outTube (F.boundaryMap '' rim i j) b c
local notation "model" => ⋃ j, {z | level j z ≤ 0} ∩ Wn j b

omit [NeZero d] in
private theorem restrict_normal_offset {D : Set (Ambient d)} {g : Ambient d → ℝ} {ε : ℝ}
    (inj : InjOn (fun v : Ambient d × ℝ => v.1 + v.2 • SmoothLevel.normal g v.1) (D ×ˢ Ioo (-ε) ε))
    {x y : Ambient d} (hx : x∈D) (hy : y∈D) {t u : ℝ} (ht : t∈Ico 0 ε) (hu : u∈Ico 0 ε)
    (eq : x - t • SmoothLevel.normal g x = y - u • SmoothLevel.normal g y) : x=y ∧ t=u := by
  have h : (x,-t)=(y,-u) := inj (show (x,-t)∈D ×ˢ Ioo (-ε) ε from ⟨hx,by constructor <;> linarith [ht.1,ht.2]⟩)
    (show (y,-u)∈D ×ˢ Ioo (-ε) ε from ⟨hy,by constructor <;> linarith [hu.1,hu.2]⟩)
    (by simpa [sub_eq_add_neg] using eq)
  exact ⟨congrArg Prod.fst h,neg_injective (congrArg Prod.snd h)⟩

theorem tube_normal_collar (H : TubeData F i ν s b c) :
    let T := roundedTubeBody F i ν hs tube b c
    (∀ x∈frontier T, ∃ n, IsOutwardNormal T x n) ∧ CollarInj T univ (c*b/400) := by
  intro T
  obtain ⟨G,sg,hG⟩ := exists_smooth_wholeTrench F i ν hs tube H
  have normal {x} (hx : x∈frontier T) : IsOutwardNormal T x (SmoothLevel.normal G x) := by
    obtain ⟨hz,hgrad⟩ := wholeTrench_defining_gradient F i ν hs tube H hG hx
    apply isOutwardNormal_of_level (sg.differentiable (by simp) x) (lt_of_lt_of_le (by norm_num) hgrad) hz
    have inTube := (show x∈thickening s (range F.boundaryMap) ∧ _ from frontier_roundedTubeBody F i ν hs tube H ▸ hx).1
    filter_upwards [wholeTrench_germ F i ν hs tube hG hx,isOpen_thickening.mem_nhds inTube] with z eq hz
    rw [eq]
    exact mem_roundedTubeBody_iff_of_tube F i ν hs tube H hz
  refine ⟨fun _ hx => ⟨_,normal hx⟩,?_⟩
  intro x y n n' t u _ _ hn hn' ht hu eq
  rw [hn.unique (normal hn.mem_frontier),hn'.unique (normal hn'.mem_frontier)] at eq
  exact restrict_normal_offset (roundedTubeBody_collar_injective F i ν hs tube H hG) hn.mem_frontier hn'.mem_frontier ht hu eq

private theorem window_far (H : TubeData F i ν s b c) {x y : Ambient d}
    (hx : x∈Wn false b) (hy : y∈Wn true b) : s-2*b < dist x y := by
  obtain ⟨p,hp,hx'⟩ := mem_thickening_iff.mp (faceWindow_subset_thickening F i ν hs tube false H.hb hx)
  obtain ⟨q,hq,hy'⟩ := mem_thickening_iff.mp (faceWindow_subset_thickening F i ν hs tube true H.hb hy)
  have v := dist_triangle p x y
  rw [dist_comm p x] at v
  linarith [H.sep p hp q hq,dist_triangle p y q]

theorem window_germ (H : TubeData F i ν s b c) (j : Bool) {x : Ambient d} (hx : x∈Wn j b) :
    ∀ᶠ z in 𝓝 x, z∈model ↔ level j z ≤ 0 := by
  have inT := (faceWindow_foot F i ν hs tube j H.hb hx).1
  obtain ⟨ct,cw⟩ := continuousAt_seam F i ν hs tube H j inT
  have neigh : Wn j b ∈ 𝓝 x :=
    Filter.Eventually.and ((isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)).mem_nhds hx.1)
      ((ct.abs.eventually_lt continuousAt_const hx.2.1).and (cw.eventually_lt continuousAt_const hx.2.2))
  filter_upwards [neigh] with z hz
  constructor
  · intro h
    obtain ⟨k,hk,hzk⟩ := mem_iUnion.mp h
    have eq : k=j := by
      by_contra diff
      have far : s-2*b < dist z z := by
        cases k <;> cases j <;> first | contradiction | exact window_far F i ν hs tube H hz hzk | exact window_far F i ν hs tube H hzk hz
      rw [dist_self] at far
      linarith [H.hbs]
    exact eq ▸ hk
  · exact fun h => mem_iUnion.mpr ⟨j,h,hz⟩

theorem window_patch (H : TubeData F i ν s b c) (j : Bool) {x : Ambient d}
    (hx : x∈Wn j b) (fr : x∈frontier model) :
    x∈reentrantTrenchPatch F outN outTube (F.boundaryMap '' rim i j) b c := by
  have cont := continuousAt_reentrantTrench F i ν hs tube H j (faceWindow_foot F i ν hs tube j H.hb hx).1
  have germ := window_germ F i ν hs tube H j hx
  have zero : level j x=0 := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨z,hit,eq,pos⟩ := ((mem_closure_iff_frequently.mp fr.1).and_eventually
        (germ.and (continuousAt_const.eventually_lt cont h))).exists
      exact pos.not_ge (eq.mp hit)
    · by_contra! h
      apply fr.2
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [germ,cont.eventually_lt continuousAt_const h] with z eq neg using eq.mpr neg.le
  refine ⟨zero,?_⟩
  have wall := smoothMin_le_right (mul_pos H.hc0 H.hb) (-seamTop F outN outTube b x)
    (seamWall F outN outTube (F.boundaryMap '' rim i j) b x)
  change level j x ≤ _ at wall
  rw [zero,seamWall,le_div_iff₀ H.hb,trenchFunction] at wall
  have height := (abs_lt.mp hx.2.1).2
  unfold seamTop at height
  by_contra! far
  nlinarith [mul_lt_mul_of_pos_left height H.hb, mul_nonneg
    (sub_nonneg.mpr far) (show 0 ≤ infDist x (F.boundaryMap '' rim i j) + 3*b/4 by linarith [infDist_nonneg (x:=x) (s:=F.boundaryMap '' rim i j),H.hb])]

theorem windows_normal_collar (H : TubeData F i ν s b c) (hc : c ≤ 1/64) :
    (∀ x∈frontier model ∩ (⋃ j,Wn j b), ∃ n, IsOutwardNormal model x n) ∧
      CollarInj model (⋃ j,Wn j b) (c*b/400) := by
  have curv := F.outwardNormal_curvatureBound ν hs tube H.curv
  have normal j {x} (hx : x∈Wn j b) (fr : x∈frontier model) :
      IsOutwardNormal model x (SmoothLevel.normal (level j) x) := by
    have patch := window_patch F i ν hs tube H j hx fr
    have grad := reentrant_trench_gradient F outN outTube (isCompact_rimImage F i j)
      (physical_rim_nonempty F i H.dim j) (image_subset_range _ _) (H.reach j) curv H.hb H.hbs H.hc0 hc patch
    have pos : 0 < ‖fderiv ℝ (level j) x‖ := lt_of_lt_of_le (by norm_num) grad
    have diff : DifferentiableAt ℝ (level j) x := by
      by_contra h
      exact (norm_pos_iff.mp pos) (fderiv_zero_of_not_differentiableAt h)
    exact isOutwardNormal_of_level diff pos patch.1 (window_germ F i ν hs tube H j hx)
  constructor
  · rintro x ⟨fr,inW⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp inW
    exact ⟨_,normal j hj fr⟩
  · intro x y n n' t u hx hy hn hn' ht hu eq
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hy
    have same : j=k := by
      by_contra diff
      have near := dist_feet_lt hn.1 hn'.1 ht hu eq
      have far : s-2*b < dist x y := by
        cases j <;> cases k <;> first | contradiction | exact window_far F i ν hs tube H hj hk | exact dist_comm y x ▸ window_far F i ν hs tube H hk hj
      nlinarith [mul_le_mul_of_nonneg_right hc H.hb.le,H.hbs,H.hb]
    subst k
    rw [hn.unique (normal j hj hn.mem_frontier),hn'.unique (normal j hk hn'.mem_frontier)] at eq
    exact restrict_normal_offset (reentrant_trench_tube_injective F outN outTube (isCompact_rimImage F i j)
      (physical_rim_nonempty F i H.dim j) (image_subset_range _ _) (H.reach j) curv H.hb H.hbs H.hc0 hc)
      (window_patch F i ν hs tube H j hj hn.mem_frontier) (window_patch F i ν hs tube H j hk hn'.mem_frontier) ht hu eq


/-- An inward normal collar on the glued material. Injectivity compares material
points, even when distinct pieces have the same ambient image. -/
def HasMaterialCollar {T A K W R : Set (Ambient d)} {r : ℝ}
    (Q : Overlap T A K W R r) (ε : ℝ) : Prop :=
  ∃ M : Material Q.phys r ε, M.sheet=Q.sheet ∧
    InjOn (fun z : Q.Bridge × ℝ => M.col z.1 z.2) (M.bd ×ˢ Ico 0 ε)

theorem physical_overlap_collar (H : TubeData F i ν s b c) (hc : c ≤ 1/64)
    (O I : Bool → SmoothDiskEmbedding d) (outer : ∀ j, (O j).IsTameBoundary (b/64))
    (inner : ∀ j, (I j).IsTameBoundary (b/65536))
    (buf : ∀ j, thickening b (I j).image ⊆ (O j).image)
    (sep : ∀ x∈(O false).image,∀ y∈(O true).image,b < dist x y)
    (Q : Overlap (roundedTubeBody F i ν hs tube b c) (⋃ j,(O j).image \ interior (I j).image)
      (⋃ j,windowCore F i ν hs tube j b) (⋃ j,Wn j b) model (b/1024)) :
    HasMaterialCollar Q (min (b/65536) (c*b/400)) := by
  let ε := min (b/65536) (c*b/400)
  have e₁ : ε ≤ b/65536 := min_le_left _ _
  have e₂ : ε ≤ c*b/400 := min_le_right _ _
  have step : 2*ε ≤ b/1024 := by linarith [H.hb]
  obtain ⟨nt,ct⟩ := tube_normal_collar F i ν hs tube H
  obtain ⟨nr,cr⟩ := windows_normal_collar F i ν hs tube H hc
  have ns := shells_normal_exists outer inner H.hb buf sep
  have cs := shells_collarInj outer inner H.hb buf sep (show ε ≤ b/64 by linarith [H.hb]) e₁
    (show 2*ε ≤ b by linarith [H.hb])
  have same : (⋃ j,(O j).image \ interior (I j).image)=shells O I := by
    ext x
    simp only [mem_iUnion, shells, shell, mem_union]
    constructor
    · rintro ⟨j,hj⟩
      cases j
      · exact Or.inl hj
      · exact Or.inr hj
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
  rw [← same] at ns cs
  have mono {S U : Set (Ambient d)} (inj : CollarInj S U (c*b/400)) : CollarInj S U ε := by
    intro x y n n' t u hx hy hn hn' ht hu eq
    exact inj x y n n' t u hx hy hn hn' ⟨ht.1,ht.2.trans_le e₂⟩ ⟨hu.1,hu.2.trans_le e₂⟩ eq
  let M := Q.material (show ε ≤ b/1024 by linarith [H.hb]) nt ns nr (mono ct) cs (mono cr)
  refine ⟨M,rfl,?_⟩
  rintro ⟨p,t⟩ hp ⟨q,u⟩ hq heq
  obtain ⟨rfl,rfl⟩ := M.collar_injective Q.continuous_phys step hp.1 hq.1 hp.2 hq.2 heq
  rfl

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.physical_overlap_collar

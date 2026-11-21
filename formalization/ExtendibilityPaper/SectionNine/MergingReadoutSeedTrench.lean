import ExtendibilityPaper.SectionNine.MergingReadoutSeedLens
import ExtendibilityPaper.Geometry.SmoothDiskInnerNeighborhood
import ExtendibilityPaper.Geometry.SmoothDiskParallelTameness

/-! An anchored disk for trench bodies. Let `F` be a smooth disk tame at
`s` and `G` any compact subset of its boundary sphere with positive reach.
The closed `h₁`-neighborhood of `F.image` outside the open `m`-neighborhood
of `G`, for `0 ≤ h₁ < m`, is obtained from the inward core of `F` at depth
`c ≥ 2m` by a lens family: the core is at distance at least `c` from the
boundary sphere, so the separation criterion applies with no further
geometry. The family starts at the outer parallel disk of the core at
radius `c-m`, which the trench does not meet, and ends at the trench body.
Hence the regularized neighborhoods of the trench body are images of
smooth disks, tame at `w/128`. The set `G` is not assumed to be a band and
the body is not assumed to be a disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout

/-- A preconnected set meeting a closed set and its complement meets the
frontier. -/
theorem exists_mem_frontier_of_preconnected {X : Type*} [TopologicalSpace X] {A S : Set X}
    (hA : IsClosed A) (hS : IsPreconnected S) {k x : X} (hk : k∈S) (hkA : k∈A) (hx : x∈S)
    (hxA : x∉A) : ∃ b∈S, b∈frontier A := by
  by_contra none
  have cover : S ⊆ interior A ∪ Aᶜ := by
    intro b hb
    by_cases hbA : b∈A
    · exact Or.inl (by_contra fun hi => none ⟨b,hb,subset_closure hbA,hi⟩)
    · exact Or.inr hbA
  rcases hS.subset_or_subset isOpen_interior hA.isOpen_compl
    (disjoint_left.mpr fun b hb hb' => hb' (interior_subset hb)) cover with h|h
  · exact hxA (interior_subset (h hx))
  · exact h hk hkA

variable {d : ℕ} [NeZero d]

/-- Tameness of any disk parametrizing a regularized neighborhood of a
compact set of positive reach. -/
theorem tame_of_image_sublevel {S : Set (Ambient d)} (hS : IsCompact S) {R w σ : ℝ}
    (reach : HasReach S R) (hw : 0 < w) (hwR : w ≤ R/8) (hσ : 0 < σ) (hσw : σ ≤ w/64)
    (D : SmoothDiskEmbedding d) (image : D.image=smoothDistanceSublevel S w σ hσ) :
    D.IsTameBoundary (w/128) := by
  have edge := frontier_smoothDistanceSublevel hS R reach hw hwR σ hσ hσw
  have hreg := fun (x : Ambient d) (hx : smoothDistance S σ hσ x=w) =>
    smoothDistance_level_regular hS R reach hw hwR σ hσ hσw hx
  apply D.isTameBoundary_of_boundary_eq_level (contDiff_smoothDistance _ σ hσ)
    (fun x hx => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hreg x hx).1)
    (D.boundaryMap_range_eq_frontier.trans (by rw [image]; exact edge)) (by positivity)
  · intro x hx v
    have bound := (fderiv ℝ (SmoothLevel.normal (smoothDistance S σ hσ)) x).le_opNorm v
    have scaled := mul_le_mul_of_nonneg_right (hreg x hx).2.2 (norm_nonneg v)
    calc
      _ ≤ w/128*((32/w)*‖v‖) := mul_le_mul_of_nonneg_left (bound.trans scaled) (by positivity)
      _ = (1/4)*‖v‖ := by field_simp; ring
      _ ≤ ‖v‖ := by linarith [norm_nonneg v]
  · exact smoothDistanceLevel_normalMap_injOn hS R reach hw hwR σ hσ hσw

variable (F : SmoothDiskEmbedding d)

/-- The inward core at depth `c` is at distance at least `c` from the
boundary sphere. -/
theorem innerCore_separated {c : ℝ} {k g : Ambient d} (hk : k∈F.innerCore c)
    (hg : g∈frontier F.image) : c ≤ dist k g := by
  by_contra lt
  rw [not_le] at lt
  exact hk.2 (mem_thickening_iff.mpr ⟨g,hg,lt⟩)

theorem isCompact_innerCore (c : ℝ) : IsCompact (F.innerCore c) :=
  F.isCompact_image.diff isOpen_thickening

variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

include hs tube in
/-- Every point of the disk is within `c` of the inward core. -/
theorem exists_innerCore_near {c : ℝ} (hc : 0 < c) (hcs : c < s) {p : Ambient d}
    (hp : p∈F.image) : ∃ k∈F.innerCore c, dist p k ≤ c := by
  by_cases core : p∈F.innerCore c
  · exact ⟨p,core,by rw [dist_self]; exact hc.le⟩
  have near : p∈thickening c (frontier F.image) := by
    by_contra h
    exact core ⟨hp,h⟩
  rw [←F.boundaryMap_range_eq_frontier] at near
  have hz : p∈thickening s (range F.boundaryMap) := thickening_mono hcs.le _ near
  let e := F.outwardTubeProductHomeomorph ν hs tube
  let q := e.symm ⟨p,hz⟩
  have he : F.normalRay (F.outwardNormal ν hs tube) q.1 q.2.val=p :=
    congrArg Subtype.val (e.apply_symm_apply ⟨p,hz⟩)
  have ht : |q.2.val| < s := abs_lt.mpr q.2.property
  have ht0 : q.2.val ≤ 0 :=
    (F.outwardNormal_mem_image_iff ν hs tube q.1 ht).mp (by rw [he]; exact hp)
  have hd := F.toImmersedRegion.normalTube_infDist (F.outwardNormal ν hs tube)
    (F.outwardNormal_normalTube_injOn ν hs tube) q.1 q.2.val ht
  change infDist (F.normalRay (F.outwardNormal ν hs tube) q.1 q.2.val)
    (range F.boundaryMap)=|q.2.val| at hd
  rw [he] at hd
  have small : |q.2.val| < c := by
    rw [←hd]
    exact (mem_thickening_iff_infDist_lt
      (show (range F.boundaryMap).Nonempty from ⟨_,q.1,rfl⟩)).mp near
  refine ⟨F.normalRay (F.outwardNormal ν hs tube) q.1 (-c),
    (F.normalRay_mem_innerCore_iff ν hs tube hc q.1 (-c)
      (by rw [abs_neg,abs_of_pos hc]; exact hcs)).mpr le_rfl,?_⟩
  rw [←he]
  change dist (F.boundaryMap q.1+q.2.val • (F.outwardNormal ν hs tube).map q.1)
    (F.boundaryMap q.1+(-c) • (F.outwardNormal ν hs tube).map q.1) ≤ c
  rw [dist_add_left,dist_eq_norm,←sub_smul,norm_smul,(F.outwardNormal ν hs tube).norm_one q.1,
    mul_one,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [(abs_lt.mp small).1]

include hs tube in
/-- The closed neighborhoods of the disk are the closed neighborhoods of
its inward core, with the radius increased by the depth. -/
theorem innerCore_cthickening {c h : ℝ} (hc : 0 < c) (hcs : c < s) (hh : 0 ≤ h)
    (ne : F.image.Nonempty) :
    {x : Ambient d | infDist x (F.innerCore c) ≤ c+h}=cthickening h F.image := by
  have neK : (F.innerCore c).Nonempty := by
    obtain ⟨p,hp⟩ := ne
    obtain ⟨k,hk,-⟩ := exists_innerCore_near F ν hs tube hc hcs hp
    exact ⟨k,hk⟩
  ext x
  constructor
  · intro hx
    by_cases hxF : x∈F.image
    · exact self_subset_cthickening _ hxF
    obtain ⟨k,hk,e⟩ := (isCompact_innerCore F c).exists_infDist_eq_dist neK x
    obtain ⟨b,hb,hbf⟩ := exists_mem_frontier_of_preconnected F.isClosed_image
      (convex_segment k x).isPreconnected (left_mem_segment ℝ k x) hk.1
      (right_mem_segment ℝ k x) hxF
    have sum := dist_add_dist_of_mem_segment hb
    have far := innerCore_separated F hk hbf
    apply mem_cthickening_of_dist_le x b h F.image (F.isClosed_image.frontier_subset hbf)
    have total : dist k x ≤ c+h := by
      rw [dist_comm,←e]
      exact hx
    rw [dist_comm x b]
    linarith
  · intro hx
    obtain ⟨p,hp,e⟩ := F.isCompact_image.exists_infDist_eq_dist ne x
    have dp : dist x p ≤ h := by
      rw [←e]
      exact ENNReal.toReal_le_of_le_ofReal hh (mem_cthickening_iff.mp hx)
    obtain ⟨k,hk,dk⟩ := exists_innerCore_near F ν hs tube hc hcs hp
    exact (infDist_le_dist_of_mem hk).trans ((dist_triangle x p k).trans (by linarith))

include hs tube in
/-- **Trench bodies are disks.** -/
theorem trench_disk (curv : F.toImmersedRegion.CurvatureBound ν s) {G : Set (Ambient d)}
    (hG : IsCompact G) (neG : G.Nonempty) (sub : G ⊆ frontier F.image)
    {R m c h₁ ε μ ρ w σ : ℝ} (hR : 0 < R) (hRs : R ≤ s-c) (reachG : HasReach G R) (hm : 0 < m)
    (hmR : m ≤ R/4) (hmc : 2*m ≤ c) (hcs : c ≤ s/4) (hcm : c-m ≤ (s-c)/4) (h₁0 : 0 ≤ h₁)
    (hhR : c+h₁ ≤ R/2) (hε : 0 < ε) (hεm : ε ≤ m/2) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (bound : (c+h₁-m+2*ε)^2+4*μ^2*((c+h₁+ε)*(m+ε)) ≤ c^2) (hρ : 0 < ρ) (hρμ : ρ ≤ μ*m/16)
    (hρR : ρ ≤ R/4) (hρε : 4*ρ^2 ≤ m*ε) (hρh : 64*ρ^2 ≤ μ^2*m*(c-m)) (hρm : 16*ρ^2 ≤ μ^2*m^2)
    (hw : 0 < w) (hwρ : w ≤ ρ/8) (hσ : 0 < σ) (hσw : σ ≤ w/1024) :
    HasReach (cthickening h₁ F.image \ thickening m G) ρ ∧
      ∃ D : SmoothDiskEmbedding d,
        D.image=smoothDistanceSublevel (cthickening h₁ F.image \ thickening m G) w σ hσ ∧
        D.IsTameBoundary (w/128) := by
  have hc : 0 < c := by linarith
  have hcs' : c < s := by linarith
  have neF : F.image.Nonempty := neG.mono (sub.trans F.isClosed_image.frontier_subset)
  let Kdisk := F.smoothInnerDisk ν hs tube hc hcs curv
  have imageK : Kdisk.image=F.innerCore c := F.smoothInnerDisk_image ν hs tube hc hcs curv
  have tameK : Kdisk.IsTameBoundary (s-c) := F.smoothInnerDisk_isTameBoundary ν hs tube curv hc hcs
  have compK := isCompact_innerCore F c
  have neK : (F.innerCore c).Nonempty := by
    obtain ⟨p,hp⟩ := neF
    obtain ⟨k,hk,-⟩ := exists_innerCore_near F ν hs tube hc hcs' hp
    exact ⟨k,hk⟩
  have reachK : HasReach (F.innerCore c) R := by
    have full := Kdisk.image_hasReach tameK
    rw [imageK] at full
    exact fun x hx => full x (thickening_mono hRs _ hx)
  have sep : ∀ k∈F.innerCore c, ∀ g∈G, c ≤ dist k g :=
    fun k hk g hg => innerCore_separated F hk (sub hg)
  have T : ∀ h∈Icc (c-m) (c+h₁), TransversePair (F.innerCore c) G R h m ε μ := by
    intro h hh
    have hm' : m ≤ h := by linarith [hh.1]
    apply TransversePair.of_separated compK hG neK neG hR reachK reachG (by linarith)
      (hh.2.trans hhR) hm hmR hε (by linarith) hεm hμ hμ1 hc.le sep
    rw [abs_of_nonneg (by linarith : 0 ≤ h-m)]
    have sq : (h-m+2*ε)^2 ≤ (c+h₁-m+2*ε)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [hh.2]) 2
    have prod : (h+ε)*(m+ε) ≤ (c+h₁+ε)*(m+ε) :=
      mul_le_mul_of_nonneg_right (by linarith [hh.2]) (by linarith)
    have := mul_le_mul_of_nonneg_left prod (by positivity : 0 ≤ 4*μ^2)
    linarith
  have ne : {x : Ambient d | infDist x (F.innerCore c) ≤ c-m ∧ m ≤ infDist x G}.Nonempty := by
    obtain ⟨k,hk⟩ := neK
    refine ⟨k,?_,(le_infDist neG).mpr fun g hg => by linarith [sep k hk g hg]⟩
    rw [infDist_zero_of_mem hk]
    linarith
  have path := lens_reachPath (h₀:=c-m) (h₁:=c+h₁) (by linarith) T ne hρ hρμ hρR hρε hρh hρm
  have body : {x : Ambient d | infDist x (F.innerCore c) ≤ c+h₁ ∧ m ≤ infDist x G}=
      cthickening h₁ F.image \ thickening m G := by
    have id := innerCore_cthickening F ν hs tube hc hcs' h₁0 neF
    ext x
    have left : x∈cthickening h₁ F.image ↔ infDist x (F.innerCore c) ≤ c+h₁ := by
      rw [←id]
      rfl
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [left,mem_thickening_iff_infDist_lt neG,not_lt]
  obtain ⟨hRK,νK,curvK,tubeK⟩ := id tameK
  have habs : |c-m| ≤ (s-c)/4 := by
    rw [abs_of_nonneg (by linarith)]
    exact hcm
  let Kout := Kdisk.smoothOuterDisk νK hRK tubeK (c-m) habs curvK
  have tameOut : Kout.IsTameBoundary (s-c-|c-m|) :=
    Kdisk.smoothOuterDisk_isTameBoundary νK hRK tubeK (c-m) habs curvK
  have imageOut : Kout.image=cthickening (c-m) (F.innerCore c) := by
    rw [←imageK]
    exact Kdisk.smoothOuterDisk_image νK hRK tubeK (c-m) habs curvK (by linarith)
  have start : {x : Ambient d | infDist x (F.innerCore c) ≤ c-m ∧ m ≤ infDist x G}=
      Kout.image := by
    rw [imageOut]
    ext x
    constructor
    · rintro ⟨hx,-⟩
      obtain ⟨k,hk,e⟩ := compK.exists_infDist_eq_dist neK x
      exact mem_cthickening_of_dist_le x k _ _ hk (by rw [←e]; exact hx)
    · intro hx
      have near : infDist x (F.innerCore c) ≤ c-m :=
        ENNReal.toReal_le_of_le_ofReal (by linarith) (mem_cthickening_iff.mp hx)
      refine ⟨near,(le_infDist neG).mpr fun g hg => ?_⟩
      obtain ⟨k,hk,e⟩ := compK.exists_infDist_eq_dist neK x
      have tri := dist_triangle k x g
      rw [dist_comm k x,←e] at tri
      linarith [sep k hk g hg]
  have reachBody : HasReach (cthickening h₁ F.image \ thickening m G) ρ := by
    rw [←body]
    exact (T (c+h₁) ⟨by linarith,le_rfl⟩).hasReach hρ hρμ hρR hρε
      (hρh.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) hρm
  have compBody : IsCompact (cthickening h₁ F.image \ thickening m G) := by
    rw [←body]
    exact isCompact_lens compK neK _ _
  refine ⟨reachBody,?_⟩
  obtain ⟨D,image⟩ := path.exists_disk_at_width hρ Kout tameOut
    (by
      rw [zero_mul,add_zero]
      exact start)
    (path.reach 1 ⟨zero_le_one,le_rfl⟩) hw hwρ hσ hσw
  simp only [one_mul,add_sub_cancel] at image
  rw [body] at image
  exact ⟨D,image,tame_of_image_sublevel compBody reachBody hw hwρ hσ (by linarith) D image⟩

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.innerCore_cthickening
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.trench_disk

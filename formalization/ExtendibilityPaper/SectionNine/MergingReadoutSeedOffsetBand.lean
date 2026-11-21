import ExtendibilityPaper.SectionNine.MergingReadoutSeedOffset
import ExtendibilityPaper.SectionNine.MergingSmoothedCaps
import ExtendibilityPaper.Geometry.NormalTubeSeparatedUnion

/-! Covering and nonemptiness of the offset band from the physical data.
The tame sphere stays within `|⟪v,N⟫|+‖v‖²/(2r)` of the point `q+v`, for
every sphere point `q` with outward normal `N` and every `r` below the tube
radius: the two tangent balls of radius `r` at `q` lie on opposite sides
of the sphere, and a segment from `q+v` to the centre on the other side
crosses it. Hence a sphere point at distance `δ < ξ` from a subset `A` of
reach `R` is within `11(ξ-δ)/10` of a sphere point at distance at least
`ξ` from `A`: leave the nearest point of `A` along the ray through the
point and return to the sphere. For the two caps this gives that every
sphere point off the caps is within `11ξ/10` of the offset band, and that
the offset band is nonempty. With the reach of the caps from the rims,
`offset_readout_disk` then needs only the reach of the offset band. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem norm_add_le_radius {v N : Ambient d} (hN : ‖N‖=1) {r : ℝ} (hr : 0 < r) :
    ‖v+r • N‖ ≤ r+⟪v,N⟫_ℝ+‖v‖^2/(2*r) := by
  have expand : ‖v+r • N‖^2=‖v‖^2+2*r*⟪v,N⟫_ℝ+r^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,hN,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  have u_ge : -r^2 ≤ ‖v‖^2+2*r*⟪v,N⟫_ℝ := by nlinarith [sq_nonneg ‖v+r • N‖]
  have target : r+⟪v,N⟫_ℝ+‖v‖^2/(2*r)=r+(‖v‖^2+2*r*⟪v,N⟫_ℝ)/(2*r) := by
    field_simp
    ring
  rw [target]
  set u := ‖v‖^2+2*r*⟪v,N⟫_ℝ
  have half : -r/2 ≤ u/(2*r) := by
    rw [le_div_iff₀ (by positivity)]
    have : -r/2*(2*r)=-r^2 := by ring
    linarith
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
  have square : (r+u/(2*r))^2=r^2+u+(u/(2*r))^2 := by
    field_simp
    ring
  rw [expand,square]
  linarith [sq_nonneg (u/(2*r))]

variable (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- **The sphere stays near its tangent planes.** -/
theorem infDist_range_add_le (p : Boundary d) (v : Ambient d) {r : ℝ} (hr : 0 < r)
    (hrs : r < s) :
    infDist (F.boundaryMap p+v) (range F.boundaryMap) ≤
      |⟪v,(F.outwardNormal ν hs tube).map p⟫_ℝ|+‖v‖^2/(2*r) := by
  set N := (F.outwardNormal ν hs tube).map p
  have unit : ‖N‖=1 := (F.outwardNormal ν hs tube).norm_one p
  have radius (t : ℝ) (ht : |t| < s) :
      infDist (F.boundaryMap p+t • N) (range F.boundaryMap)=|t| :=
    F.toImmersedRegion.normalTube_infDist (F.outwardNormal ν hs tube)
      (F.outwardNormal_normalTube_injOn ν hs tube) p t ht
  have side (t : ℝ) (ht : |t| < s) : F.boundaryMap p+t • N∈F.image ↔ t ≤ 0 :=
    F.outwardNormal_mem_image_iff ν hs tube p ht
  have cross {x c : Ambient d} (hc : infDist c (range F.boundaryMap)=r)
      (opp : (x∈F.image ∧ c∉F.image) ∨ (c∈F.image ∧ x∉F.image)) :
      infDist x (range F.boundaryMap) ≤ dist x c-r := by
    obtain ⟨b,hb,hbf⟩ : ∃ b∈segment ℝ x c, b∈frontier F.image := by
      rcases opp with ⟨hx,hc'⟩|⟨hc',hx⟩
      · exact exists_mem_frontier_of_preconnected F.isClosed_image
          (convex_segment x c).isPreconnected (left_mem_segment ℝ x c) hx
          (right_mem_segment ℝ x c) hc'
      · exact exists_mem_frontier_of_preconnected F.isClosed_image
          (convex_segment x c).isPreconnected (right_mem_segment ℝ x c) hc'
          (left_mem_segment ℝ x c) hx
    rw [←F.boundaryMap_range_eq_frontier] at hbf
    have sum := dist_add_dist_of_mem_segment hb
    have far := infDist_le_dist_of_mem (x:=c) hbf
    rw [hc,dist_comm] at far
    linarith [infDist_le_dist_of_mem (x:=F.boundaryMap p+v) hbf,
      infDist_le_dist_of_mem (x:=x) hbf]
  have rs : |r| < s := by rwa [abs_of_pos hr]
  have rs' : |-r| < s := by rwa [abs_neg,abs_of_pos hr]
  by_cases mem : F.boundaryMap p+v∈F.image
  · have key := cross (x:=F.boundaryMap p+v) (c:=F.boundaryMap p+r • N)
      (by rw [radius r rs,abs_of_pos hr])
      (Or.inl ⟨mem,fun h => by linarith [(side r rs).mp h]⟩)
    have dist_eq : dist (F.boundaryMap p+v) (F.boundaryMap p+r • N)=‖v+r • (-N)‖ := by
      rw [dist_add_left,dist_eq_norm,smul_neg,sub_eq_add_neg]
    have bound := norm_add_le_radius (v:=v) (N:=-N) (by rwa [norm_neg]) hr
    rw [inner_neg_right] at bound
    linarith [neg_abs_le ⟪v,N⟫_ℝ]
  · have key := cross (x:=F.boundaryMap p+v) (c:=F.boundaryMap p+(-r) • N)
      (by rw [radius (-r) rs',abs_neg,abs_of_pos hr])
      (Or.inr ⟨(side (-r) rs').mpr (by linarith),mem⟩)
    have dist_eq : dist (F.boundaryMap p+v) (F.boundaryMap p+(-r) • N)=‖v+r • N‖ := by
      rw [dist_add_left,dist_eq_norm,neg_smul,sub_neg_eq_add]
    have bound := norm_add_le_radius (v:=v) (N:=N) unit hr
    linarith [le_abs_self ⟪v,N⟫_ℝ]

include ν hs tube in
/-- **Leaving a subset of the sphere along the sphere.** -/
theorem exists_far_point {A : Set (Ambient d)} (hA : IsCompact A) (neA : A.Nonempty)
    (subA : A ⊆ range F.boundaryMap) {R ξ : ℝ} (reachA : HasReach A R) (hξR : 21*ξ/20 < R)
    (hξs : 40*ξ ≤ s) {q : Ambient d} (hq : q∈range F.boundaryMap) (hqA : q∉A)
    (near : infDist q A < ξ) :
    ∃ b∈range F.boundaryMap, ξ ≤ infDist b A ∧ dist q b ≤ 11/10*(ξ-infDist q A) := by
  obtain ⟨p,rfl⟩ := hq
  obtain ⟨k,hk,ek⟩ := hA.exists_infDist_eq_dist neA (F.boundaryMap p)
  set δ := infDist (F.boundaryMap p) A
  have δpos : 0 < δ := by
    rw [ek]
    exact dist_pos.mpr fun eq => hqA (eq ▸ hk)
  let u : Ambient d := (1/δ) • (F.boundaryMap p-k)
  have normδ : ‖F.boundaryMap p-k‖=δ := by rw [←dist_eq_norm,←ek]
  have unit : ‖u‖=1 := by
    simp only [u,norm_smul,Real.norm_of_nonneg (one_div_nonneg.mpr δpos.le),normδ]
    exact one_div_mul_cancel δpos.ne'
  have back : k+δ • u=F.boundaryMap p := by
    simp only [u]
    rw [smul_smul,mul_one_div_cancel δpos.ne',one_smul]
    abel
  have ray := NearestPoint.infDist_unit_ray hA R reachA hk unit δpos (by linarith)
    (by rw [back])
  set σ := 21/20*(ξ-δ) with hσ
  have σpos : 0 < σ := mul_pos (by norm_num) (by linarith)
  have level : infDist (F.boundaryMap p+σ • u) A=δ+σ := by
    have := ray (δ+σ) ⟨by linarith,by rw [hσ]; linarith⟩
    rwa [add_smul,←add_assoc,back] at this
  have tangent := infDist_range_add_le F ν hs tube p (σ • u) (r:=s/2) (by positivity)
    (by linarith)
  have chord := chord_normal_le F (F.outwardNormal ν hs tube)
    (F.outwardNormal_normalTube_injOn ν hs tube) p (subA hk) (t:=s/2) (by positivity)
    (by linarith)
  set N := (F.outwardNormal ν hs tube).map p
  set I := ⟪F.boundaryMap p-k,N⟫_ℝ
  rw [normδ] at chord
  have hI : |I| ≤ δ^2/s := by
    rw [le_div_iff₀ hs]
    have : 2*(s/2)*|I| = |I| * s := by ring
    linarith
  have innerU : |⟪σ • u,N⟫_ℝ| ≤ σ*(δ/s) := by
    have eq : ⟪σ • u,N⟫_ℝ=σ*(1/δ)*I := by
      simp only [u]
      rw [real_inner_smul_left,real_inner_smul_left]
      ring
    rw [eq,abs_mul,abs_of_pos (by positivity : 0 < σ*(1/δ))]
    calc σ*(1/δ)*|I| ≤ σ*(1/δ)*(δ^2/s) := mul_le_mul_of_nonneg_left hI (by positivity)
      _ = σ*(δ/s) := by field_simp
  have normσ : ‖σ • u‖=σ := by rw [norm_smul,unit,mul_one,Real.norm_of_nonneg σpos.le]
  rw [normσ] at tangent
  have ratio : (δ+σ)/s ≤ 21/800 := by
    rw [div_le_iff₀ hs,hσ]
    linarith
  have combine : σ*(δ/s)+σ^2/(2*(s/2))=σ*((δ+σ)/s) := by
    field_simp
  have e_le : infDist (F.boundaryMap p+σ • u) (range F.boundaryMap) ≤ σ*(21/800) := by
    calc _ ≤ σ*(δ/s)+σ^2/(2*(s/2)) := by linarith
      _ = σ*((δ+σ)/s) := combine
      _ ≤ σ*(21/800) := mul_le_mul_of_nonneg_left ratio σpos.le
  obtain ⟨b,hb,eb⟩ := (isCompact_range F.boundaryMap.contMDiff.continuous).exists_infDist_eq_dist
    ⟨_,p,rfl⟩ (F.boundaryMap p+σ • u)
  rw [eb] at e_le
  refine ⟨b,hb,?_,?_⟩
  · have := infDist_le_infDist_add_dist (s:=A) (x:=F.boundaryMap p+σ • u) (y:=b)
    rw [level] at this
    rw [hσ] at this e_le
    linarith
  · have tri := dist_triangle (F.boundaryMap p) (F.boundaryMap p+σ • u) b
    rw [dist_self_add_right,normσ] at tri
    rw [hσ] at tri e_le
    linarith

variable (i : Fin d)

theorem mem_offsetBand_iff {ξ : ℝ} {x : Ambient d} :
    x∈offsetBand F i ξ ↔ x∈range F.boundaryMap ∧ ξ ≤ infDist x (capPair F i) := by
  change (_ ∧ _) ↔ _
  rw [mem_thickening_iff_infDist_lt (capPair_nonempty F i),not_lt]

theorem band_not_capPair {q : Ambient d} (hq : q∈F.boundaryMap '' band i) : q∉capPair F i := by
  obtain ⟨n,hn,rfl⟩ := hq
  rintro (⟨n',hn',e⟩|⟨n',hn',e⟩)
  · exact hn (Or.inl (F.boundaryMap_injective e ▸ hn'))
  · exact hn (Or.inr (F.boundaryMap_injective e ▸ hn'))

include ν hs tube in
/-- **Covering by the offset band.** -/
theorem offsetBand_cover {R ξ : ℝ} (reachA : HasReach (capPair F i) R) (hξ : 0 < ξ)
    (hξR : 21*ξ/20 < R) (hξs : 40*ξ ≤ s) {q : Ambient d} (hq : q∈range F.boundaryMap)
    (hqA : q∉capPair F i) : ∃ b∈offsetBand F i ξ, dist q b ≤ 11/10*ξ := by
  by_cases far : ξ ≤ infDist q (capPair F i)
  · exact ⟨q,(mem_offsetBand_iff F i).mpr ⟨hq,far⟩,by rw [dist_self]; positivity⟩
  rw [not_le] at far
  obtain ⟨b,hb,level,near⟩ := exists_far_point F ν hs tube (isCompact_capPair F i)
    (capPair_nonempty F i) (capPair_subset_range F i) reachA hξR hξs hq hqA far
  exact ⟨b,(mem_offsetBand_iff F i).mpr ⟨hb,level⟩,by
    linarith [infDist_nonneg (x:=q) (s:=capPair F i)]⟩

omit ν hs tube in
/-- The reach of the two caps from the reach of the rims. -/
theorem capPair_hasReach_half (ht : F.IsTameBoundary s)
    (rims : ∀ j, HasReach (F.boundaryMap '' rim i j) s)
    (sep : ∀ p∈capImage F i false, ∀ q∈capImage F i true, s ≤ dist p q) :
    HasReach (capPair F i) (s/2) := by
  have hs := ht.1
  have piece (j : Bool) : HasReach (capImage F i j) (s/2) := fun x hx =>
    cap_reach F i ht j (rims j) x (thickening_mono (by linarith) _ hx)
  exact HasReach.union_of_separated (piece false) (piece true)
    (fun p hp q hq => by linarith [sep p hp q hq])

omit ν hs tube in
/-- **The offset readout seed from the physical data and the reach of the
offset band.** Nonemptiness of the offset band, the covering of the band
and the reach of the caps are derived. -/
theorem offset_readout_disk_of_band_reach {a R m h w σ : ℝ} (P : Physical F i s a)
    (hR : 0 < R) (hRs : R ≤ s/2) (hm : 0 < m) (hmR : m ≤ R/8)
    (reachG : HasReach (offsetBand F i (m/5)) R) (hlow : 9*m/10 ≤ h) (hhigh : h ≤ 11*m/10)
    (hw : 0 < w) (hwm : w ≤ m/4096) (hσ : 0 < σ) (hσw : σ ≤ w/1024) :
    (offsetBand F i (m/5)).Nonempty ∧
      (∀ q∈F.boundaryMap '' band i, infDist q (offsetBand F i (m/5)) ≤ m/4) ∧
      HasReach ((F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)))
        (m/512) ∧
      (∃ D : SmoothDiskEmbedding d,
        D.image=smoothDistanceSublevel
          ((F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5))) w σ hσ ∧
        D.IsTameBoundary (w/128)) ∧
      readoutBody F i h m ⊆
        (F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)) ∧
      (F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)) ⊆
        readoutBody F i h (3*m/4) ∧
      ∀ a' : ℝ, m ≤ a' → a' ≤ h → (configuration F i a').B ∪ (configuration F i a').C ⊆
        (F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)) := by
  obtain ⟨hs,ν,curv,tube⟩ := id P.tame
  have reachA : HasReach (capPair F i) R := fun x hx =>
    capPair_hasReach_half F i P.tame P.rims P.sep x (thickening_mono hRs _ hx)
  have cover : ∀ q∈F.boundaryMap '' band i, infDist q (offsetBand F i (m/5)) ≤ m/4 := by
    intro q hq
    obtain ⟨b,hb,near⟩ := offsetBand_cover F ν hs tube i reachA (by positivity : 0 < m/5)
      (by linarith) (by linarith) (image_subset_range _ _ hq) (band_not_capPair F i hq)
    exact (infDist_le_dist_of_mem hb).trans (by linarith)
  have neG : (offsetBand F i (m/5)).Nonempty := by
    obtain ⟨q,hq⟩ := band_nonempty F i P.dim
    obtain ⟨b,hb,-⟩ := offsetBand_cover F ν hs tube i reachA (by positivity : 0 < m/5)
      (by linarith) (by linarith) (image_subset_range _ _ hq) (band_not_capPair F i hq)
    exact ⟨b,hb⟩
  exact ⟨neG,cover,offset_readout_disk F i ν hs tube curv reachA neG reachG cover hR hRs hm hmR
    hlow hhigh hw hwm hσ hσw⟩

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.infDist_range_add_le
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.exists_far_point
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.offset_readout_disk_of_band_reach

import ExtendibilityPaper.SectionNine.MergingManuscriptExteriorCore
import ExtendibilityPaper.SectionNine.MergingReadoutOffsetWide

/-! The complementary region of the exterior readout as a tame disk.

For a disk `F` tame at `s`, a compact `A` on its boundary sphere and a
compact `G` on the sphere away from `A`, the exterior body `outerBody` is
the union of the lens over the outer parallel hypersurface, which contains
every point outside `F` at distance between `m` and `c` from it, and the
lobes of height `h` over `A`, both outside the open `m`-neighbourhood of
`G`. It has positive reach; its hole `outerHole` inside the window
`cthickening c F.image`, eroded by `w₀`, is joined to the outer parallel
disk `cthickening (m-w₀) F.image` by two reach paths. Hence the
regularized neighbourhoods of the hole are images of smooth tame disks.
The disk lies in `F.image` together with the open `m`-neighbourhood of
`G`, misses the lobes, contains every point within `m-w₀` of `G`, and
inside `F` its complement lies within `h+w₀` of `A`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout

private theorem shell_arith {s h₁ ξ' m t I D : ℝ} (hs : 0 < s) (h₁0 : 0 ≤ h₁) (ht : |t| ≤ h₁)
    (hD0 : 0 ≤ D) (hD : D ≤ ξ') (chord : s*|I| ≤ D^2)
    (pyth : h₁^2+ξ'^2*(1+2*h₁/s) < m^2) : D^2+2*t*I+t^2 < m^2 := by
  have D2 : D^2 ≤ ξ'^2 := pow_le_pow_left₀ hD0 hD 2
  have J : |I| ≤ ξ'^2/s := by
    rw [le_div_iff₀ hs]
    linarith [mul_comm s |I|]
  have t2 : t^2 ≤ h₁^2 := by
    rw [←sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have a : t*I ≤ |t| * |I| := by
    rw [←abs_mul]
    exact le_abs_self _
  have b : |t| * |I| ≤ h₁*(ξ'^2/s) := mul_le_mul ht J (abs_nonneg I) h₁0
  have split : h₁^2+ξ'^2*(1+2*h₁/s)=h₁^2+ξ'^2+2*h₁*(ξ'^2/s) := by ring
  linarith

variable {d : ℕ} [NeZero d]

/-- The exterior body. -/
def outerBody (F : SmoothDiskEmbedding d) (G A : Set (Ambient d)) (c h₁ m h : ℝ) :
    Set (Ambient d) :=
  {x | infDist x (outerLevel F c) ≤ c+h₁ ∧ m ≤ infDist x G} ∪
    {x | infDist x A ≤ h ∧ m ≤ infDist x G}

/-- The complementary hole, eroded by `w₀`. -/
def outerHole (F : SmoothDiskEmbedding d) (G A : Set (Ambient d)) (c h₁ m h w₀ : ℝ) :
    Set (Ambient d) :=
  eroded (cthickening c F.image) (outerBody F G A c h₁ m h) w₀

theorem isCompact_outerHole (F : SmoothDiskEmbedding d) (G A : Set (Ambient d))
    (c h₁ m h w₀ : ℝ) : IsCompact (outerHole F G A c h₁ m h w₀) :=
  isCompact_eroded F.isCompact_image.cthickening w₀

/-- Points of a regularized neighbourhood of an eroded hole are close to
the hole. -/
theorem exists_hole_point {Ω X : Set (Ambient d)} (hΩ : IsCompact Ω) {w₀ w σ : ℝ}
    (ne : (eroded Ω X w₀).Nonempty) (hw : 0 ≤ w) (hσ : 0 < σ) {z : Ambient d}
    (hz : z∈smoothDistanceSublevel (eroded Ω X w₀) w σ hσ) :
    ∃ e∈eroded Ω X w₀, dist z e ≤ w+σ := by
  have mem := smoothDistanceSublevel_subset_cthickening (isCompact_eroded hΩ w₀) ne w σ hσ hz
  obtain ⟨e,he,eq⟩ := (isCompact_eroded hΩ w₀).exists_infDist_eq_dist ne z
  exact ⟨e,he,by
    rw [←eq]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) (mem_cthickening_iff.mp mem)⟩

/-- A regularized neighbourhood of an eroded hole at width below the
erosion does not meet the body. -/
theorem sublevel_eroded_disjoint {Ω X : Set (Ambient d)} (hΩ : IsCompact Ω) {w₀ w σ : ℝ}
    (ne : (eroded Ω X w₀).Nonempty) (hw : 0 ≤ w) (hσ : 0 < σ) (small : w+σ < w₀) :
    Disjoint (smoothDistanceSublevel (eroded Ω X w₀) w σ hσ) X := by
  rw [disjoint_left]
  intro z hz zX
  obtain ⟨e,⟨-,far⟩,near⟩ := exists_hole_point hΩ ne hw hσ hz
  have := infDist_le_dist_of_mem (x:=e) zX
  rw [dist_comm] at this
  linarith

variable {F : SmoothDiskEmbedding d} {ν : F.toImmersedRegion.UnitNormal} {s : ℝ}
  {G : Set (Ambient d)} {R m c h₁ ε μ ρ : ℝ}

/-- Near the boundary sphere, on either side, a point at distance `m` from
`G` lies over `A`. -/
theorem TrenchData.band_shell_near (H : TrenchData F ν s G R m c h₁ ε μ ρ) {A : Set (Ambient d)}
    {ξ' : ℝ} (hh₁ : h₁ < s)
    (cover : ∀ q∈range F.boundaryMap, q∉A → infDist q G ≤ ξ')
    (pyth : h₁^2+ξ'^2*(1+2*h₁/s) < m^2) {y : Ambient d}
    (depth : infDist y (range F.boundaryMap) ≤ h₁) (far : m ≤ infDist y G) :
    infDist y A ≤ h₁ := by
  have hs := H.hs
  have tube := H.tube
  have neS : (range F.boundaryMap).Nonempty := ⟨_,boundaryBasepoint d,rfl⟩
  have hz : y∈thickening s (range F.boundaryMap) :=
    (mem_thickening_iff_infDist_lt neS).mpr (lt_of_le_of_lt depth hh₁)
  let E := F.outwardTubeProductHomeomorph ν hs tube
  let q := E.symm ⟨y,hz⟩
  have he : F.normalRay (F.outwardNormal ν hs tube) q.1 q.2.val=y :=
    congrArg Subtype.val (E.apply_symm_apply ⟨y,hz⟩)
  have ht : |q.2.val| < s := abs_lt.mpr q.2.property
  have height := F.toImmersedRegion.normalTube_infDist (F.outwardNormal ν hs tube)
    (F.outwardNormal_normalTube_injOn ν hs tube) q.1 q.2.val ht
  change infDist (F.normalRay (F.outwardNormal ν hs tube) q.1 q.2.val) _=_ at height
  rw [he] at height
  have τle : |q.2.val| ≤ h₁ := by
    rw [←height]
    exact depth
  have base := F.toImmersedRegion.normalTube_dist (F.outwardNormal ν hs tube) q.1 q.2.val
  change dist (F.normalRay (F.outwardNormal ν hs tube) q.1 q.2.val) (F.boundaryMap q.1)=_ at base
  rw [he] at base
  by_cases inA : F.boundaryMap q.1∈A
  · exact (infDist_le_dist_of_mem inA).trans (by linarith)
  exfalso
  have near := cover _ ⟨q.1,rfl⟩ inA
  obtain ⟨g,hg,eg⟩ := H.compact.exists_infDist_eq_dist H.nonempty (F.boundaryMap q.1)
  have gRange : g∈range F.boundaryMap := by
    rw [F.boundaryMap_range_eq_frontier]
    exact H.sub hg
  have chord := chord_normal_le F (F.outwardNormal ν hs tube)
    (F.outwardNormal_normalTube_injOn ν hs tube) q.1 gRange (t:=s/2) (by positivity)
    (by linarith)
  set N := (F.outwardNormal ν hs tube).map q.1
  set I := ⟪F.boundaryMap q.1-g,N⟫_ℝ
  set D := ‖F.boundaryMap q.1-g‖
  have hD : D ≤ ξ' := by
    rw [eg,dist_eq_norm] at near
    exact near
  have D0 : 0 ≤ D := norm_nonneg _
  have expand : dist y g^2=D^2+2*q.2.val*I+q.2.val^2 := by
    rw [←he,dist_eq_norm]
    change ‖F.boundaryMap q.1+q.2.val • N-g‖^2=_
    rw [add_sub_right_comm,norm_add_sq_real,real_inner_smul_right,norm_smul,
      (F.outwardNormal ν hs tube).norm_one q.1,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  have lt : dist y g^2 < m^2 := by
    rw [expand]
    exact shell_arith hs H.h₁0 τle D0 hD (by linarith) pyth
  have dlt : dist y g < m := lt_of_pow_lt_pow_left₀ 2 H.hm.le lt
  linarith [infDist_le_dist_of_mem (x:=y) hg]

/-- Inside the disk, the distance to the outer hypersurface controls the
depth. -/
theorem TrenchData.depth_le (H : TrenchData F ν s G R m c h₁ ε μ ρ) {h : ℝ} {y : Ambient d}
    (hy : y∈F.image) (near : infDist y (outerLevel F c) ≤ c+h) :
    infDist y (range F.boundaryMap) ≤ h := by
  obtain ⟨k,hk,e⟩ := (isCompact_outerLevel F c).exists_infDist_eq_dist H.outerLevel_nonempty y
  have lev := (mem_outerLevel_iff F ν H.tube H.pos_c H.c_lt H.image_nonempty).mp hk
  have kout : k∉F.image := fun mem => by
    rw [infDist_zero_of_mem mem] at lev
    linarith [H.pos_c]
  obtain ⟨b,hb,hbf⟩ := exists_mem_frontier_of_preconnected F.isClosed_image
    (convex_segment y k).isPreconnected (left_mem_segment ℝ y k) hy (right_mem_segment ℝ y k) kout
  have sum := dist_add_dist_of_mem_segment hb
  have far := outerLevel_separated F ν H.tube H.pos_c H.c_lt hk
    (F.isClosed_image.frontier_subset hbf)
  rw [←F.boundaryMap_range_eq_frontier] at hbf
  have := infDist_le_dist_of_mem (x:=y) hbf
  rw [dist_comm k b] at far
  linarith

theorem TrenchData.outerBody_compact (H : TrenchData F ν s G R m c h₁ ε μ ρ)
    {A : Set (Ambient d)} (hA : IsCompact A) (neA : A.Nonempty) (h : ℝ) :
    IsCompact (outerBody F G A c h₁ m h) :=
  (isCompact_lens (isCompact_outerLevel F c) H.outerLevel_nonempty _ _).union
    (isCompact_lens hA neA _ _)

theorem TrenchData.level_mem_outerBody (H : TrenchData F ν s G R m c h₁ ε μ ρ)
    (A : Set (Ambient d)) (h : ℝ) {k : Ambient d} (hk : k∈outerLevel F c) :
    k∈outerBody F G A c h₁ m h :=
  Or.inl (H.shell_subset (by linarith [H.h₁0,H.hm]) (by
    change infDist k (outerLevel F c) ≤ c-m
    rw [infDist_zero_of_mem hk]
    linarith [H.hm,H.hmc]))

/-- **The path of lobed exterior bodies.** -/
theorem TrenchData.outer_union_path (H : TrenchData F ν s G R m c h₁ ε μ ρ)
    {A : Set (Ambient d)} (hA : IsCompact A) (neA : A.Nonempty)
    (subA : A ⊆ range F.boundaryMap) (reachA : HasReach A R) {ξ ξ' Δ h ρ₂ : ℝ} (hξ : 0 ≤ ξ)
    (sepA : ∀ a∈A, ∀ g∈G, ξ ≤ dist a g)
    (cover : ∀ q∈range F.boundaryMap, q∉A → infDist q G ≤ ξ')
    (pyth : h₁^2+ξ'^2*(1+2*h₁/s) < m^2) (h₁pos : 0 < h₁) (hh : h₁ ≤ h) (hhR : h ≤ R/2)
    (hhc : h ≤ c) (εh : ε ≤ h₁/2) (Δ₁ : m-h₁ ≤ Δ) (Δ₂ : h-m ≤ Δ)
    (boundA : (Δ+2*ε)^2+4*μ^2*((h+ε)*(m+ε)) ≤ ξ^2) (hρh₁ : 64*ρ^2 ≤ μ^2*m*h₁)
    (hρ₂ : 0 < ρ₂) (hρ₂ρ : 2*ρ₂ ≤ ρ) (hρ₂h : 2*ρ₂ ≤ h₁) :
    ReachPath (fun t => outerBody F G A c h₁ m (h₁+t*(h-h₁))) ρ₂ (4*(h-h₁)/μ) := by
  have hs := H.hs
  have neG := H.nonempty
  have hm := H.hm
  have hμ := H.hμ
  have hc := H.pos_c
  have hcs := H.c_lt
  have hh₁s : h₁ < s := by linarith [H.hhR,H.hRs,H.hR,H.hmc]
  have subImage : A ⊆ F.image := subA.trans F.boundary_subset_image
  have compZ := isCompact_lens (G:=G) (isCompact_outerLevel F c) H.outerLevel_nonempty (c+h₁) m
  have reachZ : HasReach {x : Ambient d | infDist x (outerLevel F c) ≤ c+h₁ ∧ m ≤ infDist x G}
      ρ :=
    (H.outer_transverse (c+h₁) ⟨by linarith,le_rfl⟩).hasReach H.hρ H.hρμ H.hρR H.hρε
      (H.hρh.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) H.hρm
  have Δ0 : 0 ≤ Δ := by linarith
  have T : ∀ h'∈Icc h₁ h, TransversePair A G R h' m ε μ := by
    intro h' hh'
    apply TransversePair.of_separated hA H.compact neA neG H.hR reachA H.reachG
      (by linarith [hh'.1]) (hh'.2.trans hhR) hm H.hmR H.hε (by linarith [hh'.1]) H.hεm hμ
      H.hμ1 hξ sepA
    have abs : |h'-m| ≤ Δ := abs_le.mpr ⟨by linarith [hh'.1],by linarith [hh'.2]⟩
    have sq : (|h'-m|+2*ε)^2 ≤ (Δ+2*ε)^2 :=
      pow_le_pow_left₀ (by linarith [abs_nonneg (h'-m),H.hε]) (by linarith) 2
    have prod : (h'+ε)*(m+ε) ≤ (h+ε)*(m+ε) :=
      mul_le_mul_of_nonneg_right (by linarith [hh'.2]) (by linarith [H.hε])
    have := mul_le_mul_of_nonneg_left prod (by positivity : 0 ≤ 4*μ^2)
    linarith
  have level (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : h₁+t*(h-h₁)∈Icc h₁ h :=
    ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
  have mixed (h' : ℝ) (hh' : h₁ ≤ h') (hh'h : h' ≤ h) :
      ∀ y₁∈{x : Ambient d | infDist x (outerLevel F c) ≤ c+h₁ ∧ m ≤ infDist x G},
        ∀ y₂∈{x : Ambient d | infDist x A ≤ h' ∧ m ≤ infDist x G}, dist y₁ y₂ < h₁ →
          y₁∈{x : Ambient d | infDist x A ≤ h' ∧ m ≤ infDist x G} ∨
            y₂∈{x : Ambient d | infDist x (outerLevel F c) ≤ c+h₁ ∧ m ≤ infDist x G} := by
    rintro y₁ ⟨k₁,g₁⟩ y₂ ⟨a₂,g₂⟩ close
    by_cases y₂Z : infDist y₂ (outerLevel F c) ≤ c+h₁
    · exact Or.inr ⟨y₂Z,g₂⟩
    rw [not_le] at y₂Z
    have in₂ : y₂∈F.image := by
      by_contra out
      have φle : infDist y₂ F.image ≤ h' := (infDist_le_infDist_of_subset subImage neA).trans a₂
      have := infDist_outerLevel_le F ν hs H.tube hc hcs out (by linarith)
      linarith [infDist_nonneg (x:=y₂) (s:=F.image)]
    have in₁ : y₁∈F.image := by
      by_contra out
      obtain ⟨b,hb,hbf⟩ := exists_mem_frontier_of_preconnected F.isClosed_image
        (convex_segment y₂ y₁).isPreconnected (left_mem_segment ℝ y₂ y₁) in₂
        (right_mem_segment ℝ y₂ y₁) out
      have sum := dist_add_dist_of_mem_segment hb
      rw [←F.boundaryMap_range_eq_frontier] at hbf
      have lb := infDist_outerLevel_boundary F ν hs H.tube hc hcs hbf
      have tri := infDist_le_infDist_add_dist (s:=outerLevel F c) (x:=y₂) (y:=b)
      rw [dist_comm y₂ y₁] at sum
      linarith [dist_nonneg (x:=b) (y:=y₁)]
    exact Or.inl ⟨(H.band_shell_near hh₁s cover pyth (H.depth_le in₁ k₁) g₁).trans hh',g₁⟩
  have mono {t t' : ℝ} (le : t ≤ t') :
      outerBody F G A c h₁ m (h₁+t*(h-h₁)) ⊆ outerBody F G A c h₁ m (h₁+t'*(h-h₁)) := by
    apply union_subset_union_right
    rintro x ⟨hx,hG⟩
    exact ⟨hx.trans (by nlinarith),hG⟩
  have neZ : {x : Ambient d | infDist x (outerLevel F c) ≤ c+h₁ ∧ m ≤ infDist x G}.Nonempty := by
    obtain ⟨k,hk⟩ := H.outerLevel_nonempty
    exact ⟨k,H.shell_subset (by linarith [H.h₁0]) (by
      change infDist k (outerLevel F c) ≤ c-m
      rw [infDist_zero_of_mem hk]
      linarith [H.hmc])⟩
  refine ⟨fun t _ => compZ.union (isCompact_lens hA neA _ _),
    fun t _ => neZ.mono subset_union_left,?_,by
      have : 0 ≤ h-h₁ := by linarith
      positivity,
    fun t _ t' _ le => Or.inl (mono le),?_⟩
  · intro t ht
    have lv := level t ht
    apply hasReach_union compZ (isCompact_lens hA neA _ _) H.hρ reachZ
      ((T _ lv).hasReach H.hρ H.hρμ H.hρR H.hρε
        (hρh₁.trans (mul_le_mul_of_nonneg_left lv.1 (by positivity))) H.hρm) hρ₂ρ hρ₂h
    exact mixed _ lv.1 lv.2
  · intro t ht t' ht' le
    refine ⟨(mono le).trans (self_subset_cthickening _),union_subset ?_ ?_⟩
    · exact subset_union_left.trans (self_subset_cthickening _)
    · exact (lens_close hh T ht ht' le).trans (cthickening_subset_of_subset _ subset_union_right)

/-- The lobes of the starting height lie in the lens. -/
theorem TrenchData.outerBody_start (H : TrenchData F ν s G R m c h₁ ε μ ρ)
    {A : Set (Ambient d)} (hA : IsCompact A) (neA : A.Nonempty)
    (subA : A ⊆ range F.boundaryMap) :
    outerBody F G A c h₁ m h₁=
      {x : Ambient d | infDist x (outerLevel F c) ≤ c+h₁ ∧ m ≤ infDist x G} := by
  apply union_eq_left.mpr
  rintro x ⟨hx,hG⟩
  obtain ⟨a,ha,e⟩ := hA.exists_infDist_eq_dist neA x
  have lb := infDist_outerLevel_boundary F ν H.hs H.tube H.pos_c H.c_lt (subA ha)
  have tri := infDist_le_infDist_add_dist (s:=outerLevel F c) (x:=x) (y:=a)
  rw [e] at hx
  exact ⟨by linarith,hG⟩

theorem TrenchData.outerHole_nonempty (H : TrenchData F ν s G R m c h₁ ε μ ρ)
    (A : Set (Ambient d)) (h : ℝ) {w₀ : ℝ} (hwm : w₀ ≤ m) :
    (outerHole F G A c h₁ m h w₀).Nonempty := by
  obtain ⟨g,hg⟩ := H.nonempty
  obtain ⟨k,hk⟩ := H.outerLevel_nonempty
  refine ⟨g,self_subset_cthickening _ (F.isClosed_image.frontier_subset (H.sub hg)),?_⟩
  refine (le_infDist ⟨k,H.level_mem_outerBody A h hk⟩).mpr ?_
  rintro x (⟨-,hx⟩|⟨-,hx⟩) <;>
  · rw [dist_comm]
    exact hwm.trans (hx.trans (infDist_le_dist_of_mem hg))

/-- **The complementary hole is a tame disk.** -/
theorem TrenchData.outer_hole_disk (H : TrenchData F ν s G R m c h₁ ε μ ρ)
    {A : Set (Ambient d)} (hA : IsCompact A) (neA : A.Nonempty)
    (subA : A ⊆ range F.boundaryMap) (reachA : HasReach A R) {ξ ξ' Δ h ρ₂ w₀ w σ : ℝ}
    (hξ : 0 ≤ ξ) (sepA : ∀ a∈A, ∀ g∈G, ξ ≤ dist a g)
    (cover : ∀ q∈range F.boundaryMap, q∉A → infDist q G ≤ ξ')
    (pyth : h₁^2+ξ'^2*(1+2*h₁/s) < m^2) (h₁pos : 0 < h₁) (hh : h₁ ≤ h) (hhR : h ≤ R/2)
    (hhc : h ≤ c) (εh : ε ≤ h₁/2) (Δ₁ : m-h₁ ≤ Δ) (Δ₂ : h-m ≤ Δ)
    (boundA : (Δ+2*ε)^2+4*μ^2*((h+ε)*(m+ε)) ≤ ξ^2) (hρh₁ : 64*ρ^2 ≤ μ^2*m*h₁)
    (hρ₂ : 0 < ρ₂) (hρ₂ρ : 2*ρ₂ ≤ ρ) (hρ₂h : 2*ρ₂ ≤ h₁) (hw₀ : 0 < w₀) (hw₀ρ : w₀ < ρ₂)
    (hw₀m : w₀ ≤ m) (hw : 0 < w) (hww : w ≤ w₀/16) (hσ : 0 < σ) (hσw : σ ≤ w/1024) :
    HasReach (outerHole F G A c h₁ m h w₀) (w₀/2) ∧
      SeedRoundifiable (outerHole F G A c h₁ m h w₀) ∧
      ∃ D : SmoothDiskEmbedding d,
        D.image=smoothDistanceSublevel (outerHole F G A c h₁ m h w₀) w σ hσ ∧
        D.IsTameBoundary (w/128) := by
  have hs := H.hs
  have hm := H.hm
  have hmc := H.hmc
  have one : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have compΩ : IsCompact (cthickening c F.image) := F.isCompact_image.cthickening
  have pathU := H.outer_union_path hA neA subA reachA hξ sepA cover pyth h₁pos hh hhR hhc εh
    Δ₁ Δ₂ boundA hρh₁ hρ₂ hρ₂ρ hρ₂h
  have final : outerBody F G A c h₁ m (h₁+1*(h-h₁))=outerBody F G A c h₁ m h := by
    rw [one_mul,add_sub_cancel]
  have pathU' : ReachPath (fun t => outerHole F G A c h₁ m (h₁+t*(h-h₁)) w₀) (w₀/2)
      (4*(h-h₁)/μ) := by
    apply ReachPath.erode pathU ?_ compΩ hw₀ hw₀ρ
    · intro t ht
      apply outer_room F ν H.tube H.pos_c H.c_lt H.image_nonempty
      intro x hx
      exact Or.inl (H.shell_subset (by linarith [H.h₁0])
        (show infDist x (outerLevel F c) ≤ c-m from
          (show infDist x (outerLevel F c) ≤ w₀ from hx).trans (by linarith)))
    · have ne := H.outerHole_nonempty A h hw₀m
      rw [outerHole,←final] at ne
      exact ne
    · rintro t - t' - le
      apply union_subset_union_right
      rintro x ⟨hx,hG⟩
      exact ⟨hx.trans (by nlinarith),hG⟩
  have pathL := H.outer_eroded_path hw₀ (by linarith) hw₀m
  have habs : |m-w₀| ≤ s/4 := by
    rw [abs_of_nonneg (by linarith)]
    linarith [H.hcs]
  have tameAnchor := F.smoothOuterDisk_isTameBoundary ν hs H.tube (m-w₀) habs H.curv
  have imageAnchor := F.smoothOuterDisk_image ν hs H.tube (m-w₀) habs H.curv (by linarith)
  have start : eroded (cthickening c F.image)
      {x : Ambient d | infDist x (outerLevel F c) ≤ c-m+0*(c+h₁-(c-m)) ∧ m ≤ infDist x G} w₀=
      (F.smoothOuterDisk ν hs H.tube (m-w₀) habs H.curv).image := by
    rw [zero_mul,add_zero,imageAnchor]
    exact H.outer_anchor hw₀ hw₀m
  have reachL := pathL.reach 1 one
  have seedL : SeedRoundifiable (eroded (cthickening c F.image)
      {x : Ambient d | infDist x (outerLevel F c) ≤ c+h₁ ∧ m ≤ infDist x G} w₀) := by
    have reachL' := reachL
    simp only [one_mul,add_sub_cancel] at reachL'
    apply SeedRoundifiable.of_disks (isCompact_eroded compΩ w₀) reachL' (v₀:=w₀/16)
      (by positivity) (by linarith)
    intro v η hη hv hvv hηv
    obtain ⟨D,image⟩ := pathL.exists_disk_at_width (by positivity) _ tameAnchor start reachL hv
      (by linarith) hη (by linarith)
    simp only [one_mul,add_sub_cancel] at image
    exact ⟨D,image⟩
  have seedU : SeedRoundifiable (outerHole F G A c h₁ m h w₀) := by
    have moved := SeedRoundifiable.transport pathU' (by positivity) (by
      change SeedRoundifiable (eroded (cthickening c F.image)
        (outerBody F G A c h₁ m (h₁+0*(h-h₁))) w₀)
      rw [zero_mul,add_zero,H.outerBody_start hA neA subA]
      exact seedL)
    change SeedRoundifiable (eroded (cthickening c F.image)
      (outerBody F G A c h₁ m (h₁+1*(h-h₁))) w₀) at moved
    rw [final] at moved
    exact moved
  have reachU := pathU'.reach 1 one
  change HasReach (eroded (cthickening c F.image)
    (outerBody F G A c h₁ m (h₁+1*(h-h₁))) w₀) _ at reachU
  rw [final] at reachU
  exact ⟨reachU,seedU,seedU.exists_disk (isCompact_outerHole F G A c h₁ m h w₀)
    (H.outerHole_nonempty A h hw₀m) reachU hw (by linarith) hσ hσw⟩

/-- Outside `F`, a regularized neighbourhood of the hole stays within `m`
of `G`. -/
theorem TrenchData.hole_outside (H : TrenchData F ν s G R m c h₁ ε μ ρ) {A : Set (Ambient d)}
    {h w₀ w σ : ℝ} (hw₀m : w₀ ≤ m) (hw : 0 ≤ w) (hσ : 0 < σ) (small : w+σ < w₀)
    {z : Ambient d} (hz : z∈smoothDistanceSublevel (outerHole F G A c h₁ m h w₀) w σ hσ)
    (out : z∉F.image) : infDist z G < m := by
  have hc := H.pos_c
  have hcs := H.c_lt
  have neF := H.image_nonempty
  obtain ⟨e,⟨eΩ,eFar⟩,near⟩ := exists_hole_point F.isCompact_image.cthickening
    (H.outerHole_nonempty A h hw₀m) hw hσ hz
  rw [dist_comm] at near
  have φe : infDist e F.image ≤ c :=
    ENNReal.toReal_le_of_le_ofReal hc.le (mem_cthickening_iff.mp eΩ)
  have φz : infDist z F.image ≤ c := by
    by_contra gt
    rw [not_le] at gt
    obtain ⟨k,lev,dk⟩ := exists_infDist_eq_between φe gt.le
    have hk := (mem_outerLevel_iff F ν H.tube hc hcs neF).mpr lev
    have := infDist_le_dist_of_mem (x:=e) (H.level_mem_outerBody A h hk)
    linarith
  by_contra ge
  rw [not_lt] at ge
  have zBody : z∈outerBody F G A c h₁ m h :=
    Or.inl ⟨(infDist_outerLevel_le F ν H.hs H.tube hc hcs out φz).trans
      (by linarith [infDist_nonneg (x:=z) (s:=F.image),H.h₁0]),ge⟩
  have := infDist_le_dist_of_mem (x:=e) zBody
  linarith

/-- Points within `m-w₀` of `G` lie in the hole. -/
theorem TrenchData.near_mem_hole (H : TrenchData F ν s G R m c h₁ ε μ ρ) (A : Set (Ambient d))
    (h : ℝ) {w₀ : ℝ} {z : Ambient d} (near : infDist z G+w₀ ≤ m) (hw₀ : 0 ≤ w₀) :
    z∈outerHole F G A c h₁ m h w₀ := by
  have neF := H.image_nonempty
  have subG : G ⊆ F.image := H.sub.trans F.isClosed_image.frontier_subset
  obtain ⟨k,hk⟩ := H.outerLevel_nonempty
  constructor
  · obtain ⟨p,hp,ep⟩ := F.isCompact_image.exists_infDist_eq_dist neF z
    apply mem_cthickening_of_dist_le z p c _ hp
    rw [←ep]
    exact (infDist_le_infDist_of_subset subG H.nonempty).trans (by linarith [H.hmc,H.hm])
  · refine (le_infDist ⟨k,H.level_mem_outerBody A h hk⟩).mpr ?_
    rintro x (⟨-,hx⟩|⟨-,hx⟩) <;>
    · have tri := infDist_le_infDist_add_dist (s:=G) (x:=x) (y:=z)
      rw [dist_comm x z] at tri
      linarith

/-- Inside `F`, the complement of the hole lies near `A`. -/
theorem TrenchData.inside_near (H : TrenchData F ν s G R m c h₁ ε μ ρ) {A : Set (Ambient d)}
    (hA : IsCompact A) (neA : A.Nonempty) {ξ' h w₀ : ℝ}
    (cover : ∀ q∈range F.boundaryMap, q∉A → infDist q G ≤ ξ')
    (pyth : h₁^2+ξ'^2*(1+2*h₁/s) < m^2) (hh : h₁ ≤ h) (hw₀ : 0 < w₀) (room : ξ'+w₀ ≤ m)
    {z : Ambient d} (hz : z∈F.image) (notMem : z∉outerHole F G A c h₁ m h w₀) :
    infDist z A < h+w₀ := by
  have hh₁s : h₁ < s := by linarith [H.hhR,H.hRs,H.hR,H.hmc,H.hm]
  obtain ⟨k,hk⟩ := H.outerLevel_nonempty
  have close : infDist z (outerBody F G A c h₁ m h) < w₀ := by
    by_contra ge
    rw [not_lt] at ge
    exact notMem ⟨self_subset_cthickening _ hz,ge⟩
  obtain ⟨x,hx,ex⟩ := (H.outerBody_compact hA neA h).exists_infDist_eq_dist
    ⟨k,H.level_mem_outerBody A h hk⟩ z
  rw [ex] at close
  have tri := infDist_le_infDist_add_dist (s:=A) (x:=z) (y:=x)
  rcases hx with ⟨kx,gx⟩|⟨ax,gx⟩
  · by_cases xin : x∈F.image
    · have := H.band_shell_near hh₁s cover pyth (H.depth_le xin kx) gx
      linarith
    · obtain ⟨b,hb,hbf⟩ := exists_mem_frontier_of_preconnected F.isClosed_image
        (convex_segment z x).isPreconnected (left_mem_segment ℝ z x) hz
        (right_mem_segment ℝ z x) xin
      have sum := dist_add_dist_of_mem_segment hb
      rw [←F.boundaryMap_range_eq_frontier] at hbf
      by_cases bA : b∈A
      · have := infDist_le_dist_of_mem (x:=z) bA
        linarith [dist_nonneg (x:=b) (y:=x),H.h₁0]
      · exfalso
        have near := cover b hbf bA
        have tri' := infDist_le_infDist_add_dist (s:=G) (x:=x) (y:=b)
        rw [dist_comm x b] at tri'
        linarith [dist_nonneg (x:=z) (y:=b)]
  · linarith

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.TrenchData.outer_union_path,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.TrenchData.outer_hole_disk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.TrenchData.hole_outside,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.TrenchData.near_mem_hole,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.TrenchData.inside_near] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"

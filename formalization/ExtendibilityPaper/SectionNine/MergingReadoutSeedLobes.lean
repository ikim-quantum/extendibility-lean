import ExtendibilityPaper.SectionNine.MergingReadoutSeedTrench
import ExtendibilityPaper.SectionNine.MergingReadoutWitnessDiskLip

/-! Lobes over a trench body, across equal radii. Let `F` be a smooth disk
tame at `s`, and let `A` and `G` be compact subsets of its boundary sphere
of positive reach, at distance at least `ξ` from each other, such that
every boundary point outside `A` is within `ξ'` of `G`. The body

  `(F.image ∪ cthickening h A) \ thickening m G`

is reached from the trench body `cthickening h₁ F.image \ thickening m G`
by raising the lobes over `A` from `h₁` to `h`. Each intermediate set is
the union of the trench body and a lens of the pair `(A, G)`; the
separation criterion gives the reach of the lens for `|h - m| < ξ`, so the
radii may cross, and the two pieces of the union have no close pair of
points outside their intersection because the shell of height `h₁` over
the part of the boundary outside `A` lies within `m` of `G`. Consequently
the regularized neighborhoods of the body are images of smooth disks, tame
at `w/128`. Neither `A` nor `G` is assumed to be a cap or a band. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout

/-- Reach of a union of two sets with no close pair outside the
intersection. -/
theorem hasReach_union {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {Z₁ Z₂ : Set E} (h₁ : IsCompact Z₁) (h₂ : IsCompact Z₂) {R D₀ ρ : ℝ} (hR : 0 < R)
    (r₁ : HasReach Z₁ R) (r₂ : HasReach Z₂ R) (hρR : 2*ρ ≤ R) (hρD : 2*ρ ≤ D₀)
    (mixed : ∀ y₁∈Z₁, ∀ y₂∈Z₂, dist y₁ y₂ < D₀ → y₁∈Z₂ ∨ y₂∈Z₁) : HasReach (Z₁ ∪ Z₂) ρ := by
  have one {Z : Set E} (hZ : IsCompact Z) (r : HasReach Z R) {y₁ y₂ : E} (m₁ : y₁∈Z)
      (m₂ : y₂∈Z) (close : dist y₁ y₂ < 2*ρ) :
      ∃ y'∈Z, dist ((1/2:ℝ) • (y₁+y₂)) y' ≤ 1/(4*R)*dist y₁ y₂^2 := by
    have bound := infDist_midpoint_le_sq_of_reach hZ hR r m₁ m₂ (by linarith)
    obtain ⟨q,hq,e⟩ := hZ.exists_infDist_eq_dist ⟨y₁,m₁⟩ ((1/2:ℝ) • (y₁+y₂))
    exact ⟨q,hq,by rw [←e]; exact bound.trans (le_of_eq (by ring))⟩
  have small : 8*(1/(4*R))*ρ ≤ 1 := by
    rw [show 8*(1/(4*R))*ρ=2*ρ/R by field_simp <;> ring,div_le_one hR]
    exact hρR
  apply hasReach_of_midpoint (h₁.isClosed.union h₂.isClosed) (C:=1/(4*R)) (by positivity) small
  rintro y₁ (a₁|a₁) y₂ (a₂|a₂) close
  · obtain ⟨y',hy',b⟩ := one h₁ r₁ a₁ a₂ close
    exact ⟨y',Or.inl hy',b⟩
  · rcases mixed y₁ a₁ y₂ a₂ (by linarith) with c|c
    · obtain ⟨y',hy',b⟩ := one h₂ r₂ c a₂ close
      exact ⟨y',Or.inr hy',b⟩
    · obtain ⟨y',hy',b⟩ := one h₁ r₁ a₁ c close
      exact ⟨y',Or.inl hy',b⟩
  · rcases mixed y₂ a₂ y₁ a₁ (by rw [dist_comm]; linarith) with c|c
    · obtain ⟨y',hy',b⟩ := one h₂ r₂ a₁ c close
      exact ⟨y',Or.inr hy',b⟩
    · obtain ⟨y',hy',b⟩ := one h₁ r₁ c a₂ close
      exact ⟨y',Or.inl hy',b⟩
  · obtain ⟨y',hy',b⟩ := one h₂ r₂ a₁ a₂ close
    exact ⟨y',Or.inr hy',b⟩

variable {d : ℕ} [NeZero d]

/-- Exact roundifiability of the regularized neighborhoods at all small
widths and kernels. -/
def SeedRoundifiable (A : Set (Ambient d)) : Prop :=
  ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ (v η : ℝ) (hη : 0 < η), 0 < v → v ≤ v₀ → η ≤ v/32768 →
    ∃ c : Ambient d, SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel A v η hη)
      {z | smoothDistance A η hη z < v} c

theorem SeedRoundifiable.of_disks {A : Set (Ambient d)} (hA : IsCompact A) {R v₀ : ℝ}
    (reach : HasReach A R) (hv₀ : 0 < v₀) (hvR : v₀ ≤ R/8)
    (disks : ∀ (v η : ℝ) (hη : 0 < η), 0 < v → v ≤ v₀ → η ≤ v/32768 →
      ∃ D : SmoothDiskEmbedding d, D.image=smoothDistanceSublevel A v η hη) :
    SeedRoundifiable A := by
  refine ⟨v₀,hv₀,fun v η hη hv hvv hηv => ?_⟩
  obtain ⟨D,image⟩ := disks v η hη hv hvv hηv
  have round := FilledDiskExterior.roundifiable D
  rw [image,interior_smoothDistanceSublevel hA R reach hv (hvv.trans hvR) η hη (by linarith)]
    at round
  exact ⟨_,round⟩

theorem SeedRoundifiable.transport {B : ℝ → Set (Ambient d)} {R L : ℝ} (path : ReachPath B R L)
    (hR : 0 < R) (seed : SeedRoundifiable (B 0)) : SeedRoundifiable (B 1) := by
  obtain ⟨v₀,hv₀,all⟩ := seed
  refine ⟨min v₀ (R/8),lt_min hv₀ (by positivity),fun v η hη hv hvv hηv => ?_⟩
  obtain ⟨c,round⟩ := all v η hη hv (hvv.trans (min_le_left _ _)) hηv
  exact ⟨c,(path.roundifiable_iff hv (hvv.trans (min_le_right _ _)) hη (by linarith) c).mp round⟩

theorem SeedRoundifiable.exists_disk {A : Set (Ambient d)} (hA : IsCompact A) (hne : A.Nonempty)
    {R w σ : ℝ} (reach : HasReach A R) (seed : SeedRoundifiable A) (hw : 0 < w) (hwR : w ≤ R/8)
    (hσ : 0 < σ) (hσw : σ ≤ w/1024) :
    ∃ D : SmoothDiskEmbedding d, D.image=smoothDistanceSublevel A w σ hσ ∧
      D.IsTameBoundary (w/128) := by
  obtain ⟨v₀,hv₀,all⟩ := seed
  let v := min w v₀
  have hv : 0 < v := lt_min hw hv₀
  let η := min (v/32768) (σ/32)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨c,round⟩ := all v η hη hv (min_le_right _ _) (min_le_left _ _)
  obtain ⟨D,image⟩ := exists_disk_of_roundifiable (roundifiable_of_small_seed hA hne reach hv
    (min_le_left _ _) hwR hη (min_le_left _ _) hσ hσw (min_le_right _ _) round)
  exact ⟨D,image,tame_of_image_sublevel hA reach hw hwR hσ (by linarith) D image⟩

variable (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)

/-- The data of `trench_disk`. -/
structure TrenchData (s : ℝ) (G : Set (Ambient d)) (R m c h₁ ε μ ρ : ℝ) : Prop where
  hs : 0 < s
  tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s)
  curv : F.toImmersedRegion.CurvatureBound ν s
  compact : IsCompact G
  nonempty : G.Nonempty
  sub : G ⊆ frontier F.image
  hR : 0 < R
  hRs : R ≤ s-c
  reachG : HasReach G R
  hm : 0 < m
  hmR : m ≤ R/4
  hmc : 2*m ≤ c
  hcs : c ≤ s/4
  hcm : c-m ≤ (s-c)/4
  h₁0 : 0 ≤ h₁
  hhR : c+h₁ ≤ R/2
  hε : 0 < ε
  hεm : ε ≤ m/2
  hμ : 0 < μ
  hμ1 : μ ≤ 1
  bound : (c+h₁-m+2*ε)^2+4*μ^2*((c+h₁+ε)*(m+ε)) ≤ c^2
  hρ : 0 < ρ
  hρμ : ρ ≤ μ*m/16
  hρR : ρ ≤ R/4
  hρε : 4*ρ^2 ≤ m*ε
  hρh : 64*ρ^2 ≤ μ^2*m*(c-m)
  hρm : 16*ρ^2 ≤ μ^2*m^2

variable {F ν} {s : ℝ} {G : Set (Ambient d)} {R m c h₁ ε μ ρ : ℝ}

theorem TrenchData.disk (H : TrenchData F ν s G R m c h₁ ε μ ρ) {w σ : ℝ} (hw : 0 < w)
    (hwρ : w ≤ ρ/8) (hσ : 0 < σ) (hσw : σ ≤ w/1024) :
    HasReach (cthickening h₁ F.image \ thickening m G) ρ ∧
      ∃ D : SmoothDiskEmbedding d,
        D.image=smoothDistanceSublevel (cthickening h₁ F.image \ thickening m G) w σ hσ ∧
        D.IsTameBoundary (w/128) :=
  trench_disk F ν H.hs H.tube H.curv H.compact H.nonempty H.sub H.hR H.hRs H.reachG H.hm H.hmR
    H.hmc H.hcs H.hcm H.h₁0 H.hhR H.hε H.hεm H.hμ H.hμ1 H.bound H.hρ H.hρμ H.hρR H.hρε H.hρh
    H.hρm hw hwρ hσ hσw

theorem TrenchData.isCompact (H : TrenchData F ν s G R m c h₁ ε μ ρ) :
    IsCompact (cthickening h₁ F.image \ thickening m G) :=
  (F.isCompact_image.cthickening).diff isOpen_thickening

theorem TrenchData.seed (H : TrenchData F ν s G R m c h₁ ε μ ρ) :
    SeedRoundifiable (cthickening h₁ F.image \ thickening m G) := by
  have reach := (H.disk (w:=ρ/8) (σ:=ρ/8192) (by linarith [H.hρ]) le_rfl (by linarith [H.hρ])
    (by linarith [H.hρ])).1
  apply SeedRoundifiable.of_disks H.isCompact reach (v₀:=ρ/8) (by linarith [H.hρ]) le_rfl
  intro v η hη hv hvv hηv
  obtain ⟨D,image,-⟩ := (H.disk hv hvv hη (by linarith)).2
  exact ⟨D,image⟩

/-- Outside the disk, the shell of height `h₁` that stays at distance `m`
from `G` lies over `A`. -/
theorem TrenchData.shell_near (H : TrenchData F ν s G R m c h₁ ε μ ρ) {A : Set (Ambient d)}
    {ξ' : ℝ} (hh₁ : h₁ < s)
    (cover : ∀ q∈range F.boundaryMap, q∉A → infDist q G ≤ ξ')
    (pyth : h₁^2+ξ'^2*(1+2*h₁/s) < m^2) {y : Ambient d} (hy : y∈cthickening h₁ F.image)
    (out : y∉F.image) (far : m ≤ infDist y G) : infDist y A ≤ h₁ := by
  have hs := H.hs
  have tube := H.tube
  have neF : F.image.Nonempty := H.nonempty.mono (H.sub.trans F.isClosed_image.frontier_subset)
  obtain ⟨p,hp,e⟩ := F.isCompact_image.exists_infDist_eq_dist neF y
  have le₁ : infDist y F.image ≤ h₁ :=
    ENNReal.toReal_le_of_le_ofReal H.h₁0 (mem_cthickening_iff.mp hy)
  have pos : 0 < infDist y F.image := by
    rw [e]
    exact dist_pos.mpr fun eq => out (eq ▸ hp)
  have front := nearest_mem_frontier_of_notMem F.isClosed_image out hp e.symm
  rw [←F.boundaryMap_range_eq_frontier] at front
  have hz : y∈thickening s (range F.boundaryMap) :=
    mem_thickening_iff.mpr ⟨p,front,by rw [←e]; linarith⟩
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
  have τle : q.2.val ≤ h₁ := by linarith
  have base := F.toImmersedRegion.normalTube_dist (F.outwardNormal ν hs tube) q.1 q.2.val
  change dist (F.normalRay (F.outwardNormal ν hs tube) q.1 q.2.val) (F.boundaryMap q.1)=_ at base
  rw [he,abs_of_pos τpos] at base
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
  have hI : I ≤ D^2/s := by
    rw [le_div_iff₀ hs]
    have := mul_le_mul_of_nonneg_right (le_abs_self I) hs.le
    linarith
  have D2 : D^2 ≤ ξ'^2 := pow_le_pow_left₀ D0 hD 2
  have t1 : 2*q.2.val*I ≤ 2*q.2.val*(D^2/s) := mul_le_mul_of_nonneg_left hI (by positivity)
  have t2 : 2*q.2.val*(D^2/s) ≤ 2*h₁*(ξ'^2/s) :=
    mul_le_mul (by linarith) (div_le_div_of_nonneg_right D2 hs.le) (by positivity)
      (by linarith [H.h₁0])
  have t3 : q.2.val^2 ≤ h₁^2 := pow_le_pow_left₀ τpos.le τle 2
  have split : h₁^2+ξ'^2*(1+2*h₁/s)=h₁^2+ξ'^2+2*h₁*(ξ'^2/s) := by ring
  have lt : dist y g^2 < m^2 := by
    rw [expand]
    linarith
  have dlt : dist y g < m := lt_of_pow_lt_pow_left₀ 2 H.hm.le lt
  linarith [infDist_le_dist_of_mem (x:=y) hg]

/-- **Lobes over a trench body are disks**, for lobe heights on either
side of the trench radius. -/
theorem TrenchData.lobed_disk (H : TrenchData F ν s G R m c h₁ ε μ ρ) {A : Set (Ambient d)}
    (hA : IsCompact A) (neA : A.Nonempty) (subA : A ⊆ range F.boundaryMap)
    (reachA : HasReach A R) {ξ ξ' Δ h ρ₂ w σ : ℝ} (hξ : 0 ≤ ξ)
    (sepA : ∀ a∈A, ∀ g∈G, ξ ≤ dist a g)
    (cover : ∀ q∈range F.boundaryMap, q∉A → infDist q G ≤ ξ')
    (pyth : h₁^2+ξ'^2*(1+2*h₁/s) < m^2) (h₁pos : 0 < h₁) (hh : h₁ ≤ h) (hhR : h ≤ R/2)
    (εh : ε ≤ h₁/2) (Δ₁ : m-h₁ ≤ Δ) (Δ₂ : h-m ≤ Δ)
    (boundA : (Δ+2*ε)^2+4*μ^2*((h+ε)*(m+ε)) ≤ ξ^2) (hρh₁ : 64*ρ^2 ≤ μ^2*m*h₁)
    (hρ₂ : 0 < ρ₂) (hρ₂ρ : 2*ρ₂ ≤ ρ) (hρ₂h : 2*ρ₂ ≤ h₁) (hw : 0 < w) (hwρ : w ≤ ρ₂/8)
    (hσ : 0 < σ) (hσw : σ ≤ w/1024) :
    HasReach ((F.image ∪ cthickening h A) \ thickening m G) ρ₂ ∧
      ∃ D : SmoothDiskEmbedding d,
        D.image=smoothDistanceSublevel ((F.image ∪ cthickening h A) \ thickening m G) w σ hσ ∧
        D.IsTameBoundary (w/128) := by
  have hs := H.hs
  have neG := H.nonempty
  have hm := H.hm
  have hμ := H.hμ
  have neF : F.image.Nonempty := neG.mono (H.sub.trans F.isClosed_image.frontier_subset)
  have hh₁s : h₁ < s := by linarith [H.hhR,H.hRs,H.hR,H.hmc]
  have reachZ := (H.disk (w:=ρ/8) (σ:=ρ/8192) (by linarith [H.hρ]) le_rfl (by linarith [H.hρ])
    (by linarith [H.hρ])).1
  have compZ := H.isCompact
  have notThick {x : Ambient d} : x∉thickening m G ↔ m ≤ infDist x G := by
    rw [mem_thickening_iff_infDist_lt neG,not_lt]
  have ofA {x : Ambient d} {r : ℝ} (hx : infDist x A ≤ r) : x∈cthickening r A := by
    obtain ⟨a,ha,e⟩ := hA.exists_infDist_eq_dist neA x
    exact mem_cthickening_of_dist_le x a r A ha (by rw [←e]; exact hx)
  have subImage : A ⊆ F.image := subA.trans F.boundary_subset_image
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
  have mixed (h' : ℝ) (hh' : h₁ ≤ h') :
      ∀ y₁∈cthickening h₁ F.image \ thickening m G,
        ∀ y₂∈{x : Ambient d | infDist x A ≤ h' ∧ m ≤ infDist x G}, dist y₁ y₂ < h₁ →
          y₁∈{x : Ambient d | infDist x A ≤ h' ∧ m ≤ infDist x G} ∨
            y₂∈cthickening h₁ F.image \ thickening m G := by
    rintro y₁ ⟨c₁,g₁⟩ y₂ ⟨a₂,g₂⟩ close
    by_cases y₂P : y₂∈cthickening h₁ F.image
    · exact Or.inr ⟨y₂P,notThick.mpr g₂⟩
    refine Or.inl ⟨?_,notThick.mp g₁⟩
    have out : y₁∉F.image := fun mem =>
      y₂P (mem_cthickening_of_dist_le y₂ y₁ h₁ _ mem (by rw [dist_comm]; exact close.le))
    exact (H.shell_near hh₁s cover pyth c₁ out (notThick.mp g₁)).trans hh'
  let B : ℝ → Set (Ambient d) := fun t =>
    (cthickening h₁ F.image \ thickening m G) ∪
      {x : Ambient d | infDist x A ≤ h₁+t*(h-h₁) ∧ m ≤ infDist x G}
  have mono {t t' : ℝ} (le : t ≤ t') : B t ⊆ B t' := by
    apply union_subset_union_right
    rintro x ⟨hx,hG⟩
    exact ⟨hx.trans (by nlinarith),hG⟩
  have neZ : (cthickening h₁ F.image \ thickening m G).Nonempty := by
    obtain ⟨p,hp⟩ := neF
    obtain ⟨k,hk,-⟩ := exists_innerCore_near F ν hs H.tube (by linarith [H.hmc] : 0 < c)
      (by linarith [H.hcs]) hp
    refine ⟨k,self_subset_cthickening _ hk.1,notThick.mpr ((le_infDist neG).mpr fun g hg => ?_)⟩
    linarith [innerCore_separated F hk (H.sub hg),H.hmc]
  have path : ReachPath B ρ₂ (4*(h-h₁)/μ) := by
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
      exact mixed _ lv.1
    · intro t ht t' ht' le
      refine ⟨(mono le).trans (self_subset_cthickening _),union_subset ?_ ?_⟩
      · exact subset_union_left.trans (self_subset_cthickening _)
      · exact (lens_close hh T ht ht' le).trans (cthickening_subset_of_subset _ subset_union_right)
  have start : B 0=cthickening h₁ F.image \ thickening m G := by
    apply union_eq_left.mpr
    rintro x ⟨hx,hG⟩
    rw [zero_mul,add_zero] at hx
    exact ⟨cthickening_subset_of_subset _ subImage (ofA hx),notThick.mpr hG⟩
  have final : B 1=(F.image ∪ cthickening h A) \ thickening m G := by
    ext x
    change (x∈cthickening h₁ F.image \ thickening m G ∨
      (infDist x A ≤ h₁+1*(h-h₁) ∧ m ≤ infDist x G)) ↔ _
    rw [one_mul,add_sub_cancel]
    constructor
    · rintro (⟨c₁,g₁⟩|⟨a₁,g₁⟩)
      · refine ⟨?_,g₁⟩
        by_cases mem : x∈F.image
        · exact Or.inl mem
        · exact Or.inr (ofA ((H.shell_near hh₁s cover pyth c₁ mem (notThick.mp g₁)).trans hh))
      · exact ⟨Or.inr (ofA a₁),notThick.mpr g₁⟩
    · rintro ⟨mem|mem,g₁⟩
      · exact Or.inl ⟨self_subset_cthickening _ mem,g₁⟩
      · exact Or.inr ⟨ENNReal.toReal_le_of_le_ofReal (by linarith) (mem_cthickening_iff.mp mem),
          notThick.mp g₁⟩
  have one : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have seed : SeedRoundifiable (B 1) := by
    apply SeedRoundifiable.transport path hρ₂
    rw [start]
    exact H.seed
  have reach₁ := path.reach 1 one
  have comp₁ := path.compact 1 one
  have ne₁ := path.nonempty 1 one
  rw [final] at seed reach₁ comp₁ ne₁
  exact ⟨reach₁,seed.exists_disk comp₁ ne₁ reach₁ hw hwρ hσ hσw⟩

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.hasReach_union
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.TrenchData.shell_near
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.TrenchData.lobed_disk

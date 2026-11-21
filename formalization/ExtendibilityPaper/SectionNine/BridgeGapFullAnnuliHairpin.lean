import ExtendibilityPaper.SectionNine.BridgeGapFullAnnuli
import ExtendibilityPaper.SectionNine.BridgeGapHostHairpin

/-! Standard annuli of the realized planar hairpin bridge with the lobe.

The source is the round disk with two round holes of radius `r` centered
at `u` and `v`. Around each hole the material collar
`{x | dist x c ≤ r + w}` is a smooth round annulus in the source. For a
tame bridge on this source with a standard end at the hole circle, a
collar of small enough width is a marked embedded annulus whose outer disk
is the filling of the end. The width is fixed by the starting bridge.

For the fixed smooth hairpin bridge of Theorem 9.11 this gives two collars
of widths `w false` and `w true`, their inner disks and one radius `Q`,
all chosen before the angle `δ`. After the placement and the exponential,
for every `0 < δ ≤ 1/4`, both collars are standard annuli of the new
bridge at `Q`: each is embedded onto its outer disk minus the open inner
disk, and the bridge, both outer disks, both inner disks and both annuli
are tame at `Q` in the inward sense. These seven regions remain tame at
`Q` at `δ = 0`. The outer disk at one label is the lobe. Its two-sided
normal radius is at most `2 δ`, and so is every two-sided tube radius of
its annulus below `Q`.

The collars are neighborhoods of the labeled faces of fixed material
width. They are not the annuli of a decomposition of the source into two
annuli and a tube, whose inner spheres meet the boundary of the source. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold Real
namespace ExtendibilityPaper.SectionNine.GapHost
open ExtendibilityPaper.Geometry ExteriorGap BridgeFrame TameParameterSpace BridgeSpine Hairpin
  HairpinJoin HairpinSeedGeometry.Shoulder

variable (u v : Geometry.Ambient 2) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r)
  (small : r<1/2)
local notation "hg" => holeFunction_smooth u v r
private theorem outer_three : (0:ℝ)<3 := by norm_num
local notation "hL" => outer_three
local notation "hhole" => holeFunction_hole hu hv sep small hr
local notation "hreg" => holeFunction_regular sep small hr
local notation "X" => SmoothHoledBall.Source (holeFunction u v r) 0 (0:Geometry.Ambient 2) 3
local notation "j" => SmoothHoledBall.immersedRegion hg hL hhole hreg

include hu hv sep hr small in
/-- A point at distance between `r` and `r + 1/4` from one center lies in
the round source. -/
theorem collar_mem_roundSource (i : Bool) {z : Geometry.Ambient 2}
    (lower : r ≤ dist z (if i then v else u)) (upper : dist z (if i then v else u) ≤ r + 1/4) :
    z ∈ roundSource u v r := by
  have far (c c' : Geometry.Ambient 2) (hc : ‖c‖ ≤ 1) (gap : 2 ≤ dist c c') (lo : r ≤ dist z c)
      (hi : dist z c ≤ r + 1/4) : z ∈ closedBall (0:Geometry.Ambient 2) 3 ∧ z ∉ ball c r ∧ z ∉ ball c' r := by
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      have tri := norm_le_norm_add_norm_sub' z c
      rw [← dist_eq_norm] at tri
      linarith
    · exact absurd (mem_ball.mp h) (not_lt.mpr lo)
    · have tri := dist_triangle_left c c' z
      have near := mem_ball.mp h
      linarith
  cases i
  · obtain ⟨a, b, c⟩ := far u v hu sep lower upper
    exact ⟨a, fun h => h.elim b c⟩
  · obtain ⟨a, b, c⟩ := far v u hv (by rwa [dist_comm]) lower upper
    exact ⟨a, fun h => h.elim c b⟩

include sep hr small in
/-- The collars of the two holes of width at most `1/4` are disjoint. -/
theorem collar_sources_disjoint {w₁ w₂ : ℝ} (le₁ : w₁ ≤ 1/4) (le₂ : w₂ ≤ 1/4) :
    Disjoint {x : X | dist x.val u ≤ r + w₁} {x : X | dist x.val v ≤ r + w₂} := by
  rw [disjoint_left]
  intro x h₁ h₂
  have tri := dist_triangle_left u v x.val
  have first : dist x.val u ≤ r + w₁ := h₁
  have second : dist x.val v ≤ r + w₂ := h₂
  linarith

/-- The labeled circle lies in the interior of its collar. -/
theorem collar_face_interior (c : Geometry.Ambient 2) {w : ℝ} (hw : 0 < w) :
    {x : X | x.val ∈ sphere c r} ⊆ interior {x : X | dist x.val c ≤ r + w} := by
  have near : Continuous fun x : X => dist x.val c := continuous_subtype_val.dist continuous_const
  have op : IsOpen {x : X | dist x.val c < r + w} := isOpen_lt near continuous_const
  intro x hx
  have eq : dist x.val c = r := hx
  rw [mem_interior]
  refine ⟨{x : X | dist x.val c < r + w}, fun y hy => ?_, op, ?_⟩
  · exact le_of_lt (show dist y.val c < r + w from hy)
  · change dist x.val c < r + w
    linarith

include hu hv sep hr small in
/-- A material collar of a standard end. For a tame bridge on the round
source with a standard end at one hole circle, the collar of some width
`w` around that hole is a marked embedded annulus on the round annular
source with its standard boundary marking. Its outer disk is the filling
of the end and its labeled face is the hole circle. -/
theorem exists_collar_end {R : ℝ} (i : Bool) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    ∀ (P : Point (j).boundary R) {G : SmoothDiskEmbedding 2},
      StandardEnd P.f {x : X | x.val∈sphere (if i then v else u) r} G →
      ∃ (w : ℝ) (a : MarkedAnnularEnd P.f), 0 < w ∧ w ≤ 1/4 ∧ a.outer = G ∧
        a.annulus.boundary = RoundAnnulus.boundary 2 ∧
        a.source = {x : X | dist x.val (if i then v else u) ≤ r + w} ∧
        (range fun n => a.mark (n,1)) = {x : X | x.val∈sphere (if i then v else u) r} := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  intro P G h
  generalize hc : (if i then v else u) = c at h ⊢
  have inSource {z : Geometry.Ambient 2} (lower : r ≤ dist z c) (upper : dist z c ≤ r + 1/4) :
      z ∈ {z : Geometry.Ambient 2 |
        SmoothHoledBall.definingFunction (holeFunction u v r) 0 (0:Geometry.Ambient 2) 3 z ≤ 0} := by
    rw [roundBridge_eq hu hv sep small hr]
    exact collar_mem_roundSource u v hu hv sep hr small i (hc ▸ lower) (hc ▸ upper)
  obtain ⟨U, op, sub, inj, into⟩ := h.germ
  obtain ⟨O, oO, rfl⟩ := isOpen_induced_iff.mp op
  have sphereIn : sphere c r ⊆ O := by
    intro z hz
    have eq : dist z c = r := hz
    let x : X := ⟨z, inSource eq.ge (by linarith)⟩
    exact sub (show x ∈ {x : X | x.val ∈ sphere c r} from hz)
  obtain ⟨ρ, hρ, thick⟩ := (isCompact_sphere c r).exists_cthickening_subset_open oO sphereIn
  let w := min ρ (1/4)
  have hw : 0 < w := lt_min hρ (by norm_num)
  have le : w ≤ 1/4 := min_le_right _ _
  have wide : w < r + w := by linarith
  let φ := RoundAnnulus.physicalMap 2 c (r+w) w
  have depth (z : RoundAnnulus.Source 2) : dist (φ z) c = r + w - w * z.2.val :=
    RoundAnnulus.dist_physicalMap 2 c (r+w) w hw.le wide z
  have bounds (z : RoundAnnulus.Source 2) : r ≤ dist (φ z) c ∧ dist (φ z) c ≤ r + w := by
    rw [depth]
    have hz := z.2.property
    constructor <;> nlinarith [hz.1, hz.2]
  let m (z : RoundAnnulus.Source 2) : X :=
    ⟨φ z, inSource (bounds z).1 ((bounds z).2.trans (by linarith))⟩
  have smooth : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ m := by
    intro z
    have ambient := (RoundAnnulus.contMDiff_physicalMap_half 2 c (r+w) w z).contMDiffWithinAt
      (s := univ)
    exact contMDiffWithinAt_univ.mp (SmoothSublevel.contMDiffWithinAt_sublevel_of_coe
      (SmoothHoledBall.contDiff_definingFunction hg 0 0 3)
      (SmoothHoledBall.norm_fderiv_pos_zero hg hL hhole hreg) (g := m) ambient)
  have one : Injective m := fun z z' eq =>
    RoundAnnulus.physicalMap_injective 2 c (r+w) w hw wide (congrArg Subtype.val eq)
  have regular (z : RoundAnnulus.Source 2) : Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) m z) := by
    have coe : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (fun x : X => x.val) :=
      SmoothSublevel.contMDiff_sublevel_coe (SmoothHoledBall.contDiff_definingFunction hg 0 0 3)
        (SmoothHoledBall.norm_fderiv_pos_zero hg hL hhole hreg)
    have chain := mfderiv_comp z (coe.mdifferentiableAt (x := m z) (by simp))
      (smooth.mdifferentiableAt (x := z) (by simp))
    have total := RoundAnnulus.physicalMap_derivative_injective_half 2 c (r+w) w hw wide z
    change Injective (mfderiv (𝓡∂ 2) (𝓡 2) ((fun x : X => x.val) ∘ m) z) at total
    rw [chain] at total
    exact Injective.of_comp total
  have inU (z : RoundAnnulus.Source 2) : m z ∈ Subtype.val ⁻¹' O := by
    apply thick
    have foot : c + r • (z.1 : Geometry.Ambient 2) ∈ sphere c r := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mem_sphere_zero_iff_norm.mp z.1.property, mul_one]
    refine mem_cthickening_of_dist_le _ _ _ _ foot ?_
    have hz := z.2.property
    change dist (c + (r + w - w * z.2.val) • (z.1 : Geometry.Ambient 2)) _ ≤ ρ
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp z.1.property, mul_one,
      abs_of_nonneg (by nlinarith [hz.1, hz.2])]
    have : w ≤ ρ := min_le_left _ _
    nlinarith [hz.1, hz.2]
  have circle : (range fun n : RoundBall.Boundary 2 => m (n,1)) = {x : X | x.val ∈ sphere c r} := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      change dist (φ (n,1)) c = r
      rw [depth]
      simp
    · intro hx
      have eq : dist x.val c = r := hx
      have norm : ‖r⁻¹ • (x.val - c)‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm, eq,
          inv_mul_cancel₀ hr.ne']
      refine ⟨⟨r⁻¹ • (x.val - c), mem_sphere_zero_iff_norm.mpr norm⟩, Subtype.ext ?_⟩
      change c + (r + w - w * (1:ℝ)) • (r⁻¹ • (x.val - c)) = x.val
      rw [mul_one, add_sub_cancel_right, smul_inv_smul₀ hr.ne', add_sub_cancel]
  have whole : range m = {x : X | dist x.val c ≤ r + w} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (bounds z).2
    · intro hx
      have upper : dist x.val c ≤ r + w := hx
      have lower : r ≤ dist x.val c := by
        have member : x.val ∈ roundSource u v r := by
          rw [← roundBridge_eq hu hv sep small hr]
          exact x.property
        by_contra! close
        apply member.2
        cases i
        · have cu : u = c := by simpa using hc
          exact Or.inl (mem_ball.mpr (cu ▸ close))
        · have cv : v = c := by simpa using hc
          exact Or.inr (mem_ball.mpr (cv ▸ close))
      have shell : x.val ∈ RoundAnnulus.shell 2 c (r+w) w := ⟨by linarith, upper⟩
      rw [← RoundAnnulus.physicalMap_range 2 c (r+w) w hw wide] at shell
      obtain ⟨z, hz⟩ := shell
      exact ⟨z, Subtype.ext hz⟩
  let A : ImmersedRegion 2 (RoundAnnulus.Source 2) (RoundAnnulus.Boundary 2) :=
    { boundary := RoundAnnulus.boundary 2
      map := ⟨P.f.map ∘ m, P.f.map.contMDiff.comp smooth⟩
      differential_injective := fun z => by
        change Injective (mfderiv (𝓡∂ 2) (𝓡 2) (P.f.map ∘ m) z)
        rw [mfderiv_comp z (P.f.map.contMDiff.mdifferentiableAt (x := m z) (by simp))
          (smooth.mdifferentiableAt (x := z) (by simp))]
        exact (P.f.differential_injective (m z)).comp (regular z) }
  let a : MarkedAnnularEnd P.f :=
    { annulus := A
      embedded := fun z z' eq => one (inj (inU z) (inU z') eq)
      mark := ⟨m, smooth.continuous⟩
      physical := fun _ => rfl
      outer := G
      contained := by
        rintro _ ⟨z, rfl⟩
        exact into (inU z)
      outer_face := by
        rw [G.boundaryMap_range_eq_frontier, ← h.face, ← circle, ← range_comp]
        rfl }
  exact ⟨w, a, hw, le, rfl, rfl, whole, circle⟩

include hu hv sep hr small in
/-- The realized hairpin bridge with standard annuli. The starting bridge
`P`, the placement `ψ`, the label `i₀`, the collar widths `w`, the marked
collars `a`, their inner disks `I` and the radius `Q` are fixed first.
Each collar is the material set `{x | dist x c ≤ r + w}` around its hole.
The two collars are disjoint and contain the hole circles in their
interiors.

At `Q` the bridge, both annuli, both outer disks and both inner disks are
tame for every `0 ≤ δ ≤ 1/4`, and the placed bridge is the end of a
regular homotopy whose start embeds every material piece embedded by `P`.
For `0 < δ ≤ 1/4` there are a bridge `p` on
the round source, tame at `Q`, and standard annuli `A i` of `p` at `Q`
with the markings of the collars, so that each collar is embedded onto
its outer disk minus the open inner disk. The outer disk at `i₀` is the
lobe, both hole circles are standard ends, every two-sided normal radius
of the lobe is at most `2 δ`, and a two-sided normal tube of radius `e` on
the annulus at `i₀` forces `min e Q ≤ 2 δ`. -/
theorem exists_hairpin_gap_host_standard_annuli :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
    ∃ (R : ℝ) (P : Point (j).boundary R) (ψ : Geometry.Ambient 2 ≃ₘ[ℝ] Geometry.Ambient 2)
      (i₀ : Bool) (w : Bool → ℝ) (a : Bool → MarkedAnnularEnd P.f)
      (I : Bool → SmoothDiskEmbedding 2) (Q : ℝ), 0 < Q ∧
      (∀ i, 0 < w i ∧ w i ≤ 1/4 ∧
        (a i).source = {x : X | dist x.val (if i then v else u) ≤ r + w i} ∧
        (range fun n => (a i).mark (n,1)) = {x : X | x.val∈sphere (if i then v else u) r} ∧
        (I i).image ⊆ interior (a i).outer.image ∧
        range (a i).annulus.map = (a i).outer.image \ interior (I i).image) ∧
      Disjoint (a false).source (a true).source ∧
      (∀ i n, (a i).mark (n,1) ∈ interior (a i).source) ∧
      ψ '' (a i₀).outer.image = closedBall 0 1 ∧
      (∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4),
        PiecesTame P ψ (a i₀) (a (!i₀)) (I i₀) (I (!i₀)) Q δ (rate_pos h₀ h₁).ne') ∧
      (∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4), ∃ H : ℝ → X → Geometry.Ambient 2,
        ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ 2)) (𝓡 2) ∞ (fun p : ℝ × X => H p.1 p.2) ∧
        (∀ K : Set X, InjOn P.f.map K → InjOn (H 0) K) ∧
        H 1 = (hostRegion P.f ψ (rate δ) (rate_pos h₀ h₁).ne').map ∧
        ∀ t ∈ Icc (0:ℝ) 1, ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) (H t) x)) ∧
      ∀ {δ : ℝ} (h₀ : 0<δ) (h₁ : δ≤1/4),
        ∃ (p : Point (j).boundary Q) (A : Bool → StandardAnnulus p.f Q),
          p.f = hostRegion P.f ψ (rate δ) (rate_pos h₀.le h₁).ne' ∧
          (∀ i, (A i).toEnd.mark = (a i).mark) ∧
          (∀ i, (A i).toEnd.annulus =
            hostRegion (a i).annulus ψ (rate δ) (rate_pos h₀.le h₁).ne') ∧
          (∀ i, (A i).toEnd.outer.image = expMap (rate δ) '' (ψ '' (a i).outer.image)) ∧
          (∀ i, (A i).inner.image = expMap (rate δ) '' (ψ '' (I i).image)) ∧
          (A i₀).toEnd.outer = lobe h₀ h₁ ∧
          (∀ i, StandardEnd p.f {x : X | x.val∈sphere (if i then v else u) r}
            (A i).toEnd.outer) ∧
          (∀ e : ℝ, (A i₀).toEnd.outer.IsTameBoundary e → e ≤ 2*δ) ∧
          ∀ (ν : (A i₀).toEnd.annulus.UnitNormal) (e : ℝ), 0 < e →
            InjOn (WorkingCollar.normalTube (A i₀).toEnd.annulus ν) (univ ×ˢ Ioo (-e) e) →
            min e Q ≤ 2*δ := by
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  have := SmoothHoledBall.source_isManifold hg hL hhole hreg
  have := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  have : CompactSpace X :=
    isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
  obtain ⟨R, P, G, ends, apart⟩ := exists_hairpin_standard_ends u v hu hv sep hr small
  obtain ⟨ψ, i₀, c, unit, inside⟩ := exists_unit_placement G two_pos
    (fun x hx y hy => (apart x hx y hy).le)
  choose w a hw le outer round whole circle using fun i =>
    exists_collar_end u v hu hv sep hr small i P (ends i)
  have unit' : ψ '' (a i₀).outer.image = closedBall 0 1 := by rw [outer]; exact unit
  have inside' : ψ '' (a (!i₀)).outer.image ⊆ closedBall c 1 := by rw [outer]; exact inside
  obtain ⟨Q, I₁, I₂, hQ, n₁, n₂, s₁, s₂, all, host⟩ :=
    exists_placed_gap_host_standard_annuli P ψ (a i₀) (a (!i₀)) (round i₀) (round (!i₀)) unit'
      inside'
  have every (C : Bool → Prop) (c₁ : C i₀) (c₂ : C (!i₀)) : ∀ i, C i := by
    intro i
    by_cases h : i=i₀
    · exact h ▸ c₁
    · exact Bool.eq_not_of_ne h ▸ c₂
  let I : Bool → SmoothDiskEmbedding 2 := fun i => if i=i₀ then I₁ else I₂
  have I₁eq : I i₀ = I₁ := by simp [I]
  have I₂eq : I (!i₀) = I₂ := by simp [I]
  have apartSources : Disjoint (a false).source (a true).source := by
    rw [whole false, whole true]
    simpa using collar_sources_disjoint u v sep hr small (le false) (le true)
  have near (i : Bool) (n : RoundBall.Boundary 2) : (a i).mark (n,1) ∈ interior (a i).source := by
    rw [whole i]
    exact collar_face_interior u v _ (hw i) ((circle i).subset (mem_range_self n))
  refine ⟨R, P, ψ, i₀, w, a, I, Q, hQ, ?_, apartSources, near, unit', ?_,
    fun δ h₀ h₁ => host_regular_homotopy P.f ψ (rate_pos h₀ h₁), fun {δ} h₀ h₁ => ?_⟩
  · have nested : ∀ i, (I i).image ⊆ interior (a i).outer.image :=
      every _ (by rw [I₁eq]; exact n₁) (by rw [I₂eq]; exact n₂)
    have shell : ∀ i, range (a i).annulus.map = (a i).outer.image \ interior (I i).image :=
      every _ (by rw [I₁eq]; exact s₁) (by rw [I₂eq]; exact s₂)
    exact fun i => ⟨hw i, le i, whole i, circle i, nested i, shell i⟩
  · rw [I₁eq, I₂eq]
    exact all
  obtain ⟨p, A₁, A₂, pf, m₁, m₂, g₁, g₂, lobeEq, im₂, j₁, j₂⟩ := host h₀ h₁
  let A : Bool → StandardAnnulus p.f Q := fun i => if i=i₀ then A₁ else A₂
  have A₁eq : A i₀ = A₁ := by simp [A]
  have A₂eq : A (!i₀) = A₂ := by simp [A]
  have marks : ∀ i, (A i).toEnd.mark = (a i).mark :=
    every _ (by rw [A₁eq]; exact m₁) (by rw [A₂eq]; exact m₂)
  have im₁ : A₁.toEnd.outer.image = expMap (rate δ) '' (ψ '' (a i₀).outer.image) := by
    rw [lobeEq, lobe_image, unit']
  have standard : ∀ i, StandardEnd p.f {x : X | x.val∈sphere (if i then v else u) r}
      (A i).toEnd.outer := by
    intro i
    have face : (range fun n => (A i).toEnd.mark (n,1)) =
        {x : X | x.val∈sphere (if i then v else u) r} := by
      rw [marks i]
      exact circle i
    have source : (A i).toEnd.source = {x : X | dist x.val (if i then v else u) ≤ r + w i} := by
      change range (A i).toEnd.mark = _
      rw [marks i]
      exact whole i
    have germ := (A i).standardEnd (U := interior (A i).toEnd.source) isOpen_interior
      (by
        rw [image_univ, face, source]
        exact collar_face_interior u v _ (hw i))
      interior_subset
    rwa [face] at germ
  have twoSided := A₁.lobe_two_sided_le h₀ h₁ lobeEq
  refine ⟨p, A, pf, marks,
    every _ (by rw [A₁eq]; exact g₁) (by rw [A₂eq]; exact g₂),
    every _ (by rw [A₁eq]; exact im₁) (by rw [A₂eq]; exact im₂),
    every _ (by rw [A₁eq, I₁eq]; exact j₁) (by rw [A₂eq, I₂eq]; exact j₂),
    by rw [A₁eq]; exact lobeEq, standard, ?_, ?_⟩
  · rw [A₁eq]
    exact twoSided.1
  · rw [A₁eq]
    exact twoSided.2

end ExtendibilityPaper.SectionNine.GapHost

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GapHost.collar_mem_roundSource,
      ``ExtendibilityPaper.SectionNine.GapHost.collar_sources_disjoint,
      ``ExtendibilityPaper.SectionNine.GapHost.collar_face_interior,
      ``ExtendibilityPaper.SectionNine.GapHost.exists_collar_end,
      ``ExtendibilityPaper.SectionNine.GapHost.exists_hairpin_gap_host_standard_annuli] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

import ExtendibilityPaper.SectionNine.BridgeFrameInteriorCore

/-! Extend the physical immersion in interior core coordinates and choose
a single narrowing factor valid on the entire compact material handle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_extension_at_compact {K U : Set X} (hc : IsCompact K) (hu : IsOpen U) (hs : K⊆U)
    (p : X → E) (hp : ∀ x∈U, ContDiffAt ℝ ∞ p x) :
    ∃ g : X → E, ContDiff ℝ ∞ g ∧ ∃ O : Set X, IsOpen O ∧ K⊆O ∧ O⊆U ∧ EqOn g p O := by
  obtain ⟨r,hr,hr'⟩ := hc.exists_cthickening_subset_open hu hs
  let B := cthickening r K
  have hB : K⊆interior B := (self_subset_thickening hr _).trans (interior_maximal (thickening_subset_cthickening r _) isOpen_thickening)
  obtain ⟨χ,hχ,hh,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,X) (n:=⊤) hc.isClosed hB
  let g (x : X) := χ x • p x
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun x => ?_),interior {x | χ x=1}∩U,isOpen_interior.inter hu,?_,inter_subset_right,?_⟩
  · by_cases hx : x∈U
    · exact χ.contMDiff.contDiff.contDiffAt.smul (hp x hx)
    · apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds (fun hb => hx (hr' hb))] with y hy
      simp [g,hh y hy]
  · intro x hx
    exact ⟨mem_interior_iff_mem_nhds.mpr (hχ.filter_mono (nhds_le_nhdsSet hx)),hs hx⟩
  · intro x hx; change χ x • p x=p x; rw [show χ x=1 from interior_subset (s:={x | χ x=1}) hx.1,one_smul]

variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f h : ImmersedRegion d M N} {a b : MarkedAnnularEnd f} {c e : MarkedAnnularEnd h} {profile : MaterialTubeProfile}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

theorem InteriorCoreChart.extend {B : MaterialBridgeChart a b profile V} (C : InteriorCoreChart B) (h : ImmersedRegion d M N) :
    ∃ g : ℝ × V → Ambient d, ContDiff ℝ ∞ g ∧ ∃ O : Set (ℝ × V), IsOpen O ∧
      (∀ s∈Icc (0:ℝ) 1, (s,0)∈O) ∧ O⊆C.domain ∧ EqOn g (h.map ∘ C.eval) O ∧
      ∀ z∈O, (fderiv ℝ g z).IsInvertible := by
  let K := Icc (0:ℝ) 1 ×ˢ ({0}:Set V)
  have inside : K⊆C.domain := by rintro ⟨s,y⟩ ⟨hs,hy⟩; have h : y=0 := hy; subst y; exact C.core _ hs
  have hs := h.map.contMDiff.comp_contMDiffOn C.smooth
  obtain ⟨g,hg,O,hO,hKO,hOd,he⟩ := smooth_extension_at_compact (isCompact_Icc.prod isCompact_singleton)
    C.open_domain inside (h.map ∘ C.eval) (fun z hz => ((hs z hz).contMDiffAt (C.open_domain.mem_nhds hz)).contDiffAt)
  refine ⟨g,hg,O,hO,fun s hs => hKO ⟨hs,rfl⟩,hOd,he,fun z hz => ?_⟩
  have he' : g=ᶠ[𝓝 z] h.map ∘ C.eval := by filter_upwards [hO.mem_nhds hz] with y hy using he hy
  have dcomp := mfderiv_comp z (h.map.contMDiff.mdifferentiableAt (by simp))
    (((C.smooth _ (hOd hz)).contMDiffAt (C.open_domain.mem_nhds (hOd hz))).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at dcomp
  change fderiv ℝ (h.map ∘ C.eval) z=_ at dcomp
  have inj : Injective (fderiv ℝ g z) := by rw [he'.fderiv_eq,dcomp]; exact (h.differential_injective _).comp (C.regular z (hOd hz))
  obtain ⟨D,_⟩ := B.germs.regular 0 (by constructor <;> norm_num)
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ g z).toLinearMap inj D.toLinearEquiv.finrank_eq).toContinuousLinearEquiv,rfl⟩

/-- Compact control simultaneously handles the entire tube and both compact
incidence faces; each face can have its own two-sided neighborhood. -/
theorem MaterialBridgeChart.uniform_compression {B : MaterialBridgeChart a b profile V}
    (O L R : Set (ℝ × V)) (ho : IsOpen O) (hl : IsOpen L) (hr : IsOpen R)
    (hn : ∀ s∈Icc (0:ℝ) 1,(s,0)∈O) (hl₀ : 0∈L) (hr₁ : ((1,0):ℝ × V)∈R) :
    ∃ k : ℝ, 0<k ∧ k≤1 ∧
      (∀ j∈Icc (0:ℝ) k, MapsTo (compress j) (B.charts.chart '' B.pieces.tube) O) ∧
      MapsTo (compress k) (B.charts.chart '' (B.pieces.left∩B.pieces.tube)) L ∧
      MapsTo (compress k) (B.charts.chart '' (B.pieces.right∩B.pieces.tube)) R := by
  let S := B.pieces
  let φ := B.charts.chart
  have hht : ∀ x∈S.tube, (φ x).1∈Icc (0:ℝ) 1 := by
    intro x hx
    rcases B.faces.cover x hx with hx'|hx'|hx'
    · rw [(B.faces.near _ ⟨hx',hx⟩).2]; constructor <;> norm_num
    · rw [(B.faces.far _ ⟨hx',hx⟩).2]; constructor <;> norm_num
    · exact (B.full.width _ hx').1
  have get (T : Set M) (ht : IsCompact T) (ht' : T⊆S.tube) (U : Set (ℝ × V)) (hu : IsOpen U)
      (hu' : ∀ x∈T, ((φ x).1,0)∈U) : ∀ᶠ t : ℝ in 𝓝 0, MapsTo (compress t) (φ '' T) U := by
    have hc := ht.image_of_continuousOn (S.continuous_tube.mono ht')
    obtain ⟨A,D,hA,_,ha,hd,hAD⟩ := generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) hc
      (hu.preimage smooth_compress.continuous) (by rintro ⟨j,z⟩ ⟨rfl,y,hy,rfl⟩; simpa [compress] using hu' y hy)
    filter_upwards [hA.mem_nhds (ha (mem_singleton _))] with j hj z hz using hAD (a:=(j,z)) ⟨hj,hd hz⟩
  have h₀ := get _ S.closed_tube.isCompact Subset.rfl O ho (fun x hx => hn _ (hht _ hx))
  have h₁ := get _ (S.closed_left.inter S.closed_tube).isCompact inter_subset_right L hl
    (fun x hx => by change ((B.charts.chart x).1,0)∈L; rw [(B.faces.near x hx).2]; exact hl₀)
  have h₂ := get _ (S.closed_right.inter S.closed_tube).isCompact inter_subset_right R hr
    (fun x hx => by change ((B.charts.chart x).1,0)∈R; rw [(B.faces.far x hx).2]; exact hr₁)
  obtain ⟨r,hp,hball⟩ := Metric.mem_nhds_iff.mp ((h₀.and h₁).and h₂)
  let k := min 1 (r/2)
  have hk : 0<k := lt_min zero_lt_one (half_pos hp)
  have small (j : ℝ) (hj : j∈Icc (0:ℝ) k) : j∈Metric.ball 0 r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hj.1]; exact hj.2.trans_lt ((min_le_right ..).trans_lt (half_lt_self hp))
  exact ⟨k,hk,min_le_left ..,fun j hj => (hball (small j hj)).1.1,(hball (small k ⟨hk.le,le_rfl⟩)).1.2,
    (hball (small k ⟨hk.le,le_rfl⟩)).2⟩

end ExtendibilityPaper.SectionNine.BridgeFrame

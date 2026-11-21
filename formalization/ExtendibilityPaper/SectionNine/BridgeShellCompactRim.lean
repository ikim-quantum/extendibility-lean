import ExtendibilityPaper.SectionNine.BridgeShellRimDepth

/-! # The material strip near a compact bridge rim

There is one neighborhood of the entire marked rim and one signed width on
which the first-contact height describes the inner sphere. At positive
inward depth the actual material point lies in the closed annulus exactly
when its depth reaches the computed thickness. -/
noncomputable section
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
private theorem collar_annulus_germ {A : Set M} (hA : IsCompact A) (inj : InjOn p.f.map A)
    {F G : Set (Ambient d)} (shell : p.f.map '' A = F \ interior G) {n : N}
    (onA : b.inclusion n∈A) (inF : p.f.map (b.inclusion n)∈interior F) :
    ∀ᶠ z : N × ℝ in 𝓝 (n,0), z.2≤0 →
      (p.collar.chart (z.1,inwardHalf (-z.2))∈A ↔ rimOffset p z.1 z.2 ∉ interior G) := by
  obtain ⟨O,op,inc,unique⟩ := exists_open_injective_neighborhood p.f.map.contMDiff.continuous
    p.f.isLocallyInjective hA inj
  let a (z : N × ℝ) := (z.1,inwardHalf (-z.2))
  have ca : Continuous a := continuous_fst.prodMk (continuous_inwardHalf.comp continuous_snd.neg)
  have base : a (n,0)=(n,0) := by simp [a,inwardHalf_eq_zero]
  have inDom : a (n,0)∈p.collar.chart.source := by
    rw [p.collar.source_eq,base]
    exact p.positive
  have start : p.collar.chart (a (n,0))=b.inclusion n := by rw [base,p.collar.boundary_eq,p.boundary_eq]
  have localMap : ContinuousAt (p.collar.chart ∘ a) (n,0) :=
    (p.collar.chart.continuousAt inDom).comp ca.continuousAt
  have nbr := localMap.eventually (show O ∩ p.f.map ⁻¹' interior F ∈ 𝓝 ((p.collar.chart ∘ a) (n,0)) by
    change _ ∈ 𝓝 (p.collar.chart (a (n,0)))
    rw [start]
    exact (op.inter (isOpen_interior.preimage p.f.map.contMDiff.continuous)).mem_nhds ⟨inc onA,inF⟩)
  filter_upwards [nbr,(ca.tendsto (n,0)).eventually (p.collar.chart.open_source.mem_nhds inDom)] with z hz dom
  intro nonpos
  have point : p.f.map (p.collar.chart (a z))=rimOffset p z.1 z.2 := by
    rw [p.collar.normal_formula (a z) dom]
    simp [a,rimOffset,ImmersedRegion.collarParameter,max_eq_right (neg_nonneg.mpr nonpos)]
  rw [←point]
  constructor
  · intro hin
    exact (show p.f.map (p.collar.chart (a z))∈F \ interior G from shell ▸ mem_image_of_mem _ hin).2
  · intro hout
    obtain ⟨y,hy,eq⟩ := shell.symm ▸ (show p.f.map (p.collar.chart (a z))∈F \ interior G from
      ⟨interior_subset hz.2,hout⟩)
    change (p.collar.chart ∘ a) z∈A
    rw [←unique (inc hy) hz.1 eq]
    exact hy

/-- Simultaneous description on the entire compact contact set, in the
actual inward collar chart of the given bridge. -/
theorem compact_annulus_rim_normal_form {A : Set M} (hA : IsCompact A) (inj : InjOn p.f.map A)
    {F : Set (Ambient d)} (G : SmoothDiskEmbedding d) (shell : p.f.map '' A = F \ interior G.image)
    {s : ℝ} (tame : G.IsTameBoundary s) {D : Set N} (hD : IsCompact D)
    (onA : ∀ n∈D, b.inclusion n∈A) (inF : ∀ n∈D, p.f.map (b.inclusion n)∈interior F)
    (touch : ∀ n∈D, p.f.map (b.inclusion n)∈frontier G.image) :
    (∀ n∈D, rimHeight p G n=0 ∧ ContMDiffAt (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p G) n) ∧
    ∃ U : Set N, IsOpen U ∧ D ⊆ U ∧ ContMDiffOn (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p G) U ∧ ∃ ε : ℝ, 0 < ε ∧ ε < R ∧
      ∀ n∈U, -ε < rimHeight p G n ∧ rimHeight p G n≤0 ∧
        (∀ t : ℝ, |t|<ε →
          (rimOffset p n t∈G.image ↔ rimHeight p G n≤t) ∧
          (rimOffset p n t∈interior G.image ↔ rimHeight p G n<t) ∧
          (rimOffset p n t∈frontier G.image ↔ rimHeight p G n=t)) ∧
        (∀ t∈Ico 0 ε, p.collar.chart (n,inwardHalf t)∈A ↔ -rimHeight p G n≤t) := by
  let good (z : N × ℝ) := ((rimOffset p z.1 z.2∈G.image ↔ rimHeight p G z.1≤z.2) ∧
    (rimOffset p z.1 z.2∈interior G.image ↔ rimHeight p G z.1<z.2) ∧
    (rimOffset p z.1 z.2∈frontier G.image ↔ rimHeight p G z.1=z.2)) ∧
    (z.2≤0 → (p.collar.chart (z.1,inwardHalf (-z.2))∈A ↔ rimOffset p z.1 z.2∉interior G.image))
  have germ (n : N) (hn : n∈D) := rimHeight_germ p hA inj G shell (onA n hn) (inF n hn) tame (touch n hn)
  refine ⟨fun n hn => ⟨(germ n hn).1,(germ n hn).2.1.self_of_nhds⟩,?_⟩
  have cover : D ×ˢ {(0:ℝ)} ⊆ interior {z | good z} := by
    rintro ⟨n,t⟩ ⟨hn,ht⟩
    obtain rfl : t=0 := ht
    exact mem_interior_iff_mem_nhds.mpr ((germ n hn).2.2.and
      (collar_annulus_germ p hA inj shell (onA n hn) (inF n hn)))
  obtain ⟨U,J,op,oj,inc,hj,box⟩ := generalized_tube_lemma hD isCompact_singleton isOpen_interior cover
  obtain ⟨a,ha,band⟩ := Metric.mem_nhds_iff.mp (oj.mem_nhds (hj (mem_singleton (0:ℝ))))
  let ε := min a (R/2)
  have hε : 0<ε := lt_min ha (half_pos p.positive)
  let V := interior {n | -ε<rimHeight p G n ∧ ContMDiffAt (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p G) n}
  have DV : D ⊆ V := by
    intro n hn
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.Eventually.and _ (germ n hn).2.1
    exact (germ n hn).2.1.self_of_nhds.continuousAt.eventually
      (Ioi_mem_nhds (by rw [(germ n hn).1]; linarith : -ε<rimHeight p G n))
  have onV {n : N} (hn : n∈V) : -ε<rimHeight p G n ∧
      ContMDiffAt (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p G) n :=
    interior_subset (s:={n | -ε<rimHeight p G n ∧ ContMDiffAt (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p G) n}) hn
  refine ⟨U ∩ V,op.inter isOpen_interior,subset_inter inc DV,fun n hn => (onV hn.2).2.contMDiffWithinAt,ε,hε,
    (min_le_right a (R/2)).trans_lt (half_lt_self p.positive),?_⟩
  intro n hn
  have valid {t : ℝ} (ht : |t|<ε) : good (n,t) := by
    have mem : t∈ball (0:ℝ) a := by simpa [Real.dist_eq] using ht.trans_le (min_le_left a (R/2))
    exact interior_subset (s:={z | good z}) (box (Set.mk_mem_prod hn.1 (band mem)))
  refine ⟨(onV hn.2).1,neg_nonpos.mpr infDist_nonneg,fun t ht => (valid ht).1,?_⟩
  intro t ht
  have h := valid (t:= -t) (by simpa only [abs_neg,abs_of_nonneg ht.1] using ht.2)
  have k := (h.2 (neg_nonpos.mpr ht.1)).trans (not_congr h.1.2.1)
  simpa only [neg_neg,not_lt,neg_le,le_neg] using k

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.compact_annulus_rim_normal_form

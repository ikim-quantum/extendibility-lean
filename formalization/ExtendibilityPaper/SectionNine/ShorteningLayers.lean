import ExtendibilityPaper.SectionNine.ShorteningDisk

/-! Concatenation and physical placement of the parallel-surface layers.
The original physical region need only agree with the auxiliary disk ahead
of the cutoff. Material outside the active collar remains available. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.Retraction
open Set Metric Geometry Geometry.TameGrowth Geometry.MicroRecipe Hairpin

variable {d : ℕ} (F : SmoothDiskEmbedding (d+2)) (ν : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (hR : 0 < R)
variable (hinj : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))

theorem disk_layers {micro q : ℝ} (hcurv : F.toImmersedRegion.CurvatureBound ν R)
    (hscale : 512 ≤ R) (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (k : ℕ) (hk : advance d*k ≤ R/4) :
    ∃ C : Circuit (RoundBall.Boundary (d+2) × ℝ), C.length = k*depth d ∧
      C.Transforms {z | z.2 ≤ 0} (stage (axial F ν hR hinj) q (advance d) k) ∧
      ∀ L ∈ C, ∀ j, (∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        (L.gate j).image (diskPlacement F ν hR hinj) = cfg.toGate ∧
          ∃ b ∈ cfg.support, cfg.support ⊆ ball b 1) ∧
        ∀ z ∈ (L.gate j).support, |z.2| < R ∧ q ≤ diskPlacement F ν hR hinj z 0 := by
  induction k with
  | zero => exact ⟨[],by simp,by rw [stage_zero]; exact .nil _,by simp⟩
  | succ k ih =>
    have hc := advance_bounds d
    have hk' : advance d*k ≤ R/4 := by push_cast at hk; nlinarith
    obtain ⟨A,ha,hA,hgA⟩ := ih hk'
    obtain ⟨B,hb,hB,hgB⟩ := disk_pass F ν hR hinj (q := q) hcurv hscale hμ hμ' k hk'
    refine ⟨A++B,by simp [ha,hb,Nat.succ_mul],hA.append hB,?_⟩
    intro L hL j
    rcases List.mem_append.mp hL with h|h
    · exact hgA L h j
    · obtain ⟨hg,hs⟩ := hgB L h j
      refine ⟨hg,?_⟩
      intro z hz
      obtain ⟨hh,hx⟩ := hs z hz
      obtain ⟨hl,hu⟩ := abs_le.mp hh
      have hpos := mul_nonneg hc.1.le (Nat.cast_nonneg (α := ℝ) k)
      exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,by linarith [Nat.cast_nonneg (α := ℝ) k]⟩

def activeCollar (q : ℝ) : Set (RoundBall.Boundary (d+2) × ℝ) :=
  {z | |z.2| < R ∧ q ≤ diskPlacement F ν hR hinj z 0}

/-- A physical circuit from the actual starting region S. Only its forward
collar must agree with the capped template; the remaining source can be an
arbitrarily immersed or truncated continuation in ambient coordinates. -/
theorem physical_layers {micro q : ℝ} (hcurv : F.toImmersedRegion.CurvatureBound ν R)
    (hscale : 512 ≤ R) (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (k : ℕ) (hk : advance d*k ≤ R/4) (S : Set (Hairpin.Ambient d))
    (hS : ∀ x, q ≤ x 0 → (x ∈ F.image ↔ x ∈ S)) :
    let φ := diskPlacement F ν hR hinj
    let V := activeCollar F ν hR hinj q
    ∃ C : Circuit (Hairpin.Ambient d), C.length = k*depth d ∧
      C.Transforms S (φ '' (V ∩ stage (axial F ν hR hinj) q (advance d) k) ∪ (S \ φ '' V)) ∧
      ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        L.gate j = cfg.toGate ∧ (∃ b ∈ cfg.support, cfg.support ⊆ ball b 1) ∧
          ∀ x ∈ cfg.support, q ≤ x 0 := by
  let φ := diskPlacement F ν hR hinj
  let V := activeCollar F ν hR hinj q
  obtain ⟨C,hlen,hC,hg⟩ := disk_layers F ν hR hinj (q := q) hcurv hscale hμ hμ' k hk
  have hj : InjOn φ V := by
    apply (F.outwardNormal_normalTube_injOn ν hR hinj).mono
    exact fun z hz => ⟨trivial,abs_lt.mp hz.1⟩
  have hs : ∀ L ∈ C, ∀ j, (L.gate j).support ⊆ V := fun L hL j => (hg L hL j).2
  have hdis : ∀ L ∈ C, ∀ j, Disjoint (S \ φ '' V) (φ '' (L.gate j).support) :=
    fun L hL j => Set.disjoint_left.mpr (fun _ hx h => hx.2 (image_mono (hs L hL j) h))
  have hrun := hC.imageOn_union_untouched V φ hj hs hdis
  have he : φ '' (V ∩ {z | z.2 ≤ 0}) ∪ (S \ φ '' V) = S := by
    ext x
    constructor
    · rintro (⟨z,⟨hz,ht⟩,rfl⟩|h)
      · exact (hS _ hz.2).mp ((F.outwardNormal_mem_image_iff ν hR hinj z.1 hz.1).mpr ht)
      · exact h.1
    · intro hx
      by_cases hv : x ∈ φ '' V
      · obtain ⟨z,hz,rfl⟩ := hv
        exact Or.inl ⟨z,⟨hz,(F.outwardNormal_mem_image_iff ν hR hinj z.1 hz.1).mp ((hS _ hz.2).mpr hx)⟩,rfl⟩
      · exact Or.inr ⟨hx,hv⟩
  rw [he] at hrun
  refine ⟨C.imageOn V φ hj,(Circuit.imageOn_length ..).trans hlen,hrun,?_⟩
  apply Circuit.imageOn_gate_property C V φ hj hs (fun gate => ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
    gate = cfg.toGate ∧ (∃ b ∈ cfg.support, cfg.support ⊆ ball b 1) ∧ ∀ x ∈ cfg.support, q ≤ x 0)
  intro L hL j
  obtain ⟨⟨cfg,hcfg,he,hb⟩,hsupp⟩ := hg L hL j
  refine ⟨cfg,hcfg,he,hb,?_⟩
  intro x hx
  change x ∈ cfg.toGate.support at hx
  rw [←he] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  exact (hsupp z hz).2

end ExtendibilityPaper.SectionNine.Retraction

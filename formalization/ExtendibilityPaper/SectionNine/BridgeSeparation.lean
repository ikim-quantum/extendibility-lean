import ExtendibilityPaper.Geometry.TamePathAmplification
import ExtendibilityPaper.Geometry.TamePointMapExt
import Mathlib.Topology.ContinuousMap.Algebra

/-! Separation in Lemma 9.4. A deformation through disjoint *filled*
ends suffices for every distance bound met by both endpoints. One uniform
dilation carries the entire middle bridge, with the tube attachments fixed
in material coordinates. The two end stretches restore the original maps. -/
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSeparation
open _root_.ExtendibilityPaper.Geometry Geometry.TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable {b : SmoothBoundary d M N} {R ε δ : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]

/-- The immersion together with physical maps of the two entire fillings. -/
abbrev Placed (b : SmoothBoundary d M N) (R : ℝ) (X : Type*) [TopologicalSpace X] :=
  Point b R × (C(X, Ambient d) × C(X, Ambient d))

def clearance (z : Placed b R X) (δ : ℝ) : Prop := ∀ x y, δ ≤ dist (z.2.1 x) (z.2.2 y)

def scaled {Q : ℝ} (s : ℝ) (z : Placed b R X) (w : Placed b Q X) : Prop :=
  (∀ x, w.1.f.map x = s • z.1.f.map x) ∧
    (∀ x, w.2.1 x = s • z.2.1 x) ∧ (∀ x, w.2.2 x = s • z.2.2 x)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace X] [T2Space X] [Nonempty X] in
private theorem scaled_clearance {Q s : ℝ} {z : Placed b R X} {w : Placed b Q X}
    (h : scaled s z w) (hs : 0 ≤ s) (hz : clearance z δ) : clearance w (s*δ) := by
  intro x y
  rw [h.2.1, h.2.2, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (hz x y) hs

omit [T2Space X] in
private theorem positive_gap {z w : Placed b R X} (γ : Path z w)
    (h : ∀ t x y, (γ t).2.1 x ≠ (γ t).2.2 y) :
    ∃ η : ℝ, 0 < η ∧ ∀ t, clearance (γ t) η := by
  let q (u : unitInterval × X × X) := dist ((γ u.1).2.1 u.2.1) ((γ u.1).2.2 u.2.2)
  have ev : Continuous (fun v : C(X, Ambient d) × X => v.1 v.2) := continuous_eval
  have hc : Continuous q := by
    have hc₁ : Continuous (fun u : unitInterval × X × X => (γ u.1).2.1 u.2.1) :=
      ev.comp (((γ.continuous.comp continuous_fst).snd.fst).prodMk continuous_snd.fst)
    have hc₂ : Continuous (fun u : unitInterval × X × X => (γ u.1).2.2 u.2.2) :=
      ev.comp (((γ.continuous.comp continuous_fst).snd.snd).prodMk continuous_snd.snd)
    exact hc₁.dist hc₂
  obtain ⟨u, _, hu⟩ := (isCompact_univ : IsCompact (univ : Set (unitInterval × X × X))).exists_isMinOn Set.univ_nonempty hc.continuousOn
  refine ⟨q u, dist_pos.mpr (h u.1 u.2.1 u.2.2), ?_⟩
  intro t x y
  exact (isMinOn_iff.mp hu) (t,x,y) (mem_univ _)

private def stretch (z : Placed b R X) (k : ℝ) (hk : 1 ≤ k) :
    Path z (z.1.dilationAt k hk, k • z.2.1, k • z.2.2) where
  toFun t := (z.1.dilationPath k hk t,
    Point.dilationFactor k t • z.2.1, Point.dilationFactor k t • z.2.2)
  continuous_toFun := by
    have ht : Continuous (Point.dilationFactor k) := by unfold Point.dilationFactor; fun_prop
    exact (z.1.dilationPath k hk).continuous.prodMk
      ((ht.smul continuous_const).prodMk (ht.smul continuous_const))
  source' := by simp
  target' := by simp

omit [CompactSpace X] [T2Space X] [Nonempty X] in
private theorem stretch_scaled (z : Placed b R X) (k : ℝ) (hk : 1 ≤ k) (t : unitInterval) :
    scaled (Point.dilationFactor k t) z (stretch z k hk t) :=
  ⟨Point.dilationPath_map z.1 k hk t, fun _ => rfl, fun _ => rfl⟩

/-- Restore the prescribed tame radius and nonnegative endpoint clearance.
For zero clearance the two filled ends may overlap along the entire path.
Positive clearance requires only pointwise disjoint fillings in the middle. Every new slice is a simultaneous positive dilation
of an original slice, including the complete material immersion. -/
theorem preserve_clearance_with_scale (p q : Placed b R X) (hε : 0 < ε) (hεR : ε ≤ R)
    (γ : Path (p.1.restrictScale hε hεR, p.2) (q.1.restrictScale hε hεR, q.2))
    (hdis : 0 < δ → ∀ t x y, (γ t).2.1 x ≠ (γ t).2.2 y)
    (hδ : 0 ≤ δ) (hp : clearance p δ) (hq : clearance q δ) :
    ∃ Γ : Path p q, (∀ t, clearance (Γ t) δ) ∧
      ∀ t, ∃ s : unitInterval, ∃ k : ℝ, 1 ≤ k ∧ scaled k (γ s) (Γ t) ∧ (s=0 ∨ s=1 ∨ R ≤ k*ε) := by
  obtain ⟨k, hk, hlarge, hfar⟩ : ∃ k : ℝ, 1 ≤ k ∧ R ≤ k*ε ∧
      ∀ t x y, δ ≤ k * dist ((γ t).2.1 x) ((γ t).2.2 y) := by
    rcases eq_or_lt_of_le hδ with h | h
    · subst δ
      refine ⟨Point.amplifyFactor ε R, Point.one_le_amplifyFactor ε R,
        Point.le_amplifyFactor_mul hε R, fun _ _ _ => ?_⟩
      exact mul_nonneg (Point.amplifyFactor_pos ε R).le dist_nonneg
    · obtain ⟨η,hη,hgap⟩ := positive_gap γ (hdis h)
      let k := max (Point.amplifyFactor ε R) (δ/η)
      have hk : 1 ≤ k := (Point.one_le_amplifyFactor ε R).trans (le_max_left ..)
      have hlarge : R ≤ k*ε := (Point.le_amplifyFactor_mul hε R).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) hε.le)
      have hfar : δ ≤ k*η := (div_le_iff₀ hη).mp (le_max_right ..)
      exact ⟨k, hk, hlarge, fun t x y => hfar.trans
        (mul_le_mul_of_nonneg_left (hgap t x y) (zero_le_one.trans hk))⟩
  have hkpos : 0 < k := zero_lt_one.trans_le hk
  let L := LinearIsometryEquiv.refl ℝ (Ambient d)
  let amp (z : Placed b ε X) : Placed b R X :=
    ((z.1.similarity 0 k hkpos L).restrictScale p.1.positive hlarge, k • z.2.1, k • z.2.2)
  have hamp : Continuous amp :=
    ((Point.continuous_restrictScale p.1.positive hlarge).comp
      ((Point.continuous_similarity 0 k hkpos L).comp continuous_fst)).prodMk
      ((continuous_snd.fst.const_smul k).prodMk (continuous_snd.snd.const_smul k))
  have hscaled (z : Placed b ε X) : scaled k z (amp z) := by
    refine ⟨fun x => ?_, fun _ => rfl, fun _ => rfl⟩
    change 0 + k • L (z.1.f.map x) = _
    simp [L]
  have endpoint (z : Placed b R X) : (z.1.dilationAt k hk, k • z.2.1, k • z.2.2) =
      amp (z.1.restrictScale hε hεR, z.2) := by
    apply Prod.ext _ rfl
    exact Point.eq_of_map_eq _ _ (fun x => (Point.dilationAt_map z.1 k hk x).trans
      ((hscaled (z.1.restrictScale hε hεR, z.2)).1 x).symm)
  let mid := (γ.map hamp).cast (endpoint p) (endpoint q)
  let α := stretch p k hk
  let β := stretch q k hk
  let Γ := (α.trans mid).trans β.symm
  have in_range (z : Placed b R X) (hz : z ∈ range Γ) :
      clearance z δ ∧ ∃ s : unitInterval, ∃ a : ℝ, 1 ≤ a ∧ scaled a (γ s) z ∧ (s=0 ∨ s=1 ∨ R ≤ a*ε) := by
    rw [show range Γ = _ from Path.trans_range _ _, Path.trans_range, Path.symm_range] at hz
    have edge (v : Placed b R X) (hv : clearance v δ) (s : unitInterval)
        (hend : s=0 ∨ s=1) (he : γ s = (v.1.restrictScale hε hεR, v.2)) (t : unitInterval) :
        clearance (stretch v k hk t) δ ∧
          ∃ s' : unitInterval, ∃ a : ℝ, 1 ≤ a ∧ scaled a (γ s') (stretch v k hk t) ∧ (s'=0 ∨ s'=1 ∨ R ≤ a*ε) := by
      have ha := Point.one_le_dilationFactor k hk t
      have hs := stretch_scaled v k hk t
      refine ⟨fun x y => ?_, s, _, ha, ?_, hend.imp_right Or.inl⟩
      · exact (le_mul_of_one_le_left hδ ha).trans (scaled_clearance hs (zero_le_one.trans ha) hv x y)
      · rw [he]; exact hs
    rcases hz with (⟨t,rfl⟩ | ⟨t,rfl⟩) | ⟨t,rfl⟩
    · exact edge p hp 0 (Or.inl rfl) γ.source t
    · refine ⟨fun x y => ?_, t, k, hk, hscaled (γ t), Or.inr (Or.inr hlarge)⟩
      change δ ≤ dist (k • (γ t).2.1 x) (k • (γ t).2.2 y)
      simpa [dist_eq_norm, ← smul_sub, norm_smul, abs_of_pos hkpos] using hfar t x y
    · exact edge q hq 1 (Or.inr rfl) γ.target t
  exact ⟨Γ, fun t => (in_range _ (mem_range_self t)).1,
    fun t => (in_range _ (mem_range_self t)).2⟩

/-- Restore the endpoint tame scale and clearance while tracking the whole original immersion. -/
theorem preserve_clearance (p q : Placed b R X) (hε : 0 < ε) (hεR : ε ≤ R)
    (γ : Path (p.1.restrictScale hε hεR, p.2) (q.1.restrictScale hε hεR, q.2))
    (hdis : 0 < δ → ∀ t x y, (γ t).2.1 x ≠ (γ t).2.2 y)
    (hδ : 0 ≤ δ) (hp : clearance p δ) (hq : clearance q δ) :
    ∃ Γ : Path p q, (∀ t, clearance (Γ t) δ) ∧
      ∀ t, ∃ s : unitInterval, ∃ k : ℝ, 1 ≤ k ∧ scaled k (γ s) (Γ t) := by
  obtain ⟨Γ,hgap,htrack⟩ := preserve_clearance_with_scale p q hε hεR γ hdis hδ hp hq
  refine ⟨Γ,hgap,fun t => ?_⟩
  obtain ⟨s,k,hk,h,_⟩ := htrack t
  exact ⟨s,k,hk,h⟩

end ExtendibilityPaper.SectionNine.BridgeSeparation

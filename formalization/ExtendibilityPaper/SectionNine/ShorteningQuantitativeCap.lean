import ExtendibilityPaper.SectionNine.ShorteningQuantitativeCapTame
import ExtendibilityPaper.SectionNine.ShorteningQuantitativeCapStability
import ExtendibilityPaper.SectionNine.ShorteningExistence

/-! # The manuscript step divisor for the retraction of Lemma 9.9

The capped template is now explicit behind the circuit cutoff: on each
straight arm it is a rigid copy of a capped cylinder with explicit gradient
and Hessian bounds, and along the bend it is the exact tube. Its limiting
(infinite width) normalization is tame at `1/48` of the tube radius, and
tameness persists along the width family at every smaller scale. In physical
units the cap has reach `w/100`, for EVERY sufficiently large width `w`.
Consequently the integer step divisor can be taken in the manuscript
interval `256/c ≤ p ≤ 512/c`, with `c = advance d`. No reach is assumed. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Geometry.MicroRecipe Geometry.TameGrowth Hairpin Set Filter Metric FiniteSystem
  GeometricCircuitRecovery QuantitativeCap
open scoped Topology Manifold ContDiff

/-- The dimensional advance of one growth pass is at most `1/24576`. -/
theorem advance_le (d : ℕ) : advance d ≤ 1/24576 := by
  have hh := one_le_packingBound_thirtyTwo (d+2)
  have hm : 1 ≤ (depth d : ℝ) := by exact_mod_cast hh
  rw [advance,ImmersedRegion.localGrowth,scheduleGrowth_macroNetScale_eq]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The least integer step divisor lies in the manuscript interval. -/
theorem exists_manuscript_divisor (d : ℕ) :
    ∃ p : ℕ, 256 ≤ (p:ℝ)*advance d ∧ (p:ℝ)*advance d ≤ 512 ∧ 1200 ≤ (p:ℝ) := by
  have hc := advance_bounds d
  have hc' := advance_le d
  refine ⟨⌈256/advance d⌉₊,?_,?_,?_⟩
  · exact (div_le_iff₀ hc.1).mp (Nat.le_ceil _)
  · have h := (Nat.ceil_lt_add_one (show 0 ≤ 256/advance d from div_nonneg (by norm_num) hc.1.le)).le
    have h' := mul_le_mul_of_nonneg_right h hc.1.le
    rw [add_mul,div_mul_cancel₀ _ hc.1.ne',one_mul] at h'
    linarith
  · have h : (256:ℝ)/advance d ≤ ⌈256/advance d⌉₊ := Nat.le_ceil _
    have h2 : (256:ℝ)*24576 ≤ 256/advance d := by
      rw [le_div_iff₀ hc.1]
      nlinarith
    linarith

/-- Every width beyond four is attained by an explicit family parameter. -/
theorem inverseWidth_param {w : ℝ} (hw : 4 < w) : inverseWidth (2/√(w-4)) = 1/w := by
  have hpos : 0 < w-4 := by linarith
  have hsq : (2/√(w-4))^2 = 4/(w-4) := by
    rw [div_pow,Real.sq_sqrt hpos.le]
    norm_num
  unfold inverseWidth
  rw [hsq]
  field_simp
  ring

private theorem dilate_disk {d : ℕ} [NeZero d] (D : SmoothDiskEmbedding d)
    (ν : D.toImmersedRegion.UnitNormal) {R : ℝ} (c : Geometry.Ambient d) {s : ℝ} (hs : 0<s)
    (hc : D.toImmersedRegion.CurvatureBound ν R)
    (hi : InjOn (WorkingCollar.normalTube D.toImmersedRegion ν) (univ ×ˢ Icc (-R) R)) :
    ∃ (F : SmoothDiskEmbedding d) (n : F.toImmersedRegion.UnitNormal),
      F.image = (fun y => c+s • y) '' D.image ∧
      F.toImmersedRegion.CurvatureBound n (s*R) ∧
      InjOn (WorkingCollar.normalTube F.toImmersedRegion n) (univ ×ˢ Ioo (-(s*R)) (s*R)) := by
  let i := LinearIsometryEquiv.refl ℝ (Geometry.Ambient d)
  let f := D.toImmersedRegion.similarity c s hs i
  let F : SmoothDiskEmbedding d :=
    { map := f.map
      injective := (ambientSimilarity c s hs i).injective.comp D.injective
      differential_injective := f.differential_injective }
  refine ⟨F,D.toImmersedRegion.similarityNormal c s hs i ν,?_,
    D.toImmersedRegion.similarity_curvatureBound c s hs i hc,
    D.toImmersedRegion.similarity_normalTube_injOn c s hs i (hi.mono (prod_mono_right Ioo_subset_Icc_self))⟩
  exact range_comp (fun x : Geometry.Ambient d => c+s • x) D.map

/-- **Quantitative cap.** The bend-to-width ratio `K` depends only on the
dimension (and the requested lower bound), the integer step divisor lies in
the manuscript interval, and for every sufficiently large width there is a
smooth capped disk which agrees with the hairpin tube ahead of the cutoff
and has curvature and embedded normal strip at the explicit scale `w/100`. -/
theorem exists_tame_forward_cap_interval (d : ℕ) (lower : ℝ) :
    ∃ (K : ℝ) (p : ℕ), lower ≤ K ∧ 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧ (p:ℝ)*advance d ≤ 512 ∧
      ∃ W₀ : ℝ, ∀ w : ℝ, W₀ ≤ w →
        ∃ (F : SmoothDiskEmbedding (d+2)) (ν : F.toImmersedRegion.UnitNormal),
        64*(p:ℝ) ≤ w ∧ 512 ≤ w/100 ∧ 12*(w/p) ≤ w/100 ∧
        F.toImmersedRegion.CurvatureBound ν (w/100) ∧
        InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-(w/100)) (w/100)) ∧
        ∀ x, stripStart w (3*w+w/p)-2 ≤ x 0 →
          (x ∈ F.image ↔ x ∈ tube d (K*w) w p (advance d) (3*w+w/p)) := by
  obtain ⟨ρ₀,hρ₀,hthin⟩ := exists_thin d
  obtain ⟨p,hp₁,hp₂,hp₃⟩ := exists_manuscript_divisor d
  let c := advance d
  have hc := advance_bounds d
  let K := max (max 2 lower) (1/(2*ρ₀))
  have hK2 : 2 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hlower : lower ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK0 : 0 < K := by linarith
  let ρ := 1/(2*K)
  have hρ : 0 < ρ := by positivity
  have hρle : ρ ≤ ρ₀ := by
    have h1 : 1/(2*ρ₀) ≤ K := le_max_right _ _
    have h2 : 1 ≤ K*(2*ρ₀) := (div_le_iff₀ (by positivity)).mp h1
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h : Thin d ρ := hthin ρ hρ hρle
  have hsm := widthFactor_smooth K p c
  have hk (t : ℝ) : ContDiff ℝ ∞ (widthFactor K p c t) :=
    hsm.comp (f := fun s : ℝ => (t,s)) (by fun_prop)
  have hpos (t s : ℝ) : 0 < widthFactor K p c t s :=
    lt_of_lt_of_le (by norm_num) (widthFactor_bounds hc.1.le hc.2 K p t s).1
  have hle (t s : ℝ) : widthFactor K p c t s ≤ 1 := (widthFactor_bounds hc.1.le hc.2 K p t s).2
  let G (t : ℝ) : SmoothDiskEmbedding (d+2) := capDisk h (widthFactor K p c t) (hk t) (hpos t) (hle t)
  have hG0 : ∀ x, (G 0).map x = Hairpin.bendChart d 0 1 (radial d h.pos h.small x.val) := by
    intro x
    have he : widthFactor K p c 0 = fun _ => 1 := funext (widthFactor_zero K p c)
    rw [capDisk_map]
    congr 1
    rw [he]
    exact stretch_one _
  have htame : (G 0).IsTameBoundary (ρ/48) := limit_isTameBoundary h (G 0) hG0
  have hfam := capDisk_family_smooth h (fun t => widthFactor K p c t) hsm hk hpos hle
  have hstable := stable_radius_of_tame (G 0) htame (R := ρ/50) (by positivity)
    (by linarith) G rfl hfam
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hstable
  refine ⟨K,p,hlower,hK2,hp₁,hp₂,max (max (51200:ℝ) (64*(p:ℝ))) (5+4/ε^2),?_⟩
  intro w hw
  have hw₁ : (51200:ℝ) ≤ w := ((le_max_left _ _).trans (le_max_left _ _)).trans hw
  have hw₂ : 64*(p:ℝ) ≤ w := ((le_max_right _ _).trans (le_max_left _ _)).trans hw
  have hw₃ : 5+4/ε^2 ≤ w := (le_max_right _ _).trans hw
  have hw4 : 0 < w-4 := by linarith
  let t := 2/√(w-4)
  have he : inverseWidth t = 1/w := inverseWidth_param (by linarith)
  have htε : dist t 0 < ε := by
    have hsqrt : 0 < √(w-4) := Real.sqrt_pos.mpr hw4
    have ht0 : 0 < t := div_pos (by norm_num) hsqrt
    rw [Real.dist_eq,sub_zero,abs_of_pos ht0]
    have hlt : 4/ε^2 < w-4 := by linarith
    have h2 : (2/ε)^2 < w-4 := by rw [div_pow]; norm_num; exact hlt
    have h3 : 2/ε < √(w-4) := Real.lt_sqrt_of_sq_lt h2
    rw [div_lt_iff₀ hsqrt]
    have := (div_lt_iff₀ hε).mp h3
    linarith
  obtain ⟨hcurv,hinj⟩ := hball htε
  have hkw : 0 < K*w := mul_pos hK0 (by linarith)
  obtain ⟨F,ν,himage,hcF,hiF⟩ := dilate_disk (G t) _ (Hairpin.plane d (3*w+w/p) 0) hkw hcurv hinj
  have hsR : (K*w)*(ρ/50) = w/100 := by
    simp only [ρ]
    field_simp
    ring
  rw [hsR] at hcF hiF
  have hp0 : (0:ℝ) < p := by linarith
  refine ⟨F,ν,hw₂,by linarith,?_,hcF,hiF,?_⟩
  · rw [←mul_div_assoc,div_le_div_iff₀ hp0 (by norm_num)]
    nlinarith
  · intro x hx
    rw [himage]
    exact capDisk_forward h rfl (by linarith) (by linarith) hc.1.le t w (by linarith) he
      (hk t) (hpos t) (hle t) x hx

/-- Lemma 9.9 at unit microscopic scale with the manuscript step divisor,
at every sufficiently large width. -/
theorem exists_unit_shortening_interval (d : ℕ) (lower : ℝ) :
    ∃ (K : ℝ) (p : ℕ), lower ≤ K ∧ 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧ (p:ℝ)*advance d ≤ 512 ∧
      ∃ W₀ : ℝ, ∀ w : ℝ, W₀ ≤ w → 64*(p:ℝ) ≤ w ∧ ∀ micro : ℝ,
        0 < micro → micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) →
        UnitShortening d (K*w) w p micro := by
  obtain ⟨K,p,hlower,hK,hp,hp',W₀,hcap⟩ := exists_tame_forward_cap_interval d lower
  refine ⟨K,p,hlower,hK,hp,hp',W₀,?_⟩
  intro w hw
  obtain ⟨F,ν,hw',hR,hreach,hcurv,hinj,complete⟩ := hcap w hw
  refine ⟨hw',?_⟩
  intro micro hμ hμ'
  exact shortening_step_at_scale F ν (by linarith) hinj hcurv hR hreach hp hw'
    (by linarith : 3*w ≤ 3*w+w/p-w/p) hμ hμ' complete

/-- The shortening channels of Section 9 with the manuscript step divisor
`256/c ≤ p ≤ 512/c`, for every sufficiently large width and every arm length. -/
theorem exists_shortening_channels_interval (d : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧ (p:ℝ)*advance d ≤ 512 ∧
      ∃ W₀ : ℝ, ∀ w : ℝ, W₀ ≤ w → 64*(p:ℝ) ≤ w ∧
      ∀ (H : AmbientSpinSystem (Hairpin.Ambient d)) (g : GlobalState H.siteBasis)
        (micro : ℝ), MicroExtendible H g micro 1 → 0 < micro →
        micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) → ∀ n : ℕ, 2 ≤ n →
        let S := tube d (K*w) w p (advance d) (((n:ℝ)+1)*w)
        let Z := finalTube d (K*w) w (advance d)
        let D := Z ∩ {x | x 0 ≤ 5*w/4}
        ∃ (hS : Bornology.IsBounded S) (hZ : Bornology.IsBounded Z) (hD : Bornology.IsBounded D)
          (hi : D ⊆ S) (ho : D ⊆ Z) (Φ : QChannel (H.RegionBasis S hS) (H.RegionBasis Z hZ)),
          Φ.mapState (g.state (H.regionSites S hS)) = g.state (H.regionSites Z hZ) ∧
          ∀ ρ, (H.restriction hD hZ ho).mapState (Φ.mapState ρ) =
            (H.restriction hD hS hi).mapState ρ := by
  obtain ⟨K,p,_,hK,hp,hp',W₀,h⟩ := exists_unit_shortening_interval d 2
  refine ⟨K,p,hK,hp,hp',W₀,?_⟩
  intro w hw
  obtain ⟨hw',hstep⟩ := h w hw
  refine ⟨hw',?_⟩
  intro H g micro hg hμ hμ' n hn
  exact shortening_channel_of_step g hn hg hp hw' (hstep micro hμ hμ')

/-- Drop-in form of `exists_unit_shortening_above`, with the additional
manuscript upper bound on the step divisor. -/
theorem exists_unit_shortening_above_manuscript (d : ℕ) (lower : ℝ) :
    ∃ (K : ℝ) (p : ℕ), lower ≤ K ∧ 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧ (p:ℝ)*advance d ≤ 512 ∧
      ∀ W : ℝ, ∃ w : ℝ, W ≤ w ∧ 64*(p:ℝ) ≤ w ∧ ∀ micro : ℝ,
        0 < micro → micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) →
        UnitShortening d (K*w) w p micro := by
  obtain ⟨K,p,hlower,hK,hp,hp',W₀,h⟩ := exists_unit_shortening_interval d lower
  refine ⟨K,p,hlower,hK,hp,hp',fun W => ?_⟩
  obtain ⟨hw,hstep⟩ := h (max W W₀) (le_max_right _ _)
  exact ⟨max W W₀,le_max_left _ _,hw,hstep⟩

/-- Drop-in form of `exists_tame_forward_cap_above`, with the manuscript
upper bound on the step divisor and the explicit reach `w/100`. -/
theorem exists_tame_forward_cap_above_manuscript (d : ℕ) (lower : ℝ) :
    ∃ (K : ℝ) (p : ℕ), lower ≤ K ∧ 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧ (p:ℝ)*advance d ≤ 512 ∧
      ∀ W : ℝ, ∃ (w R : ℝ) (F : SmoothDiskEmbedding (d+2)) (ν : F.toImmersedRegion.UnitNormal),
        W ≤ w ∧ 64*(p:ℝ) ≤ w ∧ 512 ≤ R ∧ 12*(w/p) ≤ R ∧ R = w/100 ∧
        F.toImmersedRegion.CurvatureBound ν R ∧
        InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R) ∧
        ∀ x, stripStart w (3*w+w/p)-2 ≤ x 0 →
          (x ∈ F.image ↔ x ∈ tube d (K*w) w p (advance d) (3*w+w/p)) := by
  obtain ⟨K,p,hlower,hK,hp,hp',W₀,h⟩ := exists_tame_forward_cap_interval d lower
  refine ⟨K,p,hlower,hK,hp,hp',fun W => ?_⟩
  obtain ⟨F,ν,hw,hR,hreach,hcurv,hinj,complete⟩ := h (max W W₀) (le_max_right _ _)
  exact ⟨max W W₀,max W W₀/100,F,ν,le_max_left _ _,hw,hR,hreach,rfl,hcurv,hinj,complete⟩

end ExtendibilityPaper.SectionNine.Retraction

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.Retraction.exists_tame_forward_cap_interval,
      ``ExtendibilityPaper.SectionNine.Retraction.exists_unit_shortening_interval,
      ``ExtendibilityPaper.SectionNine.Retraction.exists_shortening_channels_interval,
      ``ExtendibilityPaper.SectionNine.Retraction.exists_unit_shortening_above_manuscript,
      ``ExtendibilityPaper.SectionNine.Retraction.exists_tame_forward_cap_above_manuscript] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

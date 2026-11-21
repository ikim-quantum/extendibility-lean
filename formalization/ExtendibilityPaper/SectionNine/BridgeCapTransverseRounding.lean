import ExtendibilityPaper.SectionNine.BridgeCapRoundedDiskRecognition
import ExtendibilityPaper.Geometry.SmoothStarRadialBoundary

/-! Derive the two seam profiles from the actual boundary. Only the
radial derivative on the zero level enters the crossing argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "E" => Ambient m
local notation "P" => ℝ × E

/-- The capped body is a disk if the rounded boundary is outward transverse
to the physical transverse rays in the two seam bands. Compactness is imposed
on the body, and the defining function is only used on those bands. -/
theorem disk_of_transverse_seam_rounding (Ω : Set P) (compact : IsCompact Ω) {δ : ℝ}
    (hd : 0<δ) (small : δ≤1/4)
    (outside : ∀ t x, δ≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m))
    (Φ : P → ℝ) (smooth : ∀ t x, abs (|t|-3)<2*δ → ContDiffAt ℝ ∞ Φ (t,x))
    (section_mem : ∀ t x, abs (|t|-3)<2*δ → ((t,x)∈Ω ↔ Φ (t,x)≤0))
    (center : ∀ t, abs (|t|-3)<2*δ → Φ (t,0)<0)
    (outward : ∀ t x, abs (|t|-3)<2*δ → Φ (t,x)=0 →
      0 < fderiv ℝ (fun y => Φ (t,y)) x x) :
    ∃ (D : Ambient (m+1) ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1=Ω ∧ (∀ t x, δ≤abs (|t|-3) → H (t,x)=(t,x)) ∧
      (∃ η : ℝ, 0<η ∧ ∀ t x, ‖x‖≤η → H (t,x)=(t,x)) ∧
      ∀ t x, δ≤abs (|t|-3) → ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m) := by
  classical
  let I := {t : ℝ | abs (|t|-3)<2*δ}
  have openI : IsOpen I := isOpen_lt ((continuous_abs.sub continuous_const).abs) continuous_const
  let f (t : ℝ) (x : E) := Φ (t,x)
  have sf (t : ℝ) (ht : t∈I) : ContDiff ℝ ∞ (f t) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (smooth t x ht).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have comp (t : ℝ) (ht : t∈I) : IsCompact {x | f t x≤0} := by
    let K := Ω ∩ (Prod.fst ⁻¹' {t})
    have ck : IsCompact K := compact.inter_right (isClosed_singleton.preimage continuous_fst)
    have same : Prod.snd '' K = {x | f t x≤0} := by
      ext x
      constructor
      · rintro ⟨⟨u,y⟩,⟨inside,eq⟩,rfl⟩
        change u=t at eq
        subst u
        exact (section_mem _ _ ht).mp inside
      · intro h
        exact ⟨(t,x),⟨(section_mem _ _ ht).mpr h,rfl⟩,rfl⟩
    rw [←same]; exact ck.image continuous_snd
  let G (p : P) := if h : p.1∈I then
    SmoothStarRadialBoundary.radius (sf p.1 h) (comp p.1 h) (center p.1 h)
      (fun x => outward p.1 x h) p.2 else 0
  have value {p : P} (h : p.1∈I) : G p = SmoothStarRadialBoundary.radius
      (sf p.1 h) (comp p.1 h) (center p.1 h) (fun x => outward p.1 x h) p.2 := dite_eq_left h
  have positive {p : P} (hp : p.1∈I) (v : p.2≠0) : 0<G p := by
    rw [value hp]; exact SmoothStarRadialBoundary.radius_pos _ _ _ _ v
  have root {p : P} (hp : p.1∈I) (v : p.2≠0) : f p.1 (G p • p.2)=0 := by
    rw [value hp]; exact SmoothStarRadialBoundary.radius_mem_level _ _ _ _ v
  have unique {p : P} (hp : p.1∈I) (v : p.2≠0) {r : ℝ} (hr : 0<r) (zero : f p.1 (r • p.2)=0) :
      r=G p := by rw [value hp]; exact SmoothStarRadialBoundary.radius_unique _ _ _ _ v hr zero
  have sG (p : P) (hp : p.1∈I) (v : p.2≠0) : ContDiffAt ℝ ∞ G p := by
    let r := G p
    let F (z : P × ℝ) := Φ (z.1.1,z.2 • z.1.2)
    let z : P × ℝ := (p,r)
    have hF : ContDiffAt ℝ ∞ F z := (smooth _ _ hp).comp z
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.smul contDiffAt_fst.snd))
    let L := fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ P ℝ
    let a := fderiv ℝ (f p.1) (r • p.2) p.2
    have ar : 0<r*a := by
      have hh := outward _ _ hp (root hp v)
      simpa only [map_smul,smul_eq_mul] using hh
    have ha : 0<a := (mul_pos_iff_of_pos_left (positive hp v)).mp ar
    have d₁ : HasFDerivAt (fun s : ℝ => F (p,s)) L r :=
      (hF.differentiableAt (by simp)).hasFDerivAt.comp r (hasFDerivAt_prodMk_right (𝕜:=ℝ) p r)
    have d₂ : HasDerivAt (fun s : ℝ => F (p,s)) a r := by
      simpa only [Function.comp_def,id_eq,one_smul] using
        (((sf _ hp).differentiable (by simp) (r • p.2)).hasFDerivAt.comp_hasDerivAt r
          ((hasDerivAt_id r).smul_const p.2))
    have hL : L = a • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simpa using d₁.hasDerivAt.unique d₂
    have inv : L.IsInvertible := by
      apply ContinuousLinearMap.IsInvertible.of_inverse (g:=a⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      · ext; simp [hL,smul_smul,ha.ne']
      · ext; simp [hL,smul_smul,ha.ne']
    let ψ := hF.implicitFunction (by simp) inv
    have psi : ContDiffAt ℝ ∞ ψ p := hF.contDiffAt_implicitFunction (by simp) inv
    have base : ψ p=r := hF.implicitFunction_apply_self (by simp) inv
    have nb : ∀ᶠ q in 𝓝 p, 0<ψ q :=
      psi.continuousAt.eventually (Ioi_mem_nhds (by rw [base]; exact positive hp v))
    apply psi.congr_of_eventuallyEq
    filter_upwards [nb,hF.eventually_apply_implicitFunction (by simp) inv,
      (openI.preimage continuous_fst).mem_nhds hp,
      (isOpen_compl_singleton.preimage (continuous_snd : Continuous (Prod.snd : P → E))).mem_nhds v]
      with q pos eq ht hv
    exact (unique ht hv pos (eq.trans (root hp v))).symm
  apply disk_of_local_seam_profiles Ω hd small outside G
  · intro t v ht hv
    exact sG (t,v) ht (norm_ne_zero_iff.mp (hv ▸ one_ne_zero))
  · intro t v ht hv
    exact positive ht (norm_ne_zero_iff.mp (hv ▸ one_ne_zero))
  · intro t v r ht hv hr
    rw [section_mem _ _ ht,value (p:=(t,v)) ht]
    exact SmoothStarRadialBoundary.ray_mem_sublevel_iff (sf t ht) (comp t ht) (center t ht)
      (fun x => outward t x ht) (norm_ne_zero_iff.mp (hv ▸ one_ne_zero)) hr

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

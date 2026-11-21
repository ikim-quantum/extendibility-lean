import ExtendibilityPaper.SectionNine.ShorteningClearance
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistance

/-! The shortening circuit on the actual hairpin tube. A single forward
completion by a closed smooth disk, with the stated normal reach and
curvature, suffices. The evolving layers and all target cover/erosion tests
are deduced from this initial completion. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.Retraction
open Set Metric Geometry Geometry.TameGrowth Geometry.MicroRecipe Hairpin

variable {d : ℕ} (F : SmoothDiskEmbedding (d+2)) (ν : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (hR : 0 < R)
variable (hinj : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))

private theorem kept_old {r w p len : ℝ} (hp : 256 ≤ p) (hw : 64*p ≤ w) (hlen : 3*w ≤ len)
    (complete : ∀ x, stripStart w len-2 ≤ x 0 → (x ∈ F.image ↔ x ∈ tube d r w p (advance d) len))
    (z : RoundBall.Boundary (d+2) × ℝ) (hv : |z.2| < R)
    (hx : diskPlacement F ν hR hinj z ∈ tube d r w p (advance d) (len-w/p)) (ht : z.2 ≤ 0) :
    z ∈ baseKept (axial F ν hR hinj) (stripStart w len) (advance d) := by
  let x := diskPlacement F ν hR hinj z
  let a := F.boundaryMap z.1
  let q := stripStart w len
  let c := advance d
  have hc := advance_bounds d
  refine ⟨ht,?_⟩
  by_contra! h
  obtain ⟨ht',hl,hu⟩ := h
  have ha : axial F ν hR hinj z.1 0 = a 0 := by unfold axial label; rw [zero_smul,add_zero]
  rw [ha] at hl hu
  have hdist : dist x a = |z.2| := F.toImmersedRegion.normalTube_dist (F.outwardNormal ν hR hinj) z.1 z.2
  have hclose : dist x a < c/6 := by rw [hdist,abs_of_nonpos ht]; linarith
  obtain ⟨hl',hu'⟩ := abs_lt.mp ((coordinate_clearance d x a 0).trans_lt hclose)
  have hlo : q-1 ≤ x 0 := by dsimp [q,c] at *; linarith
  have hhi : x 0 ≤ q+8 := by dsimp [q,c] at *; linarith
  have hb := target_ball_in_old hc.1 hc.2 hp hw hlen hx hlo hhi
  have hbF : ball x (c/4) ⊆ F.image := by
    intro y hy
    have hd : dist y x < c/4 := hy
    have hay := (abs_lt.mp ((coordinate_clearance d y x 0).trans_lt hd)).1
    exact (complete y (by change q-2 ≤ y 0; dsimp [c] at hd; linarith)).mpr (hb hy)
  have haB : a ∈ ball x (c/4) := by
    change dist a x < c/4
    rw [dist_comm]
    linarith [show 0<c from hc.1]
  have haI := (interior_maximal hbF isOpen_ball) haB
  have haF : a ∈ frontier F.image := F.boundaryMap_range_eq_frontier ▸ ⟨z.1,rfl⟩
  exact haF.2 haI

private theorem new_in_stage {r w p len : ℝ} (hp : 256 ≤ p*advance d) (hw : 1024 ≤ w)
    (hτR : w/p < R) (hlen : 3*w ≤ len)
    (complete : ∀ x, stripStart w len-2 ≤ x 0 → (x ∈ F.image ↔ x ∈ tube d r w p (advance d) len))
    {x : Hairpin.Ambient d} (hx : x ∈ tube d r w p (advance d) (len-w/p))
    (hnot : x ∉ tube d r w p (advance d) len) :
    let k := layerCount w p (advance d)
    x ∈ diskPlacement F ν hR hinj ''
      (activeCollar F ν hR hinj (stripStart w len) ∩ stage (axial F ν hR hinj) (stripStart w len) (advance d) k) := by
  let c := advance d
  let q := stripStart w len
  let k := layerCount w p c
  let τ := w/p
  have hc := advance_bounds d
  have hp₀ : 0<p := lt_of_not_ge fun h => by nlinarith [mul_nonpos_of_nonpos_of_nonneg h hc.1.le]
  have hw₀ : 0<w := by linarith
  have hτ : 0<τ := div_pos hw₀ hp₀
  obtain ⟨hxax,hy⟩ := outside_target_translates hw₀ hp₀ hc.1.le hx hnot
  have hfar : q+8*(k:ℝ)+c*(k:ℝ)+2*τ ≤ len := far_strip hc.1 hc.2 hp hw
  have hpos := mul_nonneg hc.1.le (Nat.cast_nonneg (α := ℝ) k)
  have hqx : q ≤ x 0 := by change len-τ ≤ x 0 at hxax; dsimp [c] at hfar; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hf : x ∉ F.image := fun h => hnot ((complete x (by change q-2 ≤ x 0; linarith)).mp h)
  have hyF : shift d τ x ∈ F.image := (complete _ (by
    change q-2 ≤ (plane d τ 0) 0+x 0; rw [plane_zero]; linarith)).mpr hy
  have hdist : dist x (shift d τ x) = τ := by
    simp [shift,dist_eq_norm,plane,norm_smul,abs_of_pos hτ]
  have hfr : infDist x (frontier F.image) ≤ τ := by
    rw [infDist_frontier_eq_of_not_mem_interior F.isCompact_image (fun h => hf (interior_subset h))]
    exact (infDist_le_dist_of_mem hyF).trans hdist.le
  have hyR : x ∈ thickening R (range F.boundaryMap) := by
    let b : RoundBall.Boundary (d+2) := ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩
    apply (mem_thickening_iff_infDist_lt (show (range F.boundaryMap).Nonempty from ⟨F.boundaryMap b,b,rfl⟩)).mpr
    rw [F.boundaryMap_range_eq_frontier]
    exact hfr.trans_lt hτR
  let n := F.outwardNormal ν hR hinj
  let hn := F.outwardNormal_normalTube_injOn ν hR hinj
  let z := F.toImmersedRegion.normalTubeCoordinates n hn ⟨x,hyR⟩
  have hz : diskPlacement F ν hR hinj z.val = x := F.toImmersedRegion.normalTubeCoordinates_right n hn ⟨x,hyR⟩
  have htR : |z.val.2| < R := abs_lt.mpr z.property.2
  have hε : |z.val.2| ≤ τ := by
    have he := F.abs_outwardSignedDistance ν hR hinj hyR
    have hh := F.outwardSignedDistance_normalRay ν hR hinj z.val.1 z.val.2 htR
    change F.outwardSignedDistance ν hR hinj (diskPlacement F ν hR hinj z.val) = _ at hh
    rw [hz] at hh
    exact hh ▸ he.trans_le hfr
  refine ⟨z.val,⟨⟨htR,hz ▸ hqx⟩,Or.inr ⟨?_,?_⟩⟩,hz⟩
  · change z.val.2 ≤ c*k
    exact ((abs_le.mp hε).2.trans (by linarith : τ ≤ 2*τ)).trans (layer_separation hc.1 hc.2 hp hw len).1
  · change q+8*k ≤ axial F ν hR hinj z.val.1 (c*k)
    have he : axial F ν hR hinj z.val.1 z.val.2 = x 0 := congrArg (fun y : Hairpin.Ambient d => y 0) hz
    have hl := (abs_le.mp (axial_lipschitz F ν hR hinj z.val.1 z.val.2 (c*k))).2
    rw [he] at hl
    have hab : |z.val.2-c*k| ≤ τ+c*k := by
      have h := abs_sub z.val.2 (c*k)
      rw [abs_of_nonneg hpos] at h
      linarith
    change len-τ ≤ x 0 at hxax
    linarith

include hR hinj in
/-- Lemma 9.9 at r₁=1 from an initial, forward-agreeing smooth cap. Every
gate is a standard scheduled configuration supported beyond λ−w/2. -/
theorem shortening_step_at_scale {r w p len micro : ℝ} (hcurv : F.toImmersedRegion.CurvatureBound ν R)
    (hscale : 512 ≤ R) (hreach : 12*(w/p) ≤ R) (hp : 256 ≤ p*advance d) (hw : 64*p ≤ w) (hlen : 3*w ≤ len-w/p)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (complete : ∀ x, stripStart w len-2 ≤ x 0 → (x ∈ F.image ↔ x ∈ tube d r w p (advance d) len)) :
    let k := layerCount w p (advance d)
    ∃ C : Circuit (Hairpin.Ambient d), C.length = k*depth d ∧
      C.Transforms (tube d r w p (advance d) len) (tube d r w p (advance d) (len-w/p)) ∧
      ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1, L.gate j = cfg.toGate ∧
        (∃ b ∈ cfg.support, cfg.support ⊆ ball b 1) ∧ ∀ x ∈ cfg.support, len-w/2 ≤ x 0 := by
  let k := layerCount w p (advance d)
  have hc := advance_bounds d
  have hp₀ : 0<p := lt_of_not_ge fun h => by nlinarith [mul_nonpos_of_nonpos_of_nonneg h hc.1.le]
  have hp' : 256 ≤ p := by nlinarith [mul_nonneg hp₀.le (sub_nonneg.mpr hc.2)]
  have hw' : 1024 ≤ w := by linarith
  have hτ : 0 < w/p := div_pos (by linarith) hp₀
  have hτR : w/p < R := by linarith
  have hk := layer_separation hc.1 hc.2 hp hw' len
  have hk' : advance d*k ≤ R/4 := by
    have hbound : (k:ℝ) ≤ 2*(w/p)/(advance d)+1 :=
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hτ.le) hc.1.le)).le
    have hh := mul_le_mul_of_nonneg_left hbound hc.1.le
    rw [mul_add,←mul_div_assoc,mul_div_cancel_left₀ _ hc.1.ne',mul_one] at hh
    have hlo : 1 ≤ w/p := (le_div_iff₀ hp₀).mpr (by linarith)
    linarith
  obtain ⟨C,hlen',hC,hgate⟩ := physical_layers F ν hR hinj hcurv hscale hμ hμ' k hk'
    (tube d r w p (advance d) len) (fun x hx => complete x (by linarith : stripStart w len-2 ≤ x 0))
  have hne : C ≠ [] := by
    intro he
    have hkp : 0 < k := by
      by_contra! h; have hh : k = 0 := by omega
      have hb : 2*(w/p) ≤ advance d*(k:ℝ) := hk.1
      rw [hh] at hb; simp at hb; linarith
    have hpD := Nat.mul_pos hkp (one_le_packingBound_thirtyTwo (d+2))
    exact (Nat.ne_of_gt hpD) (by simpa [he] using hlen'.symm)
  refine ⟨C,hlen',hC.mono_target hne ?_,?_⟩
  · intro x hx
    by_cases ho : x ∈ tube d r w p (advance d) len
    · by_cases hv : x ∈ diskPlacement F ν hR hinj '' activeCollar F ν hR hinj (stripStart w len)
      · obtain ⟨z,hz,rfl⟩ := hv
        have ht := (F.outwardNormal_mem_image_iff ν hR hinj z.1 hz.1).mp
          ((complete _ (by linarith [hz.2] : stripStart w len-2 ≤ diskPlacement F ν hR hinj z 0)).mpr ho)
        exact Or.inl ⟨z,⟨hz,Or.inl (kept_old F ν hR hinj hp' hw (by linarith) complete z hz.1 hx ht)⟩,rfl⟩
      · exact Or.inr ⟨ho,hv⟩
    · exact Or.inl (new_in_stage F ν hR hinj hp hw' hτR (by linarith) complete hx ho)
  · intro L hL j
    obtain ⟨cfg,hcfg,he,hb,hs⟩ := hgate L hL j
    refine ⟨cfg,hcfg,he,hb,fun x hx => ?_⟩
    have hh := hs x hx
    unfold stripStart at hh
    linarith

include hR hinj in
/-- The manuscript's fixed-width formulation. -/
theorem shortening_step {r w p len micro : ℝ} (hcurv : F.toImmersedRegion.CurvatureBound ν R)
    (hreach : w/10 ≤ R) (hp : 256 ≤ p*advance d) (hw : 64*p ≤ w) (hlen : 3*w ≤ len-w/p)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (complete : ∀ x, stripStart w len-2 ≤ x 0 → (x ∈ F.image ↔ x ∈ tube d r w p (advance d) len)) :
    let k := layerCount w p (advance d)
    ∃ C : Circuit (Hairpin.Ambient d), C.length = k*depth d ∧
      C.Transforms (tube d r w p (advance d) len) (tube d r w p (advance d) (len-w/p)) ∧
      ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1, L.gate j = cfg.toGate ∧
        (∃ b ∈ cfg.support, cfg.support ⊆ ball b 1) ∧ ∀ x ∈ cfg.support, len-w/2 ≤ x 0 := by
  have hc := advance_bounds d
  have hp₀ : 0<p := lt_of_not_ge fun h => by nlinarith [mul_nonpos_of_nonpos_of_nonneg h hc.1.le]
  have hp' : 256 ≤ p := by nlinarith [mul_nonneg hp₀.le (sub_nonneg.mpr hc.2)]
  have hw' : 0 ≤ w := by linarith
  have hτ : w/p ≤ w/256 := (div_le_div_iff₀ hp₀ (by norm_num)).mpr
    (by nlinarith [mul_nonneg hw' (sub_nonneg.mpr hp')])
  exact shortening_step_at_scale F ν hR hinj hcurv (by linarith) (by linarith)
    hp hw hlen hμ hμ' complete

end ExtendibilityPaper.SectionNine.Retraction

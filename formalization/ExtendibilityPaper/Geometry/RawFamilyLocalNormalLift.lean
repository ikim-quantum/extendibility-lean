import ExtendibilityPaper.Geometry.HalfSpaceLocalInverse
import ExtendibilityPaper.Geometry.RawFamilyLocalNormalCoordinates

/-! Local normal-ray lifts from raw immersion data and one reference source
collar. The inverse and its inward-side membership are constructed, rather
than included in a collar hypothesis for the new immersion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped NNReal ContDiff Manifold

namespace ExtendibilityPaper.Geometry.HalfSpaceLocalInverse

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]

/-- A single actual inverse lifts a continuous family of inward rays over
nearby boundary parameters. Its values can be confined to any prescribed
relative neighborhood in the source half-space. -/
theorem exists_continuous_inward_ray_family
    {f : E→F} (ℓ : E→L[ℝ]ℝ) (x : E)
    (hf : ContDiffWithinAt ℝ 1 f (halfSpace ℓ x) x)
    (A : E≃L[ℝ]F)
    (hA : HasFDerivWithinAt f (A : E→L[ℝ]F) (halfSpace ℓ x) x)
    (p₀ : P) (β : P→E) (B w : P→F)
    (hβ : ContinuousAt β p₀) (hβ₀ : β p₀=x)
    (hdepth : ∀ᶠ p in 𝓝 p₀, ℓ (β p-x)=0)
    (hB : Continuous B) (hw : Continuous w)
    (hboundary : ∀ᶠ p in 𝓝 p₀, f (β p)=B p)
    (hwin : 0<ℓ (A.symm (w p₀))) (V : Set E) (hV : V∈𝓝[halfSpace ℓ x] x) :
    ∃ (H : E≃ₜF) (U : Set P) (ε : ℝ), IsOpen U ∧ p₀∈U ∧ 0<ε ∧
      Continuous (fun p : P×ℝ => H.symm (B p.1+p.2 • w p.1)) ∧
      (∀ p∈U, H.symm (B p)=β p) ∧
      ∀ p∈U, ∀ t∈Ico 0 ε,
        H.symm (B p+t • w p)∈V ∩ halfSpace ℓ x ∧
        f (H.symm (B p+t • w p))=B p+t • w p ∧
        (0<t → 0<ℓ (H.symm (B p+t • w p)-x)) := by
  obtain ⟨H,r,c,hr,hc,hchalf,hcv,hagree,hcone⟩ :=
    exists_halfSpace_inward_inverse ℓ x hf A hA (w p₀) hwin
  have hconeNear : ∀ᶠ p in 𝓝 p₀,
      2*‖ℓ‖*(c:ℝ)*‖A.symm (w p)‖<ℓ (A.symm (w p)) := by
    apply (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hcv
  let K : ℝ := ‖A.symm (w p₀)‖+1
  have hK : 0<K := by dsimp [K]; positivity
  have hbound : ∀ᶠ p in 𝓝 p₀, ‖A.symm (w p)‖<K :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by dsimp [K]; linarith)
  have hbase : ∀ᶠ p in 𝓝 p₀, β p∈ball x r := by
    apply hβ.eventually
    rw [hβ₀]
    exact ball_mem_nhds x hr
  let good : Set P := {p | β p∈ball x r ∧ ℓ (β p-x)=0 ∧ f (β p)=B p ∧
    2*‖ℓ‖*(c:ℝ)*‖A.symm (w p)‖<ℓ (A.symm (w p)) ∧ ‖A.symm (w p)‖<K}
  have hgood : good∈𝓝 p₀ := hbase.and (hdepth.and (hboundary.and (hconeNear.and hbound)))
  obtain ⟨U₀,hU₀sub,hU₀open,hpU₀⟩ := mem_nhds_iff.mp hgood
  have hxhalf : x∈halfSpace ℓ x := by simp [halfSpace]
  have hHx : H x=B p₀ := by
    have hb₀ := mem_of_mem_nhds hboundary
    change f (β p₀)=B p₀ at hb₀
    rw [hβ₀] at hb₀
    exact (hagree ⟨mem_ball_self hr,hxhalf⟩).symm.trans hb₀
  let J : P×ℝ→E := fun p => H.symm (B p.1+p.2 • w p.1)
  have hJ : Continuous J := H.symm.continuous.comp
    ((hB.comp continuous_fst).add (continuous_snd.smul (hw.comp continuous_fst)))
  have hJ₀ : J (p₀,0)=x := by simp [J,←hHx]
  obtain ⟨a,ha,hballV⟩ := mem_nhdsWithin_iff.mp hV
  have hJball : J ⁻¹' ball x a ∈ 𝓝 (p₀,(0:ℝ)) := by
    apply hJ.continuousAt.preimage_mem_nhds
    rw [hJ₀]
    exact ball_mem_nhds x ha
  obtain ⟨U₁,T,hU₁open,hpU₁,hTopen,hzeroT,hUT⟩ := mem_nhds_prod_iff'.mp hJball
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp (hTopen.mem_nhds hzeroT)
  let ε : ℝ := min δ (r/(2*K))
  have hε : 0<ε := lt_min hδ (div_pos hr (by positivity))
  refine ⟨H,U₀∩U₁,ε,hU₀open.inter hU₁open,⟨hpU₀,hpU₁⟩,hε,hJ,?_,?_⟩
  · intro p hp
    obtain ⟨hpbase,hpdepth,hpeq,_,_⟩ := hU₀sub hp.1
    have hps : β p∈halfSpace ℓ x := hpdepth.ge
    rw [←hpeq,hagree ⟨hpbase,hps⟩,H.symm_apply_apply]
  · intro p hp t ht
    obtain ⟨hpbase,hpdepth,hpeq,hpcone,hpnorm⟩ := hU₀sub hp.1
    have hsize : 2*t*‖A.symm (w p)‖≤r := by
      have hte : t≤r/(2*K) := ht.2.le.trans (min_le_right _ _)
      have htmul := (le_div_iff₀ (by positivity : 0<2*K)).mp hte
      have hnorm := mul_le_mul_of_nonneg_left hpnorm.le
        (mul_nonneg (by norm_num : (0:ℝ)≤2) ht.1)
      nlinarith
    obtain ⟨hsource,heq,hpositive⟩ := hcone (β p) hpbase hpdepth (w p) hpcone t ht.1 hsize
    rw [hpeq] at hsource heq hpositive
    have htδ : t∈ball (0:ℝ) δ := by
      rw [mem_ball,dist_zero_right,Real.norm_of_nonneg ht.1]
      exact ht.2.trans_le (min_le_left _ _)
    have hJsmall : J (p,t)∈ball x a := hUT ⟨hp.2,hδsub htδ⟩
    exact ⟨⟨hballV ⟨hJsmall,hsource⟩,hsource⟩,heq,hpositive⟩

end ExtendibilityPaper.Geometry.HalfSpaceLocalInverse

namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
  [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- A raw immersion with the reference boundary has a genuine continuous
local inward normal-ray lift. No collar or inverse for that immersion is
assumed. The lift is anchored at the original boundary inclusion and remains
inside the reference source chart. -/
theorem exists_local_normal_lift
    (u : f.InnerNormalCollar normal R) (hR : 0<R)
    (g : ImmersedRegion d M N) (hb : f.boundary=g.boundary) (n : N) :
    ∃ (U : Set N) (ε : ℝ) (L : N×ℝ→M),
      IsOpen U ∧ n∈U ∧ 0<ε ∧ ContinuousOn L (U ×ˢ Ico 0 ε) ∧
      (∀ x∈U, L (x,0)=g.boundary.inclusion x) ∧
      ∀ x∈U, ∀ t∈Ico 0 ε,
        L (x,t)∈u.chart.target ∧
        g.map (L (x,t))=g.boundaryMap x-t • (u.inducedNormal hR g hb).map x := by
  let I := (𝓡 (d - 1)).prod (𝓡∂ 1)
  let e := extChartAt I (n, (0 : EuclideanHalfSpace 1))
  let W : Set N := (extChartAt (𝓡 (d - 1)) n).source
  have hWopen : IsOpen W := isOpen_extChartAt_source n
  have hnW : n∈W := mem_extChartAt_source n
  let w : N→Ambient d := fun x => -(u.inducedNormal hR g hb).map x
  have hw : Continuous w := (u.inducedNormal hR g hb).map.contMDiff.continuous.neg
  have hboundary : ∀ᶠ x in 𝓝 n,
      u.normalCoordinateMap g n (normalCoordinateBoundary n x)=g.boundaryMap x := by
    filter_upwards [hWopen.mem_nhds hnW] with x hx
    exact u.normalCoordinateMap_boundary g hb hx
  have hdepth : ∀ᶠ x in 𝓝 n,
      depthCovector d (normalCoordinateBoundary n x-normalCoordinateBoundary n n)=0 := by
    filter_upwards [] with x
    simp only [map_sub, normalCoordinateBoundary_depth, sub_zero]
  obtain ⟨H,U,ε,hUopen,hnU,hε,hJ,hzero,hlift⟩ :=
    HalfSpaceLocalInverse.exists_continuous_inward_ray_family
      (depthCovector d) (normalCoordinateBoundary n n)
      ((u.normalCoordinateMap_contDiffWithinAt_halfSpace hR g n).of_le (by simp))
      (u.referenceDifferentialEquiv hR g n)
      (u.normalCoordinateMap_hasFDerivWithinAt_halfSpace hR g n)
      n (normalCoordinateBoundary n) g.boundaryMap w
      (normalCoordinateBoundary_continuousAt hnW) rfl hdepth
      g.boundaryMap.contMDiff.continuous hw hboundary
      (u.inducedNormalValue_inverse_depth_pos hR g n)
      (u.normalCoordinateSource n) (u.normalCoordinateSource_mem_nhdsWithin_halfSpace hR n)
  let J : N×ℝ→Ambient (d-1)×Ambient 1 :=
    fun p => H.symm (g.boundaryMap p.1+p.2 • w p.1)
  let L : N×ℝ→M := fun p => u.chart (e.symm (J p))
  have hJtarget : MapsTo J ((U∩W) ×ˢ Ico 0 ε) e.target := by
    intro p hp
    exact (hlift p.1 hp.1.1 p.2 hp.2).1.1.1
  have hJsource : MapsTo (fun p => e.symm (J p)) ((U∩W) ×ˢ Ico 0 ε)
      u.chart.source := by
    intro p hp
    exact (hlift p.1 hp.1.1 p.2 hp.2).1.1.2
  have hLc : ContinuousOn L ((U∩W) ×ˢ Ico 0 ε) :=
    u.chart.continuousOn.comp
      ((continuousOn_extChartAt_symm (n, (0 : EuclideanHalfSpace 1))).comp
        hJ.continuousOn hJtarget) hJsource
  refine ⟨U∩W,ε,L,hUopen.inter hWopen,⟨hnU,hnW⟩,hε,hLc,?_,?_⟩
  · intro x hx
    have hxe : (x, (0 : EuclideanHalfSpace 1))∈e.source := by
      dsimp only [e,I]
      rw [extChartAt_prod]
      exact ⟨hx.2,mem_extChartAt_source _⟩
    have hJzero : J (x,0)=normalCoordinateBoundary n x := by
      simpa only [J,zero_smul,add_zero] using hzero x hx.1
    dsimp [L]
    rw [hJzero]
    change u.chart (e.symm (e (x,(0 : EuclideanHalfSpace 1))))=g.boundary.inclusion x
    rw [e.left_inv hxe,u.boundary_eq,hb]
  · intro x hx t ht
    refine ⟨u.chart.map_source (hJsource ⟨hx,ht⟩),?_⟩
    have heq := (hlift x hx.1 t ht).2.1
    change g.map (L (x,t))=g.boundaryMap x+t • w x at heq
    simpa only [w,smul_neg,sub_eq_add_neg] using heq

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_continuous_inward_ray_family,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_local_normal_lift] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

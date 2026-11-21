import ExtendibilityPaper.SectionNine.BridgeFrameMaterialPinchLift

/-! Intrinsic compression of the middle of a common material handle. Once
constructed from one chart, the same source self-immersions can be
precomposed with any other regular family on that manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [CompactSpace M] [T2Space M]
  [IsManifold (𝓡∂ d) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} {a b : MarkedAnnularEnd f} {profile : MaterialTubeProfile}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

def MaterialTubeProfile.starShaped (profile : MaterialTubeProfile) : Prop :=
  ∀ s r k : ℝ, (s,r)∈profile.crossSection → k∈Icc (0:ℝ) 1 → (s,k*r)∈profile.crossSection

structure SourcePinch (B : MaterialBridgeChart a b profile V) (k : ℝ) where
  map : ℝ → M → M
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡∂ d) ∞ (uncurry map)
  regular : ∀ t x, Injective (mfderiv (𝓡∂ d) (𝓡∂ d) (map t) x)
  start : ∀ x, map 0 x=x
  fixed : ∀ t x, x∈a.source∪b.source → map t x=x
  tubular : ∀ t x, x∈B.pieces.tube → map t x∈B.pieces.tube ∧
    B.charts.chart (map t x)=midPinch k (Real.smoothTransition t) (B.charts.chart x)

theorem make_source_pinch (B : MaterialBridgeChart a b profile V) (hstar : profile.starShaped)
    {k : ℝ} (hk : 0<k) (hk' : k≤1) : Nonempty (SourcePinch B k) := by
  obtain ⟨H,hF⟩ := refine_material_charts_with_faces B.faces B.full (1/32) (by norm_num)
  let C := H.charts
  let S := H.pieces
  let W := H.full
  let G (t : ℝ) := B.tubeMap ∘ midPinch k t
  have hg : ContDiff ℝ ∞ (uncurry G) := B.germs.smooth.comp (smooth_midPinch k)
  have hpin (t : ℝ) : ContDiff ℝ ∞ (midPinch (V:=V) k t) := (smooth_midPinch k).comp (contDiff_const.prodMk contDiff_id)
  have reg (t : ℝ) (x : M) (hx : x∈C.neck) : Injective (fderiv ℝ (G t) (C.chart x)) := by
    rw [fderiv_comp _ (B.germs.smooth.differentiable (by simp) _) ((hpin t).differentiable (by simp) _)]
    have hfac := midFactor_bounds hk hk' t (C.chart x).1
    exact (W.regular _ ⟨hfac.1.le,hfac.2⟩ hfac.1 x hx).comp (regular_midPinch hk hk' t _)
  let I := Diffeomorph.refl (𝓡 d) (Ambient d) ∞
  obtain ⟨q,_,hs,hl,hr,hn⟩ := glue_chart_motion f C G hg (fun t _ x hx => reg t x hx) (fun _ => I) (fun _ => I)
    contDiff_snd contDiff_snd
    (fun t _ x hx => by
      have h : (C.chart x).1≤1/8 := (H.near_bound _ hx).trans (by norm_num)
      change B.tubeMap (midPinch k t (C.chart x))=f.map x
      rw [W.material _ hx.2]; change B.tubeMap (compress (midFactor k t (C.chart x).1) (C.chart x))=B.tubeMap (C.chart x)
      rw [midFactor_near k t h]; simp [compress])
    (fun t _ x hx => by
      have h : 7/8 ≤ (C.chart x).1 := le_trans (by norm_num) (H.far_bound _ hx)
      change B.tubeMap (midPinch k t (C.chart x))=f.map x
      rw [W.material _ hx.2]; change B.tubeMap (compress (midFactor k t (C.chart x).1) (C.chart x))=B.tubeMap (C.chart x)
      rw [midFactor_far k t h]; simp [compress])
  let eval (t : ℝ) := midPinch (V:=V) k (Real.smoothTransition t)
  have smoothEval : ContDiff ℝ ∞ (uncurry eval) := (smooth_midPinch k).comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have shape : C.chart '' S.tube=radialMaterialSet profile.crossSection := by rw [show C.chart=B.charts.chart from H.chart_eq,H.tube_eq,B.tube_shape]
  have mapped (t : ℝ) : MapsTo (eval t) (C.chart '' S.tube) (C.chart '' S.tube) := by
    rw [shape]
    intro z hz
    have fac := midFactor_bounds hk hk' (Real.smoothTransition t) z.1
    change (z.1,‖midFactor k (Real.smoothTransition t) z.1 • z.2‖)∈profile.crossSection
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos fac.1]
    exact hstar _ _ _ hz ⟨fac.1.le,fac.2⟩
  obtain ⟨K,hK,hcap,ht⟩ := lift_material_profile S eval smoothEval.continuous mapped
    (fun t x hx => by have he := (hF.near x hx).2; change compress (midFactor _ _ (H.charts.chart x).1) (H.charts.chart x)=_; rw [midFactor_near k _ (le_of_eq_of_le he (by norm_num))]; simp [compress])
    (fun t x hx => by have he := (hF.far x hx).2; change compress (midFactor _ _ (H.charts.chart x).1) (H.charts.chart x)=_; rw [midFactor_far k _ (le_of_le_of_eq (by norm_num) he.symm)]; simp [compress])
  have orig : EqOn f.map (B.tubeMap ∘ C.chart) S.tube :=
    (show EqOn f.map (B.tubeMap ∘ C.chart) (S.tube∩C.neck) from fun x hx => W.material x hx.2).of_subset_closure
      f.map.contMDiff.continuous.continuousOn (B.germs.smooth.continuous.comp_continuousOn S.continuous_tube)
      inter_subset_left S.dense_neck
  have phys (t : ℝ) (x : M) : f.map (K t x)=(q t).map x := by
    rcases S.cover x with l|r|n
    · rw [hcap _ _ (.inl l)]; exact (hl t x (S.in_left l)).symm
    · rw [hcap _ _ (.inr r)]; exact (hr t x (S.in_right r)).symm
    · have term : EqOn (q t).map (B.tubeMap ∘ eval t ∘ C.chart) S.tube :=
        (show EqOn (q t).map (B.tubeMap ∘ eval t ∘ C.chart) (S.tube∩C.neck) from
          fun x hx => hn t x hx.2).of_subset_closure (q t).map.contMDiff.continuous.continuousOn
          ((B.germs.smooth.continuous.comp (hpin _).continuous).comp_continuousOn S.continuous_tube) inter_subset_left S.dense_neck
      calc
        _ = B.tubeMap (C.chart (K t x)) := orig (ht t x n).1
        _ = _ := (congrArg B.tubeMap (ht t x n).2).trans (term n).symm
  have smoothK : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡∂ d) ∞ (uncurry K) := smooth_parameter_lift _ f hK
    (by exact hs.congr (fun z => (phys z.1 z.2)))
  refine ⟨⟨K,smoothK,?_,?_,fun t x hx => hcap t x (by
    simpa only [S,H.near_eq,H.far_eq,B.near_source,B.far_source] using hx),?_⟩⟩
  · intro t x
    have hKt := smoothK.comp ((contMDiff_const (c:=t)).prodMk contMDiff_id)
    change ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (K t) at hKt
    have eq : f.map ∘ K t=(q t).map := funext (phys t)
    have deriv := mfderiv_comp x (f.map.contMDiff.mdifferentiableAt (by simp)) (hKt.mdifferentiableAt (by simp))
    rw [eq] at deriv
    intro u v he
    apply (q t).differential_injective x; rw [deriv]; exact congrArg (mfderiv (𝓡∂ d) (𝓡 d) f.map _) he
  · intro x
    rcases S.cover x with l|r|n
    · exact hcap _ _ (.inl l)
    · exact hcap _ _ (.inr r)
    · exact S.tube_chart (ht 0 x n).1 n (by simpa [eval,midPinch,compress] using (ht 0 x n).2)
  · intro t x hx
    have eqn := ht t x (H.tube_eq ▸ hx)
    simpa only [S,C,eval,H.tube_eq,H.chart_eq] using eqn

end ExtendibilityPaper.SectionNine.BridgeFrame

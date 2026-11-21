import ExtendibilityPaper.SectionNine.ReversePhysicalReference

/-! Amplification with a fixed outer sphere only uses one-sided tameness
at the physical starting point. The amplified round endpoint may have
radius larger than the physical scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem dilated_ball (c : Ambient d) {A s Q : ℝ} (hA : 0<A) (hs : 1 ≤ s)
    (hQA : Q≤A) :
    ConfinedDilation.isotopy c hA hs 1 '' closedBall c Q=closedBall c (s*Q) := by
  have hspos := zero_lt_one.trans_le hs
  have distF (x : Ambient d) (hx : dist x c≤A) :
      dist (ConfinedDilation.isotopy c hA hs 1 x) c=s*dist x c := by
    rw [ConfinedDilation.isotopy_one_core c hA hs hx,dist_eq_norm,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg hspos.le,dist_eq_norm]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (distF x (hx.trans hQA)).le.trans (mul_le_mul_of_nonneg_left hx hspos.le)
  · intro hy
    let x := c+s⁻¹ • (y-c)
    have hdx : dist x c=s⁻¹*dist y c := by
      rw [dist_eq_norm,show x-c=s⁻¹ • (y-c) from add_sub_cancel_left ..,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hspos.le),dist_eq_norm]
    have hx : dist x c≤Q := by rw [hdx,inv_mul_le_iff₀ hspos]; exact hy
    refine ⟨x,hx,?_⟩
    rw [ConfinedDilation.isotopy_one_core c hA hs (hx.trans hQA)]
    simp [x,smul_smul,hspos.ne',add_comm c]

/-- For any prescribed macroscopic width, all sufficiently large physical
round enclosures admit the fixed-boundary terminal path whenever that
physical holed ball has the manuscript's one-sided inward collar and
curvature bound. -/
theorem exists_terminal_path_of_tame_start (F : SmoothDiskEmbedding d) (c : Ambient d)
    {Q : ℝ} (hQ : 0<Q) {g : Ambient d→ℝ} (hg : ContDiff ℝ ∞ g) {a : ℝ}
    (hS : {z | g z≤a}=F.image)
    (hreg : ∀z, g z=a → 0<‖fderiv ℝ g z‖) :
    ∃ L₀ : ℝ, 0<L₀ ∧ ∀ L, L₀≤L → ∃ (hL : 0<L) (hscale : 4*Q≤L)
      (hholeL : {z | g z≤a}⊆ball c L),
      let reg := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
      let := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg
      let := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg
      let := SmoothHoledBall.source_isManifold hg hL hholeL reg
      let := SmoothHoledBall.boundary_isManifold hg hL hholeL reg
      (SmoothHoledBall.immersedRegion hg hL hholeL reg).IsTame Q →
      ∃ref : Reference (SmoothHoledBall.immersedRegion hg hL hholeL reg).boundary Q
            (SmoothHoledBall.outerBoundary g a c L),
        (∀x,ref.base.f.map x=x.val) ∧ Nonempty (RoundTerminalPath ref c L hQ hscale) := by
  obtain ⟨B,hB,hcover,H,hH,_,hzero,hfix,hclosed,_⟩ :=
    ((FilledDiskExterior.roundifiable F).change_center c).exists_prescribed_radius hQ
  rw [←hS] at hcover hclosed
  obtain ⟨A,hA,hBA,s,hs,L₀,hL₀,hall⟩ :=
    SmoothDiffeomorphAmplifiedHoledBall.exists_fixedSource_amplified_path_all_outer
      H g hH hg hB hcover hreg hfix hQ
  refine ⟨max L₀ (4*Q),lt_of_lt_of_le hL₀ (le_max_left ..),fun L hmin => ?_⟩
  obtain ⟨hgap,hL,hholeL,p₀,p₁,γ,hγ,hγfix⟩ := hall L ((le_max_left ..).trans hmin)
  let reg := fun z : {z:Ambient d | g z=a} => hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace hg hL hholeL reg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hholeL reg
  let := SmoothHoledBall.source_isManifold hg hL hholeL reg
  let := SmoothHoledBall.boundary_isManifold hg hL hholeL reg
  have hscale : 4*Q≤L := (le_max_right ..).trans hmin
  refine ⟨hL,hscale,hholeL,fun ht => ?_⟩
  obtain ⟨ref,href⟩ := exists_reference_of_tame hg hL hholeL reg (by linarith) ht
  let K := (SmoothHoledBall.outerBoundary g a c L)ᶜ
  have hK : IsClopen K := SmoothHoledBall.isClopen_movingBoundary hg hL hholeL
  have hplace : ref.base.ConfinedCollarPlacement K c A s :=
    placement_of_reference hg hL hholeL reg hcover hBA (by linarith) ref href
  have hfixed : SmoothHoledBall.outerBoundary g a c L⊆Kᶜ := by simp [K]
  let qD := (Region.basePoint ref).confinedDilationAt K c hA hs hplace hK hfixed 1
  let δ := (Region.basePoint ref).confinedDilationPath K c hA hs hplace hK hfixed
  have hp₀ : p₀=qD.val := by
    apply Point.eq_of_map_eq
    intro x
    have hh := hγ 0 x
    rw [γ.source,Real.smoothTransition.zero_of_nonpos (by norm_num),hzero] at hh
    change p₀.f.map x=ConfinedDilation.isotopy c hA hs 1 (ref.base.f.map x)
    rw [href]
    exact hh
  let γ' : Path qD.val p₁ := hp₀ ▸ γ
  have hγ' (u : unitInterval) : γ' u=γ u := by subst p₀; rfl
  obtain ⟨q₁,hq₁,ε,_⟩ := ref.lift_path_from_region qD γ' (by
    intro u n hn
    rw [hγ']
    change (γ u).f.map ((SmoothHoledBall.immersedRegion hg hL hholeL reg).boundary.inclusion n)=_
    rw [href]
    exact hγfix _ _ (by change L-Q≤dist n.val c; change dist n.val c=L at hn; linarith))
  let D := ConfinedDilation.isotopy c hA hs 1
  let J : ℝ→Ambient d ≃ₘ[ℝ] Ambient d := fun t => (H t).trans D
  have hjfix (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : Ambient d) (hx : x∉ball c L) : J t x=x := by
    change D (H t x)=x
    have hAs : A ≤ s*A := le_mul_of_one_le_left hA.le hs
    rw [hfix t ht x (fun hy => hx (ball_subset_ball (by linarith) hy))]
    apply ConfinedDilation.isotopy_exterior
    have ho := not_lt.mp (show ¬dist x c<L from hx)
    linarith
  have hround : J 1 '' {z | g z≤a}=closedBall c (s*Q) := by
    calc J 1 '' {z | g z≤a} = D '' (H 1 '' {z | g z≤a}) :=
           (image_image (D : Ambient d→Ambient d) (H 1 : Ambient d→Ambient d) _).symm
         _ = closedBall c (s*Q) := by rw [hclosed]; exact dilated_ball c hA hs (by linarith)
  have hQρ : Q ≤ s*Q := le_mul_of_one_le_left hQ.le hs
  have hρ : 0<s*Q := hQ.trans_le hQρ
  have hAs : s*Q<s*A := mul_lt_mul_of_pos_left (by linarith) (zero_lt_one.trans_le hs)
  have hρL : s*Q<L := by linarith
  let e := SmoothRoundTerminalReparametrization.boundaryReparametrization
    J g hg hL hholeL hreg hjfix 1 (by simp) hρ hρL hround
  have he := SmoothRoundTerminalReparametrization.outer_preimage
    J g hg hL hholeL hreg hjfix 1 (by simp) hρ hρL hround
  have hend (x : SmoothHoledBall.Source g a c L) : q₁.val.f.map x=J 1 x.val := by
    rw [hq₁]
    have hh := hγ 1 x
    rw [γ.target,Real.smoothTransition.one_of_one_le (by norm_num)] at hh
    exact hh
  have hp (x : RoundAnnulus.Source d) :
      q₁.val.f.map (e.source x)=RoundAnnulus.physicalMap d c L (L-s*Q) x := by
    rw [hend]
    exact SmoothRoundTerminalReparametrization.source_physical
      J g hg hL hholeL hreg hjfix 1 (by simp) hρ hρL hround x
  obtain ⟨p,hp₀,κ⟩ := SmoothRoundTerminalWidthPath.exists_native_terminal_path e hQ
    (by linarith : 2*Q≤L-s*Q) (by linarith : Q≤L-(L-s*Q)) hscale ref he q₁ hp (δ.trans ε)
  exact ⟨ref,href,⟨⟨e,he,p,hp₀,κ.some⟩⟩⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_terminal_path_of_tame_start do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"

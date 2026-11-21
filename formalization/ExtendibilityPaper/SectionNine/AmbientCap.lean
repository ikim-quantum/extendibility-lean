import ExtendibilityPaper.SectionNine.CapCircuits
import ExtendibilityPaper.Geometry.TameGrowthPhysicalCircuit

/-! # Physical realization of a cap pass in the ambient Euclidean space -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.TameGrowth
open ExtendibilityPaper.Geometry.ImmersedRegion ExtendibilityPaper.Geometry.MicroRecipe
open Set Real Metric

private def radial (d : ℕ) (R : ℝ) (q : RoundBall.Boundary (d+2) × ℝ) : Ambient d :=
  (R+q.2) • q.1.val

private theorem radial_norm (d : ℕ) {R : ℝ} (q : RoundBall.Boundary (d+2) × ℝ)
    (hq : 0 ≤ R+q.2) : ‖radial d R q‖ = R+q.2 := by
  simp [radial,norm_smul,Real.norm_of_nonneg hq,mem_sphere_zero_iff_norm.mp q.1.property]

private theorem radial_inj (d : ℕ) (R : ℝ) : InjOn (radial d R) {q | 0 < R+q.2} := by
  rintro ⟨n,t⟩ (ht : 0 < R+t) ⟨m,s⟩ (hs : 0 < R+s) he
  have hnorm := congrArg norm he
  rw [radial_norm d _ ht.le,radial_norm d _ hs.le] at hnorm
  have hts : t = s := by simpa using hnorm
  subst s
  have hn : n = m := Subtype.ext (smul_right_injective _ ht.ne' he)
  rw [hn]

/-- An ambient depth-bounded circuit of fixed-scale standard gates grows the
specified spherical cap from its complete round reference ball. -/
theorem ambient_cap_pass (d : ℕ) {W u micro : ℝ} (hu : W/2 ≤ u) (hW : 65536 ≤ advance d*W)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2)) (m : ℕ) :
    let R := u+advance d*m
    ∃ (C : Circuit (Ambient d)) (Y : Set (Ambient d)),
      C.length = depth d ∧ C.Transforms (closedBall 0 R) Y ∧
      (∀ n ∈ directions d W m, ∀ t : ℝ, -R ≤ t → t ≤ advance d → (R+t) • n.val ∈ Y) ∧
      Y ⊆ closedBall 0 (R+2) ∧ closedBall 0 (R-advance d/6) ⊆ Y ∧
      ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        L.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧ ‖z‖ ≤ R+2 ∧
          (m < ⌊advance d*W/2048⌋₊ → ∀ q ∈ cfg.support, ‖q‖*sin (8*m/W) ≤ q 0) := by
  let R := u+advance d*m
  let V : Set (RoundBall.Boundary (d+2) × ℝ) := {q | 0 < R+q.2}
  obtain ⟨hR,C,Y,hlen,htr,hadd,hgate,hstrip,hY,hdir,hcore⟩ := cap_circuit d hu hW hμ hμ' m
  have had := advance_bounds d
  have hw : 0 < W := by by_contra! h; linarith [mul_nonpos_of_nonneg_of_nonpos had.1.le h]
  have hw' : 65536 ≤ W := by nlinarith [mul_nonneg (sub_nonneg.mpr had.2) hw.le]
  have hR' : 2 < R := by dsimp [R]; nlinarith [mul_nonneg had.1.le (Nat.cast_nonneg (α := ℝ) m)]
  have hsupp : ∀ L ∈ C, ∀ j, (L.gate j).support ⊆ V := by
    intro L hL j q hq
    change 0 < R+q.2
    linarith [(hstrip L hL j q hq).1,had.2]
  have hj := radial_inj d R
  have hdisj : ∀ L ∈ C, ∀ j, Disjoint ({0} : Set (Ambient d)) ((radial d R) '' (L.gate j).support) := by
    intro L hL j
    rw [Set.disjoint_singleton_left]
    rintro ⟨q,hq,he⟩
    have hp : 0 < R+q.2 := hsupp L hL j hq
    have hn := radial_norm d q hp.le
    rw [he,norm_zero] at hn
    linarith
  have hphysical := htr.imageOn_union_untouched V (radial d R) hj hsupp hdisj
  have hfill : radial d R '' (V ∩ {q | q.2 ≤ 0}) ∪ {0} = closedBall 0 R := by
    ext x
    constructor
    · rintro (⟨q,⟨hq,hq'⟩,rfl⟩ | h)
      · rw [mem_closedBall,dist_zero_right,radial_norm d _ (le_of_lt hq)]
        change q.2 ≤ 0 at hq'
        linarith
      · obtain rfl := mem_singleton_iff.mp h
        simpa using hR.le
    · intro hx
      rw [mem_closedBall,dist_zero_right] at hx
      by_cases hx' : x=0
      · exact Or.inr hx'
      have hn := norm_pos_iff.mpr hx'
      let n : RoundBall.Boundary (d+2) := ⟨‖x‖⁻¹ • x,by simp [norm_smul,hn.ne']⟩
      refine Or.inl ⟨(n,‖x‖-R),⟨?_,sub_nonpos.mpr hx⟩,?_⟩
      · change 0 < R+(‖x‖-R)
        linarith
      · simp [radial,n,smul_smul,hn.ne']
  rw [hfill] at hphysical
  refine ⟨C.imageOn V _ hj,_,(Circuit.imageOn_length ..).trans hlen,hphysical,?_,?_,?_,?_⟩
  · intro n hn t ht ht'
    rcases eq_or_lt_of_le ht with he | hpos
    · have he' : R+t = 0 := by linarith
      exact Or.inr (show (R+t) • n.val = 0 by rw [he',zero_smul])
    · exact Or.inl ⟨(n,t),⟨show 0 < R+t by linarith, hadd ⟨hn,ht'⟩⟩,rfl⟩
  · rintro p (⟨q,⟨hq,hqY⟩,rfl⟩ | hp)
    · rw [mem_closedBall,dist_zero_right,radial_norm d _ (le_of_lt hq)]
      linarith [hY q hqY,had.2]
    · obtain rfl := mem_singleton_iff.mp hp
      simpa using (show 0 ≤ R+2 by linarith)
  · intro x hx
    by_cases he : x = 0
    · exact Or.inr he
    have hn := norm_pos_iff.mpr he
    let n : RoundBall.Boundary (d+2) := ⟨‖x‖⁻¹ • x, by simp [norm_smul,hn.ne']⟩
    rw [mem_closedBall,dist_zero_right] at hx
    refine Or.inl ⟨(n,‖x‖-R),⟨show 0 < R+(‖x‖-R) by linarith, hcore _ ?_⟩,?_⟩
    · change ‖x‖-R ≤ -(advance d)/6
      change ‖x‖ ≤ R-advance d/6 at hx
      linarith
    · simp [radial,n,smul_smul,hn.ne']
  · intro L hL j
    obtain ⟨L₀,hL₀,j₀,heq⟩ := Circuit.imageOn_gate_provenance C V (radial d R) hj hsupp hL j
    rw [heq]
    obtain ⟨cfg,hcfg,he,_,z,hz,hs,_⟩ := hgate L₀ hL₀ j₀
    have hg : (L₀.gate j₀).image (radial d R) = cfg.toGate := by
      convert he using 1
      congr 1
      funext q
      change (R+q.2) • q.1.val = (0+ R • q.1.val) + q.2 • q.1.val
      simp [add_smul]
    refine ⟨cfg,hcfg,hg,z,hz,hs,?_,?_⟩
    ·
      change z ∈ cfg.toGate.support at hz
      rw [← hg] at hz
      obtain ⟨q,hq,rfl⟩ := hz
      have hqV : 0 < R+q.2 := hsupp L₀ hL₀ j₀ hq
      rw [radial_norm d _ hqV.le]
      linarith [(hstrip L₀ hL₀ j₀ q hq).2,had.2]
    · intro hm p hp
      change p ∈ cfg.toGate.support at hp
      rw [← hg] at hp
      obtain ⟨q,hq,rfl⟩ := hp
      have hqV : 0 < R+q.2 := hsupp L₀ hL₀ j₀ hq
      rw [radial_norm d _ hqV.le]
      exact mul_le_mul_of_nonneg_left (hdir hm L₀ hL₀ j₀ q hq) hqV.le

end ExtendibilityPaper.SectionNine.Hairpin

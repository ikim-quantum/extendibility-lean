import ExtendibilityPaper.SectionNine.MergingReadoutSeedLens

/-! Ambient diffeomorphisms along reach paths, for the exterior readout of
Theorem 9.16.

`ReachPath.exists_diffeomorph` gives one diffeomorphism of the ambient
space carrying the regularized neighbourhood of the first set of a reach
path onto that of the last, together with their open parts and hence their
complements. Unlike `ReachPath.roundifiable_iff` it does not require either
end to be a disk, so it applies to annular bodies such as the complement of
the exterior hole in a large ball.

`exists_trench_diffeomorph` is the trench stage for an arbitrary pair of
compact sets `K`, `G` of reach `R` at distance at least `c ≥ 2m`: the
regularized neighbourhoods of the closed `(c-m)`-neighbourhood of `K` and
of `{infDist · K ≤ c+h₁} ∩ {m ≤ infDist · G}` are ambient diffeomorphic.
With `K` the inward core of a disk this is the path of `trench_disk`; with
`K` the part of a large ball at distance at least `c` outside the disk it
is the corresponding statement for the exterior. Reach of that exterior
core and the lobe stage over the caps are not proved here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout
variable {d : ℕ} [NeZero d]

/-- **One ambient diffeomorphism along a reach path.** -/
theorem ReachPath.exists_diffeomorph {B : ℝ → Set (Ambient d)} {R L w η : ℝ}
    (path : ReachPath B R L) (hw : 0 < w) (hwR : w ≤ R/8) (hη : 0 < η) (hηw : η ≤ w/16384) :
    ∃ Φ : Ambient d ≃ₘ[ℝ] Ambient d,
      Φ '' smoothDistanceSublevel (B 0) w η hη=smoothDistanceSublevel (B 1) w η hη ∧
      Φ '' {z | smoothDistance (B 0) η hη z < w}={z | smoothDistance (B 1) η hη z < w} := by
  have hL : 0 < L+1 := by linarith [path.speed]
  apply PositiveStepPropagation.propagate
    (P:=fun t => ∃ Φ : Ambient d ≃ₘ[ℝ] Ambient d,
      Φ '' smoothDistanceSublevel (B 0) w η hη=smoothDistanceSublevel (B t) w η hη ∧
      Φ '' {z | smoothDistance (B 0) η hη z < w}={z | smoothDistance (B t) η hη z < w})
    (v:=0) (w:=1) (δ:=10*η/(L+1)) zero_le_one (by positivity)
    ⟨Diffeomorph.refl _ _ _,image_id _,image_id _⟩
  rintro t ht t' ht' le small ⟨Φ,closed,strict⟩
  have gap : 0 ≤ t'-t := sub_nonneg.mpr le
  have bound : L*(t'-t) ≤ 10*η := by
    have := (le_div_iff₀ hL).mp small
    nlinarith [mul_nonneg path.speed gap]
  obtain ⟨c₁,c₂⟩ := path.close t ht t' ht' le
  have step : ∃ I : Ambient d ≃ₘ[ℝ] Ambient d,
      I '' smoothDistanceSublevel (B t) w η hη=smoothDistanceSublevel (B t') w η hη ∧
      I '' {z | smoothDistance (B t) η hη z < w}={z | smoothDistance (B t') η hη z < w} := by
    rcases path.comparable t ht t' ht' le with sub|sub
    · have N : NestedPair (B t) (B t') R (L*(t'-t)) :=
        ⟨path.compact t ht,path.compact t' ht',path.nonempty t ht,sub,path.reach t ht,
          path.reach t' ht',mul_nonneg path.speed gap,c₂⟩
      obtain ⟨I,-,-,-,-,cl,st⟩ := N.exists_isotopy_grow hw hwR hη hηw hη le_rfl bound
      exact ⟨I 1,cl,st⟩
    · have N : NestedPair (B t') (B t) R (L*(t'-t)) :=
        ⟨path.compact t' ht',path.compact t ht,path.nonempty t' ht',sub,path.reach t' ht',
          path.reach t ht,mul_nonneg path.speed gap,c₁⟩
      obtain ⟨I,-,-,-,-,cl,st⟩ := N.exists_isotopy_shrink hw hwR hη hηw hη le_rfl bound
      exact ⟨I 1,cl,st⟩
  obtain ⟨I,cl,st⟩ := step
  refine ⟨Φ.trans I,?_,?_⟩
  · change (fun z => I (Φ z)) '' _=_
    rw [←image_image I Φ,closed,cl]
  · change (fun z => I (Φ z)) '' _=_
    rw [←image_image I Φ,strict,st]

/-- The same diffeomorphism on the complements. -/
theorem ReachPath.exists_diffeomorph_compl {B : ℝ → Set (Ambient d)} {R L w η : ℝ}
    (path : ReachPath B R L) (hw : 0 < w) (hwR : w ≤ R/8) (hη : 0 < η) (hηw : η ≤ w/16384) :
    ∃ Φ : Ambient d ≃ₘ[ℝ] Ambient d,
      Φ '' (smoothDistanceSublevel (B 0) w η hη)ᶜ=(smoothDistanceSublevel (B 1) w η hη)ᶜ := by
  obtain ⟨Φ,closed,-⟩ := path.exists_diffeomorph hw hwR hη hηw
  have bij : Function.Bijective (Φ : Ambient d → Ambient d) := Φ.toEquiv.bijective
  exact ⟨Φ,(image_compl_eq bij).trans (by rw [closed])⟩

/-- **The trench stage for a separated pair.** -/
theorem exists_trench_diffeomorph {K G : Set (Ambient d)} (hK : IsCompact K) (hG : IsCompact G)
    (neK : K.Nonempty) (neG : G.Nonempty) {R m c h₁ ε μ ρ w η : ℝ} (hR : 0 < R)
    (reachK : HasReach K R) (reachG : HasReach G R) (sep : ∀ k∈K, ∀ g∈G, c ≤ dist k g)
    (hm : 0 < m) (hmR : m ≤ R/4) (hmc : 2*m ≤ c) (h₁0 : 0 ≤ h₁) (hhR : c+h₁ ≤ R/2)
    (hε : 0 < ε) (hεm : ε ≤ m/2) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (bound : (c+h₁-m+2*ε)^2+4*μ^2*((c+h₁+ε)*(m+ε)) ≤ c^2) (hρ : 0 < ρ) (hρμ : ρ ≤ μ*m/16)
    (hρR : ρ ≤ R/4) (hρε : 4*ρ^2 ≤ m*ε) (hρh : 64*ρ^2 ≤ μ^2*m*(c-m)) (hρm : 16*ρ^2 ≤ μ^2*m^2)
    (hw : 0 < w) (hwρ : w ≤ ρ/8) (hη : 0 < η) (hηw : η ≤ w/16384) :
    ∃ Φ : Ambient d ≃ₘ[ℝ] Ambient d,
      Φ '' smoothDistanceSublevel (cthickening (c-m) K) w η hη=
        smoothDistanceSublevel {x : Ambient d | infDist x K ≤ c+h₁ ∧ m ≤ infDist x G} w η hη ∧
      Φ '' {z | smoothDistance (cthickening (c-m) K) η hη z < w}=
        {z | smoothDistance {x : Ambient d | infDist x K ≤ c+h₁ ∧ m ≤ infDist x G} η hη z < w}
      := by
  have hc : 0 < c := by linarith
  have T : ∀ h∈Icc (c-m) (c+h₁), TransversePair K G R h m ε μ := by
    intro h hh
    have hm' : m ≤ h := by linarith [hh.1]
    apply TransversePair.of_separated hK hG neK neG hR reachK reachG (by linarith)
      (hh.2.trans hhR) hm hmR hε (by linarith) hεm hμ hμ1 hc.le sep
    rw [abs_of_nonneg (by linarith : 0 ≤ h-m)]
    have sq : (h-m+2*ε)^2 ≤ (c+h₁-m+2*ε)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [hh.2]) 2
    have prod : (h+ε)*(m+ε) ≤ (c+h₁+ε)*(m+ε) :=
      mul_le_mul_of_nonneg_right (by linarith [hh.2]) (by linarith)
    have := mul_le_mul_of_nonneg_left prod (by positivity : 0 ≤ 4*μ^2)
    linarith
  have start : {x : Ambient d | infDist x K ≤ c-m ∧ m ≤ infDist x G}=cthickening (c-m) K := by
    ext x
    constructor
    · rintro ⟨hx,-⟩
      obtain ⟨k,hk,e⟩ := hK.exists_infDist_eq_dist neK x
      exact mem_cthickening_of_dist_le x k _ _ hk (by rw [←e]; exact hx)
    · intro hx
      have near : infDist x K ≤ c-m :=
        ENNReal.toReal_le_of_le_ofReal (by linarith) (mem_cthickening_iff.mp hx)
      refine ⟨near,(le_infDist neG).mpr fun g hg => ?_⟩
      obtain ⟨k,hk,e⟩ := hK.exists_infDist_eq_dist neK x
      have tri := dist_triangle k x g
      rw [dist_comm k x,←e] at tri
      linarith [sep k hk g hg]
  have ne : {x : Ambient d | infDist x K ≤ c-m ∧ m ≤ infDist x G}.Nonempty := by
    rw [start]
    exact neK.mono (self_subset_cthickening _)
  have path := lens_reachPath (h₀:=c-m) (h₁:=c+h₁) (by linarith) T ne hρ hρμ hρR hρε hρh hρm
  obtain ⟨Φ,closed,strict⟩ := path.exists_diffeomorph hw hwρ hη hηw
  simp only [zero_mul,add_zero,one_mul,add_sub_cancel] at closed strict
  rw [start] at closed strict
  exact ⟨Φ,closed,strict⟩

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.ReachPath.exists_diffeomorph,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.ReachPath.exists_diffeomorph_compl,
      ``ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.exists_trench_diffeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.exists_trench_diffeomorph

import ExtendibilityPaper.SectionNine.ShorteningCapProfile

/-! Normalize the hairpin by its bend radius, then vary the physical width.
At infinite width the arm has constant radius, independently of the chosen
step divisor. This common reference disk permits the reach to be chosen
before the number of retraction steps. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Set Metric Filter Real
open scoped Manifold ContDiff Topology

def inverseWidth (t : ℝ) := t^2/(4*(1+t^2))
private def coreHeight (K p s : ℝ) := (3+1/p) + K*(2-(2*s)^2)

def normalizedRadius (K p c t s : ℝ) :=
  (1/2 - inverseWidth t*c/2 *
      smoothTransition (8*coreHeight K p s-10) -
    inverseWidth t*c/2 *
      smoothTransition (2*p*(coreHeight K p s-((3+1/p)-3/16))-1/2))/(2*K)

private theorem inv_bounds (t : ℝ) : 0 ≤ inverseWidth t ∧ inverseWidth t ≤ 1/4 := by
  unfold inverseWidth
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

private theorem normalized_bounds {K c : ℝ} (hK : 0<K) (hc : 0≤c) (hc' : c≤1) (p t s : ℝ) :
    0 < normalizedRadius K p c t s ∧ normalizedRadius K p c t s ≤ 1/(4*K) := by
  let A := smoothTransition (8*coreHeight K p s-10)
  let B := smoothTransition (2*p*(coreHeight K p s-((3+1/p)-3/16))-1/2)
  have hi := inv_bounds t
  have hmul : inverseWidth t*c ≤ 1/4 := (mul_le_of_le_one_right hi.1 hc').trans hi.2
  have hcoef : 0 ≤ inverseWidth t*c/2 := div_nonneg (mul_nonneg hi.1 hc) (by norm_num)
  have hA : inverseWidth t*c/2*A ≤ inverseWidth t*c/2 :=
    mul_le_of_le_one_right hcoef (smoothTransition.le_one _)
  have hB : inverseWidth t*c/2*B ≤ inverseWidth t*c/2 :=
    mul_le_of_le_one_right hcoef (smoothTransition.le_one _)
  change 0 < (1/2-_*A-_*B)/(2*K) ∧ (1/2-_*A-_*B)/(2*K) ≤ 1/(4*K)
  constructor
  · exact div_pos (by linarith) (by positivity)
  · calc
      _ ≤ (1/2)/(2*K) := div_le_div_of_nonneg_right
        (by linarith [mul_nonneg hcoef (show 0≤A from smoothTransition.nonneg _),
          mul_nonneg hcoef (show 0≤B from smoothTransition.nonneg _)]) (by positivity)
      _ = _ := by ring

private theorem smooth_normalized (K p c : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => normalizedRadius K p c z.1 z.2) := by
  unfold normalizedRadius inverseWidth coreHeight
  fun_prop (disch := intro z; positivity)

private theorem normalized_physical {w K : ℝ} (hw : 0 < w) (p c t : ℝ)
    (he : inverseWidth t = 1/w) :
    normalizedRadius K p c t = capMaterialRadius (K*w) w p c (3*w+w/p) := by
  funext s
  have hL : 3*w+w/p = w*(3+1/p) := by ring
  have hx : 3*w+w/p+(K*w)*(2-(2*s)^2) = w*coreHeight K p s := by
    unfold coreHeight; ring
  unfold normalizedRadius capMaterialRadius sweepRadius arm
  rw [hx,he]
  have hχ : 8/w*(w*coreHeight K p s)-10 = 8*coreHeight K p s-10 := by field_simp <;> ring
  have hh : 2*p/w*(w*coreHeight K p s-stripStart w (3*w+w/p))-1/2 =
      2*p*(coreHeight K p s-((3+1/p)-3/16))-1/2 := by
    unfold stripStart
    rw [hL]
    field_simp <;> ring
  rw [hχ,hh]
  field_simp <;> ring

private def unitProfile (K : ℝ) (_ : ℝ) := 1/(4*K)

private theorem normalized_zero (K p c : ℝ) : normalizedRadius K p c 0 = unitProfile K := by
  funext s
  simp [normalizedRadius,inverseWidth,unitProfile]
  ring

private theorem cap_congr {a : ℝ} (ha : 0<a) (ha' : a<1) {P Q : ℝ → ℝ} (he : P=Q)
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hp : ∀ s, 0<P s) (hq : ∀ s, 0<Q s) :
    materialCap (d:=d) ha ha' hP hp = materialCap ha ha' hQ hq := by
  subst Q
  rfl

private theorem disk_ext {d : ℕ} [NeZero d] {D E : SmoothDiskEmbedding d} (he : D.map=E.map) : D=E := by
  cases D; cases E; congr

/-- One reference disk for all step divisors. Each parameter family is jointly
smooth up to the closed material boundary. Its physical images give precisely
the prescribed forward tube for the associated physical widths. -/
theorem exists_normalized_cap_family_above (d : ℕ) (lower : ℝ) :
    ∃ K : ℝ,lower ≤ K ∧ 2 ≤ K ∧ ∃ D : SmoothDiskEmbedding (d+2),
      ∀ (p c : ℝ), 8 ≤ p → 0 ≤ c → c ≤ 1 →
      ∃ G : ℝ → SmoothDiskEmbedding (d+2), G 0 = D ∧
        ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡 (d+2)) ∞
          (fun z : ℝ × RoundBall.Source (d+2) => (G z.1).map z.2) ∧
        ∀ t w : ℝ, 16 ≤ w → inverseWidth t = 1/w →
        ∀ x : Hairpin.Ambient d, stripStart w (3*w+w/p)-2 ≤ x 0 →
          (x ∈ (fun y => Hairpin.plane d (3*w+w/p) 0+(K*w) • y) '' (G t).image ↔
            x ∈ tube d (K*w) w p c (3*w+w/p)) := by
  obtain ⟨δ,hδ,hcap⟩ := exists_marked_physicalCap d
  let K := max (max 2 lower) δ⁻¹
  have hk2 : 2 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hlower : lower ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hk1 : 1 ≤ K := by linarith
  have hk : 0 < K := zero_lt_one.trans_le hk1
  have hi : δ⁻¹ ≤ K := le_max_right _ _
  have hbound : 1/(4*K) ≤ δ := (div_le_iff₀ (by positivity)).mpr (by
    have h₁ := (inv_le_iff_one_le_mul₀ hδ).mp hi
    nlinarith)
  have ha : (0:ℝ)<7/8 := by norm_num
  have ha' : (7:ℝ)/8<1 := by norm_num
  have hbase (s : ℝ) : 0 < unitProfile K s := by unfold unitProfile; positivity
  obtain ⟨D,hD⟩ := hcap ha ha' (R:=unitProfile K) contDiff_const hbase (fun _ => hbound)
  refine ⟨K,hlower,hk2,D,?_⟩
  intro p c hp hc hc'
  have hsm := smooth_normalized K p c
  have hR (t : ℝ) : ContDiff ℝ ∞ (normalizedRadius K p c t) :=
    hsm.comp (f:= fun s : ℝ => (t,s)) (by fun_prop)
  have hpos (t s : ℝ) := (normalized_bounds hk hc hc' p t s).1
  choose G hG using fun t => hcap ha ha' (hR t) (hpos t)
    (fun s => ((normalized_bounds hk hc hc' p t s).2).trans hbound)
  refine ⟨G,?_,?_,?_⟩
  · apply disk_ext
    apply Subtype.ext
    funext x
    apply (hG 0 x).trans
    apply Eq.trans _ (hD x).symm
    rw [cap_congr ha ha' (normalized_zero K p c) (hR 0) contDiff_const (hpos 0) hbase]
  · apply ((Hairpin.smooth_bendChart d 0 1).comp
      (f:=fun x : Hairpin.Ambient d => (2:ℝ) • x) (by fun_prop)).contMDiff.comp
      (smooth_materialCap_family ha ha' _ hsm hR hpos) |>.congr
    exact fun z => hG z.1 z.2
  · intro t w hw he x hx
    exact forward_profile_of_marked_cap hw (by nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (show 0≤w by linarith)])
      hc hp (by have : 0≤ w/p := div_nonneg (by linarith) (by linarith); linarith)
      (hR t) (hpos t) (normalized_physical (by linarith) p c t he) (G t) (hG t) x hx

theorem exists_normalized_cap_family (d : ℕ) :
    ∃ K ≥ (2:ℝ), ∃ D : SmoothDiskEmbedding (d+2),
      ∀ (p c : ℝ), 8 ≤ p → 0 ≤ c → c ≤ 1 →
      ∃ G : ℝ → SmoothDiskEmbedding (d+2), G 0 = D ∧
        ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡 (d+2)) ∞
          (fun z : ℝ × RoundBall.Source (d+2) => (G z.1).map z.2) ∧
        ∀ t w : ℝ, 16 ≤ w → inverseWidth t = 1/w →
        ∀ x : Hairpin.Ambient d, stripStart w (3*w+w/p)-2 ≤ x 0 →
          (x ∈ (fun y => Hairpin.plane d (3*w+w/p) 0+(K*w) • y) '' (G t).image ↔
            x ∈ tube d (K*w) w p c (3*w+w/p)) := by
  obtain ⟨K,_,hK,h⟩ := exists_normalized_cap_family_above d 2
  exact ⟨K,hK,h⟩

end ExtendibilityPaper.SectionNine.Retraction

import ExtendibilityPaper.SectionNine.ShorteningTranslate

/-! All weak-link choices and all initial lengths use a single template
at 3w+w/p. The last trace retains the same fixed physical set X. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Geometry.TameGrowth Geometry.MicroRecipe Hairpin Set Metric Real

def finalTube (d : ℕ) (r w c : ℝ) : Set (Hairpin.Ambient d) :=
  {x | x 0 ∈ Icc 0 (3*w) ∧ ∃ y ∈ ({r,-r} : Set ℝ), ‖x-plane d (x 0) y‖ ≤ finalRadius w c (x 0)} ∪
    shift d (3*w) '' bend d r w c

theorem final_subset {d : ℕ} {r w p c : ℝ} (hw : 0 < w) (hp : 0 < p) (hc : 0 ≤ c) :
    finalTube d r w c ⊆ tube d r w p c (3*w) := by
  rintro x (⟨hx,y,hy,h⟩|h)
  · exact Or.inl ⟨hx,y,hy,h.trans (finalRadius_le_terminal hw hp hc _)⟩
  · exact Or.inr h

/-- The profile, and hence the subsystem, is literally fixed on the
original collars through the final partial trace. -/
theorem front_fixed {d : ℕ} {r w p c len : ℝ} (hw : 0<w) (hp : 0<p) (hlen : 3*w ≤ len)
    {x : Hairpin.Ambient d} (hx : x 0 ≤ 5*w/4) :
    x ∈ tube d r w p c len ↔ x ∈ finalTube d r w c := by
  have hchi : 8/w*x 0-10 ≤ 0 := by rw [show 8/w*x 0=8*x 0/w by ring]; linarith [(div_le_iff₀ hw).mpr (show 8*x 0≤10*w by linarith)]
  have hs : x 0 ≤ stripStart w len := by unfold stripStart; linarith
  have hstep : 2*p/w*(x 0-stripStart w len)-1/2 ≤ 0 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*p/w by positivity) (sub_nonpos.mpr hs)]
  have he : arm w p c len (x 0) = finalRadius w c (x 0) := by
    simp only [arm,finalRadius,smoothTransition.zero_of_nonpos hchi,smoothTransition.zero_of_nonpos hstep,mul_zero,sub_zero]
  have hnot (t : ℝ) (ht : 3*w ≤ t) : x ∉ shift d t '' bend d r w c := by
    rintro ⟨z,hz,rfl⟩
    have hh : 0 ≤ z 0 := hz.2
    change (plane d t 0) 0+z 0 ≤ _ at hx
    rw [plane_zero] at hx
    linarith
  simp only [tube,finalTube,mem_union,hnot len hlen,hnot _ (le_refl _),or_false,arms,mem_ofPred_eq,he,mem_Icc]
  grind

/-- A circuit chosen once at the first length above the terminal tube. -/
def UnitShortening (d : ℕ) (r w p micro : ℝ) : Prop :=
  ∃ D : Circuit (Hairpin.Ambient d),
    D.length = layerCount w p (advance d)*depth d ∧
    D.Transforms (tube d r w p (advance d) (3*w+w/p))
      (tube d r w p (advance d) (3*w+w/p-w/p)) ∧ LocalGates d micro (3*w+w/p-w/2) D

theorem iterate_unit_shortening {d : ℕ} {r w p micro : ℝ}
    (hp : 256 ≤ p*advance d) (hw : 64*p ≤ w) (step : UnitShortening d r w p micro) (m : ℕ) :
    ∃ C : Circuit (Hairpin.Ambient d), C.length = m*(layerCount w p (advance d)*depth d) ∧
      C.Transforms (tube d r w p (advance d) (3*w+m*(w/p))) (tube d r w p (advance d) (3*w)) ∧
      LocalGates d micro (2*w) C := by
  have hc := advance_bounds d
  have hp₀ : 0<p := lt_of_not_ge fun h => by nlinarith [mul_nonpos_of_nonpos_of_nonneg h hc.1.le]
  have hp' : 256 ≤ p := by nlinarith [mul_nonneg hp₀.le (sub_nonneg.mpr hc.2)]
  have hw₀ : 0<w := by linarith
  have hτ : 0<w/p := div_pos hw₀ hp₀
  obtain ⟨D,hDlen,hD,hDg⟩ := step
  have hkp := (layer_separation hc.1 hc.2 hp (by linarith : 1024 ≤ w) 0).1
  have hk : 0 < layerCount w p (advance d) := by
    by_contra! h
    have he : layerCount w p (advance d)=0 := by omega
    rw [he] at hkp
    simp at hkp
    linarith
  have hDne : D ≠ [] := fun he => (Nat.ne_of_gt (Nat.mul_pos hk (one_le_packingBound_thirtyTwo (d+2))))
    (by simpa [he] using hDlen.symm)
  induction m with
  | zero => exact ⟨[],by simp,by simp; exact .nil _,by simp [LocalGates]⟩
  | succ m ih =>
    obtain ⟨A,ha,hA,hAg⟩ := ih
    obtain ⟨B,hb,hB,hBg⟩ := translate_step hw₀ (by linarith : 2≤p) hc.1.le
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hτ.le) (by linarith : 3*w≤3*w+w/p) hDne hD hDg
    have hlen : 3*w+w/p+m*(w/p) = 3*w+(m+1:ℕ)*(w/p) := by push_cast; ring
    have hlen' : 3*w+w/p+m*(w/p)-w/p = 3*w+m*(w/p) := by ring
    rw [hlen'] at hB
    rw [hlen] at hB
    refine ⟨B++A,by simp [hb,hDlen,ha,Nat.succ_mul,Nat.add_comm],hB.append hA,?_⟩
    intro L hL j
    rcases List.mem_append.mp hL with h|h
    · obtain ⟨cfg,hcfg,he,hh,hs⟩ := hBg L h j
      exact ⟨cfg,hcfg,he,hh,fun x hx => by linarith [hs x hx,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hτ.le]⟩
    · exact hAg L h j

theorem fixed_of_unit_shortening {d : ℕ} {r w micro : ℝ} {p n : ℕ} (hn : 2 ≤ n)
    (hp : 256 ≤ (p:ℝ)*advance d) (hw : 64*(p:ℝ) ≤ w) (step : UnitShortening d r w p micro) :
    ∃ C : Circuit (Hairpin.Ambient d), C.length = ((n-2)*p)*(layerCount w p (advance d)*depth d) ∧
      C.Transforms (tube d r w p (advance d) (((n:ℝ)+1)*w)) (tube d r w p (advance d) (3*w)) ∧
      LocalGates d micro (2*w) C ∧ finalTube d r w (advance d) ⊆ tube d r w p (advance d) (3*w) := by
  obtain ⟨C,h₁,h₂,h₃⟩ := iterate_unit_shortening hp hw step ((n-2)*p)
  have hc := advance_bounds d
  have hp' : 0<p := by
    by_contra! h
    have he : p=0 := by omega
    simp [he] at hp
    norm_num at hp
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hp'
  have hlen := terminal_length n p hn hp' w
  rw [show 3*w+(((n-2)*p:ℕ):ℝ)*(w/p) = ((n:ℝ)+1)*w by linarith] at h₂
  exact ⟨C,h₁,h₂,h₃,final_subset (by linarith) hp₀ hc.1.le⟩

variable {d : ℕ} (F : SmoothDiskEmbedding (d+2)) (ν : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (hR : 0 < R)
variable (hinj : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))
include hR hinj in
theorem unit_shortening {r w p micro : ℝ} (hcurv : F.toImmersedRegion.CurvatureBound ν R)
    (hreach : w/10 ≤ R) (hp : 256 ≤ p*advance d) (hw : 64*p ≤ w)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (complete : ∀ x, stripStart w (3*w+w/p)-2 ≤ x 0 →
      (x ∈ F.image ↔ x ∈ tube d r w p (advance d) (3*w+w/p))) : UnitShortening d r w p micro := by
  exact shortening_step F ν hR hinj hcurv hreach hp hw
    (by linarith : 3*w ≤ 3*w+w/p-w/p) hμ hμ' complete

include hR hinj in
theorem all_steps {r w p micro : ℝ} (hcurv : F.toImmersedRegion.CurvatureBound ν R)
    (hreach : w/10 ≤ R) (hp : 256 ≤ p*advance d) (hw : 64*p ≤ w)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (complete : ∀ x, stripStart w (3*w+w/p)-2 ≤ x 0 →
      (x ∈ F.image ↔ x ∈ tube d r w p (advance d) (3*w+w/p))) (m : ℕ) :
    ∃ C : Circuit (Hairpin.Ambient d), C.length = m*(layerCount w p (advance d)*depth d) ∧
      C.Transforms (tube d r w p (advance d) (3*w+m*(w/p))) (tube d r w p (advance d) (3*w)) ∧
      LocalGates d micro (2*w) C := by
  exact iterate_unit_shortening hp hw (unit_shortening F ν hR hinj hcurv hreach hp hw hμ hμ' complete) m

include hR hinj in
theorem shorten_to_fixed {r w micro : ℝ} {p n : ℕ} (hn : 2 ≤ n) (hcurv : F.toImmersedRegion.CurvatureBound ν R)
    (hreach : w/10 ≤ R) (hp : 256 ≤ (p:ℝ)*advance d) (hw : 64*(p:ℝ) ≤ w)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (complete : ∀ x, stripStart w (3*w+w/p)-2 ≤ x 0 →
      (x ∈ F.image ↔ x ∈ tube d r w p (advance d) (3*w+w/p))) :
    ∃ C : Circuit (Hairpin.Ambient d), C.length = ((n-2)*p)*(layerCount w p (advance d)*depth d) ∧
      C.Transforms (tube d r w p (advance d) (((n:ℝ)+1)*w)) (tube d r w p (advance d) (3*w)) ∧
      LocalGates d micro (2*w) C ∧ finalTube d r w (advance d) ⊆ tube d r w p (advance d) (3*w) := by
  exact fixed_of_unit_shortening hn hp hw (unit_shortening F ν hR hinj hcurv hreach hp hw hμ hμ' complete)

end ExtendibilityPaper.SectionNine.Retraction

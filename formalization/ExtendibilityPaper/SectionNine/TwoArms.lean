import ExtendibilityPaper.SectionNine.ArmIteration

/-! # Simultaneous elongation of the two straight arm blocks -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.TameGrowth
open ExtendibilityPaper.Geometry.MicroRecipe Set Metric

def seed (d : ℕ) (W : ℝ) : Set (Ambient d) := closedBall 0 (W/2) ∩ {x | 0 ≤ x 0}

def armStrip (d : ℕ) (W L : ℝ) : Set (Ambient d) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ L ∧ ‖transverse d x‖ ≤ W/2 ∧ x ∉ baseErasure d W (W/2)}

def shift (d : ℕ) (y : ℝ) (S : Set (Ambient d)) : Set (Ambient d) :=
  (fun p => plane d 0 y+p) '' S

/-- The displacement of the second coordinate is bounded by the full
transverse distance to the axis. -/
theorem second_transverse_le (d : ℕ) (p : Ambient d) : |p 1| ≤ ‖transverse d p‖ := by
  simpa [transverse,Real.norm_eq_abs] using PiLp.norm_apply_le (transverse d p) 1

private theorem strip_pass (d : ℕ) {W L micro : ℝ} (hW : 65536 ≤ advance d*W)
    (hs : 10 ≤ stride d W) (hμ : 0 < micro)
    (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2)) {k : ℕ} (hk : 0 < k)
    (hL : L ≤ (k:ℝ)*stride d W) (y : ℝ) :
    ∃ C : Circuit (Ambient d), C ≠ [] ∧ C.Transforms (shift d y (seed d W)) (shift d y (armStrip d W L)) ∧
      ∀ K ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        K.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧
          ‖z‖ ≤ |y|+(k:ℝ)*stride d W+2*W ∧ ∀ p ∈ cfg.support, 0 ≤ p 0 ∧ |p 1-y| ≤ W := by
  let T := fun p : Ambient d => plane d 0 y+p
  have hc := advance_bounds d
  have hw : 0 < W := by by_contra! hn; linarith [mul_nonpos_of_nonneg_of_nonpos hc.1.le hn]
  have hR : W/2 ≤ headRadius d W := by dsimp [headRadius]; linarith [hc.1]
  have hf : ArmFront d W 0 (W/2) (seed d W) := by
    intro p hp _
    simp [seed,plane,hp]
  obtain ⟨C,hlen,hr,hg⟩ := arm_circuit d le_rfl hR hW hs hμ hμ' hf k
  have hfloor : 0 < ⌊advance d*W/2048⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hd : 0 < depth d := one_le_packingBound_thirtyTwo (d+2)
  have hne : C ≠ [] := by
    intro he
    have hpos := Nat.mul_pos hk (Nat.mul_pos hfloor hd)
    rw [← hlen,he] at hpos
    exact (Nat.lt_irrefl 0 hpos)
  have hkeep : armStrip d W L ⊆ stages d W (W/2) (seed d W) k := by
    intro p hp
    exact strip_in_stages d hf le_rfl hs k hp.1 (hp.2.1.trans hL) hp.2.2.1 hw.le hp.2.2.2
  have hT : Function.Injective T := add_right_injective _
  refine ⟨C.image T hT,?_,(hr.mono_target hne hkeep).image T hT,?_⟩
  · intro hnil
    have hh := congrArg List.length hnil
    simp only [Circuit.image_length,List.length_nil,List.length_eq_zero_iff] at hh
    exact hne hh
  intro K hK j
  obtain ⟨K₀,hK₀,rfl⟩ := List.mem_map.mp hK
  obtain ⟨cfg,hcfg,he,z,hz,hsu,hp⟩ := hg K₀ hK₀ j
  refine ⟨cfg.translate (plane d 0 y),standardScheduledConfigurations_translate hcfg _,
    by change (K₀.gate j).image T = _; rw [he]; exact (cfg.toGate_translate _).symm,
    T z,?_,?_,?_,?_⟩
  · rw [Configuration.support_translate]; exact ⟨z,hz,rfl⟩
  · rw [Configuration.support_translate]
    rintro _ ⟨p,hp,rfl⟩
    simpa [T,mem_ball] using hsu hp
  · obtain ⟨hx,hy,hax⟩ := hp z hz
    have hn := norm_axial_split d z
    have hsum : ‖z‖ ≤ z 0+‖transverse d z‖ := by
      nlinarith [norm_nonneg z,norm_nonneg (transverse d z),mul_nonneg hx (norm_nonneg (transverse d z))]
    have htri := norm_add_le (plane d 0 y) z
    have hy' : ‖plane d 0 y‖ = |y| := by simp [plane,norm_smul,Real.norm_eq_abs]
    rw [hy'] at htri
    dsimp [T]; linarith
  · rw [Configuration.support_translate]
    rintro _ ⟨p,h,rfl⟩
    obtain ⟨hx,ht,_⟩ := hp p h
    simpa using And.intro hx ((second_transverse_le d p).trans ht)

private theorem shifted_seed_band (d : ℕ) (W y : ℝ) {p : Ambient d} (hp : p ∈ shift d y (seed d W)) :
    |p 1-y| ≤ W/2 := by
  obtain ⟨q,hq,rfl⟩ := hp
  have hn : ‖q‖ ≤ W/2 := by simpa [mem_closedBall] using hq.1
  have hc := (PiLp.norm_apply_le q 1).trans hn
  simpa [Real.norm_eq_abs] using hc

private theorem shifted_strip_band (d : ℕ) (W y L : ℝ) {p : Ambient d} (hp : p ∈ shift d y (armStrip d W L)) :
    |p 1-y| ≤ W/2 := by
  obtain ⟨q,hq,rfl⟩ := hp
  simpa using (second_transverse_le d q).trans hq.2.2.1

/-- The two cap chains work in the same ambient space. Their supports are
disjoint from the opposite arm and from arbitrary retained material in the
open backward half-space. -/
theorem two_arm_circuit (d : ℕ) {W L micro r : ℝ} (hW : 65536 ≤ advance d*W)
    (hs : 10 ≤ stride d W) (hsep : W < r) (hμ : 0 < micro)
    (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2)) {k : ℕ} (hk : 0 < k)
    (hL : L ≤ (k:ℝ)*stride d W) (B : Set (Ambient d)) (hB : ∀ p ∈ B, p 0 < 0) :
    ∃ C : Circuit (Ambient d), C ≠ [] ∧
      C.Transforms (shift d r (seed d W) ∪ shift d (-r) (seed d W) ∪ B)
        (shift d r (armStrip d W L) ∪ shift d (-r) (armStrip d W L) ∪ B) ∧
      ∀ K ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        K.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧
          ‖z‖ ≤ |r|+(k:ℝ)*stride d W+2*W ∧ ∀ p ∈ cfg.support, 0 ≤ p 0 := by
  have hc := (advance_bounds d).1
  have hw : 0 < W := by by_contra! h; linarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]
  obtain ⟨P,hPpos,hp,hgp⟩ := strip_pass d hW hs hμ hμ' hk hL r
  obtain ⟨N,_,hn,hgn⟩ := strip_pass d hW hs hμ hμ' hk hL (-r)
  have hpb : ∀ K ∈ P, ∀ j, Disjoint (shift d (-r) (seed d W) ∪ B) (K.gate j).support := by
    intro K hK j
    obtain ⟨cfg,_,he,z,_,_,_,hband⟩ := hgp K hK j
    rw [he]; apply disjoint_left.mpr
    rintro x (hx | hx) hh
    · have h₁ := (abs_le.mp (shifted_seed_band d W (-r) hx)).2
      have h₂ := (abs_le.mp (hband x hh).2).1
      linarith
    · exact (hB x hx).not_ge (hband x hh).1
  have hnb : ∀ K ∈ N, ∀ j, Disjoint (shift d r (armStrip d W L) ∪ B) (K.gate j).support := by
    intro K hK j
    obtain ⟨cfg,_,he,z,_,_,_,hband⟩ := hgn K hK j
    rw [he]; apply disjoint_left.mpr
    rintro x (hx | hx) hh
    · have h₁ := (abs_le.mp (shifted_strip_band d W r L hx)).1
      have h₂ := (abs_le.mp (hband x hh).2).2
      linarith
    · exact (hB x hx).not_ge (hband x hh).1
  have hp' := hp.union_untouched hpb
  have hn' := hn.union_untouched hnb
  rw [← union_assoc,← union_assoc] at hp' hn'
  rw [union_comm (shift d (-r) (seed d W)),union_comm (shift d (-r) (armStrip d W L))] at hn'
  refine ⟨P++N,fun h => hPpos (List.append_eq_nil_iff.mp h).1,hp'.append hn',?_⟩
  intro K hK j
  rcases List.mem_append.mp hK with hp | hn
  · obtain ⟨cfg,hcfg,he,z,hz,hc,hz',hside⟩ := hgp K hp j
    exact ⟨cfg,hcfg,he,z,hz,hc,hz',fun p h => (hside p h).1⟩
  · obtain ⟨cfg,hcfg,he,z,hz,hc,hz',hside⟩ := hgn K hn j
    exact ⟨cfg,hcfg,he,z,hz,hc,by simpa using hz',fun p h => (hside p h).1⟩

end ExtendibilityPaper.SectionNine.Hairpin

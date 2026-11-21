import ExtendibilityPaper.SectionNine.Elongation
import ExtendibilityPaper.Geometry.RoundBallTranslate

/-! # Translated elongation passes along a straight arm -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.TameGrowth
open ExtendibilityPaper.Geometry.MicroRecipe Set Metric

def stride (d : ℕ) (W : ℝ) := (advance d)^2*W/4096
def headRadius (d : ℕ) (W : ℝ) := W/2+advance d/2

/-- Only the forward width-`W` strip must be free of additional sheets.
Other arms and arbitrary material may be present outside it. -/
def ArmFront (d : ℕ) (W a u : ℝ) (M : Set (Ambient d)) : Prop :=
  ∀ p : Ambient d, a ≤ p 0 → ‖transverse d p‖ ≤ W →
    (p ∈ M ↔ ‖p-plane d a 0‖ ≤ u)

def advanced (d : ℕ) (W a u : ℝ) (M : Set (Ambient d)) : Set (Ambient d) :=
  {p | (p ∈ M ∨ p-plane d a 0 ∈ capsule d W) ∧ p-plane d a 0 ∉ baseErasure d W u}

private theorem axis_sum (d : ℕ) (a b : ℝ) :
    plane d (a+b) 0 = plane d a 0+plane d b 0 := by simp [plane,add_smul]

private theorem sub_axis_twice (d : ℕ) (p : Ambient d) (a b : ℝ) :
    p-plane d a 0-plane d b 0 = p-plane d (a+b) 0 := by rw [axis_sum]; abel

private theorem transverse_bound (d : ℕ) (p : Ambient d) : ‖transverse d p‖ ≤ ‖p‖ := by
  nlinarith [norm_axial_split d p,sq_nonneg (p 0),norm_nonneg (transverse d p),norm_nonneg p]

private theorem nearer_right (d : ℕ) (p : Ambient d) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ p 0) :
    ‖p-plane d b 0‖ ≤ ‖p-plane d a 0‖ := by
  have h := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 2*p 0-a-b by linarith)
  nlinarith [norm_sub_axis_sq d p a,norm_sub_axis_sq d p b,norm_nonneg (p-plane d a 0),
    norm_nonneg (p-plane d b 0)]

theorem advance_window (d : ℕ) {W a u : ℝ} {M : Set (Ambient d)} (hF : ArmFront d W a u M)
    (hu : u ≤ W) :
    (fun p => plane d a 0+p) ⁻¹' M ∩ window d W = closedBall 0 u ∩ {x | 0 ≤ x 0} := by
  ext p
  have he : transverse d (plane d a 0+p) = transverse d p := by
    rw [← transverse_sub_axis d (plane d a 0+p) a]
    simp
  have hax : (plane d a 0+p) 0 = a+p 0 := by simp
  constructor
  · rintro ⟨hp,hx,hw⟩
    have h := (hF _ (by rw [hax]; linarith) (by rw [he]; exact (transverse_bound d p).trans hw)).mp hp
    exact ⟨by simpa [mem_closedBall] using h,hx⟩
  · rintro ⟨hp,hx⟩
    change 0 ≤ p 0 at hx
    have hnorm : ‖p‖ ≤ u := by simpa [mem_closedBall] using hp
    have hw := hnorm.trans hu
    refine ⟨(hF _ (by rw [hax]; linarith) (by rw [he]; exact (transverse_bound d p).trans hw)).mpr ?_,hx,hw⟩
    simpa using hnorm

/-- Beyond the new endpoint the capsule coincides exactly with its round
forward cap. This is the local input required to start the next pass. -/
theorem cap_past_end (d : ℕ) {W a : ℝ} (hs : 0 ≤ stride d W) (p : Ambient d)
    (hp : a+stride d W ≤ p 0) :
    p-plane d a 0 ∈ capsule d W ↔ ‖p-plane d (a+stride d W) 0‖ ≤ headRadius d W := by
  constructor
  · rintro ⟨_,b,hb,hbs,hd⟩
    rw [dist_eq_norm,sub_axis_twice] at hd
    exact (nearer_right d p (show a+b ≤ a+stride d W by dsimp [stride]; linarith) hp).trans hd
  · intro hn
    refine ⟨by simp; linarith,stride d W,hs,le_rfl,?_⟩
    rw [dist_eq_norm,sub_axis_twice]
    exact hn

theorem advanced_front (d : ℕ) {W a u : ℝ} {M : Set (Ambient d)} (hF : ArmFront d W a u M)
    (hu : u ≤ headRadius d W) (hs : 10 ≤ stride d W) :
    ArmFront d W (a+stride d W) (headRadius d W) (advanced d W a u M) := by
  intro p hp hlat
  have hax : a ≤ p 0 := by linarith
  have hsafe : p-plane d a 0 ∉ baseErasure d W u := by
    intro he
    have hx := he.2.1
    simp at hx
    linarith
  constructor
  · rintro ⟨hm,_⟩
    rcases hm with hm | hm
    · exact ((nearer_right d p (by linarith : a ≤ a+stride d W) hp).trans ((hF p hax hlat).mp hm)).trans hu
    · exact (cap_past_end d (by linarith) p hp).mp hm
  · intro hn
    exact ⟨Or.inr ((cap_past_end d (by linarith) p hp).mpr hn),hsafe⟩

/-- Every translated gate is a literal standard recipe at the same physical
scale. The supporting ball stays inside the forward width-`W` neighborhood. -/
theorem translated_elongation (d : ℕ) {W a u micro : ℝ} (hu : W/2 ≤ u)
    (hu' : u ≤ headRadius d W) (hW : 65536 ≤ advance d*W)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    {M : Set (Ambient d)} (hF : ArmFront d W a u M) :
    ∃ C : Circuit (Ambient d), C.length = ⌊advance d*W/2048⌋₊*depth d ∧
      C.Transforms M (advanced d W a u M) ∧
      ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        L.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧
          ∀ p ∈ cfg.support, a ≤ p 0 ∧ ‖p-plane d a 0‖ ≤ W := by
  let T := fun p : Ambient d => plane d a 0+p
  have hc := advance_bounds d
  have hw : 0 < W := by by_contra! hn; linarith [mul_nonpos_of_nonneg_of_nonpos hc.1.le hn]
  have hw' : 65536 ≤ W := by nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) hw.le]
  have huW : u ≤ W := by dsimp [headRadius] at hu'; linarith [hc.2]
  obtain ⟨C,hlen,htr,hgate⟩ := elongation_step d hu hu' hW hμ hμ' (T ⁻¹' M) (advance_window d hF huW)
  have hT : Function.Injective T := add_right_injective _
  have hsurj : Function.Surjective T := fun p => ⟨p-plane d a 0,by simp [T]⟩
  have h := htr.image T hT
  rw [image_preimage_eq _ hsurj] at h
  have hin : T '' ((T ⁻¹' M ∪ capsule d W) \ baseErasure d W u) = advanced d W a u M := by
    ext p
    constructor
    · rintro ⟨q,⟨hq,he⟩,rfl⟩
      simpa [advanced,T] using And.intro hq he
    · rintro ⟨hm,he⟩
      exact ⟨p-plane d a 0,⟨hm.imp_left (by simpa [T]),he⟩,by simp [T]⟩
  refine ⟨C.image T hT,(Circuit.image_length ..).trans hlen,hin ▸ h,?_⟩
  intro L hL j
  obtain ⟨L₀,hL₀,rfl⟩ := List.mem_map.mp hL
  obtain ⟨cfg,hcfg,he,z,hz,hs,hwnd⟩ := hgate L₀ hL₀ j
  refine ⟨cfg.translate (plane d a 0),standardScheduledConfigurations_translate hcfg _,
    by change (L₀.gate j).image T = _; rw [he]; exact (cfg.toGate_translate _).symm,
    T z,?_,?_,?_⟩
  · rw [Configuration.support_translate]
    exact ⟨z,hz,rfl⟩
  · rw [Configuration.support_translate]
    rintro p ⟨q,hq,rfl⟩
    simpa [T,mem_ball] using hs hq
  · rw [Configuration.support_translate]
    rintro p ⟨q,hq,rfl⟩
    obtain ⟨hx,hd⟩ := hwnd hq
    simp [T,hx,hd]

def radiusAt (d : ℕ) (W u : ℝ) (k : ℕ) := if k=0 then u else headRadius d W

def stages (d : ℕ) (W u : ℝ) (M : Set (Ambient d)) : ℕ → Set (Ambient d)
  | 0 => M
  | k+1 => advanced d W ((k:ℝ)*stride d W) (radiusAt d W u k) (stages d W u M k)

theorem stages_front (d : ℕ) {W u : ℝ} {M : Set (Ambient d)} (hF : ArmFront d W 0 u M)
    (hu' : u ≤ headRadius d W) (hs : 10 ≤ stride d W) (k : ℕ) :
    ArmFront d W ((k:ℝ)*stride d W) (radiusAt d W u k) (stages d W u M k) := by
  induction k with
  | zero => simpa [stages,radiusAt] using hF
  | succ k ih =>
    have hrad : radiusAt d W u k ≤ headRadius d W := by simp [radiusAt]; split <;> simp_all
    simpa [stages,radiusAt,Nat.cast_succ,add_mul] using advanced_front d ih hrad hs

/-- A single fixed base erasure suffices throughout all translated passes.
Every later erasure is strictly outside the desired cylinder of radius W/2. -/
theorem strip_in_stages (d : ℕ) {W u : ℝ} {M : Set (Ambient d)} (hF : ArmFront d W 0 u M)
    (hu : W/2 ≤ u) (hs : 10 ≤ stride d W) (k : ℕ) {p : Ambient d}
    (hx : 0 ≤ p 0) (hend : p 0 ≤ (k:ℝ)*stride d W) (hy : ‖transverse d p‖ ≤ W/2)
    (hw : 0 ≤ W) (hkeep : p ∉ baseErasure d W u) : p ∈ stages d W u M k := by
  induction k with
  | zero =>
    have he : p 0 = 0 := by simpa using le_antisymm (by simpa using hend) hx
    have hp := norm_axial_split d p
    rw [he] at hp
    apply (hF p hx (by linarith)).mpr
    simp only [plane,zero_smul,add_zero,sub_zero]
    nlinarith [norm_nonneg p,norm_nonneg (transverse d p)]
  | succ k ih =>
    let a := (k:ℝ)*stride d W
    change p ∈ advanced d W a (radiusAt d W u k) (stages d W u M k)
    constructor
    · by_cases hold : p 0 ≤ a
      · exact Or.inl (ih hold)
      · refine Or.inr ⟨by simp; linarith, p 0-a,by linarith,?_,?_⟩
        · change p 0-a ≤ stride d W
          push_cast at hend
          dsimp [a]; linarith
        · rw [dist_eq_norm,sub_axis_twice]
          have hp : a+(p 0-a) = p 0 := by ring
          rw [hp]
          have hc := (advance_bounds d).1
          change ‖transverse d p‖ ≤ W/2+advance d/2
          linarith
    · by_cases hk : k=0
      · subst k; simpa [a,radiusAt,plane] using hkeep
      · intro he
        have hh := he.2.2
        rw [transverse_sub_axis] at hh
        simp only [radiusAt,if_neg hk,headRadius] at hh
        linarith

/-- Arbitrarily many translations fit together as a single actual circuit.
All supports lie ahead of the starting plane, in a fixed width-W strip. -/
theorem arm_circuit (d : ℕ) {W u micro : ℝ} {M : Set (Ambient d)}
    (hu : W/2 ≤ u) (hu' : u ≤ headRadius d W) (hW : 65536 ≤ advance d*W)
    (hs : 10 ≤ stride d W) (hμ : 0 < micro)
    (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2)) (hF : ArmFront d W 0 u M) (k : ℕ) :
    ∃ C : Circuit (Ambient d), C.length = k*(⌊advance d*W/2048⌋₊*depth d) ∧
      C.Transforms M (stages d W u M k) ∧
      ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        L.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧
          ∀ p ∈ cfg.support, 0 ≤ p 0 ∧ ‖transverse d p‖ ≤ W ∧ p 0 ≤ (k:ℝ)*stride d W+W := by
  induction k with
  | zero => exact ⟨[],by simp,.nil _,by simp⟩
  | succ k ih =>
    obtain ⟨A,hA,hrA,hgA⟩ := ih
    have hfront := stages_front d hF hu' hs k
    have hrlo : W/2 ≤ radiusAt d W u k := by
      unfold radiusAt
      split
      · exact hu
      · dsimp [headRadius]; linarith [(advance_bounds d).1]
    have hrhi : radiusAt d W u k ≤ headRadius d W := by unfold radiusAt; split <;> first | exact hu' | rfl
    obtain ⟨B,hB,hrB,hgB⟩ := translated_elongation d hrlo hrhi hW hμ hμ' hfront
    refine ⟨A++B,by simp [hA,hB,Nat.succ_mul],hrA.append hrB,?_⟩
    intro L hL j
    rcases List.mem_append.mp hL with hL | hL
    · obtain ⟨cfg,hcfg,he,z,hz,hsu,hp⟩ := hgA L hL j
      refine ⟨cfg,hcfg,he,z,hz,hsu,?_⟩
      intro p h
      obtain ⟨h1,h2,h3⟩ := hp p h
      exact ⟨h1,h2,by push_cast; linarith⟩
    · obtain ⟨cfg,hcfg,he,z,hz,hsu,hp⟩ := hgB L hL j
      refine ⟨cfg,hcfg,he,z,hz,hsu,?_⟩
      intro p h
      obtain ⟨hlo,hn⟩ := hp p h
      have htb := transverse_bound d (p-plane d ((k:ℝ)*stride d W) 0)
      rw [transverse_sub_axis] at htb
      have hcoord := (abs_le.mp ((coordinate_clearance d p (plane d ((k:ℝ)*stride d W) 0) 0).trans
        (show dist p _ ≤ W by simpa [dist_eq_norm] using hn))).2
      rw [plane_zero] at hcoord
      refine ⟨(mul_nonneg (Nat.cast_nonneg _) (by linarith)).trans hlo,htb.trans hn,?_⟩
      push_cast; linarith

end ExtendibilityPaper.SectionNine.Hairpin

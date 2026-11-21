import ExtendibilityPaper.SectionNine.ShorteningSchedule
import ExtendibilityPaper.Geometry.SmoothDiskParallelTameness
import ExtendibilityPaper.Geometry.TameGrowthPhysicalCircuit

/-! Real Section 5 circuits on the successive outward offsets of a
compact, smoothly capped end. The same outward foot coordinates apply
throughout the process. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionNine.Retraction
open Set Metric Geometry Geometry.TameGrowth Geometry.MicroRecipe
open Hairpin
open scoped Manifold

variable {d : ℕ} (F : SmoothDiskEmbedding (d+2)) (ν : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (hR : 0 < R)
variable (hinj : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))

abbrev label (n : RoundBall.Boundary (d+2)) (s : ℝ) :=
  F.boundaryMap n+s • (F.outwardNormal ν hR hinj).map n

abbrev axial (n : RoundBall.Boundary (d+2)) (s : ℝ) := label F ν hR hinj n s 0

theorem axial_lipschitz (n : RoundBall.Boundary (d+2)) (t s : ℝ) :
    |axial F ν hR hinj n t-axial F ν hR hinj n s| ≤ |t-s| := by
  have ht := coordinate_clearance d (label F ν hR hinj n t) (label F ν hR hinj n s) 0
  rw [dist_eq_norm] at ht
  simpa [label,←sub_smul,norm_smul,(F.outwardNormal ν hR hinj).norm_one,Real.norm_eq_abs] using ht

private def bump {N : Type*} (a : ℝ) (z : N × ℝ) : N × ℝ := (z.1,a+z.2)
private theorem bump_injective {N : Type*} (a : ℝ) : Function.Injective (bump (N := N) a) := by
  rintro ⟨n,t⟩ ⟨m,s⟩ h
  have ht := congrArg Prod.snd h
  exact Prod.ext (show n=m from congrArg (fun z : N × ℝ => z.1) h) (add_left_cancel ht)

def diskPlacement (z : RoundBall.Boundary (d+2) × ℝ) := label F ν hR hinj z.1 z.2

private theorem compose_gate {X Y Z : Type*} (g : Gate X) (f : X → Y) (j : Y → Z) :
    (g.image f).image j = g.image (j ∘ f) := by cases g; simp [Gate.image,Set.image_image]

/-- A pass at height m c uses an actual offset disk, so the Section 5
local theorem always runs with zero relative start height. -/
theorem disk_pass {micro q : ℝ} (hcurv : F.toImmersedRegion.CurvatureBound ν R)
    (hscale : 512 ≤ R) (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (m : ℕ) (ha : advance d*m ≤ R/4) :
    ∃ C : Circuit (RoundBall.Boundary (d+2) × ℝ), C.length = depth d ∧
      C.Transforms (stage (axial F ν hR hinj) q (advance d) m)
        (stage (axial F ν hR hinj) q (advance d) (m+1)) ∧
      ∀ L ∈ C, ∀ j, (∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        (L.gate j).image (diskPlacement F ν hR hinj) = cfg.toGate ∧
          ∃ b ∈ cfg.support, cfg.support ⊆ ball b 1) ∧
        ∀ z ∈ (L.gate j).support, |z.2-advance d*m| ≤ 2*advance d ∧
          q+8*m ≤ diskPlacement F ν hR hinj z 0 := by
  let c := advance d
  let a := c*(m:ℝ)
  have hc := advance_bounds d
  have ha₀ : 0 ≤ a := mul_nonneg hc.1.le (Nat.cast_nonneg m)
  have ha' : |a| ≤ R/4 := (abs_of_nonneg ha₀).trans_le ha
  let G := F.smoothOuterDisk ν hR hinj a ha' hcurv
  let v := F.smoothParallelNormal ν hR hinj a ha' hcurv
  let Nt : Set (RoundBall.Boundary (d+2)) := {n | q+8*m+4 ≤ axial F ν hR hinj n a}
  have hG (n) : G.boundaryMap n = label F ν hR hinj n a := F.smoothOuterDisk_boundaryMap ν hR hinj a ha' hcurv n
  obtain ⟨C,Y,hlen,htr,hadd,_,_,herase,hg,hs,_⟩ :=
    (F.smoothParallelNormal_curvature_half ν hR hinj a ha' hcurv).exists_local_growth_circuit
      (half_pos hR) (r₁ := 1) (by norm_num) (by linarith) hμ hμ' (start := 0) (by norm_num) Nt
  let D := C.image (bump a) (bump_injective a)
  have hd : D.length = depth d := (Circuit.image_length ..).trans hlen
  have hD : D ≠ [] := by intro h; rw [h] at hd; exact (Nat.ne_of_gt (one_le_packingBound_thirtyTwo (d+2))) hd.symm
  have hax (L) (hL : L ∈ C) (j) (z) (hz : z ∈ (L.gate j).support) :
      q+8*m+3 ≤ axial F ν hR hinj z.1 a := by
    obtain ⟨n,hn,hclose⟩ := (hs L hL j hz).1
    have hh := (ENNReal.ofReal_lt_ofReal_iff'.mp
      ((G.toImmersedRegion.ambient_norm_sub_le_boundaryEDist n z.1).trans_lt hclose)).1
    change ‖G.boundaryMap n-G.boundaryMap z.1‖ < 1 at hh
    rw [hG,hG] at hh
    have hcoord := coordinate_clearance d (label F ν hR hinj n a) (label F ν hR hinj z.1 a) 0
    rw [dist_eq_norm] at hcoord
    have hminus := (abs_lt.mp (hcoord.trans_lt hh)).2
    change q+8*m+4 ≤ axial F ν hR hinj n a at hn
    change axial F ν hR hinj n a-axial F ν hR hinj z.1 a < 1 at hminus
    linarith
  have hbase : (bump a) '' {z : RoundBall.Boundary (d+2) × ℝ | z.2 ≤ 0} = {z | z.2 ≤ a} := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      change a+y.2 ≤ a
      exact add_le_of_nonpos_right (show y.2 ≤ 0 from hy)
    · intro hz
      exact ⟨(z.1,z.2-a),show z.2-a ≤ 0 from sub_nonpos.mpr hz,Prod.ext rfl (by simp [bump])⟩
  have htr' := htr.image (bump a) (bump_injective a)
  rw [hbase] at htr'
  refine ⟨D,hd,pass_on_stage _ hc.1 hc.2 m ?_ hD htr' ?_ ?_ ?_,?_⟩
  · intro n
    have h := axial_lipschitz F ν hR hinj n (c*(m+1:ℕ)) a
    simpa [a,Nat.cast_add,Nat.cast_one,mul_add,c,abs_of_nonneg hc.1.le] using h
  · intro z hx ht
    refine ⟨(z.1,z.2-a),hadd ⟨hx,?_⟩,Prod.ext rfl (by simp [bump])⟩
    change z.2-a ≤ 0+c
    change z.2 ≤ a+c at ht
    linarith
  · intro z ht
    refine ⟨(z.1,z.2-a),?_,Prod.ext rfl (by simp [bump])⟩
    by_contra h
    change z.2 ≤ a-c/6 at ht
    have he := (herase ⟨show z.2-a ≤ 0 by linarith [hc.1],h⟩).2
    change 0-c/6 < z.2-a at he
    linarith
  · intro L hL
    obtain ⟨L₀,hL₀,rfl⟩ := List.mem_map.mp hL
    rintro j z ⟨y,hy,rfl⟩
    exact le_trans (by linarith : q+8*(m:ℝ) ≤ q+8*m+3) (hax _ hL₀ j y hy)
  · intro L hL
    obtain ⟨L₀,hL₀,rfl⟩ := List.mem_map.mp hL
    intro j
    obtain ⟨cfg,hcfg,he,_,b,hb,hb',_⟩ := hg L₀ hL₀ j
    have hcoord : diskPlacement F ν hR hinj ∘ bump a = G.toImmersedRegion.sourceOffsetMap v := by
      funext z
      change F.boundaryMap z.1+(a+z.2) • _ = G.boundaryMap z.1+z.2 • _
      rw [hG]
      change F.boundaryMap z.1+(a+z.2) • (F.outwardNormal ν hR hinj).map z.1 =
        (F.boundaryMap z.1+a • (F.outwardNormal ν hR hinj).map z.1)+z.2 • (F.outwardNormal ν hR hinj).map z.1
      rw [add_smul,add_assoc]
    refine ⟨⟨cfg,hcfg,?_,b,hb,hb'⟩,?_⟩
    · change ((L₀.gate j).image (bump a)).image _ = _
      rw [compose_gate,hcoord,he]
    · rintro z ⟨y,hy,rfl⟩
      obtain ⟨hl,hh⟩ := (hs L₀ hL₀ j hy).2
      change 0-2*c ≤ y.2 at hl
      change y.2 ≤ 0+2*c at hh
      have hab : |y.2| ≤ 2*c := abs_le.mpr ⟨by linarith,by linarith⟩
      have hΔ := axial_lipschitz F ν hR hinj y.1 a (a+y.2)
      rw [show a-(a+y.2) = -y.2 by ring,abs_neg] at hΔ
      have hlow := (abs_le.mp (hΔ.trans hab)).2
      change |a+y.2-a| ≤ 2*c ∧ q+8*m ≤ axial F ν hR hinj y.1 (a+y.2)
      exact ⟨by simpa using hab,by linarith [hax _ hL₀ _ _ hy,hc.2]⟩

end ExtendibilityPaper.SectionNine.Retraction

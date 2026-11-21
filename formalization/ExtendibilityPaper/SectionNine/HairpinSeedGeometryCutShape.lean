import ExtendibilityPaper.SectionNine.HairpinFixedTube
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryTracks
import ExtendibilityPaper.SectionNine.HairpinPhysicalRegisters

/-! The physical weak links and elongated channel outputs lie on the actual
two terminal material fingers, with unique arm labels even where the full
host has more than one sheet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.Shape
open Geometry Geometry.MicroRecipe Hairpin FiniteSystem GeometricCircuitRecovery MovingAnnuli
variable {d : ℕ} {W r R : ℝ} {m k : ℕ}

private theorem center_estimates (hW : 0<W) (hk : k≤m) :
    centerAt W m k≤ -(3/2)*W ∧ -centerAt W m k+W/2≤((m:ℝ)+2)*W := by
  have hc : (k:ℝ)≤m := by exact_mod_cast hk
  unfold centerAt firstCenter
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hc hW.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hW.le]

private theorem pair_on_arm {S : Set (Hairpin.Ambient d)} (hW : 0<W)
    (hk : k≤m) (hS : ∀ p∈S, -W/2≤p 0 ∧ p 0≤ -centerAt W m k ∧ ‖transverse d p‖≤W/2)
    {z : Hairpin.Ambient d} (hz : z∈place d (centerAt W m k) (pair d r S)) :
    ∃ i, 0≤(-z) 0 ∧ ‖-z-plane d ((-z) 0) (ordinate r i)‖≤W/2 := by
  obtain ⟨v,hv,rfl⟩ := hz
  have hshift (i : Bool) (y : ℝ) (hy : ordinate r i= -y) (p : Hairpin.Ambient d) (hp : p∈S) :
      let z:= -(plane d (centerAt W m k) 0 + (plane d 0 y+p))
      0≤z 0 ∧ ‖z-plane d (z 0) (ordinate r i)‖≤W/2 := by
    obtain ⟨hs,hc,ht⟩ := hS p hp
    let z := -(plane d (centerAt W m k) 0 + (plane d 0 y+p))
    have hx : z 0= -(centerAt W m k+p 0) := by simp [z]
    change 0≤z 0 ∧ _
    constructor
    · rw [hx]; linarith
    · have he : z-plane d (z 0) (ordinate r i)= -(transverse d p) := by
        rw [hx,hy]; unfold transverse z
        simp [plane,add_smul,neg_smul]; abel
      change ‖z-plane d (z 0) (ordinate r i)‖≤W/2
      rw [he,norm_neg]; exact ht
  rcases hv with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
  · exact ⟨true,hshift true r rfl p hp⟩
  · exact ⟨false,hshift false (-r) (by simp [ordinate]) p hp⟩

/-- A site in the physical chain output or its chosen weak link occurs on
one of the two capped terminal arms in the reflected shortening chart. -/
theorem site_on_terminal_arm (H : AmbientSpinSystem (Hairpin.Ambient d)) (hW : 0<W) (hk : k≤m)
    {s : H.Site} (hs : s∈outputSites H W r m k ∨ s∈linkSites H W r m k) :
    ∃ i, 0≤(-H.position s) 0 ∧ ‖-H.position s-plane d ((-H.position s) 0) (ordinate r i)‖≤W/2 := by
  have hb (p : Hairpin.Ambient d) (hp : p∈block d W) :
      -W/2≤p 0 ∧ p 0≤ -centerAt W m k ∧ ‖transverse d p‖≤W/2 :=
    ⟨hp.1.le,by linarith [hp.2.1,(center_estimates hW hk).1],hp.2.2⟩
  rcases hs with h | h
  · obtain ⟨_,p,hp,he⟩ := (mem_sites _ _ _).mp h
    rcases hp with h | h
    · exact pair_on_arm hW hk (S:=armStrip d W (remaining W m k))
        (fun u hu => ⟨by linarith [hu.1],hu.2.1,hu.2.2.1⟩) ⟨p,h,he⟩
    · exact pair_on_arm hW hk (S:=back d W) (fun u hu => hb u hu.1) ⟨p,h,he⟩
  · obtain ⟨_,p,hp,he⟩ := (mem_sites _ _ _).mp h
    exact pair_on_arm hW hk hb ⟨p,hp,he⟩

/-- Physical endpoint sites up to the cut already lie in the final tube.
They are precisely of the kind retained by the distal-only channel. -/
theorem output_in_final (H : AmbientSpinSystem (Hairpin.Ambient d)) (hW : 0<W) (hk : k≤m)
    {s : H.Site} (hs : s∈outputSites H W r m k) (hc : (-H.position s) 0≤W) :
    -H.position s∈Retraction.finalTube d r W (advance d) := by
  obtain ⟨i,h₀,h⟩ := site_on_terminal_arm H hW hk (Or.inl hs)
  exact (HairpinJoin.finalTube_proximal hW ⟨h₀,hc⟩).mpr ⟨i,h⟩

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.Shape
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.Shape.output_in_final do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

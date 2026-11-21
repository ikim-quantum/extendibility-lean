import ExtendibilityPaper.SectionNine.HairpinPhysicalShortening
import ExtendibilityPaper.SectionNine.HairpinRawRegisters

/-! The physical register split for each candidate weak link. The protected
register is chosen on the fixed final tube and lies in every elongated
endpoint. Every other retained input site is in the complementary register. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace ExtendibilityPaper.SectionNine.Hairpin
open Geometry Geometry.MicroRecipe Geometry.TameGrowth Set FiniteSystem GeometricCircuitRecovery
open Retraction

theorem prefix_is_distal {d : ℕ} (H : AmbientSpinSystem (Ambient d)) {w r : ℝ}
    (hw : 0<w) (hr : w<r) {m k : ℕ} (hk : k≤m)
    (i : H.Site) (hi : i ∈ prefixSites (bendSites H hw hr m) (linkSites H w r m) k) :
    5*w/4 < (-H.position i) 0 := by
  have hh := physical_prefix_behind (r:=r) hw.le (passes d w m) (bendSites H hw hr m)
    (bendSites_behind hw hr m) k i hi
  unfold firstCenter at hh
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast hk
  simp
  nlinarith [mul_le_mul_of_nonneg_right hkm hw.le]

theorem proximal_in_elongated {d : ℕ} (H : AmbientSpinSystem (Ambient d)) {w r p : ℝ}
    (hw : 80≤w) (hr : w<r) (hp : 0<p) (hs : 10≤stride d w) {m k : ℕ} (hm : 1≤m) (hk : k≤m)
    {i : H.Site} (hZ : -H.position i ∈ finalTube d r w (advance d))
    (hnear : (-H.position i) 0 ≤ 5*w/4) : i ∈ outputSites H w r m k := by
  have hw' : 0<w := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hL : 3*w ≤ ((m:ℝ)+2)*w := by nlinarith [mul_le_mul_of_nonneg_right hm' hw'.le]
  have hS := (front_fixed (r:=r) hw' hp hL hnear).mpr hZ
  have h := reflected_input_sites H hw hr hs m k hk i hS
  exact (Finset.mem_union.mp h).resolve_left (fun he => hnear.not_gt (prefix_is_distal H hw' hr hk i he))

/-- Distal channel with its actual spin supports. The identity factor I is
the proximal part of the fixed target. J is the complementary raw register
used in the small-CMI chain. -/
theorem distal_physical_registers {d : ℕ} (H : AmbientSpinSystem (Ambient d)) (g : GlobalState H.siteBasis)
    {w r micro : ℝ} {p m k : ℕ} (hw : 80≤w) (hr : w<r) (hs : 10≤stride d w)
    (hp : 256 ≤ (p:ℝ)*advance d) (hw64 : 64*(p:ℝ) ≤ w)
    (hg : MicroExtendible H g micro 1) (step : UnitShortening d r w p micro) (hm : 1≤m) (hk : k≤m) :
    let O := outputSites H w r m k
    let P := prefixSites (bendSites H (by linarith) hr m) (linkSites H w r m) k
    let Z := finalTube d r w (advance d)
    let S := Retraction.tube d r w p (advance d) (((m:ℝ)+2)*w)
    ∃ (I K L : Finset H.Site) (hi : I ⊆ O) (hIK : Disjoint I K) (hIL : Disjoint I L)
      (T : QChannel (Basis H.siteBasis K) (Basis H.siteBasis L)),
      K ⊆ (O \ I) ∪ P ∧
      (∀ i, i∈I ↔ -H.position i ∈ Z ∧ (-H.position i) 0 ≤ 5*w/4) ∧
      (∀ i, i∈K ↔ -H.position i ∈ S ∧ 5*w/4 < (-H.position i) 0) ∧
      (∀ i, i∈L ↔ -H.position i ∈ Z ∧ 5*w/4 < (-H.position i) 0) ∧
      (T.ancilla (Basis H.siteBasis I)).mapState (jointState g hIK) = jointState g hIL := by
  let H' := reflectedSystem H
  let Z := finalTube d r w (advance d)
  let D := Z ∩ {x | x 0 ≤ 5*w/4}
  have hc := advance_bounds d
  have hp' : (0:ℝ)<p := lt_of_not_ge fun h => by nlinarith [mul_nonpos_of_nonpos_of_nonneg h hc.1.le]
  have hw' : 0<w := by linarith
  have hZ : Bornology.IsBounded Z := (tube_bounded (r:=r) (w:=w) (p:=(p:ℝ)) (len:=3*w) hc.1.le).subset
    (final_subset hw' hp' hc.1.le)
  let I := H'.regionSites D (hZ.subset inter_subset_left)
  have hI (i : H.Site) : i∈I ↔ -H.position i ∈ Z ∧ (-H.position i) 0 ≤ 5*w/4 :=
    H'.mem_regionSites D _ i
  have hi : I ⊆ outputSites H w r m k := fun i hi => proximal_in_elongated H hw hr hp' hs hm hk
    ((hI i).mp hi).1 ((hI i).mp hi).2
  have hg' : MicroExtendible H' g micro 1 := microExtendible_reframe H _ g hg
  obtain ⟨hS,hZ',hIK,hIL,T,hT⟩ := shortening_distal_of_step (H:=H') g (n:=m+1) (by omega)
    hg' hp hw64 step I (fun i hi => ((hI i).mp hi).2)
  refine ⟨I,_,_,hi,hIK,hIL,T,?_,hI,?_,?_,hT⟩
  · intro i h
    obtain ⟨hgeom,hfar⟩ := (H'.mem_regionSites _ hS i).mp h
    change -H.position i ∈ Retraction.tube d r w p (advance d) (((((m+1):ℕ):ℝ)+1)*w) at hgeom
    rw [show (((m+1:ℕ):ℝ)+1)=(m:ℝ)+2 by push_cast; ring] at hgeom
    have hraw := reflected_input_sites H hw hr hs m k hk i hgeom
    rcases Finset.mem_union.mp hraw with hP|hO
    · exact Finset.mem_union_right _ hP
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hO,fun h => (hI i).mp h |>.2 |>.not_gt hfar⟩)
  · intro i
    rw [H'.mem_regionSites]
    change (-H.position i ∈ Retraction.tube d r w p (advance d) (((((m+1):ℕ):ℝ)+1)*w) ∧ _) ↔ _
    rw [show (((m+1:ℕ):ℝ)+1)=(m:ℝ)+2 by push_cast; ring]
    rfl
  · exact H'.mem_regionSites _ hZ'

end ExtendibilityPaper.SectionNine.Hairpin

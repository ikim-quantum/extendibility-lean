import ExtendibilityPaper.SectionNine.BridgeCapPhysicalRounding
import ExtendibilityPaper.SectionNine.BridgeCapStandardAttachment

/-! The reference corner smoothing can be carried out in any preassigned
open neighborhood of the two material rims. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E

def attachingRims (m : ℕ) : Set (ℝ × Ambient m) :=
  ({-3,3}:Set ℝ) ×ˢ sphere (0:Ambient m) 1

private theorem window_at_rims {U : Set P} (op : IsOpen U) (covers : attachingRims m⊆U) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1/2 ∧ ∀ t (x : E), abs (|t|-3)<ε → abs (‖x‖-1)<ε → (t,x)∈U := by
  let G (s : ℝ) (p : (ℝ × ℝ) × E) : P := (s*p.1.1,p.1.2 • p.2)
  have cg (s : ℝ) : Continuous (G s) := (continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
    ((continuous_snd.comp continuous_fst).smul continuous_snd)
  let V := G 1 ⁻¹' U ∩ G (-1) ⁻¹' U
  have sub : {(3,1)} ×ˢ sphere (0:E) 1 ⊆ V := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩; change q=(3,1) at hq; subst q
    constructor
    · change (1*(3:ℝ),(1:ℝ) • x)∈U
      simpa using covers (show ((3:ℝ),x)∈attachingRims m from ⟨by simp,hx⟩)
    · change (-1*(3:ℝ),(1:ℝ) • x)∈U
      simpa using covers (show ((-3:ℝ),x)∈attachingRims m from ⟨by simp,hx⟩)
  obtain ⟨S,T,so,_,pt,sp,incl⟩ := generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) ((op.preimage (cg 1)).inter (op.preimage (cg (-1)))) sub
  obtain ⟨r,hr,fit⟩ := Metric.mem_nhds_iff.mp (so.mem_nhds (pt (mem_singleton ((3,1):ℝ×ℝ))))
  refine ⟨min r (1/2),lt_min hr (by norm_num),min_le_right _ _,?_⟩
  intro t x a b
  have pos : 0<‖x‖ := by have := (abs_lt.mp b).1; have := min_le_right r (1/2:ℝ); linarith
  let v := ‖x‖⁻¹ • x
  have sv : v∈sphere (0:E) 1 := by rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne']
  have mult : ‖x‖ • v=x := by simp [v,smul_smul,pos.ne']
  have q : (|t|,‖x‖)∈S := fit (show _∈ball ((3,1):ℝ×ℝ) r by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨a.trans_le (min_le_left _ _),b.trans_le (min_le_left _ _)⟩)
  have hit := incl (show ((|t|,‖x‖),v)∈S ×ˢ T from ⟨q,sp sv⟩)
  by_cases hl : 0≤t
  · simpa [G,abs_of_nonneg hl,mult] using hit.1
  · simpa [G,abs_of_neg (lt_of_not_ge hl),mult] using hit.2

private def mid (a : ℝ) := (2-(a/3)^2)^2
private def tip (a : ℝ) := 1-(a-3)^2

/-- For any prescribed seam neighborhood the model smoothing agrees with
the original attached body at every point outside it. -/
theorem rounded_disk_in_rim_neighborhood (U : Set P) (op : IsOpen U) (covers : attachingRims m⊆U) :
    ∃ (D : Ambient (m+1) ≃ₘ[ℝ] P), ∀ p∉U, (p∈D '' closedBall 0 1 ↔ p∈handleBody m) := by
  obtain ⟨ε,hε,small,inside⟩ := window_at_rims op covers
  let I := Ioo ((1-ε)^2) ((1+ε)^2)
  have central : (1:ℝ)∈I := by
    constructor <;> nlinarith [mul_pos hε (show 0<2-ε by linarith),mul_self_nonneg ε]
  have cm : Continuous mid := by unfold mid; fun_prop
  have ct : Continuous tip := by unfold tip; fun_prop
  have n : mid ⁻¹' I ∩ tip ⁻¹' I ∈ 𝓝 (3:ℝ) :=
    ((isOpen_Ioo.preimage cm).inter (isOpen_Ioo.preimage ct)).mem_nhds
      (by change mid 3∈I ∧ tip 3∈I; rw [show mid 3=1 by norm_num [mid],show tip 3=1 by norm_num [tip]]; exact ⟨central,central⟩)
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp n
  let δ := min r ε
  obtain ⟨D,g,_,_,profile,off,between⟩ := rounded_handle_disk (m:=m)
    (lt_min hr hε) ((min_le_right r ε).trans small)
  refine ⟨D,?_⟩
  rintro ⟨t,x⟩ outside
  change ((t,x)∈D '' closedBall 0 1 ↔ (t,x)∈handleBody m)
  by_cases band : abs (|t|-3)<δ
  · have levels := near (show |t|∈ball (3:ℝ) r from band.trans_le (min_le_left _ _))
    have midEq : mid |t|=(2-(t/3)^2)^2 := by unfold mid; rw [div_pow,sq_abs,div_pow]
    have midIn : (2-(t/3)^2)^2 ∈ I := midEq ▸ levels.1
    have endIn : 1-(|t|-3)^2 ∈ I := levels.2
    have bounds := between t (by linarith [(abs_lt.mp band).1]) (by linarith [(abs_lt.mp band).2])
    have roundIn : g t*(16-t^2)∈I := (ordConnected_Ioo.uIcc_subset midIn endIn) bounds
    have far : ¬ abs (‖x‖-1)<ε := fun h => outside (inside _ _ (band.trans_le (min_le_right _ _)) h)
    have separation : ‖x‖≤1-ε ∨ 1+ε≤‖x‖ := by
      rcases le_abs.mp (le_of_not_gt far) with h|h
      · right; linarith
      · left; linarith
    rw [profile,handleBody_slice]
    have wall : 0≤2-(t/3)^2 := by
      have bound : |t|≤7/2 := by
        have step := (abs_lt.mp band).2.trans_le (min_le_right r ε)
        linarith
      have sq := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ)≤7/2)).mpr bound
      rw [sq_abs] at sq; nlinarith
    split_ifs
    · rw [←sq_le_sq₀ (norm_nonneg x) wall]
      rcases separation with lo|hi
      · have l := (sq_le_sq₀ (norm_nonneg x) (by linarith : 0≤1-ε)).mpr lo
        exact iff_of_true (l.trans roundIn.1.le) (l.trans midIn.1.le)
      · have h := (sq_le_sq₀ (by linarith : 0≤1+ε) (norm_nonneg x)).mpr hi
        exact iff_of_false (not_le.mpr (roundIn.2.trans_le h)) (not_le.mpr (midIn.2.trans_le h))
    · rcases separation with lo|hi
      · have l := (sq_le_sq₀ (norm_nonneg x) (by linarith : 0≤1-ε)).mpr lo
        exact iff_of_true (l.trans roundIn.1.le) (by linarith [l.trans endIn.1.le])
      · have h := (sq_le_sq₀ (by linarith : 0≤1+ε) (norm_nonneg x)).mpr hi
        exact iff_of_false (not_le.mpr (roundIn.2.trans_le h)) (by linarith [endIn.2.trans_le h])
  · apply off
    rcases le_abs.mp (le_of_not_gt band) with h|h
    · right; linarith
    · left; linarith


/-- For the material atlas of any standard ends the capped bridge admits
a smooth realization as a disk contained in that atlas. All changes may
be restricted to a chosen neighborhood of the rims. Both labeled disks
survive in the interior and can be removed afterwards. -/
theorem StandardAttachment.rounded_disk [NeZero m] {F G : Bool → SmoothDiskEmbedding (m+1)}
    {c : Bool → OpenPartialHomeomorph P (Ambient (m+1))} (S : StandardAttachment F G c)
    (U : Set P) (op : IsOpen U) (rim : attachingRims m⊆U) :
    ∃ D : Ambient (m+1) ≃ₘ[ℝ] P,
      D '' closedBall 0 1 ⊆ S.capOpen false ∪ S.capOpen true ∪ S.tubeOpen ∧
      (∀ p∉U, (p∈D '' closedBall 0 1 ↔ p∈handleBody m)) ∧
      (∀ i, S.placement i '' closedBall 0 (1/2) ⊆ interior (D '' closedBall 0 1)) ∧
      Disjoint (S.placement false '' closedBall 0 (1/2)) (S.placement true '' closedBall 0 (1/2)) := by
  let O := S.capOpen false ∪ S.capOpen true ∪ S.tubeOpen
  let B := {p : P | abs (|p.1|-3)<1/4}
  have ob : IsOpen B := isOpen_lt ((continuous_fst.abs.sub continuous_const).abs) continuous_const
  have small : attachingRims m ⊆ (U ∩ O) ∩ B := by
    rintro p ⟨ht,hx⟩
    have eq : |p.1|=3 := by
      rcases ht with h|h
      · rw [h]; norm_num
      · change p.1=(3:ℝ) at h; rw [h]; norm_num
    have inBody : p∈handleBody m := Or.inr (by
      change (|p.1|-3)^2+‖p.2‖^2≤1
      rw [eq,mem_sphere_zero_iff_norm.mp hx]; norm_num)
    refine ⟨⟨rim ⟨ht,hx⟩,S.covers inBody⟩,?_⟩
    change abs (|p.1|-3)<1/4; rw [eq]; norm_num
  have oo := ((S.open_cap false).union (S.open_cap true)).union S.open_tube
  obtain ⟨D,agree⟩ := rounded_disk_in_rim_neighborhood _ ((op.inter oo).inter ob) small
  refine ⟨D,?_,fun p hp => agree p (fun h => hp h.1.1),?_,
    distalCapPatch_disjoint.mono (S.holes_away false) (S.holes_away true)⟩
  · intro p hp
    by_contra h
    exact h (S.covers ((agree p (fun h' => h h'.1.2)).mp hp))
  · intro i
    apply (S.holes_away i).trans
    apply distalCapPatch_inside
    intro t x h
    exact agree (t,x) (fun p => (not_lt.mpr h) p.2)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

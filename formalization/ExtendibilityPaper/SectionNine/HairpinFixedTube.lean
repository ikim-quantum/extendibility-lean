import ExtendibilityPaper.SectionNine.ShorteningIteration
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryArms

/-! Compactness and literal material coverage of the fixed shortened
tube used to join the two proximal annular sheets. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin Retraction Set Metric Real
variable {d : ℕ}

private theorem compact_bend (r w c : ℝ) : IsCompact (Retraction.bend d r w c) := by
  let D := normalDisk d 0 r (-√2) (√2) (w/2-c)
  let : CompactSpace D := isCompact_iff_compactSpace.mp (normalDisk_compact _ _ _ _ _ _)
  have hh : Continuous (fun q : D => core d 0 r q.val.1 + q.val.2) :=
    ((((core_smooth d 0 r).continuous.comp continuous_fst).add continuous_snd).comp continuous_subtype_val)
  exact (isCompact_univ.image hh).inter_right (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))

private theorem compact_arm (w c y : ℝ) (hc : 0≤c) :
    IsCompact {x : Ambient d | x 0 ∈ Icc 0 (3*w) ∧ ‖x-plane d (x 0) y‖ ≤ finalRadius w c (x 0)} := by
  have h₀ := PiLp.continuous_apply 2 (fun _ : Fin (d+2) => ℝ) 0
  have hclosed : IsClosed {x : Ambient d | x 0 ∈ Icc 0 (3*w) ∧ ‖x-plane d (x 0) y‖ ≤ finalRadius w c (x 0)} := by
    apply (isClosed_Icc.preimage h₀).inter
    apply isClosed_le (f:=fun x : Ambient d => ‖x-plane d (x 0) y‖) (g:=fun x => finalRadius w c (x 0))
    · unfold plane
      fun_prop
    · unfold finalRadius
      have h := (smoothTransition.contDiff (n:=⊤)).continuous
      fun_prop
  apply (isCompact_closedBall (0 : Ambient d) (3*w+|y|+w/2)).of_isClosed_subset hclosed
  intro x hx
  obtain ⟨hx₀,hx₁⟩ := hx
  rw [mem_closedBall,dist_zero_right]
  have hrad : ‖x-plane d (x 0) y‖ ≤ w/2 := hx₁.trans (sub_le_self _ (mul_nonneg hc (smoothTransition.nonneg _)))
  have hnorm : ‖plane d (x 0) y‖ ≤ x 0+|y| := by
    unfold plane
    apply (norm_add_le _ _).trans
    simp [norm_smul,abs_of_nonneg hx₀.1]
  have htri := norm_add_le (x-plane d (x 0) y) (plane d (x 0) y)
  rw [sub_add_cancel] at htri
  linarith [hx₀.2]

theorem finalTube_compact (r w c : ℝ) (hc : 0≤c) : IsCompact (finalTube d r w c) := by
  unfold finalTube
  apply IsCompact.union
  · convert (compact_arm (d:=d) w c r hc).union (compact_arm (d:=d) w c (-r) hc) using 1
    ext x
    simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff,mem_union]
    constructor
    · rintro ⟨h,y,(rfl|rfl),hy⟩
      · exact Or.inl ⟨h,hy⟩
      · exact Or.inr ⟨h,hy⟩
    · rintro (⟨h,hy⟩|⟨h,hy⟩)
      · exact ⟨h,_,Or.inl rfl,hy⟩
      · exact ⟨h,_,Or.inr rfl,hy⟩
  · exact (compact_bend _ _ _).image (continuous_const.add continuous_id)

/-- On the entire joining overlap the fixed target is the union of the
two full-radius straight arm disks in their given physical positions. -/
theorem finalTube_proximal {r w c : ℝ} (hw : 0<w) {x : Ambient d}
    (hx : x 0 ∈ Icc 0 w) :
    x ∈ finalTube d r w c ↔ ∃ i : Bool,
      ‖x-plane d (x 0) (HairpinSeedGeometry.ordinate r i)‖ ≤ w/2 := by
  have hrad := finalRadius_full (c:=c) hw (by linarith [hx.2] : x 0 ≤ 5*w/4)
  have hn : x ∉ Retraction.shift d (3*w) '' Retraction.bend d r w c := by
    rintro ⟨z,hz,rfl⟩
    have hh : 0≤z 0 := hz.2
    have ht := hx.2
    change (plane d (3*w) 0) 0 + z 0 ≤ w at ht
    rw [plane_zero] at ht
    linarith
  simp only [finalTube,mem_union,hn,or_false,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff,hrad]
  constructor
  · rintro ⟨_,z,(rfl|rfl),hz⟩
    · exact ⟨false,hz⟩
    · exact ⟨true,hz⟩
  · rintro ⟨i,hi⟩
    refine ⟨⟨hx.1,by linarith [hx.2]⟩,HairpinSeedGeometry.ordinate r i,?_,hi⟩
    cases i <;> simp [HairpinSeedGeometry.ordinate]

end ExtendibilityPaper.SectionNine.HairpinJoin

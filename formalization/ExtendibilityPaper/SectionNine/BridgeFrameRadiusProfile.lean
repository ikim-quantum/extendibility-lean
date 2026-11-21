import ExtendibilityPaper.SectionNine.BridgeFrameSolidProfile

/-! A continuous positive radius on the closed axial interval yields a
solid material profile, including rims where the radius has vertical
tangent. No derivative of the radius at an attachment is used. -/
noncomputable section
open Set Function Metric Filter Topology
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def radiusProfile (w : ℝ → ℝ) : MaterialTubeProfile :=
  ⟨{z | z.1∈Icc (0:ℝ) 1 ∧ z.2∈Icc 0 (w z.1)}, {z | z.1=0 ∧ z.2∈Icc 0 (w 0)}, {z | z.1=1 ∧ z.2∈Icc 0 (w 1)}⟩

theorem solid_radius_profile (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1)) (pos : ∀ s∈Icc (0:ℝ) 1,0<w s) :
    SolidProfile (radiusProfile w) V := by
  have star {k r v : ℝ} (hk : k∈Icc (0:ℝ) 1) (hr : r∈Icc 0 v) : k*r∈Icc 0 v :=
    ⟨mul_nonneg hk.1 hr.1,(mul_le_of_le_one_left hr.1 hk.2).trans hr.2⟩
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,le_rfl,zero_le_one⟩) hw
  refine ⟨?_,⟨w s,pos s hs,?_,?_,?_⟩,?_⟩
  · intro U hu a r k hp hk
    simp only [mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl <;> exact ⟨hp.1,star hk hp.2⟩
  · intro u hu t ht; exact ⟨hu,ht.1,ht.2.le.trans (hmin hu)⟩
  · intro t ht; exact ⟨rfl,ht.1,ht.2.le.trans (hmin (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩))⟩
  · intro t ht; exact ⟨rfl,ht.1,ht.2.le.trans (hmin (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩))⟩
  · rintro ⟨u,y⟩ ⟨hu,_,hbound⟩
    let F (s : ℝ) := (s,(w s / w u) • y)
    have hc : ContinuousOn F (Icc 0 1) := continuousOn_id.prodMk ((hw.div_const _).smul continuousOn_const)
    have hit : MapsTo F (Ioo 0 1) (radialMaterialSet (V:=V) (radiusProfile w).crossSection ∩ Prod.fst ⁻¹' Ioo 0 1) := by
      intro s hs
      have i : s∈Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
      refine ⟨⟨i,norm_nonneg _,?_⟩,hs⟩
      change ‖(w s/w u) • y‖≤w s
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (pos _ i) (pos _ hu))]
      calc
        (w s/w u)*‖y‖ ≤ (w s/w u)*w u := mul_le_mul_of_nonneg_left hbound (div_pos (pos _ i) (pos _ hu)).le
        _ = w s := div_mul_cancel₀ _ (pos _ hu).ne'
    have he : closure (Ioo (0:ℝ) 1)=Icc 0 1 := closure_Ioo (by norm_num)
    have h := hit.closure_of_continuousOn (he ▸ hc) (he ▸ hu)
    simpa [F,div_self (pos _ hu).ne'] using h

end ExtendibilityPaper.SectionNine.BridgeFrame

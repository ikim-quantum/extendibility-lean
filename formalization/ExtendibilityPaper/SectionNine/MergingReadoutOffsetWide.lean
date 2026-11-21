import ExtendibilityPaper.SectionNine.MergingReadoutOffsetWideDeficit

/-! Reach of the offset band at the scale of the sphere. For the tame
sphere with rims of reach `s` and caps separated by `s`, the part of the
sphere at distance at least `ξ ≤ s/1024` from the caps has reach `s/80`.
The midpoint `M` of two of its points at distance `D` is within `D²/(2s)`
of a sphere point `q` off the caps: the nearest sphere point, or, if that
lies in a cap, the nearest point of the complement of that open cap, moved
off the rim if necessary. If `8D² ≤ ξs`, the deficit estimate at `q` for
both points gives `ξ - d(q) ≤ 5D²/(2s)`; otherwise `ξ ≤ 8D²/s`. In both
cases `q` is moved to distance `ξ` along the sphere. With this reach,
`offset_readout_disk_of_band_reach` holds from the physical data alone,
for trench radius `m ≤ s/640`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout

private theorem W_bound {s D Q Yq W : ℝ} (D0 : 0 ≤ D) (hD : D ≤ s/40) (hQ : Q*s=D^2)
    (hs : 0 < s) (hYq : Yq ≤ Q/2) (hW : W ≤ D/2+Yq) : W ≤ 41/80*D := by
  have QD : Q ≤ D/40 := by
    by_contra big
    rw [not_le] at big
    nlinarith [mul_nonneg D0 (by linarith : 0 ≤ s/40-D),mul_pos (sub_pos.mpr big) hs]
  linarith

private theorem wide_arith {s D Q ξ δ W₁ W₂ Yq I₁ I₂ db : ℝ} (hs : 0 < s) (δpos : 0 < δ)
    (D0 : 0 ≤ D) (hD : D ≤ s/40) (hQ : Q*s=D^2) (hYq : Yq ≤ Q/2) (W₁0 : 0 ≤ W₁)
    (W₂0 : 0 ≤ W₂) (hW₁ : W₁ ≤ D/2+Yq) (hW₂ : W₂ ≤ D/2+Yq)
    (d₁ : δ*(ξ-7*W₁^2/s) ≤ δ^2+I₁) (d₂ : δ*(ξ-7*W₂^2/s) ≤ δ^2+I₂) (hI : I₁+I₂ ≤ 2*(δ*Yq))
    (hdb : db ≤ 11/10*(ξ-δ)) : Yq+db ≤ 10*Q := by
  have Q0 : 0 ≤ Q := by
    by_contra neg
    rw [not_le] at neg
    nlinarith [sq_nonneg D]
  have term (W : ℝ) (W0 : 0 ≤ W) (hW : W ≤ D/2+Yq) : 7*W^2/s ≤ 2*Q := by
    have le := W_bound D0 hD hQ hs hYq hW
    have sq : W^2 ≤ (41/80*D)^2 := pow_le_pow_left₀ W0 le 2
    rw [div_le_iff₀ hs]
    nlinarith
  have e₁ := mul_le_mul_of_nonneg_left (by linarith [term W₁ W₁0 hW₁] : ξ-2*Q ≤ ξ-7*W₁^2/s) δpos.le
  have e₂ := mul_le_mul_of_nonneg_left (by linarith [term W₂ W₂0 hW₂] : ξ-2*Q ≤ ξ-7*W₂^2/s) δpos.le
  have e₃ := mul_le_mul_of_nonneg_left hYq δpos.le
  have gap : ξ-δ ≤ 5/2*Q := by
    by_contra big
    rw [not_le] at big
    nlinarith [mul_pos δpos (sub_pos.mpr big)]
  linarith

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- A point on the rim of a cap is a limit of band points. -/
theorem rim_approx (j : Bool) {q₁ : Ambient d} (h1 : q₁∈capImage F i j)
    (h2 : q₁∈capComplement F i j) {η : ℝ} (hη : 0 < η) :
    ∃ q₂∈F.boundaryMap '' band i, dist q₁ q₂ < η := by
  obtain ⟨x,hx,rfl⟩ := h1
  obtain ⟨x',hx',e⟩ := h2
  have same : x'=x := F.boundaryMap_injective e
  rw [same] at hx'
  have le : ⟪capAxis i j,x.val⟫_ℝ ≤ 1/2 := hx'
  have ge : 1/2 ≤ ⟪capAxis i j,x.val⟫_ℝ := by
    have := hx
    rw [cap_by_axis] at this
    exact this
  have eq := le_antisymm le ge
  have rimx : x∈rim i j := by
    rw [axis_inner] at eq
    change x.val i=if j then (1:ℝ)/2 else -1/2
    cases j <;> simp only [Bool.false_eq_true,reduceIte] at eq ⊢ <;> linarith
  have cl : F.boundaryMap x∈closure (F.boundaryMap '' band i) :=
    image_closure_subset_closure_image F.boundaryMap.contMDiff.continuous
      ⟨x,rim_subset_closure_band i j rimx,rfl⟩
  exact Metric.mem_closure_iff.mp cl η hη

theorem capComplement_subset_range (j : Bool) : capComplement F i j ⊆ range F.boundaryMap := by
  rintro _ ⟨x,-,rfl⟩
  exact ⟨x,rfl⟩

/-- A sphere point off the caps near the midpoint. -/
theorem exists_off_cap {s a : ℝ} (P : Physical F i s a) {y₁ y₂ : Ambient d}
    (r₁ : y₁∈range F.boundaryMap) (r₂ : y₂∈range F.boundaryMap) (c₁ : y₁∉capPair F i)
    (c₂ : y₂∉capPair F i) (Dpos : 0 < dist y₁ y₂) (close : dist y₁ y₂ < s/40) :
    ∃ q∈range F.boundaryMap, q∉capPair F i ∧
      dist ((1/2:ℝ) • (y₁+y₂)) q ≤ dist y₁ y₂^2/(2*s) := by
  have hs := P.tame.1
  have hS : IsCompact (range F.boundaryMap) := isCompact_range F.boundaryMap.contMDiff.continuous
  have reachS : HasReach (range F.boundaryMap) s := by
    rw [F.boundaryMap_range_eq_frontier]
    exact F.frontier_hasReach P.tame
  set D := dist y₁ y₂
  set M := (1/2:ℝ) • (y₁+y₂)
  have quarter : D^2/(4*s) ≤ D^2/(2*s) :=
    div_le_div_of_nonneg_left (sq_nonneg D) (by positivity) (by linarith)
  have double : D^2/(4*s)+D^2/(4*s)=D^2/(2*s) := by ring
  have midS := infDist_midpoint_le_sq_of_reach hS hs reachS r₁ r₂ (by linarith)
  obtain ⟨q₀,hq₀,e₀⟩ := hS.exists_infDist_eq_dist ⟨y₁,r₁⟩ M
  rw [e₀] at midS
  by_cases h0 : q₀∈capPair F i
  swap
  · exact ⟨q₀,hq₀,h0,midS.trans quarter⟩
  obtain ⟨j,hj⟩ : ∃ j, q₀∈capImage F i j := by
    rcases h0 with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have inPc {y : Ambient d} (r : y∈range F.boundaryMap) (c : y∉capPair F i) :
      y∈capComplement F i j := by
    rcases range_subset_cap_union F i j r with h|h
    · exact absurd (by cases j; exacts [Or.inl h,Or.inr h]) c
    · exact h
  have reachPc := capComplement_hasReach F i P.tame j (P.rims j)
  have midP := infDist_midpoint_le_sq_of_reach (isCompact_capComplement F i j) hs reachPc
    (inPc r₁ c₁) (inPc r₂ c₂) (by linarith)
  obtain ⟨q₁,hq₁,e₁⟩ := (isCompact_capComplement F i j).exists_infDist_eq_dist
    ⟨y₁,inPc r₁ c₁⟩ M
  rw [e₁] at midP
  by_cases h1 : q₁∈capPair F i
  swap
  · exact ⟨q₁,capComplement_subset_range F i j hq₁,h1,midP.trans quarter⟩
  obtain ⟨j',hj'⟩ : ∃ j', q₁∈capImage F i j' := by
    rcases h1 with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  by_cases e : j'=j
  · rw [e] at hj'
    obtain ⟨q₂,hband,dlt⟩ := rim_approx F i j hj' hq₁ (η:=D^2/(4*s)) (by positivity)
    refine ⟨q₂,image_subset_range _ _ hband,band_not_capPair F i hband,?_⟩
    linarith [dist_triangle M q₁ q₂]
  · exfalso
    have near : dist q₀ q₁ < s := by
      have tri := dist_triangle q₀ M q₁
      rw [dist_comm q₀ M] at tri
      have : D^2/(2*s) < s := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [dist_nonneg (x:=y₁) (y:=y₂)]
      linarith
    have sepd : s ≤ dist q₀ q₁ := by
      cases j <;> cases j'
      · exact absurd rfl e
      · exact P.sep q₀ hj q₁ hj'
      · rw [dist_comm]
        exact P.sep q₁ hj' q₀ hj
      · exact absurd rfl e
    linarith

/-- An offset band point near the midpoint, from a sphere point off the
caps near the midpoint. -/
theorem near_offset_point {s a ξ : ℝ} (P : Physical F i s a) (hξ : 0 < ξ) (hξs : 1024*ξ ≤ s)
    {y₁ y₂ q : Ambient d} (h₁ : y₁∈offsetBand F i ξ) (h₂ : y₂∈offsetBand F i ξ)
    (close : dist y₁ y₂ < s/40) (hqS : q∈range F.boundaryMap) (hqA : q∉capPair F i)
    (hMq : dist ((1/2:ℝ) • (y₁+y₂)) q ≤ dist y₁ y₂^2/(2*s)) :
    ∃ b∈offsetBand F i ξ, dist ((1/2:ℝ) • (y₁+y₂)) b ≤ 10/s*dist y₁ y₂^2 := by
  obtain ⟨hs,ν,curv,tube⟩ := id P.tame
  have reachA := capPair_hasReach_half F i P.tame P.rims P.sep
  obtain ⟨r₁,f₁⟩ := (mem_offsetBand_iff F i).mp h₁
  obtain ⟨r₂,f₂⟩ := (mem_offsetBand_iff F i).mp h₂
  have half₁ : ‖y₁-(1/2:ℝ) • (y₁+y₂)‖=dist y₁ y₂/2 := by
    rw [show y₁-(1/2:ℝ) • (y₁+y₂)=(1/2:ℝ) • (y₁-y₂) by module,norm_smul,
      Real.norm_of_nonneg (by norm_num),←dist_eq_norm]
    ring
  have half₂ : ‖y₂-(1/2:ℝ) • (y₁+y₂)‖=dist y₁ y₂/2 := by
    rw [show y₂-(1/2:ℝ) • (y₁+y₂)=(1/2:ℝ) • (y₂-y₁) by module,norm_smul,
      Real.norm_of_nonneg (by norm_num),←dist_eq_norm,dist_comm]
    ring
  obtain ⟨M,hM⟩ : ∃ M : Ambient d, (1/2:ℝ) • (y₁+y₂)=M := ⟨_,rfl⟩
  obtain ⟨D,hD⟩ : ∃ D : ℝ, dist y₁ y₂=D := ⟨_,rfl⟩
  rw [hM] at hMq half₁ half₂ ⊢
  rw [hD] at hMq half₁ half₂ close ⊢
  have D0 : 0 ≤ D := hD ▸ dist_nonneg
  obtain ⟨Q,hQ⟩ : ∃ Q : ℝ, Q*s=D^2 := ⟨D^2/s,div_mul_cancel₀ _ hs.ne'⟩
  have Q0 : 0 ≤ Q := by
    by_contra neg
    rw [not_le] at neg
    nlinarith [sq_nonneg D]
  have eQ : D^2/(2*s)=Q/2 := by
    rw [←hQ]
    field_simp
  have eT : 10/s*D^2=10*Q := by
    rw [←hQ]
    field_simp
  rw [eQ] at hMq
  rw [eT]
  by_cases far : ξ ≤ infDist q (capPair F i)
  · exact ⟨q,(mem_offsetBand_iff F i).mpr ⟨hqS,far⟩,by linarith⟩
  rw [not_le] at far
  obtain ⟨b,hb,level,nearb⟩ := exists_far_point F ν hs tube (isCompact_capPair F i)
    (capPair_nonempty F i) (capPair_subset_range F i) reachA (by linarith) (by linarith) hqS hqA
    far
  refine ⟨b,(mem_offsetBand_iff F i).mpr ⟨hb,level⟩,?_⟩
  have tri := dist_triangle M q b
  by_cases regime : 8*D^2 ≤ ξ*s
  swap
  · rw [not_le] at regime
    have : ξ < 8*Q := by
      by_contra big
      rw [not_lt] at big
      nlinarith [mul_le_mul_of_nonneg_right big hs.le]
    linarith [infDist_nonneg (x:=q) (s:=capPair F i)]
  obtain ⟨k,hk,ek⟩ := (isCompact_capPair F i).exists_infDist_eq_dist (capPair_nonempty F i) q
  obtain ⟨δ,hδ⟩ : ∃ δ : ℝ, infDist q (capPair F i)=δ := ⟨_,rfl⟩
  rw [hδ] at far nearb ek
  obtain ⟨j,hkj⟩ : ∃ j, k∈capImage F i j := by
    rcases hk with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have sub : capImage F i j ⊆ capPair F i := fun x hx => by
    cases j
    · exact Or.inl hx
    · exact Or.inr hx
  have nearj : dist q k=infDist q (capImage F i j) := by
    apply le_antisymm
    · rw [←ek,←hδ]
      exact infDist_le_infDist_of_subset sub ⟨k,hkj⟩
    · exact infDist_le_dist_of_mem hkj
  have δpos : 0 < δ := by
    rw [ek]
    exact dist_pos.mpr fun eq => hqA (eq ▸ hk)
  have far' {y : Ambient d} (f : ξ ≤ infDist y (capPair F i)) :
      ∀ c∈capImage F i j, ξ ≤ dist y c := fun c hc => f.trans (infDist_le_dist_of_mem (sub hc))
  have Wb {y : Ambient d} (half : ‖y-M‖=D/2) : ‖y-q‖ ≤ D/2+dist M q := by
    have := norm_sub_le_norm_sub_add_norm_sub y M q
    rw [half,←dist_eq_norm M q] at this
    exact this
  have W16 {y : Ambient d} (half : ‖y-M‖=D/2) : 16*‖y-q‖^2 ≤ ξ*s := by
    have le := W_bound D0 close.le hQ hs hMq (Wb half)
    have sq : ‖y-q‖^2 ≤ (41/80*D)^2 := pow_le_pow_left₀ (norm_nonneg _) le 2
    have : (41/80*D)^2=1681/6400*D^2 := by ring
    linarith [sq_nonneg D]
  obtain ⟨pq,rfl⟩ := hqS
  have hkj' := hkj
  obtain ⟨pk,-,rfl⟩ := hkj
  have hqj : F.boundaryMap pq∉capImage F i j := fun h => hqA (sub h)
  have d₁ := deficit_point F i ν hs tube curv j (P.rims j) hqj hkj' nearj ek.symm far
    (by linarith) r₁ (far' f₁) (W16 half₁)
  have d₂ := deficit_point F i ν hs tube curv j (P.rims j) hqj hkj' nearj ek.symm far
    (by linarith) r₂ (far' f₂) (W16 half₂)
  have hI : ⟪F.boundaryMap pq-F.boundaryMap pk,y₁-F.boundaryMap pq⟫_ℝ+
      ⟪F.boundaryMap pq-F.boundaryMap pk,y₂-F.boundaryMap pq⟫_ℝ ≤
      2*(δ*dist M (F.boundaryMap pq)) := by
    rw [←inner_add_right,show y₁-F.boundaryMap pq+(y₂-F.boundaryMap pq)=
      (2:ℝ) • (M-F.boundaryMap pq) by rw [←hM]; module,real_inner_smul_right]
    have := real_inner_le_norm (F.boundaryMap pq-F.boundaryMap pk) (M-F.boundaryMap pq)
    rw [←dist_eq_norm,←dist_eq_norm,←ek] at this
    linarith
  have total := wide_arith hs δpos D0 close.le hQ hMq (norm_nonneg _) (norm_nonneg _)
    (Wb half₁) (Wb half₂) d₁ d₂ hI nearb
  linarith

/-- **Reach of the offset band at the scale of the sphere.** -/
theorem offsetBand_hasReach_wide {s a ξ : ℝ} (P : Physical F i s a) (hξ : 0 < ξ)
    (hξs : 1024*ξ ≤ s) : HasReach (offsetBand F i ξ) (s/80) := by
  have hs := P.tame.1
  apply hasReach_of_midpoint (isCompact_offsetBand F i ξ).isClosed (C:=10/s) (by positivity)
    (le_of_eq (by field_simp <;> ring))
  intro y₁ h₁ y₂ h₂ close
  have close' : dist y₁ y₂ < s/40 := by linarith
  obtain ⟨r₁,f₁⟩ := (mem_offsetBand_iff F i).mp h₁
  obtain ⟨r₂,f₂⟩ := (mem_offsetBand_iff F i).mp h₂
  have off {y : Ambient d} (f : ξ ≤ infDist y (capPair F i)) : y∉capPair F i := fun mem => by
    rw [infDist_zero_of_mem mem] at f
    linarith
  rcases (dist_nonneg (x:=y₁) (y:=y₂)).eq_or_lt with zero|pos
  · have same : y₁=y₂ := dist_eq_zero.mp zero.symm
    refine ⟨y₁,h₁,?_⟩
    rw [←zero,←same,show (1/2:ℝ) • (y₁+y₁)=y₁ by module,dist_self]
    positivity
  obtain ⟨q,hqS,hqA,hMq⟩ := exists_off_cap F i P r₁ r₂ (off f₁) (off f₂) pos close'
  exact near_offset_point F i P hξ hξs h₁ h₂ close' hqS hqA hMq

/-- **The offset readout seed from the physical data.** For a sphere tame
at `s` with rims of reach `s`, caps separated by `s`, and trench radius
`m ≤ s/640`. -/
theorem offset_readout_disk_wide {s a m h w σ : ℝ} (P : Physical F i s a) (hm : 0 < m)
    (hms : 640*m ≤ s) (hlow : 9*m/10 ≤ h) (hhigh : h ≤ 11*m/10) (hw : 0 < w)
    (hwm : w ≤ m/4096) (hσ : 0 < σ) (hσw : σ ≤ w/1024) :
    (offsetBand F i (m/5)).Nonempty ∧
      (∀ q∈F.boundaryMap '' band i, infDist q (offsetBand F i (m/5)) ≤ m/4) ∧
      HasReach ((F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)))
        (m/512) ∧
      (∃ D : SmoothDiskEmbedding d,
        D.image=smoothDistanceSublevel
          ((F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5))) w σ hσ ∧
        D.IsTameBoundary (w/128)) ∧
      readoutBody F i h m ⊆
        (F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)) ∧
      (F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)) ⊆
        readoutBody F i h (3*m/4) ∧
      ∀ a' : ℝ, m ≤ a' → a' ≤ h → (configuration F i a').B ∪ (configuration F i a').C ⊆
        (F.image ∪ cthickening h (capPair F i)) \ thickening m (offsetBand F i (m/5)) := by
  have hs := P.tame.1
  exact offset_readout_disk_of_band_reach F i P (R:=s/80) (by positivity) (by linarith) hm
    (by linarith) (offsetBand_hasReach_wide F i P (by positivity) (by linarith)) hlow hhigh hw
    hwm hσ hσw

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.offsetBand_hasReach_wide
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.offset_readout_disk_wide

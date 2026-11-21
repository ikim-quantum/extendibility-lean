import ExtendibilityPaper.SectionNine.HairpinCoordinates
import ExtendibilityPaper.SectionNine.ConcreteBend

/-! The reflected shortening tube lies in the actual output of the chosen
elongation, together with its untouched prefix and the physical bend. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin
open Real Set Metric Geometry Geometry.MicroRecipe Geometry.TameGrowth
open GeometricCircuitRecovery

private theorem mem_pair_place {d : ℕ} {a r y : ℝ} (hy : y ∈ ({r,-r} : Set ℝ))
    (z : Ambient d) (S : Set (Ambient d)) (h : -z-plane d a (-y) ∈ S) :
    -z ∈ place d a (pair d r S) := by
  rw [mem_place]
  have he : plane d 0 (-y) + (-z-plane d a (-y)) = -z-plane d a 0 := by
    simp [plane]; abel
  have hshift : -z-plane d a 0 ∈ shift d (-y) S := ⟨_,h,he⟩
  rcases hy with rfl|hy
  · exact Or.inr hshift
  · rw [Set.mem_singleton_iff] at hy
    exact Or.inl (by simpa [hy] using hshift)

private theorem norm_offset {d : ℕ} (z : Ambient d) (a y : ℝ) :
    ‖transverse d (-z-plane d a (-y))‖ = ‖z-plane d (z 0) y‖ := by
  rw [←norm_neg (z-plane d (z 0) y)]
  congr 1
  simp [transverse,plane,sub_smul,add_smul,neg_smul]
  module

private theorem strip_radius {d : ℕ} {p w L x : ℝ} (hw : 0<w) (hx : 11*w/8 ≤ x) :
    Retraction.arm w p (advance d) L x ≤ w/2-advance d/2 := by
  have hχ : 1 ≤ (8/w)*x-10 := by
    rw [show 8/w*x = 8*x/w by ring]
    linarith [(le_div_iff₀ hw).mpr (show 11*w ≤ 8*x by linarith)]
  unfold Retraction.arm
  rw [smoothTransition.one_of_one_le hχ,mul_one]
  exact sub_le_self _ (mul_nonneg (by linarith [(advance_bounds d).1]) (smoothTransition.nonneg _))

private theorem before_weak_link {d : ℕ} {w r : ℝ} (hw : 0<w) (m k : ℕ)
    (z : Ambient d) {y : ℝ} (hy : y ∈ ({r,-r} : Set ℝ))
    (hρ : ‖z-plane d (z 0) y‖ ≤ w/2)
    (hl : firstCenter w m-w/2 < -z 0) (hh : -z 0 ≤ centerAt w m k-w/2) :
    ∃ j < k, -z ∈ place d (centerAt w m j) (pair d r (block d w)) := by
  induction k with
  | zero => simp [centerAt] at hh; linarith
  | succ k ih =>
    by_cases low : -z 0 ≤ centerAt w m k - w/2
    · obtain ⟨j,hj,h⟩ := ih low
      exact ⟨j,by omega,h⟩
    · refine ⟨k,by omega,mem_pair_place hy _ _ ⟨?_,?_,?_⟩⟩
      · change -w/2 < (-z-plane d (centerAt w m k) (-y)) 0
        simp; linarith
      · change (-z-plane d (centerAt w m k) (-y)) 0 ≤ w/2
        have he : centerAt w m (k+1) = centerAt w m k+w := by simp [centerAt,Nat.cast_add]; ring
        rw [he] at hh
        simp; linarith
      · exact (norm_offset z _ _).le.trans hρ

private theorem weak_output {d : ℕ} {p w r : ℝ} (hw : 80 ≤ w) {m k : ℕ} (hk : k ≤ m)
    (z : Ambient d) {y : ℝ} (hy : y ∈ ({r,-r} : Set ℝ)) (hz : 0 ≤ z 0)
    (hρ : ‖z-plane d (z 0) y‖ ≤ Retraction.arm w p (advance d) (((m:ℝ)+2)*w) (z 0))
    (hh : centerAt w m k-w/2 < -z 0) :
    -z ∈ place d (centerAt w m k) (elongatedPair d w (remaining w m k) r) := by
  let a := centerAt w m k
  let u := -z-plane d a (-y)
  have hu : u 0 = -z 0-a := by simp [u]
  have hpos : 0<w := by linarith
  have ha : a ≤ -3*w/2 := by
    dsimp [a,centerAt,firstCenter]
    have hkm : (k:ℝ) ≤ m := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_right hkm hpos.le]
  have hnorm := (norm_offset z a y).le.trans hρ
  have hb := (Retraction.bounds (w:=w) (p:=p) (c:=advance d) (len:=((m:ℝ)+2)*w) (x:=z 0) (advance_bounds d).1.le).2
  have hwhole : ‖transverse d u‖ ≤ w/2 := hnorm.trans hb
  by_cases hneg : u 0 < 0
  · have hb : u ∈ back d w := ⟨⟨by rw [hu]; dsimp [a]; linarith,by linarith,hwhole⟩,hneg⟩
    have h := mem_pair_place hy z _ hb
    exact (image_mono (subset_union_right (s:=pair d r (armStrip d w (remaining w m k))))) h
  · have hstrip : u ∈ armStrip d w (remaining w m k) := by
      refine ⟨le_of_not_gt hneg,?_,hwhole,?_⟩
      · change u 0 ≤ -a
        rw [hu]; linarith
      · intro he
        have h10 : u 0 < 10 := he.2.1
        have hz' : 11*w/8 ≤ z 0 := by linarith
        exact (not_lt_of_ge (hnorm.trans (strip_radius hpos hz'))) he.2.2
    have h := mem_pair_place hy z _ hstrip
    exact (image_mono (subset_union_left (t:=pair d r (back d w)))) h

private theorem join_disk {d : ℕ} {r w L y : ℝ} (z : Ambient d) (hy : y ∈ ({r,-r} : Set ℝ))
    (hz : z 0=L) (hρ : ‖z-plane d (z 0) y‖ ≤ w/2) :
    -z ∈ place d (-L) (bend d w r) := by
  let n := z-plane d (z 0) y
  have hs : 1 < sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2), Real.sqrt_nonneg (2:ℝ)]
  obtain ⟨v,hv,habs,hh,hsq⟩ : ∃ v : ℝ, v ∈ Icc (-sqrt 2) (sqrt 2) ∧ 1 < |v| ∧
      r*height v = y ∧ v^2 = 2 := by
    rcases hy with rfl|hy
    · exact ⟨sqrt 2,⟨by linarith,le_rfl⟩,by simpa [abs_of_pos (sqrt_pos.mpr (by norm_num : (0:ℝ)<2))],
        by rw [height_upper hs.le,mul_one],by norm_num⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨-sqrt 2,⟨le_rfl,by linarith⟩,by simpa [abs_of_pos (sqrt_pos.mpr (by norm_num : (0:ℝ)<2))],
        by rw [height_lower (by linarith),mul_neg_one,hy],by norm_num⟩
  have horth : inner ℝ n (deriv (core d 0 r) v) = 0 := by
    have he : core d 0 r = fun t => plane d 0 0 + r • core d 0 1 t := funext (core_rescale d 0 r)
    have hd := (((core_smooth d 0 1).differentiable (by simp) v).hasDerivAt.const_smul r).const_add (plane d 0 0)
    have hder : deriv (core d 0 r) v = r • deriv (core d 0 1) v := by rw [he]; exact hd.deriv
    rw [hder,straight_tangent d habs,real_inner_smul_right,real_inner_smul_right,EuclideanSpace.inner_single_right]
    simp [n]
  refine ⟨_,⟨(v,n),⟨hv,hρ,horth⟩,rfl⟩,?_⟩
  simp [n,core,hsq,hh,plane,hz]
  abel

private theorem prefix_contains {Ω : Type*} [DecidableEq Ω] (B : Finset Ω) (f : ℕ → Finset Ω)
    {j k : ℕ} (hj : j < k) : f j ⊆ prefixSites B f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
    · exact (ih h).trans Finset.subset_union_left
    · exact Finset.subset_union_right

private theorem bend_in_prefix {Ω : Type*} [DecidableEq Ω] (B : Finset Ω) (f : ℕ → Finset Ω)
    (k : ℕ) : B ⊆ prefixSites B f k := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => exact ih.trans Finset.subset_union_left

/-- The initial partial trace is admissible for every weak-link choice,
including spins exactly on the bend attachment plane and block faces. -/
theorem reflected_input_sites {d : ℕ} (H : AmbientSpinSystem (Ambient d))
    {w r p : ℝ} (hw : 80 ≤ w) (hr : w < r) (hs : 10 ≤ stride d w)
    (m k : ℕ) (hk : k ≤ m) (i : H.Site)
    (hi : -H.position i ∈ Retraction.tube d r w p (advance d) (((m:ℝ)+2)*w)) :
    i ∈ prefixSites (bendSites H (by linarith) hr m) (linkSites H w r m) k ∪ outputSites H w r m k := by
  have hw' : 0<w := by linarith
  let L := ((m:ℝ)+2)*w
  let z := -H.position i
  have hlabel : -z = H.position i := neg_neg _
  have hstart : firstCenter w m-w/2 = -L := by dsimp [firstCenter,L]; ring
  have hbin (h : -z ∈ place d (-L) (bend d w r)) :
      i ∈ prefixSites (bendSites H hw' hr m) (linkSites H w r m) k := by
    apply bend_in_prefix
    apply (H.mem_regionSites _ _ _).mpr
    change H.position i ∈ place d (firstCenter w m-w/2) (bend d w r)
    rwa [hstart,←hlabel]
  rcases hi with ⟨hax,y,hy,hρ⟩|⟨b,⟨⟨⟨⟨v,n⟩,hv⟩,_,hb⟩,_⟩,he⟩
  · change z 0 ∈ Icc 0 L at hax
    have hrad : ‖z-plane d (z 0) y‖ ≤ w/2 :=
      hρ.trans (Retraction.bounds (advance_bounds d).1.le).2
    by_cases hjoin : z 0 = L
    · exact Finset.mem_union_left _ (hbin (join_disk z hy hjoin hrad))
    by_cases hweak : centerAt w m k-w/2 < -z 0
    · have h := weak_output hw hk z hy hax.1 hρ hweak
      rw [hlabel] at h
      apply Finset.mem_union_right
      apply (GeometricCircuitRecovery.mem_sites _ _ _).mpr
      exact ⟨image_mono (elongated_subset_host d hw' (by linarith) (enough_passes d hs m k)) h,h⟩
    · obtain ⟨j,hj,h⟩ := before_weak_link hw' m k z hy hrad (by rw [hstart]; exact neg_lt_neg (lt_of_le_of_ne hax.2 hjoin)) (le_of_not_gt hweak)
      rw [hlabel] at h
      apply Finset.mem_union_left
      apply prefix_contains _ _ hj
      apply (GeometricCircuitRecovery.mem_sites _ _ _).mpr
      exact ⟨image_mono (block_subset_host d hw' (by linarith) _) h,h⟩
  · apply Finset.mem_union_left
    apply hbin
    have hv' : (v,n) ∈ normalDisk d 0 r (-sqrt 2) (sqrt 2) (w/2) :=
      ⟨hv.1,by linarith [hv.2.1,(advance_bounds d).1],hv.2.2⟩
    refine ⟨_,⟨(v,n),hv',rfl⟩,?_⟩
    change Retraction.shift d L b = z at he
    rw [←he,←hb]
    simp [Retraction.shift,plane]
    abel

end ExtendibilityPaper.SectionNine.Hairpin

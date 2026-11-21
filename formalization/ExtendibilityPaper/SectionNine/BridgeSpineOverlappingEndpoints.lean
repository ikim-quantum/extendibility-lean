import ExtendibilityPaper.SectionNine.BridgeSpineSeparatedEndpoints
import ExtendibilityPaper.SectionNine.BridgeSpineSeparation
import ExtendibilityPaper.SectionNine.FilledDiskExteriorCollar

/-! Lemma 9.4 for charted material domains, including arbitrarily overlapping physical ends. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] {b : SmoothBoundary d M N} {R : ℝ}

/-- Move arbitrarily overlapping ends to unit separation. Uniform dilation
at the terminal slice allows the complete outward and return paths to use
the initial tame radius. The material face labels are unchanged. -/
theorem separate_at_fixed_radius (j : ImmersedRegion d M N) (p : Point b R) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (F : Bool → SmoothDiskEmbedding d) (ft : ∀ i, (F i).IsTameBoundary R)
    (a : OuterFaceLabels j p u v r F) :
    ∃ (q : Point b R) (D : Bool → SmoothDiskEmbedding d) (c : OuterFaceLabels j q u v r D),
      c.label=a.label ∧ StandardConnection a.label 0 p q ∧ (∀ i, (D i).IsTameBoundary R) ∧
      ∀ x∈(D false).image, ∀ y∈(D true).image, 1≤dist x y := by
  obtain ⟨h,rh,hh⟩ := exists_between hl
  obtain ⟨v₀,G,sG,start,bd,first,last,one,far⟩ := separate_filled_ends j p.f ij u v hu hv sep hr rh hh model
    (isCompact_range (F false).map.contMDiff.continuous) (isCompact_range (F true).map.contMDiff.continuous) 1
  have id₀ := regions_eq (bd 0) start
  obtain ⟨w,hw,host⟩ := p.collar.exists_uniform_isTame_of_compact_source (IP:=𝓡∂ 1) p.positive
    (fun _ : unitInterval => G 1) (fun _ => (bd 1).symm) ((G 1).map.contMDiff.comp contMDiff_snd)
  let K := max 1 (R/w)
  let k (t : ℝ) := 1+(K-1)*Real.smoothTransition t
  have K₁ : 1≤K := le_max_left ..
  have sk : ContDiff ℝ ∞ k := by dsimp [k]; fun_prop
  have k₁ (t : ℝ) : 1≤k t := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr K₁) (Real.smoothTransition.nonneg _))
  have kp (t) := zero_lt_one.trans_le (k₁ t)
  have k0 : k 0=1 := by simp [k]
  have k1 : k 1=K := by simp [k]
  let iso := LinearIsometryEquiv.refl ℝ (Ambient d)
  let Z (t : ℝ) := (G t).similarity 0 (k t) (kp t) iso
  let shift (i : Bool) (t : ℝ) : Ambient d := if i then 0 else slideTime t • v₀
  let A (i : Bool) (t : ℝ) := ambientSimilarity (k t • shift i t) (k t) (kp t) iso
  have act (i t x) : A i t x=k t • shift i t+k t • x := rfl
  have actZ (t x) : (Z t).map x=k t • (G t).map x := zero_add _
  have smoothA (i : Bool) : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => A i z.1 z.2) := by
    have ss : ContDiff ℝ ∞ (shift i) := by cases i <;> dsimp [shift,slideTime,lastJoinClock] <;> fun_prop
    simp only [act]
    exact ((sk.comp contDiff_fst).smul (ss.comp contDiff_fst)).add ((sk.comp contDiff_fst).smul contDiff_snd)
  have zero : slideTime 0=0 := by simp [slideTime,lastJoinClock,Real.smoothTransition.zero_of_nonpos (show (-2:ℝ)≤0 by norm_num)]
  have tracks (i t x) : (Z t).map (b.inclusion (a.label i x))=A i t (p.f.boundaryMap (a.label i x)) := by
    have hit := (a.material i).subset (mem_image_of_mem b.inclusion (mem_range_self (f:=a.label i) x))
    rw [actZ,act]
    change _=k t • shift i t+k t • p.f.map (p.f.boundary.inclusion _)
    rw [p.boundary_eq]
    cases i
    · rw [first t (closedBall_subset_closedBall rh.le hit),smul_add]; exact add_comm ..
    · rw [last t (closedBall_subset_closedBall rh.le hit)]; simp [shift]
  have etd (i t) : ((F i).postcompose (A i t)).IsTameBoundary R :=
    (SmoothDiskEmbedding.IsTameBoundary.similarity (F i) (k t • shift i t) (k t) (kp t) iso (ft i)).mono
      p.positive (le_mul_of_one_le_left p.positive.le (k₁ t))
  have eh (t : ℝ) (ht : t=0 ∨ t=1) : (Z t).IsTame R := by
    have scale {z : ℝ} (h : (G t).IsTame z) (le : R≤k t*z) : (Z t).IsTame R := by
      obtain ⟨_,n,curv,⟨collar⟩⟩ := h.similarity 0 _ (kp t) iso
      exact ⟨p.positive,n,curv.mono le,⟨collar.restrictScale le⟩⟩
    rcases ht with rfl|rfl
    · exact scale (id₀ ▸ p.isTame) (le_mul_of_one_le_left p.positive.le (k₁ 0))
    · apply scale (host 0)
      rw [k1]; exact (div_le_iff₀ hw).mp (le_max_right ..)
  obtain ⟨H,D,sH,ends,std,_⟩ := standard_path_of_face_tracks p Z (fun t => (bd t).trans p.boundary_eq)
    (((sk.contMDiff.comp contMDiff_fst).smul sG).congr (fun z => actZ z.1 z.2))
    (fun x => by rw [actZ,k0,one_smul,start]) A smoothA
    (fun i x => by cases i <;> simp [act,k0,shift,zero]) F a.label a.open_range a.face a.embedded a.inward
    tracks (fun _ _ x _ y _ => dist_nonneg) (fun t ht => ⟨eh t ht,fun i => etd i t⟩)
  let c : OuterFaceLabels j (H 1) u v r (fun i => D i 1) :=
    ⟨a.label,a.continuous,a.open_range,a.material,fun i => (std i 1).2.2.1,fun i => (std i 1).2.1,
      fun i => (std i 1).2.2.2⟩
  refine ⟨H 1,fun i => D i 1,c,rfl,⟨H,Point.eq_of_map_eq _ _ (fun x =>
    (ends 0 (Or.inl rfl) x).trans (by rw [actZ,k0,one_smul,start])),rfl,sH,fun t =>
    ⟨fun i => D i t,fun i => std i t,fun _ _ _ _ => dist_nonneg⟩⟩,fun i => (std i 1).1,?_⟩
  have disks (i : Bool) : (D i 1).image=A i 1 '' (F i).image := by
    rw [←SmoothDiskEmbedding.postcompose_image]
    apply FilledDiskExterior.compact_body_of_disk_frontier _ (isCompact_range (D i 1).map.contMDiff.continuous)
      (D i 1).interior_image_nonempty
    have rim : (H 1).f.boundaryMap ∘ a.label i = A i 1 ∘ p.f.boundaryMap ∘ a.label i := by
      funext n
      change (H 1).f.map ((H 1).f.boundary.inclusion _)=_
      rw [(H 1).boundary_eq,ends 1 (Or.inr rfl),tracks]; rfl
    change frontier (D i 1).image ⊆ range ((F i).postcompose (A i 1)).boundaryMap
    rw [←c.face i,show c.label=a.label from rfl,rim,range_comp,a.face,
      SmoothDiskEmbedding.boundaryMap_range_eq_frontier,SmoothDiskEmbedding.postcompose_image]
    exact ((A i 1).toHomeomorph.image_frontier _).le
  rw [disks,disks]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have lhs : A false 1 x=K • (x+v₀) := by rw [act,k1,smul_add]; simp [shift,one,add_comm]
  have rhs : A true 1 y=K • y := by simp [act,k1,shift]
  rw [lhs,rhs,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (zero_le_one.trans K₁)]
  have hxy := far x hx y hy
  rw [dist_eq_norm] at hxy
  exact hxy.trans (le_mul_of_one_le_left (norm_nonneg _) K₁)

variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M'] {b' : SmoothBoundary d M' N'}

/-- Whole-bridge regular homotopy from two independent labeled charts and endpoint
fillings. At zero clearance the fillings at either endpoint may intersect or coincide. -/
theorem charted_bridge_deformation (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (p : Point b R) (q : Point b' R) (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (model' : range k.map=roundSource u v r)
    (F G : Bool → SmoothDiskEmbedding d) (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (G i).IsTameBoundary R)
    (a : OuterFaceLabels j p u v r F) (c : OuterFaceLabels k q u v r G)
    {δ : ℝ} (hδ : 0≤δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(G false).image, ∀ y∈(G true).image, δ≤dist x y) :
    ∃ e : SmoothBoundaryReparametrization b b',
      (∀ i, e.boundary '' range (a.label i)=range (c.label i)) ∧ StandardConnection a.label δ p (e.point q) := by
  rcases hδ.eq_or_lt with he|pos
  · subst δ
    obtain ⟨p',D,l,ml,P,dt,dg⟩ := separate_at_fixed_radius j p ij u v hu hv sep hr hl model F ft a
    obtain ⟨q',J,m,mr,Q,jt,jg⟩ := separate_at_fixed_radius k q ik u v hu hv sep hr hl model' G gt c
    obtain ⟨e,marks,H,s₀,s₁,smooth,std⟩ := separated_charted_bridge_deformation hd j k p' q' ij ik u v hu hv sep hr hl
      model model' D J dt jt l m zero_lt_one dg jg
    rw [ml,mr] at marks
    have mid : StandardConnection a.label 0 p' (e.point q') := by
      refine ⟨H,s₀,s₁,smooth,fun t => ?_⟩
      obtain ⟨D,faces,gap⟩ := std t
      exact ⟨D,ml ▸ faces,fun x hx y hy => zero_le_one.trans (gap x hx y hy)⟩
    exact ⟨e,marks,(P.trans mid).trans (Q.symm.relabel e (fun i => (a.embedded i).of_comp) marks)⟩
  · exact separated_charted_bridge_deformation hd j k p q ij ik u v hu hv sep hr hl model model' F G ft gt a c pos gap gap'

end ExtendibilityPaper.SectionNine.BridgeSpine

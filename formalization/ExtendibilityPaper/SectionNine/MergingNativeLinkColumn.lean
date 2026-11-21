import ExtendibilityPaper.SectionNine.MergingNativeLinkProfile

/-!
# The native ends of the merging bridge in the form `EndColumn`

`NativeLinkData` collects the rounded pieces of the native material of the
merging bridge: the rounded middle `M`, the rounded fillings `D j` of the
two ends inside the outer disks `O j`, with their exact descriptions and the
seam profile of the middle in the cut collars of width `b/32`.

* `exists_annulus_of_width`: `exists_annulus_in_filling` for a cut collar of
  any width at most `b/32` and any smaller half-height.
* `NativeLinkData.middle_iff`, `NativeLinkData.filling_iff`: in the adapted
  cut collar of width `b/48` the middle and the interior of the filling are
  the two rounded regions of the wall function of the central slice.
* `NativeLinkData.slab_face_point`: a point of the middle in the slab of a
  cut which is not in the interior of the filling is on the cutting disk.
* `NativeLinkData.endColumn`: for a ball chart `Ψ` of the middle and an
  eversion with parameters `q g₀ g₁ δ` whose plate is in the slab of cut `j`
  and whose identity region contains the contact of the middle with the
  tight end `j`, the end `j` has the form `EndColumn` in the adapted collar
  read in `Ambient m`, with `β = b/1024`, `ε = c·b`, `η = b/48`.
* `NativeLinkData.endColumn_wall`: the same with the properties
  `WallProfile` of the wall function of the central slice, in the rim zone
  of depth `b/24`.

Nothing is assumed beyond the listed data.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

/-- The rounded region of a wall value is the rounded region of any other
wall value which agrees with it wherever one of the two is at least `-κ`,
for `ε ≤ κ`. -/
theorem smoothMax_wall_swap {ε κ t a a₀ : ℝ} (hε : 0 < ε) (hκ : ε ≤ κ)
    (wc : -κ ≤ a₀ ∨ -κ ≤ a → a = a₀) : smoothMax ε t a ≤ 0 ↔ smoothMax ε t a₀ ≤ 0 := by
  by_cases h : -κ ≤ a₀ ∨ -κ ≤ a
  · rw [wc h]
  · rw [not_or,not_le,not_le] at h
    rw [CutReassembly.rounded_iff_of_low hε (by linarith [h.2]),
      CutReassembly.rounded_iff_of_low hε (by linarith [h.1])]

variable {m : ℕ} [NeZero m]

variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN

/-- The slab of a cut grows with its width. -/
theorem cutSlabRegion_mono_width (j : Bool) (b : ℝ) {η η' : ℝ} (h : η ≤ η') :
    cutSlabRegion F i ν hs tube j b η ⊆ cutSlabRegion F i ν hs tube j b η' := by
  rintro _ ⟨⟨q,n⟩,⟨hq,hn⟩,rfl⟩
  exact ⟨(q,n),⟨hq,⟨by linarith [hn.1],by linarith [hn.2]⟩⟩,rfl⟩

section Annulus
variable {b c : ℝ} (H : TubeData F i ν s b c) {j : Bool} {η R : ℝ}
  {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)}
  (C : CutCollar F i ν hs tube j b c η R Φ)
include H C

/-- **Outside the wall a cut collar of any width is in the filling.** A
neighborhood of the closed cylinder of half-height `h < η`, outside the ball
of radius `R`, is in the interior of an exact end filling and on the
positive side of the wall. -/
theorem exists_annulus_of_width (hη : η ≤ b/32) {h : ℝ} (hh : h < η) (hΦ : ContDiff ℝ ∞ Φ)
    (hR : 0 < R) (hc : c ≤ 1/128) {I₁ D : Set (Ambient (m+1))}
    (E : EndExact F i ν hs tube j b c I₁ D) :
    ∃ r₁ > 0, ∀ v : normalHyperplane (capAxis i j), R < ‖v‖ → ‖v‖ ≤ R + r₁ →
      ∀ t ∈ Icc (-h) h, Φ (v,t) ∈ interior D ∧
        0 < seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t)) := by
  have hb := H.hb
  have hbs := H.hbs
  have pos := mul_pos H.hc0 hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have openW := (exists_endSelector F i ν hs tube H j).1
  have openPre : IsOpen (Φ ⁻¹' cutEndWindow F i ν hs tube j b) := openW.preimage hΦ.continuous
  have compact : IsCompact (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ Icc (-h) h) :=
    (isCompact_closedBall 0 R).prod isCompact_Icc
  have sub : closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ Icc (-h) h ⊆
      Φ ⁻¹' cutEndWindow F i ν hs tube j b := by
    rintro ⟨v,t⟩ ⟨hv,ht⟩
    exact collar_mem_window F i ν hs tube H j C hη hv ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨δ,hδ,thick⟩ := compact.exists_thickening_subset_open openPre sub
  refine ⟨δ/2,by positivity,fun v far near t ht => ?_⟩
  have tI : t ∈ Ioo (-η) η := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have vpos : 0 < ‖v‖ := hR.trans far
  have d1 : dist v ((R/‖v‖) • v) = ‖v‖ - R := by
    have diff : v - (R/‖v‖) • v = (1 - R/‖v‖) • v := by rw [sub_smul,one_smul]
    have nonneg : 0 ≤ 1 - R/‖v‖ := by
      rw [sub_nonneg,div_le_one vpos]
      exact far.le
    rw [dist_eq_norm,diff,norm_smul,Real.norm_of_nonneg nonneg,sub_mul,one_mul,
      div_mul_cancel₀ _ vpos.ne']
  have hW : Φ (v,t) ∈ cutEndWindow F i ν hs tube j b := by
    apply thick
    rw [mem_thickening_iff]
    refine ⟨((R/‖v‖) • v,t),⟨?_,ht⟩,?_⟩
    · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ vpos.ne']
    · have dd : dist ((v,t) : normalHyperplane (capAxis i j) × ℝ) ((R/‖v‖) • v,t) = ‖v‖ - R := by
        rw [Prod.dist_eq]
        change max (dist v ((R/‖v‖) • v)) (dist t t) = ‖v‖ - R
        rw [dist_self,max_eq_left dist_nonneg,d1]
      rw [dd]
      linarith
  have key := E.window _ hW
  obtain ⟨q,hq,n,hn,eq,-⟩ := hW
  have ns : |n| < s := abs_lt.mpr ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩
  have nval : n = 7*b/16 + t := C.ray_height F i ν hs tube tI ns eq
  subst nval
  have wallPos : 0 < seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t)) := by
    by_contra no
    have wall : seamWall F outN outTube (F.boundaryMap '' rim i j) b (ray (q,7*b/16 + t)) ≤ 0 := by
      rw [eq]
      exact not_lt.mp no
    have inT : ray (q,7*b/16 + t) ∈ roundedTubeBody F i ν hs tube b c :=
      mem_tube_of_wall_nonpos F i ν hs tube H j (interior_subset hq)
        (by
          rw [abs_le]
          constructor <;> linarith [tI.1,tI.2]) wall
    rw [eq] at inT
    have inBall := (C.mem_tube_iff F i ν hs tube tI ⟨q,interior_subset hq,eq⟩).mp inT
    rw [mem_closedBall,dist_zero_right] at inBall
    linarith
  refine ⟨key.mpr ?_,wallPos⟩
  have hU := C.height v t tI
  have inner : smoothMax (c*b) (seamTop F outN outTube b (Φ (v,t)))
      (-seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))) < 0 := by
    rw [hU]
    by_cases g : -seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t)) ≤
        -b/16 + t + c*b
    · have := CutReassembly.smoothMax_le_left_add pos g
      linarith [tI.2]
    · rw [smoothMax_of_ge pos (not_le.mp g).le]
      linarith
  exact (smoothMin_le_right pos _ _).trans_lt inner

end Annulus

variable {b c r : ℝ} (O I : Bool → SmoothDiskEmbedding (m+1))

/-- The rounded pieces of the native material of the merging bridge: the
rounded middle `M` and the rounded fillings `D j` of the two ends. -/
structure NativeLinkData (M : Set (Ambient (m+1))) (D : Bool → SmoothDiskEmbedding (m+1))
    (I₀ : Bool → Set (Ambient (m+1))) : Prop where
  tubeData : TubeData F i ν s b c
  hc : c ≤ 1/256
  buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image
  apart : Disjoint (O false).image (O true).image
  middle : MiddleRounding F i ν hs tube b c M
  ends : ∀ j, EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image
  endExact : ∀ j, EndExact F i ν hs tube j b c (I₀ j) (D j).image
  nested : ∀ j, (D j).image ⊆ interior (O j).image
  profile : ∀ (j : Bool) (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)),
    CutCollar F i ν hs tube j b c (b/32) R Φ →
    SeamProfile F i ν hs tube j b c (b/32) R Φ M ((O j).image \ interior (D j).image)

variable {F i ν hs tube O I}
variable {M : Set (Ambient (m+1))} {D : Bool → SmoothDiskEmbedding (m+1)}
  {I₀ : Bool → Set (Ambient (m+1))}
  (N : NativeLinkData F i ν hs tube (b := b) (c := c) O I M D I₀)
include N

section Collar
variable {j : Bool} {R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)}
  (C : CutCollar F i ν hs tube j b c (b/48) R Φ)
  (WC : WallConstant F i ν hs tube j b (b/48) (b/24) R Φ)
include C WC

/-- **The rounded middle in the adapted collar**, by the wall function of
the central slice. -/
theorem NativeLinkData.middle_iff {v : normalHyperplane (capAxis i j)}
    (hv : v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R) {t : ℝ}
    (ht : t ∈ Ioo (-(b/48)) (b/48)) :
    Φ (v,t) ∈ M ↔ smoothMax (c*b) t
      (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0))) ≤ 0 := by
  have H := N.tubeData
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  have cb : c*b ≤ b/256 := by linarith [mul_le_mul_of_nonneg_right N.hc hb.le]
  obtain ⟨R₃,-,Φ₃,-,C₃⟩ := exists_fixed_cut_collar F i ν hs tube H j
  have Pr := N.profile j R₃ Φ₃ C₃
  have sub : M ⊆ roundedTubeBody F i ν hs tube b c := fun x hx => (N.middle.subset hx).1
  have mem : Φ (v,t) ∈ Φ '' (closedBall 0 R ×ˢ Ioo (-(b/48)) (b/48)) := ⟨(v,t),⟨hv,ht⟩,rfl⟩
  rw [C.image_eq F i ν hs tube H (by linarith)] at mem
  have slab := cutSlabRegion_mono_width F i ν hs tube j b (by linarith : b/48 ≤ b/32) mem.2
  rw [slab_middle_iff F i ν hs tube H j C₃ Pr le_rfl sub slab,C.height v t ht]
  have e : -b/16 + t + b/16 = t := by ring
  rw [e]
  exact smoothMax_wall_swap pos (by linarith) (WC v hv t ht)

/-- **The interior of the rounded filling in the adapted collar**, by the
wall function of the central slice. -/
theorem NativeLinkData.filling_iff {v : normalHyperplane (capAxis i j)}
    (hv : v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R) {t : ℝ}
    (ht : t ∈ Ioo (-(b/48)) (b/48)) :
    Φ (v,t) ∈ interior (D j).image ↔ 0 < smoothMax (c*b) (-t)
      (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0))) := by
  have H := N.tubeData
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  have cb : c*b ≤ b/256 := by linarith [mul_le_mul_of_nonneg_right N.hc hb.le]
  rw [filling_interior_iff F i ν hs tube H j C (by linarith) (by linarith [N.hc]) (N.buf j)
    (N.endExact j) hv ht]
  exact lt_iff_lt_of_le_iff_le (smoothMax_wall_swap pos (by linarith) (WC v hv t ht))

end Collar

/-- **A point of the middle in the slab of a cut which is not in the
interior of the filling is on the cutting disk.** -/
theorem NativeLinkData.slab_face_point (j : Bool) {y : Ambient (m+1)} (hy : y ∈ M)
    (slab : y ∈ cutSlabRegion F i ν hs tube j b (b/32)) (out : y ∉ interior (D j).image) :
    ∃ q ∈ cap i j, ray (q,7*b/16) = y := by
  have H := N.tubeData
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  obtain ⟨R₃,-,Φ₃,-,C₃⟩ := exists_fixed_cut_collar F i ν hs tube H j
  have Pr := N.profile j R₃ Φ₃ C₃
  have hT : y ∈ roundedTubeBody F i ν hs tube b c := (N.middle.subset hy).1
  have mem : y ∈ Φ₃ '' (closedBall 0 R₃ ×ˢ Ioo (-(b/32)) (b/32)) := by
    rw [C₃.image_eq F i ν hs tube H le_rfl]
    exact ⟨hT,slab⟩
  obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := mem
  have mid := (Pr.middle v hv t ht).mp hy
  have fil : smoothMax (c*b) (-t)
      (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ₃ (v,t))) ≤ 0 := by
    by_contra no
    exact out ((filling_interior_iff F i ν hs tube H j C₃ le_rfl (by linarith [N.hc]) (N.buf j)
      (N.endExact j) hv ht).mpr (not_le.mp no))
  obtain ⟨zero,-⟩ := (CutReassembly.rounded_inter_iff pos).mp ⟨mid,fil⟩
  obtain ⟨q,hq,eq,-⟩ := C₃.over_cap F i ν hs tube hv ht
  refine ⟨q,hq,?_⟩
  rw [zero,add_zero] at eq
  rw [eq,zero]

variable (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c)
      (⋃ j, (O j).image \ interior (I j).image)
      (⋃ j, windowCore F i ν hs tube j b) (⋃ j, faceWindow F i ν hs tube j b)
      (⋃ j, {x | reentrantTrench F (F.outwardNormal ν hs tube)
        (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x ≤ 0} ∩ faceWindow F i ν hs tube j b) r)

/-- A point of the middle on the cutting disk of end `j` is the physical
point of a contact point of the middle with the tight end `j`. -/
theorem NativeLinkData.face_mem_end (j : Bool) {y : Ambient (m+1)} (hy : y ∈ M)
    {q : RoundBall.Boundary (m+1)} (hq : q ∈ cap i j) (eq : ray (q,7*b/16) = y) :
    ∃ p ∈ nativeTightEnd F i ν hs tube O I Q M j ∩ nativeMiddle Q M, Q.phys p = y := by
  have H := N.tubeData
  have hb := H.hb
  have hT : y ∈ roundedTubeBody F i ν hs tube b c := (N.middle.subset hy).1
  have inO : y ∈ (O j).image := by
    rw [← eq]
    exact interior_subset (cap_ray_mem_outer F i ν hs tube O N.buf j hq
      (abs_lt.mpr ⟨by linarith,by linarith⟩))
  have inEnds : y ∈ raisedEndCaps F i ν hs tube b :=
    ⟨j,q,hq,7*b/16,⟨le_rfl,by linarith⟩,eq⟩
  exact ⟨Q.tubePoint ⟨y,hT⟩,⟨Or.inl ⟨Or.inr ⟨⟨y,hT⟩,inEnds,rfl⟩,inO⟩,⟨⟨y,hT⟩,hy,rfl⟩⟩,rfl⟩

/-- **The native end `j` in the form `EndColumn`, with the wall profile.**
The wall function of the central slice is continuous, positive on the
annular part, smooth near the rim zone of depth `b/24` and regular at its
zeros. -/
theorem NativeLinkData.endColumn_wall (j : Bool) {Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)}
    (hM : Ψ '' closedBall (0 : Ambient (m+1)) 1 = M) {q : Ambient (m+1)} {g₀ g₁ δ : ℝ}
    (P : EvertParams q g₀ g₁ δ)
    (contact : ∀ x ∈ nativeTightEnd F i ν hs tube O I Q M j ∩ nativeMiddle Q M,
      ‖ballChart Q Ψ x‖ = 1 ∧ g₁ < ⟪q,ballChart Q Ψ x⟫_ℝ)
    (plate : ∀ x : Ambient (m+1), ‖x‖ ≤ 1 → (1 - δ)^2 < ‖x‖^2 → g₀ < ⟪q,x⟫_ℝ →
      Ψ x ∈ cutSlabRegion F i ν hs tube j b (b/32)) :
    ∃ (Φ : Ambient m × ℝ → Ambient (m+1)) (R R' : ℝ) (W : Ambient m → ℝ),
      EndColumn Ψ q g₀ g₁ δ (O j).image (D j).image
        (Q.phys '' nativeTightEnd F i ν hs tube O I Q M j) Φ (b/1024) (c*b) (b/48) R R' W ∧
      WallProfile W R R' (b/24) := by
  classical
  subst hM
  have H := N.tubeData
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  have cb : c*b ≤ b/256 := by linarith [mul_le_mul_of_nonneg_right N.hc hb.le]
  have hc128 : c ≤ 1/128 := by linarith [N.hc]
  have nonzero : capAxis i j ≠ 0 := fun zero => by
    have := capAxis_norm i j
    rw [zero,norm_zero] at this
    exact zero_ne_one this
  let : Fact (Module.finrank ℝ (Ambient (m+1)) = m+1) := ⟨by simp [Ambient]⟩
  let L : Ambient m ≃ₗᵢ[ℝ] normalHyperplane (capAxis i j) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton m nonzero).repr.symm
  obtain ⟨R,hR,Φa,hΦ,C,WC⟩ := exists_adapted_cut_collar F i ν hs tube H j
  obtain ⟨r₁,hr₁,ann⟩ := exists_annulus_of_width F i ν hs tube H C (by linarith)
    (h := 20*(b/1024)) (by linarith) hΦ hR hc128 (N.endExact j)
  obtain ⟨pieces,-,-⟩ := three_material_cut_pieces F i ν hs tube H O I N.buf N.apart Q
  let pairL : Ambient m × ℝ → normalHyperplane (capAxis i j) × ℝ := fun p => (L p.1,p.2)
  have sPair : ContDiff ℝ ∞ pairL :=
    (L.toContinuousLinearEquiv.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have sBack : ContDiff ℝ ∞ (fun p : normalHyperplane (capAxis i j) × ℝ =>
      ((L.symm p.1,p.2) : Ambient m × ℝ)) :=
    (L.symm.toContinuousLinearEquiv.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have ball : ∀ {u : Ambient m}, ‖u‖ ≤ R →
      L u ∈ closedBall (0 : normalHyperplane (capAxis i j)) R := fun h => by
    rw [mem_closedBall_zero_iff,L.norm_map]
    exact h
  have back : ∀ {v : normalHyperplane (capAxis i j)}, v ∈ closedBall (0 : _) R →
      ‖L.symm v‖ ≤ R := fun h => by
    rw [L.symm.norm_map]
    exact mem_closedBall_zero_iff.mp h
  have inI : ∀ {t : ℝ}, -(c*b) ≤ t → t < b/48 → t ∈ Ioo (-(b/48)) (b/48) := fun lo hi =>
    ⟨by linarith,hi⟩
  -- the collar over the ball is in the outer disk
  have outerA : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
      ∀ t ∈ Ioo (-(b/48)) (b/48), Φa (v,t) ∈ (O j).image := by
    intro v hv t ht
    obtain ⟨q',hq',eq,-⟩ := C.over_cap F i ν hs tube hv ht
    rw [← eq]
    exact interior_subset (cap_ray_mem_outer F i ν hs tube O N.buf j hq'
      (abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩))
  -- a collar point at nonnegative height is not in the interior of the middle
  have noInt : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
      ∀ t ∈ Ico (0:ℝ) (b/48), Φa (v,t) ∉ interior (Ψ '' closedBall (0 : Ambient (m+1)) 1) := by
    intro v hv t ht hint
    have cont : ContinuousAt (fun τ : ℝ => Φa (v,τ)) t :=
      (hΦ.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    have ev : ∀ᶠ τ in 𝓝 t, Φa (v,τ) ∈ interior (Ψ '' closedBall (0 : Ambient (m+1)) 1) :=
      cont.eventually (isOpen_interior.mem_nhds hint)
    obtain ⟨τ,hτ,hI⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT ht.2)).exists
    have le := (C.middle v hv τ ⟨by linarith [hI.1,ht.1],hI.2⟩).mp
      (N.middle.subset (interior_subset hτ))
    linarith [hI.1,ht.1]
  -- the contact of a point of the cutting disk
  have faceContact : ∀ {y : Ambient (m+1)}, y ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1 →
      y ∈ cutSlabRegion F i ν hs tube j b (b/32) → y ∉ interior (D j).image →
      (‖Ψ.symm y‖ = 1 ∧ g₁ < ⟪q,Ψ.symm y⟫_ℝ) ∧
        ∃ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, Φa (v,0) = y := by
    intro y yM slab out
    obtain ⟨q',hq',eq⟩ := N.slab_face_point j yM slab out
    obtain ⟨p,hp,php⟩ := N.face_mem_end Q j yM hq' eq
    have cp := contact p hp
    have bc : ballChart Q Ψ p = Ψ.symm y := by
      change Ψ.symm (Q.phys p) = Ψ.symm y
      rw [php]
    rw [bc] at cp
    have hT : ray (q',7*b/16) ∈ roundedTubeBody F i ν hs tube b c := by
      rw [eq]
      exact (N.middle.subset yM).1
    obtain ⟨v,hv,ev⟩ := C.mem_of_ray F i ν hs tube hq' (n := 7*b/16)
      (by
        rw [sub_self]
        exact ⟨by linarith,by linarith⟩) hT
    rw [sub_self] at ev
    exact ⟨cp,v,hv,ev.trans eq⟩
  -- a point of the original end in the interior of the filling
  have endCase : ∀ x : Q.Bridge,
      x ∈ (range Q.annulusPoint ∪ Q.tubePoint '' (Subtype.val ⁻¹' raisedEndCaps F i ν hs tube b)) ∩
        Q.phys ⁻¹' (O j).image →
      Q.phys x ∈ interior (D j).image →
      ∃ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∃ t ∈ Icc (-(c*b)) (c*b),
        Φa (v,t) = Q.phys x ∧ Q.phys x ∉ interior (Ψ '' closedBall (0 : Ambient (m+1)) 1) := by
    intro x hx inD
    have inE : Q.phys x ∈ physicalCutEnd F i ν hs tube j (O j).image (I j).image b c :=
      (pieces j).2.1.subset (mem_image_of_mem _ hx)
    obtain ⟨q',hq',n,eq,lo,hi,-,wall⟩ := (N.ends j).lost _ inE (fun h => h.2 inD)
    have hT : ray (q',n) ∈ roundedTubeBody F i ν hs tube b c :=
      mem_tube_of_wall_nonpos F i ν hs tube H j (interior_subset hq')
        (abs_le.mpr ⟨by linarith,by linarith⟩) (by
          rw [eq]
          exact wall)
    have tI : n - 7*b/16 ∈ Ioo (-(b/48)) (b/48) := ⟨by linarith,by linarith⟩
    obtain ⟨v,hv,ev⟩ := C.mem_of_ray F i ν hs tube (interior_subset hq') (n := n) tI hT
    have val : Φa (v,n - 7*b/16) = Q.phys x := ev.trans eq
    have small : n - 7*b/16 < c*b := by
      by_contra big
      have inD' : Φa (v,n - 7*b/16) ∈ interior (D j).image := by
        rw [val]
        exact inD
      have gt := (filling_interior_iff F i ν hs tube H j C (by linarith) hc128 (N.buf j)
        (N.endExact j) hv tI).mp inD'
      have le := CutReassembly.smoothMax_nonpos_of_deep pos
        (by linarith : -(n - 7*b/16) ≤ 0)
        (C.wall_nonpos F i ν hs tube H.hc0 hb hv tI) (Or.inl (by linarith [not_lt.mp big]))
      linarith
    refine ⟨v,hv,n - 7*b/16,⟨by linarith,small.le⟩,val,?_⟩
    rw [← val]
    exact noInt v hv _ ⟨by linarith,by linarith⟩
  refine ⟨fun p => Φa (L p.1,p.2),R,R + r₁,
    fun u => seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φa (L u,0)),?_,?_⟩
  exact
    { params := P
      hβ := by positivity
      hε := pos
      hεβ := by linarith
      hη := by linarith
      hR := hR
      hR' := by linarith
      smooth := hΦ.comp sPair
      injOn := by
        rintro ⟨u,t⟩ ⟨-,ht⟩ ⟨u',t'⟩ ⟨-,ht'⟩ eq
        have same := C.injOn (show ((L u,t) : normalHyperplane (capAxis i j) × ℝ) ∈
          (univ : Set (normalHyperplane (capAxis i j))) ×ˢ Ioo (-(b/48)) (b/48) from ⟨trivial,ht⟩)
          (show ((L u',t') : normalHyperplane (capAxis i j) × ℝ) ∈
            (univ : Set (normalHyperplane (capAxis i j))) ×ˢ Ioo (-(b/48)) (b/48) from
            ⟨trivial,ht'⟩) eq
        have e1 : L u = L u' := congrArg Prod.fst same
        have e2 : t = t' := congrArg Prod.snd same
        rw [L.injective e1,e2]
      immersion := by
        intro u t ht
        apply linkComp_fderiv_injective (g := Φa) (f := pairL)
        · exact (hΦ.differentiable (by simp)) _
        · exact (sPair.differentiable (by simp)) _
        · exact C.immersion (L u) t ht
        · exact injective_fderiv_of_leftInverse
            (g := fun p : normalHyperplane (capAxis i j) × ℝ =>
              ((L.symm p.1,p.2) : Ambient m × ℝ))
            ((sPair.differentiable (by simp)) _) ((sBack.differentiable (by simp)) _)
            (Eventually.of_forall fun z => by simp [pairL])
      wall := fun u hu =>
        C.wall_nonpos F i ν hs tube H.hc0 hb (ball hu) ⟨by linarith,by linarith⟩
      middle := fun u hu t ht => N.middle_iff C WC (ball hu) ht
      filling := fun u hu t ht => N.filling_iff C WC (ball hu) ht
      annulus := by
        intro u far near t ht
        obtain ⟨inD,wpos⟩ := ann (L u) (by rw [L.norm_map]; exact far)
          (by rw [L.norm_map]; exact near) t ht
        refine ⟨inD,fun hm => ?_⟩
        have le := (le_smoothMax_right pos _ _).trans ((N.middle.subset hm).1.2 j)
        linarith
      outer := fun u hu t ht => outerA (L u) (ball hu) t ht
      contactId := by
        intro u hu t ht fr
        have tI : t ∈ Ioo (-(b/48)) (b/48) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
        obtain ⟨q',hq',eq,hT⟩ := C.over_cap F i ν hs tube (ball hu) tI
        have yM : Φa (L u,t) ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1 :=
          (isClosed_ballImage Ψ).frontier_subset fr
        have tight : Q.tubePoint ⟨Φa (L u,t),hT⟩ ∈
            nativeTightEnd F i ν hs tube O I Q (Ψ '' closedBall (0 : Ambient (m+1)) 1) j :=
          Or.inr ⟨⟨(q',7*b/16 + t),⟨hq',⟨by linarith [ht.1],by linarith [ht.2]⟩⟩,eq⟩,fr.2⟩
        have mid : Q.tubePoint ⟨Φa (L u,t),hT⟩ ∈
            nativeMiddle Q (Ψ '' closedBall (0 : Ambient (m+1)) 1) := ⟨⟨_,hT⟩,yM,rfl⟩
        obtain ⟨n1,n2⟩ := contact _ ⟨tight,mid⟩
        exact P.mem_evertId_of_sphere n1 n2
      unit := by
        intro y hy le
        obtain ⟨n1,n2,n3⟩ := P.pushOut_le_one le
        have slab := plate (Ψ.symm y) n1 n2 n3
        rw [Ψ.apply_symm_apply] at slab
        have yM : y ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1 :=
          ⟨Ψ.symm y,mem_closedBall_zero_iff.mpr n1,Ψ.apply_symm_apply y⟩
        obtain ⟨⟨c1,c2⟩,v,hv,ev⟩ := faceContact yM slab hy
        refine ⟨L.symm v,back hv,?_,P.mem_evertId_of_sphere c1 c2,c1⟩
        change Φa (L (L.symm v),0) = y
        rw [L.apply_symm_apply,ev]
      inner := by
        have g1pos : 0 < g₁ := P.pos.trans P.lt
        have dp := P.δpos
        have dl := P.δlt
        let a : ℝ := max g₁ ((1 + (1 - δ)^2)/2)
        have a1 : a < 1 := max_lt P.lt_one (by nlinarith)
        have ag : g₁ ≤ a := le_max_left _ _
        have ad : (1 + (1 - δ)^2)/2 ≤ a := le_max_right _ _
        let σ : ℝ := (1 + a)/2
        have σ1 : σ < 1 := by
          change (1 + a)/2 < 1
          linarith
        have σa : a < σ := by
          change a < (1 + a)/2
          linarith
        have σsq : a < σ^2 := by
          change a < ((1 + a)/2)^2
          nlinarith [sq_pos_of_pos (by linarith : (0:ℝ) < 1 - a)]
        have σpos : 0 < σ := by linarith
        have nx : ‖σ • q‖ = σ := by rw [norm_smul,P.unit,mul_one,Real.norm_of_nonneg σpos.le]
        have ix : ⟪q,σ • q⟫_ℝ = σ := by
          rw [inner_smul_right,real_inner_self_eq_norm_sq,P.unit]
          ring
        have hid : σ • q ∈ evertId q g₁ δ := by
          refine ⟨?_,?_,?_⟩
          · rw [nx]
            linarith
          · rw [ix]
            linarith
          · rw [nx,ix]
            nlinarith
        have push : pushOut q g₀ g₁ δ (σ • q) = σ • q := P.pushOut_of_mem_evertId hid
        have yM : Ψ (σ • q) ∈ Ψ '' closedBall (0 : Ambient (m+1)) 1 :=
          mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (by rw [nx]; exact σ1.le))
        have slab := plate (σ • q) (by rw [nx]; exact σ1.le)
          (by
            rw [nx]
            nlinarith)
          (by
            rw [ix]
            linarith [P.lt])
        have inD : Ψ (σ • q) ∈ interior (D j).image := by
          by_contra out
          obtain ⟨⟨c1,-⟩,-⟩ := faceContact yM slab out
          rw [Ψ.symm_apply_apply,nx] at c1
          linarith
        refine ⟨Ψ (σ • q),inD,?_⟩
        rw [Ψ.symm_apply_apply,push,nx]
        exact σ1
      ends := by
        rintro _ ⟨x,hx,rfl⟩ inD
        have fromA : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
            ∀ t ∈ Icc (-(c*b)) (c*b), Φa (v,t) = Q.phys x →
            Q.phys x ∉ interior (Ψ '' closedBall (0 : Ambient (m+1)) 1) →
            ∃ u : Ambient m, ‖u‖ ≤ R ∧ ∃ t ∈ Icc (-(c*b)) (c*b),
              Φa (L u,t) = Q.phys x ∧
                Q.phys x ∉ interior (Ψ '' closedBall (0 : Ambient (m+1)) 1) := by
          intro v hv t ht val out
          refine ⟨L.symm v,back hv,t,ht,?_,out⟩
          rw [L.apply_symm_apply,val]
        rcases Q.bridge_cover x with ⟨u,rfl⟩|⟨a,rfl⟩
        · rcases hx with hend|hstrip
          · obtain ⟨v,hv,t,ht,val,out⟩ := endCase _ hend inD
            exact fromA v hv t ht val out
          · obtain ⟨⟨⟨q',n⟩,⟨hq',hn⟩,eq⟩,out⟩ := hstrip
            have eq' : ray (q',n) = u.val := eq
            have hT : ray (q',n) ∈ roundedTubeBody F i ν hs tube b c := by
              rw [eq']
              exact u.property
            obtain ⟨v,hv,ev⟩ := C.mem_of_ray F i ν hs tube hq' (n := n)
              ⟨by linarith [hn.1],by linarith [hn.2]⟩ hT
            exact fromA v hv (n - 7*b/16) ⟨by linarith [hn.1],by linarith [hn.2]⟩
              (ev.trans eq) out
        · have hend : Q.annulusPoint a ∈
              (range Q.annulusPoint ∪
                Q.tubePoint '' (Subtype.val ⁻¹' raisedEndCaps F i ν hs tube b)) ∩
              Q.phys ⁻¹' (O j).image :=
            ⟨Or.inl (mem_range_self a),
              show Q.phys (Q.annulusPoint a) ∈ (O j).image from
                interior_subset (N.nested j (interior_subset inD))⟩
          obtain ⟨v,hv,t,ht,val,out⟩ := endCase _ hend inD
          exact fromA v hv t ht val out
      tube := by
        intro u hu t ht out
        have tI : t ∈ Ioo (-(b/48)) (b/48) := ⟨by linarith [ht.1],ht.2⟩
        obtain ⟨q',hq',eq,hT⟩ := C.over_cap F i ν hs tube (ball hu) tI
        refine ⟨Q.tubePoint ⟨Φa (L u,t),hT⟩,?_,rfl⟩
        by_cases h0 : 0 ≤ t
        · exact Or.inl ⟨Or.inr ⟨⟨_,hT⟩,((C.ends (L u) (ball hu) t tI).mpr h0).2,rfl⟩,
            outerA (L u) (ball hu) t tI⟩
        · exact Or.inr ⟨⟨(q',7*b/16 + t),⟨hq',⟨by linarith [ht.1],by linarith⟩⟩,eq⟩,
            fun h => out (interior_subset h)⟩
      shell := by
        rintro y hy
        have inE : y ∈ physicalCutEnd F i ν hs tube j (O j).image (I j).image b c :=
          (N.ends j).inside hy
        obtain ⟨p,hp,rfl⟩ := (pieces j).2.1.superset inE
        exact ⟨p,Or.inl hp,rfl⟩
      sub := by
        rintro _ ⟨x,hx|hx,rfl⟩
        · exact hx.2
        · obtain ⟨⟨⟨q',n⟩,⟨hq',hn⟩,eq⟩,-⟩ := hx
          rw [← eq]
          exact interior_subset (cap_ray_mem_outer F i ν hs tube O N.buf j hq'
            (abs_lt.mpr ⟨by linarith [hn.1],by linarith [hn.2]⟩))
      nested := N.nested j }
  -- the wall function of the central slice
  have t0 : (0:ℝ) ∈ Ioo (-(b/48)) (b/48) := ⟨by linarith,by linarith⟩
  have sSlice : ContDiff ℝ ∞ (fun u : Ambient m => Φa (L u,0)) :=
    hΦ.comp (L.toContinuousLinearEquiv.contDiff.prodMk contDiff_const)
  have slab : ∀ u : Ambient m, ‖u‖ ≤ R →
      Φa (L u,0) ∈ cutSlabRegion F i ν hs tube j b (b/48) := by
    intro u hu
    have mem : Φa (L u,0) ∈ Φa '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
        Ioo (-(b/48)) (b/48)) := ⟨(L u,0),⟨ball hu,t0⟩,rfl⟩
    rw [C.image_eq F i ν hs tube H (by linarith)] at mem
    exact mem.2
  exact
    { continuous := by
        have wEq : ∀ u : Ambient m, wallAt F i j b Φa (0,L u) =
            seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φa (L u,0)) := by
          intro u
          have hh : F.signedNormalHeight outN outTube (Φa (L u,0)) = 7*b/16 + 0 := by
            have h := C.height (L u) 0 t0
            unfold seamTop at h
            linarith
          change (b*(7*b/16 + 0) - 3*b^2/16 -
            infDist (Φa (L u,0)) (F.boundaryMap '' rim i j) ^ 2)/b = _
          unfold seamWall trenchFunction
          rw [hh]
          congr 1
          ring
        have cont : Continuous (fun u : Ambient m => wallAt F i j b Φa (0,L u)) :=
          (continuous_wallAt F i j b hΦ.continuous).comp
            (continuous_const.prodMk L.continuous)
        exact cont.congr wEq
      pos := fun u far near =>
        (ann (L u) (by rw [L.norm_map]; exact far) (by rw [L.norm_map]; exact near) 0
          ⟨by linarith,by linarith⟩).2
      smooth := by
        refine ⟨(fun u : Ambient m => Φa (L u,0)) ⁻¹' thickening s (F.boundaryMap '' rim i j),
          isOpen_thickening.preimage sSlice.continuous,?_,?_⟩
        · rintro u ⟨hu,lo⟩
          have le := C.wall_nonpos F i ν hs tube H.hc0 hb (ball hu) t0
          exact (slab_submersion F i ν hs tube H j (slab u hu)
            ⟨by linarith,by linarith⟩).1
        · exact (contDiff_snd.comp_contDiffOn (cut_coords_smooth F i ν hs tube H j)).comp
            sSlice.contDiffOn (fun u hu => hu)
      regular := by
        intro u hu zero zeroD
        have sub := slab_submersion F i ν hs tube H j (slab u hu)
          (show seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φa (L u,0)) ∈
            Icc (-b/12) (b/32) from ⟨by rw [zero]; linarith,by rw [zero]; linarith⟩)
        have dcw : DifferentiableAt ℝ (cutWallCoordinates F i ν hs tube j b) (Φa (L u,0)) :=
          ((cut_coords_smooth F i ν hs tube H j).contDiffAt
            (isOpen_thickening.mem_nhds sub.1)).differentiableAt (by simp)
        have dσ : DifferentiableAt ℝ (fun u : Ambient m => Φa (L u,0)) u :=
          (sSlice.differentiable (by simp)) u
        let Lc := fderiv ℝ (cutWallCoordinates F i ν hs tube j b) (Φa (L u,0))
        let Sd := fderiv ℝ (fun u : Ambient m => Φa (L u,0)) u
        have sIn : ContDiff ℝ ∞ (fun u : Ambient m =>
            ((L u,0) : normalHyperplane (capAxis i j) × ℝ)) :=
          L.toContinuousLinearEquiv.contDiff.prodMk contDiff_const
        have sOut : ContDiff ℝ ∞ (fun p : normalHyperplane (capAxis i j) × ℝ => L.symm p.1) :=
          L.symm.toContinuousLinearEquiv.contDiff.comp contDiff_fst
        have injS : Injective Sd := by
          apply linkComp_fderiv_injective (g := Φa)
            (f := fun u : Ambient m => ((L u,0) : normalHyperplane (capAxis i j) × ℝ))
          · exact (hΦ.differentiable (by simp)) _
          · exact (sIn.differentiable (by simp)) _
          · exact C.immersion (L u) 0 t0
          · exact injective_fderiv_of_leftInverse
              (g := fun p : normalHyperplane (capAxis i j) × ℝ => L.symm p.1)
              ((sIn.differentiable (by simp)) _) ((sOut.differentiable (by simp)) _)
              (Eventually.of_forall fun z => by simp)
        have hp : HasFDerivAt (cutWallCoordinates F i ν hs tube j b ∘
            (fun u : Ambient m => Φa (L u,0))) (Lc.comp Sd) u :=
          HasFDerivAt.comp (g := cutWallCoordinates F i ν hs tube j b)
            (f := fun u : Ambient m => Φa (L u,0)) u dcw.hasFDerivAt dσ.hasFDerivAt
        have hp1 : HasFDerivAt
            (fun u : Ambient m => (cutWallCoordinates F i ν hs tube j b (Φa (L u,0))).1)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (Lc.comp Sd)) u :=
          HasFDerivAt.comp (g := fun p : ℝ × ℝ => p.1)
            (f := cutWallCoordinates F i ν hs tube j b ∘ (fun u : Ambient m => Φa (L u,0)))
            u (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt hp
        have hp2 : HasFDerivAt
            (fun u : Ambient m => (cutWallCoordinates F i ν hs tube j b (Φa (L u,0))).2)
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (Lc.comp Sd)) u :=
          HasFDerivAt.comp (g := fun p : ℝ × ℝ => p.2)
            (f := cutWallCoordinates F i ν hs tube j b ∘ (fun u : Ambient m => Φa (L u,0)))
            u (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt hp
        have hconst : HasFDerivAt
            (fun u : Ambient m => (cutWallCoordinates F i ν hs tube j b (Φa (L u,0))).1)
            (0 : Ambient m →L[ℝ] ℝ) u :=
          (hasFDerivAt_const (-b/16 + 0) u).congr_of_eventuallyEq
            (Eventually.of_forall fun u' => C.height (L u') 0 t0)
        have fstZero : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (Lc.comp Sd) = 0 :=
          hp1.unique hconst
        have sndZero : (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (Lc.comp Sd) = 0 :=
          hp2.fderiv.symm.trans zeroD
        have zeroLS : Lc.comp Sd = 0 := by
          ext w
          · have := congrArg (fun A : Ambient m →L[ℝ] ℝ => A w) fstZero
            simpa using this
          · have := congrArg (fun A : Ambient m →L[ℝ] ℝ => A w) sndZero
            simpa using this
        have dim : Module.finrank ℝ (Ambient m) + 1 = Module.finrank ℝ (Ambient (m+1)) := by
          simp [Ambient]
        exact not_injective_into_kernel dim Lc Sd sub.2 injS zeroLS }

/-- **The native end `j` in the form `EndColumn`.** -/
theorem NativeLinkData.endColumn (j : Bool) {Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)}
    (hM : Ψ '' closedBall (0 : Ambient (m+1)) 1 = M) {q : Ambient (m+1)} {g₀ g₁ δ : ℝ}
    (P : EvertParams q g₀ g₁ δ)
    (contact : ∀ x ∈ nativeTightEnd F i ν hs tube O I Q M j ∩ nativeMiddle Q M,
      ‖ballChart Q Ψ x‖ = 1 ∧ g₁ < ⟪q,ballChart Q Ψ x⟫_ℝ)
    (plate : ∀ x : Ambient (m+1), ‖x‖ ≤ 1 → (1 - δ)^2 < ‖x‖^2 → g₀ < ⟪q,x⟫_ℝ →
      Ψ x ∈ cutSlabRegion F i ν hs tube j b (b/32)) :
    ∃ (Φ : Ambient m × ℝ → Ambient (m+1)) (R R' : ℝ) (W : Ambient m → ℝ),
      EndColumn Ψ q g₀ g₁ δ (O j).image (D j).image
        (Q.phys '' nativeTightEnd F i ν hs tube O I Q M j) Φ (b/1024) (c*b) (b/48) R R' W := by
  obtain ⟨Φ,R,R',W,col,-⟩ := N.endColumn_wall Q j hM P contact plate
  exact ⟨Φ,R,R',W,col⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.smoothMax_wall_swap,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cutSlabRegion_mono_width,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_annulus_of_width,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeLinkData.middle_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeLinkData.filling_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeLinkData.slab_face_point,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeLinkData.face_mem_end,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeLinkData.endColumn_wall,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeLinkData.endColumn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

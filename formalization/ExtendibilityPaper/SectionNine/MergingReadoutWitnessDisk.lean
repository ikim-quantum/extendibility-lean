import ExtendibilityPaper.SectionNine.MergingBufferedBallMarginal

/-! The physical readout regions of Theorem 9.16. The region for the ball
argument is the union of the filled sphere and the closed cap neighborhoods
with an open neighborhood of the middle band removed. It contains BC, fills
its outer cusps, and stays outside the band neighborhood together with its
witness buffer. All statements are in the physical metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
namespace ExtendibilityPaper.SectionNine.StandardMerging
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
local notation "Γ" => F.boundaryMap '' band i

/-- The filled sphere together with the closed `h`-neighborhood of the two
caps, outside the open `m`-neighborhood of the middle band. -/
def readoutBody (h m : ℝ) : Set (Ambient d) :=
  (F.image ∪ cthickening h (capPair F i)) \ thickening m Γ

/-- The complementary region for the exterior argument: the part of the
filled sphere outside the cap neighborhoods, with the closed
`m`-neighborhood of the middle band. -/
def exteriorHole (a m : ℝ) : Set (Ambient d) :=
  (F.image \ thickening a (capPair F i)) ∪ cthickening m Γ

theorem isCompact_capPair : IsCompact (capPair F i) := by
  have piece (u : Bool) : IsCompact (capImage F i u) := by
    apply IsCompact.image _ F.boundaryMap.contMDiff.continuous
    cases u
    · exact (isClosed_le (continuous_boundary_coordinate i) (continuous_const (y:= -(1:ℝ)/2))).isCompact
    · exact (isClosed_le (continuous_const (y:=(1:ℝ)/2)) (continuous_boundary_coordinate i)).isCompact
  exact (piece false).union (piece true)

theorem capPair_nonempty : (capPair F i).Nonempty := by
  let n : Boundary d := ⟨EuclideanSpace.single i 1,by simp⟩
  exact ⟨_,Or.inr ⟨n,by norm_num [cap,n],rfl⟩⟩

theorem capPair_subset_image : capPair F i ⊆ F.image := by
  rintro x (h|h) <;> exact F.boundary_subset_image (image_subset_range _ _ h)

theorem band_subset_image : Γ ⊆ F.image :=
  (image_subset_range _ _).trans F.boundary_subset_image

theorem isCompact_readoutBody (h m : ℝ) : IsCompact (readoutBody F i h m) :=
  (F.isCompact_image.union (isCompact_capPair F i).cthickening).diff isOpen_thickening

theorem readoutBody_subset_cthickening_image {h : ℝ} (_hh : 0≤h) (m : ℝ) :
    readoutBody F i h m ⊆ cthickening h F.image := by
  rintro x ⟨hx|hx,-⟩
  · exact self_subset_cthickening _ hx
  · exact cthickening_subset_of_subset h (capPair_subset_image F i) hx

/-- The readout region contains every point of B and of C. -/
theorem output_subset_readoutBody {a m : ℝ} (hm : m≤a) :
    (configuration F i a).B ∪ (configuration F i a).C ⊆ readoutBody F i a m := by
  rintro x (hb|hC)
  · exact ⟨Or.inr (thickening_subset_cthickening _ _ hb.1),fun h => hb.2 (thickening_mono hm _ h)⟩
  · exact ⟨Or.inl (interior_subset hC.1),fun h => hC.2 (Or.inr (thickening_mono hm _ h))⟩

/-- Every other point of the readout region is in DE, or lies on the closed
outer face of a cap neighborhood outside BCDE. -/
theorem readoutBody_subset {a m : ℝ} (ha : 0<a) :
    readoutBody F i a m ⊆ (configuration F i a).B ∪ (configuration F i a).C ∪
      (configuration F i a).discardedSide ∪
      ({x | infDist x (capPair F i)=a} \ (configuration F i a).support) := by
  rintro x ⟨hx,-⟩
  by_cases hV : x∈thickening a Γ
  · exact Or.inl (Or.inr ((discarded F i a) ▸ hV))
  by_cases hU : x∈thickening a (capPair F i)
  · exact Or.inl (Or.inl (Or.inl ⟨hU,hV⟩))
  by_cases hi : x∈interior F.image
  · exact Or.inl (Or.inl (Or.inr ⟨hi,fun h => h.elim hU hV⟩))
  have notImage : x∉F.image := by
    intro him
    have fr : x∈frontier F.image := ⟨subset_closure him,hi⟩
    rw [←F.boundaryMap_range_eq_frontier,←patches_cover F i] at fr
    rcases fr with h|h
    · exact hU (self_subset_thickening ha _ h)
    · exact hV (self_subset_thickening ha _ h)
  have hne := capPair_nonempty F i
  have closed : infDist x (capPair F i)≤a :=
    (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) ha.le).mp (hx.resolve_left notImage)
  refine Or.inr ⟨le_antisymm closed (not_lt.mp fun h => hU ((mem_thickening_iff_infDist_lt hne).mpr h)),?_⟩
  rintro (((hb|hC)|hD)|hE)
  · exact hU hb.1
  · exact hi hC.1
  · exact hV hD.1
  · exact hV hE.2

/-- Moving along a segment to the nearest cap by `a-h` keeps a point outside
the band neighborhood. Hence BC at thickness `a` lies within `a-h` of the
closed region at thickness `h`. -/
theorem output_subset_cthickening_readoutBody {a h : ℝ} (hh : 0<h) (hha : h≤a) :
    (configuration F i a).B ∪ (configuration F i a).C ⊆
      cthickening (a-h) (readoutBody F i h h) := by
  have core {x : Ambient d} (hV : x∉thickening a Γ)
      (hx : x∈F.image ∨ x∈thickening a (capPair F i)) :
      x∈cthickening (a-h) (readoutBody F i h h) := by
    have notV : x∉thickening h Γ := fun mem => hV (thickening_mono hha _ mem)
    rcases hx with him|hU
    · exact self_subset_cthickening _ ⟨Or.inl him,notV⟩
    obtain ⟨p,hp,hxp⟩ := mem_thickening_iff.mp hU
    by_cases near : dist x p≤h
    · exact self_subset_cthickening _ ⟨Or.inr (mem_cthickening_of_dist_le x p h _ hp near),notV⟩
    rw [not_le] at near
    have pos : 0<dist x p := hh.trans near
    let y := p+(h/dist x p) • (x-p)
    have yp : dist y p=h := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hh pos),
        ←dist_eq_norm,div_mul_cancel₀ _ pos.ne']
    have xy : dist x y=dist x p-h := by
      have eq : x-y=(1-h/dist x p) • (x-p) := by
        change x-(p+(h/dist x p) • (x-p))=_
        module
      rw [dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one pos).mpr near.le)),←dist_eq_norm,sub_mul,one_mul,
        div_mul_cancel₀ _ pos.ne']
    apply mem_cthickening_of_dist_le x y _ _ ?_ (by rw [xy]; linarith)
    refine ⟨Or.inr (mem_cthickening_of_dist_le y p h _ hp yp.le),?_⟩
    intro mem
    obtain ⟨z,hz,hyz⟩ := mem_thickening_iff.mp mem
    exact hV (mem_thickening_iff.mpr ⟨z,hz,by linarith [dist_triangle x y z]⟩)
  rintro x (hb|hC)
  · exact core hb.2 (Or.inr hb.1)
  · exact core (fun mem => hC.2 (Or.inr mem)) (Or.inl (interior_subset hC.1))

variable {X Y : Set (Ambient d)} {e h m : ℝ}

/-- An open neighborhood of a set within distance `e` of the readout region
misses the open band neighborhood of radius `t`, when `t+δ+e≤m`. -/
theorem readout_buffer_avoids_band (he : 0≤e) (outer : X ⊆ cthickening e (readoutBody F i h m))
    {δ t : ℝ} (margin : t+δ+e≤ m) : Disjoint (thickening δ X) (thickening t Γ) := by
  rw [disjoint_left]
  intro x hx inBand
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  have near := outer hy
  rw [(isCompact_readoutBody F i h m).cthickening_eq_biUnion_closedBall he] at near
  obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp near
  obtain ⟨g,hg,hxg⟩ := mem_thickening_iff.mp inBand
  have hzy := mem_closedBall.mp hyz
  apply hz.2
  refine mem_thickening_iff.mpr ⟨g,hg,?_⟩
  have tri := dist_triangle4 z y x g
  rw [dist_comm z y,dist_comm y x] at tri
  linarith

/-- The same neighborhood stays in every host containing an open
neighborhood of the filled sphere of radius `δ+e+h`. -/
theorem readout_buffer_subset_host (he : 0≤e) (hh : 0≤h)
    (outer : X ⊆ cthickening e (readoutBody F i h m)) {δ ρ : ℝ}
    (hY : thickening ρ F.image ⊆ Y) (fit : δ+e+h≤ρ) : thickening δ X ⊆ Y := by
  have step : X ⊆ cthickening (e+h) F.image :=
    outer.trans ((cthickening_subset_of_subset e (readoutBody_subset_cthickening_image F i hh m)).trans
      (cthickening_cthickening_subset he hh _))
  exact (thickening_subset_of_subset δ step).trans
    ((thickening_cthickening_subset δ (add_nonneg he hh) _).trans
      ((thickening_mono (by linarith) _).trans hY))

/-- The open `2r`-neighborhood of any set within `e` of the readout region
lies in the domain of the selected sheet. -/
theorem readout_room (he : 0≤e) (hh : 0≤h) (outer : X ⊆ cthickening e (readoutBody F i h m))
    {a r ρ : ℝ} (hY : thickening ρ F.image ⊆ Y) (fit : 2*r+e+h≤ρ) (margin : a/2+2*r+e≤ m) :
    thickening (2*r) X ⊆ Y \ thickening (a/2) Γ := fun _ hx =>
  ⟨readout_buffer_subset_host F i he hh outer hY fit hx,
    disjoint_left.mp (readout_buffer_avoids_band F i he outer margin) hx⟩

/-- The region removed for the exterior argument does not meet B. -/
theorem exteriorHole_disjoint_B {a : ℝ} (ha : 0<a) (hm : m<a) :
    Disjoint (exteriorHole F i a m) (configuration F i a).B := by
  rw [disjoint_left]
  rintro x (hx|hx) hb
  · exact hx.2 hb.1
  · exact hb.2 (cthickening_subset_thickening' ha hm _ hx)

/-- It is contained in BCDE, so it does not meet the exterior either. -/
theorem exteriorHole_subset_support {a : ℝ} (ha : 0<a) (hm : m<a) :
    exteriorHole F i a m ⊆ (configuration F i a).support := by
  rw [support_eq_thickening F i ha]
  rintro x (hx|hx)
  · exact self_subset_thickening ha _ hx.1
  · exact thickening_subset_of_subset a (band_subset_image F i) (cthickening_subset_thickening' ha hm _ hx)

/-- The open neighborhood of the complementary region misses the open band
neighborhood of radius `t`, when `t+δ≤m`. -/
theorem exterior_buffer_avoids_band {δ t a : ℝ} (margin : t+δ≤ m) :
    Disjoint (thickening δ (exteriorHole F i a m)ᶜ) (thickening t Γ) := by
  rw [disjoint_left]
  intro x hx inBand
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  obtain ⟨g,hg,hxg⟩ := mem_thickening_iff.mp inBand
  apply hy
  refine Or.inr (mem_cthickening_of_dist_le y g m _ hg ?_)
  have tri := dist_triangle y x g
  rw [dist_comm y x] at tri
  linarith

end ExtendibilityPaper.SectionNine.StandardMerging
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.output_subset_readoutBody
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.readoutBody_subset
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.output_subset_cthickening_readoutBody
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.readout_room
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.exterior_buffer_avoids_band

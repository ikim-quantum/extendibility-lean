import ExtendibilityPaper.SectionNine.MergingInnerCapTame
import ExtendibilityPaper.Geometry.NormalNearestOrthogonality

/-!
# The inner cap disks of Theorem 9.16 at the physical scale

The trench parameter is `b = a/8`, so the half-thickness of the inner cap
disk is `w = b/2 = a/16`. For every mollification radius `ρ` with
`ρ * (1 + c_d) ≤ a/262144`, both inner disks `I_i` are literal smooth embedded
closed disks with

* boundary tame at the uniform radius `a/32768`;
* `cthickening (a/32) cap ⊆ I_i` and `thickening (a/8) I_i ⊆ cthickening (a/5) cap`,
  hence an `a/8` buffer inside every outer disk `F_i` of
  `exists_cap_disk_pair`;
* over every cap point at distance at least `7a/32` from the physical rim,
  `I_i` is exactly the normal slab `|height| ≤ a/16`: its upper and lower
  faces there are the parallel surfaces of the physical sphere.

The trimming condition is stated with the distance to the rim. The proof
converts it to the distance to the rest of the sphere by the first variation
of the distance at an interior nearest point.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-! ### Distance to the rim and distance to the rest of the sphere -/

private theorem le_infDist_image_compl_of_edge (ν : F.toImmersedRegion.UnitNormal) {s : ℝ}
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
    (hs : 0 < s) {C A Γ : Set (Boundary d)} (hC : IsClosed C) (hA : IsClosed A)
    (hCA : Cᶜ ⊆ A) (hedge : A ⊆ Cᶜ ∪ Γ) (hne : Cᶜ.Nonempty) {q : Boundary d} (hq : q ∈ C)
    {ℓ : ℝ} (hℓs : ℓ ≤ s) (hℓ : ℓ ≤ infDist (F.boundaryMap q) (F.boundaryMap '' Γ)) :
    ℓ ≤ infDist (F.boundaryMap q) (F.boundaryMap '' Cᶜ) := by
  by_contra hlt
  rw [not_le] at hlt
  have hAc : IsCompact (F.boundaryMap '' A) :=
    hA.isCompact.image F.boundaryMap.contMDiff.continuous
  have hAne : (F.boundaryMap '' A).Nonempty := (hne.mono hCA).image _
  obtain ⟨y, ⟨p, hp, rfl⟩, hpd⟩ := hAc.exists_infDist_eq_dist hAne (F.boundaryMap q)
  have hle : infDist (F.boundaryMap q) (F.boundaryMap '' A) ≤
      infDist (F.boundaryMap q) (F.boundaryMap '' Cᶜ) :=
    infDist_le_infDist_of_subset (image_mono hCA) (hne.image _)
  rcases hedge hp with hpC | hpΓ
  · have hlocal : IsLocalMin (fun y => dist (F.boundaryMap q) (F.toImmersedRegion.boundaryMap y)) p := by
      filter_upwards [hC.isOpen_compl.mem_nhds hpC] with y hy
      change dist (F.boundaryMap q) (F.boundaryMap p) ≤ dist (F.boundaryMap q) (F.boundaryMap y)
      rw [← hpd]
      exact infDist_le_dist_of_mem ⟨y, hCA hy, rfl⟩
    obtain ⟨t, hxt, htd⟩ := F.toImmersedRegion.normal_direction_of_isLocalMin_dist ν _ p hlocal
    have htd' : |t| = dist (F.boundaryMap q) (F.boundaryMap p) := htd
    have ht : |t| < s := by rw [htd', ← hpd]; linarith
    have he := tube (x₁ := (p, t)) (x₂ := (q, 0)) ⟨mem_univ _, abs_lt.mp ht⟩
      ⟨mem_univ _, neg_neg_of_pos hs, hs⟩ (by
        change F.boundaryMap p + t • ν.map p = F.boundaryMap q + (0:ℝ) • ν.map q
        rw [zero_smul, add_zero]
        exact hxt.symm)
    have hpq : p = q := congrArg Prod.fst he
    exact hpC (hpq ▸ hq)
  · have hup : infDist (F.boundaryMap q) (F.boundaryMap '' Γ) ≤
        dist (F.boundaryMap q) (F.boundaryMap p) := infDist_le_dist_of_mem ⟨p, hpΓ, rfl⟩
    linarith

/-- **Trimming by the rim.** A cap point at distance at least `ℓ ≤ s` from the physical
rim is at distance at least `ℓ` from the whole rest of the sphere. -/
theorem le_infDist_coCapImage_of_rim (u : Bool) (ν : F.toImmersedRegion.UnitNormal) {s : ℝ}
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
    (hs : 0 < s) {q : Boundary d} (hq : q ∈ cap i u) {ℓ : ℝ} (hℓs : ℓ ≤ s)
    (hℓ : ℓ ≤ infDist (F.boundaryMap q) (F.boundaryMap '' rim i u)) :
    ℓ ≤ infDist (F.boundaryMap q) (coCapImage F i u) := by
  cases u
  · have hC : IsClosed (cap i false) :=
      isClosed_le (continuous_boundary_coordinate i) (continuous_const (y := -(1:ℝ)/2))
    have hne : ((cap i false)ᶜ).Nonempty := by
      refine ⟨⟨EuclideanSpace.single i 1, by simp⟩, ?_⟩
      change ¬ ((EuclideanSpace.single i (1:ℝ) : Ambient d) i ≤ -(1:ℝ)/2)
      norm_num
    exact le_infDist_image_compl_of_edge F ν tube hs hC
      (A := {n : Boundary d | -(1:ℝ)/2 ≤ n.val i})
      (isClosed_le continuous_const (continuous_boundary_coordinate i))
      (fun n hn => le_of_lt (not_le.mp (show ¬ n.val i ≤ -(1:ℝ)/2 from hn)))
      (fun n hn => (lt_or_eq_of_le (show -(1:ℝ)/2 ≤ n.val i from hn)).elim
        (fun h => Or.inl (show ¬ n.val i ≤ -(1:ℝ)/2 from not_le.mpr h))
        (fun h => Or.inr (show n.val i = -1/2 from h.symm)))
      hne hq hℓs hℓ
  · have hC : IsClosed (cap i true) :=
      isClosed_le (continuous_const (y := (1:ℝ)/2)) (continuous_boundary_coordinate i)
    have hne : ((cap i true)ᶜ).Nonempty := by
      refine ⟨⟨-EuclideanSpace.single i 1, by simp⟩, ?_⟩
      change ¬ ((1:ℝ)/2 ≤ (-EuclideanSpace.single i (1:ℝ) : Ambient d) i)
      norm_num
    exact le_infDist_image_compl_of_edge F ν tube hs hC
      (A := {n : Boundary d | n.val i ≤ (1:ℝ)/2})
      (isClosed_le (continuous_boundary_coordinate i) continuous_const)
      (fun n hn => le_of_lt (not_le.mp (show ¬ (1:ℝ)/2 ≤ n.val i from hn)))
      (fun n hn => (lt_or_eq_of_le (show n.val i ≤ (1:ℝ)/2 from hn)).elim
        (fun h => Or.inl (show ¬ (1:ℝ)/2 ≤ n.val i from not_le.mpr h))
        (fun h => Or.inr (show n.val i = 1/2 from h)))
      hne hq hℓs hℓ

/-! ### One inner cap disk, at general half-thickness -/

/-- **The inner cap disk.** For a sphere tame at `s` with rim reach `s`, half-thickness
`0 < w ≤ s/8` and mollification radius `ρ` with `ρ (1 + c_d) ≤ w/16384`:
a literal smooth embedded closed disk, tame at `w/2048`, between the `w - ρ` and
`w + ρ` neighbourhoods of the cap, and exactly the normal slab of half-thickness `w`
over the cap trimmed by `7w/2` from the rim. -/
theorem exists_tame_innerCapDisk (u : Bool) {w ρ s : ℝ} (hw : 0 < w) (hρ : 0 < ρ)
    (ht : F.IsTameBoundary s) (hΓ : HasReach (F.boundaryMap '' rim i u) s) (hws : w ≤ s/8)
    (hρd : ρ * (1 + mollifierSecondDerivativeConstant d) ≤ w/16384) :
    ∃ D : SmoothDiskEmbedding d,
      D.image = innerCapBody F i u w ρ hw hρ ∧
      D.IsTameBoundary (w/2048) ∧
      frontier D.image = {z | innerCapFunction F i u w ρ hw hρ z = w} ∧
      cthickening (w - ρ) (capImage F i u) ⊆ D.image ∧
      D.image ⊆ cthickening (w + ρ) (capImage F i u) ∧
      ∀ (ν : F.toImmersedRegion.UnitNormal),
        InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s) →
        ∀ q ∈ cap i u, 7*w/2 ≤ infDist (F.boundaryMap q) (F.boundaryMap '' rim i u) →
        ∀ t : ℝ, |t| < s →
          ((WorkingCollar.normalTube F.toImmersedRegion ν (q, t) ∈ D.image ↔ |t| ≤ w) ∧
            (|t| = w → WorkingCollar.normalTube F.toImmersedRegion ν (q, t) ∈ frontier D.image)) := by
  have hc0 : (0:ℝ) ≤ mollifierSecondDerivativeConstant d := NNReal.coe_nonneg _
  have hρw : ρ ≤ w/16384 := by
    have := mul_nonneg hρ.le hc0
    linarith
  have hs : 0 < s := ht.1
  obtain ⟨D, hD, _, hb⟩ := exists_innerCapDisk F i u hw hρ ht hΓ hws hρw
  have hfront : frontier D.image = {z | innerCapFunction F i u w ρ hw hρ z = w} := by
    rw [← D.boundaryMap_range_eq_frontier]
    exact hb
  refine ⟨D, hD, innerCap_isTameBoundary F i u hw hρ ht hΓ hws hρd D hb, hfront, ?_, ?_, ?_⟩
  · rw [hD]
    exact cthickening_subset_innerCapBody F i u w ρ hw hρ (by linarith)
  · rw [hD]
    exact innerCapBody_subset_cthickening F i u w ρ hw hρ
  · intro ν tube q hq hrim t htS
    have hdeep := le_infDist_coCapImage_of_rim F i u ν tube hs hq (by linarith) hrim
    refine ⟨?_, fun htw => ?_⟩
    · rw [hD]
      exact normalTube_mem_innerCapBody_iff F i u hw hρ ν tube hρw hq hdeep htS
    · rw [hfront]
      exact innerCapFunction_face F i u hw hρ ν tube hρw hq hdeep (by linarith) htw

/-! ### Both inner cap disks at the physical scale `a` -/

/-- **Inner cap disks for Theorem 9.16.** With trench parameter `b = a/8`, both inner
disks are smooth embedded closed disks, tame at `a/32768`, with an `a/8` buffer
inside the closed `a/5`-neighbourhood of their caps, and exactly the slab
`|height| ≤ b/2 = a/16` over the caps trimmed by `7a/32` from their rims. -/
theorem exists_innerCapDisk_pair {s a ρ : ℝ} (ha : 0 < a) (has : a ≤ s/4)
    (ht : F.IsTameBoundary s) (hΓ : ∀ u, HasReach (F.boundaryMap '' rim i u) s) (hρ : 0 < ρ)
    (hρd : ρ * (1 + mollifierSecondDerivativeConstant d) ≤ a/262144) :
    ∃ I : Bool → SmoothDiskEmbedding d, ∀ u,
      (I u).image = innerCapBody F i u (a/16) ρ (div_pos ha (by norm_num)) hρ ∧
      (I u).IsTameBoundary (a/32768) ∧
      cthickening (a/32) (capImage F i u) ⊆ (I u).image ∧
      thickening (a/8) (I u).image ⊆ cthickening (a/5) (capImage F i u) ∧
      ∀ (ν : F.toImmersedRegion.UnitNormal),
        InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s) →
        ∀ q ∈ cap i u, 7*a/32 ≤ infDist (F.boundaryMap q) (F.boundaryMap '' rim i u) →
        ∀ t : ℝ, |t| < s →
          ((WorkingCollar.normalTube F.toImmersedRegion ν (q, t) ∈ (I u).image ↔ |t| ≤ a/16) ∧
            (|t| = a/16 →
              WorkingCollar.normalTube F.toImmersedRegion ν (q, t) ∈ frontier (I u).image)) := by
  have hw : 0 < a/16 := div_pos ha (by norm_num)
  have hc0 : (0:ℝ) ≤ mollifierSecondDerivativeConstant d := NNReal.coe_nonneg _
  have hρa : ρ ≤ a/262144 := by
    have := mul_nonneg hρ.le hc0
    linarith
  have hex := fun u => exists_tame_innerCapDisk F i u hw hρ ht (hΓ u) (by linarith : a/16 ≤ s/8)
    (by linarith : ρ * (1 + mollifierSecondDerivativeConstant d) ≤ a/16/16384)
  choose I hI using hex
  refine ⟨I, fun u => ?_⟩
  obtain ⟨hD, htame, _, hin, hout, hface⟩ := hI u
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · have he : a/16/2048 = a/32768 := by ring
    rw [← he]
    exact htame
  · exact (cthickening_mono (by linarith) _).trans hin
  · rw [hD]
    exact (thickening_innerCapBody_subset F i u (a/16) ρ hw hρ (a/8)).trans
      (cthickening_mono (by linarith) _)
  · intro ν tube q hq hrim t htS
    exact hface ν tube q hq (by linarith) t htS

/-- **The two annuli `A_i = F_i \\ I_i`.** The outer disks of `exists_cap_disk_pair`
together with the inner cap disks, each inner disk having an `a/8` buffer inside
its outer disk. -/
theorem exists_cap_annulus_disks {s a ρ : ℝ} (ha : 0 < a) (has : a ≤ s/4)
    (ht : F.IsTameBoundary s) (hΓ : ∀ u, HasReach (F.boundaryMap '' rim i u) s)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    (sites : Set (Ambient d)) (hcount : sites.Countable) (hρ : 0 < ρ)
    (hρd : ρ * (1 + mollifierSecondDerivativeConstant d) ≤ a/262144) :
    ∃ w₀ ∈ Ioo (a/4) (a/3), ∃ D I : Bool → SmoothDiskEmbedding d,
      (∀ u, (D u).image = {x | QuarterNeighborhood.definingFunction (capImage F i u) a ha x ≤ w₀} ∧
        (D u).IsTameBoundary (a/512) ∧
        Disjoint (frontier (D u).image) sites ∧ HasReach (frontier (D u).image) (a/512) ∧
        cthickening (a/5) (capImage F i u) ⊆ (D u).image ∧
        thickening (a/4) (D u).image ⊆ thickening a (capImage F i u)) ∧
      (∀ x ∈ thickening (a/4) (D false).image, ∀ y ∈ thickening (a/4) (D true).image,
        s/2 < dist x y) ∧
      ∀ u, (I u).image = innerCapBody F i u (a/16) ρ (div_pos ha (by norm_num)) hρ ∧
        (I u).IsTameBoundary (a/32768) ∧
        cthickening (a/32) (capImage F i u) ⊆ (I u).image ∧
        thickening (a/8) (I u).image ⊆ (D u).image ∧
        ∀ (ν : F.toImmersedRegion.UnitNormal),
          InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s) →
          ∀ q ∈ cap i u, 7*a/32 ≤ infDist (F.boundaryMap q) (F.boundaryMap '' rim i u) →
          ∀ t : ℝ, |t| < s →
            ((WorkingCollar.normalTube F.toImmersedRegion ν (q, t) ∈ (I u).image ↔ |t| ≤ a/16) ∧
              (|t| = a/16 →
                WorkingCollar.normalTube F.toImmersedRegion ν (q, t) ∈ frontier (I u).image)) := by
  obtain ⟨w₀, hw₀, D, hD, hDsep⟩ := exists_cap_disk_pair F i ha has ht hΓ hsep sites hcount
  obtain ⟨I, hI⟩ := exists_innerCapDisk_pair F i ha has ht hΓ hρ hρd
  refine ⟨w₀, hw₀, D, I, hD, hDsep, fun u => ?_⟩
  obtain ⟨hIm, htame, hin, hbuf, hface⟩ := hI u
  exact ⟨hIm, htame, hin, hbuf.trans (hD u).2.2.2.2.1, hface⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.le_infDist_coCapImage_of_rim,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_tame_innerCapDisk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_innerCapDisk_pair,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_cap_annulus_disks] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_tame_innerCapDisk
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_innerCapDisk_pair
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_cap_annulus_disks

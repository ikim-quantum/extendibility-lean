import ExtendibilityPaper.SectionNine.BridgeCapCollarGermExtension

/-! Correcting a chart across an attaching face.

Two charts of a source near a closed attaching disk are compared in flat
coordinates `ℝ × Ambient m`: the disk is the closed unit disk of the zero
hyperplane and the two charts agree on it as maps. Their transition `C` is
then a smooth map near the closed disk, rim included, which fixes the
hyperplane and has positive normal derivative. Nothing else relates the
two charts. In particular their collar germs along the disk are different
in general.

The collar germ extension gives one diffeomorphism `D` of the whole flat
space which is `C` near the closed disk, fixes the hyperplane pointwise and
is the identity off any prescribed neighborhood `N` of the disk. Here the
remaining properties of `D` needed for gluing are recorded. It preserves
each open half space. Hence it maps onto itself every set `S` on the
nonpositive side which contains the whole nonpositive part of `N`. Such a
set is the image of a piece which fills one side of the face, for instance
an annular piece along its inner sphere. Correcting the chart of that piece
by `D` therefore does not change its image. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m

/-- A diffeomorphism of the flat space which fixes the zero hyperplane
pointwise and is the identity far from it preserves both open half
spaces. -/
theorem fixed_plane_sides (D : P ≃ₘ[ℝ] P) (plane : ∀ x : E, D (0,x) = (0,x)) {R : ℝ}
    (far : ∀ p : P, R < |p.1| → D p = p) (p : P) :
    (0 < (D p).1 ↔ 0 < p.1) ∧ ((D p).1 < 0 ↔ p.1 < 0) := by
  have off (q : P) (hq : q.1 ≠ 0) : (D q).1 ≠ 0 := by
    intro zero
    have same : D q = D (0,(D q).2) := by rw [plane]; exact Prod.ext zero rfl
    exact hq (congrArg Prod.fst (D.injective same))
  have cF (x : E) : Continuous fun t : ℝ => (D (t,x)).1 :=
    (D.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have up (q : P) (hq : 0 < q.1) : 0 < (D q).1 := by
    by_contra! neg
    let T := max q.1 R + 1
    have ltT : q.1 < T := by dsimp [T]; linarith [le_max_left q.1 R]
    have fixed : D (T,q.2) = (T,q.2) := far _ (by
      change R < |T|
      have big : R < T := by dsimp [T]; linarith [le_max_right q.1 R]
      exact big.trans_le (le_abs_self T))
    obtain ⟨u,hu,hit⟩ := intermediate_value_Icc ltT.le (cF q.2).continuousOn
      (show (0:ℝ) ∈ Icc (D (q.1,q.2)).1 (D (T,q.2)).1 from
        ⟨neg,by rw [fixed]; exact (hq.trans ltT).le⟩)
    exact off (u,q.2) (by change u ≠ 0; linarith [hu.1]) hit
  have down (q : P) (hq : q.1 < 0) : (D q).1 < 0 := by
    by_contra! neg
    let T := min q.1 (-R) - 1
    have ltT : T < q.1 := by dsimp [T]; linarith [min_le_left q.1 (-R)]
    have fixed : D (T,q.2) = (T,q.2) := far _ (by
      change R < |T|
      have big : T < -R := by dsimp [T]; linarith [min_le_right q.1 (-R)]
      have neg' : R < -T := by linarith
      exact neg'.trans_le (neg_le_abs T))
    obtain ⟨u,hu,hit⟩ := intermediate_value_Icc ltT.le (cF q.2).continuousOn
      (show (0:ℝ) ∈ Icc (D (T,q.2)).1 (D (q.1,q.2)).1 from
        ⟨by rw [fixed]; exact (ltT.trans hq).le,neg⟩)
    exact off (u,q.2) (by change u ≠ 0; linarith [hu.2]) hit
  have zero (q : P) (hq : q.1 = 0) : (D q).1 = 0 := by
    have eq : q = (0,q.2) := Prod.ext hq rfl
    rw [eq,plane]
  constructor
  · refine ⟨fun pos => ?_,up p⟩
    rcases lt_trichotomy p.1 0 with neg | flat | pos'
    · linarith [down p neg]
    · linarith [zero p flat]
    · exact pos'
  · refine ⟨fun neg => ?_,down p⟩
    rcases lt_trichotomy p.1 0 with neg' | flat | pos
    · exact neg'
    · linarith [zero p flat]
    · linarith [up p pos]

/-- The correction of a chart across a closed attaching face. The
transition `C` is smooth near the closed unit disk of the zero hyperplane,
fixes the hyperplane there and has positive normal derivative on the closed
disk. The correction `D` is a diffeomorphism of the whole flat space which
agrees with `C` near the closed disk, rim included. It fixes the hyperplane
pointwise, is the identity off the prescribed neighborhood `N`, preserves
both open half spaces and maps `N` to itself. Every set on the nonpositive
side which contains the nonpositive part of `N` is mapped onto itself. -/
theorem exists_face_correction {U N : Set P} (hU : IsOpen U) (hN : IsOpen N)
    (hFU : ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U)
    (hFN : ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ N)
    {C : P → P} (hC : ContDiffOn ℝ ∞ C U)
    (hfix : ∀ x : E, ((0:ℝ),x) ∈ U → C (0,x) = (0,x))
    (hpos : ∀ x ∈ closedBall (0:E) 1, 0 < (fderiv ℝ C (0,x) (1,0)).1) :
    ∃ D : P ≃ₘ[ℝ] P,
      (∃ W : Set P, IsOpen W ∧ ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ W ∧ W ⊆ U ∩ N ∧
        EqOn D C W) ∧
      (∀ x : E, D (0,x) = (0,x)) ∧ (∀ p ∉ N, D p = p) ∧
      (∀ p, (0 < (D p).1 ↔ 0 < p.1) ∧ ((D p).1 < 0 ↔ p.1 < 0)) ∧
      (∀ p ∈ N, D p ∈ N) ∧
      ∀ S : Set P, (∀ p ∈ S, p.1 ≤ 0) → (∀ p ∈ N, p.1 ≤ 0 → p ∈ S) → D '' S = S := by
  let N' : Set P := N ∩ {p | |p.1| < 1}
  have hN' : IsOpen N' := hN.inter (isOpen_lt continuous_fst.abs continuous_const)
  have hFN' : ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ N' := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have t0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    exact ⟨hFN ⟨rfl,hx⟩,by change |(0:ℝ)| < 1; rw [abs_zero]; exact one_pos⟩
  obtain ⟨D,⟨W,hW,hFW,hWsub,eq⟩,plane,out'⟩ :=
    CapHandle.extend_collar_germ_supported hU hN' hFU hFN' hC hfix hpos
  have out (p : P) (hp : p ∉ N) : D p = p := out' p fun h => hp h.1
  have far (p : P) (hp : 1 < |p.1|) : D p = p :=
    out' p fun h => absurd (show |p.1| < 1 from h.2) (not_lt.mpr hp.le)
  have sides := fixed_plane_sides D plane far
  have mapsN (p : P) (hp : p ∈ N) : D p ∈ N := by
    by_contra h
    have fixed := out (D p) h
    exact h (by rw [D.injective fixed]; exact hp)
  have nonpos (p : P) (hp : p.1 ≤ 0) : (D p).1 ≤ 0 := by
    by_contra! pos
    linarith [(sides p).1.mp pos]
  refine ⟨D,⟨W,hW,hFW,fun p hp => ⟨(hWsub hp).1,(hWsub hp).2.1⟩,eq⟩,plane,out,sides,mapsN,
    fun S below full => ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    by_cases inN : p ∈ N
    · exact full _ (mapsN p inN) (nonpos p (below p hp))
    · rw [out p inN]
      exact hp
  · intro q hq
    by_cases inN : q ∈ N
    · refine ⟨D.symm q,full _ ?_ ?_,D.apply_symm_apply q⟩
      · by_contra h
        have fixed := out (D.symm q) h
        rw [D.apply_symm_apply] at fixed
        have back : D.symm q = q := fixed.symm
        exact h (by rw [back]; exact inN)
      · by_contra! pos
        have := (sides (D.symm q)).1.mpr pos
        rw [D.apply_symm_apply] at this
        linarith [below q hq]
    · exact ⟨q,hq,out q inN⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.fixed_plane_sides,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.exists_face_correction] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.exists_face_correction

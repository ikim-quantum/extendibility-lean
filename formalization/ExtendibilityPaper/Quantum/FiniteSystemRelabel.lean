import ExtendibilityPaper.Quantum.FiniteSystemGates

/-!
# Relabeling finite tensor systems commutes with restriction

A bijection of the finite host sites and equivalences of their spin bases induce
an equivalence of tensor bases. When selected regions correspond under the site
bijection, this relabeling commutes with the actual partial trace, including in
the presence of an arbitrary spectator system.
-/

noncomputable section
open scoped BigOperators
open Matrix

namespace ExtendibilityPaper.FiniteSystem

variable {Ω Ω' : Type*} [DecidableEq Ω] [DecidableEq Ω']
variable {H : Ω → Type*} {H' : Ω' → Type*}
variable {s a : Finset Ω} {t b : Finset Ω'}

/-- Relabel sites and their dependent spin coordinates. -/
def relabelBasis (e : s ≃ t) (h : ∀ i : s, H i ≃ H' (e i)) :
    Basis H s ≃ Basis H' t := Equiv.piCongr e h

/-- Restrict a host-site bijection to corresponding selected regions. -/
def subsetSiteEquiv (e : s ≃ t) (ha : a ⊆ s) (hb : b ⊆ t)
    (hmem : ∀ i : s, i.val ∈ a ↔ (e i).val ∈ b) : a ≃ b where
  toFun i := ⟨(e ⟨i.val, ha i.property⟩).val,
    (hmem ⟨i.val, ha i.property⟩).mp i.property⟩
  invFun j := ⟨(e.symm ⟨j.val, hb j.property⟩).val, by
    apply (hmem _).mpr
    simpa only [e.apply_symm_apply] using j.property⟩
  left_inv i := by
    apply Subtype.ext
    exact congrArg (fun k : s => k.val) (e.symm_apply_apply ⟨i.val, ha i.property⟩)
  right_inv j := by
    apply Subtype.ext
    exact congrArg (fun k : t => k.val) (e.apply_symm_apply ⟨j.val, hb j.property⟩)

/-- The induced relabeling of the selected tensor coordinates. -/
def subsetBasisEquiv (e : s ≃ t) (h : ∀ i : s, H i ≃ H' (e i))
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hmem : ∀ i : s, i.val ∈ a ↔ (e i).val ∈ b) : Basis H a ≃ Basis H' b :=
  relabelBasis (subsetSiteEquiv e ha hb hmem) (fun i => h ⟨i.val, ha i.property⟩)

/-- The discarded regions also correspond under the host bijection. -/
theorem discard_mem_iff (e : s ≃ t)
    (hmem : ∀ i : s, i.val ∈ a ↔ (e i).val ∈ b) (i : s) :
    i.val ∈ s \ a ↔ (e i).val ∈ t \ b := by
  simp only [Finset.mem_sdiff, i.property, (e i).property, true_and]
  exact not_congr (hmem i)

/-- Relabel the coordinates that will be traced out. -/
def discardBasisEquiv (e : s ≃ t) (h : ∀ i : s, H i ≃ H' (e i))
    (hmem : ∀ i : s, i.val ∈ a ↔ (e i).val ∈ b) :
    Basis H (s \ a) ≃ Basis H' (t \ b) :=
  subsetBasisEquiv e h Finset.sdiff_subset Finset.sdiff_subset (discard_mem_iff e hmem)

/-- The induced tensor relabeling respects assembly of retained and discarded
coordinates; this is proved from the site bijection. -/
theorem relabelBasis_symm_paste (e : s ≃ t) (h : ∀ i : s, H i ≃ H' (e i))
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hmem : ∀ i : s, i.val ∈ a ↔ (e i).val ∈ b)
    (x : Basis H' b) (z : Basis H' (t \ b)) :
    (relabelBasis e h).symm (paste hb x z) =
      paste ha ((subsetBasisEquiv e h ha hb hmem).symm x)
        ((discardBasisEquiv e h hmem).symm z) := by
  funext i
  by_cases hi : i.val ∈ a
  · have hj := (hmem i).mp hi
    simp [relabelBasis, subsetBasisEquiv, subsetSiteEquiv, paste, hi, hj]
  · have hj : (e i).val ∉ b := fun hj => hi ((hmem i).mpr hj)
    simp [relabelBasis, subsetBasisEquiv, subsetSiteEquiv, discardBasisEquiv,
      paste, hi, hj]

variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable [∀ i, Fintype (H' i)] [∀ i, DecidableEq (H' i)]

/-- Actual partial trace is natural under a compatible relabeling of sites and
spin bases. The discarded-coordinate sum is transported bijectively. -/
theorem restriction_relabel (e : s ≃ t) (h : ∀ i : s, H i ≃ H' (e i))
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hmem : ∀ i : s, i.val ∈ a ↔ (e i).val ∈ b)
    (X : Operator (Basis H s)) :
    (restriction hb).toLinearMap ((QChannel.reindex (relabelBasis e h)).toLinearMap X) =
      (QChannel.reindex (subsetBasisEquiv e h ha hb hmem)).toLinearMap
        ((restriction ha).toLinearMap X) := by
  ext x y
  change (∑ z : Basis H' (t \ b),
    X ((relabelBasis e h).symm (paste hb x z))
      ((relabelBasis e h).symm (paste hb y z))) =
    ∑ z : Basis H (s \ a),
      X (paste ha ((subsetBasisEquiv e h ha hb hmem).symm x) z)
        (paste ha ((subsetBasisEquiv e h ha hb hmem).symm y) z)
  calc
    _ = ∑ z : Basis H' (t \ b),
        X (paste ha ((subsetBasisEquiv e h ha hb hmem).symm x)
            ((discardBasisEquiv e h hmem).symm z))
          (paste ha ((subsetBasisEquiv e h ha hb hmem).symm y)
            ((discardBasisEquiv e h hmem).symm z)) := by
      apply Finset.sum_congr rfl
      intro z _
      exact congrArg₂ X (relabelBasis_symm_paste e h ha hb hmem x z)
        (relabelBasis_symm_paste e h ha hb hmem y z)
    _ = _ := Equiv.sum_comp (discardBasisEquiv e h hmem).symm
      (fun z => X (paste ha ((subsetBasisEquiv e h ha hb hmem).symm x) z)
        (paste ha ((subsetBasisEquiv e h ha hb hmem).symm y) z))

/-- The same identity as an equality of density matrices. -/
theorem restrictState_relabel (e : s ≃ t) (h : ∀ i : s, H i ≃ H' (e i))
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hmem : ∀ i : s, i.val ∈ a ↔ (e i).val ∈ b)
    (ρ : QState (Basis H s)) :
    restrictState hb ((QChannel.reindex (relabelBasis e h)).mapState ρ) =
      (QChannel.reindex (subsetBasisEquiv e h ha hb hmem)).mapState
        (restrictState ha ρ) := by
  apply QState.ext
  exact restriction_relabel e h ha hb hmem ρ.val

/-- Naturality holds on all joint operators with an arbitrary finite spectator. -/
theorem ancilla_restriction_relabel (e : s ≃ t) (h : ∀ i : s, H i ≃ H' (e i))
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hmem : ∀ i : s, i.val ∈ a ↔ (e i).val ∈ b)
    (D : Type*) [Fintype D] [DecidableEq D]
    (X : Operator (D × Basis H s)) :
    ((restriction hb).ancilla D).toLinearMap
      (((QChannel.reindex (relabelBasis e h)).ancilla D).toLinearMap X) =
      ((QChannel.reindex (subsetBasisEquiv e h ha hb hmem)).ancilla D).toLinearMap
        (((restriction ha).ancilla D).toLinearMap X) := by
  ext ⟨d,x⟩ ⟨d',y⟩
  exact congrFun (congrFun (restriction_relabel e h ha hb hmem
    (bipartiteBlock X d d')) x) y

/-- In particular all correlations with an external system are preserved. -/
theorem ancilla_restrictState_relabel (e : s ≃ t) (h : ∀ i : s, H i ≃ H' (e i))
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hmem : ∀ i : s, i.val ∈ a ↔ (e i).val ∈ b)
    (D : Type*) [Fintype D] [DecidableEq D]
    (ρ : QState (D × Basis H s)) :
    ((restriction hb).ancilla D).mapState
      (((QChannel.reindex (relabelBasis e h)).ancilla D).mapState ρ) =
      ((QChannel.reindex (subsetBasisEquiv e h ha hb hmem)).ancilla D).mapState
        (((restriction ha).ancilla D).mapState ρ) := by
  apply QState.ext
  exact ancilla_restriction_relabel e h ha hb hmem D ρ.val

/-- An injective site map gives a bijection onto each finite image. -/
def imageSiteEquiv (f : Ω → Ω') (hf : Function.Injective f) (s : Finset Ω) :
    s ≃ s.image f :=
  Equiv.ofBijective
    (fun i => (⟨f i.val, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩ : s.image f))
    ⟨fun i j hij => Subtype.ext (hf (congrArg Subtype.val hij)), by
      intro j
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp j.property
      exact ⟨⟨i, hi⟩, Subtype.ext hij⟩⟩

omit [DecidableEq Ω] in
@[simp] theorem imageSiteEquiv_apply_val (f : Ω → Ω') (hf : Function.Injective f)
    (s : Finset Ω) (i : s) : (imageSiteEquiv f hf s i).val = f i.val := rfl

/-- Relabeling a finite image needs no spin-basis casts when the source spins
are literally pulled back along the site map. -/
def imageBasisEquiv (H' : Ω' → Type*) (f : Ω → Ω') (hf : Function.Injective f)
    (s : Finset Ω) : Basis (fun i => H' (f i)) s ≃ Basis H' (s.image f) :=
  relabelBasis (imageSiteEquiv f hf s) (fun _ => Equiv.refl _)

omit [DecidableEq Ω] in
theorem image_mem_iff (f : Ω → Ω') (hf : Function.Injective f) (s a : Finset Ω)
    (i : s) : i.val ∈ a ↔ (imageSiteEquiv f hf s i).val ∈ a.image f := by
  constructor
  · intro hi
    exact Finset.mem_image.mpr ⟨i.val, hi, rfl⟩
  · intro hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
    exact hf hji ▸ hj

omit [DecidableEq Ω] [∀ i, Fintype (H' i)] [∀ i, DecidableEq (H' i)] in
/-- The subset equivalence induced from an injective host map is its image
equivalence on that subset. -/
theorem subsetBasisEquiv_image (f : Ω → Ω') (hf : Function.Injective f)
    (ha : a ⊆ s) :
    subsetBasisEquiv (imageSiteEquiv f hf s) (fun i => Equiv.refl (H' (f i.val)))
      ha (Finset.image_subset_image ha) (image_mem_iff f hf s a) =
      imageBasisEquiv H' f hf a := by
  have hinv :
      (subsetBasisEquiv (imageSiteEquiv f hf s) (fun i => Equiv.refl (H' (f i.val)))
        ha (Finset.image_subset_image ha) (image_mem_iff f hf s a)).symm =
      (imageBasisEquiv H' f hf a).symm := by
    ext x i
    rfl
  exact congrArg Equiv.symm hinv

/-- Naturality for an injective site map and its finite images. -/
theorem restriction_image_relabel (f : Ω → Ω') (hf : Function.Injective f)
    (ha : a ⊆ s) (X : Operator (Basis (fun i => H' (f i)) s)) :
    (restriction (Finset.image_subset_image ha)).toLinearMap
        ((QChannel.reindex (imageBasisEquiv H' f hf s)).toLinearMap X) =
      (QChannel.reindex (imageBasisEquiv H' f hf a)).toLinearMap
        ((restriction ha).toLinearMap X) := by
  have hh := restriction_relabel (imageSiteEquiv f hf s)
    (fun i => Equiv.refl (H' (f i.val))) ha (Finset.image_subset_image ha)
      (image_mem_iff f hf s a) X
  rw [subsetBasisEquiv_image] at hh
  exact hh

/-- State-level naturality for finite images. -/
theorem restrictState_image_relabel (f : Ω → Ω') (hf : Function.Injective f)
    (ha : a ⊆ s) (ρ : QState (Basis (fun i => H' (f i)) s)) :
    restrictState (H := H') (Finset.image_subset_image ha)
        ((QChannel.reindex (imageBasisEquiv H' f hf s)).mapState ρ) =
      (QChannel.reindex (imageBasisEquiv H' f hf a)).mapState
        (restrictState (H := fun i => H' (f i)) ha ρ) := by
  apply QState.ext
  exact restriction_image_relabel f hf ha ρ.val

/-- The finite-image identity preserves every external spectator correlation. -/
theorem ancilla_restriction_image_relabel (f : Ω → Ω') (hf : Function.Injective f)
    (ha : a ⊆ s) (D : Type*) [Fintype D] [DecidableEq D]
    (X : Operator (D × Basis (fun i => H' (f i)) s)) :
    ((restriction (H := H') (Finset.image_subset_image ha)).ancilla D).toLinearMap
        (((QChannel.reindex (imageBasisEquiv H' f hf s)).ancilla D).toLinearMap X) =
      ((QChannel.reindex (imageBasisEquiv H' f hf a)).ancilla D).toLinearMap
        (((restriction (H := fun i => H' (f i)) ha).ancilla D).toLinearMap X) := by
  ext ⟨d,x⟩ ⟨d',y⟩
  exact congrFun (congrFun (restriction_image_relabel f hf ha
    (bipartiteBlock X d d')) x) y

theorem ancilla_restrictState_image_relabel (f : Ω → Ω') (hf : Function.Injective f)
    (ha : a ⊆ s) (D : Type*) [Fintype D] [DecidableEq D]
    (ρ : QState (D × Basis (fun i => H' (f i)) s)) :
    ((restriction (H := H') (Finset.image_subset_image ha)).ancilla D).mapState
        (((QChannel.reindex (imageBasisEquiv H' f hf s)).ancilla D).mapState ρ) =
      ((QChannel.reindex (imageBasisEquiv H' f hf a)).ancilla D).mapState
        (((restriction (H := fun i => H' (f i)) ha).ancilla D).mapState ρ) := by
  apply QState.ext
  exact ancilla_restriction_image_relabel f hf ha D ρ.val

end ExtendibilityPaper.FiniteSystem

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.FiniteSystem.relabelBasis_symm_paste,
      ``ExtendibilityPaper.FiniteSystem.restriction_relabel,
      ``ExtendibilityPaper.FiniteSystem.restrictState_relabel,
      ``ExtendibilityPaper.FiniteSystem.ancilla_restriction_relabel,
      ``ExtendibilityPaper.FiniteSystem.ancilla_restrictState_relabel,
      ``ExtendibilityPaper.FiniteSystem.imageSiteEquiv,
      ``ExtendibilityPaper.FiniteSystem.subsetBasisEquiv_image,
      ``ExtendibilityPaper.FiniteSystem.restriction_image_relabel,
      ``ExtendibilityPaper.FiniteSystem.restrictState_image_relabel,
      ``ExtendibilityPaper.FiniteSystem.ancilla_restriction_image_relabel,
      ``ExtendibilityPaper.FiniteSystem.ancilla_restrictState_image_relabel] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

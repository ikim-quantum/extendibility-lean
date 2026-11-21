import ExtendibilityPaper.SectionNine.ReversePhysicalWing

/-! A permutation of product basis labels which gives the same shared
physical partial trace on every operator is a separate relabeling of
the shared factor and the exclusive wing. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Matrix MarkovTensor FiniteSystem ImmersedConstraints
variable {S C X Y : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem separate_coordinates_of_shared_trace [Nonempty S]
    (shared : S≃C) (full : S×X≃C×Y)
    (h : ∀ M : Operator (S×X), partialTraceRight ((QChannel.reindex full).toLinearMap M)=
      (QChannel.reindex shared).toLinearMap (partialTraceRight M)) :
    ∃ wing : X≃Y, full=shared.prodCongr wing := by
  have pair (s t : S) (x : X) :
      ∃ y, full (s,x)=(shared s,y) ∧ full (t,x)=(shared t,y) := by
    let op : Operator (S×X) := fun i j => if i=(s,x) ∧ j=(t,x) then 1 else 0
    have e := congrFun (congrFun (h op) (shared s)) (shared t)
    have rhs : ((QChannel.reindex shared).toLinearMap (partialTraceRight op)) (shared s) (shared t)=1 := by
      change (∑ k : X, op (shared.symm (shared s),k) (shared.symm (shared t),k))=1
      simp [op]
    have hs : (∑ k : Y, op (full.symm (shared s,k)) (full.symm (shared t,k)))=1 := e.trans rhs
    by_contra absent
    have each (k : Y) : op (full.symm (shared s,k)) (full.symm (shared t,k))=0 := by
      change (if _ then (1:ℂ) else 0)=0
      refine if_neg ?_
      intro hk
      apply absent
      exact ⟨k,((full.symm_apply_eq).mp hk.1).symm,((full.symm_apply_eq).mp hk.2).symm⟩
    simp only [each,Finset.sum_const_zero,zero_ne_one] at hs
  let s₀ : S := Classical.choice inferInstance
  let f (x : X) := (full (s₀,x)).2
  have formula (s : S) (x : X) : full (s,x)=(shared s,f x) := by
    obtain ⟨y,hs,h₀⟩ := pair s s₀ x
    simpa only [f,h₀] using hs
  have inj : Function.Injective f := by
    intro x y hxy
    have eq : full (s₀,x)=full (s₀,y) := by rw [formula,formula,hxy]
    exact congrArg Prod.snd (full.injective eq)
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨⟨s,x⟩,h⟩ := full.surjective (shared s₀,y)
    rw [formula] at h
    exact ⟨x,congrArg Prod.snd h⟩
  refine ⟨Equiv.ofBijective f ⟨inj,surj⟩,?_⟩
  ext ⟨s,x⟩
  · exact congrArg Prod.fst (formula s x)
  · exact congrArg Prod.snd (formula s x)

theorem nonempty_shared_of_state (ρ : QState (S×X)) : Nonempty S := by
  by_contra h
  let : IsEmpty S := not_nonempty_iff.mp h
  have ht := ρ.trace_one
  simp [Matrix.trace] at ht

variable {A B U T : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]

/-- A cap on an exclusive seam computes a wing channel whenever its output
coordinate identification preserves the common physical partial trace. -/
theorem exists_wing_of_shared_restriction [Nonempty S] (shared : S≃C)
    (split : X≃A×U) (untouched : T≃S×U) (physical : B×T≃C×Y) (cap : QChannel A B)
    (h : let full := (seamCoordinates (Equiv.refl (B×U)) untouched).trans physical
      ∀ M : Operator (S×B×U), partialTraceRight ((QChannel.reindex full).toLinearMap M)=
        (QChannel.reindex shared).toLinearMap (partialTraceRight M)) :
    ∃ (wing : B×U≃Y), ∀ (ρ : QState (S×X)),
      relabel physical ((amplifyLeft cap).mapState (relabel (seamCoordinates split untouched) ρ)) =
        relabel (Equiv.prodCongr shared wing)
          (((wingChannel split (Equiv.refl (B×U)) cap).ancilla S).mapState ρ) := by
  obtain ⟨wing,hw⟩ := separate_coordinates_of_shared_trace shared _ h
  refine ⟨wing,fun ρ => ?_⟩
  rw [←wingChannel_preserves_common split (Equiv.refl (B×U)) untouched cap ρ]
  let σ := (((wingChannel split (Equiv.refl (B×U)) cap).ancilla S).mapState ρ)
  have group : relabel physical (relabel (seamCoordinates (Equiv.refl (B×U)) untouched) σ) =
      relabel ((seamCoordinates (Equiv.refl (B×U)) untouched).trans physical) σ := QState.ext rfl
  exact group.trans (congrArg (fun e : S×(B×U)≃C×Y => relabel e σ) hw)

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.nonempty_shared_of_state,
   ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_wing_of_shared_restriction] do
  for ax in ← Lean.collectAxioms decl do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
     throwError "Unexpected axiom {ax}"

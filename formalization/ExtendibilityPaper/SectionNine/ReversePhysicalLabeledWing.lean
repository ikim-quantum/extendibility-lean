import ExtendibilityPaper.SectionNine.ReversePhysicalCutAssembly
import ExtendibilityPaper.SectionNine.ReversePhysicalOutputBlocks

/-! A passive set carried spin by spin preserves the common physical
register on all operators, including coherences with the exclusive wing. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 1024
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints Set

private theorem trace_of_separate_map {S C X Y : Type*} [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (shared : S≃C) (full : S×X≃C×Y) (s₀ : S)
    (first : ∀s x,(full (s,x)).1=shared s)
    (other : ∀s x,(full (s,x)).2=(full (s₀,x)).2) (M : Operator (S×X)) :
    partialTraceRight ((QChannel.reindex full).toLinearMap M)=(QChannel.reindex shared).toLinearMap (partialTraceRight M) := by
  let f := fun x => (full (s₀,x)).2
  have eq (s : S) (x : X) : full (s,x)=(shared s,f x) := Prod.ext (first ..) (other ..)
  have inj : Function.Injective f := by
    intro x y h
    exact congrArg Prod.snd (full.injective ((eq s₀ x).trans ((congrArg (Prod.mk (shared s₀)) h).trans (eq s₀ y).symm)))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨⟨s,x⟩,h⟩ := full.surjective (shared s₀,y)
    exact ⟨x,congrArg Prod.snd ((eq s x).symm.trans h)⟩
  let w : X≃Y := Equiv.ofBijective f ⟨inj,sur⟩
  have all : full=shared.prodCongr w := Equiv.ext (fun ⟨s,x⟩ => eq s x)
  rw [all]
  ext c d
  change (∑ y : Y,M (shared.symm c,w.symm y) (shared.symm d,w.symm y))=∑ x : X,M (shared.symm c,x) (shared.symm d,x)
  exact w.symm.sum_comp (fun x => M (shared.symm c,x) (shared.symm d,x))

variable {Ω Λ : Type*} [DecidableEq Ω] [DecidableEq Λ] (G : Λ→Type*)
  [∀i,Fintype (G i)] [∀i,DecidableEq (G i)] (π : Ω→Λ)
  (P : Type*) [Fintype P] [DecidableEq P]
  {W S U : Finset Ω} {V T J : Finset Λ}
local notation "old" => (fun i : Ω => G (π i))

/-- Recombine the cap replacement and its passive spins, then split off the
physical spins shared by the two arms. -/
def physicalWingCoordinates (hT : T⊆V) (hJ : J⊆V) (pass : Basis old W≃Basis G T) :
    (P×Basis G (V \ T))×Basis old W≃Basis G J×P×Basis G (V \ J) :=
  ((Equiv.prodCongr (Equiv.refl _) pass).trans (passive_last G P hT).symm).trans (sharedOutputCoordinates G P hJ)

theorem preserves_trace_of_site_labels (hT : T⊆V) (hJ : J⊆V) (hW : W=S∪U) (sep : Disjoint S U)
    (sImg : S.image π=J) (tImg : W.image π=T)
    (shared : Basis old S≃Basis G J)
    (hs : ∀i : S, ∃ h : π i.val∈J, ∀b, shared b ⟨π i.val,h⟩=b i)
    (pass : Basis old W≃Basis G T)
    (hp : ∀i : W, ∃ h : π i.val∈T, ∀b, pass b ⟨π i.val,h⟩=b i)
    (s₀ : Basis old S) :
    preservesSharedTrace shared (castSplit hW sep) (physicalWingCoordinates G π P hT hJ pass) := by
  let full := (seamCoordinates (Equiv.refl _) (castSplit (H:=old) hW sep)).trans (physicalWingCoordinates G π P hT hJ pass)
  let merged := fun (s : Basis old S) (x : (P×Basis G (V \ T))×Basis old U) =>
    (castSplit (H:=old) hW sep).symm (s,x.2)
  have form (s : Basis old S) (x : (P×Basis G (V \ T))×Basis old U) :
      full (s,x) = (sharedOutputCoordinates G P hJ) (x.1.1,paste hT (pass (merged s x)) x.1.2) := rfl
  have sW : S⊆W := hW ▸ Finset.subset_union_left
  apply trace_of_separate_map shared full s₀
  · intro s x
    rw [form]
    funext k
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (show k.val∈S.image π by rw [sImg]; exact k.property)
    obtain ⟨hh,ea⟩ := hs ⟨i,hi⟩
    obtain ⟨hT',eb⟩ := hp ⟨i,sW hi⟩
    obtain rfl : k=⟨π i,hh⟩ := Subtype.ext he.symm
    change paste hT (pass (merged s x)) x.1.2 ⟨π i,hJ hh⟩=shared s ⟨π i,hh⟩
    rw [ea]
    simp [paste,hT',eb,merged,castSplit,basisCast,unionSplit,Equiv.symm,Equiv.trans,hi]
  · intro s x
    rw [form,form]
    refine Prod.ext ?_ ?_
    · rfl
    funext k
    change paste hT (pass (merged s x)) x.1.2 ⟨k.val,(Finset.mem_sdiff.mp k.property).1⟩=
      paste hT (pass (merged s₀ x)) x.1.2 ⟨k.val,(Finset.mem_sdiff.mp k.property).1⟩
    by_cases h : k.val∈T
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (show k.val∈W.image π by rw [tImg]; exact h)
      have hn : i∉S := fun his => (Finset.mem_sdiff.mp k.property).2 (by rw [←he,←sImg]; exact Finset.mem_image_of_mem _ his)
      obtain ⟨hT',eb⟩ := hp ⟨i,hi⟩
      have hk : π i∈V \ J := he.symm ▸ k.property
      obtain rfl : k=⟨π i,hk⟩ := Subtype.ext he.symm
      simp [paste,hT',eb,merged,castSplit,basisCast,unionSplit,Equiv.symm,Equiv.trans,hn]
    · simp only [paste,dite_eq_right h]

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.preserves_trace_of_site_labels do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"

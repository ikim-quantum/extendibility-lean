import ExtendibilityPaper.SectionNine.BridgeDiskTubeCoordinateFace

/-! A cap-and-glue criterion for a handle between two end pieces.

The source is covered by three closed pieces: the tube `T` and the two
ends `A false`, `A true`. The tube has one chart `b` on a neighborhood of
the whole closed tube, with values in `ℝ × Ambient m`. Each end has its own
chart `a i` on a neighborhood of the closed end. The charts are unrelated
except at the two attaching faces `A i ∩ T`.

At the face of end `i` both charts are read through a diffeomorphism `η i`
of the model, the flat coordinates of that port. There the face is in the
closed unit disk of the zero hyperplane, the end is on the negative side
and the rest of the tube on the positive side. The transition between the
two charts is a smooth map `C i` near the closed disk which fixes the
hyperplane and has positive normal derivative. So the two charts agree on
the face as maps, and no agreement of their collar germs is assumed.

The end fills its side of the face: in the flat coordinates its image
contains the nonpositive part of a neighborhood `N i` of the closed disk.
This is the case for an annular piece attached along a disk in the middle
of its inner sphere. The tube side is not restricted near the rim.

Then the source has one injective immersion `j` into the model which is
`b` on the whole closed tube and whose image is exactly the union of the
three given images. On an end it is the end chart, corrected only over
`N i`. The correction is the collar germ extension of the transition, and
it is absorbed by the end because the end fills its side.

The first theorem is the gluing of charts whose germs already agree at the
faces, with values in any normed space. It is used with the corrected end
charts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube
open ExtendibilityPaper.Geometry
variable {m : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A diffeomorphism of the model after a regular map is regular. -/
theorem regular_diffeo_comp (G : X ≃ₘ[ℝ] X) {g : M → X} {x : M}
    (sg : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,X) ∞ g x)
    (rg : Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,X) g x)) :
    Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,X) (fun y => G (g y)) x) := by
  have sGg : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,X) ∞ (fun y => G (g y)) x :=
    G.contMDiff.contMDiffAt.comp x sg
  have undo : (G.symm ∘ fun y => G (g y)) = g := funext fun y => G.symm_apply_apply (g y)
  have eq := mfderiv_comp x (G.symm.contMDiff.mdifferentiableAt (by simp))
    (sGg.mdifferentiableAt (by simp))
  rw [undo] at eq
  intro u v same
  apply rg
  rw [eq]
  exact congrArg (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) G.symm (G (g x))) same

/-- Gluing a tube chart and two end charts whose germs agree at the two
attaching faces. The pieces are closed and cover the source, the two ends
are disjoint, and each chart is smooth and regular at the points of its own
closed piece. An end point with the chart value of a tube point is a tube
point, and the two end images are disjoint. -/
theorem glue_matched_charts {T : Set M} {A : Bool → Set M} (closedT : IsClosed T)
    (closedA : ∀ i, IsClosed (A i)) (cover : ∀ x, x ∈ T ∨ ∃ i, x ∈ A i)
    (apart : Disjoint (A false) (A true)) {b : M → X} {a : Bool → M → X}
    (sb : ∀ x ∈ T, ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,X) ∞ b x)
    (sa : ∀ i, ∀ x ∈ A i, ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,X) ∞ (a i) x)
    (rb : ∀ x ∈ T, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,X) b x))
    (ra : ∀ i, ∀ x ∈ A i, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,X) (a i) x))
    (matched : ∀ i, ∀ x ∈ A i ∩ T, ∀ᶠ y in 𝓝 x, a i y = b y)
    (ib : InjOn b T) (ia : ∀ i, InjOn (a i) (A i))
    (sepT : ∀ i, ∀ x ∈ A i, ∀ y ∈ T, a i x = b y → x ∈ T)
    (sepA : ∀ x ∈ A false, ∀ y ∈ A true, a false x ≠ a true y) :
    ∃ j : M → X, ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,X) ∞ j ∧ Injective j ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,X) j x)) ∧
      (∀ x ∈ T, j x = b x) ∧ (∀ i, ∀ x ∈ A i, j x = a i x) ∧
      range j = a false '' A false ∪ b '' T ∪ a true '' A true := by
  classical
  let j : M → X := fun x => if x ∈ T then b x else if x ∈ A false then a false x else a true x
  have onT (x : M) (hx : x ∈ T) : j x = b x := by
    simp only [j,hx,↓reduceIte]
  have offT (i : Bool) (x : M) (hx : x ∈ A i) (out : x ∉ T) : j x = a i x := by
    cases i
    · simp only [j,out,hx,↓reduceIte]
    · have nf : x ∉ A false := fun h => disjoint_left.mp apart h hx
      simp only [j,out,nf,↓reduceIte]
  have onA (i : Bool) (x : M) (hx : x ∈ A i) : j x = a i x := by
    by_cases inT : x ∈ T
    · rw [onT x inT]
      exact ((matched i x ⟨hx,inT⟩).self_of_nhds).symm
    · exact offT i x hx inT
  have other (i : Bool) (x : M) (hx : x ∈ A i) : x ∉ A (!i) := by
    intro h
    cases i
    · exact disjoint_left.mp apart hx h
    · exact disjoint_left.mp apart h hx
  -- Near a tube point the glued map is the tube chart.
  have nearT (x : M) (hx : x ∈ T) : j =ᶠ[𝓝 x] b := by
    have each (i : Bool) : ∀ᶠ y in 𝓝 x, y ∈ A i → a i y = b y := by
      by_cases hi : x ∈ A i
      · exact (matched i x ⟨hi,hx⟩).mono fun y h _ => h
      · exact ((closedA i).isOpen_compl.eventually_mem hi).mono fun y h hy => (h hy).elim
    filter_upwards [each false,each true] with y h0 h1
    by_cases inT : y ∈ T
    · exact onT y inT
    · obtain ⟨i,hi⟩ := (cover y).resolve_left inT
      rw [offT i y hi inT]
      cases i
      · exact h0 hi
      · exact h1 hi
  -- Near an end point off the tube the glued map is the end chart.
  have nearA (i : Bool) (x : M) (hx : x ∈ A i) (out : x ∉ T) : j =ᶠ[𝓝 x] a i := by
    filter_upwards [closedT.isOpen_compl.eventually_mem out,
      (closedA (!i)).isOpen_compl.eventually_mem (other i x hx)] with y hT hA
    obtain ⟨k,hk⟩ := (cover y).resolve_left hT
    have same : k = i := by
      cases i <;> cases k
      · rfl
      · exact (hA hk).elim
      · exact (hA hk).elim
      · rfl
    subst same
    exact offT k y hk hT
  have piece (x : M) : (x ∈ T ∧ j =ᶠ[𝓝 x] b) ∨ ∃ i, x ∈ A i ∧ x ∉ T ∧ j =ᶠ[𝓝 x] a i := by
    by_cases inT : x ∈ T
    · exact Or.inl ⟨inT,nearT x inT⟩
    · obtain ⟨i,hi⟩ := (cover x).resolve_left inT
      exact Or.inr ⟨i,hi,inT,nearA i x hi inT⟩
  refine ⟨j,?_,?_,?_,onT,onA,?_⟩
  · intro x
    rcases piece x with ⟨hx,eq⟩ | ⟨i,hx,_,eq⟩
    · exact (sb x hx).congr_of_eventuallyEq eq
    · exact (sa i x hx).congr_of_eventuallyEq eq
  · intro x y same
    rcases cover x with hx | ⟨i,hx⟩ <;> rcases cover y with hy | ⟨k,hy⟩
    · rw [onT x hx,onT y hy] at same
      exact ib hx hy same
    · rw [onT x hx,onA k y hy] at same
      have inT := sepT k y hy x hx same.symm
      rw [←onA k y hy,onT y inT] at same
      exact ib hx inT same
    · rw [onA i x hx,onT y hy] at same
      have inT := sepT i x hx y hy same
      rw [←onA i x hx,onT x inT] at same
      exact ib inT hy same
    · rw [onA i x hx,onA k y hy] at same
      cases i <;> cases k
      · exact ia false hx hy same
      · exact (sepA x hx y hy same).elim
      · exact (sepA y hy x hx same.symm).elim
      · exact ia true hx hy same
  · intro x
    rcases piece x with ⟨hx,eq⟩ | ⟨i,hx,_,eq⟩
    · rw [eq.mfderiv_eq]
      exact rb x hx
    · rw [eq.mfderiv_eq]
      exact ra i x hx
  · apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      rcases cover x with hx | ⟨i,hx⟩
      · exact Or.inl (Or.inr ⟨x,hx,(onT x hx).symm⟩)
      · cases i
        · exact Or.inl (Or.inl ⟨x,hx,(onA false x hx).symm⟩)
        · exact Or.inr ⟨x,hx,(onA true x hx).symm⟩
    · rintro p ((⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) | ⟨x,hx,rfl⟩)
      · exact ⟨x,onA false x hx⟩
      · exact ⟨x,onT x hx⟩
      · exact ⟨x,onA true x hx⟩

/-- The cap-and-glue criterion. The tube chart `b` and the end charts `a i`
agree on the two attaching faces only as maps: in the flat coordinates
`η i` of port `i` their transition `C i` fixes the hyperplane and has
positive normal derivative on the closed unit disk. Each end fills the
nonpositive side of a neighborhood `N i` of the disk. Then one injective
immersion of the source is the tube chart on the closed tube, is the end
chart on each end off `N i`, and has the union of the three chart images as
its image. -/
theorem glue_face_matched_handle {T : Set M} {A : Bool → Set M} (closedT : IsClosed T)
    (closedA : ∀ i, IsClosed (A i)) (cover : ∀ x, x ∈ T ∨ ∃ i, x ∈ A i)
    (apart : Disjoint (A false) (A true)) {b : M → P} {a : Bool → M → P}
    (sb : ∀ x ∈ T, ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,P) ∞ b x)
    (sa : ∀ i, ∀ x ∈ A i, ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,P) ∞ (a i) x)
    (rb : ∀ x ∈ T, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,P) b x))
    (ra : ∀ i, ∀ x ∈ A i, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,P) (a i) x))
    (ib : InjOn b T) (ia : ∀ i, InjOn (a i) (A i))
    (η : Bool → P ≃ₘ[ℝ] P)
    (endSide : ∀ i, ∀ x ∈ A i, x ∉ T → (η i (a i x)).1 < 0)
    (tubeSide : ∀ i, ∀ x ∈ T, x ∉ A i → 0 < (η i (b x)).1)
    (cut : ∀ i, ∀ x ∈ A i ∩ T, η i (a i x) ∈ ({0} : Set ℝ) ×ˢ closedBall (0:E) 1)
    {U : Bool → Set P} (hU : ∀ i, IsOpen (U i))
    (hFU : ∀ i, ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U i)
    {C : Bool → P → P} (hC : ∀ i, ContDiffOn ℝ ∞ (C i) (U i))
    (hfix : ∀ i, ∀ x : E, ((0:ℝ),x) ∈ U i → C i (0,x) = (0,x))
    (hpos : ∀ i, ∀ x ∈ closedBall (0:E) 1, 0 < (fderiv ℝ (C i) (0,x) (1,0)).1)
    (transition : ∀ i, ∀ x ∈ A i ∩ T, ∀ᶠ y in 𝓝 x, η i (b y) = C i (η i (a i y)))
    {N : Bool → Set P} (hN : ∀ i, IsOpen (N i))
    (hFN : ∀ i, ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ N i)
    (full : ∀ i, ∀ p ∈ N i, p.1 ≤ 0 → p ∈ (fun x => η i (a i x)) '' A i)
    (sepA : Disjoint (a false '' A false) (a true '' A true)) :
    ∃ j : M → P, ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,P) ∞ j ∧ Injective j ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,P) j x)) ∧
      (∀ x ∈ T, j x = b x) ∧
      (∀ i, ∀ x ∈ A i, η i (a i x) ∉ N i → j x = a i x) ∧
      range j = a false '' A false ∪ b '' T ∪ a true '' A true := by
  have below (i : Bool) (x : M) (hx : x ∈ A i) : (η i (a i x)).1 ≤ 0 := by
    by_cases inT : x ∈ T
    · have h := (cut i x ⟨hx,inT⟩).1
      rw [mem_singleton_iff] at h
      exact h.le
    · exact (endSide i x hx inT).le
  choose D near plane out sides _ invariant using fun i =>
    exists_face_correction (hU i) (hN i) (hFU i) (hFN i) (hC i) (hfix i) (hpos i)
  choose W hW hFW hWsub eqC using near
  let a' (i : Bool) : M → P := fun x => (η i).symm (D i (η i (a i x)))
  let G (i : Bool) : P ≃ₘ[ℝ] P := ((η i).trans (D i)).trans (η i).symm
  have a'G (i : Bool) (x : M) : a' i x = G i (a i x) := rfl
  -- The corrected end chart has the image of the given end chart.
  have image (i : Bool) : a' i '' A i = a i '' A i := by
    have inv := invariant i ((fun x => η i (a i x)) '' A i)
      (by rintro _ ⟨x,hx,rfl⟩; exact below i x hx) (full i)
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      have mem : D i (η i (a i x)) ∈ (fun x => η i (a i x)) '' A i := by
        rw [←inv]
        exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
      obtain ⟨y,hy,eq⟩ := mem
      refine ⟨y,hy,?_⟩
      change a i y = (η i).symm (D i (η i (a i x)))
      rw [←eq]
      exact ((η i).symm_apply_apply (a i y)).symm
    · rintro _ ⟨y,hy,rfl⟩
      have mem : η i (a i y) ∈ D i '' ((fun x => η i (a i x)) '' A i) := by
        rw [inv]
        exact ⟨y,hy,rfl⟩
      obtain ⟨_,⟨x,hx,rfl⟩,eq⟩ := mem
      refine ⟨x,hx,?_⟩
      change (η i).symm (D i (η i (a i x))) = a i y
      rw [eq]
      exact (η i).symm_apply_apply (a i y)
  -- At a face point the tube chart is in the hyperplane of its port.
  have faceLevel (i : Bool) (x : M) (hx : x ∈ A i ∩ T) : (η i (b x)).1 = 0 := by
    have eq := (transition i x hx).self_of_nhds
    have inF := cut i x hx
    have level : (η i (a i x)).1 = 0 := mem_singleton_iff.mp inF.1
    have flat : η i (a i x) = (0,(η i (a i x)).2) := Prod.ext level rfl
    rw [eq,flat,hfix i _ (hFU i (flat ▸ inF))]
  have sa' (i : Bool) (x : M) (hx : x ∈ A i) : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,P) ∞ (a' i) x :=
    (G i).contMDiff.contMDiffAt.comp x (sa i x hx)
  have ra' (i : Bool) (x : M) (hx : x ∈ A i) :
      Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,P) (a' i) x) :=
    regular_diffeo_comp (G i) (sa i x hx) (ra i x hx)
  have matched (i : Bool) (x : M) (hx : x ∈ A i ∩ T) : ∀ᶠ y in 𝓝 x, a' i y = b y := by
    have cont : ContinuousAt (fun y => η i (a i y)) x :=
      (η i).continuous.continuousAt.comp (sa i x hx.1).continuousAt
    have inW : ∀ᶠ y in 𝓝 x, η i (a i y) ∈ W i :=
      cont.preimage_mem_nhds ((hW i).mem_nhds (hFW i (cut i x hx)))
    filter_upwards [inW,transition i x hx] with y hy eq
    change (η i).symm (D i (η i (a i y))) = b y
    rw [eqC i hy,←eq]
    exact (η i).symm_apply_apply (b y)
  have ia' (i : Bool) : InjOn (a' i) (A i) := fun x hx y hy eq =>
    ia i hx hy ((G i).injective eq)
  have sepT (i : Bool) (x : M) (hx : x ∈ A i) (y : M) (hy : y ∈ T) (eq : a' i x = b y) :
      x ∈ T := by
    by_contra out
    have neg : (D i (η i (a i x))).1 < 0 := (sides i _).2.mpr (endSide i x hx out)
    have same : η i (b y) = D i (η i (a i x)) := by
      rw [←eq]
      exact (η i).apply_symm_apply _
    rw [←same] at neg
    by_cases inA : y ∈ A i
    · linarith [faceLevel i y ⟨inA,hy⟩]
    · linarith [tubeSide i y hy inA]
  have sepA' (x : M) (hx : x ∈ A false) (y : M) (hy : y ∈ A true) :
      a' false x ≠ a' true y := by
    intro eq
    have h0 : a' false x ∈ a false '' A false := image false ▸ mem_image_of_mem _ hx
    have h1 : a' true y ∈ a true '' A true := image true ▸ mem_image_of_mem _ hy
    exact disjoint_left.mp sepA h0 (eq ▸ h1)
  obtain ⟨j,sj,inj,reg,onT,onA,rng⟩ := glue_matched_charts closedT closedA cover apart sb sa'
    rb ra' matched ib ia' sepT sepA'
  refine ⟨j,sj,inj,reg,onT,fun i x hx off => ?_,?_⟩
  · rw [onA i x hx]
    change (η i).symm (D i (η i (a i x))) = a i x
    rw [out i _ off]
    exact (η i).symm_apply_apply (a i x)
  · rw [rng,image false,image true]

end ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.regular_diffeo_comp,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.glue_matched_charts,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.glue_face_matched_handle] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.DiskTube.glue_face_matched_handle

import ExtendibilityPaper.SectionNine.Merging
import ExtendibilityPaper.SectionNine.MergingLocalChannel
import ExtendibilityPaper.SectionNine.MergingPhysicalReadoutMarginal

/-!
# The two physical readouts of the merging channel

`merges_of_glued_singletons` reduces Theorem 9.16 to two singleton fibers and
four readout equations. Here the readouts are the concrete ones of the physical
decomposition, and the four equations are proved.

The registers are the old sites of `B`, `C`, `D`, `E` and the occurrences `W` of
the attached bridge, with site map `p`. The bridge may cover sites of `D` and
`E`, and covers the part `B'` of `B` under the tube a second time. After the
attachment the register is `W` together with the retained old sites `L₀`.

* The merging channel keeps the sheet `V ⊆ W` over `(B \ K) ∪ C` and the old
  sites `K ⊆ B`. All other occurrences and old sites are traced out.
* The ball readout keeps a sheet `VX ⊇ V` and old sites `LX ⊇ K`. It reads the
  physical region `X = p(VX) ∪ LX`, which contains `B ∪ C`.
* The annulus readout keeps a sheet `VZ` containing the part of `V` over `B`
  and old sites `LZ ⊇ K`. It reads `Z = p(VZ) ∪ LZ`, which contains `B`.

The only inputs are inclusions, disjointness and injectivity of `p` on each
sheet, together with membership of the two glued readouts and of the two
reference marginals in the singleton fibers. Nothing is assumed about how the
readouts compose.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionNine.StandardMerging
open MarkovTensor FiniteSystem Matrix LocalPurifiabilityEntropy

variable {Ω : Type*} [DecidableEq Ω] (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable {Ω' : Type*} [DecidableEq Ω'] (p : Ω' → Ω)

/-! ### Labels of an injective sheet -/

/-- The site map identifies the basis of an injective sheet of occurrences with
the basis of its physical image. -/
def occLabels {V : Finset Ω'} {T : Finset Ω} (h : Set.InjOn p (V : Set Ω'))
    (he : V.image p = T) : Basis (fun j => H (p j)) V ≃ Basis H T := by
  let label (j : V) : T := ⟨p j, he ▸ Finset.mem_image.mpr ⟨j,j.property,rfl⟩⟩
  have hi : Function.Injective label :=
    fun x y hxy => Subtype.ext (h x.property y.property (congrArg Subtype.val hxy))
  have ho : Function.Surjective label := by
    intro x
    have hx : x.val ∈ V.image p := (congrArg (fun U : Finset Ω => x.val ∈ U) he).mpr x.property
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hx
    exact ⟨⟨y,hy⟩,Subtype.ext hyx⟩
  exact Equiv.piCongr (Equiv.ofBijective label ⟨hi,ho⟩) (fun _ => Equiv.refl _)

omit [DecidableEq Ω'] [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
theorem occLabels_apply {V : Finset Ω'} {T : Finset Ω} (h : Set.InjOn p (V : Set Ω'))
    (he : V.image p = T) (b : Basis (fun j => H (p j)) V) {j : Ω'} (hj : j ∈ V)
    (hT : p j ∈ T) : occLabels H p h he b ⟨p j,hT⟩ = b ⟨j,hj⟩ :=
  Equiv.piCongr_apply_apply _ _ b ⟨j,hj⟩

variable {B C D E K : Finset Ω}

omit [DecidableEq Ω'] [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
/-- The labels used by the merging channel read each selected occurrence at
its own physical site. -/
theorem sheetLabels_apply {V : Finset Ω'} (h : Set.InjOn p (V : Set Ω'))
    (he : V.image p = (B \ K) ∪ C) (b : Basis (fun j => H (p j)) V) {j : Ω'} (hj : j ∈ V)
    (hT : p j ∈ (B \ K) ∪ C) : sheetLabels H p h he b ⟨p j,hT⟩ = b ⟨j,hj⟩ :=
  Equiv.piCongr_apply_apply _ _ b ⟨j,hj⟩

/-! ### Readouts of the attached register -/

variable {W : Finset Ω'} {L₀ : Finset Ω}

/-- The basis label read on `T ∪ L` from a sheet `V` over `T` and old sites
`L`. -/
def occMap {V : Finset Ω'} {L T : Finset Ω} (hV : V ⊆ W) (hL : L ⊆ L₀)
    (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = T) (hd : Disjoint T L)
    (x : Basis (fun j => H (p j)) W × Basis H L₀) : Basis H (T ∪ L) :=
  (unionSplit hd).symm (occLabels H p inj img (fun j => x.1 ⟨j.1,hV j.2⟩),
    fun i => x.2 ⟨i.1,hL i.2⟩)

omit [DecidableEq Ω'] [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
theorem occMap_sheet {V : Finset Ω'} {L T : Finset Ω} (hV : V ⊆ W) (hL : L ⊆ L₀)
    (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = T) (hd : Disjoint T L)
    (x : Basis (fun j => H (p j)) W × Basis H L₀) {j : Ω'} (hj : j ∈ V) (hu : p j ∈ T ∪ L) :
    occMap H p hV hL inj img hd x ⟨p j,hu⟩ = x.1 ⟨j,hV hj⟩ := by
  have hT : p j ∈ T := img ▸ Finset.mem_image_of_mem p hj
  rw [occMap,unionSplit_symm_left hd _ _ hT hu,occLabels_apply H p inj img _ hj hT]

omit [DecidableEq Ω'] [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
theorem occMap_old {V : Finset Ω'} {L T : Finset Ω} (hV : V ⊆ W) (hL : L ⊆ L₀)
    (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = T) (hd : Disjoint T L)
    (x : Basis (fun j => H (p j)) W × Basis H L₀) {i : Ω} (hi : i ∈ L) (hu : i ∈ T ∪ L) :
    occMap H p hV hL inj img hd x ⟨i,hu⟩ = x.2 ⟨i,hL hi⟩ := by
  rw [occMap,unionSplit_symm_right' hd _ _ hi hu]

/-- Read the physical region `T ∪ L` from the attached register: keep the
sheet `V` over `T` and the old sites `L`, trace out every other occurrence
and every other old site, and label by physical sites. -/
def occReadout {V : Finset Ω'} {L T : Finset Ω} (hV : V ⊆ W) (hL : L ⊆ L₀)
    (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = T) (hd : Disjoint T L) :
    QChannel (Basis (fun j => H (p j)) W × Basis H L₀) (Basis H (T ∪ L)) :=
  (QChannel.reindex (unionSplit hd).symm).comp
    ((amplifyLeft ((QChannel.reindex (occLabels H p inj img)).comp
        (restriction (H := fun j => H (p j)) hV))).comp
      ((restriction (H := H) hL).ancilla (Basis (fun j => H (p j)) W)))

theorem isMarginal_occReadout {V : Finset Ω'} {L T : Finset Ω} (hV : V ⊆ W) (hL : L ⊆ L₀)
    (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = T) (hd : Disjoint T L) :
    IsMarginal (occReadout H p hV hL inj img hd).toLinearMap (occMap H p hV hL inj img hd)
      (fun x x' => (∀ i : L₀, i.1 ∉ L → x.2 i = x'.2 i) ∧ (∀ j : W, j.1 ∉ V → x.1 j = x'.1 j)) := by
  have h1 := isMarginal_restriction (H := fun j => H (p j)) hV
  have h2 := isMarginal_comp (isMarginal_reindex (occLabels H p inj img)) h1
  have h3 := isMarginal_amplifyLeft (D := Basis H L) h2
  have h4 := isMarginal_ancilla (D := Basis (fun j => H (p j)) W)
    (isMarginal_restriction (H := H) hL)
  have h5 := isMarginal_comp h3 h4
  have h6 := isMarginal_comp (isMarginal_reindex (unionSplit (H := H) hd).symm) h5
  exact h6.congr (fun _ => rfl)
    (fun _ _ => ⟨fun h => ⟨h.1.1,h.1.2.1⟩, fun h => ⟨⟨h.1,h.2,trivial⟩,trivial⟩⟩)

/-! ### The final partial trace of the merging channel -/

omit [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
theorem mergedCoordinates_old (hK : K ⊆ B) (hBC : Disjoint B C)
    (a : Basis H ((B \ K) ∪ C)) (k : Basis H K) {i : Ω} (hi : i ∈ B) (hk : i ∈ K) :
    (mergedCoordinates H hK hBC (a,k)).1 ⟨i,hi⟩ = k ⟨i,hk⟩ := by
  have hc : i ∉ C := fun h => Finset.disjoint_left.mp hBC hi h
  simp [mergedCoordinates,ImmersedConstraints.castSplit,ImmersedConstraints.basisCast,unionSplit,hk,hc]

omit [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
theorem mergedCoordinates_new (hK : K ⊆ B) (hBC : Disjoint B C)
    (a : Basis H ((B \ K) ∪ C)) (k : Basis H K) {i : Ω} (hi : i ∈ B) (hk : i ∉ K) :
    (mergedCoordinates H hK hBC (a,k)).1 ⟨i,hi⟩ =
      a ⟨i,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hk⟩)⟩ := by
  simp [mergedCoordinates,ImmersedConstraints.castSplit,ImmersedConstraints.basisCast,unionSplit,hk]

omit [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
theorem mergedCoordinates_core (hK : K ⊆ B) (hBC : Disjoint B C)
    (a : Basis H ((B \ K) ∪ C)) (k : Basis H K) {i : Ω} (hi : i ∈ C) :
    (mergedCoordinates H hK hBC (a,k)).2 ⟨i,hi⟩ = a ⟨i,Finset.mem_union_right _ hi⟩ := by
  simp [mergedCoordinates,ImmersedConstraints.castSplit,ImmersedConstraints.basisCast,unionSplit]

/-- The final partial trace of the merging operation on the attached
register: discard the old sites outside `K`, every occurrence outside the
selected sheet, and order the result as `B`, `C`. -/
def eraseChannel (hK : K ⊆ B) (hBC : Disjoint B C) (hKL : K ⊆ L₀) {V : Finset Ω'} (hV : V ⊆ W)
    (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = (B \ K) ∪ C) :
    QChannel (Basis (fun j => H (p j)) W × Basis H L₀) (Basis H B × Basis H C) :=
  (retainedBridgeReadout H (fun j => H (p j)) hV (sheetLabels H p inj img) hK hBC).comp
    ((restriction (H := H) hKL).ancilla (Basis (fun j => H (p j)) W))

/-- The label read by the final partial trace. -/
def eraseMap (hK : K ⊆ B) (hBC : Disjoint B C) (hKL : K ⊆ L₀) {V : Finset Ω'} (hV : V ⊆ W)
    (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = (B \ K) ∪ C)
    (x : Basis (fun j => H (p j)) W × Basis H L₀) : Basis H B × Basis H C :=
  mergedCoordinates H hK hBC (sheetLabels H p inj img (fun j => x.1 ⟨j.1,hV j.2⟩),
    fun i => x.2 ⟨i.1,hKL i.2⟩)

theorem isMarginal_eraseChannel (hK : K ⊆ B) (hBC : Disjoint B C) (hKL : K ⊆ L₀)
    {V : Finset Ω'} (hV : V ⊆ W) (inj : Set.InjOn p (V : Set Ω'))
    (img : V.image p = (B \ K) ∪ C) :
    IsMarginal (eraseChannel H p hK hBC hKL hV inj img).toLinearMap
      (eraseMap H p hK hBC hKL hV inj img)
      (fun x x' => (∀ i : L₀, i.1 ∉ K → x.2 i = x'.2 i) ∧ (∀ j : W, j.1 ∉ V → x.1 j = x'.1 j)) := by
  have h1 := isMarginal_restriction (H := fun j => H (p j)) hV
  have h2 := isMarginal_comp (isMarginal_reindex (sheetLabels H p inj img)) h1
  have h3 := isMarginal_amplifyLeft (D := Basis H K) h2
  have h4 := isMarginal_comp (isMarginal_reindex (mergedCoordinates H hK hBC)) h3
  have h5 := isMarginal_ancilla (D := Basis (fun j => H (p j)) W)
    (isMarginal_restriction (H := H) hKL)
  have h6 := isMarginal_comp h4 h5
  exact h6.congr (fun _ => rfl)
    (fun _ _ => ⟨fun h => ⟨h.1,h.2.1.1⟩, fun h => ⟨h.1,⟨h.2,trivial⟩,trivial⟩⟩)

omit [DecidableEq Ω'] [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
/-- On an old site of `K` the final trace reads the old copy. -/
theorem eraseMap_old (hK : K ⊆ B) (hBC : Disjoint B C) (hKL : K ⊆ L₀) {V : Finset Ω'}
    (hV : V ⊆ W) (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = (B \ K) ∪ C)
    (x : Basis (fun j => H (p j)) W × Basis H L₀) {i : Ω} (hk : i ∈ K) :
    (eraseMap H p hK hBC hKL hV inj img x).1 ⟨i,hK hk⟩ = x.2 ⟨i,hKL hk⟩ := by
  rw [eraseMap,mergedCoordinates_old H hK hBC _ _ (hK hk) hk]

omit [DecidableEq Ω'] [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
/-- On a site of `B` outside `K` the final trace reads the selected
occurrence. -/
theorem eraseMap_new (hK : K ⊆ B) (hBC : Disjoint B C) (hKL : K ⊆ L₀) {V : Finset Ω'}
    (hV : V ⊆ W) (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = (B \ K) ∪ C)
    (x : Basis (fun j => H (p j)) W × Basis H L₀) {j : Ω'} (hj : j ∈ V) (hb : p j ∈ B)
    (hk : p j ∉ K) : (eraseMap H p hK hBC hKL hV inj img x).1 ⟨p j,hb⟩ = x.1 ⟨j,hV hj⟩ := by
  rw [eraseMap,mergedCoordinates_new H hK hBC _ _ hb hk,sheetLabels_apply H p inj img _ hj]

omit [DecidableEq Ω'] [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
/-- On a site of `C` the final trace reads the selected occurrence. -/
theorem eraseMap_core (hK : K ⊆ B) (hBC : Disjoint B C) (hKL : K ⊆ L₀) {V : Finset Ω'}
    (hV : V ⊆ W) (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = (B \ K) ∪ C)
    (x : Basis (fun j => H (p j)) W × Basis H L₀) {j : Ω'} (hj : j ∈ V) (hc : p j ∈ C) :
    (eraseMap H p hK hBC hKL hV inj img x).2 ⟨p j,hc⟩ = x.1 ⟨j,hV hj⟩ := by
  rw [eraseMap,mergedCoordinates_core H hK hBC _ _ hc,sheetLabels_apply H p inj img _ hj]

/-! ### The ball readout factors the final trace -/

/-- First readout equation. Restricting the ball readout to `B ∪ C` is the
final partial trace of the merging channel. The sheet of the ball contains the
selected sheet and its old sites contain `K`; the remaining occurrences of the
ball lie over sites outside `B ∪ C`. -/
theorem eraseChannel_eq_ball (hK : K ⊆ B) (hBC : Disjoint B C) (hKL : K ⊆ L₀)
    {V : Finset Ω'} (hV : V ⊆ W) (injV : Set.InjOn p (V : Set Ω'))
    (imgV : V.image p = (B \ K) ∪ C)
    {VX : Finset Ω'} {LX : Finset Ω} (hVX : V ⊆ VX) (hXW : VX ⊆ W)
    (injX : Set.InjOn p (VX : Set Ω')) (hKX : K ⊆ LX) (hLX : LX ⊆ L₀)
    (hdX : Disjoint (VX.image p) LX) (hBCX : B ∪ C ⊆ VX.image p ∪ LX) :
    eraseChannel H p hK hBC hKL hV injV imgV =
      ((QChannel.reindex (unionSplit hBC)).comp (restriction (H := H) hBCX)).comp
        (occReadout H p hXW hLX injX rfl hdX) := by
  have sheet {j : Ω'} (hj : j ∈ V) : p j ∈ (B \ K) ∪ C := imgV ▸ Finset.mem_image_of_mem p hj
  have lift {i : Ω} (hi : i ∈ (B \ K) ∪ C) : ∃ j ∈ V, p j = i :=
    Finset.mem_image.mp (imgV ▸ hi)
  have offX {i : Ω} (hi : i ∈ LX) : i ∉ VX.image p := fun h => Finset.disjoint_left.mp hdX h hi
  apply QChannel.ext
  apply (isMarginal_eraseChannel H p hK hBC hKL hV injV imgV).eq_of
    (isMarginal_comp (isMarginal_comp (isMarginal_reindex (unionSplit hBC))
      (isMarginal_restriction hBCX)) (isMarginal_occReadout H p hXW hLX injX rfl hdX))
  · intro x
    apply Prod.ext
    · funext ⟨i,hi⟩
      change _ = occMap H p hXW hLX injX rfl hdX x ⟨i,_⟩
      by_cases hk : i ∈ K
      · rw [eraseMap_old H p hK hBC hKL hV injV imgV x hk,occMap_old H p hXW hLX injX rfl hdX x (hKX hk)]
      · obtain ⟨j,hj,rfl⟩ := lift (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hk⟩))
        rw [eraseMap_new H p hK hBC hKL hV injV imgV x hj hi hk,
          occMap_sheet H p hXW hLX injX rfl hdX x (hVX hj)]
    · funext ⟨i,hi⟩
      change _ = occMap H p hXW hLX injX rfl hdX x ⟨i,_⟩
      obtain ⟨j,hj,rfl⟩ := lift (Finset.mem_union_right _ hi)
      rw [eraseMap_core H p hK hBC hKL hV injV imgV x hj hi,
        occMap_sheet H p hXW hLX injX rfl hdX x (hVX hj)]
  · intro x x'
    constructor
    · rintro ⟨old,occ⟩
      refine ⟨⟨fun i hi => old i fun hk => hi (hKX hk),fun j hj => occ j fun hv => hj (hVX hv)⟩,
        ?_,trivial⟩
      rintro ⟨i,hi⟩ out
      rcases Finset.mem_union.mp hi with sheetX | oldX
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp sheetX
        rw [occMap_sheet H p hXW hLX injX rfl hdX x hj,occMap_sheet H p hXW hLX injX rfl hdX x' hj]
        refine occ ⟨j,hXW hj⟩ fun hv => out ?_
        rcases Finset.mem_union.mp (sheet hv) with b | c
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp b).1
        · exact Finset.mem_union_right _ c
      · rw [occMap_old H p hXW hLX injX rfl hdX x oldX,occMap_old H p hXW hLX injX rfl hdX x' oldX]
        exact old ⟨i,hLX oldX⟩ fun hk => out (Finset.mem_union_left _ (hK hk))
    · rintro ⟨⟨old,occ⟩,image,-⟩
      constructor
      · rintro ⟨i,hi⟩ hk
        by_cases oldX : i ∈ LX
        · have out : i ∉ B ∪ C := by
            intro h
            have : i ∈ (B \ K) ∪ C := by
              rcases Finset.mem_union.mp h with b | c
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨b,hk⟩)
              · exact Finset.mem_union_right _ c
            obtain ⟨j,hj,rfl⟩ := lift this
            exact offX oldX (Finset.mem_image_of_mem p (hVX hj))
          have h := image ⟨i,Finset.mem_union_right _ oldX⟩ out
          rwa [occMap_old H p hXW hLX injX rfl hdX x oldX,
            occMap_old H p hXW hLX injX rfl hdX x' oldX] at h
        · exact old ⟨i,hi⟩ oldX
      · rintro ⟨j,hj⟩ hv
        by_cases sheetX : j ∈ VX
        · have out : p j ∉ B ∪ C := by
            intro h
            have notK : p j ∉ K := fun hk =>
              offX (hKX hk) (Finset.mem_image_of_mem p sheetX)
            have : p j ∈ (B \ K) ∪ C := by
              rcases Finset.mem_union.mp h with b | c
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨b,notK⟩)
              · exact Finset.mem_union_right _ c
            obtain ⟨j',hj',eq⟩ := lift this
            exact hv (injX (hVX hj') sheetX eq ▸ hj')
          have h := image ⟨p j,Finset.mem_union_left _ (Finset.mem_image_of_mem p sheetX)⟩ out
          rwa [occMap_sheet H p hXW hLX injX rfl hdX x sheetX,
            occMap_sheet H p hXW hLX injX rfl hdX x' sheetX] at h
        · exact occ ⟨j,hj⟩ sheetX

/-! ### The annulus readout factors the final trace followed by the trace of `C` -/

/-- Second readout equation. Restricting the annulus readout to `B` is the
final partial trace of the merging channel followed by the trace of `C`. The
sheet of the annulus contains the part of the selected sheet over `B`; its
other occurrences, for instance tube copies of sites of `C`, `D`, `E`, lie
over sites outside `B`. -/
theorem traceCore_eraseChannel_eq_annulus (hK : K ⊆ B) (hBC : Disjoint B C) (hKL : K ⊆ L₀)
    {V : Finset Ω'} (hV : V ⊆ W) (injV : Set.InjOn p (V : Set Ω'))
    (imgV : V.image p = (B \ K) ∪ C)
    {VZ : Finset Ω'} {LZ : Finset Ω} (hVZ : ∀ j ∈ V, p j ∈ B → j ∈ VZ) (hZW : VZ ⊆ W)
    (injZ : Set.InjOn p (VZ : Set Ω')) (hKZ : K ⊆ LZ) (hLZ : LZ ⊆ L₀)
    (hdZ : Disjoint (VZ.image p) LZ) (hBZ : B ⊆ VZ.image p ∪ LZ) :
    (QChannel.traceRight (Basis H B) (Basis H C)).comp
        (eraseChannel H p hK hBC hKL hV injV imgV) =
      (restriction (H := H) hBZ).comp (occReadout H p hZW hLZ injZ rfl hdZ) := by
  have sheet {j : Ω'} (hj : j ∈ V) : p j ∈ (B \ K) ∪ C := imgV ▸ Finset.mem_image_of_mem p hj
  have lift {i : Ω} (hi : i ∈ (B \ K) ∪ C) : ∃ j ∈ V, p j = i :=
    Finset.mem_image.mp (imgV ▸ hi)
  have offZ {i : Ω} (hi : i ∈ LZ) : i ∉ VZ.image p := fun h => Finset.disjoint_left.mp hdZ h hi
  have notCore {i : Ω} (hi : i ∈ B) : i ∉ C := fun h => Finset.disjoint_left.mp hBC hi h
  apply QChannel.ext
  apply (isMarginal_comp isMarginal_traceRight
      (isMarginal_eraseChannel H p hK hBC hKL hV injV imgV)).eq_of
    (isMarginal_comp (isMarginal_restriction hBZ) (isMarginal_occReadout H p hZW hLZ injZ rfl hdZ))
  · intro x
    funext ⟨i,hi⟩
    change (eraseMap H p hK hBC hKL hV injV imgV x).1 ⟨i,hi⟩ =
      occMap H p hZW hLZ injZ rfl hdZ x ⟨i,_⟩
    by_cases hk : i ∈ K
    · rw [eraseMap_old H p hK hBC hKL hV injV imgV x hk,occMap_old H p hZW hLZ injZ rfl hdZ x (hKZ hk)]
    · obtain ⟨j,hj,rfl⟩ := lift (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hk⟩))
      rw [eraseMap_new H p hK hBC hKL hV injV imgV x hj hi hk,
        occMap_sheet H p hZW hLZ injZ rfl hdZ x (hVZ j hj hi)]
  · intro x x'
    constructor
    · rintro ⟨⟨old,occ⟩,core⟩
      have agree (j : Ω') (hj : j ∈ W) (hz : j ∈ V → p j ∉ B) : x.1 ⟨j,hj⟩ = x'.1 ⟨j,hj⟩ := by
        by_cases hv : j ∈ V
        · have hc : p j ∈ C := by
            rcases Finset.mem_union.mp (sheet hv) with b | c
            · exact absurd (Finset.mem_sdiff.mp b).1 (hz hv)
            · exact c
          have h := congrFun core ⟨p j,hc⟩
          rwa [eraseMap_core H p hK hBC hKL hV injV imgV x hv hc,
            eraseMap_core H p hK hBC hKL hV injV imgV x' hv hc] at h
        · exact occ ⟨j,hj⟩ hv
      refine ⟨⟨fun i hi => old i fun hk => hi (hKZ hk),
        fun j hj => agree j.1 j.2 fun hv hb => hj (hVZ j.1 hv hb)⟩,?_⟩
      rintro ⟨i,hi⟩ out
      rcases Finset.mem_union.mp hi with sheetZ | oldZ
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp sheetZ
        rw [occMap_sheet H p hZW hLZ injZ rfl hdZ x hj,occMap_sheet H p hZW hLZ injZ rfl hdZ x' hj]
        exact agree j (hZW hj) fun _ => out
      · rw [occMap_old H p hZW hLZ injZ rfl hdZ x oldZ,occMap_old H p hZW hLZ injZ rfl hdZ x' oldZ]
        exact old ⟨i,hLZ oldZ⟩ fun hk => out (hK hk)
    · rintro ⟨⟨old,occ⟩,image⟩
      have occurrence (j : Ω') (hj : j ∈ W) (hz : j ∈ VZ → p j ∉ B) :
          x.1 ⟨j,hj⟩ = x'.1 ⟨j,hj⟩ := by
        by_cases sheetZ : j ∈ VZ
        · have h := image ⟨p j,Finset.mem_union_left _ (Finset.mem_image_of_mem p sheetZ)⟩
            (hz sheetZ)
          rwa [occMap_sheet H p hZW hLZ injZ rfl hdZ x sheetZ,
            occMap_sheet H p hZW hLZ injZ rfl hdZ x' sheetZ] at h
        · exact occ ⟨j,hj⟩ sheetZ
      refine ⟨⟨?_,?_⟩,?_⟩
      · rintro ⟨i,hi⟩ hk
        by_cases oldZ : i ∈ LZ
        · have out : i ∉ B := by
            intro hb
            obtain ⟨j,hj,rfl⟩ := lift (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb,hk⟩))
            exact offZ oldZ (Finset.mem_image_of_mem p (hVZ j hj hb))
          have h := image ⟨i,Finset.mem_union_right _ oldZ⟩ out
          rwa [occMap_old H p hZW hLZ injZ rfl hdZ x oldZ,
            occMap_old H p hZW hLZ injZ rfl hdZ x' oldZ] at h
        · exact old ⟨i,hi⟩ oldZ
      · rintro ⟨j,hj⟩ hv
        refine occurrence j hj fun sheetZ hb => ?_
        have notK : p j ∉ K := fun hk => offZ (hKZ hk) (Finset.mem_image_of_mem p sheetZ)
        obtain ⟨j',hj',eq⟩ := lift (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb,notK⟩))
        exact hv (injZ (hVZ j' hj' (eq ▸ hb)) sheetZ eq ▸ hj')
      · funext ⟨i,hi⟩
        obtain ⟨j,hj,rfl⟩ := lift (Finset.mem_union_right _ hi)
        rw [eraseMap_core H p hK hBC hKL hV injV imgV x hj hi,
          eraseMap_core H p hK hBC hKL hV injV imgV x' hj hi]
        exact occurrence j (hV hj) fun _ hb => notCore hb hi

/-! ### Reference marginals -/

/-- Coordinates of the physical union of the four regions. -/
def bcdeCoordinates (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) :
    Basis H (B ∪ (C ∪ (D ∪ E))) ≃ Basis H B × (Basis H C × (Basis H D × Basis H E)) :=
  (unionSplit hB).trans (Equiv.prodCongr (Equiv.refl _)
    ((unionSplit hC).trans (Equiv.prodCongr (Equiv.refl _) (unionSplit hDE))))

/-- The marginal of the reference on a physical subregion of `BCDE`. -/
def referenceReadout (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) {T : Finset Ω} (hT : T ⊆ B ∪ (C ∪ (D ∪ E))) :
    QChannel (Basis H B × (Basis H C × (Basis H D × Basis H E))) (Basis H T) :=
  (restriction (H := H) hT).comp (QChannel.reindex (bcdeCoordinates H hB hC hDE).symm)

omit [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
private theorem agree_off_core (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (y y' : Basis H (B ∪ (C ∪ (D ∪ E)))) :
    (bcdeCoordinates H hB hC hDE y).2.2 = (bcdeCoordinates H hB hC hDE y').2.2 ↔
      ∀ i : (B ∪ (C ∪ (D ∪ E)) : Finset Ω), i.1 ∉ B ∪ C → y i = y' i := by
  constructor
  · rintro h ⟨i,hi⟩ out
    have hd : i ∈ D ∨ i ∈ E := by
      simp only [Finset.mem_union] at hi out
      tauto
    rcases hd with d | e
    · exact congrFun (congrArg Prod.fst h) ⟨i,d⟩
    · exact congrFun (congrArg Prod.snd h) ⟨i,e⟩
  · intro h
    have outD {i : Ω} (hi : i ∈ D ∪ E) : i ∉ B ∪ C := by
      intro k
      rcases Finset.mem_union.mp k with b | c
      · exact Finset.disjoint_left.mp hB b (Finset.mem_union_right _ hi)
      · exact Finset.disjoint_left.mp hC c hi
    apply Prod.ext
    · funext i
      exact h ⟨i.1,_⟩ (outD (Finset.mem_union_left _ i.2))
    · funext i
      exact h ⟨i.1,_⟩ (outD (Finset.mem_union_right _ i.2))

omit [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
private theorem agree_off_B (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (y y' : Basis H (B ∪ (C ∪ (D ∪ E)))) :
    (bcdeCoordinates H hB hC hDE y).2 = (bcdeCoordinates H hB hC hDE y').2 ↔
      ∀ i : (B ∪ (C ∪ (D ∪ E)) : Finset Ω), i.1 ∉ B → y i = y' i := by
  constructor
  · rintro h ⟨i,hi⟩ out
    have hd : i ∈ C ∨ i ∈ D ∨ i ∈ E := by
      simp only [Finset.mem_union] at hi
      tauto
    rcases hd with c | d | e
    · exact congrFun (congrArg Prod.fst h) ⟨i,c⟩
    · exact congrFun (congrArg (fun q => q.2.1) h) ⟨i,d⟩
    · exact congrFun (congrArg (fun q => q.2.2) h) ⟨i,e⟩
  · intro h
    have out {i : Ω} (hi : i ∈ C ∪ (D ∪ E)) : i ∉ B := fun b => Finset.disjoint_left.mp hB b hi
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      exact h ⟨i.1,_⟩ (out (Finset.mem_union_left _ i.2))
    · funext i
      exact h ⟨i.1,_⟩ (out (Finset.mem_union_right _ (Finset.mem_union_left _ i.2)))
    · funext i
      exact h ⟨i.1,_⟩ (out (Finset.mem_union_right _ (Finset.mem_union_right _ i.2)))

/-- Third readout equation. The reference on any physical region containing
`B ∪ C` restricts to the `BC` marginal of the reference. -/
theorem reference_ball_eq_readBC (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (hBC : Disjoint B C) {T : Finset Ω} (hT : T ⊆ B ∪ (C ∪ (D ∪ E)))
    (hBCT : B ∪ C ⊆ T) :
    ((QChannel.reindex (unionSplit hBC)).comp (restriction (H := H) hBCT)).comp
        (referenceReadout H hB hC hDE hT) =
      (readBC : QChannel (Basis H B × (Basis H C × (Basis H D × Basis H E))) _) := by
  apply QChannel.ext
  apply (isMarginal_comp (isMarginal_comp (isMarginal_reindex (unionSplit hBC))
      (isMarginal_restriction hBCT))
    (isMarginal_comp (isMarginal_restriction hT)
      (isMarginal_reindex (bcdeCoordinates H hB hC hDE).symm))).eq_of
    (isMarginal_comp isMarginal_traceRight (isMarginal_reindex (Equiv.prodAssoc _ _ _).symm))
  · intro q
    obtain ⟨y,rfl⟩ := (bcdeCoordinates H hB hC hDE).surjective q
    rw [Equiv.symm_apply_apply]
    rfl
  · intro q q'
    obtain ⟨y,rfl⟩ := (bcdeCoordinates H hB hC hDE).surjective q
    obtain ⟨y',rfl⟩ := (bcdeCoordinates H hB hC hDE).surjective q'
    simp only [Equiv.symm_apply_apply]
    change ((True ∧ ∀ i : (B ∪ (C ∪ (D ∪ E)) : Finset Ω), i.1 ∉ T → y i = y' i) ∧
      (∀ i : T, i.1 ∉ B ∪ C → y ⟨i.1,hT i.2⟩ = y' ⟨i.1,hT i.2⟩) ∧ True) ↔
      True ∧ (bcdeCoordinates H hB hC hDE y).2.2 = (bcdeCoordinates H hB hC hDE y').2.2
    rw [agree_off_core H hB hC hDE y y']
    constructor
    · rintro ⟨⟨-,off⟩,on,-⟩
      refine ⟨trivial,fun i out => ?_⟩
      by_cases hi : i.1 ∈ T
      · exact on ⟨i.1,hi⟩ out
      · exact off i hi
    · rintro ⟨-,h⟩
      exact ⟨⟨trivial,fun i hi => h i fun k => hi (hBCT k)⟩,fun i out => h ⟨i.1,hT i.2⟩ out,trivial⟩

/-- Fourth readout equation. The reference on any physical region containing
`B` restricts to the `B` marginal of the reference. -/
theorem reference_annulus_eq_readB (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) {T : Finset Ω} (hT : T ⊆ B ∪ (C ∪ (D ∪ E))) (hBT : B ⊆ T) :
    (restriction (H := H) hBT).comp (referenceReadout H hB hC hDE hT) =
      (QChannel.traceRight (Basis H B) (Basis H C)).comp
        (readBC : QChannel (Basis H B × (Basis H C × (Basis H D × Basis H E))) _) := by
  apply QChannel.ext
  apply (isMarginal_comp (isMarginal_restriction hBT)
    (isMarginal_comp (isMarginal_restriction hT)
      (isMarginal_reindex (bcdeCoordinates H hB hC hDE).symm))).eq_of
    (isMarginal_comp isMarginal_traceRight
      (isMarginal_comp isMarginal_traceRight (isMarginal_reindex (Equiv.prodAssoc _ _ _).symm)))
  · intro q
    obtain ⟨y,rfl⟩ := (bcdeCoordinates H hB hC hDE).surjective q
    rw [Equiv.symm_apply_apply]
    rfl
  · intro q q'
    obtain ⟨y,rfl⟩ := (bcdeCoordinates H hB hC hDE).surjective q
    obtain ⟨y',rfl⟩ := (bcdeCoordinates H hB hC hDE).surjective q'
    simp only [Equiv.symm_apply_apply]
    change ((True ∧ ∀ i : (B ∪ (C ∪ (D ∪ E)) : Finset Ω), i.1 ∉ T → y i = y' i) ∧
      (∀ i : T, i.1 ∉ B → y ⟨i.1,hT i.2⟩ = y' ⟨i.1,hT i.2⟩)) ↔
      (True ∧ (bcdeCoordinates H hB hC hDE y).2.2 = (bcdeCoordinates H hB hC hDE y').2.2) ∧
        (bcdeCoordinates H hB hC hDE y).2.1 = (bcdeCoordinates H hB hC hDE y').2.1
    have whole : ((bcdeCoordinates H hB hC hDE y).2.2 = (bcdeCoordinates H hB hC hDE y').2.2 ∧
        (bcdeCoordinates H hB hC hDE y).2.1 = (bcdeCoordinates H hB hC hDE y').2.1) ↔
        ∀ i : (B ∪ (C ∪ (D ∪ E)) : Finset Ω), i.1 ∉ B → y i = y' i := by
      rw [← agree_off_B H hB hC hDE y y']
      exact ⟨fun h => Prod.ext h.2 h.1,fun h => ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩⟩
    constructor
    · rintro ⟨⟨-,off⟩,on⟩
      have all : ∀ i : (B ∪ (C ∪ (D ∪ E)) : Finset Ω), i.1 ∉ B → y i = y' i := by
        intro i out
        by_cases hi : i.1 ∈ T
        · exact on ⟨i.1,hi⟩ out
        · exact off i hi
      exact ⟨⟨trivial,(whole.mpr all).1⟩,(whole.mpr all).2⟩
    · rintro ⟨⟨-,h1⟩,h2⟩
      have all := whole.mp ⟨h1,h2⟩
      exact ⟨⟨trivial,fun i hi => all i fun k => hi (hBT k)⟩,fun i out => all ⟨i.1,hT i.2⟩ out⟩

/-! ### The attachment in the window `BE` -/

variable {S : Finset Ω}

/-- Remove the holes and attach the bridge on the seam `S` inside `BE`,
retaining the old sites `L₀`. -/
def attachWindow (hBE : Disjoint B E) (hSL : Disjoint S L₀) (hbig : S ∪ L₀ ⊆ B ∪ E)
    (attach : QChannel (Basis H S) (Basis (fun j => H (p j)) W)) :
    QChannel (Basis H B × Basis H E) (Basis (fun j => H (p j)) W × Basis H L₀) :=
  (attachOn H hSL hbig attach).comp (QChannel.reindex (unionSplit hBE).symm)

/-- The merging channel is the attachment in the window followed by the final
partial trace. Retaining more old sites through the attachment changes
nothing. -/
theorem mergingChannel_eq_erase_comp_attach (hK : K ⊆ B) (hBC : Disjoint B C)
    (hBE : Disjoint B E) (hKL : K ⊆ L₀) (hSL : Disjoint S L₀) (hbig : S ∪ L₀ ⊆ B ∪ E)
    (attach : QChannel (Basis H S) (Basis (fun j => H (p j)) W))
    {V : Finset Ω'} (hV : V ⊆ W) (injV : Set.InjOn p (V : Set Ω'))
    (imgV : V.image p = (B \ K) ∪ C) :
    mergingChannel H (fun j => H (p j)) hK hBC hBE (hSL.mono_right hKL)
        ((Finset.union_subset_union (Finset.Subset.refl S) hKL).trans hbig) attach hV
        (sheetLabels H p injV imgV) =
      (eraseChannel H p hK hBC hKL hV injV imgV).comp (attachWindow H p hBE hSL hbig attach) := by
  apply QChannel.ext
  apply LinearMap.ext
  intro ξ
  have loc := attachOn_local H hSL hKL hbig
    ((Finset.union_subset_union (Finset.Subset.refl S) hKL).trans hbig) (Finset.Subset.refl _)
    attach ((QChannel.reindex (unionSplit (H := H) hBE).symm).toLinearMap ξ)
  rw [restriction_self] at loc
  exact congrArg (retainedBridgeReadout H (fun j => H (p j)) hV (sheetLabels H p injV imgV)
    hK hBC).toLinearMap loc

/-! ### Merging from the two physical readouts -/

/-- Theorem 9.16 from the two physical readouts. The channel is the actual
merging channel on `BE`. The hypotheses are the site-level incidences of the
three sheets, and membership of the glued readouts and of the reference
marginals in two singleton fibers: the ball `X = p(VX) ∪ LX` and the relative
annulus `Z = p(VZ) ∪ LZ` jointly with the spectator. The four readout
equations of `merges_of_glued_singletons` are derived. -/
theorem merges_of_physical_readouts {A : Type*} [Fintype A] [DecidableEq A]
    (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E)) (hDE : Disjoint D E)
    (σ : QState (Basis H B × (Basis H C × (Basis H D × Basis H E))))
    (ψ : QState (A × (Basis H B × (Basis H C × (Basis H D × Basis H E)))))
    (pure : IsPure ψ) (marginal : partialTraceLeft ψ.val = σ.val)
    (hK : K ⊆ B) (hKL : K ⊆ L₀) (hSL : Disjoint S L₀) (hbig : S ∪ L₀ ⊆ B ∪ E)
    (attach : QChannel (Basis H S) (Basis (fun j => H (p j)) W))
    {V : Finset Ω'} (hV : V ⊆ W) (injV : Set.InjOn p (V : Set Ω'))
    (imgV : V.image p = (B \ K) ∪ C)
    {VX : Finset Ω'} {LX : Finset Ω} (hVX : V ⊆ VX) (hXW : VX ⊆ W)
    (injX : Set.InjOn p (VX : Set Ω')) (hKX : K ⊆ LX) (hLX : LX ⊆ L₀)
    (hdX : Disjoint (VX.image p) LX) (hXU : VX.image p ∪ LX ⊆ B ∪ (C ∪ (D ∪ E)))
    {VZ : Finset Ω'} {LZ : Finset Ω} (hVZ : ∀ j ∈ V, p j ∈ B → j ∈ VZ) (hZW : VZ ⊆ W)
    (injZ : Set.InjOn p (VZ : Set Ω')) (hKZ : K ⊆ LZ) (hLZ : LZ ⊆ L₀)
    (hdZ : Disjoint (VZ.image p) LZ) (hZU : VZ.image p ∪ LZ ⊆ B ∪ (C ∪ (D ∪ E)))
    (SX : Set (QState (Basis H (VX.image p ∪ LX))))
    (SZ : Set (QState (A × Basis H (VZ.image p ∪ LZ))))
    (ballUnique : SX.Subsingleton) (annulusUnique : SZ.Subsingleton)
    (gluedBall : (occReadout H p hXW hLX injX rfl hdX).mapState
      ((attachWindow H p (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
        hSL hbig attach).mapState (readBE.mapState σ)) ∈ SX)
    (referenceBall : (referenceReadout H hB hC hDE hXU).mapState σ ∈ SX)
    (gluedAnnulus : ((occReadout H p hZW hLZ injZ rfl hdZ).ancilla A).mapState
      (((attachWindow H p (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
        hSL hbig attach).ancilla A).mapState ((readBE.ancilla A).mapState ψ)) ∈ SZ)
    (referenceAnnulus : ((referenceReadout H hB hC hDE hZU).ancilla A).mapState ψ ∈ SZ) :
    Merges σ (mergingChannel H (fun j => H (p j)) hK (hB.mono_right Finset.subset_union_left)
      (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
      (hSL.mono_right hKL) ((Finset.union_subset_union (Finset.Subset.refl S) hKL).trans hbig)
      attach hV (sheetLabels H p injV imgV)) := by
  have hBC : Disjoint B C := hB.mono_right Finset.subset_union_left
  have hBE : Disjoint B E :=
    hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right)
  have sheet {j : Ω'} (hj : j ∈ V) : p j ∈ (B \ K) ∪ C := imgV ▸ Finset.mem_image_of_mem p hj
  have lift {i : Ω} (hi : i ∈ (B \ K) ∪ C) : ∃ j ∈ V, p j = i :=
    Finset.mem_image.mp (imgV ▸ hi)
  have hBCX : B ∪ C ⊆ VX.image p ∪ LX := by
    intro i hi
    by_cases hk : i ∈ K
    · exact Finset.mem_union_right _ (hKX hk)
    · have : i ∈ (B \ K) ∪ C := by
        rcases Finset.mem_union.mp hi with b | c
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨b,hk⟩)
        · exact Finset.mem_union_right _ c
      obtain ⟨j,hj,rfl⟩ := lift this
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (hVX hj))
  have hBZ : B ⊆ VZ.image p ∪ LZ := by
    intro i hi
    by_cases hk : i ∈ K
    · exact Finset.mem_union_right _ (hKZ hk)
    · obtain ⟨j,hj,rfl⟩ := lift (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hk⟩))
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (hVZ j hj hi))
  rw [mergingChannel_eq_erase_comp_attach H p hK hBC hBE hKL hSL hbig attach hV injV imgV]
  refine merges_of_glued_singletons σ ψ pure marginal (attachWindow H p hBE hSL hbig attach)
    (eraseChannel H p hK hBC hKL hV injV imgV) (occReadout H p hXW hLX injX rfl hdX)
    ((QChannel.reindex (unionSplit hBC)).comp (restriction (H := H) hBCX))
    (occReadout H p hZW hLZ injZ rfl hdZ) (restriction (H := H) hBZ)
    (eraseChannel_eq_ball H p hK hBC hKL hV injV imgV hVX hXW injX hKX hLX hdX hBCX)
    (traceCore_eraseChannel_eq_annulus H p hK hBC hKL hV injV imgV hVZ hZW injZ hKZ hLZ hdZ hBZ)
    ((referenceReadout H hB hC hDE hXU).mapState σ)
    (((referenceReadout H hB hC hDE hZU).ancilla A).mapState ψ)
    SX SZ ballUnique annulusUnique gluedBall referenceBall gluedAnnulus referenceAnnulus ?_ ?_
  · rw [← QChannel.mapState_comp,reference_ball_eq_readBC H hB hC hDE hBC hXU hBCX]
  · rw [← QChannel.mapState_ancilla_comp,← QChannel.mapState_ancilla_comp,
      reference_annulus_eq_readB H hB hC hDE hZU hBZ]

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.isMarginal_occReadout,
      ``ExtendibilityPaper.SectionNine.StandardMerging.isMarginal_eraseChannel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.eraseChannel_eq_ball,
      ``ExtendibilityPaper.SectionNine.StandardMerging.traceCore_eraseChannel_eq_annulus,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reference_ball_eq_readBC,
      ``ExtendibilityPaper.SectionNine.StandardMerging.reference_annulus_eq_readB,
      ``ExtendibilityPaper.SectionNine.StandardMerging.mergingChannel_eq_erase_comp_attach,
      ``ExtendibilityPaper.SectionNine.StandardMerging.merges_of_physical_readouts] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

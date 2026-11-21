import ExtendibilityPaper.SectionNine.BridgeCapReferenceLens
import ExtendibilityPaper.Geometry.ThickenedGraphLensTopology

/-! Identify the reference attachment with a solid cylinder. At the rim,
where a cap fiber has zero length, the quotient identifies its point with
the corresponding handle endpoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped unitInterval Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "D" => RoundBall.Source m
local notation "B" => RoundBall.Source (m+1)
local notation "S" => RoundBall.Boundary (m+1)

private abbrev Column (m : ℕ) := {a : ℝ × RoundBall.Source m //
  a.1 ∈ Icc (- (2 * height a.2.val)) (1 + 2 * height a.2.val)}

private def endColumn (i : Bool) (v : Lens m) : Column m :=
  ⟨(if i then 1+v.val.1 else -v.val.1,v.val.2),by
    have lo := v.property.1
    have hi := v.property.2
    cases i <;> constructor <;> dsimp <;> linarith⟩

private def midColumn (p : unitInterval × D) : Column m :=
  ⟨(p.1.val,p.2),by constructor <;> linarith [p.1.property.1,p.1.property.2,height_nonneg p.2]⟩

private theorem endContinuous (i : Bool) : Continuous (@endColumn m i) := by
  apply Continuous.subtype_mk
  cases i <;> dsimp <;> fun_prop

private theorem midContinuous : Continuous (@midColumn m) :=
  ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _

private def encode {f : Bool → D → S} (L : Bool → Lens m ≃ₜ B)
    (base : ∀ i x, L i (basePoint x) = RoundBall.boundaryInclusion _ (f i x)) :
    Body f → Column m :=
  Quot.lift (Sum.elim (Sum.elim (endColumn false ∘ (L false).symm) (endColumn true ∘ (L true).symm)) midColumn)
    (by
      rintro _ _ ⟨i,x,rfl,rfl⟩
      cases i <;> simp [endPiece,handlePiece,comp_apply,←base,endColumn,basePoint,midColumn])

private def decode (f : Bool → D → S) (L : Bool → Lens m ≃ₜ B) (w : Column m) : Body f :=
  if left : w.val.1 < 0 then
    Quot.mk _ (endPiece false (L false ⟨(-w.val.1,w.val.2),by constructor <;> linarith [w.property.1]⟩))
  else if right : 1 < w.val.1 then
    Quot.mk _ (endPiece true (L true ⟨(w.val.1-1,w.val.2),by constructor <;> linarith [w.property.2]⟩))
  else Quot.mk _ (handlePiece (⟨w.val.1,le_of_not_gt left,le_of_not_gt right⟩,w.val.2))

private theorem decode_middle (f : Bool → D → S) (L : Bool → Lens m ≃ₜ B) (p : unitInterval × D) :
    decode f L (midColumn p) = Quot.mk _ (handlePiece p) := by
  simp [decode,midColumn,not_lt.mpr p.1.property.1,not_lt.mpr p.1.property.2]

private theorem decode_end {f : Bool → D → S} (L : Bool → Lens m ≃ₜ B)
    (base : ∀ i x, L i (basePoint x) = RoundBall.boundaryInclusion _ (f i x))
    (i : Bool) (v : Lens m) :
    decode f L (endColumn i v) = Quot.mk _ (endPiece i (L i v)) := by
  by_cases hz : v.val.1 = 0
  · have eq : v = basePoint v.val.2 := Subtype.ext (Prod.ext hz rfl)
    let p : unitInterval × D := ((if i then 1 else 0),v.val.2)
    have mid : endColumn i v = midColumn p := by
      apply Subtype.ext; cases i <;> simp [endColumn,midColumn,hz,p]
    rw [mid,decode_middle,congrArg (L i) eq,base]
    exact (Quot.sound ⟨i,v.val.2,rfl,rfl⟩).symm
  · have pos := lt_of_le_of_ne v.property.1 (Ne.symm hz)
    cases i
    · simp [decode,endColumn,neg_lt_zero.mpr pos]
    · have h : ¬1+v.val.1 < 0 := by linarith
      simp [decode,endColumn,h,pos]

private theorem reference_column (pole : Bool → S) :
    Nonempty (Body (fun i => roundFace (pole i)) ≃ₜ Column m) := by
  let f i := roundFace (pole i)
  choose L base using fun i => reference_cap_lens (pole i)
  let H := encode (f:=f) L base
  have mid (p : unitInterval × D) : H (Quot.mk _ (handlePiece p)) = midColumn p := rfl
  have endEq (i : Bool) (z : B) : H (Quot.mk _ (endPiece i z)) = endColumn i ((L i).symm z) := by
    cases i <;> rfl
  have cH : Continuous H := by
    apply continuous_quot_lift
    exact continuous_sum_dom.mpr ⟨continuous_sum_dom.mpr ⟨(endContinuous false).comp (L false).symm.continuous,
      (endContinuous true).comp (L true).symm.continuous⟩,midContinuous⟩
  have left : LeftInverse (decode f L) H := by
    intro a
    induction a using Quot.inductionOn with
    | h p =>
      rcases p with (a|a)|p
      · change decode f L (H (Quot.mk _ (endPiece false a))) = _
        rw [endEq,decode_end L base,(L false).apply_symm_apply]
        rfl
      · change decode f L (H (Quot.mk _ (endPiece true a))) = _
        rw [endEq,decode_end L base,(L true).apply_symm_apply]
        rfl
      · exact decode_middle f L p
  have right : RightInverse (decode f L) H := by
    intro w
    unfold decode
    split_ifs with neg big
    · rw [endEq,(L false).symm_apply_apply]
      exact Subtype.ext (Prod.ext (neg_neg _) rfl)
    · rw [endEq,(L true).symm_apply_apply]
      apply Subtype.ext
      exact Prod.ext (by change 1 + (w.val.1-1) = w.val.1; ring) rfl
    · rw [mid]
      rfl
  exact ⟨(Equiv.ofBijective H ⟨left.injective,right.surjective⟩).toHomeomorphOfContinuousClosed cH cH.isClosedMap⟩

private def columnCylinder : Column m ≃ₜ unitInterval × D := by
  let lo (x : Ambient m) := -(2 * height x)
  let hi (x : Ambient m) := 1 + 2 * height x
  let C := verticalIntervalRegion (closedBall (0:Ambient m) 1) lo hi
  let reorder : Column m ≃ₜ C := {
    toFun := fun p => ⟨(p.val.2.val,p.val.1),p.val.2.property,p.property⟩
    invFun := fun p => ⟨(p.val.2,⟨p.val.1,p.property.1⟩),p.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by apply Continuous.subtype_mk; fun_prop
    continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.prodMk <;> fun_prop }
  have gap (x : Ambient m) (hx : x ∈ closedBall 0 1) : lo x < hi x := by
    dsimp [lo,hi]; linarith [height_nonneg (⟨x,hx⟩ : D)]
  exact (reorder.trans (verticalIntervalHomeomorph _ lo hi (by unfold lo; fun_prop)
    (by unfold hi; fun_prop) gap).symm).trans (Homeomorph.prodComm D unitInterval)

/-- The capped standard attachment, with both rims included, is a solid cylinder. -/
theorem reference_body_cylinder (pole : Bool → S) :
    Nonempty (Body (fun i => roundFace (pole i)) ≃ₜ unitInterval × D) := by
  obtain ⟨H⟩ := reference_column pole
  exact ⟨H.trans columnCylinder⟩

/-- Topological identification of the capped body, retaining both rims and
the whole handle, for arbitrary smooth embedded attachment parametrizations. -/
theorem capped_body_homeomorphic_ball [NeZero m] (f : Bool → D → S)
    (smooth : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x)) : Nonempty (Body f ≃ₜ B) := by
  let pole := fun _ : Bool => RoundBall.boundaryBasepoint (m+1)
  obtain ⟨_,_,H,_,_,_⟩ := normalize_attachment f smooth inj regular pole
  obtain ⟨C⟩ := reference_body_cylinder pole
  exact ⟨((H.trans C).trans (Homeomorph.prodComm unitInterval D)).trans (euclideanClosedCylinderBallHomeomorph m)⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

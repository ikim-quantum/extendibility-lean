import ExtendibilityPaper.SectionNine.BridgeCapIntrinsicHoleEndpoint

/-! Names and axioms of the intrinsic hole containment and of the endpoint
theorems which use it. -/
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

#check @IntrinsicHole.disjoint_interior_of_witness
#check @IntrinsicHole.union_mem_nhds_of_sides
#check @IntrinsicHole.chart_homeomorph
#check @IntrinsicHole.one_sided
#check @IntrinsicHole.side_of_disjoint
#check @IntrinsicHole.filled_mem_nhds
#check @IntrinsicHole.subset_interior_filled
#check @IntrinsicHole.subset_interior_filled_of_disjoint
#check @IntrinsicHole.depthPoint
#check @IntrinsicHole.continuous_depthPoint
#check @IntrinsicHole.depthPoint_zero
#check @IntrinsicHole.collarParameter_depthPoint
#check @StandardAttachment.hole_subset_closure_interior
#check @StandardAttachment.hole_subset_interior_cap
#check @MaterialSheets.outer_face_notMem_inner
#check @MaterialSheets.filled_subset_interior
#check @MaterialSheets.hole_subset_interior_capped_of_side
#check @MaterialSheets.hole_subset_interior_capped_of_disjoint
#check @MaterialSheets.near_label
#check @MaterialSheets.inward_leaves_hole
#check @MaterialSheets.hole_subset_interior_capped_of_inward
#check @MaterialBoundaryLabels.hole_subset_interior_capped
#check @MaterialBoundaryLabels.inside
#check @MaterialBoundaryLabels.capped_mem_nhds
#check @IntrinsicDiskEndpoint
#check @DiskMaterialEndpoint.toIntrinsic
#check @IntrinsicDiskEndpoint.ofConnected
#check @IntrinsicDiskEndpoint.round_chart
#check @intrinsic_disk_material_bridge_deformation
#check @connected_material_bridge_deformation

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole.disjoint_interior_of_witness,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole.union_mem_nhds_of_sides,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole.chart_homeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole.one_sided,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole.side_of_disjoint,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole.filled_mem_nhds,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole.subset_interior_filled,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole.subset_interior_filled_of_disjoint,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole.depthPoint,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole.continuous_depthPoint,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole.depthPoint_zero,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicHole.collarParameter_depthPoint,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.hole_subset_closure_interior,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.hole_subset_interior_cap,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.MaterialSheets.outer_face_notMem_inner,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.MaterialSheets.filled_subset_interior,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.MaterialSheets.hole_subset_interior_capped_of_side,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.MaterialSheets.hole_subset_interior_capped_of_disjoint,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.MaterialSheets.near_label,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.MaterialSheets.inward_leaves_hole,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.MaterialSheets.hole_subset_interior_capped_of_inward,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.MaterialBoundaryLabels.hole_subset_interior_capped,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.MaterialBoundaryLabels.inside,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.MaterialBoundaryLabels.capped_mem_nhds,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicDiskEndpoint,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.DiskMaterialEndpoint.toIntrinsic,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicDiskEndpoint.ofConnected,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.IntrinsicDiskEndpoint.round_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.intrinsic_disk_material_bridge_deformation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.connected_material_bridge_deformation] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
    logInfo m!"{decl}: {axioms.toList}"

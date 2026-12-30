import ActualData2463
import ActualManuscript2463
import BRCPData2463
import BoundedHalt2463
import GuardedLinked2463
import NativeData2463
import SearchShadow2463
import SearchShadowRun2463
import SearchShadowStep2463
import SearchShadowValue2463
import SelectedStage2463
import SmallTerminal2463
import FixedExecRepair
import PhysicalLinkedRepair
import PhysicalTapeRepair
import PhysicalTerminal
-- Independent audit prints every theorem, not just owner-selected checks.

-- ActualData2463.lean
#print axioms ATG.PaperII.BatchPhysical2451.actualNativeData_of_linked
#print axioms ATG.PaperII.BatchPhysical2451.actualNativeData_of_guarded

-- ActualManuscript2463.lean
#print axioms ATG.PaperII.BatchPhysical2451.actualNativeData_of_manuscript

-- BRCPData2463.lean
#print axioms ATG.PaperII.BatchPhysical2451.guarded_coverage_type
#print axioms ATG.PaperII.BatchPhysical2451.nativeData_of_guarded

-- BoundedHalt2463.lean
#print axioms ATG.PaperII.BatchPhysical2451.bounded_linked_native

-- GuardedLinked2463.lean
#print axioms ATG.PaperII.BatchPhysical2451.not_sat_of_malformed
#print axioms ATG.PaperII.BatchPhysical2451.linkedSound_of_stages

-- NativeData2463.lean
#print axioms ATG.PaperII.BatchPhysical2451.qSeq_exact
#print axioms ATG.PaperII.BatchPhysical2451.qSeq_small
#print axioms ATG.PaperII.BatchPhysical2451.widthSeq_small
#print axioms ATG.PaperII.BatchPhysical2451.degSeq_exact
#print axioms ATG.PaperII.BatchPhysical2451.degSeq_small
#print axioms ATG.PaperII.BatchPhysical2451.degSeq_pos
#print axioms ATG.PaperII.BatchPhysical2451.rawLength_small
#print axioms ATG.PaperII.BatchPhysical2451.nativeData_of_linked

-- SearchShadow2463.lean
#print axioms ATG.PaperII.SearchShadow2463.action_bound
#print axioms ATG.PaperII.SearchShadow2463.shadowRow_legal
#print axioms ATG.PaperII.SearchShadow2463.shadowCode_legal
#print axioms ATG.PaperII.SearchShadow2463.index_div
#print axioms ATG.PaperII.SearchShadow2463.shadowRuleAt
#print axioms ATG.PaperII.SearchShadow2463.shadowRow_fields

-- SearchShadowRun2463.lean
#print axioms ATG.PaperII.SearchShadow2463.good_set
#print axioms ATG.PaperII.SearchShadow2463.initial_good
#print axioms ATG.PaperII.SearchShadow2463.step_good
#print axioms ATG.PaperII.SearchShadow2463.search_iter_good
#print axioms ATG.PaperII.SearchShadow2463.search_output_bound
#print axioms ATG.PaperII.SearchShadow2463.shadow_run
#print axioms ATG.PaperII.SearchShadow2463.extract_shadow
#print axioms ATG.PaperII.SearchShadow2463.search_from_shadow

-- SearchShadowStep2463.lean
#print axioms ATG.PaperII.SearchShadow2463.out_scan_blank
#print axioms ATG.PaperII.SearchShadow2463.out_set
#print axioms ATG.PaperII.SearchShadow2463.out_move
#print axioms ATG.PaperII.SearchShadow2463.blank_set
#print axioms ATG.PaperII.SearchShadow2463.search_scanned
#print axioms ATG.PaperII.SearchShadow2463.shadow_scanned
#print axioms ATG.PaperII.SearchShadow2463.shadow_apply
#print axioms ATG.PaperII.SearchShadow2463.shadow_initial
#print axioms ATG.PaperII.SearchShadow2463.shadow_step

-- SearchShadowValue2463.lean
#print axioms ATG.PaperII.SearchShadow2463.searchValue_shadow

-- SelectedStage2463.lean
#print axioms ATG.PaperII.BatchPhysical2451.rawOf_mark
#print axioms ATG.PaperII.BatchPhysical2451.rawOf_eq
#print axioms ATG.PaperII.BatchPhysical2451.fixed_guarded_stage
#print axioms ATG.PaperII.BatchPhysical2451.fixed_guarded_verdict

-- SmallTerminal2463.lean
#print axioms ATG.PaperII.BatchPhysical2451.small_le2463
#print axioms ATG.PaperII.BatchPhysical2451.small_pow2463
#print axioms ATG.PaperII.BatchPhysical2451.small_seed2463
#print axioms ATG.PaperII.BatchPhysical2451.small_size2463
#print axioms ATG.PaperII.BatchPhysical2451.raw_length2463
#print axioms ATG.PaperII.BatchPhysical2451.full_seed_length2463
#print axioms ATG.PaperII.BatchPhysical2451.exteriorHorizon_small
#print axioms ATG.PaperII.BatchPhysical2451.eventual_small_terminal

-- FixedExecRepair.lean
#print axioms ATG.PaperII.BatchPhysical2459.local_exec_equiv
#print axioms ATG.PaperII.BatchPhysical2459.bad_exec_equiv

-- PhysicalLinkedRepair.lean
#print axioms ATG.PaperII.BatchPhysical2459.impossible_old_body
#print axioms ATG.PaperII.BatchPhysical2459.impossible_old_malformed
#print axioms ATG.PaperII.BatchPhysical2459.linked_equiv
#print axioms ATG.PaperII.BatchPhysical2459.linked_equiv_malformed

-- PhysicalTapeRepair.lean
#print axioms ATG.PaperII.BatchPhysical2459.cells_write
#print axioms ATG.PaperII.BatchPhysical2459.cells_move
#print axioms ATG.PaperII.BatchPhysical2459.step_cells
#print axioms ATG.PaperII.BatchPhysical2459.steps_cells
#print axioms ATG.PaperII.BatchPhysical2459.answerTape_cells
#print axioms ATG.PaperII.BatchPhysical2459.no_exact_answer_from_nontrivial
#print axioms ATG.PaperII.BatchPhysical2459.suffix_initial
#print axioms ATG.PaperII.BatchPhysical2459.suffix_tail
#print axioms ATG.PaperII.BatchPhysical2459.config_state_eq
#print axioms ATG.PaperII.BatchPhysical2459.loop_equiv

-- PhysicalTerminal.lean
#print axioms ATG.PaperII.BatchPhysical2459.scan_step
#print axioms ATG.PaperII.BatchPhysical2459.scan_run
#print axioms ATG.PaperII.BatchPhysical2459.blank_equiv
#print axioms ATG.PaperII.BatchPhysical2459.erase_answer_run
#print axioms ATG.PaperII.BatchPhysical2459.erase_init_run
#print axioms ATG.PaperII.BatchPhysical2459.erase_workspace_run

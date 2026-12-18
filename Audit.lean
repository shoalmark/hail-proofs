import HailProofs

/-!
# Axiom Audit for `HailProofs`

Run `lake env lean Audit.lean` (or `python3 -I scripts/check_audit.py`, which also verifies
that EVERY public theorem in `HailProofs/*.lean` is listed here) to confirm that every
public theorem across `Json`, Kernels 1–4, the executable oracle refinement proofs, and
all constructive non-vacuity witnesses uses ONLY Lean's standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound` — zero `sorryAx` or custom axioms).
-/

-- Json
#print axioms HailProofs.Json.Json.beq_refl

-- Kernel 1 (Landing, lands-once, ancestors, later-version)
#print axioms HailProofs.Kernel1.bytePathLt_irrefl
#print axioms HailProofs.Kernel1.bytePathLt_asymm
#print axioms HailProofs.Kernel1.bytePathLt_trans
#print axioms HailProofs.Kernel1.bytePathLt_trichotomy
#print axioms HailProofs.Kernel1.fileKeyLt_irrefl
#print axioms HailProofs.Kernel1.fileKeyLt_asymm
#print axioms HailProofs.Kernel1.fileKeyLt_trans
#print axioms HailProofs.Kernel1.fileKeyLt_trichotomy_of_distinct
#print axioms HailProofs.Kernel1.isIdHolderBool_iff_holdsId
#print axioms HailProofs.Kernel1.duplicate_not_holdsId
#print axioms HailProofs.Kernel1.readableId_holds_or_duplicate
#print axioms HailProofs.Kernel1.holdsId_unique
#print axioms HailProofs.Kernel1.holdsId_exists_of_present
#print axioms HailProofs.Kernel1.holdsId_mem_equiv
#print axioms HailProofs.Kernel1.holdsId_append_later_commits
#print axioms HailProofs.Kernel1.isDuplicate_append_later_commits
#print axioms HailProofs.Kernel1.isAncestor_lt
#print axioms HailProofs.Kernel1.isAncestor_irrefl
#print axioms HailProofs.Kernel1.isAncestor_asymm
#print axioms HailProofs.Kernel1.isAncestor_trans
#print axioms HailProofs.Kernel1.duplicate_not_parent_left
#print axioms HailProofs.Kernel1.duplicate_not_parent_right
#print axioms HailProofs.Kernel1.duplicate_not_ancestor_left
#print axioms HailProofs.Kernel1.duplicate_has_no_ancestor
#print axioms HailProofs.Kernel1.isParent_append_later_commits
#print axioms HailProofs.Kernel1.isAncestor_append_later_commits
#print axioms HailProofs.Kernel1.duplicate_never_stops
#print axioms HailProofs.Kernel1.stop_blocks_self_and_suffix
#print axioms HailProofs.Kernel1.first_stop_halts_all
#print axioms HailProofs.Kernel1.beforeStop_append_later_commits

-- Kernel 2 (Governance, ties, falls, self-governance, cover, multi-filer vouching)
#print axioms HailProofs.Kernel2.govChain_kind_eq_head
#print axioms HailProofs.Kernel2.govChain_enforced_monotone
#print axioms HailProofs.Kernel2.govChain_rootKeys_monotone
#print axioms HailProofs.Kernel2.govChain_revoked_preserved
#print axioms HailProofs.Kernel2.govChain_no_root_revoked
#print axioms HailProofs.Kernel2.govChain_revoked_cut_unique
#print axioms HailProofs.Kernel2.govChain_cover_never_dropped
#print axioms HailProofs.Kernel2.tie_symmetric_neither_stands
#print axioms HailProofs.Kernel2.standsAgainstHead_unique
#print axioms HailProofs.Kernel2.standsAgainstHead_mem_equiv
#print axioms HailProofs.Kernel2.void_preTie_noninterference
#print axioms HailProofs.Kernel2.hasCountingSig_antitone
#print axioms HailProofs.Kernel2.fallStep_mono_alive
#print axioms HailProofs.Kernel2.fallStep_antitone_rev
#print axioms HailProofs.Kernel2.void_at_landing_never_resurrects
#print axioms HailProofs.Kernel2.fallIter_antitone_step
#print axioms HailProofs.Kernel2.fallen_never_resurrects_under_more_revocations
#print axioms HailProofs.Kernel2.fallIter_stabilizes_at_index
#print axioms HailProofs.Kernel2.fallIter_fixed_point
#print axioms HailProofs.Kernel2.surviving_self_sound
#print axioms HailProofs.Kernel2.unsigned_never_falls
#print axioms HailProofs.Kernel2.ordinary_void_never_resurrects
#print axioms HailProofs.Kernel2.ordinary_fallen_never_resurrects
#print axioms HailProofs.Kernel2.ordinary_surviving_has_live_backing
#print axioms HailProofs.Kernel2.direct_only_refuses_vouch_only
#print axioms HailProofs.Kernel2.direct_only_requires_direct_sig
#print axioms HailProofs.Kernel2.findUniquePre_length_lt
#print axioms HailProofs.Kernel2.findUniquePre_spec
#print axioms HailProofs.Kernel2.findUniquePre_none_of_two
#print axioms HailProofs.Kernel2.evalGovCommit_tie_blocks_all
#print axioms HailProofs.Kernel2.evalGovCommit_void_preTie_noninterference
#print axioms HailProofs.Kernel2.evalGovCommit_sound
#print axioms HailProofs.Kernel2.evalGovCommit_only_sees_suffix_after_winner
#print axioms HailProofs.Kernel2.recomputeNewestFirst_idem
#print axioms HailProofs.Kernel2.currentStanding_isAliveId
#print axioms HailProofs.Kernel2.stepSelfPass_preserves_inv
#print axioms HailProofs.Kernel2.runSelfPass_inv
#print axioms HailProofs.Kernel2.interleaved_dead_never_resurrects
#print axioms HailProofs.Kernel2.interleaved_alive_sound
#print axioms HailProofs.Kernel2.interleaved_currentStanding_sound
#print axioms HailProofs.Kernel2.interleaved_revoke_between_self_hails
#print axioms HailProofs.Kernel2.vouchSelect_empty_filers
#print axioms HailProofs.Kernel2.vouchSelect_zero_matches
#print axioms HailProofs.Kernel2.vouchSelect_two_distinct_void
#print axioms HailProofs.Kernel2.vouchSelect_sound
#print axioms HailProofs.Kernel2.vouchSelect_unique_filer_stands
#print axioms HailProofs.Kernel2.vouchSelect_singleton_equiv

-- Kernel 3 (Matters, until grants, DAG acyclicity)
#print axioms HailProofs.Kernel3.reachable_trans
#print axioms HailProofs.Kernel3.emptyStore_acyclic
#print axioms HailProofs.Kernel3.emptyStore_closed
#print axioms HailProofs.Kernel3.update_absent_noop
#print axioms HailProofs.Kernel3.validStep_monotone
#print axioms HailProofs.Kernel3.validTrace_monotone
#print axioms HailProofs.Kernel3.grant_no_until_always_in_force
#print axioms HailProofs.Kernel3.grant_absent_matter_not_in_force
#print axioms HailProofs.Kernel3.grant_never_revives_after_close
#print axioms HailProofs.Kernel3.star_extension_preserves_acyclic
#print axioms HailProofs.Kernel3.validStep_preserves_closed_and_acyclic
#print axioms HailProofs.Kernel3.validTrace_preserves_closed_and_acyclic
#print axioms HailProofs.Kernel3.replayMatters_from_empty_acyclic
#print axioms HailProofs.Kernel3.void_matter_hail_zero_effect

-- Kernel 4 (Asks, Decisions, One-Use Claims, Sessions, Usage)
#print axioms HailProofs.Kernel4.turnBefore_irrefl
#print axioms HailProofs.Kernel4.turnBefore_trans
#print axioms HailProofs.Kernel4.clash_symm
#print axioms HailProofs.Kernel4.clash_principal_away_back
#print axioms HailProofs.Kernel4.clash_session_end_use
#print axioms HailProofs.Kernel4.clash_room_same_bot
#print axioms HailProofs.Kernel4.thingsClash_symm
#print axioms HailProofs.Kernel4.close_tie_symmetric
#print axioms HailProofs.Kernel4.close_tie_void_noninterference
#print axioms HailProofs.Kernel4.expired_ask_no_decision
#print axioms HailProofs.Kernel4.withdrawn_ask_no_decision
#print axioms HailProofs.Kernel4.closed_ask_requires_supersedes
#print axioms HailProofs.Kernel4.claimed_once_decision_unusable
#print axioms HailProofs.Kernel4.lapsed_decision_unusable_and_unlifts
#print axioms HailProofs.Kernel4.standing_decision_never_expires
#print axioms HailProofs.Kernel4.emptyBotSessions_inv
#print axioms HailProofs.Kernel4.ended_session_never_restarts
#print axioms HailProofs.Kernel4.applyStart_preserves_inv
#print axioms HailProofs.Kernel4.applyClaim_preserves_inv
#print axioms HailProofs.Kernel4.applyRelease_preserves_inv
#print axioms HailProofs.Kernel4.applyEnd_preserves_inv
#print axioms HailProofs.Kernel4.applyGovTrim_sound
#print axioms HailProofs.Kernel4.applyGovTrim_zero_empty
#print axioms HailProofs.Kernel4.usageDelta_reset_iff
#print axioms HailProofs.Kernel4.usageDelta_cumulative_conservation
#print axioms HailProofs.Kernel4.usageDelta_delta_mode

-- Executable Oracle Refinement Proofs (Kind 2)
#print axioms HailProofs.OracleRefinement.oracle_computeSpent_iff_duplicate
#print axioms HailProofs.OracleRefinement.oracle_not_spent_readable_iff_holdsId
#print axioms HailProofs.OracleRefinement.oracle_spent_never_stops
#print axioms HailProofs.OracleRefinement.oracle_findStopIdx_before_no_stop
#print axioms HailProofs.OracleRefinement.oracle_findStopIdx_at_blocks_suffix
#print axioms HailProofs.OracleRefinement.oracle_judgeGovernance_none_validStep
#print axioms HailProofs.OracleRefinement.oracle_stepGovPass_preserves_inv
#print axioms HailProofs.OracleRefinement.oracle_runGovLoop_validChain
#print axioms HailProofs.OracleRefinement.oracle_runGovLoop_kind_constant
#print axioms HailProofs.OracleRefinement.oracle_unsigned_never_falls
#print axioms HailProofs.OracleRefinement.oracle_verdict_never_vouched
#print axioms HailProofs.OracleRefinement.oracle_vouch_two_filers_void
#print axioms HailProofs.OracleRefinement.oracle_vouch_unique_listed_filer_sound
#print axioms HailProofs.OracleRefinement.oracle_grantInForce_none_eq_kernel3
#print axioms HailProofs.OracleRefinement.oracle_grantInForce_some_eq_kernel3
#print axioms HailProofs.OracleRefinement.oracle_applyMatterDoes_absent_noop
#print axioms HailProofs.OracleRefinement.oracle_applyMatterDoes_monotone
#print axioms HailProofs.OracleRefinement.oracle_grant_never_revives_after_close
#print axioms HailProofs.OracleRefinement.oracle_claimed_decision_unusable
#print axioms HailProofs.OracleRefinement.oracle_lapsed_decision_unusable
#print axioms HailProofs.OracleRefinement.oracle_closed_terminal_ask_rejects_decision
#print axioms HailProofs.OracleRefinement.oracle_closeRival_some_of_clash
#print axioms HailProofs.OracleRefinement.oracle_fStartRoom_iff_lt_cap
#print axioms HailProofs.OracleRefinement.oracle_fStartRoom_false_at_cap

-- Constructive Non-Vacuity Witnesses (Kind 2, end-to-end Oracle.replay)
#print axioms HailProofs.OracleRefinement.witness_kernel1_duplicate_isolated
#print axioms HailProofs.OracleRefinement.witness_kernel2_govChain_live
#print axioms HailProofs.OracleRefinement.witness_kernel3_reopen_grant_dead
#print axioms HailProofs.OracleRefinement.witness_kernel3_cycle_refused
#print axioms HailProofs.OracleRefinement.witness_amendment_two_filers_void
#print axioms HailProofs.OracleRefinement.witness_kernel4_wilco_exclusive
#print axioms HailProofs.OracleRefinement.witness_kernel4_session_claim_exclusive
#print axioms HailProofs.OracleRefinement.witness_kernel4_usage_cumulative_and_reset

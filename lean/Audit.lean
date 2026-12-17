/-
Axiom audit for the Lean verification project.

Every declaration below should depend only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorryAx` and no
project-specific axioms.
-/
module

public import FunctionFieldBSD

#print axioms FunctionFieldBSD.b2_eq_fourteen
#print axioms FunctionFieldBSD.discr_mod_two
#print axioms FunctionFieldBSD.discr_mod_three
#print axioms FunctionFieldBSD.no_prime_dvd_unit
#print axioms FunctionFieldBSD.det_gramLambda
#print axioms FunctionFieldBSD.signature_lambda
#print axioms FunctionFieldBSD.sigPos_prod
#print axioms FunctionFieldBSD.signature_complement
#print axioms FunctionFieldBSD.det_schur_unimodular
#print axioms FunctionFieldBSD.orth_complement_lambda_unimodular
#print axioms FunctionFieldBSD.isClosed_eq_top_of_upperSemicont
#print axioms FunctionFieldBSD.exists_point_of_codim_bounds
#print axioms FunctionFieldBSD.exists_uniform_bound
#print axioms FunctionFieldBSD.no_uniform_multisection_bound
#print axioms FunctionFieldBSD.weight_one_cannot_be_trivial
#print axioms FunctionFieldBSD.eq_top_of_finrank_eq_of_submodule
#print axioms FunctionFieldBSD.fromBlocks_mulVec_orthEmbed
#print axioms FunctionFieldBSD.mem_orthogonal_complement_iff
#print axioms FunctionFieldBSD.gram_orthEmbed
#print axioms FunctionFieldBSD.paper23_lambda_perp_unimodular
#print axioms FunctionFieldBSD.paper1_period_index_contradiction
#print axioms FunctionFieldBSD.paper2_exceptional_locus_avoided
#print axioms FunctionFieldBSD.paper3_k3_data_replacements
#print axioms FunctionFieldBSD.paper3_rank_twelve_clifford_package
#print axioms FunctionFieldBSD.ConditionalSkeleton.paper1_torsor_supersingular
#print axioms FunctionFieldBSD.ConditionalSkeleton.paper1_main
#print axioms FunctionFieldBSD.ConditionalSkeleton.paper1_bsd
#print axioms FunctionFieldBSD.ConditionalSkeleton.paper2_codim_bound
#print axioms FunctionFieldBSD.ConditionalSkeleton.paper2_codim_M
#print axioms FunctionFieldBSD.ConditionalSkeleton.paper2_main
#print axioms FunctionFieldBSD.ConditionalSkeleton.paper3_main
#print axioms FunctionFieldBSD.ConditionalSkeleton.paper3_bsd
#print axioms FunctionFieldBSD.ConditionalOnOutside.paper1_main_outside_local
#print axioms FunctionFieldBSD.ConditionalOnOutside.paper1_bsd_outside_local
#print axioms FunctionFieldBSD.ConditionalOnOutside.paper2_codim_M_outside_local
#print axioms FunctionFieldBSD.ConditionalOnOutside.paper2_main_outside_local

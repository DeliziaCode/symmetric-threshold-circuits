import SymmetricThresholdCircuits.TheoremA
import SymmetricThresholdCircuits.ExplicitIsolatedCircuit
import SymmetricThresholdCircuits.Guards
import SymmetricThresholdCircuits.TheoremB
import SymmetricThresholdCircuits.QuarterGateBound
import SymmetricThresholdCircuits.SmallIndex
import SymmetricThresholdCircuits.FourBlockOrbit
import SymmetricThresholdCircuits.CopyCountParity
import SymmetricThresholdCircuits.SparseOddMain
import SymmetricThresholdCircuits.BisectionCube
import SymmetricThresholdCircuits.IsolatedVertexParityBound
import SymmetricThresholdCircuits.TriangleParityBound
import SymmetricThresholdCircuits.MainGate
import SymmetricThresholdCircuits.GateBoundsBeyondQuarter
import SymmetricThresholdCircuits.PrimitiveTenTwelveConsequences
import SymmetricThresholdCircuits.BochertFree

/-! Axiom report. Every item must show only
`propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, no added axiom). -/

open SymmetricThresholdCircuits

#print axioms theoremA_ISO
#print axioms theoremA_TRI
#print axioms theoremA_COMP
#print axioms theoremA_ISO_hyps_satisfiable
#print axioms theoremA_of_family
#print axioms lemma2
#print axioms lemmaA2
#print axioms lemma4
#print axioms hard_ecount
#print axioms hard_iso
#print axioms hard_tri
#print axioms hard_comp
#print axioms no_low_degree_parity
#print axioms Circuit.L_eq_avg
#print axioms Circuit.orbit_ncard_le

-- Guards, gate bounds
#print axioms theoremA_TRI_hyps_satisfiable
#print axioms theoremA_COMP_hyps_satisfiable
#print axioms exists_symmetric_circuit
#print axioms lemma3_i
#print axioms small_orbit_support
#print axioms choose_le_card_orbF_mul
#print axioms isSupport_compl_class
#print axioms exists_indep
#print axioms theoremB_of_family
#print axioms theoremB_numeric
#print axioms theoremB_ISO
#print axioms theoremB_TRI
#print axioms theoremB_COMP
#print axioms theoremB_lin_ISO
#print axioms theoremB_lin_TRI
#print axioms theoremB_lin_COMP
#print axioms smallIndex_quarter
#print axioms exists_support_of_alt
#print axioms theoremBprime_of_family
#print axioms theoremBprime_ISO
#print axioms theoremBprime_TRI
#print axioms theoremBprime_COMP
#print axioms theoremBprime_ISO_of_smallIndex
#print axioms theoremBprime_TRI_of_smallIndex
#print axioms theoremBprime_COMP_of_smallIndex
#print axioms Lax461425Proofs.DM.dm_main
#print axioms core_small
#print axioms dm_general
#print axioms coreOK_of_lax
#print axioms coreOK_small
#print axioms smallIndex_quarter_ge13
#print axioms smallIndex_quarter_9to12
#print axioms smallIndex_quarter_all
#print axioms theoremBprime_ISO_all
#print axioms theoremBprime_TRI_all
#print axioms theoremBprime_COMP_all

-- Orbit bound for blocks of four vertices
#print axioms ps4b_ISO
#print axioms ps4b_TRI
#print axioms ps4b_COMP
#print axioms ps4b_size_ISO
#print axioms ps4b_size_TRI
#print axioms ps4b_size_COMP
#print axioms ps4b_ISO_general
#print axioms ps4b_TRI_general
#print axioms ps4b_COMP_general
#print axioms ps4b_of_family
#print axioms sq_mem_of_index_le
#print axioms exists_block
#print axioms dot_hardR_eq
#print axioms tot_gate
#print axioms f_Gx

-- support results and the main gate bound
#print axioms SymmetricThresholdCircuits.cstar
#print axioms SymmetricThresholdCircuits.le_cstar
#print axioms SymmetricThresholdCircuits.cstar_lower
#print axioms SymmetricThresholdCircuits.support_gt_of_fooling
#print axioms SymmetricThresholdCircuits.succ_le_cstar_of_fooling
#print axioms SymmetricThresholdCircuits.cube_orth
#print axioms SymmetricThresholdCircuits.cube_fooling
#print axioms SymmetricThresholdCircuits.Move.ecount_eq
#print axioms SymmetricThresholdCircuits.Move.isoCount_add_one
#print axioms SymmetricThresholdCircuits.levelOK_ISO_half
#print axioms SymmetricThresholdCircuits.cstar_ISO_le
#print axioms SymmetricThresholdCircuits.circ4_computes
#print axioms SymmetricThresholdCircuits.levelOK_ISO_four
#print axioms SymmetricThresholdCircuits.cyc_move
#print axioms SymmetricThresholdCircuits.iso_support_lower
#print axioms SymmetricThresholdCircuits.thmK2a_circuits
#print axioms SymmetricThresholdCircuits.thmK2a
#print axioms SymmetricThresholdCircuits.thmK2a_four_circuits
#print axioms SymmetricThresholdCircuits.thmK2a_four
#print axioms SymmetricThresholdCircuits.triCount_dsum
#print axioms SymmetricThresholdCircuits.orth_dsum
#print axioms SymmetricThresholdCircuits.push_fooling
#print axioms SymmetricThresholdCircuits.lemmaP_parity
#print axioms SymmetricThresholdCircuits.pad_parity
#print axioms SymmetricThresholdCircuits.triBase_four
#print axioms SymmetricThresholdCircuits.thmE3_fooling
#print axioms SymmetricThresholdCircuits.thmE3_circuits
#print axioms SymmetricThresholdCircuits.thmE3
#print axioms SymmetricThresholdCircuits.thmE3_half
#print axioms SymmetricThresholdCircuits.thmE3_linear
#print axioms SymmetricThresholdCircuits.thmC_of_fooling
#print axioms SymmetricThresholdCircuits.num_reduce
#print axioms SymmetricThresholdCircuits.num_orbits
#print axioms SymmetricThresholdCircuits.num_block
#print axioms SymmetricThresholdCircuits.hQ_small
#print axioms SymmetricThresholdCircuits.hQ
#print axioms SymmetricThresholdCircuits.num_base
#print axioms SymmetricThresholdCircuits.c3
#print axioms SymmetricThresholdCircuits.imprim_step
#print axioms SymmetricThresholdCircuits.imprim_base3
#print axioms SymmetricThresholdCircuits.imprim3
#print axioms SymmetricThresholdCircuits.four_pow_le_factorial
#print axioms SymmetricThresholdCircuits.choose_le_half_factorial
#print axioms SymmetricThresholdCircuits.choose_le_half_factorial_quarter
#print axioms SymmetricThresholdCircuits.imprim_card_le_block
#print axioms SymmetricThresholdCircuits.core_any
#print axioms SymmetricThresholdCircuits.mem_stab_set_iff
#print axioms SymmetricThresholdCircuits.card_stab_set
#print axioms SymmetricThresholdCircuits.card_eq_two_mul_inf
#print axioms SymmetricThresholdCircuits.bisection_group
#print axioms SymmetricThresholdCircuits.theoremM
#print axioms SymmetricThresholdCircuits.exists_swapper
#print axioms SymmetricThresholdCircuits.bisection_of_W
#print axioms SymmetricThresholdCircuits.bisection_fix_iff
#print axioms SymmetricThresholdCircuits.bisection_orbit
#print axioms SymmetricThresholdCircuits.bisection_support
#print axioms SymmetricThresholdCircuits.not_bisection_of_support
#print axioms SymmetricThresholdCircuits.stab_cases
#print axioms SymmetricThresholdCircuits.orbit_bound_O
#print axioms SymmetricThresholdCircuits.corM1
#print axioms SymmetricThresholdCircuits.corM2
#print axioms SymmetricThresholdCircuits.corM3
#print axioms SymmetricThresholdCircuits.lemB2
#print axioms SymmetricThresholdCircuits.gate_bound_of_vector
#print axioms SymmetricThresholdCircuits.gate_bound_of_strict
#print axioms SymmetricThresholdCircuits.gate_bound_odd
#print axioms SymmetricThresholdCircuits.mainGate_ISO_odd
#print axioms SymmetricThresholdCircuits.mainGate_ISO
#print axioms SymmetricThresholdCircuits.mainGate_TRI
#print axioms SymmetricThresholdCircuits.mainGate_COMP

-- Theorem E1
#print axioms SymmetricThresholdCircuits.EG_adj
#print axioms SymmetricThresholdCircuits.dot_EG
#print axioms SymmetricThresholdCircuits.EG_move
#print axioms SymmetricThresholdCircuits.host_inj
#print axioms SymmetricThresholdCircuits.e1_move
#print axioms SymmetricThresholdCircuits.e1_flip
#print axioms SymmetricThresholdCircuits.e1_ecount
#print axioms SymmetricThresholdCircuits.e1_iso
#print axioms SymmetricThresholdCircuits.bval_tog
#print axioms SymmetricThresholdCircuits.bval_tog3
#print axioms SymmetricThresholdCircuits.cube_bisection
#print axioms SymmetricThresholdCircuits.perm_sum_zero
#print axioms SymmetricThresholdCircuits.gate_bisection
#print axioms SymmetricThresholdCircuits.bisection_cube
#print axioms SymmetricThresholdCircuits.thmE1_circuits
#print axioms SymmetricThresholdCircuits.e1Input
#print axioms SymmetricThresholdCircuits.mainGate_ISO_all
#print axioms SymmetricThresholdCircuits.mainGate_ISO_uncond

-- E6, X1, H2
#print axioms thmE6
#print axioms thmE6_circuits
#print axioms thmE6_fooling
#print axioms fool_base
#print axioms sF_dsum
#print axioms sF_smul
#print axioms sF_self
#print axioms exists_deg_two
#print axioms thmX1
#print axioms thmX1_circuits
#print axioms thmX1_slice
#print axioms thmX1_slice_nuOdd
#print axioms cstarSlice_nuOdd
#print axioms cstarSlice_SPO_above
#print axioms levelOK_SPO_le
#print axioms cstar_SPO_le
#print axioms spoCircuit_computes
#print axioms spoT_sign
#print axioms spo_support_lower
#print axioms support_gt_of_fooling_slice
#print axioms cyc_ecount_empty
#print axioms thmH2_support
#print axioms thmH2_gates
#print axioms thmH2_log
#print axioms log_hyps

-- Orbit-range and primitive-group declarations
#print axioms clean_of_quarter
#print axioms const_of_two_pretransitive
#print axioms e6gates_of_M2
#print axioms exists_conj_mem_of_not_dvd_index
#print axioms gates_of_support_half
#print axioms lemB2_ge10
#print axioms mainGate_COMP_ge10
#print axioms mainGate_ISO_ge10
#print axioms mainGate_TRI_ge10
#print axioms orbit_bound_O_ge10
#print axioms orbit_bound_half
#print axioms orbit_nine_or_threeCycle
#print axioms prim1012_10_12
#print axioms prim1012_ten
#print axioms prim1012_twelve
#print axioms primOK_of_ge10
#print axioms prim_orbit_ge_ten
#print axioms prim_orbit_ge_twelve
#print axioms prime_dvd_index_of_nonconst
#print axioms sixhundredthirty_dvd_index
#print axioms thmH2_gates_half
#print axioms thmH2_gates_half_any
#print axioms thmH2_gates_half_clean
#print axioms thmH2_gates_half_ge10
#print axioms thmH2_gates_half_odd
#print axioms thmH2_gates_n9
#print axioms thmH2_log_half
#print axioms twentythreehundredten_dvd_index
#print axioms two_pretransitive_of_orbit_nine
#print axioms two_pretransitive_of_prime_cycle
#print axioms factorial_le_index_of_no_threeCycle
#print axioms bochert_index
#print axioms bochert_fact
#print axioms primorial_dvd_index_of_nonconst
#print axioms primorial_le_orbit_of_nonconst
#print axioms prim1012_of_primorial
#print axioms primorial_eight
#print axioms primorial_thirteen
#print axioms prim_orbit_ge_nine
#print axioms prim_orbit_ge_fourteen
#print axioms b3_prim_fourteen
#print axioms prim1012_nine
#print axioms prim1012_fourteen

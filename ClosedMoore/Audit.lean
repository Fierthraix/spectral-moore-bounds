module

import SpectralInterval
import SharpSpacing
import TestsOnly
import GeneralBlock
import GeneralDet
import GeneralIncidence
import GeneralObstruction
import GeneralResidue
import GeneralSplit
import GeneralQuotientStack
import ExtraDet
import GeneralRigidity
import Certify
import Paired
import Closed0030
import Closed0230
import Closed0422
import Closed0614
import Closed0762
import Closed0854
import Closed1034
import Closed1194
import Closed1302
import Closed1554
import Closed1722
import Closed1914
import ClosedIntervals
import PlaneSpectrum
import OddFamily
import OddExtra
import OddLarge
import PairEven
import PairMixed
import PairFinal
import Maxima
import ClassMatrix
import Semiplane
import SplitThirty
import BlockIncidence
import RankLift
import Isotropic
import Augment
import QuotientDet
import DegreeResidue
import Thirty
import Rigidity30
import SecondOrdered
import EigenJump

#print axioms AffineMoore.line
#print axioms AffineMoore.connected
#print axioms AffineMoore.left_sum
#print axioms AffineMoore.right_sum
#print axioms AffineMoore.regular
#print axioms AffineMoore.fiber
#print axioms AffineMoore.twice
#print axioms AffineMoore.kill
#print axioms AffineMoore.eigen_bound
#print axioms MooreGap.max_row
#print axioms MooreGap.shift_cutoff
#print axioms MooreGap.extreme
#print axioms MooreGap.dichotomy
#print axioms MooreGap.limit_eq
#print axioms MooreGap.moore_gap
#print axioms MooreGap.degree_57
#print axioms MooreGap.reg_const
#print axioms MooreGap.reg_sum
#print axioms MooreGap.ones_mul
#print axioms MooreGap.shift_symm
#print axioms MooreGap.regular_defect
#print axioms MooreGap.reg_graph
#print axioms MooreGap.defect_diag
#print axioms MooreGap.off_defect
#print axioms MooreGap.edge_nonneg
#print axioms MooreGap.integral_abs
#print axioms MooreGap.resolution
#print axioms MooreGap.moment
#print axioms MooreGap.principal
#print axioms MooreGap.defect_vec
#print axioms MooreGap.next_vec
#print axioms MooreGap.vec_ne_zero
#print axioms MooreGap.family_gap
#print axioms MooreGap.sign
#print axioms MooreGap.strict_sign
#print axioms MooreGap.spectrum_sum
#print axioms MooreGap.diag_bound
#print axioms MooreGap.row_bound
#print axioms ProjectiveMoore.hit_swap
#print axioms ProjectiveMoore.link
#print axioms ProjectiveMoore.joined
#print axioms ProjectiveMoore.total
#print axioms ProjectiveMoore.T_square
#print axioms ProjectiveMoore.T_total
#print axioms ProjectiveMoore.T_hom
#print axioms ProjectiveMoore.T_formula
#print axioms ProjectiveMoore.block_left
#print axioms ProjectiveMoore.block_right
#print axioms ProjectiveMoore.T_one
#print axioms ProjectiveMoore.graph_regular
#print axioms ProjectiveMoore.no_high
#print axioms ProjectiveMoore.graph_spectrum
#print axioms SharpMoore.total_u
#print axioms SharpMoore.twin_unique
#print axioms SharpMoore.below
#print axioms SharpMoore.below_order
#print axioms SharpMoore.twin_same
#print axioms SharpMoore.twin_iff
#print axioms SharpMoore.twin_out
#print axioms SharpMoore.class_size
#print axioms SharpMoore.common_or_class
#print axioms SharpMoore.same_odd
#print axioms SharpMoore.class_dvd
#print axioms SharpMoore.defect
#print axioms SharpMoore.order_spectrum
#print axioms SharpMoore.old_common
#print axioms SharpMoore.new_common
#print axioms SharpMoore.old_through
#print axioms SharpMoore.completed_unique
#print axioms SharpMoore.old_size
#print axioms SharpMoore.completed_blocks
#print axioms SharpMoore.projective_blocks
#print axioms SharpMoore.affine_completion
#print axioms SharpMoore.psd
#print axioms SharpMoore.pair_symm
#print axioms SharpMoore.positive
#print axioms SharpMoore.null
#print axioms SharpMoore.cs
#print axioms SharpMoore.expand
#print axioms SharpMoore.expand_r
#print axioms SharpMoore.cap_bound
#print axioms SharpMoore.diag_le
#print axioms SharpMoore.diag_sub
#print axioms SharpMoore.edge_zero
#print axioms SharpMoore.diag_eq
#print axioms SharpMoore.strong_edge
#print axioms SharpMoore.opposite
#print axioms SharpMoore.no_square
#print axioms SharpMoore.dist_two
#print axioms SharpMoore.rsymm
#print axioms SharpMoore.adj_common
#print axioms SharpMoore.m_apply
#print axioms SharpMoore.mu
#print axioms SharpMoore.u_dot
#print axioms SharpMoore.D_eq
#print axioms SharpMoore.dsymm
#print axioms SharpMoore.dupper
#print axioms SharpMoore.path_one
#print axioms SharpMoore.path_two
#print axioms SharpMoore.edge_sum
#print axioms SharpMoore.count_final
#print axioms SharpMoore.square_root_order
#print axioms SharpMoore.five_count
#print axioms SharpMoore.five
#print axioms SharpMoore.mark_dot
#print axioms SharpMoore.mark_bound
#print axioms SharpMoore.outside_pair
#print axioms SharpMoore.edge_bound
#print axioms SharpMoore.outside_small
#print axioms SharpMoore.outside_bound
#print axioms SharpMoore.overlap_bound
#print axioms SharpMoore.overlap_further
#print axioms SharpMoore.size_floor
#print axioms SharpMoore.seven_count
#print axioms SharpMoore.shell_path
#print axioms SharpMoore.ball_path
#print axioms SharpMoore.separated
#print axioms SharpMoore.seven
#print axioms SharpMoore.mem_shell
#print axioms SharpMoore.self_out
#print axioms SharpMoore.shell_size
#print axioms SharpMoore.ball_size
#print axioms SharpMoore.inter_size
#print axioms SharpMoore.self_twin
#print axioms SharpMoore.side_free
#print axioms SharpMoore.even_count
#print axioms SharpMoore.side_size
#print axioms SharpMoore.flip_side
#print axioms SharpMoore.flip_three
#print axioms SharpMoore.shell_even
#print axioms SharpMoore.layers
#print axioms SharpMoore.discrete_gap
#print axioms SharpMoore.second_step
#print axioms SharpMoore.summed_step
#print axioms SharpMoore.three_squares
#print axioms SharpMoore.near_spectrum
#print axioms SharpMoore.odd_path
#print axioms SharpMoore.odd_free
#print axioms SharpMoore.twin_eq
#print axioms SharpMoore.twin_R
#print axioms SharpMoore.twin_free
#print axioms SharpMoore.twin_count
#print axioms SharpMoore.odd_count
#print axioms ProjectiveMoore.projective_lower
#print axioms ProjectiveMoore.projective_power
#print axioms ProjectiveMoore.spectral_interval
#print axioms ProjectiveMoore.degree_seventeen
#print axioms AffineMoore.field_example
#print axioms AffineMoore.prime_power_lower
#print axioms AffineMoore.universal_upper
#print axioms AffineMoore.spectral_moore_5_1
#print axioms SharpMoore.slots_right
#print axioms SharpMoore.slots_gram
#print axioms SharpMoore.slots_total
#print axioms SharpMoore.slots_uniform
#print axioms SharpMoore.Data30.align₁
#print axioms SharpMoore.Data30.align₂
#print axioms SharpMoore.Data30.quotient
#print axioms SharpMoore.align_from_gram
#print axioms SharpMoore.both_halves
#print axioms SharpMoore.opposite_side
#print axioms SharpMoore.same_class_side
#print axioms SharpMoore.opposite_adj
#print axioms SharpMoore.class_labels
#print axioms SharpMoore.links_flip
#print axioms SharpMoore.link_dot
#print axioms SharpMoore.link_sum
#print axioms SharpMoore.link_gram
#print axioms SharpMoore.configuration
#print axioms SharpMoore.kernel_lift
#print axioms SharpMoore.stack_kernel_lift
#print axioms SharpMoore.stack_rank_bound
#print axioms SharpMoore.stack_rank_lift
#print axioms SharpMoore.adapted_half_basis
#print axioms SharpMoore.half_block_det
#print axioms SharpMoore.isotropic_square
#print axioms SharpMoore.stacked_square
#print axioms SharpMoore.projected_square
#print axioms SharpMoore.det_ones_add
#print axioms SharpMoore.det_ones_sub
#print axioms SharpMoore.quotient_test
#print axioms SharpMoore.quotient_excludes
#print axioms SharpMoore.Data30.residue_tests
#print axioms SharpMoore.residue_excludes
#print axioms SharpMoore.order_thirty
#print axioms SharpMoore.thirty_closed
#print axioms SharpMoore.thirty_maximum
#print axioms SharpMoore.half_join
#print axioms SharpMoore.projective_design_thirty
#print axioms SharpMoore.extremizer_thirty
#print axioms SharpMoore.ProjectiveDesign29.outside
#print axioms SharpMoore.ProjectiveDesign29.triangle
#print axioms SharpMoore.ProjectiveDesign29.plane_order
#print axioms SharpMoore.extremizer_plane_thirty
#print axioms SharpMoore.ProjectiveDesign29.plane
#print axioms SharpMoore.high_sum
#print axioms SharpMoore.high_unique
#print axioms SharpMoore.basis_support
#print axioms SharpMoore.basis_line
#print axioms SharpMoore.above_cutoff
#print axioms SharpMoore.second_iff_sorted
#print axioms SharpMoore.upper_regular
#print axioms SharpMoore.adjHermitian
#print axioms SharpMoore.ordered_eq
#print axioms SharpMoore.thirty_ordered
#print axioms SharpMoore.square_column
#print axioms SharpMoore.singleton_lower
#print axioms SharpMoore.singleton_upper
#print axioms SharpMoore.eigen_jump
#print axioms SharpMoore.below_projective
#print axioms SharpMoore.thirty_exact
#print axioms SharpMoore.General.Incidence
#print axioms SharpMoore.General.Incidence.swap
#print axioms SharpMoore.General.Incidence.Q
#print axioms SharpMoore.General.Incidence.align₁
#print axioms SharpMoore.General.Incidence.align₂
#print axioms SharpMoore.General.Incidence.quotient
#print axioms SharpMoore.General.align_from_gram
#print axioms SharpMoore.General.Half
#print axioms SharpMoore.General.both_halves
#print axioms SharpMoore.General.opposite_side
#print axioms SharpMoore.General.same_class_side
#print axioms SharpMoore.General.opposite_adj
#print axioms SharpMoore.General.class_labels
#print axioms SharpMoore.General.links
#print axioms SharpMoore.General.links_flip
#print axioms SharpMoore.General.link_dot
#print axioms SharpMoore.General.link_sum
#print axioms SharpMoore.General.link_gram
#print axioms SharpMoore.General.configuration
#print axioms SharpMoore.General.det_ones_add
#print axioms SharpMoore.General.det_ones_sub
#print axioms SharpMoore.General.det_constant_add
#print axioms SharpMoore.General.Incidence.quotient_square
#print axioms SharpMoore.General.Incidence.swap_quotient
#print axioms SharpMoore.General.Incidence.quotient_gram
#print axioms SharpMoore.General.Incidence.quotient_commutes
#print axioms SharpMoore.General.Incidence.quotient_total
#print axioms SharpMoore.General.Incidence.stack_gram
#print axioms SharpMoore.General.Incidence.quotient_choose
#print axioms SharpMoore.General.Incidence.quotient_stack
#print axioms SharpMoore.General.Tests
#print axioms SharpMoore.General.Incidence.residue_tests
#print axioms SharpMoore.General.Incidence.tests
#print axioms SharpMoore.General.near_tests
#print axioms SharpMoore.General.large_tests
#print axioms SharpMoore.General.order_bound
#print axioms SharpMoore.General.det_scalar_add_mul
#print axioms SharpMoore.General.Incidence.incidence_square
#print axioms SharpMoore.General.ProjectiveDesign
#print axioms SharpMoore.General.half_join
#print axioms SharpMoore.General.projective_design
#print axioms SharpMoore.General.extremizer
#print axioms SharpMoore.General.ProjectiveDesign.incidence
#print axioms SharpMoore.General.ProjectiveDesign.outside
#print axioms SharpMoore.General.ProjectiveDesign.triangle
#print axioms SharpMoore.General.ProjectiveDesign.plane
#print axioms SharpMoore.General.ProjectiveDesign.plane_order
#print axioms SharpMoore.General.extremizer_plane
#print axioms SharpMoore.General.Tests.residue
#print axioms SharpMoore.General.Tests.quotient
#print axioms SharpMoore.General.Tests.quotient_stack
#print axioms SharpMoore.General.Tests.incidence
#print axioms SharpMoore.General.Tests.incidence_rat
#print axioms SharpMoore.General.Tests.quotient_rat
#print axioms SharpMoore.General.ProjectiveDesign.dual
#print axioms SharpMoore.General.ProjectiveDesign.order_eq
#print axioms SharpMoore.General.ProjectiveDesign.sides
#print axioms SharpMoore.General.ProjectiveDesign.across_point
#print axioms SharpMoore.General.ProjectiveDesign.column_square
#print axioms SharpMoore.General.ProjectiveDesign.reachable_same
#print axioms SharpMoore.General.ProjectiveDesign.reachable_point
#print axioms SharpMoore.General.ProjectiveDesign.connected
#print axioms SharpMoore.General.ProjectiveDesign.column_total
#print axioms SharpMoore.General.ProjectiveDesign.positive_sum
#print axioms SharpMoore.General.ProjectiveDesign.square_apply
#print axioms SharpMoore.General.ProjectiveDesign.second_upper
#print axioms SharpMoore.General.ProjectiveDesign.second_lower
#print axioms SharpMoore.General.ProjectiveDesign.exact_cutoff
#print axioms SharpMoore.General.design_iff
#print axioms SharpMoore.General.fastPow_eq
#print axioms SharpMoore.General.reject
#print axioms SharpMoore.General.complete_plateau
#print axioms SharpMoore.General.strip_square
#print axioms SharpMoore.General.paired_divisors
#print axioms SharpMoore.General.odd_quotient
#print axioms SharpMoore.General.paired_prime
#print axioms SharpMoore.General.exclude_30
#print axioms SharpMoore.General.degree_30
#print axioms SharpMoore.General.exclude_129
#print axioms SharpMoore.General.degree_129
#print axioms SharpMoore.General.exclude_138
#print axioms SharpMoore.General.degree_138
#print axioms SharpMoore.General.exclude_174
#print axioms SharpMoore.General.degree_174
#print axioms SharpMoore.General.exclude_182
#print axioms SharpMoore.General.degree_182
#print axioms SharpMoore.General.exclude_230
#print axioms SharpMoore.General.degree_230
#print axioms SharpMoore.General.exclude_278
#print axioms SharpMoore.General.degree_278
#print axioms SharpMoore.General.exclude_282
#print axioms SharpMoore.General.degree_282
#print axioms SharpMoore.General.exclude_318
#print axioms SharpMoore.General.degree_318
#print axioms SharpMoore.General.exclude_374
#print axioms SharpMoore.General.degree_374
#print axioms SharpMoore.General.exclude_422
#print axioms SharpMoore.General.degree_422
#print axioms SharpMoore.General.exclude_434
#print axioms SharpMoore.General.degree_434
#print axioms SharpMoore.General.exclude_462
#print axioms SharpMoore.General.degree_462
#print axioms SharpMoore.General.exclude_510
#print axioms SharpMoore.General.degree_510
#print axioms SharpMoore.General.exclude_602
#print axioms SharpMoore.General.degree_602
#print axioms SharpMoore.General.exclude_614
#print axioms SharpMoore.General.degree_614
#print axioms SharpMoore.General.exclude_618
#print axioms SharpMoore.General.degree_618
#print axioms SharpMoore.General.exclude_654
#print axioms SharpMoore.General.degree_654
#print axioms SharpMoore.General.exclude_662
#print axioms SharpMoore.General.degree_662
#print axioms SharpMoore.General.exclude_758
#print axioms SharpMoore.General.degree_758
#print axioms SharpMoore.General.exclude_762
#print axioms SharpMoore.General.degree_762
#print axioms SharpMoore.General.exclude_770
#print axioms SharpMoore.General.degree_770
#print axioms SharpMoore.General.exclude_798
#print axioms SharpMoore.General.degree_798
#print axioms SharpMoore.General.exclude_822
#print axioms SharpMoore.General.degree_822
#print axioms SharpMoore.General.exclude_830
#print axioms SharpMoore.General.degree_830
#print axioms SharpMoore.General.exclude_854
#print axioms SharpMoore.General.degree_854
#print axioms SharpMoore.General.exclude_858
#print axioms SharpMoore.General.degree_858
#print axioms SharpMoore.General.exclude_938
#print axioms SharpMoore.General.degree_938
#print axioms SharpMoore.General.exclude_942
#print axioms SharpMoore.General.degree_942
#print axioms SharpMoore.General.exclude_998
#print axioms SharpMoore.General.degree_998
#print axioms SharpMoore.General.exclude_1034
#print axioms SharpMoore.General.degree_1034
#print axioms SharpMoore.General.exclude_1070
#print axioms SharpMoore.General.degree_1070
#print axioms SharpMoore.General.exclude_1094
#print axioms SharpMoore.General.degree_1094
#print axioms SharpMoore.General.exclude_1118
#print axioms SharpMoore.General.degree_1118
#print axioms SharpMoore.General.exclude_1182
#print axioms SharpMoore.General.degree_1182
#print axioms SharpMoore.General.exclude_1194
#print axioms SharpMoore.General.degree_1194
#print axioms SharpMoore.General.exclude_1218
#print axioms SharpMoore.General.degree_1218
#print axioms SharpMoore.General.exclude_1230
#print axioms SharpMoore.General.degree_1230
#print axioms SharpMoore.General.exclude_1238
#print axioms SharpMoore.General.degree_1238
#print axioms SharpMoore.General.exclude_1290
#print axioms SharpMoore.General.degree_1290
#print axioms SharpMoore.General.exclude_1302
#print axioms SharpMoore.General.degree_1302
#print axioms SharpMoore.General.exclude_1374
#print axioms SharpMoore.General.degree_1374
#print axioms SharpMoore.General.exclude_1382
#print axioms SharpMoore.General.degree_1382
#print axioms SharpMoore.General.exclude_1410
#print axioms SharpMoore.General.degree_1410
#print axioms SharpMoore.General.exclude_1494
#print axioms SharpMoore.General.degree_1494
#print axioms SharpMoore.General.exclude_1554
#print axioms SharpMoore.General.degree_1554
#print axioms SharpMoore.General.exclude_1614
#print axioms SharpMoore.General.degree_1614
#print axioms SharpMoore.General.exclude_1622
#print axioms SharpMoore.General.degree_1622
#print axioms SharpMoore.General.exclude_1670
#print axioms SharpMoore.General.degree_1670
#print axioms SharpMoore.General.exclude_1710
#print axioms SharpMoore.General.degree_1710
#print axioms SharpMoore.General.exclude_1722
#print axioms SharpMoore.General.degree_1722
#print axioms SharpMoore.General.exclude_1742
#print axioms SharpMoore.General.degree_1742
#print axioms SharpMoore.General.exclude_1790
#print axioms SharpMoore.General.degree_1790
#print axioms SharpMoore.General.exclude_1878
#print axioms SharpMoore.General.degree_1878
#print axioms SharpMoore.General.exclude_1902
#print axioms SharpMoore.General.degree_1902
#print axioms SharpMoore.General.exclude_1914
#print axioms SharpMoore.General.degree_1914
#print axioms SharpMoore.General.exclude_1974
#print axioms SharpMoore.General.degree_1974
#print axioms SharpMoore.General.exclude_2030
#print axioms SharpMoore.General.degree_2030
#print axioms SharpMoore.General.closed_intervals
#print axioms SharpMoore.General.OddFamily.excluded
#print axioms SharpMoore.General.OddFamily.plateau
#print axioms SharpMoore.General.OddFamily.degree129
#print axioms SharpMoore.General.OddFamily.degree8193
#print axioms SharpMoore.General.OddFamily.degree524289
#print axioms SharpMoore.General.OddFamily.degree2147483649
#print axioms SharpMoore.General.OddExtra.excluded
#print axioms SharpMoore.General.OddExtra.plateau
#print axioms SharpMoore.General.OddExtra.prime2932031007403
#print axioms SharpMoore.General.OddExtra.degree8796093022209
#print axioms SharpMoore.General.OddFamily.degree2305843009213693953
#print axioms SharpMoore.General.OddFamily.degree604462909807314587353089
#print axioms SharpMoore.General.even_exclusions
#print axioms SharpMoore.General.mixed_exclusions
#print axioms SharpMoore.General.all_classes
#print axioms SharpMoore.General.remaining_exclusions
#print axioms SharpMoore.General.two_prime_factors
#print axioms SharpMoore.General.thirty_symbolic
#print axioms SharpMoore.General.sorted_eq
#print axioms SharpMoore.General.sorted_plateau
#print axioms SharpMoore.General.equality_iff
#print axioms SharpMoore.General.count_verified
#print axioms SharpMoore.General.verified_plateau
#print axioms SharpMoore.General.verified_maxima
#print axioms SharpMoore.General.verified_endpoints

module

import ArtinDefs
import ArtinValue
import Artin509
import MooreScalar
import MooreMatrix
import MooreMoment
import MooreWeights
import MooreGap
import SharpForm
import SharpLocal
import SharpGirth
import SharpShell
import SharpOverlap
import SharpOdd
import SharpSeven
import SharpTwins
import SharpMoore
import SharpBelow
import SharpSides
import SharpClasses
import SharpCompletion
import AffinePlaneBound
import ProjectivePlane
import SpectralMaximum
import SpectralInterval
import PlaneEdges
import Parallel
import LiftSpectrum
import PlaneDeletion
import TestsOnly
import OddException
import Admissible
import BoundaryAP
import BoundaryVariance
import SharpSpectrum
import SharpSpacing
import ClassMatrix
import GeneralIncidence
import GeneralSplit
import GeneralBlock
import RankLift
import Isotropic
import Augment
import GeneralDet
import ExtraDet
import GeneralQuotientStack
import GeneralResidue
import GeneralObstruction
import Semiplane
import SplitThirty
import BlockIncidence
import QuotientDet
import DegreeResidue
import Thirty
import SecondOrdered
import Certify
import Paired
import EvenException
import GeneralRigidity
import PlaneSpectrum
import Maxima
import GraphReduction
import FixedBoundary
import Dyadic
import DyadicBoxes
import DyadicSeries
import DyadicCount
import OddLittle
import OddCells
import OddWeights
import Factors
import WeightMass
import Mertens
import Scales
import Numerics
import Orthogonal
import LargePrimes
import Box
import Sift
import Rectangle
import PrimeScales
import CellBit
import LocalWeights
import UniformBox
import EvenLittle
import SparseTransfer
import PrimeRatio
import ExceptionalSet
import Endpoint
import PlusException
import PlusCells
import PlusBit
import PlusAdmissible
import PlusWeights
import PlusBox
import PlusEven
import PlusResidues
import PlusBoundary
import PlusLittle
import PlusTransfer
import PrimeShape
import TopOrders
import Dichotomy
import Window
import TailDefs
import TailDivisors
import TailMass
import TailSlice
import TailBound
import TailLimit
import WindowDensity
import ArtinFinite
import TailArtin
import DichotomyDensity
import ArtinProduct
import Nonembedding
import JumpDensity
import FixedJump
import SharpTail
import BaerMatrix
import BaerBlocks
import BaerGraph
import BaerGap
import JumpBounds
import Truncation
import Reduction
import ArtinStrict
import SquareDefs
import ExactSquare
import SquareFinite
import SquareDensity
import SquareDistribution
import SquareVariation
import Support
import SupportCount
import ListDensity
import JumpLaw
import PartitionDefs
import PartitionAP
import PartitionRatio
import CleanSquares
import CellDefs
import CellArithmetic
import CellMatrix
import CellResidue
import CellLabels
import CellGraph
import OrbitCells
import CellRigidity
import DetDefs
import Grid
import LogRows
import LogWeights
import LogNumerics
import Triple
import ThirdMoment
import CubeBound
import DetCount
import DetParam
import DetMean
import LogPoints
import GapGrid
import LogRecovery
import DegreeGap
import LogDivisors
import LogEven
import LogBoxes
import GapSum
import AllDegrees
import OwnScale
import LogLimit
import LogFree
import EucPull
import EucMean
import EucPoints
import EucSparse
import EucPotential
import EucStep
import EucExit
import EucTrivial
import EucCrude
import EucEarly
import EucIter
import EucBalance
import TailBoxes
import SplitGaps
import WideSplit
import EvenSparse
import WideEven
import FixedVariance
import FixedPairs
import FixedLocal
import SignedAP
import FixedDensity
import TypicalTop
import TypicalCover
import FixedEuclid
import FixedSeries
import FixedProgressions
import TypicalDensity
import Typical
import FullAP
import FullSeries
import FullTriples
import FullBracket
import FullExcess
import SoftTerm
import SoftMass
import SoftTriple
import SoftCube
import SoftShape
import SoftNumbers
import WideCharacter
import WideWeight
import WideCount
import Normal
import WideRate
import WideParam
import WidePass
import WideBox
import WideScale
import AnisoSum
import WideResidual
import FixedXY
import UniversalTail
import WideRecover
import WideOrient
import WidePrefilter
import PreProduct
import WideInitial
import WideSlices
import ShiftedSlices
import SliceNumerics
import ShiftModel
import ShiftSieve
import ShiftCost
import ShiftArithmetic
import WideSlicesDefs
import SliverBound
import Average
import ShiftFactor
import WideCode
import AnisoAverage
import WideFinal
import ExcessTail
import WholeClasses

#print axioms SharpMoore.General.sortedOrders
#print axioms SharpMoore.General.sorted_eq
#print axioms SharpMoore.General.sorted_plateau
#print axioms SharpMoore.General.equality_iff
#print axioms SharpMoore.General.design_iff
#print axioms SharpMoore.General.complete_plateau
#print axioms SharpMoore.General.odd_quotient
#print axioms SharpMoore.second_iff_sorted
#print axioms MooreDensity.oddFree
#print axioms MooreDensity.artinSuccess
#print axioms MooreDensity.artinPrimes
#print axioms MooreDensity.artinSet
#print axioms MooreDensity.artinPartial
#print axioms MooreDensity.artin
#print axioms MooreDensity.artin_antitone
#print axioms MooreDensity.artin_limit
#print axioms MooreDensity.artin_lower
#print axioms MooreGeometry.AffineBlocks
#print axioms MooreGeometry.grow
#print axioms MooreGeometry.complete_penultimate
#print axioms MooreGeometry.of_penultimate
#print axioms MooreGeometry.of_top
#print axioms MooreGeometry.pencil
#print axioms MooreGeometry.pencil_card
#print axioms MooreGeometry.parallel_axiom
#print axioms MooreGeometry.direction
#print axioms MooreGeometry.Deletion
#print axioms MooreGeometry.delete_direction
#print axioms MooreGeometry.delete_pencil
#print axioms MooreGeometry.entry
#print axioms MooreGeometry.liftGraph
#print axioms MooreGeometry.LiftData
#print axioms MooreGeometry.LiftData.witness
#print axioms MooreGeometry.Deletion.label
#print axioms MooreGeometry.Deletion.witness
#print axioms MooreGeometry.penultimate_of_plane
#print axioms MooreGeometry.top_of_plane
#print axioms MooreGeometry.penultimate_iff
#print axioms MooreGeometry.top_iff
#print axioms MooreGeometry.maximum_iff_penultimate
#print axioms MooreGeometry.never_penultimate
#print axioms MooreDensity.OddConditions
#print axioms MooreDensity.OddLocal
#print axioms MooreDensity.odd_local
#print axioms MooreDensity.odd_tests
#print axioms MooreDensity.admissible
#print axioms MooreDensity.orient
#print axioms MooreDensity.boxPairs
#print axioms MooreDensity.rectangleBound
#print axioms MooreDensity.Boundary.ap_mass
#print axioms MooreDensity.Boundary.selected
#print axioms MooreDensity.Boundary.Sparse
#print axioms MooreDensity.Boundary.sparse_of_ap
#print axioms MooreDensity.Boundary.Sparse.mono
#print axioms MooreDensity.Boundary.mem_selected
#print axioms MooreDensity.Boundary.Sparse.or
#print axioms MooreDensity.Boundary.sparse_exists_lt
#print axioms MooreDensity.even_exception
#print axioms MooreDensity.factorTriples
#print axioms MooreDensity.evenExceptions
#print axioms MooreDensity.mem_evenExceptions
#print axioms MooreDensity.card_factorTriples
#print axioms MooreDensity.card_evenExceptions
#print axioms MooreDensity.edgeFree
#print axioms MooreDensity.oddBad
#print axioms MooreDensity.eliminate
#print axioms MooreDensity.outside_exceptions
#print axioms MooreDensity.edge_sparse
#print axioms MooreDensity.fixedBoundary
#print axioms MooreDensity.mem_fixedBoundary
#print axioms MooreDensity.fixed_little
#print axioms MooreDensity.dyadic_summable
#print axioms MooreDensity.dyadic_tail
#print axioms MooreDensity.rect
#print axioms MooreDensity.below
#print axioms MooreDensity.boundary
#print axioms MooreDensity.dyadic_series
#print axioms MooreDensity.dyadic_transfer
#print axioms MooreDensity.dyadic_count
#print axioms MooreDensity.odd_little
#print axioms MooreDensity.OddCells.lower
#print axioms MooreDensity.OddCells.fibre
#print axioms MooreDensity.OddCells.liftSet
#print axioms MooreDensity.OddCells.bad
#print axioms MooreDensity.OddCells.half
#print axioms MooreDensity.OddCells.axisLeft
#print axioms MooreDensity.OddCells.axisRight
#print axioms MooreDensity.OddCells.hyperbola
#print axioms MooreDensity.OddCells.special
#print axioms MooreDensity.oddCells
#print axioms MooreDensity.oddCells_card
#print axioms MooreDensity.OddLocal.avoid
#print axioms MooreDensity.oddDensity
#print axioms MooreDensity.oddDensity_eq
#print axioms MooreDensity.oddDensity_error
#print axioms MooreDensity.oddDensity_bounds
#print axioms MooreDensity.prod_square_correction
#print axioms MooreDensity.oddDensity_prod
#print axioms MooreDensity.factor
#print axioms MooreDensity.score
#print axioms MooreDensity.shortSets
#print axioms MooreDensity.weightMass
#print axioms MooreDensity.shortSets_card
#print axioms MooreDensity.score_total
#print axioms MooreDensity.score_marginal
#print axioms MooreDensity.mean_log
#print axioms MooreDensity.truncation
#print axioms MooreDensity.inverse_mass
#print axioms MooreDensity.prime_log_sum
#print axioms MooreDensity.mertens_lower
#print axioms MooreDensity.mertens_upper
#print axioms MooreDensity.level
#print axioms MooreDensity.threshold
#print axioms MooreDensity.smallP
#print axioms MooreDensity.largeP
#print axioms MooreDensity.numerics
#print axioms MooreDensity.crt_prod
#print axioms MooreDensity.crt_prod_two
#print axioms MooreDensity.orthogonal_one
#print axioms MooreDensity.orthogonal_two
#print axioms MooreDensity.bigB
#print axioms MooreDensity.bigB_per
#print axioms MooreDensity.bigB_bit
#print axioms MooreDensity.bigB_mean
#print axioms MooreDensity.few_large_divisors
#print axioms MooreDensity.bigB_shift
#print axioms MooreDensity.bigB_cover
#print axioms MooreDensity.Period
#print axioms MooreDensity.avg
#print axioms MooreDensity.avg_mul
#print axioms MooreDensity.bounded_sum
#print axioms MooreDensity.bounded_avg
#print axioms MooreDensity.sum_periods
#print axioms MooreDensity.periodic_upper
#print axioms MooreDensity.box_upper
#print axioms MooreDensity.join_avg
#print axioms MooreDensity.PairIndex
#print axioms MooreDensity.pairs
#print axioms MooreDensity.support
#print axioms MooreDensity.per
#print axioms MooreDensity.termMean
#print axioms MooreDensity.term
#print axioms MooreDensity.termMean_sum
#print axioms MooreDensity.term_sum
#print axioms MooreDensity.support_sub
#print axioms MooreDensity.per_range
#print axioms MooreDensity.factor_bound
#print axioms MooreDensity.term_bound
#print axioms MooreDensity.term_per
#print axioms MooreDensity.Small
#print axioms MooreDensity.Large
#print axioms MooreDensity.Small.control
#print axioms MooreDensity.Large.control
#print axioms MooreDensity.weightMass_ge_one
#print axioms MooreDensity.cost
#print axioms MooreDensity.cost_le
#print axioms MooreDensity.term_sift
#print axioms MooreDensity.per_coprime
#print axioms MooreDensity.rectangle_bound
#print axioms MooreDensity.small_mem
#print axioms MooreDensity.large_mem
#print axioms MooreDensity.second_sieve
#print axioms MooreDensity.threshold_le
#print axioms MooreDensity.prime_size
#print axioms MooreDensity.shifts
#print axioms MooreDensity.cellBit
#print axioms MooreDensity.cellBit_bit
#print axioms MooreDensity.cellBit_period
#print axioms MooreDensity.cellBit_mean
#print axioms MooreDensity.smallB
#print axioms MooreDensity.first_sieve
#print axioms MooreDensity.admissible_pass
#print axioms MooreDensity.orient_pass
#print axioms MooreDensity.sifted
#print axioms MooreDensity.choices
#print axioms MooreDensity.sifted_cover
#print axioms MooreDensity.each_cost
#print axioms MooreDensity.uniform_box
#print axioms MooreDensity.even_little
#print axioms MooreDensity.primeExceptions
#print axioms MooreDensity.primeSuccesses
#print axioms MooreDensity.mem_primeExceptions
#print axioms MooreDensity.mem_primeSuccesses
#print axioms MooreDensity.prime_little
#print axioms MooreDensity.prime_half
#print axioms MooreDensity.prime_infinite
#print axioms MooreDensity.prime_ratio
#print axioms MooreDensity.prime_progression_ratio
#print axioms MooreDensity.prime_lower
#print axioms MooreDensity.Exact
#print axioms MooreDensity.failures_subset
#print axioms MooreDensity.sparse_failure
#print axioms MooreDensity.exceptional_count
#print axioms MooreDensity.progression_density
#print axioms MooreDensity.contribution
#print axioms MooreDensity.lower_density
#print axioms MooreDensity.infinite_exact
#print axioms MooreDensity.maximizers
#print axioms MooreDensity.PlusLocal
#print axioms MooreDensity.plus_local
#print axioms MooreDensity.PlusCells.transport
#print axioms MooreDensity.plusCells
#print axioms MooreDensity.plusCells_card
#print axioms MooreDensity.plusDensity_eq
#print axioms MooreDensity.PlusLocal.avoid
#print axioms MooreDensity.plusBit
#print axioms MooreDensity.plusBit_bit
#print axioms MooreDensity.plusBit_period
#print axioms MooreDensity.plusBit_mean
#print axioms MooreDensity.plusBad
#print axioms MooreDensity.plusAdmissible
#print axioms MooreDensity.plusOrient
#print axioms MooreDensity.plusBoxPairs
#print axioms MooreDensity.plusRectangleBound
#print axioms MooreDensity.Plus.smallB
#print axioms MooreDensity.Plus.first_sieve
#print axioms MooreDensity.Plus.plusAdmissible_pass
#print axioms MooreDensity.Plus.plusOrient_pass
#print axioms MooreDensity.Plus.sifted
#print axioms MooreDensity.Plus.choices
#print axioms MooreDensity.Plus.sifted_cover
#print axioms MooreDensity.Plus.each_cost
#print axioms MooreDensity.Plus.uniform_box
#print axioms MooreDensity.even_alternative
#print axioms MooreDensity.square_excess
#print axioms MooreDensity.tripleCount
#print axioms MooreDensity.halfEvents
#print axioms MooreDensity.half_event
#print axioms MooreDensity.triple_little
#print axioms MooreDensity.half_little
#print axioms MooreDensity.plus_progression
#print axioms MooreDensity.minus_progression
#print axioms MooreDensity.plusBoundary
#print axioms MooreDensity.mem_plusBoundary
#print axioms MooreDensity.plus_fixed_little
#print axioms MooreDensity.plus_little
#print axioms MooreDensity.plusPrimeExceptions
#print axioms MooreDensity.plusPrimeSuccesses
#print axioms MooreDensity.mem_plusPrimeExceptions
#print axioms MooreDensity.mem_plusPrimeSuccesses
#print axioms MooreDensity.plus_prime_little
#print axioms MooreDensity.plus_prime_half
#print axioms MooreDensity.plus_prime_progression_ratio
#print axioms MooreDensity.allPrimeExceptions
#print axioms MooreDensity.mem_allPrimeExceptions
#print axioms MooreDensity.all_prime_little
#print axioms MooreDensity.all_prime_ratio
#print axioms MooreDensity.allowed
#print axioms MooreDensity.Restricted
#print axioms MooreDensity.Exact.restrict
#print axioms MooreDensity.classes
#print axioms MooreDensity.restriction
#print axioms MooreDensity.odd_restriction
#print axioms MooreDensity.even_restriction
#print axioms MooreDensity.almost_all_restricted
#print axioms MooreDensity.planeSize
#print axioms MooreDensity.sorted_top
#print axioms MooreDensity.sorted_penultimate
#print axioms MooreDensity.sorted_never
#print axioms MooreDensity.plane_lt_top
#print axioms MooreDensity.Restricted.below
#print axioms MooreDensity.Restricted.endpoint
#print axioms MooreDensity.Restricted.maximum
#print axioms MooreDensity.Restricted.shape
#print axioms MooreDensity.no_odd_square
#print axioms MooreDensity.Exact.no_plane
#print axioms MooreDensity.Restricted.exact_of_no_plane
#print axioms MooreDensity.Dichotomy
#print axioms MooreDensity.Exact.dichotomy
#print axioms MooreDensity.Restricted.dichotomy
#print axioms MooreDensity.moving
#print axioms MooreDensity.moving_tendsto
#print axioms MooreDensity.moving_spec
#print axioms MooreDensity.odd_square_mod
#print axioms MooreDensity.InWindow
#print axioms MooreDensity.window_of_small_squares
#print axioms MooreDensity.tailP
#print axioms MooreDensity.tailMass
#print axioms MooreDensity.inverse_sq_tail
#print axioms MooreDensity.divisor_tail
#print axioms MooreDensity.tail_recip_sq
#print axioms MooreDensity.tail_mass
#print axioms MooreDensity.squareSlice
#print axioms MooreDensity.mem_squareSlice
#print axioms MooreDensity.tail_mass_pos
#print axioms MooreDensity.square_slice_cost
#print axioms MooreDensity.square_slice_le
#print axioms MooreDensity.squareTail
#print axioms MooreDensity.mem_squareTail
#print axioms MooreDensity.square_tail_bound
#print axioms MooreDensity.eighthRoot
#print axioms MooreDensity.eighth_lower
#print axioms MooreDensity.eighth_upper
#print axioms MooreDensity.eighth_tendsto
#print axioms MooreDensity.square_tail_scaled
#print axioms MooreDensity.square_tail_tendsto
#print axioms MooreDensity.square_tail_little
#print axioms MooreDensity.square_tail_ratio
#print axioms MooreDensity.sqrt_count
#print axioms MooreDensity.window_little
#print axioms MooreDensity.ratio_of_negligible
#print axioms MooreDensity.almost_all_window
#print axioms MooreDensity.artin_finite
#print axioms MooreDensity.mem_artinSuccess
#print axioms MooreDensity.artin_scaled
#print axioms MooreDensity.artin_density
#print axioms MooreDensity.dichotomy_density
#print axioms MooreDensity.dichotomy_density_gt
#print axioms MooreDensity.artin_hasProd
#print axioms MooreDensity.artin_product
#print axioms MooreGeometry.arithmetic_gap
#print axioms MooreGeometry.Restriction
#print axioms MooreGeometry.Restriction.gap
#print axioms MooreGeometry.Restriction.cases
#print axioms MooreGeometry.no_restriction
#print axioms MooreDensity.primeRatio
#print axioms MooreDensity.primeRatio_lower
#print axioms MooreDensity.primeRatio_upper
#print axioms MooreDensity.transfer_upper
#print axioms MooreDensity.LargeJump
#print axioms MooreDensity.jump_tail
#print axioms MooreDensity.classJump
#print axioms MooreDensity.classJump_forces
#print axioms MooreDensity.nonsquare_negligible
#print axioms MooreDensity.shifted_prime_ratio
#print axioms MooreDensity.square_totient_tail
#print axioms MooreDensity.sharp_tail
#print axioms MooreGeometry.Labeled
#print axioms MooreGeometry.Labeled.flip
#print axioms MooreGeometry.Labeled.completed
#print axioms MooreGeometry.Labeled.completed_row
#print axioms MooreGeometry.Labeled.completed_gram
#print axioms MooreGeometry.Labeled.completed_dual
#print axioms MooreGeometry.Labeled.completed_bit
#print axioms MooreGeometry.rowBlock
#print axioms MooreGeometry.affine_of_matrix
#print axioms MooreGeometry.baer_plane
#print axioms MooreGeometry.of_baer
#print axioms MooreGeometry.gap_parameter
#print axioms MooreGeometry.no_plane_gap
#print axioms MooreGeometry.upper_jump
#print axioms MooreDensity.upper_gap
#print axioms MooreDensity.class_upper
#print axioms MooreDensity.square_class_upper
#print axioms MooreDensity.large_jump_upper
#print axioms MooreDensity.negligible
#print axioms MooreDensity.negligible.mono
#print axioms MooreDensity.primeRatio_or
#print axioms MooreDensity.negligible.union
#print axioms MooreDensity.negligible.finite
#print axioms MooreDensity.negligible_of_upper
#print axioms MooreDensity.negligible_of_truncations
#print axioms MooreDensity.Restricted.false_dichotomy
#print axioms MooreDensity.classJump.excludes
#print axioms MooreDensity.fixed_reduction
#print axioms MooreDensity.artin_strict
#print axioms MooreDensity.squareRootSet
#print axioms MooreDensity.squareFactor
#print axioms MooreDensity.exactSquareSet
#print axioms MooreDensity.mem_exactSquareSet
#print axioms MooreDensity.exact_square_dvd
#print axioms MooreDensity.rho
#print axioms MooreDensity.rho_one
#print axioms MooreDensity.rho_three
#print axioms MooreDensity.rho_three_lower
#print axioms MooreDensity.squareRoot_finite
#print axioms MooreDensity.squareFactor_one
#print axioms MooreDensity.squareFactor_three
#print axioms MooreDensity.exact_square_scaled
#print axioms MooreDensity.exact_square_density
#print axioms MooreDensity.roots
#print axioms MooreDensity.roots_density
#print axioms MooreDensity.exists_exact_square
#print axioms MooreDensity.oddThrough
#print axioms MooreDensity.oddSquareTail
#print axioms MooreDensity.residual
#print axioms MooreDensity.residual_density
#print axioms MooreDensity.residual_bounds
#print axioms MooreDensity.residual_tendsto
#print axioms MooreDensity.rho_total
#print axioms MooreDensity.rootMass
#print axioms MooreDensity.rootLaw
#print axioms MooreDensity.rootFamily
#print axioms MooreDensity.square_variation
#print axioms MooreDensity.rootSubmass
#print axioms MooreDensity.root_error
#print axioms MooreDensity.root_uniform
#print axioms MooreDensity.root_family_density
#print axioms MooreDensity.candidates
#print axioms MooreDensity.threeValues
#print axioms MooreDensity.candidates_of_maximal
#print axioms MooreDensity.Exact.candidates
#print axioms MooreDensity.three_of_candidates
#print axioms MooreDensity.list_count
#print axioms MooreDensity.from_list_mass
#print axioms MooreDensity.density_from_roots
#print axioms MooreDensity.candidate_density
#print axioms MooreDensity.three_density
#print axioms MooreDensity.growing_lists
#print axioms MooreDensity.rootEvent
#print axioms MooreDensity.rootRatio_eq
#print axioms MooreDensity.rootCover
#print axioms MooreDensity.jump_law
#print axioms MooreDensity.partitionResidues
#print axioms MooreDensity.partition_progression
#print axioms MooreDensity.partition_sparse
#print axioms MooreDensity.partition_sparse_bounded
#print axioms MooreDensity.sparse_primeRatio
#print axioms MooreDensity.partition_ratio
#print axioms MooreDensity.cleanSquares
#print axioms MooreDensity.unclean_negligible
#print axioms MooreDensity.complement_density
#print axioms MooreDensity.restricted_negligible
#print axioms MooreDensity.clean_density
#print axioms MooreDensity.CompatibleCells
#print axioms MooreDensity.intermediate_size
#print axioms MooreDensity.odd_block_count
#print axioms MooreDensity.square_factor
#print axioms MooreDensity.cell_arithmetic
#print axioms MooreDensity.Cells.compress
#print axioms MooreDensity.Cells.normalize
#print axioms MooreDensity.Cells.cell_gram
#print axioms MooreDensity.Cells.partition
#print axioms MooreDensity.Cells.labels
#print axioms MooreDensity.Cells.factor
#print axioms MooreDensity.Cells.balanced
#print axioms MooreDensity.compatible_residues
#print axioms MooreDensity.classKernel
#print axioms MooreDensity.twin_neighbor
#print axioms MooreDensity.class_eval_injective
#print axioms MooreDensity.CompatibleCells.dvd_card
#print axioms MooreDensity.subgroupCells
#print axioms MooreDensity.orbit_cells
#print axioms MooreDensity.cell_squares
#print axioms MooreDensity.class_faithful
#print axioms MooreDensity.cell_prime_square
#print axioms MooreDensity.FaithfulAt
#print axioms MooreDensity.faithful_density
#print axioms MooreDensity.DetBox.R
#print axioms MooreDensity.DetBox.reduce
#print axioms MooreDensity.DetBox.exactP
#print axioms MooreDensity.DetBox.fails
#print axioms MooreDensity.DetBox.weight
#print axioms MooreDensity.DetBox.target
#print axioms MooreDensity.DetBox.complete
#print axioms MooreDensity.DetBox.seed
#print axioms MooreDensity.DetBox.atRow
#print axioms MooreDensity.DetBox.value
#print axioms MooreDensity.DetBox.badIndicator
#print axioms MooreDensity.DetBox.badDensity
#print axioms MooreDensity.DetBox.bad_bit
#print axioms MooreDensity.DetBox.bad_period
#print axioms MooreDensity.DetBox.bad_zero
#print axioms MooreDensity.DetBox.Grid
#print axioms MooreDensity.DetBox.Grid.area
#print axioms MooreDensity.DetBox.signA
#print axioms MooreDensity.DetBox.signB
#print axioms MooreDensity.DetBox.signed
#print axioms MooreDensity.DetBox.Grid.first
#print axioms MooreDensity.DetBox.Grid.parity
#print axioms MooreDensity.DetBox.Grid.second
#print axioms MooreDensity.DetBox.Grid.third
#print axioms MooreDensity.DetBox.rawA
#print axioms MooreDensity.DetBox.seedA
#print axioms MooreDensity.DetBox.seedB
#print axioms MooreDensity.DetBox.seed_gcd
#print axioms MooreDensity.DetBox.seed_det
#print axioms MooreDensity.DetBox.row_coordinates
#print axioms MooreDensity.logDensity
#print axioms MooreDensity.logDensity_error
#print axioms MooreDensity.logDensity_bounds
#print axioms MooreDensity.logDensity_prod
#print axioms MooreDensity.log_mass_ge_one
#print axioms MooreDensity.log_inverse_mass
#print axioms MooreDensity.log_numerics
#print axioms MooreDensity.Triple
#print axioms MooreDensity.Triple.moment
#print axioms MooreDensity.cubeMean
#print axioms MooreDensity.cube_upper
#print axioms MooreDensity.Triple.single
#print axioms MooreDensity.cube_cost
#print axioms MooreDensity.Triple.bound_sift
#print axioms MooreDensity.DetBox.divOne
#print axioms MooreDensity.DetBox.nonres
#print axioms MooreDensity.DetBox.raw
#print axioms MooreDensity.DetBox.weight_sum
#print axioms MooreDensity.DetBox.range_sum
#print axioms MooreDensity.DetBox.value_sum
#print axioms MooreDensity.DetBox.bad_sum
#print axioms MooreDensity.DetBox.bad_invariant
#print axioms MooreDensity.DetBox.bad_mean
#print axioms MooreDensity.DetBox.baseLength
#print axioms MooreDensity.DetBox.sideLength
#print axioms MooreDensity.DetBox.rowLength
#print axioms MooreDensity.DetBox.short
#print axioms MooreDensity.DetBox.bad
#print axioms MooreDensity.DetBox.points
#print axioms MooreDensity.DetBox.bad_triple
#print axioms MooreDensity.DetBox.points_bound
#print axioms MooreDensity.DetBox.gap_grid
#print axioms MooreDensity.DetBox.readDegree
#print axioms MooreDensity.DetBox.signs
#print axioms MooreDensity.DetBox.targets
#print axioms MooreDensity.DetBox.targets_bound
#print axioms MooreDensity.DetBox.records_target
#print axioms MooreDensity.shortGaps
#print axioms MooreDensity.split_unique
#print axioms MooreDensity.records
#print axioms MooreDensity.records_unique
#print axioms MooreDensity.gap_parameters
#print axioms MooreDensity.gap_record
#print axioms MooreDensity.log_divisors
#print axioms MooreDensity.log_square_divisors
#print axioms MooreDensity.evenGaps
#print axioms MooreDensity.gap_with_tests
#print axioms MooreDensity.even_gap_count
#print axioms MooreDensity.even_gap_bound
#print axioms MooreDensity.logZeta
#print axioms MooreDensity.logConstant
#print axioms MooreDensity.logZeta_nonneg
#print axioms MooreDensity.logConstant_nonneg
#print axioms MooreDensity.logBoxes
#print axioms MooreDensity.log_boxes
#print axioms MooreDensity.log_cover
#print axioms MooreDensity.gap_sum
#print axioms MooreDensity.gap_vanish
#print axioms MooreDensity.short_count
#print axioms MooreDensity.gap_frequency
#print axioms MooreDensity.gap_density
#print axioms MooreDensity.ownGaps
#print axioms MooreDensity.own_density
#print axioms MooreDensity.own_log_sq
#print axioms MooreDensity.log_density
#print axioms MooreDensity.log_own_density
#print axioms MooreDensity.DetBox.side_size_bound
#print axioms MooreDensity.DetBox.row_size_bound
#print axioms MooreDensity.DetBox.targets_cover
#print axioms MooreDensity.DetBox.frequency
#print axioms MooreDensity.DetBox.own_gap
#print axioms MooreDensity.DetBox.varying_gap
#print axioms MooreDensity.DetBox.Euclid.Path
#print axioms MooreDensity.DetBox.Euclid.pull
#print axioms MooreDensity.DetBox.Euclid.pull_nil
#print axioms MooreDensity.DetBox.Euclid.pull_left
#print axioms MooreDensity.DetBox.Euclid.pull_right
#print axioms MooreDensity.DetBox.Euclid.total
#print axioms MooreDensity.DetBox.Euclid.w
#print axioms MooreDensity.DetBox.Euclid.keep_det
#print axioms MooreDensity.DetBox.Euclid.w_bit
#print axioms MooreDensity.DetBox.Euclid.works
#print axioms MooreDensity.DetBox.Euclid.pulled
#print axioms MooreDensity.DetBox.Euclid.atRow
#print axioms MooreDensity.DetBox.Euclid.value
#print axioms MooreDensity.DetBox.Euclid.badIndicator
#print axioms MooreDensity.DetBox.Euclid.bad_bit
#print axioms MooreDensity.DetBox.Euclid.bad_period
#print axioms MooreDensity.DetBox.Euclid.bad_zero
#print axioms MooreDensity.DetBox.Euclid.value_sum
#print axioms MooreDensity.DetBox.Euclid.bad_sum
#print axioms MooreDensity.DetBox.Euclid.bad_invariant
#print axioms MooreDensity.DetBox.Euclid.bad_mean
#print axioms MooreDensity.DetBox.Euclid.bad
#print axioms MooreDensity.DetBox.Euclid.bad_triple
#print axioms MooreDensity.DetBox.Euclid.degree
#print axioms MooreDensity.DetBox.Euclid.pull_degree
#print axioms MooreDensity.DetBox.Euclid.read
#print axioms MooreDensity.DetBox.Euclid.points
#print axioms MooreDensity.DetBox.Euclid.records
#print axioms MooreDensity.DetBox.Euclid.sparse_points
#print axioms MooreDensity.DetBox.potential
#print axioms MooreDensity.DetBox.potential_sum
#print axioms MooreDensity.DetBox.potential_bound
#print axioms MooreDensity.DetBox.potential_step
#print axioms MooreDensity.DetBox.Euclid.Entry
#print axioms MooreDensity.DetBox.Euclid.Entry.remainder
#print axioms MooreDensity.DetBox.Euclid.Entry.next
#print axioms MooreDensity.DetBox.Euclid.SparseAt
#print axioms MooreDensity.DetBox.Euclid.exit_large
#print axioms MooreDensity.DetBox.Euclid.crude
#print axioms MooreDensity.DetBox.Euclid.entry_crude
#print axioms MooreDensity.DetBox.Euclid.entry_bound
#print axioms MooreDensity.DetBox.Euclid.Early
#print axioms MooreDensity.DetBox.Euclid.early
#print axioms MooreDensity.DetBox.Euclid.Node
#print axioms MooreDensity.DetBox.Euclid.descends
#print axioms MooreDensity.DetBox.Euclid.rec_bound
#print axioms MooreDensity.DetBox.Euclid.box
#print axioms MooreDensity.DetBox.Euclid.pieces
#print axioms MooreDensity.DetBox.Euclid.split_box
#print axioms MooreDensity.DetBox.Euclid.box_count
#print axioms MooreDensity.DetBox.Euclid.balanced
#print axioms MooreDensity.DetBox.tailIndices
#print axioms MooreDensity.DetBox.diagonalTargets
#print axioms MooreDensity.DetBox.levelTargets
#print axioms MooreDensity.DetBox.sideTargets
#print axioms MooreDensity.DetBox.tailBoxes
#print axioms MooreDensity.DetBox.mem_tailBoxes
#print axioms MooreDensity.DetBox.tail_boxes_eventually
#print axioms MooreDensity.DetBox.tail_boxes
#print axioms MooreDensity.DetBox.tail_boxes_cover
#print axioms MooreDensity.DetBox.splitBound
#print axioms MooreDensity.DetBox.split_gaps
#print axioms MooreDensity.DetBox.wideBound
#print axioms MooreDensity.DetBox.wide_grid
#print axioms MooreDensity.DetBox.wide_ratios
#print axioms MooreDensity.DetBox.wideAlternatives
#print axioms MooreDensity.DetBox.wide_split_grid
#print axioms MooreDensity.DetBox.wide_split
#print axioms MooreDensity.eighth_divisors
#print axioms MooreDensity.square_sparse_divisors
#print axioms MooreDensity.even_sparse_bound
#print axioms MooreDensity.even_sparse
#print axioms MooreDensity.wideEven
#print axioms MooreDensity.wide_tests
#print axioms MooreDensity.wide_even_sparse_bound
#print axioms MooreDensity.wide_even_sparse
#print axioms MooreDensity.DetBox.natSelected
#print axioms MooreDensity.DetBox.mem_natSelected
#print axioms MooreDensity.DetBox.DensityZero
#print axioms MooreDensity.DetBox.zero_of_ap
#print axioms MooreDensity.DetBox.DensityZero.mono
#print axioms MooreDensity.DetBox.DensityZero.or
#print axioms MooreDensity.DetBox.zero_impossible
#print axioms MooreDensity.DetBox.zero_exists_le
#print axioms MooreDensity.DetBox.DensityZero.affine
#print axioms MooreDensity.DetBox.Pythagorean
#print axioms MooreDensity.DetBox.Grid.fixed_xy
#print axioms MooreDensity.DetBox.Grid.fixed_xv
#print axioms MooreDensity.DetBox.Grid.fixed_yu
#print axioms MooreDensity.DetBox.Grid.middle
#print axioms MooreDensity.DetBox.Grid.xv_B
#print axioms MooreDensity.DetBox.Grid.xv_A
#print axioms MooreDensity.DetBox.Grid.yu_AB
#print axioms MooreDensity.signed_progression
#print axioms MooreDensity.DetBox.xv_zero
#print axioms MooreDensity.DetBox.yu_zero
#print axioms MooreDensity.DetBox.fixedBad
#print axioms MooreDensity.DetBox.fixed_zero
#print axioms MooreDensity.DetBox.fixed_density
#print axioms MooreDensity.DetBox.fixed_non_three
#print axioms MooreDensity.DetBox.clique_attainable
#print axioms MooreDensity.DetBox.sorted_maximum
#print axioms MooreDensity.DetBox.typical_top
#print axioms MooreDensity.DetBox.atypical
#print axioms MooreDensity.DetBox.rest
#print axioms MooreDensity.DetBox.rest_sparse
#print axioms MooreDensity.DetBox.in_rest
#print axioms MooreDensity.DetBox.cover_atypical
#print axioms MooreDensity.DetBox.euclid_legs
#print axioms MooreDensity.DetBox.eligible
#print axioms MooreDensity.DetBox.TripleResidues
#print axioms MooreDensity.DetBox.TripleResidues.same
#print axioms MooreDensity.DetBox.Pythagorean.euclid
#print axioms MooreDensity.DetBox.rootCut
#print axioms MooreDensity.DetBox.rootCut_two
#print axioms MooreDensity.DetBox.eligible.size
#print axioms MooreDensity.DetBox.eligible.area
#print axioms MooreDensity.DetBox.parameters
#print axioms MooreDensity.DetBox.tripleTerm
#print axioms MooreDensity.DetBox.tripleRow
#print axioms MooreDensity.DetBox.tripleSum
#print axioms MooreDensity.DetBox.tripleRow_nonneg
#print axioms MooreDensity.DetBox.first_eight
#print axioms MooreDensity.DetBox.triple_tiny
#print axioms MooreDensity.DetBox.triple_decay
#print axioms MooreDensity.DetBox.triple_row_le_zero_cut
#print axioms MooreDensity.DetBox.tripleBound
#print axioms MooreDensity.DetBox.triple_summable
#print axioms MooreDensity.DetBox.triple_bound_partial
#print axioms MooreDensity.DetBox.triple_bound_tiny
#print axioms MooreDensity.DetBox.triple_bound_decay
#print axioms MooreDensity.DetBox.triple_bound_strict
#print axioms MooreDensity.DetBox.pythGaps
#print axioms MooreDensity.DetBox.pyth_count
#print axioms MooreDensity.DetBox.pyth_transfer
#print axioms MooreDensity.DetBox.pyth_limsup
#print axioms MooreDensity.DetBox.pyth_tiny
#print axioms MooreDensity.DetBox.pyth_decay
#print axioms MooreDensity.DetBox.atypical_zero
#print axioms MooreDensity.DetBox.short_series
#print axioms MooreDensity.DetBox.short_tiny
#print axioms MooreDensity.DetBox.short_decay
#print axioms MooreDensity.DetBox.Typical
#print axioms MooreDensity.DetBox.typical_pointwise
#print axioms MooreDensity.DetBox.typical
#print axioms MooreDensity.DetBox.one_two
#print axioms MooreDensity.DetBox.nonplane_overshoot
#print axioms MooreDensity.DetBox.Full.Pair
#print axioms MooreDensity.DetBox.Full.hit
#print axioms MooreDensity.DetBox.Full.merge
#print axioms MooreDensity.DetBox.Full.mass
#print axioms MooreDensity.DetBox.Full.valid
#print axioms MooreDensity.DetBox.Full.hit_merge
#print axioms MooreDensity.DetBox.Full.valid.merge
#print axioms MooreDensity.DetBox.Full.picked
#print axioms MooreDensity.DetBox.Full.mem_picked
#print axioms MooreDensity.DetBox.Full.freq
#print axioms MooreDensity.DetBox.Full.Density
#print axioms MooreDensity.DetBox.Full.Density.false_
#print axioms MooreDensity.DetBox.Full.progression
#print axioms MooreDensity.DetBox.Full.density_hit
#print axioms MooreDensity.DetBox.Full.freq_union
#print axioms MooreDensity.DetBox.Full.Density.union
#print axioms MooreDensity.DetBox.Full.covers
#print axioms MooreDensity.DetBox.Full.covers_density
#print axioms MooreDensity.DetBox.Full.primary
#print axioms MooreDensity.DetBox.Full.primary_valid
#print axioms MooreDensity.DetBox.Full.primary_mass
#print axioms MooreDensity.DetBox.Full.secondary
#print axioms MooreDensity.DetBox.Full.secondary_valid
#print axioms MooreDensity.DetBox.Full.anchors
#print axioms MooreDensity.DetBox.Full.anchor_disjoint
#print axioms MooreDensity.DetBox.Full.anchorMass
#print axioms MooreDensity.DetBox.Full.moduli
#print axioms MooreDensity.DetBox.Full.ok
#print axioms MooreDensity.DetBox.Full.choices
#print axioms MooreDensity.DetBox.Full.net
#print axioms MooreDensity.DetBox.Full.sumCost
#print axioms MooreDensity.DetBox.Full.sumCost_thirty
#print axioms MooreDensity.DetBox.Full.ok.primitive
#print axioms MooreDensity.DetBox.Full.ok.valid
#print axioms MooreDensity.DetBox.Full.cost_bound
#print axioms MooreDensity.DetBox.Full.pattern
#print axioms MooreDensity.DetBox.Full.Index
#print axioms MooreDensity.DetBox.Full.idx
#print axioms MooreDensity.DetBox.Full.entry
#print axioms MooreDensity.DetBox.Full.initial
#print axioms MooreDensity.DetBox.Full.mem_idx
#print axioms MooreDensity.DetBox.Full.valid_idx
#print axioms MooreDensity.DetBox.Full.pattern_to_pair
#print axioms MooreDensity.DetBox.Full.initial_sub
#print axioms MooreDensity.DetBox.Full.anchor_density
#print axioms MooreDensity.DetBox.Full.overlap_density
#print axioms MooreDensity.DetBox.Full.afterAnchors
#print axioms MooreDensity.DetBox.Full.after_density
#print axioms MooreDensity.DetBox.Full.freq_le
#print axioms MooreDensity.DetBox.Full.initial_upper
#print axioms MooreDensity.DetBox.Full.freq_mono
#print axioms MooreDensity.DetBox.Full.tailDegrees
#print axioms MooreDensity.DetBox.Full.tail_count
#print axioms MooreDensity.DetBox.Full.close_to_initial
#print axioms MooreDensity.DetBox.Full.full_density
#print axioms MooreDensity.DetBox.Full.full_upper
#print axioms MooreDensity.DetBox.Full.lowerCost
#print axioms MooreDensity.DetBox.Full.first_twenty
#print axioms MooreDensity.DetBox.Full.density_lower
#print axioms MooreDensity.DetBox.Full.full_bracket
#print axioms MooreDensity.DetBox.Full.density_345
#print axioms MooreDensity.DetBox.Full.reciprocal_bracket
#print axioms MooreDensity.DetBox.linearExcess
#print axioms MooreDensity.DetBox.all_linear
#print axioms MooreDensity.Soft.pureTerm
#print axioms MooreDensity.Soft.aff
#print axioms MooreDensity.Soft.pair
#print axioms MooreDensity.Soft.survive
#print axioms MooreDensity.Soft.mass
#print axioms MooreDensity.Soft.aff_bit
#print axioms MooreDensity.Soft.aff_bound
#print axioms MooreDensity.Soft.pair_bound
#print axioms MooreDensity.Soft.changeAt
#print axioms MooreDensity.Soft.product_affine
#print axioms MooreDensity.Soft.mass_affine
#print axioms MooreDensity.Soft.mass_square
#print axioms MooreDensity.Soft.pure_lower
#print axioms MooreDensity.Soft.lower
#print axioms MooreDensity.Soft.Triple
#print axioms MooreDensity.Soft.Triple.moment
#print axioms MooreDensity.Soft.Triple.single
#print axioms MooreDensity.Soft.Triple.bound_sift
#print axioms MooreDensity.Soft.Shape
#print axioms MooreDensity.Soft.Shape.prod
#print axioms MooreDensity.Soft.log_mass_ge_one
#print axioms MooreDensity.Soft.log_inverse_mass
#print axioms MooreDensity.Soft.log_numerics
#print axioms MooreDensity.DetBox.wideChar
#print axioms MooreDensity.DetBox.wideChar_sign
#print axioms MooreDensity.DetBox.wideChar_mul
#print axioms MooreDensity.DetBox.wideChar_zero_sum
#print axioms MooreDensity.DetBox.wideChar_mixed_sum
#print axioms MooreDensity.DetBox.wideExtra
#print axioms MooreDensity.DetBox.wideExtra_sum
#print axioms MooreDensity.DetBox.wideExtra_lift
#print axioms MooreDensity.DetBox.wideFails
#print axioms MooreDensity.DetBox.wideRaw
#print axioms MooreDensity.DetBox.wideWeight
#print axioms MooreDensity.DetBox.wideDensity
#print axioms MooreDensity.DetBox.wideWeight_range
#print axioms MooreDensity.DetBox.degreeHit
#print axioms MooreDensity.DetBox.hit_overlap
#print axioms MooreDensity.DetBox.wideRaw_split
#print axioms MooreDensity.DetBox.wideUnit
#print axioms MooreDensity.DetBox.wide_v_sum
#print axioms MooreDensity.DetBox.wide_u_sum
#print axioms MooreDensity.DetBox.wideDensity_exact
#print axioms MooreDensity.DetBox.wideDensity_bounds
#print axioms MooreDensity.DetBox.omegaCount
#print axioms MooreDensity.DetBox.omegaCount_mono
#print axioms MooreDensity.DetBox.normalExceptions
#print axioms MooreDensity.DetBox.mem_normalExceptions
#print axioms MooreDensity.DetBox.normal_order
#print axioms MooreDensity.DetBox.Wide.rate
#print axioms MooreDensity.DetBox.Wide.shape
#print axioms MooreDensity.DetBox.Wide.transpose
#print axioms MooreDensity.DetBox.Wide.w
#print axioms MooreDensity.DetBox.Wide.total
#print axioms MooreDensity.DetBox.Wide.w_bit
#print axioms MooreDensity.DetBox.Wide.keep_det
#print axioms MooreDensity.DetBox.Wide.w_total
#print axioms MooreDensity.DetBox.Wide.atRow
#print axioms MooreDensity.DetBox.Wide.value
#print axioms MooreDensity.DetBox.Wide.badIndicator
#print axioms MooreDensity.DetBox.Wide.bad_bit
#print axioms MooreDensity.DetBox.Wide.bad_period
#print axioms MooreDensity.DetBox.Wide.evaluate
#print axioms MooreDensity.DetBox.Wide.value_sum
#print axioms MooreDensity.DetBox.Wide.bad_sum
#print axioms MooreDensity.DetBox.Wide.bad_invariant
#print axioms MooreDensity.DetBox.Wide.bad_mean
#print axioms MooreDensity.DetBox.Wide.hit
#print axioms MooreDensity.DetBox.Wide.ordinary
#print axioms MooreDensity.DetBox.Wide.pass
#print axioms MooreDensity.DetBox.Wide.hit_weight
#print axioms MooreDensity.DetBox.Wide.normal_cost
#print axioms MooreDensity.DetBox.Wide.bad
#print axioms MooreDensity.DetBox.Wide.bad_triple
#print axioms MooreDensity.DetBox.Wide.pts
#print axioms MooreDensity.DetBox.Wide.filtered_count
#print axioms MooreDensity.DetBox.Wide.loss
#print axioms MooreDensity.DetBox.Wide.pts_limit
#print axioms MooreDensity.DetBox.Wide.sm
#print axioms MooreDensity.DetBox.Wide.bg
#print axioms MooreDensity.DetBox.Wide.Scale
#print axioms MooreDensity.DetBox.Wide.degrees
#print axioms MooreDensity.DetBox.Wide.Scale.limits
#print axioms MooreDensity.DetBox.anisoTail
#print axioms MooreDensity.DetBox.mem_anisoTail
#print axioms MooreDensity.DetBox.aniso_sum_uniform
#print axioms MooreDensity.DetBox.aniso_sum
#print axioms MooreDensity.DetBox.Wide.residualBound
#print axioms MooreDensity.DetBox.Wide.residualBound_ge_two
#print axioms MooreDensity.DetBox.Wide.residualBound_pos
#print axioms MooreDensity.DetBox.Wide.exists_scale
#print axioms MooreDensity.DetBox.Wide.wide_residual
#print axioms MooreDensity.DetBox.DensityZero.shift
#print axioms MooreDensity.DetBox.xy_zero
#print axioms MooreDensity.DetBox.fixed_xy_zero
#print axioms MooreDensity.DetBox.Wide.all_atypical
#print axioms MooreDensity.DetBox.Wide.read
#print axioms MooreDensity.DetBox.Wide.pool
#print axioms MooreDensity.DetBox.Wide.pooled
#print axioms MooreDensity.DetBox.Wide.record
#print axioms MooreDensity.DetBox.Wide.Scale.in_pool
#print axioms MooreDensity.DetBox.Wide.orientation_bound
#print axioms MooreDensity.DetBox.middlePass
#print axioms MooreDensity.DetBox.passBit
#print axioms MooreDensity.DetBox.prePairs
#print axioms MooreDensity.DetBox.prePairs_exact
#print axioms MooreDensity.DetBox.prePairs_bound
#print axioms MooreDensity.DetBox.preProduct
#print axioms MooreDensity.DetBox.preProduct_bound
#print axioms MooreDensity.DetBox.Wide.initial
#print axioms MooreDensity.DetBox.Wide.cop_initial
#print axioms MooreDensity.DetBox.Wide.count_initial
#print axioms MooreDensity.DetBox.Wide.initial_mem
#print axioms MooreDensity.DetBox.Wide.high
#print axioms MooreDensity.DetBox.Wide.offset
#print axioms MooreDensity.DetBox.Wide.expansion
#print axioms MooreDensity.DetBox.Wide.firstU
#print axioms MooreDensity.DetBox.Wide.pre
#print axioms MooreDensity.DetBox.Wide.reduce_u
#print axioms MooreDensity.DetBox.sliceX
#print axioms MooreDensity.DetBox.sliceY
#print axioms MooreDensity.DetBox.densityX
#print axioms MooreDensity.DetBox.densityY
#print axioms MooreDensity.DetBox.sliceX_lift
#print axioms MooreDensity.DetBox.sliceY_lift
#print axioms MooreDensity.DetBox.densityY_exact
#print axioms MooreDensity.DetBox.densityX_exact
#print axioms MooreDensity.DetBox.densityX_bounds
#print axioms MooreDensity.DetBox.densityY_bounds
#print axioms MooreDensity.DetBox.shiftedX
#print axioms MooreDensity.DetBox.shiftedY
#print axioms MooreDensity.DetBox.shiftedX_period
#print axioms MooreDensity.DetBox.shiftedY_period
#print axioms MooreDensity.DetBox.shiftedX_range
#print axioms MooreDensity.DetBox.shiftedY_range
#print axioms MooreDensity.DetBox.shift_square_sum
#print axioms MooreDensity.DetBox.shift_square_sum_two
#print axioms MooreDensity.DetBox.shiftedX_mean
#print axioms MooreDensity.DetBox.shiftedY_mean
#print axioms MooreDensity.Soft.SliceShape
#print axioms MooreDensity.Soft.sliceFactor
#print axioms MooreDensity.Soft.sliceFactor_ge_one
#print axioms MooreDensity.Soft.SliceShape.prod
#print axioms MooreDensity.Soft.slice_inverse_mass
#print axioms MooreDensity.Soft.slice_numerics
#print axioms MooreDensity.Soft.slice_numerics_cases
#print axioms MooreDensity.DetBox.Wide.sliceExponent
#print axioms MooreDensity.DetBox.Wide.sliceExponent_range
#print axioms MooreDensity.DetBox.Wide.clippedShift
#print axioms MooreDensity.DetBox.Wide.clippedX
#print axioms MooreDensity.DetBox.Wide.clippedY
#print axioms MooreDensity.DetBox.Wide.sliceRate
#print axioms MooreDensity.DetBox.Wide.clipped_range
#print axioms MooreDensity.DetBox.Wide.clipped_period
#print axioms MooreDensity.DetBox.Wide.clipped_mean
#print axioms MooreDensity.DetBox.Wide.sliceShape
#print axioms MooreDensity.DetBox.Wide.clipped_triple
#print axioms MooreDensity.DetBox.Wide.shift_sieve
#print axioms MooreDensity.DetBox.Wide.shift_sieve_both
#print axioms MooreDensity.DetBox.Wide.clippedX_hit
#print axioms MooreDensity.DetBox.Wide.clippedY_hit
#print axioms MooreDensity.DetBox.Wide.tilt
#print axioms MooreDensity.DetBox.Wide.shift_cost
#print axioms MooreDensity.DetBox.Wide.axis
#print axioms MooreDensity.DetBox.Wide.digit
#print axioms MooreDensity.DetBox.Wide.digit_cases
#print axioms MooreDensity.DetBox.Wide.axis_size
#print axioms MooreDensity.DetBox.Wide.axis_ratio
#print axioms MooreDensity.DetBox.Wide.atoms
#print axioms MooreDensity.DetBox.Wide.decode
#print axioms MooreDensity.DetBox.Wide.sliver
#print axioms MooreDensity.DetBox.Wide.slices
#print axioms MooreDensity.DetBox.Wide.sliver_bound
#print axioms MooreDensity.DetBox.averageWeight
#print axioms MooreDensity.DetBox.Average.nonneg
#print axioms MooreDensity.DetBox.average
#print axioms MooreDensity.DetBox.Wide.averageWeight_nonneg
#print axioms MooreDensity.DetBox.Wide.pre_factor
#print axioms MooreDensity.DetBox.Wide.pre_mem
#print axioms MooreDensity.DetBox.Wide.quot_lt
#print axioms MooreDensity.DetBox.Wide.Scale.ranges
#print axioms MooreDensity.DetBox.Wide.cover
#print axioms MooreDensity.DetBox.aniso_average
#print axioms MooreDensity.DetBox.aniso_short
#print axioms MooreDensity.DetBox.aniso_counting
#print axioms MooreDensity.DetBox.Wide.compressed
#print axioms MooreDensity.DetBox.Wide.small_tail
#print axioms MooreDensity.DetBox.split_large_square
#print axioms MooreDensity.DetBox.inverse_tail
#print axioms MooreDensity.DetBox.squareExcess
#print axioms MooreDensity.DetBox.square_excess_bound
#print axioms MooreDensity.DetBox.square_excess_zero
#print axioms MooreDensity.DetBox.Wide.Whole
#print axioms MooreDensity.DetBox.Wide.whole_classes
#print axioms MooreDensity.DetBox.Wide.whole_two
#print axioms MooreDensity.DetBox.Wide.whole_zero_one
#print axioms MooreDensity.DetBox.Wide.whole_zero_one_orders
#print axioms MooreDensity.DetBox.Wide.whole_zero_one_real

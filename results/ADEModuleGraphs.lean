/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:49:12 +08:00
-/
module

public import CatLib.Models.SlTwo.QuantumRibbon
public import CatLib.Models.SlTwo.QuantumModuleProducts

/-! # The ADE classification for SU(2) module categories

For every indecomposable nonzero finite semisimple module category over
the complex SU(2) model at positive level, the action of spin one half
has an ADE graph of Coxeter number equal to the level plus two. Every graph
isomorphism lifts to a module equivalence, including in types E₇ and E₈.
Every prescribed ADE graph at positive level occurs, including the
exceptional diagrams at levels 10, 16 and 28.
-/

open CatLib

/-! ## Classification by rank on the two quotients

At positive level, module equivalence classes correspond to the ranks
allowed by `IsModuleRank`. The quotient uses the existing semisimple
module models with small Hom spaces and objects in universe one.
Every label occurs on right modules over a connected separable algebra.
For actions in arbitrary universes, `moduleClassOf` computes the same
class, and equality detects module equivalence across universes.

At all levels, the algebra classification uses the isomorphism classes
of connected étale algebras. At positive level passing to right modules
embeds these classes into the first quotient. The image consists exactly
of the ranks for A, even D, E₆ and E₈.
-/
#check ClassifiedBy.exists_iff
#check ClassifiedBy.equiv_iff
#check ClassifiedBy.unique
#check ClassifiedBy.existsUnique_class_iff
#check ClassifiedBy.classesEquiv_mk
#check ClassifiedBy.representative
#check ClassifiedBy.ofEquiv
#check ClassifiedBy.ofLabels
#check SlTwo.SU2.module_classifiedBy_rank
#check SlTwo.SU2.moduleClassesEquiv
#check SlTwo.SU2.moduleClassesEquiv_mk
#check SlTwo.SU2.moduleClassOf
#check SlTwo.SU2.moduleClassesEquiv_classOf
#check SlTwo.SU2.moduleClassOf_model
#check SlTwo.SU2.moduleClassOf_eq_mk_iff
#check SlTwo.SU2.moduleClassOf_eq_iff
#check SlTwo.SU2.IsExtensionRank
#check SlTwo.SU2.extension_classifiedBy_rank
#check SlTwo.SU2.extensionClassesEquiv
#check SlTwo.SU2.extensionClassesEquiv_of
#check SlTwo.SU2.extensionToModuleClass
#check SlTwo.SU2.extensionToModuleClass_of
#check SlTwo.SU2.mem_range_extensionToModuleClass

/-! ## The actual action on simple module objects -/
#check SlTwo.SU2.ade_moduleGraph
#check IsADEModuleGraph.small
#check IsADEModuleGraph.shape_of_adjacency
#check SlTwo.RecouplingData.spinHalf_generator
#check SlTwo.RecouplingData.spinHalf_loop
#check SlTwo.RecouplingData.ade_moduleGraph
#check IsTensorGenerator.ade_moduleGraph
#check IsTensorGenerator.action_connected
#check Semisimple.adjunction_weights
#check Frobenius.SmallGraph.loopless_of_negative

/-! ## ADE diagrams and their Coxeter numbers -/
#check RootedGraph.Arm
#check RootedGraph.IsADEAt
#check RootedGraph.exists_ade_of_perron_lt_two
#check RootedGraph.dynkin_of_eigenvalue

/-! ## Realization and equivalence of actions

At a fixed Coxeter number, the number of vertices distinguishes the
unrooted diagrams. The spin-half matrix determines every action matrix.
A matching of vertices lifts first to an intertwiner preserving the
counit of the self-adjunction, then to a module equivalence by extension
from tensor powers. The Hom universes of the two categories can differ.
-/
#check module_equivalence_of_action_graph
#check SlTwo.RecouplingData.spinHalf_support
#check SlTwo.RecouplingData.spinHalf_recognition
#check SlTwo.RecouplingData.module_equiv_iff_spinHalf
#check RootedGraph.unrootedIso_iff_card
#check SlTwo.SU2.EvenLevel.separable
#check SlTwo.SU2.module_action_of_spinHalf
#check SlTwo.SU2.module_equiv_of_action
#check SlTwo.SU2.module_realization
#check SlTwo.SU2.module_realization_iff
#check SlTwo.SU2.IsModuleRank
#check SlTwo.SU2.module_rank_iff
#check SlTwo.SU2.module_equiv_iff_rank
#check SlTwo.SU2.module_model
#check SlTwo.SU2.module_equiv_of_rank
#check SlTwo.SU2.module_equiv_iff_graph_iso

/-! ## The exceptional noncommutative model

At level 16 a multiplication supported at weights 0, 8 and 16 yields
the E₇ module category. A split integral Gram factor determines the
induction matrix up to a permutation of columns. Its vacuum row fixes
the regular module, so a matching of actions gives an algebra isomorphism
for any connected separable algebra on this carrier.
-/
#check SlTwo.SU2.E7.algebra
#check SlTwo.SU2.E7.mult
#check SlTwo.SU2.E7.connected
#check SlTwo.SU2.E7.separable
#check SlTwo.SU2.E7.rank
#check SlTwo.SU2.E7.graph
#check SlTwo.SU2.E7.not_commutative
#check SlTwo.SU2.iso_of_induction_factor
#check SlTwo.SU2.model_of_rank

/-! ## Commutative algebras of trivial twist

A connected rigid commutative algebra with trivial twist and nonzero
dimension has one of four possible underlying objects. The graph of its
right modules excludes odd D and E₇. Each remaining graph is realized by
a unique connected étale algebra up to isomorphism.
-/
#check connectedEtale_of_perfect_pairing
#check SlTwo.SU2.extension_support
#check SlTwo.SU2.extension_support_rank
#check SlTwo.SU2.induction_gram_support
#check SlTwo.SU2.extension_graph_of_perfect_pairing
#check RootedGraph.IsExtensionDiagram.even_fork
#check RootedGraph.IsExtensionDiagram.no_e7

/-! ## Existence and uniqueness

The vacuum realizes the A series, and the regular algebra of the highest
weight boson realizes the even D series. The E₆ algebra is constructed
using the fixed vector for the recoupling of three weight-six lines. For
connected étale algebras Morita equivalence implies isomorphism.
The E₈ algebra at level 28 has one copy of each of the weights
0, 10, 18 and 28. The module rank determines its isomorphism class.
-/
#check IsConnectedEtaleAlgebraObject.morita_iff_iso
#check SlTwo.SU2.mon_iso_of_module_rank
#check SlTwo.SU2.mon_iso_iff_module_rank
#check FusionCenter.PositiveRibbon.connectedEtale_iff_exactPairing
#check FusionCenter.PositiveRibbon.connectedEtale_iff_normalized
#check SlTwo.SU2.iso_of_module_rank
#check SlTwo.SU2.vacuum_rank
#check SlTwo.SU2.vacuum_unique
#check SlTwo.SU2.Boson.etale
#check SlTwo.SU2.Boson.rank
#check SlTwo.SU2.Boson.unique
#check SlTwo.SU2.e6_unique
#check SlTwo.SU2.Boson.graph
#check SlTwo.SU2.E6.fixed
#check SlTwo.SU2.E6.etale
#check SlTwo.SU2.E6.graph
#check SlTwo.SU2.E6.unique
#check SlTwo.SU2.E8.etale
#check SlTwo.SU2.E8.mult
#check SlTwo.SU2.E8.rank
#check SlTwo.SU2.E8.graph
#check SlTwo.SU2.E8.unique
#check SlTwo.SU2.extension_classification
#check SlTwo.SU2.mon_iso_iff_graph_iso
#check SlTwo.SU2.extension_realization
#check SlTwo.SU2.extension_realization_iff

-- At positive level the classification holds on the divided-power tilting
-- quotient at the principal root. For algebras we use the braiding
-- transported by the spin-half preserving tensor equivalence.
open CatLib.QuantumSL2.Weyl
open scoped CatLib.QuantumSL2.Weyl.Principal
#check Principal.spinHalf_multiplicity
#check Principal.ade_moduleGraph
#check Principal.moduleClassesEquiv
#check Principal.module_classifiedBy_rank
#check Principal.module_equiv_iff_rank
#check Principal.module_equiv_iff_standard
#check Principal.module_equiv_iff_graph_iso
#check Principal.module_representative
#check Principal.module_realization_iff
#check Principal.exceptional_module_exists_unique
#check Principal.braidedEquivalence
#check Principal.extensionClassesEquiv
#check Principal.extension_classifiedBy_rank
#check Principal.mon_iso_iff_module_rank
#check Principal.E8.algebra
#check Principal.E8.etale
#check Principal.E8.mult
#check Principal.E8.rank

-- The transported ribbon structure has the standard twist on each Weyl
-- simple. Every connected étale algebra has trivial twist.
#check Principal.ribbon_equivalent
#check Principal.isModular
#check Principal.positive
#check Principal.twist_simpleObject
#check Principal.twist_etale
#check Principal.E8.twist

-- Nonzero and indecomposable can also be tested on product decompositions.
#check CatLib.nonzero_indecomposable_iff_simpleSupport
#check Principal.ade_moduleGraph_of_products
#check Principal.module_realization_products

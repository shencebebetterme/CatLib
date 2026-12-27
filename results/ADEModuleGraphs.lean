/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:49:12 +08:00
-/
module

public import CatLib.Models.SlTwo.ExtensionRealization

/-! # The ADE restriction for SU(2) module categories

For every indecomposable nonzero finite semisimple module category over
the complex SU(2) model, the action of spin one half has an ADE fusion
graph of Coxeter number equal to the level plus two. Every graph
isomorphism lifts to a module equivalence, including in types E₇ and E₈.
For A, D and E₆ we also realize every prescribed graph.
-/

open CatLib

/-! ## The actual action on simple module objects -/
#check SlTwo.SU2.ade_moduleGraph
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
#check RootedGraph.unrootedIso_iff_card
#check SlTwo.SU2.EvenLevel.separable
#check SlTwo.SU2.module_action_of_spinHalf
#check SlTwo.SU2.module_equiv_of_action
#check SlTwo.SU2.module_realization
#check SlTwo.SU2.module_equiv_of_rank
#check SlTwo.SU2.module_equiv_iff_graph_iso

/-! ## Commutative algebras of trivial twist

A connected rigid commutative algebra with trivial twist and nonzero
dimension has one of four possible underlying objects. The graph of its
right modules excludes odd D and E₇. Realization and uniqueness of the
algebra structure for each allowed graph are separate questions.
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
Thus the module rank determines the algebra even for E₈. Existence
of the rank-eight algebra at level 28 is still open here.
-/
#check IsConnectedEtaleAlgebraObject.morita_iff_iso
#check SlTwo.SU2.mon_iso_of_module_rank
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
#check SlTwo.SU2.extension_classification
#check SlTwo.SU2.mon_iso_iff_graph_iso
#check SlTwo.SU2.extension_realization

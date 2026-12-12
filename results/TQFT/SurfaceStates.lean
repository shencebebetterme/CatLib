module

public import CatLib.TQFT.GradedBlocks
public import CatLib.TQFT.HandleChoices
public import CatLib.TQFT.MarkedBlocks
public import CatLib.TQFT.SeparatingSewing
public import CatLib.TQFT.TorusBasis
public import CatLib.TQFT.TreeBlocks
public import CatLib.TQFT.TreeMoves

/-!
# Modular tensor categories and surface states

The connected block `V(g,L)` is the tensor-unit Hom space of an ordered
tensor of handles and labels. These results concern algebraic coordinates
and sewing along specified cuts. Geometric marking independence and
the full mapping class group action require additional relations.
-/

open CatLib CatLib.ModularFunctor

/-! ## Handles and elementary surfaces

The coevaluation into the `i`-th handle summand is the basis vector of
the torus. On the sphere two opposite markings give `Hom(X,Y)`.
-/
#check handle
#check handleToCanonical_eq
#check block
#check blockMap_comp
#check blockCongr
#check markedBlock
#check propagateVacuum
#check sphereZero
#check sphereOne
#check sphereTwo
#check sphereThree
#check sphereThree_finrank
#check torusCoordinates
#check torusBasis_apply

/-! ## Cutting and sewing

Separating gluing uses two tensor factors. Cutting a handle inserts the
pair `Xᵢ, Xᵢᘁ` on a single surface. The maps are linear equivalences.
-/
#check fourPointSewing
#check fourPoint_finrank
#check separatingSewing
#check separating_finrank
#check handleSewing
#check handleSewing_cup
#check handleSewing_finrank
#check allHandleSewing

/-! ## Fusion trees and multiplicities

Each fork keeps its full trivalent Hom space. The `F` and `R` matrices
use independent bases for every multiplicity space.
-/
#check leftChannels
#check rightChannels
#check FusionTree.space
#check FusionTree.realize_join
#check FusionTree.changeTree_trans
#check FusionTree.changeTree_fMove
#check FusionTree.exchange_join
#check FusionTree.surfaceEquiv
#check FusionTree.standardSurfaceEquiv
#check fMove
#check fMatrix_expansion
#check rMove
#check rMatrix_expansion
#check rMatrix_balancing

/-! ## Generalized Verlinde formula

A handle has character `K / dⱼ²`. For `s = S / D` with `D² = K`,
the dimension in the coefficient field is
`∑ j, s₀ⱼ^(2−2g−n) ∏ₐ sᵢₐⱼ`. Incoming labels contribute dual classes.
-/
#check FusionCenter.finrank_hom_simple_of_characters
#check handle_class
#check handle_character
#check handle_diagonalization
#check block_finrank
#check closed_finrank
#check surfaceS_vacuum_ne_zero
#check verlinde
#check marked_verlinde


/-! ## Pointed categories

Even without a braiding, the ordered algebraic block has one copy of
the genus-zero space for each tuple of handle colors. Simple labels must
fuse to the unit. For homogeneous lines this means `g₁ ⋯ gₙ = 1`.
-/
#check pointedCoordinates
#check pointed_closed_finrank
#check pointed_selection
#check TwistedGradedVec.gradedClosed
#check TwistedGradedVec.gradedCoordinates
#check TwistedGradedVec.graded_selection

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 22:49:47 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylVectorPivot
public import CatLib.LieTheory.HighestWeight.ClebschGordan
public import CatLib.HopfAlgebra.Quantum.InverseRibbonElement
public import CatLib.TensorCategory.Ribbon.DiagramEvaluation
public import CatLib.TensorCategory.Ribbon.SkeinCoefficients
public import CatLib.TensorCategory.Ribbon.BraidClosure
public import CatLib.HopfAlgebra.FiniteModuleRep.PivotTwist
public import CatLib.Modular.HopfLink
public import CatLib.TensorCategory.Ribbon.SimpleDimension
public import CatLib.TensorCategory.Ribbon.Hierarchy
public import CatLib.TensorCategory.Ribbon.NegligibleMorphisms
import CatLib.RepresentationTheory.OrientedBrauer.Evaluation
import CatLib.Models.SlTwo.SU2
import CatLib.Models.SlTwo.GenericClebschGordan
import CatLib.HopfAlgebra.Quantum.DividedPowerPivot
import CatLib.Modular.WZW.LongestRibbon
import CatLib.Modular.WZW.TripleEdgeAction
import CatLib.LieTheory.HighestWeight.WeylCharacter
import CatLib.Models.FiniteVectorSpaces
import CatLib.HopfAlgebra.Coalgebra
import CatLib.CategoryTheory.Monoidal.Duality.TensorMates
import CatLib.Modular.NormalizedDualMates
import CatLib.HopfAlgebra.FiniteModuleRep.Drinfeld
import CatLib.HopfAlgebra.Quantum.DrinfeldConjugation
import CatLib.HopfAlgebra.Quantum.SL2.Uniqueness
import CatLib.TensorCategory.Ribbon.DrinfeldComparison
import CatLib.FusionCategory.Center.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Character

/-! # Chapter 2. Ribbon Categories -/

namespace books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors
open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib
section Chapter02

/-! ## 2.1. Rigid monoidal categories -/

-- Definition 2.1.1 · pp. 29–30. BK's right dual V* is Mathlib's Vᘁ.
-- An exact pairing has coevaluation 𝟙 → V ⊗ V* and evaluation V* ⊗ V → 𝟙,
-- satisfying the two snake identities. The left dual *V has the reversed pair.
#check ExactPairing
#check HasRightDual
#check HasLeftDual

-- Definition 2.1.2 · p. 30. Every object admits duals on both sides.
#check RigidCategory

-- Example 2.1.3 · p. 30. Coevaluation sends 1 to ∑ vᵢ ⊗ vⁱ, independent of basis,
-- since this tensor represents the identity. The snake is basis reconstruction.
#check FGModuleCat.rightRigidCategory
#check Module.Basis.sum_repr

-- Example 2.1.4 · p. 30. Finite-dimensional modules for a Hopf algebra with invertible
-- antipode have action (aφ)(v)=φ(S(a)v) on the right dual; the inverse antipode gives
-- the left dual. The EGNO condition and the group representation case are formalized.
#check HasBijectiveAntipode
#check Representation.dual

-- Lemma 2.1.5 · p. 30. The comparison between right pairings intertwines evaluation
-- and coevaluation. It is already determined by coevaluation.
#check rightDualIso
#check rightDualIso_evaluation
#check rightDualIso_unique

-- (2.1.12) · p. 30. A pairing exhibiting Y as the right dual of X exhibits X as the
-- left dual of Y. The analogous assertion holds with the sides reversed.
#check hasLeftDualRightDual
#check hasRightDualLeftDual

-- Lemma 2.1.6 · p. 31. Moving V to the other side of either Hom produces its right
-- dual. Transposing f gives the contravariant mate f*. Composition reverses.
#check tensorRightHomEquiv
#check tensorLeftHomEquiv
#check comp_rightAdjointMate

-- Proposition 2.1.8 · p. 31. In an abelian rigid category with biadditive tensor,
-- tensoring a short exact sequence on either side preserves exactness.
#check tensorRight_shortExact
#check tensorLeft_shortExact

-- Definition 2.1.9 · p. 32. Impose [V]=[U]+[W] on each short exact sequence
-- 0 → U → V → W → 0. Exact tensor induces [U][V]=[U⊗V]; braiding commutes these
-- generators. The finite-length additive description has the simples as its basis.
#check GrothendieckRing.of_shortExact
#check GrothendieckRing.of_tensor
#check GrothendieckGroup

section
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
example (X Y : C) : GrothendieckRing.of X * GrothendieckRing.of Y =
    GrothendieckRing.of Y * GrothendieckRing.of X := by
  simpa only [GrothendieckRing.of_tensor] using GrothendieckRing.of_iso (β_ X Y)
end

-- Example 2.1.10 · p. 32. Statement only for the classical Grothendieck
-- ring identification. The quantum ring identification is proved below.
-- For sl₂, Vₘ⊗Vₙ contains once each Vₖ with |m−n|≤k≤m+n and m+n+k even.
-- The resulting character ring is ℤ[x,x⁻¹] invariant under inversion; generic q gives
-- the same ring. For V₂ ⊗ V₃ the occurring highest weights are 1,3,5.
example : (Finset.range 6).filter (fun k => 1 ≤ k ∧ Even (2 + 3 + k)) = {1, 3, 5} := by decide
-- For m ≤ n the product has exactly the terms n−m+2i, 0 ≤ i ≤ m.
-- The coefficient at n+1 after multiplication by x−x⁻¹ recovers the simple
-- multiplicity, giving a unique integral expansion of every invariant character.
#check LieTheory.slTwo_character_identity
#check LieTheory.RankOne.clebsch_gordan
#check LieTheory.RankOne.expansion_coeff
#check LieTheory.RankOne.character_ring
-- The full generic quantum representation ring is the invariant Laurent
-- ring. A simple of weight n maps to its string. The same strings give
-- a direct sum decomposition of the actual tensor product.
#check SlTwo.Generic.characterRingEquiv
#check SlTwo.Generic.characterRingEquiv_cls
#check SlTwo.Generic.characterEquiv_expansion
#check SlTwo.Generic.tensorStrings
#check SlTwo.Generic.split
#check SlTwo.Generic.cls_zero
#check SlTwo.Generic.clebschGordan
#check SlTwo.Generic.commute
-- For comparison, the level-k category has a truncated tensor rule.
#check SlTwo.SU2.tensorLines

-- Lemma 2.1.11 · pp. 32–33. Under the unit and reversed-tensor dual identifications
-- (αᵤᵥ𝓌)* = α𝓌*ᵥ*ᵤ*. Dualizing a crossing gives the crossing on the two duals.
-- For (v–vi), contract both pairs after moving W* past V*⊗V.
-- Dually, insert both cups then move V*
-- past W⊗W*. Both choices of over/undercrossing give the same contraction or insertion.
#check ExactPairing.tensor
#check rightDualTensorIso
#check exactPairing_mate_associator
#check exactPairing_mate_braiding
#check exactPairing_mate_inverse_braiding
#check BraidedFusionTrace.rightDualTensor_braiding
#check exactPairing_tensor_evaluation_braiding
#check exactPairing_tensor_evaluation_inverse_braiding
#check exactPairing_tensor_coevaluation_braiding
#check exactPairing_tensor_coevaluation_inverse_braiding
-- Bending a single input strand gives the corresponding crossing on a dual.
#check braiding_dual_mate
#check inverse_braiding_dual_mate

/-! ## 2.2. Ribbon categories -/

-- Definition 2.2.1 · p. 33. The natural δ : V ≅ V** is monoidal, equals the identity
-- on the unit, and δ_{V*}=(δ_V*)⁻¹ (dualize δ_V on the right). BK uses the equivalent
-- twist presentation in (2.2.7–10). The associated pivot in Lean is obtained by
-- first twisting and then applying the Drinfeld isomorphism.
#check RibbonCategory
#check BraidingTwist.toPivotal
#check pivotal_unit_component
#check pivotal_dual_component

-- Lemma 2.2.2 · pp. 33–34. BK's ψ points from V** to V and is the inverse
-- of EGNO's Drinfeld comparison. The tensor formula includes the double-dual
-- tensor constraint. On the dual the two outer maps are δ_{V*}⁻¹ and δ_V*.
-- The unit proof uses the balancing available in a ribbon category.
#check drinfeldIso
#check drinfeldIso_inv_tensor
#check BraidingTwist.drinfeldIso_inv_unit
#check RibbonStructure.drinfeldIso_inv_dual
-- θ=ψδ obeys the twist tensor, unit and dual laws. The constructions recover θ.
#check FusionCenter.pivotalBraidingTwist
#check BraidingTwist.pivot_comp_drinfeld_inv
#check BraidingTwist.tensor
#check FusionCenter.twist_tensorUnit
#check RibbonStructure.ribbon

-- Corollary 2.2.3 · p. 34. For a symmetric rigid category the identity twist gives
-- δ=ψ⁻¹. The two crossings in the balancing axiom cancel.
#check symmetricRibbon

-- Proposition 2.2.4 · p. 34. Statement only. Finite-dimensional type-one modules
-- form a ribbon category with balancing δ_V=q^(2ρ). The positive-root word is
-- group-like, implements S², and yields a pivotal map to the bidual. It acts on
-- weight λ by q^((2ρ,λ)). The canonical braiding from the completed universal R
-- and the ribbon compatibility of its twist remain open at general rank.
#check QuantumGroup.torusWord_on_weight
#check QuantumGroup.twoRho_on_weight
#check QuantumGroup.antipode_sq_twoRho
#check QuantumGroup.exists_twoRho_pivotal
#check FiniteModuleRep.pivotalOfGroupLike_apply
-- The same pivot works on Lusztig's divided-power specialization.
-- At WZW levels its restriction to a full subcategory is ribbon.
#check QuantumGroup.Lusztig.antipode_sq_of_wordPairing
#check QuantumGroup.Lusztig.pivotalOfWord
#check WZW.DynkinType.LongestAction.pivotal_component
#check WZW.DynkinType.LongestAction.ambientRibbonCategory

-- Lemma 2.2.5 · p. 34. Statement only. Write R₂₁⁻¹=∑ aⱼ⊗bⱼ. In the completion,
-- u⁻¹=∑ S⁻¹(aⱼ)bⱼ and the twist is the central operator u⁻¹ q^(2ρ).
-- For an ordinary quasitriangular Hopf algebra CatLib identifies the map on
-- modules and proves the inverse formula in EGNO's convention ∑ bᵢ S²(aᵢ).
#check FiniteModuleRep.drinfeldIso_apply
#check QuasitriangularStructure.drinfeldUnit_inv_val
#check QuasitriangularStructure.antipode_sq_conjugate
-- For an ordinary R-matrix the flipped inverse gives precisely ∑ S⁻¹(aⱼ)bⱼ,
-- and u⁻¹ times any pivot implementing S² is central.
#check QuasitriangularStructure.drinfeldUnit_inv_inverseFlippedR
#check QuasitriangularStructure.drinfeld_pivot_central
#check FiniteModuleRep.pivot_comp_drinfeld_inverse
-- At integral WZW levels the longest-word crossing gives the
-- Drinfeld factor on the highest vector and the twist on the simple.
#check WZW.DynkinType.longestAction
#check WZW.DynkinType.LongestAction.drinfeld_highest
#check WZW.DynkinType.LongestAction.line_twist

-- Theorem 2.2.7 · p. 35. Statement only as printed. Drinfeld's category admits a ribbon
-- structure with twist exp(πiD/κ), D the quadratic Casimir; the text specifies the usual
-- vector-space dual, evaluation, coevaluation and double-dual identification.
-- Taken literally, those four ordinary maps give classical dimension in (2.3.8), while
-- the ribbon-equivalent quantum sl₂ category gives [2]=q+q⁻¹ for its fundamental module.
-- Thus the comparison requires normalized duality data for the nontrivial KZ associator.
-- Here is the numerical obstruction at every irrational parameter.
theorem generic_quantum_dimension_ne_two {κ : ℂ} (irr : ∀ r : ℚ, κ ≠ (r : ℂ)) :
    let q := (SlTwo.genericParameter 1 κ : ℂ)
    q + q⁻¹ ≠ 2 := by
  let q := (SlTwo.genericParameter 1 κ : ℂ)
  have hn : q ≠ 0 := (SlTwo.genericParameter 1 κ).ne_zero
  have ho : orderOf (q ^ 2) = 0 := SlTwo.orderOf_exp_parameter_sq irr one_ne_zero
  change q + q⁻¹ ≠ 2
  intro he
  have hs : (q - 1)^2 = 0 := by
    field_simp at he
    linear_combination he
  have h1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  simp [h1] at ho

-- Example 2.2.8 · p. 35. Multiplying the ordinary pivotal map on the irreducible sl₂
-- module Vₙ by (−1)ⁿ gives another ribbon structure: the parity sign multiplies on tensors.
example (m n : ℕ) : (-1 : ℤ) ^ (m+n) = (-1 : ℤ)^m * (-1 : ℤ)^n := pow_add _ _ _

/-! ## 2.3. Graphical calculus for morphisms -/

-- (2.3.1–5) · pp. 35–37. Read strands from bottom to top. Juxtaposition tensors;
-- stacking composes. A cap evaluates, a cup coevaluates, and a crossing braids.
#check MonoidalCategoryStruct.tensorHom
#check ExactPairing.evaluation'
#check ExactPairing.coevaluation'

-- Remark 2.3.1 · pp. 37–38. Planar diagrams suppress associators and the pivotal
-- identification. Sliding an arrow through a cup transposes it; sliding a crossing
-- past a contraction uses naturality. Straightening a bend uses a snake identity.
#check coevaluation_comp_rightAdjointMate
#check BraidedCategory.braiding_naturality

-- Definition 2.3.2 · p. 39. Closing an endomorphism gives its trace in End(𝟙).
-- The quantum dimension is the trace of the identity. The closure theorem evaluates
-- it using any chosen right pairing (one cup, twist, crossing and cap).
#check RibbonStructure.trace
#check RibbonStructure.trace_eq_closure_of_pairing
#check RibbonCategory.trace_eq
#check RibbonStructure.trace_mate
#check RibbonStructure.trace_cyclic

-- Definition 2.3.4 · pp. 39–40. A tangle is an isotopy class of disjoint embedded curves
-- in ℝ²×[0,1] with prescribed boundary lines. A closed tangle is a link, a connected
-- closed tangle a knot. Ordinary isotopy forgets the twist of a strand.

-- Definition 2.3.5 · p. 40. For a framed tangle replace curves by disjoint oriented-face
-- ribbons, meeting the boundary along their bases with the prescribed framing.
-- Closed ribbons are annuli.

-- Definition 2.3.6 · p. 40. A generalized ribbon tangle also admits untwisted coupons
-- whose top and bottom edges can contain the bases of ribbons.

-- Definition 2.3.7 · pp. 40–41. Color each directed ribbon by an object. Color a coupon
-- by a morphism between the ordered boundary tensors, dualizing against the orientation
-- and using 𝟙 for an empty tensor. Blackboard framing places the ribbons in the diagram plane.

-- Theorem 2.3.8 (Reshetikhin–Turaev) · p. 42. Statement only. If parallel composites of
-- ribbon structural maps and given coupon maps give isotopic colored framed tangles,
-- their values in the ribbon category agree.
-- For symmetric target categories the evaluation of an oriented Brauer expression
-- respects the defining algebraic relations of the diagram category.
#check OrientedBrauer.value_eq
-- Arbitrary braided ribbon targets satisfy the algebraic moves for colored coupons,
-- crossings, snakes, balancing, and the three-strand braid relation inside larger diagrams.
#check RibbonDiagram.eval_move

-- Example 2.3.9 · p. 42. Twisting a two-strand ribbon equals twisting both factors and
-- making a full crossing of the two strands.
#check BraidingTwist.tensor

-- Theorem 2.3.10 (Reshetikhin–Turaev) · pp. 42–43. Statement only. Evaluation of a
-- colored ribbon tangle yields an isotopy-invariant morphism between its two boundary
-- tensors (up to the canonical structural identifications).
-- The corresponding functor on algebraically presented symmetric diagrams is explicit.
#check OrientedBrauer.evaluate
#check RibbonDiagram.evaluation

-- Corollary 2.3.11 · p. 43. Statement only. A colored framed link has empty input and
-- output, hence gives an isotopy-invariant scalar in End(𝟙)=k. Quantum-group link
-- invariants expand in 1/κ with finite-type (Vassiliev) coefficients.
#check TensorCategory.unitEndEquiv
-- When the two crossing resolutions agree at the classical specialization, the alternating
-- resolution of more than r double points has zero degree-r coefficient.
#check ArtinBraid.closure_conjugate
#check Vassiliev.coefficient_resolution_eq_zero

-- Proposition 2.3.12 · p. 43. Closing a strand after reversal takes the mate
-- of its endomorphism and preserves the trace, in particular dim(V*)=dim(V).
-- Statement only for reversal inside an arbitrary colored tangle.
#check RibbonStructure.trace_mate
#check RibbonStructure.trace_id_dual
-- Coupons slide across a bend with their mates, including under composition and tensor.
#check RibbonDiagram.Move.turnCup
#check RibbonDiagram.Move.turnCap
#check RibbonDiagram.Move.reverseStack

/-! ## 2.4. Semisimple categories -/

-- (2.4.1–6) · p. 44. Duality involutes the simple labels and fixes the unit label 0.
-- Nᵢⱼᵏ counts Hom(Vₖ,Vᵢ⊗Vⱼ), equivalently Hom(𝟙,Vᵢ⊗Vⱼ⊗Vₖ*). Braiding exchanges
-- i and j, and rigidity identifies the two dual multiplicities; Nᵢⱼ⁰=δᵢ,ⱼ*.
-- θᵢ and dᵢ are equal on duals, θ₀=d₀=1 and dᵢdⱼ=∑ₖ Nᵢⱼᵏdₖ.
-- EGNO's checked label results use finite fusion categories over an algebraically closed field.
#check fusionDualClass_involutive
#check fusionMultiplicity
#check fusionMatrix_rightDual
#check fusionMultiplicity_unit

-- Lemma 2.4.1 · p. 44. A simple object has nonzero ribbon dimension. The cap splits
-- onto the simple tensor unit, and rigidity and End(Vᵢ)=k force its section to be a
-- multiple of the nonzero cup. Their composite is therefore nonzero.
#check simpleRibbonDimension_ne_zero

-- Remark 2.4.2 · pp. 44–45. Choosing scalar identifications (Vᵢ)* ≅ V_{i*}
-- coherently with δ can be impossible (the odd sl₂ simples have alternating forms).
-- The regular kernel R=⊕ᵢ Vᵢ⊠Vᵢ* in the ind-completion nevertheless has a canonical
-- interchange symmetry. Tensoring gives the self-dual H=⊕ᵢ Vᵢ⊗Vᵢ*. The finite sum is:
#check handleObject

end Chapter02
end books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors

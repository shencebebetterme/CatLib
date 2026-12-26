/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:51:36 +08:00
-/
module

public import CatLib.QuantumTopology.DeligneUniversal
public import CatLib.QuantumTopology.DeligneMoments
public import CatLib.FusionCategory.ImageDecomposition

/-! # The exterior product of complementary braided embeddings

The same functor that defines CatLib's equivalence via right exact
extension satisfies the two componentwise conditions used in R569.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory FusionImage DeligneTensorProduct
attribute [local instance] productBraiding Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C D E : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D] [BraidedFusionCategory k E]
    (F : C ⥤ E) [F.Additive] [F.Linear k] [F.Braided]
    (G : D ⥤ E) [G.Additive] [G.Linear k] [G.Braided]

theorem pairDeligne [CharZero k] (ff : F.FullyFaithful) (gg : G.FullyFaithful)
    (test : ∀ W, G.essImage W ↔ ∀ X, Centralizes (F.obj X) W) (nd : IsMugerNondegenerate C) :
    CatLib.TensorCategory.IsDeligneProduct k (F.prod G ⋙ tensor E) := by
  let T := ofMultifusion k C D
  exact deligneOfLift T (pairBilinear k F G) (labelEquiv k C) (labelEquiv k D)
    (split_of_isAlgClosed _ k) (split_of_isAlgClosed _ k)
    (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k))
    (isEquivalence_pairLift k F G ff gg test nd T)

omit [F.Additive] [F.Linear k] [G.Additive] [G.Linear k] [IsAlgClosed k] in
theorem pairProdBraided (h : ∀ X Y, Centralizes (F.obj X) (G.obj Y)) :
    CatLib.TensorCategory.IsProdBraided (F.prod G ⋙ tensor E) := by
  let := pairBraided F G h
  exact fun X X' Y Y' => Functor.LaxBraided.braided (F := F.prod G ⋙ tensor E) (X,Y) (X',Y')

end CatLib.QuantumTopology

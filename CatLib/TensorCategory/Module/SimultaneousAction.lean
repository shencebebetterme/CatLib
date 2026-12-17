/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:22:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactCenterBimodule
public import CatLib.TensorCategory.Module.DeligneLineator

/-! # The pure action of a category and its dual

For EGNO 7.16.1 the action of a pair `(X,F)` is `F(X ⊙ m)`. Its
associator uses the lineator of the inner endofunctor.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]

local notation "R" => RightExactModuleFunctor C M M k
local notation "D" => DualModuleCategory C M k
local notation "A" => C × DualModuleCategory C M k

/-- The joint action of an exterior pair. -/
abbrev pairObj (P : A) (m : M) := P.2.unmop.obj.toFunctor.obj (P.1 ⊙ₗ m)

/-- Reassociation across the inner evaluation. -/
def pairAssoc (P Q : A) (m : M) : pairObj (P ⊗ Q) m ≅ pairObj P (pairObj Q m) :=
  P.2.unmop.obj.toFunctor.mapIso
    (Q.2.unmop.obj.toFunctor.mapIso (αₗ P.1 Q.1 m) ≪≫
      (μₗIso Q.2.unmop.obj.toFunctor P.1 (Q.1 ⊙ₗ m)).symm)

variable {E : Type*} [Category* E] [MonoidalCategory E] [MonoidalLeftAction E M]

/-- A presentation of the simultaneous action by a monoidal exterior
product, with its comparison on pure pairs. -/
structure SimultaneousAction (J : A ⥤ E) [J.Monoidal] where
  iso (P : A) (m : M) : J.obj P ⊙ₗ m ≅ pairObj P m
  natural {P Q : A} {m n : M} (f : P ⟶ Q) (g : m ⟶ n) :
    (J.map f ⊙ₗₘ g) ≫ (iso Q n).hom =
      (iso P m).hom ≫ P.2.unmop.obj.toFunctor.map (f.1 ⊙ₗₘ g) ≫
        f.2.unmop.hom.hom.app (Q.1 ⊙ₗ n)
  assoc (P Q : A) (m : M) :
    (αₗ (J.obj P) (J.obj Q) m).hom ≫ J.obj P ⊴ₗ (iso Q m).hom ≫ (iso P (pairObj Q m)).hom =
      (μIso J P Q).hom ⊵ₗ m ≫ (iso (P ⊗ Q) m).hom ≫ (pairAssoc P Q m).hom
  unit (m : M) :
    (εIso J).hom ⊵ₗ m ≫ (iso (𝟙_ (C × DualModuleCategory C M k)) m).hom =
      (λₗ[E] m).hom ≫ (λₗ[C] m).inv

end CatLib.DualModuleCategory

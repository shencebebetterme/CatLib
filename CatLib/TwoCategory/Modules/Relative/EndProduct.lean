/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:23:15 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Compositor
public import CatLib.TensorCategory.Module.RelativeDeligneComposition

/-! # Tensor products of bimodule endofunctors

Right exact bimodule endofunctors act on a relative product by applying
the two functors on pure tensors. The two outer lineators are those of
the tensor of bimodule functors. The unit and composition comparisons
therefore lift the tensorators already constructed on endofunctors.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction endofunctorMonoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{u,v} k C D} {N : FiniteBimoduleCategory.{u,v} k D E}
    {P : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)
local notation "S" => T.toRelativeDeligneTensorProduct
local notation "H" => (forgetRight M M).prod (forgetLeft N N)
local notation "X₁" => RightExactBimoduleFunctor k C D M.carrier M.carrier
local notation "X₂" => RightExactBimoduleFunctor k D E N.carrier N.carrier
local notation "Y" => RightExactBimoduleFunctor k C E P.carrier P.carrier

/-- The exterior tensor of bimodule endofunctors, in diagrammatic order. -/
def endProduct : X₁ × X₂ ⥤ Y := tensorHom T T

instance : (endProduct T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := (tensorId T).symm
    μIso := fun F G => tensorComp T T T F.1 F.2 G.1 G.2
    μIso_hom_natural_left := fun s G => by
      apply hom_ext (M := P) (N := P)
      exact (S).endTensor_left ((H).map s) ((H).obj G)
    μIso_hom_natural_right := fun F s => by
      apply hom_ext (M := P) (N := P)
      exact (S).endTensor_right ((H).obj F) ((H).map s)
    associativity := fun F G J => by
      apply hom_ext (M := P) (N := P)
      exact (S).endTensor_assoc ((H).obj F) ((H).obj G) ((H).obj J)
    left_unitality := fun F => by
      apply hom_ext (M := P) (N := P)
      exact (S).endTensor_unit_left ((H).obj F)
    right_unitality := fun F => by
      apply hom_ext (M := P) (N := P)
      exact (S).endTensor_unit_right ((H).obj F) }

end CatLib.FiniteBimoduleCategory

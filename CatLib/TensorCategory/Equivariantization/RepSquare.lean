/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:16:25 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepComparison
public import CatLib.TensorCategory.Deequivariantization.CentralSquare
public import CatLib.TensorCategory.Deequivariantization.RecoveryTensor

/-!
# Equivariantization as a tensor functor over representations

The scalar-change comparison on copowers is monoidal and compatible
with the relative half-braidings. This is the functor-level forward
construction in the equivariantization correspondence of EGNO, §8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction Limits
open Functor.LaxMonoidal
open scoped TensorProduct MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u
variable {G : Type u} [Group G] {C D : Type*} [Category* C] [Category* D]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D]
    (F : ModuleFunctor (Discrete G) C D)

local notation "L" => F.toFunctor
local notation "E" => EquivariantObject G C
local notation "B" => EquivariantObject G D
local notation "H" => mapFunctor F

namespace RegularRep
variable {k : Type u} [Field k]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
  [MonoidalCategory D] [Preadditive D] [Linear k D] [HasFiniteBiproducts D]
  [F.toFunctor.Monoidal] [F.toFunctor.Additive] [F.toFunctor.Linear k]

local notation "U" => (𝟙_ C)
local notation "R" => (𝟙_ D)
local notation "PC" V => FiniteCopower.obj k V (𝟙_ C)
local notation "PD" V => FiniteCopower.obj k V (𝟙_ D)
local notation "j" V => FiniteCopower.ι k V (𝟙_ C)
local notation "i" V => FiniteCopower.ι k V (𝟙_ D)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] [MonoidalLinear k D]

local notation "J" => functor k G C
local notation "K" => functor k G D

/-- The tensor product of two columns is preserved by the comparison,
using the unit and tensor maps of `F`. -/
theorem comparison_tensor (V Z : FDRep k G) :
    (tensorBase D V Z).hom ≫ (comparisonBase F (V ⊗ Z)).hom =
      ((comparisonBase F V).hom ⊗ₘ (comparisonBase F Z).hom) ≫
        μ (L) (PC V) (PC Z) ≫ (L).map (tensorBase C V Z).hom := by
  apply FiniteCopower.tensor_ext k V Z (R) (R)
  intro v z
  rw [ι_pure_assoc, ι_comparisonBase, ← Category.assoc (_ ⊗ₘ _),
    tensorHom_comp_tensorHom, ι_comparisonBase, ι_comparisonBase,
    ← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc, ← (L).map_comp, ι_pure,
    (L).map_comp, tensorHom_def', Category.assoc, ← left_unitality_assoc,
    leftUnitor_naturality_assoc]

/-- The crossing against `F(X)` matches the image of the crossing against `X`. -/
theorem comparison_crossing (V : FDRep k G) (X : C) :
    (FiniteCopower.unitCrossing k V ((L).obj X)).hom ≫ (L).obj X ◁ (comparisonBase F V).hom ≫
        μ (L) X (PC V) =
      (comparisonBase F V).hom ▷ (L).obj X ≫ μ (L) (PC V) X ≫
        (L).map (FiniteCopower.unitCrossing k V X).hom := by
  apply FiniteCopower.hom_ext_right k V (R) ((L).obj X)
  intro v
  rw [FiniteCopower.ι_unitCrossing_assoc, ← whiskerLeft_comp_assoc,
    ← comp_whiskerRight_assoc, ι_comparisonBase, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, Category.assoc, μ_natural_right, right_unitality_inv_assoc,
    μ_natural_left_assoc, ← (L).map_comp ((j V) v ▷ X), FiniteCopower.ι_unitCrossing,
    (L).map_comp, (L).map_comp, ← left_unitality_assoc]

variable (k)
  [MonoidalGroupAction G C] [∀ g : G, (act C g).Additive] [∀ g : G, (act C g).Linear k]
  [MonoidalGroupAction G D] [∀ g : G, (act D g).Additive] [∀ g : G, (act D g).Linear k]
  (hF : ∀ g : G, (lineatorIso F.toFunctor g).hom.IsMonoidal)

/-- The isomorphism of the two representation functors is monoidal. -/
theorem comparison_monoidal :
    letI := mapFunctorMonoidal F hF
    (comparison F k hF).hom.IsMonoidal := by
  let := mapFunctorMonoidal F hF
  constructor
  · apply Hom.ext
    let V := 𝟙_ (FDRep k G)
    change (𝟙 _ ≫ (i V) (1 : k)) ≫ (comparisonBase F V).hom =
      ε (L) ≫ (L).map (𝟙 _ ≫ (j V) (1 : k))
    rw [Category.id_comp, Category.id_comp, ι_comparisonBase]
  · intro V Z
    apply Hom.ext
    change (𝟙 _ ≫ (tensorBase D V Z).hom) ≫ (comparisonBase F (V ⊗ Z)).hom =
      ((comparisonBase F V).hom ⊗ₘ (comparisonBase F Z).hom) ≫
        μ (L) (PC V) (PC Z) ≫ (L).map (𝟙 _ ≫ (tensorBase C V Z).hom)
    rw [Category.id_comp, Category.id_comp, comparison_tensor]

/-- Equivariantization carries each equivariant linear tensor functor `F`
to a tensor functor `Fᴳ` over the canonical central copies of `Repₖ(G)`. -/
def centralSquare :
    letI := mapFunctorMonoidal F hF
    CentralSquare (J) (K) (H) := by
  letI := mapFunctorMonoidal F hF
  refine ⟨comparison F k hF, comparison_monoidal F k hF, fun V X => ?_⟩
  apply Hom.ext
  rw [comp_hom, comp_hom, whiskerLeft_hom, comp_hom, whiskerRight_hom, comp_hom]
  exact comparison_crossing F V X.obj

end RegularRep
end CatLib.EquivariantObject

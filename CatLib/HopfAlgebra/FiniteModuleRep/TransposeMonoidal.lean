/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:19:42 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TransposeTensor

/-! # Monoidal transposition preserves the order of the factors -/
@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u v
variable {k : Type u} [Field k] {A : Type v} [Ring A] [IsMulCommutative A]
variable [Bialgebra k A]

theorem covector_natural {X Y V W : FiniteModuleRep k A} (f : Y ⟶ X) (g : W ⟶ V) :
    (transpose f ⊗ₘ transpose g) ≫ (covectorTensor Y W).hom =
      (covectorTensor X V).hom ≫ transpose (f ⊗ₘ g) := by
  apply hom_ext
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun p q => ?_
  exact TensorProduct.ext' fun x y => rfl

theorem covector_assoc (X Y Z : FiniteModuleRep k A) :
    (covectorTensor X Y).hom ▷ covectors Z ≫ (covectorTensor (X ⊗ Y) Z).hom ≫
      transpose (α_ X Y Z).inv =
    (α_ (covectors X) (covectors Y) (covectors Z)).hom ≫
      covectors X ◁ (covectorTensor Y Z).hom ≫ (covectorTensor X (Y ⊗ Z)).hom := by
  apply hom_ext
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a r
  change Module.Dual k Z.V at r
  change Module.Dual k X.V ⊗[k] Module.Dual k Y.V at a
  induction a with
  | add a b ha hb => rw [TensorProduct.add_tmul,map_add,map_add,ha,hb]
  | tmul p q =>
    apply TensorProduct.ext'
    intro x b
    change X.V at x
    change Y.V ⊗[k] Z.V at b
    induction b with
    | add a b ha hb => rw [TensorProduct.tmul_add,map_add,map_add,ha,hb]
    | tmul y z => exact (mul_assoc (r z) (q y) (p x)).symm

theorem covector_left (X : FiniteModuleRep k A) :
    (λ_ (covectors X)).hom = (covectorUnit k A).hom ▷ covectors X ≫
      (covectorTensor (𝟙_ _) X).hom ≫ transpose (λ_ X).inv := by
  apply hom_ext
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun (r : k) (p : Module.Dual k X.V) => ?_
  apply LinearMap.ext
  intro x
  change r * p x = p x * (1 * r)
  rw [one_mul,mul_comm]

theorem covector_right (X : FiniteModuleRep k A) :
    (ρ_ (covectors X)).hom = covectors X ◁ (covectorUnit k A).hom ≫
      (covectorTensor X (𝟙_ _)).hom ≫ transpose (ρ_ X).inv := by
  apply hom_ext
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun (p : Module.Dual k X.V) (r : k) => ?_
  apply LinearMap.ext
  intro x
  change r * p x = (1 * r) * p x
  rw [one_mul]

def covectorCore (k : Type u) (A : Type v) [Field k] [Ring A] [IsMulCommutative A]
    [Bialgebra k A] : (covectorFunctor k A).CoreMonoidal where
  εIso := covectorUnit k A
  μIso X Y := covectorTensor X.unop Y.unop
  μIso_hom_natural_left f X := covector_natural f.unop (𝟙 X.unop)
  μIso_hom_natural_right X f := covector_natural (𝟙 X.unop) f.unop
  associativity X Y Z := covector_assoc X.unop Y.unop Z.unop
  left_unitality X := covector_left X.unop
  right_unitality X := covector_right X.unop

instance : (covectorFunctor k A).Monoidal := (covectorCore k A).toMonoidal
instance : (transposition k A).functor.Monoidal := (covectorCore k A).toMonoidal
instance : (transposition k A).inverse.Monoidal := (transposition k A).inverseMonoidal

end CatLib.FiniteModuleRep
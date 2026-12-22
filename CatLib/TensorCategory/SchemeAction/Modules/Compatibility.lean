/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:36:00 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Box
public import CatLib.TensorCategory.SchemeAction.Modules.TrivialUnit
public import CatLib.TensorCategory.SchemeAction.Modules.Equivariantization

/-! # Tensor and unit diagrams on all functionals -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category.{u} D] [TensorCategory k D]
  {T : Monad D} [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
variable {V W : FiniteModuleRep k H} (s : Family k H T)
namespace Family
open FiniteModuleRep Preadditive
variable {X Y : D}

open MonoidalLeftAction
open scoped MonoidalLeftAction
variable [FiniteAbelianCategory k D]

def pair (V : FiniteModuleRep k H) (X Y : D) :
    Module.Dual k V.V →ₗ[k] (s.shift V (X ⊗ Y) ⟶ T.obj X ⊗ T.obj Y) :=
  (Linear.rightComp k _ (δ (F) X Y)).comp (s.evaluate V (X ⊗ Y))

def single (V : FiniteModuleRep k H) :
    Module.Dual k V.V →ₗ[k] (s.shift V (𝟙_ D) ⟶ 𝟙_ D) :=
  (Linear.rightComp k _ (η (F))).comp (s.evaluate V (𝟙_ D))

/-- Each comparison on a tensor product is determined by all covectors. -/
theorem pair_ext {Z : D} {f g : Z ⟶ s.shift V (X ⊗ Y)}
    (h : ∀ p, f ≫ s.pair V X Y p = g ≫ s.pair V X Y p) : f = g := by
  let := s.comm
  exact (s.onDiagonal (covectors V) X Y).ext h

theorem single_universal (V : FiniteModuleRep k H) (Z : D)
    (c : Module.Dual k V.V →ₗ[k] (Z ⟶ 𝟙_ D)) :
    ∃! f : Z ⟶ s.shift V (𝟙_ D), ∀ p, f ≫ s.single V p = c p := by
  let := s.comm
  exact s.unit_points (covectors V) Z c

theorem pair_parameter (f : V ⟶ W) (p : Module.Dual k W.V) :
    s.shiftParam f (X ⊗ Y) ≫ s.pair W X Y p = s.pair V X Y (p.comp f.hom.hom) :=
  s.shift_param_assoc f p _

theorem single_parameter (f : V ⟶ W) (p : Module.Dual k W.V) :
    s.shiftParam f (𝟙_ D) ≫ s.single W p = s.single V (p.comp f.hom.hom) :=
  s.shift_param_assoc f p _

theorem pair_map {X' Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') (p : Module.Dual k V.V) :
    s.shiftMap V (f ⊗ₘ g) ≫ s.pair V X' Y' p =
      s.pair V X Y p ≫ (T.map f ⊗ₘ T.map g) := by
  simp only [pair,LinearMap.comp_apply,Linear.rightComp_apply]
  rw [s.shift_map_assoc,← δ_natural,assoc]

theorem pair_unit (X Y : D) :
    (s.shiftUnit (X ⊗ Y)).inv ≫ s.pair (𝟙_ _) X Y (unitFunctional k H) =
      T.η.app X ⊗ₘ T.η.app Y := by
  simp only [pair,LinearMap.comp_apply,Linear.rightComp_apply]
  rw [s.evaluate_unit_assoc,IsBimonad.unit_tensor]

theorem single_unit :
    (s.shiftUnit (𝟙_ D)).inv ≫ s.single (𝟙_ _) (unitFunctional k H) = 𝟙 _ := by
  simp only [single,LinearMap.comp_apply,Linear.rightComp_apply]
  rw [s.evaluate_unit_assoc,IsBimonad.unit_one]
  rfl

theorem pair_product (p : Module.Dual k V.V) (q : Module.Dual k W.V) :
    (s.shiftAssoc V W (X ⊗ Y)).inv ≫ s.pair (V ⊗ W) X Y (tensorFunctional p q) =
      s.shiftMap V (s.pair W X Y q) ≫ s.pair V (T.obj X) (T.obj Y) p ≫
        (T.μ.app X ⊗ₘ T.μ.app Y) := by
  simp only [pair,LinearMap.comp_apply,Linear.rightComp_apply]
  rw [s.evaluate_product_assoc,assoc,s.shift_map_assoc,T.map_comp,assoc,IsBimonad.mul_tensor]

theorem single_product (p : Module.Dual k V.V) (q : Module.Dual k W.V) :
    (s.shiftAssoc V W (𝟙_ D)).inv ≫ s.single (V ⊗ W) (tensorFunctional p q) =
      s.shiftMap V (s.single W q) ≫ s.single V p := by
  simp only [single,LinearMap.comp_apply,Linear.rightComp_apply]
  rw [s.evaluate_product_assoc,s.shift_map_assoc,T.map_comp,assoc,IsBimonad.mul_one]

open scoped Bimonad

theorem equivariant_pair (M N : T.Algebra) (p : Module.Dual k V.V) :
    (s.structureOf (M ⊗ N)).α V p = s.pair V M.A N.A p ≫ (M.a ⊗ₘ N.a) :=
  (assoc _ _ _).symm

theorem equivariant_single (p : Module.Dual k V.V) :
    (s.structureOf (𝟙_ T.Algebra)).α V p = s.single V p := rfl

end Family
end SchemeAction
end CatLib
/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:31:25 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Preservation
public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct
public import CatLib.TensorCategory.Basic

/-! # Independent actions on the factors of a tensor product -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  {H : Type u} [Ring H] [Algebra k H]

namespace SchemeAction
open FiniteModuleRep Preadditive
variable {V W : FiniteModuleRep k H} {X Y Z : D} {a : H →ₗ[k] (X ⟶ X)} {b : H →ₗ[k] (Y ⟶ Y)}

def external (V W : FiniteModuleRep k H) : FiniteModuleRep k (H ⊗[k] H) where
  V := V.V ⊗ W.V
  finite := inferInstanceAs (FiniteDimensional k (V.V ⊗[k] W.V))
  ρ := V.tensorAction W

def alongDiagonal [IsMulCommutative H] (V : FiniteModuleRep k H) :
    FiniteModuleRep k (H ⊗[k] H) where
  V := V.V
  ρ := V.ρ.comp (Algebra.TensorProduct.lift (AlgHom.id k H) (AlgHom.id k H)
    (fun h g => (inferInstance : IsMulCommutative H).is_comm.comm h g))

theorem alongDiagonal_tmul [IsMulCommutative H] (V : FiniteModuleRep k H) (h g : H) :
    (alongDiagonal V).ρ (h ⊗ₜ[k] g) = V.ρ (h * g) := rfl

def independent {A B C E : D} {I J : Type u}
    [AddCommGroup I] [Module k I] [AddCommGroup J] [Module k J]
    (f : I →ₗ[k] (A ⟶ B)) (g : J →ₗ[k] (C ⟶ E)) :
    I ⊗[k] J →ₗ[k] (A ⊗ C ⟶ B ⊗ E) :=
  (TensorProduct.lift (tensorHomLinear₂ k A B C E)).comp (TensorProduct.map f g)

theorem independent_apply {A B C E : D} {I J : Type u}
    [AddCommGroup I] [Module k I] [AddCommGroup J] [Module k J]
    (f : I →ₗ[k] (A ⟶ B)) (g : J →ₗ[k] (C ⟶ E)) (v : I) (w : J) :
    independent f g (v ⊗ₜ[k] w) = f v ⊗ₘ g w := rfl

namespace Points
variable (P : Points V a) (Q : Points W b)

theorem independent_comm (t : H ⊗[k] H) (z : V.V ⊗[k] W.V) :
    independent P.eval Q.eval (V.tensorAction W t z) =
      independent P.eval Q.eval z ≫ independent a b t := by
  induction z with
  | add x y p q => rw [map_add,map_add,map_add,add_comp,p,q]
  | tmul v w =>
    induction t with
    | add x y p q => rw [map_add,LinearMap.add_apply,map_add,map_add,comp_add,p,q]
    | tmul h g =>
      rw [tensorAction_tmul,TensorProduct.map_tmul,independent_apply,independent_apply,
        independent_apply,tensorHom_comp_tensorHom,P.comm,Q.comm]

theorem right_ext {f g : Z ⟶ P.obj ⊗ Y} (h : ∀ v, f ≫ P.eval v ▷ Y = g ≫ P.eval v ▷ Y) :
    f = g := by
  let := (tensorRightAdjunction (ᘁY) Y).isRightAdjoint
  exact (P.map (tensorRight Y)).ext h

theorem left_ext {f g : Z ⟶ X ⊗ Q.obj} (h : ∀ w, f ≫ X ◁ Q.eval w = g ≫ X ◁ Q.eval w) :
    f = g := by
  let := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
  exact (Q.map (tensorLeft X)).ext h

end Points
end SchemeAction
end CatLib
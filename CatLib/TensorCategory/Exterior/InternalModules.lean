/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:51:20 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.InternalHom
public import CatLib.TensorCategory.Module.RelativeDeligneExterior
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The internal Hom formula on morphisms of left modules

Restriction of the orbit bijection to intertwining maps gives
the termwise comparison of FGS Proposition 3.10. Only the indicated
internal Hom is used, so the construction works without an internal
Hom functor defined on every object.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C N : Type*} [Category* C] [Category* N] [MonoidalCategory C]
  [MonoidalLeftAction C N]
namespace LeftActionModules
attribute [local instance] rightAction
variable {A : C} [MonObj A] {m n : N} {H : C}
  {L L' K K' : LeftActionModules C A}

/-- Exterior product with one fixed object of the module category. -/
abbrev exteriorAt (A : C) [MonObj A] (m : N) :=
  (map A).obj (actionRightModuleFunctor (C := C) m)

theorem exteriorAt_map (m : N) (f : L ⟶ K) :
    ((exteriorAt A m).map f).f = f.f ⊵ₗ m := rfl

variable [RightRigidCategory C] (h : ModuleInternalHom C m n H)

theorem orbitEquiv_intertwines (g : L.A ⊙ₗ m ⟶ K.A ⊙ₗ n) :
    A ⊴ₗ g ≫ (αₗ A K.A n).inv ≫ K.a ⊵ₗ n =
      ((αₗ A L.A m).inv ≫ L.a ⊵ₗ m) ≫ g ↔
    A ◁ h.orbitEquiv L.A K.A g ≫ (α_ A K.A H).inv ≫ K.a ▷ H =
      L.a ≫ h.orbitEquiv L.A K.A g := by
  rw [← cancel_epi (αₗ A L.A m).hom, assoc (αₗ A L.A m).inv, Iso.hom_inv_id_assoc,
    ← (h.orbitEquiv (A ⊗ L.A) K.A).injective.eq_iff]
  rw [← assoc _ _ (K.a ⊵ₗ n), ← assoc _ _ (K.a ⊵ₗ n), h.orbitEquiv_right (Y := A ⊗ K.A) (Y' := K.A),
    h.orbitEquiv_left, ← id_actionHom, h.orbitEquiv_tensor, id_tensorHom, assoc]

/-- The bijection used in the proof of FGS Proposition 3.10. -/
def exteriorEquiv (L K : LeftActionModules C A) :
    ((exteriorAt A m).obj L ⟶ (exteriorAt A n).obj K) ≃ (L ⟶ K ⊙ᵣ H) where
  toFun g := ⟨h.orbitEquiv L.A K.A g.f, (orbitEquiv_intertwines h g.f).mp g.h⟩
  invFun f := ⟨(h.orbitEquiv L.A K.A).symm f.f, by
    apply (orbitEquiv_intertwines h _).mpr
    rw [Equiv.apply_symm_apply]
    exact f.h⟩
  left_inv g := Monad.Algebra.Hom.ext ((h.orbitEquiv L.A K.A).symm_apply_apply g.f)
  right_inv f := Monad.Algebra.Hom.ext ((h.orbitEquiv L.A K.A).apply_symm_apply f.f)

theorem exteriorEquiv_pre (f : L' ⟶ L)
    (g : (exteriorAt A m).obj L ⟶ (exteriorAt A n).obj K) :
    exteriorEquiv h L' K ((exteriorAt A m).map f ≫ g) = f ≫ exteriorEquiv h L K g :=
  Monad.Algebra.Hom.ext (h.orbitEquiv_left f.f g.f)

theorem exteriorEquiv_post (f : K ⟶ K')
    (g : (exteriorAt A m).obj L ⟶ (exteriorAt A n).obj K) :
    exteriorEquiv h L K' (g ≫ (exteriorAt A n).map f) = exteriorEquiv h L K g ≫ f ⊵ᵣ H :=
  Monad.Algebra.Hom.ext (h.orbitEquiv_right f.f g.f)

end LeftActionModules

end CatLib

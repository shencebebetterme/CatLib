/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:48:23 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Monoidal
public import CatLib.HopfAlgebra.SkewPrimitiveNaturality
public import Mathlib.RingTheory.Coalgebra.Equiv

/-! # Corestriction of finite right comodules along a coalgebra morphism -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory RightCoaction
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A B : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B]

/-- A colinear map remains colinear after corestriction. -/
theorem RightCoaction.IsColinear.corestrict {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ρ : RightCoaction k A V} {σ : RightCoaction k A W}
    {g : V →ₗ[k] W} (hg : IsColinear ρ σ g) (f : A →ₗc[k] B) :
    IsColinear (ρ.corestrict f) (σ.corestrict f) g := by
  intro x
  change g.rTensor B (f.toLinearMap.lTensor V (ρ.coact x)) =
    f.toLinearMap.lTensor W (σ.coact (g x))
  rw [← hg x, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]

theorem RightCoaction.corestrict_cancel {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : RightCoaction k A V) (e : A ≃ₗc[k] B) :
    IsColinear ((ρ.corestrict e.toCoalgHom).corestrict e.symm.toCoalgHom) ρ
      (LinearEquiv.refl k V).toLinearMap := by
  intro x
  change LinearMap.id.rTensor A
    (e.toLinearEquiv.symm.toLinearMap.lTensor V (e.toLinearEquiv.toLinearMap.lTensor V
      (ρ.coact x))) = ρ.coact x
  rw [← LinearMap.lTensor_comp_apply, LinearEquiv.symm_comp]
  simp

namespace FiniteRightComodule

variable (f : A →ₗc[k] B)

/-- Apply the coalgebra map to the coefficients of the coaction. -/
def corestrict : FiniteRightComodule k A ⥤ FiniteRightComodule k B where
  obj X := (X.coaction.corestrict f).toFiniteRightComodule
  map {X Y} g := RightCoaction.homMk _ _ (linear g)
    ((show IsColinear X.coaction Y.coaction (linear g) from map_coact g).corestrict f)
  map_id _ := hom_ext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => rfl

instance corestrict_additive : (corestrict f).Additive where
  map_add := hom_ext fun _ => rfl

/-- The canonical vector-space comparison for corestriction. -/
def corestrictEquiv (X : FiniteRightComodule k A) :
    ((corestrict f).obj X).obj ≃ₗ[k] X.obj :=
  (X.coaction.corestrict f).underlyingEquiv

theorem corestrictEquiv_colinear (X : FiniteRightComodule k A) :
    IsColinear ((corestrict f).obj X).coaction (X.coaction.corestrict f)
      (corestrictEquiv f X).toLinearMap :=
  underlying_colinear _

instance corestrict_linear : (corestrict f).Linear k where
  map_smul {X Y} g a := by
    apply hom_ext
    intro x
    apply (corestrictEquiv f Y).injective
    exact (map_smul (corestrictEquiv f Y) a (linear ((corestrict f).map g) x)).symm

def corestrictForgetIso : forget k A ≅ corestrict f ⋙ forget k B :=
  NatIso.ofComponents (fun X => (corestrictEquiv f X).symm.toModuleIso) (fun _ => rfl)

/-- Applying an isomorphism and its inverse to the coefficients leaves the coaction unchanged. -/
def corestrictCancelIso (e : A ≃ₗc[k] B) (X : FiniteRightComodule k A) :
    (corestrict e.symm.toCoalgHom).obj ((corestrict e.toCoalgHom).obj X) ≅ X :=
  isoMk _ <|
    (corestrictEquiv_colinear e.symm.toCoalgHom ((corestrict e.toCoalgHom).obj X)).trans <|
    ((corestrictEquiv_colinear e.toCoalgHom X).corestrict e.symm.toCoalgHom).trans <|
    X.coaction.corestrict_cancel e

/-- Isomorphic coalgebras have linearly equivalent categories of finite comodules. -/
def corestrictEquivalence (e : A ≃ₗc[k] B) : FiniteRightComodule k A ≌ FiniteRightComodule k B :=
  CategoryTheory.Equivalence.mk (corestrict e.toCoalgHom) (corestrict e.symm.toCoalgHom)
    (NatIso.ofComponents (fun X => corestrictCancelIso e X) (fun _ => hom_ext fun _ => rfl)).symm
    (NatIso.ofComponents (fun X => corestrictCancelIso e.symm X) (fun _ => hom_ext fun _ => rfl))

end FiniteRightComodule
end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:51:53 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TensorPresentation
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-! # The regular module as a projective generator

Evaluation at one identifies maps from the regular module with elements.
Right multiplication identifies its endomorphism ring with the opposite ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteEilenbergWatts

open CategoryTheory Limits
open scoped BigOperators
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u
variable {A : Type u} [Ring A]

/-- The free module on one generator. -/
abbrev regular (A : Type u) [Ring A] : FGModuleCat.{u} A := FGModuleCat.of A A

/-- An element x corresponds to a ↦ a • x. -/
def element (X : FGModuleCat A) : X ≃+ (regular A ⟶ X) where
  toFun x := FGModuleCat.ofHom (LinearMap.toSpanSingleton A X x)
  invFun f := f.hom.hom 1
  left_inv x := one_smul A x
  right_inv f := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul A (f.hom.hom 1)))
  map_add' x y := FGModuleCat.hom_ext (LinearMap.ext fun a => smul_add a x y)

@[simp] theorem element_apply (X : FGModuleCat A) (x : X) (a : A) :
    (element X x).hom.hom a = a • x := rfl

@[simp] theorem element_comp {X Y : FGModuleCat A} (f : X ⟶ Y) (x : X) :
    element X x ≫ f = element Y (f.hom.hom x) :=
  FGModuleCat.hom_ext (LinearMap.ext fun a => map_smul f.hom.hom a x)

/-- The multiplication order is reversed because these are left modules. -/
def regularEnd (A : Type u) [Ring A] : Aᵐᵒᵖ ≃+* End (regular A) :=
  (RingEquiv.moduleEndSelf A).trans
    { toFun := fun f => .of (FGModuleCat.ofHom f)
      invFun := fun f => f.asHom.hom.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

theorem regularEnd_comp (X : FGModuleCat A) (x : X) (a : A) :
    (regularEnd A (.op a)).asHom ≫ element X x = element X (a • x) :=
  FGModuleCat.hom_ext (LinearMap.ext fun b => mul_smul b a x)

variable [IsNoetherianRing A]

/-- The cyclic free module is projective in the finite module category. -/
theorem regular_projective (A : Type u) [Ring A] [IsNoetherianRing A] :
    Projective (regular A) :=
  (forget₂ (FGModuleCat.{u} A) (ModuleCat A)).projective_of_map_projective
    (ModuleCat.projective_of_free (Module.Basis.singleton Unit A))

/-- A finite generating set presents a module as a quotient of a finite free module. -/
theorem regular_generates (A : Type u) [Ring A] [IsNoetherianRing A] :
    GeneratesByFiniteSums (regular A) := by
  intro X
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := X)
  let p := biproduct.desc (fun i => element X (s i))
  refine ⟨n, p, ?_⟩
  apply Preadditive.epi_of_cancel_zero
  intro Y f hf
  have h : LinearMap.ker f.hom.hom = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have eq : element X (s i) ≫ f = 0 := by
      simpa [p, ← Category.assoc] using
        congrArg (biproduct.ι (fun _ : Fin n => regular A) i ≫ ·) hf
    rw [element_comp, map_eq_zero_iff _ (element Y).injective] at eq
    exact eq
  exact FGModuleCat.hom_ext (LinearMap.ker_eq_top.mp h)

end CatLib.FiniteEilenbergWatts

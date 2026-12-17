/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:46:25 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsEquivalence
public import CatLib.CategoryTheory.Abelian.FiniteBimoduleLinear

/-! # Pure tensors for the bimodule functor in EGNO 2.5.4

The coefficient is identified with the original bimodule by the counit.
This lets us state the balancing law with the given right action and prove
naturality in both variables.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteEilenbergWatts
open CategoryTheory Limits
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
  [IsNoetherianRing A] (M : FiniteBimodule k A)

/-- The map sending x to (m ↦ m ⊗ x). -/
def tensorIncl (X : FGModuleCat.{u} A) :
    X →+ (M.V ⟶ ((tensorFunctor k A).obj M).obj.obj X) :=
  pureTensor (tensorPresentation M) X

theorem tensorIncl_eq (X : FGModuleCat.{u} A) (x : X) :
    tensorIncl M X x =
      (coefficient M).hom.hom ≫ ((tensorFunctor k A).obj M).obj.map (element X x) := rfl

theorem rightAction_tensorPresentation (a : Aᵐᵒᵖ) :
    (rightAction (tensorPresentation M) a).asHom = (M.action a).asHom := by
  change (M.action ((regularEnd A).symm (regularEnd A a))).asHom = _
  rw [RingEquiv.symm_apply_apply]

theorem tensorIncl_balance (X : FGModuleCat.{u} A) (x : X) (a : A) :
    tensorIncl M X (a • x) = (M.action (.op a)).asHom ≫ tensorIncl M X x := by
  rw [← rightAction_tensorPresentation]
  exact balance (tensorPresentation M) X x a

@[reassoc]
theorem tensorIncl_naturality {X Z : FGModuleCat.{u} A} (x : X) (f : X ⟶ Z) :
    tensorIncl M X x ≫ ((tensorFunctor k A).obj M).obj.map f =
      tensorIncl M Z (f.hom.hom x) :=
  naturality (tensorPresentation M) x f

/-- The inverse to evaluation is tensor product over A, including its universal property. -/
theorem tensorIncl_universal {X Y : FGModuleCat.{u} A} (b : X →+ (M.V ⟶ Y))
    (hb : ∀ (a : A) (x : X), b (a • x) = (M.action (.op a)).asHom ≫ b x) :
    ∃! g : ((tensorFunctor k A).obj M).obj.obj X ⟶ Y, ∀ x, tensorIncl M X x ≫ g = b x := by
  apply universal (tensorPresentation M) b
  intro a x
  rw [rightAction_tensorPresentation]
  exact hb a x

variable {M} {N : FiniteBimodule k A}

@[reassoc]
theorem coefficient_naturality (p : M ⟶ N) :
    (coefficient M).hom.hom ≫ ((tensorFunctor k A).map p).hom.app (regular A) =
      p.hom ≫ (coefficient N).hom.hom :=
  congrArg FiniteBimodule.Hom.hom
    ((evaluationEquivalence k A).counitIso.inv.naturality p).symm

/-- A bimodule map induces the expected map on pure tensors. -/
@[reassoc]
theorem tensorIncl_map (p : M ⟶ N) (X : FGModuleCat.{u} A) (x : X) :
    tensorIncl M X x ≫ ((tensorFunctor k A).map p).hom.app X = p.hom ≫ tensorIncl N X x := by
  rw [tensorIncl_eq, tensorIncl_eq, Category.assoc, NatTrans.naturality,
    ← Category.assoc, coefficient_naturality, Category.assoc]

variable (k A)

instance tensorFunctor_linear : (tensorFunctor k A).Linear k := by
  let e := evaluationEquivalence k A
  have : e.functor.Linear k := inferInstanceAs ((evaluation k A).Linear k)
  exact inferInstanceAs (e.inverse.Linear k)

end CatLib.FiniteEilenbergWatts

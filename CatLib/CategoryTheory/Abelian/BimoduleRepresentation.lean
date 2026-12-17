/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:41:22 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TensorCoefficient
public import CatLib.CategoryTheory.Abelian.FiniteBimodule
public import CatLib.CategoryTheory.Abelian.FiniteEilenbergWatts

/-! # Recovering a bimodule from an adjoint

To produce a tensor functor for an arbitrary bimodule M, take the left adjoint
of Hom(M,−). Evaluating the adjunction at the free module of rank one gives
an isomorphism with M. Naturality in that free module recovers the right action.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteEilenbergWatts
open CategoryTheory Limits
open scoped ModuleCat

universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  {L R : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A} (adj : L ⊣ R)
  (M : FiniteBimodule k A)
  (d : ∀ Y, (regular A ⟶ R.obj Y) ≃ (M.V ⟶ Y))
  (nat : ∀ {X Y} (f : regular A ⟶ R.obj X) (g : X ⟶ Y), d Y (f ≫ R.map g) = d X f ≫ g)
  (bal : ∀ {Y} (a : Aᵐᵒᵖ) (f : regular A ⟶ R.obj Y),
    d Y ((regularEnd A a).asHom ≫ f) = (M.action a).asHom ≫ d Y f)

/-- The adjunction identifies maps out of L(A) with maps out of M. -/
def adjointHom (Y : FGModuleCat A) : (L.obj (regular A) ⟶ Y) ≃ (M.V ⟶ Y) :=
  (adj.homEquiv (regular A) Y).trans (d Y)

include nat

theorem adjointHom_apply {Y : FGModuleCat A} (f : L.obj (regular A) ⟶ Y) :
    adjointHom adj M d Y f = adjointHom adj M d _ (𝟙 _) ≫ f := by
  change d Y (adj.homEquiv _ _ f) = d _ (adj.homEquiv _ _ (𝟙 _)) ≫ f
  rw [← nat, ← adj.homEquiv_naturality_right, Category.id_comp]

/-- Yoneda at the free module, before checking the right action. -/
def coefficientIso : M.V ≅ L.obj (regular A) where
  hom := adjointHom adj M d _ (𝟙 _)
  inv := (adjointHom adj M d _).symm (𝟙 _)
  hom_inv_id := by
    rw [← adjointHom_apply adj M d nat, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (adjointHom adj M d _).injective
    rw [adjointHom_apply adj M d nat, ← Category.assoc, ← adjointHom_apply adj M d nat,
      Equiv.apply_symm_apply, Category.id_comp]

include bal in
theorem coefficientIso_comm (a : Aᵐᵒᵖ) :
    (M.action a).asHom ≫ (coefficientIso adj M d nat).hom =
      (coefficientIso adj M d nat).hom ≫ L.map (regularEnd A a).asHom := by
  change (M.action a).asHom ≫ adjointHom adj M d _ (𝟙 _) =
    adjointHom adj M d _ (𝟙 _) ≫ L.map (regularEnd A a).asHom
  rw [← adjointHom_apply adj M d nat]
  change (M.action a).asHom ≫ d _ (adj.homEquiv _ _ (𝟙 _)) =
    d _ (adj.homEquiv _ _ (L.map (regularEnd A a).asHom))
  rw [← bal, ← adj.homEquiv_naturality_left, Category.comp_id]

end CatLib.FiniteEilenbergWatts

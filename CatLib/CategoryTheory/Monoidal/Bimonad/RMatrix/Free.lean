/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 11:49:54 +08:00
-/
module

public import CatLib.CategoryTheory.Monad.HopfMonad
public import CatLib.CategoryTheory.MonadFreeTest

/-! # Testing exchanges against free algebras

The two-variable free-algebra test implies convolution invertibility.
The unit components of the resulting braiding determine the normalization
identities for the exchange on the base.
-/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Category MonadAlgebras
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C}

/-- It suffices to test the exchange on pairs of free modules. -/
theorem Exchange.invertible_iff_free (R : Exchange T) :
    R.Invertible ↔ ∀ X Y, IsIso (R.sharp.app (T.free.obj X) (T.free.obj Y)) := by
  rw [R.invertible_iff]
  refine ⟨fun h X Y => h _ _, fun h M N => ?_⟩
  let l (N : T.Algebra) : CarrierMap T (tensorRight N.A) (tensorLeft N.A) :=
    { app := fun M => R.sharp.app M N
      natural := fun f => by
        simpa only [Monad.Algebra.id_f, tensorHom_id, id_tensorHom] using!
          R.sharp.natural f (𝟙 N) }
  let r (M : T.Algebra) : CarrierMap T (tensorLeft M.A) (tensorRight M.A) :=
    { app := fun N => R.sharp.app M N
      natural := fun g => by
        simpa only [Monad.Algebra.id_f, tensorHom_id, id_tensorHom] using!
          R.sharp.natural (𝟙 M) g }
  let _ (Y : C) : IsIso ((r M).app (T.free.obj Y)) := by
    let _ (X : C) : IsIso ((l (T.free.obj Y)).app (T.free.obj X)) := h X Y
    exact ((l (T.free.obj Y)).iso M).isIso_hom
  exact ((r M).iso N).isIso_hom

/-- Every invertible R-matrix is automatically normalized. -/
theorem RMatrix.normalized [IsBimonad T] (r : RMatrix T) : r.R.Normalized := by
  let := r.braiding
  constructor
  · intro X
    have hu := congrArg T.forget.map (braiding_tensorUnit_left (T.free.obj X))
    change r.R.app (𝟙_ C) (T.obj X) ≫ (T.μ.app X ⊗ₘ η T.toFunctor) =
      (λ_ (T.obj X)).hom ≫ (ρ_ (T.obj X)).inv at hu
    have h := congrArg (fun f => (𝟙 (𝟙_ C) ⊗ₘ T.η.app X) ≫ f ≫ (ρ_ (T.obj X)).hom) hu
    erw [assoc, r.R.natural_assoc, tensorHom_comp_tensorHom_assoc, T.right_unit,
      T.map_id, id_comp, id_tensorHom, id_tensorHom, assoc, Iso.inv_hom_id,
      comp_id, leftUnitor_naturality] at h
    exact h
  · intro X
    have hu := congrArg T.forget.map (braiding_tensorUnit_right (T.free.obj X))
    change r.R.app (T.obj X) (𝟙_ C) ≫ (η T.toFunctor ⊗ₘ T.μ.app X) =
      (ρ_ (T.obj X)).hom ≫ (λ_ (T.obj X)).inv at hu
    have h := congrArg (fun f => (T.η.app X ⊗ₘ 𝟙 (𝟙_ C)) ≫ f ≫ (λ_ (T.obj X)).hom) hu
    erw [assoc, r.R.natural_assoc, tensorHom_comp_tensorHom_assoc, T.right_unit,
      T.map_id, id_comp, tensorHom_id, tensorHom_id, assoc, Iso.inv_hom_id,
      comp_id, rightUnitor_naturality] at h
    exact h

end CatLib.Bimonad

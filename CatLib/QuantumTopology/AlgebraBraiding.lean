/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:07:27 +08:00
-/
module

public import CatLib.QuantumTopology.Bimonad
public import CatLib.CategoryTheory.Monoidal.StrictFunctor

/-! # Recover an invertible CatLib R-matrix from the braiding of modules

This construction keeps the given exchange on the base category. Restricting
the transported braiding to free algebras recovers it, including when the
monoidal structures on algebras use different definitions of whiskering.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Change
variable {D : Type*} [Category* D] {S S' : MonoidalCategory D}

@[instance_reducible] def changeTensor (e : S = S') (b : letI := S; BraidedCategory D) :
    letI := S'; BraidedCategory D := by
  subst S'
  exact b

theorem changeTensor_hom (e : S = S') (b : letI := S; BraidedCategory D)
    (h : ∀ M N : D, (letI := S; M ⊗ N) = (letI := S'; M ⊗ N)) (M N : D) :
    ((changeTensor e b).braiding M N).hom =
      eqToHom (h M N).symm ≫ (b.braiding M N).hom ≫ eqToHom (h N M) := by
  subst S'
  simp

@[instance_reducible] def changeTensorBraided {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
    (F : A ⥤ D) (e : S = S') (b : letI := S; BraidedCategory D)
    (f : letI := S; letI := b; F.Braided) :
    letI := S'; letI := changeTensor e b; F.Braided := by
  subst S'
  exact f
end Change

variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C}
variable [T.toFunctor.OplaxMonoidal] [T.IsBimonad]
variable (b : letI := Monad.Algebra.monoidalCategory (T := T); BraidedCategory T.Algebra)

/-- Apply the classification of braidings to the opmonoidal presentation. -/
def matrixOfModules : letI := ofOplax T; RMatrix T :=
  letI := ofOplax T
  RMatrix.ofBraiding (changeTensor (monoidal_ofOplax T).symm b)

theorem matrixOfModules_R (R : Exchange T)
    (h : ∀ M N : T.Algebra, (b.braiding M N).hom.f = R.sharp.app M N) :
    letI := ofOplax T; (matrixOfModules b).R = R := by
  let := ofOplax T
  apply (exchangeEquiv T).injective
  change (RMatrix.family (changeTensor (monoidal_ofOplax T).symm b)).flat.sharp = R.sharp
  rw [ModuleExchange.flat_sharp]
  ext M N
  have w := changeTensor_hom (monoidal_ofOplax T).symm b (fun _ _ => rfl) M N
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at w
  exact (congrArg T.forget.map w).trans (h M N)

/-- Transport the actual braided functor as well as its target braiding. -/
@[instance_reducible] def matrixOfModulesBraided {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
    (F : A ⥤ T.Algebra) (f : letI := Monad.Algebra.monoidalCategory (T := T); letI := b; F.Braided) :
    letI := ofOplax T; letI := (matrixOfModules b).braiding; F.Braided := by
  letI := ofOplax T
  have w : (matrixOfModules b).braiding = changeTensor (monoidal_ofOplax T).symm b :=
    (RMatrix.classification T).apply_symm_apply _
  rw [w]
  exact changeTensorBraided F (monoidal_ofOplax T).symm b f

section Strict
variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]

/-- Strictness of a braided functor is invariant under a change of presentation. -/
theorem changeTensor_strict {D : Type*} [Category* D] {S S' : MonoidalCategory D}
    (F : A ⥤ D) (e : S = S') (a : letI := S; BraidedCategory D)
    (h : letI := S; letI := a; ∃ _ : F.Braided, StrictMonoidal F) :
    letI := S'; letI := changeTensor e a; ∃ _ : F.Braided, StrictMonoidal F := by
  subst S'
  exact h

theorem matrixOfModules_strict (F : A ⥤ T.Algebra)
    (h : letI := Monad.Algebra.monoidalCategory (T := T); letI := b
         ∃ _ : F.Braided, StrictMonoidal F) :
    letI := ofOplax T; letI := (matrixOfModules b).braiding
    ∃ _ : F.Braided, StrictMonoidal F := by
  let := ofOplax T
  have w : (matrixOfModules b).braiding = changeTensor (monoidal_ofOplax T).symm b :=
    (RMatrix.classification T).apply_symm_apply _
  rw [w]
  exact changeTensor_strict F (monoidal_ofOplax T).symm b h
end Strict

end CatLib.Bimonad

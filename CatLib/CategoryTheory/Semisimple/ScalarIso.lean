/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:39:33 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.CompatibleIso

/-! # Scalar automorphisms of the identity functor

On semisimple categories a family of unit scalars gives an
automorphism of the identity functor, independently of any tensor structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorIdentityAut
open CategoryTheory

section
variable (k : Type*) [Semiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]

/-- A unit scalar acts by an invertible endomorphism on any object. -/
def scalarIso (a : kˣ) (X : C) : X ≅ X where
  hom := (a : k) • 𝟙 X
  inv := ((a⁻¹ : kˣ) : k) • 𝟙 X
  hom_inv_id := by simp [Linear.comp_smul, smul_smul]
  inv_hom_id := by simp [Linear.comp_smul, smul_smul]

end

variable (k : Type*) [Semiring k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    (ss : ∀ X : C, IsFiniteSemisimple X) (s : SimpleClass C → kˣ)

theorem scalarIso_naturality (i j : SimpleClass C) (f : i.rep ⟶ j.rep) :
    f ≫ (scalarIso k (s j) j.rep).hom = (scalarIso k (s i) i.rep).hom ≫ f := by
  exact Semisimple.natural_on_simples_of_endomorphisms (𝟭 C) (𝟭 C)
    (fun l => (scalarIso k (s l) l.rep).hom)
    (fun l a => by simp [scalarIso, Linear.comp_smul, Linear.smul_comp]) i j f

/-- The natural automorphism with the prescribed family of eigenvalues.
Splitting of simple endomorphism algebras is unnecessary. -/
def isoOfScalars : 𝟭 C ≅ 𝟭 C :=
  Semisimple.isoOfCompatibleComponents ss (𝟭 C) (𝟭 C)
    (fun i => scalarIso k (s i) i.rep) (scalarIso_naturality k s)

theorem isoOfScalars_app (i : SimpleClass C) :
    (isoOfScalars k ss s).hom.app i.rep = (s i : k) • 𝟙 i.rep :=
  Semisimple.isoOfCompatibleComponents_hom_app ss (𝟭 C) (𝟭 C)
    (fun j => scalarIso k (s j) j.rep) (scalarIso_naturality k s) i

end CatLib.TensorIdentityAut

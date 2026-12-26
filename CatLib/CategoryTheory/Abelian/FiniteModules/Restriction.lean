/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Restriction of scalars between finitely generated modules over finite-dimensional algebras.
-/
public import CatLib.CategoryTheory.Abelian.FiniteModules.Presentation
public import CatLib.CategoryTheory.Linear.Exact
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public section
/-! # Restriction of scalars for finitely generated modules -/

open CategoryTheory CategoryTheory.Limits

universe w

namespace CatLib.FiniteModules

open CatLib.TensorCategory

section Restrict

open ModuleCat

variable (k : Type w) [Field k] {S T : Type w} [Ring S] [Ring T] [Algebra k S] [Algebra k T]
variable [Module.Finite k S] [Module.Finite k T]

omit [Module.Finite k S] in
/-- A finitely generated module over a finite-dimensional algebra `T` stays finitely
generated when its scalars are restricted along a homomorphism of finite-dimensional
algebras `S → T`. -/
theorem finite_restrictScalars (φ : S →ₐ[k] T) (Z : FGModuleCat.{w} T) :
    Module.Finite S ((ModuleCat.restrictScalars φ.toRingHom).obj Z.obj) := by
  have : Module.Finite k Z := finite_of_fgModuleCat k T Z
  let f : Z →ₗ[k] (ModuleCat.restrictScalars φ.toRingHom).obj Z.obj :=
    { toFun := fun z => z
      map_add' := fun _ _ => rfl
      map_smul' := fun c z => by
        change algebraMap k T c • z = φ (algebraMap k S c) • z
        rw [φ.commutes] }
  have : Module.Finite k ((ModuleCat.restrictScalars φ.toRingHom).obj Z.obj) :=
    Module.Finite.of_surjective f fun z => ⟨z, rfl⟩
  exact Module.Finite.of_restrictScalars_finite k S _

/-- Restriction of scalars along a homomorphism `S → T` of finite-dimensional algebras, as a
functor between the categories of finitely generated modules. -/
noncomputable def restrictFunctor (φ : S →ₐ[k] T) : FGModuleCat.{w} T ⥤ FGModuleCat.{w} S :=
  (ModuleCat.isFG S).lift ((ModuleCat.isFG T).ι ⋙ ModuleCat.restrictScalars φ.toRingHom)
    fun Z => finite_restrictScalars k φ Z

end Restrict

end CatLib.FiniteModules

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Endomorphism algebras and finiteness of the extension of scalars of a linear category.
-/
public import CatLib.CategoryTheory.Linear.ScalarExtension.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section
/-!
# Endomorphism algebras of the extension of scalars

Let `C` be a `k`-linear category and `L` a commutative `k`-algebra.

* `CatLib.TensorCategory.ScalarExt.finite_hom`: the morphism spaces of `ScalarExt k L C` are finite over
  `L` when those of `C` are finite over `k`.
* `CatLib.TensorCategory.ScalarExt.endAlgEquiv X`: the endomorphism algebra of an object `X` of
  `ScalarExt k L C` is the `L`-algebra `L ⊗[k] End X.obj`. The two have the same elements,
  and the equivalence is the identity map: what it records is that the products agree.
-/

universe w w' v u

namespace CatLib.TensorCategory.ScalarExt

open CategoryTheory TensorProduct

variable {k : Type w} [CommRing k] {L : Type w'} [CommRing L] [Algebra k L] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C]

/-- The morphism spaces of the extension of scalars are finite over `L` when those of `C` are
finite over `k`. -/
instance finite_hom (X Y : ScalarExt k L C) [Module.Finite k (X.obj ⟶ Y.obj)] :
    Module.Finite L (X ⟶ Y) :=
  inferInstanceAs (Module.Finite L (L ⊗[k] (X.obj ⟶ Y.obj)))

noncomputable def homEquiv (X : ScalarExt k L C) :
    (L ⊗[k] End X.obj) ≃+ (X ⟶ X) :=
  (TensorProduct.congr (LinearEquiv.refl k L) (End.linearEquiv (X := X.obj) (R := k))).toAddEquiv

/-- Composition on extended endomorphisms agrees with multiplication. -/

theorem mul_eq_comp (X : ScalarExt k L C) (s t : L ⊗[k] End X.obj) :
    homEquiv X (s * t) = homEquiv X t ≫ homEquiv X s := by
  induction s using TensorProduct.inductionOn with
  | add s s' hs hs' =>
    rw [add_mul, map_add, map_add, hs, hs', Preadditive.comp_add]

  | tmul a f =>
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' =>
      rw [mul_add, map_add, map_add, ht, ht', Preadditive.add_comp]

    | tmul b g =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_comm a b]
      simp only [homEquiv, LinearEquiv.coe_toAddEquiv]
      rfl

/-- The endomorphism algebra of an object `X` of the extension of scalars is the `L`-algebra
`L ⊗[k] End X.obj` via the induced equivalence of hom spaces. -/
noncomputable def endAlgEquiv (X : ScalarExt k L C) : End X ≃ₐ[L] L ⊗[k] End X.obj :=
  AlgEquiv.symm {
    toFun := fun s => End.of (homEquiv X s)
    invFun := fun f => (homEquiv X).symm f.asHom
    left_inv := fun s => (homEquiv X).symm_apply_apply s
    right_inv := fun f => End.ext ((homEquiv X).apply_symm_apply _)
    map_mul' := fun s t => End.ext (mul_eq_comp X s t)
    map_add' := fun s t => End.ext (map_add (homEquiv X) s t)
    commutes' := fun r => by
      apply End.ext
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one]
      change homEquiv X (r ⊗ₜ[k] 1) = r • homMk 1 (𝟙 X.obj)
      rw [smul_homMk, mul_one]
      simp only [homEquiv, LinearEquiv.coe_toAddEquiv]
      rfl }

end CatLib.TensorCategory.ScalarExt

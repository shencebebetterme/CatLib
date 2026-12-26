/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Every Deligne tensor product of finite linear abelian categories is a finite linear abelian
category, is exact in each variable and satisfies the Hom formula.
-/
public import CatLib.TensorCategory.ActionExact
public import CatLib.TensorCategory.DeligneUnique
public import CatLib.CategoryTheory.Abelian.DeligneExistence
public import CatLib.CategoryTheory.Abelian.FiniteModules.TensorHom

@[expose] public section
open CatLib
/-! # Properties of the Deligne tensor product of finite linear abelian categories -/

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v


namespace CatLib.FiniteModules

open CatLib.TensorCategory

section Exact

open ModuleCat

variable (k : Type w) [Field k] {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

end Exact

end CatLib.FiniteModules

namespace CatLib.TensorCategory

section Transfer

variable {k : Type w} [Field k] {M N M' N' P : Type*} [Category M] [Category N] [Category M']
  [Category N'] [Category P] [Preadditive M] [Linear k M] [Preadditive N] [Linear k N]
  [Preadditive M'] [Linear k M'] [Preadditive N'] [Linear k N'] [Preadditive P] [Linear k P]

/-- The Hom formula passes along fully faithful linear functors in the two variables: if
the map `Hom (x, x') ⊗ Hom (y, y') → Hom (F (x, y), F (x', y'))` of a functor of two
variables `F` is a linear equivalence at the images of `m`, `m'` under `E₁` and of `n`, `n'`
under `E₂`, then so is the one of `(m, n) ↦ F (E₁ m, E₂ n)` at `m`, `m'`, `n`, `n'`. -/
theorem exists_linearEquiv_hom_of_precomp (F : M' ⥤ N' ⥤ P) (E₁ : M ⥤ M') [E₁.Full]
    [E₁.Faithful] [E₁.Additive] [E₁.Linear k] (E₂ : N ⥤ N') [E₂.Full] [E₂.Faithful]
    [E₂.Additive] [E₂.Linear k] {m m' : M} {n n' : N}
    (e : (E₁.obj m ⟶ E₁.obj m') ⊗[k] (E₂.obj n ⟶ E₂.obj n') ≃ₗ[k]
      ((F.obj (E₁.obj m)).obj (E₂.obj n) ⟶ (F.obj (E₁.obj m')).obj (E₂.obj n')))
    (he : ∀ (f : E₁.obj m ⟶ E₁.obj m') (g : E₂.obj n ⟶ E₂.obj n'),
      e (f ⊗ₜ[k] g) = (F.map f).app (E₂.obj n) ≫ (F.obj (E₁.obj m')).map g) :
    ∃ e' : (m ⟶ m') ⊗[k] (n ⟶ n') ≃ₗ[k]
        (((E₁ ⋙ F ⋙ (Functor.whiskeringLeft N N' P).obj E₂).obj m).obj n ⟶
          ((E₁ ⋙ F ⋙ (Functor.whiskeringLeft N N' P).obj E₂).obj m').obj n'),
      ∀ (f : m ⟶ m') (g : n ⟶ n'),
        e' (f ⊗ₜ[k] g) =
          ((E₁ ⋙ F ⋙ (Functor.whiskeringLeft N N' P).obj E₂).map f).app n ≫
            ((E₁ ⋙ F ⋙ (Functor.whiskeringLeft N N' P).obj E₂).obj m').map g := by
  let e₁ : (m ⟶ m') ≃ₗ[k] (E₁.obj m ⟶ E₁.obj m') :=
    LinearEquiv.ofBijective (E₁.mapLinearMap k)
      ⟨fun _ _ h => E₁.map_injective h, E₁.map_surjective⟩
  let e₂ : (n ⟶ n') ≃ₗ[k] (E₂.obj n ⟶ E₂.obj n') :=
    LinearEquiv.ofBijective (E₂.mapLinearMap k)
      ⟨fun _ _ h => E₂.map_injective h, E₂.map_surjective⟩
  refine ⟨TensorProduct.congr e₁ e₂ ≪≫ₗ e, fun f g => ?_⟩
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  exact he (E₁.map f) (E₂.map g)

end Transfer

section Properties

open ModuleCat

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [AdmitsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [AdmitsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

namespace IsDeligneTensorProduct

/-- Every Deligne tensor product of finite linear abelian categories is the tensor product
of modules: if `T : M × N → P` is universal, there are finite-dimensional algebras `A`, `B`
and right exact linear equivalences of `M`, `N` and `P` with the categories of finitely
generated modules over `A`, `B` and `A ⊗ B` that carry `T` to the tensor product of
modules. -/
theorem exists_equivalence_fgModuleCat {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) :
    ∃ (A B : Type v) (_ : Ring A) (_ : Ring B) (_ : Algebra k A) (_ : Algebra k B)
      (_ : Module.Finite k A) (_ : Module.Finite k B) (e₁ : M ≌ FGModuleCat.{v} A)
      (e₂ : N ≌ FGModuleCat.{v} B) (e : FGModuleCat.{v} (A ⊗[k] B) ≌ P),
      IsRightExactLinear k e₁.functor ∧ IsRightExactLinear k e₂.functor ∧
        IsRightExactLinear k e.functor ∧
        Nonempty ((e₁.functor ⋙ FiniteModules.tensorFunctor k ⋙
          (Functor.whiskeringLeft N (FGModuleCat.{v} B) _).obj e₂.functor) ⋙
            (Functor.whiskeringRight N _ P).obj e.functor ≅ T) := by
  obtain ⟨A, _, _, _, e₁, _, _⟩ := AdmitsFiniteAbelian.exists_equivalence_fgModuleCat k M
  obtain ⟨B, _, _, _, e₂, _, _⟩ := AdmitsFiniteAbelian.exists_equivalence_fgModuleCat k N
  have : Module.Finite k (A ⊗[k] B) := Module.Finite.tensorProduct k A B
  have h₁ := isRightExactLinear_of_equivalence k e₁
  have h₂ := isRightExactLinear_of_equivalence k e₂
  obtain ⟨e, he, ⟨θ⟩⟩ :=
    ((FiniteModules.isDeligneTensorProduct_tensorFunctor k A B).precomp_of_isEquivalence
      e₁.functor h₁ e₂.functor h₂).exists_equivalence h
  exact ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e₁, e₂, e, h₁, h₂, he, ⟨θ⟩⟩

/-- The Deligne tensor product of two finite linear abelian categories is a finite linear
abelian category. -/
theorem isFiniteAbelian {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) :
    AdmitsFiniteAbelian k P := by
  obtain ⟨A, B, _, _, _, _, _, _, e₁, e₂, e, -, -, ⟨_, _, -⟩, -⟩ :=
    h.exists_equivalence_fgModuleCat
  have : Module.Finite k (A ⊗[k] B) := Module.Finite.tensorProduct k A B
  let := IsNoetherianRing.of_finite k (A ⊗[k] B)
  let : FiniteAbelianCategory k (FGModuleCat.{v} (A ⊗[k] B)) := FiniteModules.finiteAbelian k _
  have : AdmitsFiniteAbelian k (FGModuleCat.{v} (A ⊗[k] B)) := .ofExisting k
  exact AdmitsFiniteAbelian.of_equivalence k e

/-- The Hom formula for the Deligne tensor product of finite linear abelian categories: for
a universal functor `T : M × N → P` there is a linear equivalence
`Hom (m, m') ⊗ Hom (n, n') ≃ Hom (T (m, n), T (m', n'))` that takes `f ⊗ g` to the value of
`T` at the pair `(f, g)`. -/
theorem exists_linearEquiv_hom {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) (m m' : M)
    (n n' : N) :
    ∃ e : (m ⟶ m') ⊗[k] (n ⟶ n') ≃ₗ[k] ((T.obj m).obj n ⟶ (T.obj m').obj n'),
      ∀ (f : m ⟶ m') (g : n ⟶ n'), e (f ⊗ₜ[k] g) = (T.map f).app n ≫ (T.obj m').map g := by
  obtain ⟨A, B, _, _, _, _, _, _, e₁, e₂, e, ⟨_, _, -⟩, ⟨_, _, -⟩, ⟨_, _, -⟩, ⟨θ⟩⟩ :=
    h.exists_equivalence_fgModuleCat
  obtain ⟨ε₀, hε₀⟩ := FiniteModules.exists_linearEquiv_hom_tensorFunctor k
    (e₁.functor.obj m) (e₁.functor.obj m') (e₂.functor.obj n) (e₂.functor.obj n')
  obtain ⟨ε₁, hε₁⟩ := exists_linearEquiv_hom_of_precomp (FiniteModules.tensorFunctor k)
    e₁.functor e₂.functor ε₀ hε₀
  exact exists_linearEquiv_hom_of_iso _ e.functor T θ ε₁ hε₁

end IsDeligneTensorProduct

end Properties

end CatLib.TensorCategory

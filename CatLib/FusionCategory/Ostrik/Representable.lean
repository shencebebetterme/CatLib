/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Representable
public import CatLib.TensorCategory.Existence
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.InternalHom
public import CatLib.TensorCategory.ModuleCategory

@[expose] public section
open CatLib
/-!
# Representable functors on a finite semisimple category, and internal Homs

Let `k` be an algebraically closed field and `C` a finite semisimple `k`-linear abelian
category. For an additive `k`-linear functor `F` from `C` to a `k`-linear category `M` with
finite-dimensional spaces of morphisms and an object `n` of `M`, the functor `X ↦ Hom(F X, n)`
is representable: a representing object is the direct sum, over the classes `a` of simple
objects of `C`, of `dim Hom(F a, n)` copies of the representative of `a`. For the functor
`X ↦ X ⊙ₗ m` of an action of a multifusion category this gives the internal Homs.

* `CatLib.TensorCategory.exists_bijective_of_isSemisimple`: the representing object of `X ↦ Hom(F X, n)`.
* `CatLib.TensorCategory.nonempty_internalHom`: a locally finite category with a bilinear action of a
  multifusion category has all internal Homs.
-/

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits

namespace CatLib.TensorCategory

section Representable

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [AdmitsFiniteAbelian k C] [HasSimpleBiproducts C]
  {M : Type u'} [Category.{v'} M] [Preadditive M] [Linear k M]
  [∀ x y : M, Module.Finite k (x ⟶ y)]
  (F : C ⥤ M) [F.Additive] [F.Linear k]

include k

/-- The functor `X ↦ Hom(F X, n)` on a finite semisimple linear category is representable:
there are an object `R` and bijections from `Hom(X, R)` to `Hom(F X, n)`, natural in `X`. -/
theorem exists_bijective_of_isSemisimple (n : M) :
    ∃ (R : C) (ψ : ∀ X : C, (X ⟶ R) → (F.obj X ⟶ n)),
      (∀ X, Function.Bijective (ψ X)) ∧
        ∀ (X' X : C) (f : X' ⟶ X) (g : X ⟶ R), ψ X' (f ≫ g) = F.map f ≫ ψ X g := by
  obtain ⟨J, ε, hε⟩ := (Linear.IsFiniteSemisimple.of_admits k C).exists_universalArrow F n
  exact ⟨J, fun _ f => F.map f ≫ ε, hε, fun _ _ f g =>
    (congrArg (· ≫ ε) (F.map_comp f g)).trans (Category.assoc _ _ _)⟩

end Representable

section InternalHom

open MonoidalCategory MonoidalLeftAction

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsMultifusion k C]
  {M : Type u'} [Category.{v'} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] [AdmitsLocallyFinite k M]

include k in
/-- A locally finite `k`-linear category on which a multifusion category over an algebraically
closed field `k` acts bilinearly has an internal Hom from `m` to `n` for all objects `m` and
`n`. Of local finiteness only the finite dimension of the spaces of morphisms is used. -/
theorem nonempty_internalHom (m n : M) : Nonempty (InternalHom C m n) := by
  have : ∀ x y : M, Module.Finite k (x ⟶ y) := AdmitsLocallyFinite.finite_hom
  have : (actionRight C m).Additive := ⟨fun {_ _ f g} => by
    change (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m
    exact ActionLinear.add_actionHomLeft (k := k) f g m⟩
  have : (actionRight C m).Linear k := ⟨fun {_ _} f r => by
    change (r • f) ⊵ₗ m = r • f ⊵ₗ m
    exact ActionLinear.smul_actionHomLeft r f m⟩
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨R, ψ, hψ, hnat⟩ := exists_bijective_of_isSemisimple k (actionRight C m) n
  let ψ' : ∀ Z : C, (Z ⟶ R) → (Z ⊙ₗ m ⟶ n) := ψ
  have hψ' : ∀ Z : C, Function.Bijective (ψ' Z) := hψ
  have hnat' : ∀ (Z Z' : C) (f : Z ⟶ Z') (g : Z' ⟶ R), ψ' Z (f ≫ g) = f ⊵ₗ m ≫ ψ' Z' g := hnat
  refine ⟨⟨R, fun Z => (Equiv.ofBijective (ψ' Z) (hψ' Z)).symm, fun {Z Z'} f g => ?_⟩⟩
  apply (Equiv.ofBijective (ψ' Z) (hψ' Z)).injective
  rw [Equiv.apply_symm_apply, Equiv.ofBijective_apply, hnat']
  exact congrArg _ ((Equiv.ofBijective (ψ' Z') (hψ' Z')).apply_symm_apply g).symm

end InternalHom

end CatLib.TensorCategory

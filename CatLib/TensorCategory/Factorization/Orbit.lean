/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:51:25 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Regular
public import CatLib.TensorCategory.RelativeSequence.Translation

/-! # Recognition of a finite factorization by a regular orbit -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
open FiniteFactorization

variable [i.Full] (m : M) [(actionRight A m).IsEquivalence]

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
/-- Transport the Deligne product through the two regular orbit
equivalences. The exterior pairs become the ordered tensor products. -/
theorem exact_of_orbit [(actionRight B ((slice T).obj m)).IsEquivalence]
    (e : Extends i T) {q : C ⥤ B} [q.Additive] [q.Monoidal] [IsTensorFunctor k q] [q.Full]
    (u : ∀ X, q.obj X ⊙ₗ (slice T).obj m ≅ T.tensor.obj.obj (X,m)) :
    FiniteFactorization.Exact (k := k) i q := by
  let g := (actionRight A m).asEquivalence
  let f := (actionRight B ((slice T).obj m)).asEquivalence
  let : g.functor.Linear k := inferInstanceAs ((actionRight A m).Linear k)
  let : f.functor.Linear k := inferInstanceAs ((actionRight B ((slice T).obj m)).Linear k)
  let : f.symm.functor.Linear k := inferInstanceAs (f.inverse.Linear k)
  let a : C ≌ C := CategoryTheory.Equivalence.refl
  let b : A ≌ A := CategoryTheory.Equivalence.refl
  let : a.functor.Linear k := inferInstanceAs ((𝟭 C).Linear k)
  let : b.functor.Linear k := inferInstanceAs ((𝟭 A).Linear k)
  let D := T.swap.ofEquivalences g a
  let H := (deligneRestriction k B D.tensor).obj
    ⟨f.inverse,inferInstanceAs (PreservesFiniteColimits f.inverse),inferInstance⟩
  let V := D.ofSquare b a f.symm H (Iso.refl _)
  apply exact_of_product V
  intro Y X
  exact ⟨f.inverse.mapIso (mixed_orbit e (m := m) u Y X).some.symm ≪≫
    f.unitIso.symm.app (i.obj Y ⊗ q.obj X)⟩

include m in
/-- The second tensor embedding is obtained by evaluating the
translations at the image of the regular generator. -/
theorem regular_factors (h : IsExact i T) (e : Extends i T)
    (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)
    (ta : TransitiveAction A M) (r : Translations B T) :
    ∃ (q : C ⥤ B) (_ : q.Monoidal) (_ : q.Additive) (_ : IsTensorFunctor k q) (_ : q.Full),
      FiniteFactorization.Exact (k := k) i q := by
  let := RingCategory.simpleUnit (C := A) k
  let := RingCategory.simpleUnit (C := B) k
  let := RingCategory.simpleUnit (C := C) k
  let : Simple ((𝟙_ A) ⊙ₗ m) := simple_obj (actionRight A m) (𝟙_ A)
  let : Simple m := Simple.of_iso (λₗ[A] m).symm
  let := orbit_equivalence i T lin m h e ta (Simple.not_isZero _)
  obtain ⟨q,⟨_⟩,_,_,⟨ff⟩,⟨u⟩⟩ := r.embedding m
  let := ff.full
  let F := actionRight B ((slice T).obj m)
  let : PreservesFiniteColimits (Prod.sectL C m ⋙ T.tensor.obj) := (T.tensor.property.1 m).1
  let : PreservesFiniteColimits (q ⋙ F) := preservesFiniteColimits_of_natIso u.symm
  let := preservesFiniteColimits_of_reflects_of_preserves q F
  let := isTensorFunctor_of_rightExactMonoidal k q (Simple.not_isZero _)
  exact ⟨q,inferInstance,inferInstance,inferInstance,inferInstance,
    exact_of_orbit m e (fun X => u.app X)⟩

end RelativeSequence
end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:24:37 +08:00
-/
import CatLib.CategoryTheory.Abelian.DeligneBiexact

/-! Test the generality of EGNO 1.11.2(iv) and (v) with neither finite
simple class sets nor enough projectives in any category. -/

open CategoryTheory Limits CatLib
open scoped TensorProduct CategoryTheory.Prod

universe v l
variable {k : Type l} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)

example {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    (T.exteriorHomEquiv X X' Y Y').symm (T.tensor.obj.map (f ×ₘ g)) = f ⊗ₜ[k] g := by
  rw [← T.exteriorHomEquiv_tmul, LinearEquiv.symm_apply_apply]

example (X : C) (Y : D) :
    PreservesFiniteLimits (Prod.sectL C Y ⋙ T.tensor.obj) ∧
      PreservesFiniteLimits (Prod.sectR X D ⋙ T.tensor.obj) :=
  ⟨T.exterior_biexact.1 Y,T.exterior_biexact.2 X⟩

-- No projectives are needed to identify the original action of a fully faithful lift.
example {A : Type (max (v+1) l)} [Category.{v} A] [Abelian A] [Linear k A]
    (H : RightExactBilinearFunctor k C D A) (h : (T.lift H).obj.FullyFaithful)
    (X X' : C) (Y Y' : D) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (H.obj.obj (X,Y) ⟶ H.obj.obj (X',Y')),
      ∀ f g, e (f ⊗ₜ[k] g) = H.obj.map (f ×ₘ g) :=
  ⟨LinearEquiv.ofBijective _ (T.mapTensor_bijective_of_fullyFaithful_lift H h X X' Y Y'),
    fun f g => H.mapTensor_tmul f g⟩

variable [LocallyFinite k C] [LocallyFinite k D] [LocallyFinite k E]

example [IsAlgClosed k] {A : Type (max (v+1) l)} [Category.{v} A] [Abelian A] [Linear k A]
    (F : RightExactBilinearFunctor k C D A)
    (left : ∀ Y : D, PreservesFiniteLimits (Prod.sectL C Y ⋙ F.obj))
    (right : ∀ X : C, PreservesFiniteLimits (Prod.sectR X D ⋙ F.obj)) :
    PreservesFiniteLimits (T.lift F).obj ∧ PreservesFiniteColimits (T.lift F).obj :=
  T.lift_exact F left right

#print axioms DeligneTensorProduct.exteriorHomEquiv
#print axioms DeligneTensorProduct.exterior_biexact
#print axioms DeligneTensorProduct.simple_pair
#print axioms DeligneTensorProduct.exists_iso_simple_pair
#print axioms DeligneTensorProduct.preservesFiniteLimits_of_biexact
#print axioms DeligneTensorProduct.lift_exact
#print axioms ExactOnSimpleQuotients.preservesFiniteLimits
#print axioms ExactOnSimpleQuotients.mono_map_kernel_of_factorization

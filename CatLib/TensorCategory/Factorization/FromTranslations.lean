/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:08:08 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.RegularDualOrbit
public import CatLib.TensorCategory.RelativeSequence.DualEvaluation
public import CatLib.TensorCategory.Factorization.Orbit
public import CatLib.TensorCategory.Center.FiniteProducts

/-! # Factorization of the dual from an extension with exterior translations -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe a b c m n
variable {k : Type v} [Field k] [IsAlgClosed k] {A : Type a} {B : Type b} {C : Type c}
    {M : Type m} {N : Type n}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {T : DeligneTensorProduct.{v,v+1} k C M N}

/-- Both embeddings can be constructed with prescribed tensor models
for the two endpoint duals and for the middle dual. -/
theorem finite_dual_of_models (h : IsExact i T)
    (ta : TransitiveAction A M) (m0 : ∃ x : M, ¬ IsZero x)
    (tr : ExteriorTranslations i T)
    {D E Q : Type*} [Category.{v} D] [Category.{v} E] [Category.{v} Q]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E] [FiniteTensorCategory k Q]
    (a : DualModel k A M Q) (b : DualModel k B N E) (c : DualModel k C C D) :
    ∃ (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full)
      (q : Q ⥤ E) (_ : q.Monoidal) (_ : q.Additive) (_ : IsTensorFunctor k q) (_ : q.Full),
      FiniteFactorization.Exact (k := k) j q := by
  let := RingCategory.simpleUnit (C := C) k
  let := c.evalAction
  let := c.evalLinear (ModuleWeight.exact k (FiniteFactorization.regular_transitive k))
  have ev : ∀ X x, Nonempty (X ⊙ₗ x ≅ (c.equiv.functor.obj X).unmop.obj.toFunctor.obj x) :=
    fun _ _ => ⟨Iso.refl _⟩
  obtain ⟨U,_,_,_,_,⟨S⟩⟩ := exists_finiteAbelianDeligne.{v,v+1} k Q C
  obtain ⟨_,_,j,_,_,_,_,ext,r,orb⟩ :=
    regular_dual_orbit S h ta m0 a b c ev tr
  let := c.regular_equivalence ev
  obtain ⟨q,⟨_⟩,_,_,⟨ff⟩,⟨u⟩⟩ := r.embedding (𝟙_ C)
  let := ff.full
  let F := actionRight E ((slice S).obj (𝟙_ C))
  let := RingCategory.simpleUnit (C := E) k
  let := RingCategory.simpleUnit (C := Q) k
  let : PreservesFiniteColimits (Prod.sectL Q (𝟙_ C) ⋙ S.tensor.obj) := (S.tensor.property.1 _).1
  let : PreservesFiniteColimits (q ⋙ F) := preservesFiniteColimits_of_natIso u.symm
  let := preservesFiniteColimits_of_reflects_of_preserves q F
  let := isTensorFunctor_of_rightExactMonoidal k q (Simple.not_isZero _)
  exact ⟨j,inferInstance,inferInstance,inferInstance,inferInstance,
    q,inferInstance,inferInstance,inferInstance,inferInstance,
    exact_of_orbit (𝟙_ C) ext (fun X => u.app X)⟩

/-- Basak–Gelaki 5.1(1) from the original translated extension.
The dual categories, both embeddings and the factorization are outputs. -/
theorem exists_finite_dual_factorization (h : IsExact i T)
    (ta : TransitiveAction A M) (m0 : ∃ x : M, ¬ IsZero x)
    (tr : ExteriorTranslations i T) :
    ∃ (D : Type (max c v)) (_ : Category.{v} D) (_ : FiniteTensorCategory k D)
      (E : Type (max b n v)) (_ : Category.{v} E) (_ : FiniteTensorCategory k E)
      (Q : Type (max a m v)) (_ : Category.{v} Q) (_ : FiniteTensorCategory k Q)
      (_ : DualModel k A M Q) (_ : DualModel k B N E) (_ : DualModel k C C D)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full)
      (q : Q ⥤ E) (_ : q.Monoidal) (_ : q.Additive) (_ : IsTensorFunctor k q) (_ : q.Full),
      FiniteFactorization.Exact (k := k) j q := by
  let := RingCategory.simpleUnit (C := C) k
  have tc := FiniteFactorization.regular_transitive (D := C) k
  have tb := tr.extends_action.transitive h.1 ta
  obtain ⟨x,hx⟩ := m0
  have nz : ∃ y : N, ¬ IsZero y := ⟨_,slice_nonzero (T := T) hx⟩
  obtain ⟨Q,_,_,a,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k ta) (ta.indecomposable k) ⟨x,hx⟩
  obtain ⟨E,_,_,b,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k tb) (tb.indecomposable k) nz
  obtain ⟨D,_,_,c,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k tc) (tc.indecomposable k) ⟨𝟙_ C,Simple.not_isZero _⟩
  exact ⟨D,inferInstance,inferInstance,E,inferInstance,inferInstance,Q,inferInstance,inferInstance,
    a,b,c,finite_dual_of_models h ta ⟨x,hx⟩ tr a b c⟩

end CatLib.RelativeSequence

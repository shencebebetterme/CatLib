/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:06:58 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveEvaluation
public import CatLib.TensorCategory.RelativeSequence.SliceExactness
public import CatLib.TensorCategory.RelativeSequence.BaseChange

/-! # From subquotient dominance to quotient dominance for relative sequences -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 600000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}

omit [i.Additive] [i.Monoidal] [IsTensorFunctor k i] in
/-- Subquotient dominance of the functor in (5) already suffices to
make the B-action transitive. -/
theorem Extends.transitive_of_subquotients (e : Extends i T)
    (dom : IsDominant (action B T)) (ta : TransitiveAction A M) :
    TransitiveAction B N := by
  apply e.transitive_of_dominant
  intro s Y
  let P := Projective.over s.rep
  have nz : ¬ IsZero P := fun h => Simple.not_isZero s.rep
    (IsZero.of_epi_eq_zero (Projective.π s.rep) (h.eq_zero_of_src _))
  obtain ⟨X,Z,j,p,mj,ep⟩ := ProjectiveEvaluation.dominant dom P nz Y
  obtain ⟨L,g,eg⟩ := (ModuleInternalHom.generator_iff_composition_factors k (ModuleWeight.exact k ta)
    s.rep).mpr (fun t => ta _ (Simple.not_isZero _) t.rep) P
  let : PreservesFiniteColimits (slice T) := (T.tensor.property.2 _).1
  let := (actionLeft_exact (M := N) X).2
  let f : (X ⊗ i.obj L) ⊙ₗ (slice T).obj s.rep ⟶ X ⊙ₗ (slice T).obj P :=
    (αₗ X (i.obj L) _).hom ≫ (actionLeft N X).map ((e.restrict L s.rep).some.hom ≫ (slice T).map g)
  have ef : Epi f := by unfold f; infer_instance
  exact ⟨X ⊗ i.obj L, IsSubquotientOf.trans (Y := X ⊙ₗ (slice T).obj P)
    ⟨Z,j,p,mj,ep⟩ ⟨_,𝟙 _,f,inferInstance,ef⟩⟩

omit [i.Additive] [i.Monoidal] [IsTensorFunctor k i] in
/-- With naturality in the slice argument, subquotient dominance is
equivalent to quotient dominance. No Frobenius assumption on Rex(M,N)
is needed. -/
theorem Extends.surjective_iff_dominant (e : Extends i T)
    (u : ∀ L : A, Nonempty (slice T ⋙ actionLeft N (i.obj L) ≅ actionLeft M L ⋙ slice T))
    (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) :
    Surjective B T ↔ IsDominant (action B T) := by
  refine ⟨fun h Y => ?_,fun d => surjective_of_slice i T u ta (e.transitive_of_subquotients d ta) nz⟩
  obtain ⟨X,p,ep⟩ := h Y
  exact ⟨X,_,𝟙 _,p,inferInstance,ep⟩

/-- The dimension criterion with the subquotient definition of dominance. -/
theorem Extends.dominant_dimension_criterion [i.Full] (e : Extends i T)
    (dom : IsDominant (action B T)) (ta : TransitiveAction A M)
    (nz : ∃ m : M, ¬ IsZero m) :
    globalFPDim k A * globalFPDim k C ≤ globalFPDim k B ∧
      ((Normal B T ∧ ∀ X, i.essImage X ↔ kernel B T X) ↔
        globalFPDim k B = globalFPDim k A * globalFPDim k C) :=
  e.dimension ta (e.transitive_of_subquotients dom ta) nz

/-- A direct test of exactness using only subquotients and dimensions. -/
theorem Extends.exact_iff_dominant_dimension [i.Full] (e : Extends i T)
    (u : ∀ L : A, Nonempty (slice T ⋙ actionLeft N (i.obj L) ≅ actionLeft M L ⋙ slice T))
    (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) :
    IsExact i T ↔ IsDominant (action B T) ∧ globalFPDim k B = globalFPDim k A * globalFPDim k C := by
  unfold IsExact
  rw [e.surjective_iff_dominant u ta nz]
  exact and_congr_right fun d => (e.dominant_dimension_criterion d ta nz).2

end CatLib.RelativeSequence

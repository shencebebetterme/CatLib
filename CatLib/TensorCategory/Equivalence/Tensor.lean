/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Recognition
/-
Multitensor, tensor, multifusion and fusion categories are invariant under tensor
equivalence.
-/
public import CatLib.TensorCategory.Equivalence.Linear
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

@[expose] public section
open CatLib
/-! # Tensor equivalences preserve the classes of tensor categories -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A monoidal category that is monoidally equivalent to a rigid one is rigid. -/
theorem nonempty_rigidCategory_of_equivalence (e : C ≌ D) [e.functor.Monoidal]
    (h : Nonempty (RigidCategory C)) : Nonempty (RigidCategory D) := by
  obtain ⟨r⟩ := h
  let := e.inverseMonoidal
  exact ⟨rigidCategoryOfEquivalence (F := e.inverse) e.symm.toAdjunction⟩

end Monoidal

section Preadditive

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [MonoidalCategory D]

/-- If the tensor product of `C` is additive in each variable, so is the tensor product of
a category equivalent to `C` by an additive monoidal functor. -/
theorem monoidalPreadditive_of_equivalence (e : C ≌ D) [e.functor.Monoidal]
    [e.functor.Additive] [MonoidalPreadditive C] : MonoidalPreadditive D := by
  let := e.inverseMonoidal
  exact monoidalPreadditive_of_faithful e.inverse

end Preadditive

section Linear

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- If the tensor product of `C` is linear in each variable, so is the tensor product of a
category equivalent to `C` by a linear monoidal functor. -/
theorem monoidalLinear_of_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Additive]
    [e.functor.Linear k] [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] :
    MonoidalLinear k D := by
  let := e.inverseMonoidal
  exact MonoidalLinear.ofFaithful k e.inverse

/-- If the endomorphisms of the unit object of `C` are the scalars, the same holds in a
category equivalent to `C` by a linear monoidal functor. -/
theorem bijective_algebraMap_end_unit_of_equivalence (e : C ≌ D) [e.functor.Monoidal]
    [e.functor.Additive] [e.functor.Linear k]
    (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    Function.Bijective (algebraMap k (End (𝟙_ D))) := by
  let ε : 𝟙_ D ≅ e.functor.obj (𝟙_ C) := Functor.Monoidal.εIso e.functor
  have hφ : Function.Bijective
      (fun g : End (𝟙_ C) => (End.of (ε.hom ≫ e.functor.map g.asHom ≫ ε.inv) : End (𝟙_ D))) := by
    constructor
    · intro g g' hgg
      apply End.ext
      apply e.functor.map_injective
      have h1 : ε.hom ≫ e.functor.map g.asHom ≫ ε.inv = ε.hom ≫ e.functor.map g'.asHom ≫ ε.inv := congrArg End.asHom hgg
      rwa [cancel_epi, cancel_mono] at h1
    · intro f
      obtain ⟨g, hg⟩ := e.functor.map_surjective (ε.inv ≫ f.asHom ≫ ε.hom)
      refine ⟨End.of g, End.ext ?_⟩
      change ε.hom ≫ e.functor.map g ≫ ε.inv = f.asHom
      rw [hg]
      simp
  have hcomp : (algebraMap k (End (𝟙_ D)) : k → End (𝟙_ D)) =
      (fun g : End (𝟙_ C) => (End.of (ε.hom ≫ e.functor.map g.asHom ≫ ε.inv) : End (𝟙_ D))) ∘
        algebraMap k (End (𝟙_ C)) := by
    funext a
    apply End.ext
    change (algebraMap k (End (𝟙_ D)) a).asHom =
      ε.hom ≫ e.functor.map (algebraMap k (End (𝟙_ C)) a).asHom ≫ ε.inv
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.smul_asHom, End.one_asHom, End.one_asHom,
      Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, ε.hom_inv_id]
  rw [hcomp]
  exact hφ.comp h

/-- A category equivalent to a multitensor category by a linear monoidal functor is a
multitensor category. -/
theorem _root_.CatLib.AdmitsMultitensor.of_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Additive]
    [e.functor.Linear k] [AdmitsMultitensor k C] : AdmitsMultitensor k D :=
  haveI : MonoidalPreadditive C := AdmitsMultitensor.monoidalPreadditive k
  haveI : MonoidalLinear k C := AdmitsMultitensor.monoidalLinear
  haveI : MonoidalPreadditive D := monoidalPreadditive_of_equivalence e
  (AdmitsLocallyFinite.of_equivalence k e).multitensor
    (nonempty_rigidCategory_of_equivalence e (AdmitsMultitensor.hasDuals (k := k)))
    inferInstance (monoidalLinear_of_equivalence k e)

/-- A category equivalent to a tensor category by a linear monoidal functor is a tensor
category. -/
theorem _root_.CatLib.AdmitsTensor.of_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Additive]
    [e.functor.Linear k] [AdmitsTensor k C] : AdmitsTensor k D :=
  (AdmitsMultitensor.of_equivalence k e).tensor
    (bijective_algebraMap_end_unit_of_equivalence k e AdmitsTensor.unit_scalars)

/-- A category equivalent to a multifusion category by a linear monoidal functor is a
multifusion category. -/
theorem _root_.CatLib.AdmitsMultifusion.of_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Additive]
    [e.functor.Linear k] [AdmitsMultifusion k C] : AdmitsMultifusion k D :=
  haveI := AdmitsFiniteAbelian.of_equivalence k e
  haveI := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  (AdmitsMultitensor.of_equivalence k e).multifusion
    (AdmitsFiniteAbelian.finite_simples (k := k)) (HasSimpleBiproducts.of_isEquivalence e.functor)

/-- A category equivalent to a fusion category by a linear monoidal functor is a fusion
category. -/
theorem _root_.CatLib.AdmitsFusion.of_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Additive]
    [e.functor.Linear k] [AdmitsFusion k C] : AdmitsFusion k D :=
  (AdmitsMultifusion.of_equivalence k e).fusion
    (bijective_algebraMap_end_unit_of_equivalence k e AdmitsTensor.unit_scalars)

end Linear

namespace IsTensorEquivalent

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A category tensor equivalent to a fusion category is a fusion category. -/
theorem isFusion (h : IsTensorEquivalent k C D) [AdmitsFusion k C] : AdmitsFusion k D := by
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k C D).1 h
  exact AdmitsFusion.of_equivalence k e

/-- Tensor equivalent categories are fusion categories together. -/
theorem isFusion_iff (h : IsTensorEquivalent k C D) : AdmitsFusion k C ↔ AdmitsFusion k D :=
  ⟨fun _ => h.isFusion, fun _ => h.symm.isFusion⟩

end IsTensorEquivalent

end CatLib.TensorCategory

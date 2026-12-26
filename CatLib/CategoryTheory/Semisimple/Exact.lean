/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Semisimple.Projective

/-! # Exactness for compatible locally finite structures

Choosing the compatible abelian structure keeps the addition on morphisms
fixed. This allows us to apply semisimple exactness directly to a given
additive functor.
-/

@[expose] public section
namespace CatLib.AdmitsLocallyFinite
open CategoryTheory Limits
universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [AdmitsLocallyFinite k C] [HasSimpleBiproducts C]

include k

/-- Every object of a semisimple locally finite category is projective. -/
theorem projective (X : C) : Projective X :=
  let := toAbelian k C
  HasSimpleBiproducts.projective X

/-- An epimorphism in a semisimple locally finite category has a section. -/
theorem isSplitEpi {X Y : C} (f : X ⟶ Y) [Epi f] : IsSplitEpi f :=
  let := toAbelian k C
  HasSimpleBiproducts.isSplitEpi_of_epi f

/-- Every additive functor from a semisimple locally finite source is exact. -/
theorem exact_to_abelian {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  let := toAbelian k C
  HasSimpleBiproducts.exact F

/-- The target may also come with just a compatible locally finite structure. -/
theorem exact_of_semisimple {D : Type*} [Category* D] [Preadditive D] [Linear k D]
    [AdmitsLocallyFinite k D] (F : C ⥤ D) [F.Additive] :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  let := toAbelian k D
  exact_to_abelian k F

end CatLib.AdmitsLocallyFinite

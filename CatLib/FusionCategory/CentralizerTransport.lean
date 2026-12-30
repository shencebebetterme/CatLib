/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:32:36 +08:00
-/
module

public import CatLib.FusionCategory.MugerLattice
public import CatLib.FusionCategory.SubcategoryEquivalence
public import CatLib.FusionCategory.NondegenerateEquivalence

/-! # Transporting Müger centralizers

A braided equivalence induces an order isomorphism on fusion subcategories.
Its inverse-image operation commutes with taking the Müger centralizer.
-/

@[expose] public section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  (E : C ≌ D) [E.functor.Additive] [E.functor.Linear k] [E.functor.Braided]

/-- A linear braided equivalence `E : C ≌ D` preserves centralizers,
`(E⁻¹ S)′ = E⁻¹(S′)`. Essential surjectivity supplies the test objects. -/
theorem centralizer_comapEquivalence (S : ClosedSimpleClasses k D) :
    (comapEquivalence k E S).centralizer = comapEquivalence k E S.centralizer := by
  apply SetLike.ext
  intro i
  change (comapEquivalence k E S).centralizer.mem i ↔ (comapEquivalence k E S.centralizer).mem i
  rw [← simple_rep, ← simple_rep, comapEquivalence_property, centralizer, centralizer,
    centralizerClasses_property, centralizerClasses_property]
  constructor
  · intro hx Y hy
    let e := E.counitIso.app Y
    have mem := (comapEquivalence_property k E S (E.inverse.obj Y)).mpr
      (S.property.prop_of_iso e.symm hy)
    exact ((centralizes_map_iff E.functor _ _).mpr (hx _ mem)).of_mono_right e.inv
  · intro hx X hX
    exact (centralizes_map_iff E.functor _ _).mp
      (hx _ ((comapEquivalence_property k E S X).mp hX))

end CatLib.ClosedSimpleClasses

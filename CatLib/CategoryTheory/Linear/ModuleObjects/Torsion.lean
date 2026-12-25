/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:53:42 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.BaseChangeCriterion

/-! # A rank-four test algebra for torsion
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w


namespace Relations

variable (k : Type*) [CommRing k] [IsDomain k] (r : k) (hr : r ≠ 0)
  {A : Type*} [Ring A] [Algebra k A]

include hr in
/-- The relation r x = 0 is trivial only for x = 0 if r is regular. -/
theorem injective_of_test
    (h : Function.Surjective (fromCenter k (Test (fun _ : Fin 1 => r)) A))
    {x : A} (hx : r • x = 0) : x = 0 := by
  obtain ⟨m, b, y, hb, e⟩ := trivial_of_surjective _ h
    (x := fun _ => x) (by rw [Fin.sum_univ_one, hx])
  have z (j : Fin m) : b 0 j = 0 := (mul_eq_zero.mp (by
    simpa only [Fin.sum_univ_one] using e j : r * b 0 j = 0)).resolve_left hr
  simpa only [z, zero_smul, Finset.sum_const_zero] using hb 0

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D] [HasFiniteBiproducts C] [HasCokernels C]
  (F : C ⥤ D) [F.Additive] [F.Linear k]

include hr in
theorem torsion_obstruction {s : End F} (hs : s ≠ 0) (h : r • s = 0) :
    ¬ Function.Surjective (baseChange k (Test (fun _ : Fin 1 => r)) F) :=
  fun b => hs (injective_of_test k r hr ((surjective_criterion k F _).mp b) h)

end Relations

end CatLib.ModuleObjects

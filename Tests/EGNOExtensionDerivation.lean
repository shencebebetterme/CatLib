/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:08:56 +08:00
-/
import CatLib.CategoryTheory.Abelian.ExtensionDerivation

/-! The lifting step of EGNO 4.4.1 works over every field. -/

open CatLib CategoryTheory Limits

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [LocallyFinite k C] {P U V : C} [Simple U] {p : P ⟶ U} (hp : IsProjectiveCover p)
    (i : U ⟶ V) (q : V ⟶ U) (z : i ≫ q = 0)
    (ex : (ShortComplex.mk i q z).ShortExact) (ns : ¬ IsSplitEpi q)

include k hp ex ns in
example : ∃ (a : End P) (v : P ⟶ V), v ≫ q = p ∧ a.asHom ≫ v = p ≫ i ∧
    (∀ b : P ⟶ U, a.asHom ≫ b = 0) ∧ IsNilpotent a :=
  hp.exists_nilpotent_lift k i q z ex ns

include k hp ex ns in
example : ∃ a : End P, a ≠ 0 ∧ IsNilpotent a := by
  obtain ⟨a, v, _, ha, _, nil⟩ := hp.exists_nilpotent_lift k i q z ex ns
  refine ⟨a, fun e => ?_, nil⟩
  have := hp.epi
  have : Mono i := ex.mono_f
  have van : p ≫ i = 0 := by rw [← ha, e]; simp
  exact Simple.not_isZero U (IsZero.of_mono_eq_zero i ((cancel_epi p).mp (by simp [van])))

#check CatLib.IsProjectiveCover.exists_nilpotent_lift
#print axioms CatLib.epi_of_nonsplit_simple_kernel
#print axioms CatLib.IsProjectiveCover.isNilpotent_of_comp_eq_zero
#print axioms CatLib.IsProjectiveCover.exists_nilpotent_lift

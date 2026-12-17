/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:30:21 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.QSystem

/-! # Dagger modules as orthogonal summands of free modules

For a normalized Q-system, a right module is dagger compatible precisely when
it is the image of an orthogonal projection on a free module. The canonical
presentation of a compatible `M` uses the inclusion `ρ_M† : M → M ⊗ A`.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNormalizedQSystem
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [UnitaryMonoidalCategory C] {A : C} [MonObj A] (h : IsNormalizedQSystem A)

omit [UnitaryMonoidalCategory C] in
/-- A compatible action is a coisometry, `ρ_M ∘ ρ_M† = id_M`. -/
theorem action_coisometry {M : RightModules A} (m : h.daggerModule M) : dagger M.a ≫ M.a = 𝟙 M.A := by
  rw [show dagger M.a = _ from m]
  exact congrArg Monad.Algebra.Hom.f ((rightModuleSeparation _ h.frobenius h.special).freeRetract M).retract

/-- If `i : M → N` and `r : N → M` are module maps with `ri = 1` and `i† = r`,
then a compatible action on `N` restricts to the orthogonal summand `M`. -/
theorem daggerModule_of_retract {M N : RightModules A} (n : h.daggerModule N)
    (p : Retract M N) (adj : dagger p.i.f = p.r.f) : h.daggerModule M := by
  let s := rightModuleSeparation _ h.frobenius h.special
  have split : p.i.f ≫ p.r.f = 𝟙 M.A := congrArg Monad.Algebra.Hom.f p.retract
  have right : dagger p.r.f = p.i.f := by rw [← adj, DaggerCategory.dagger_dagger]
  have eq := congrArg dagger p.r.h
  change dagger (p.r.f ▷ A ≫ M.a) = dagger (N.a ≫ p.r.f) at eq
  rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp,
    UnitaryMonoidalCategory.dagger_whiskerRight, right, show dagger N.a = s.liftMap N from n] at eq
  change dagger M.a = s.liftMap M
  have w : dagger M.a ≫ p.i.f ▷ A = s.liftMap M ≫ p.i.f ▷ A := eq.trans (s.liftMap_naturality M p.i)
  have retract := w =≫ p.r.f ▷ A
  simp only [Category.assoc, ← comp_whiskerRight, split, id_whiskerRight] at retract
  exact (Category.comp_id _).symm.trans (retract.trans (Category.comp_id _))

/-- The dagger modules over a normalized Q-system are exactly the dagger retracts of free
modules: `M ↪ X ⊗ A` with module retraction equal to the adjoint of the inclusion. -/
theorem daggerModule_iff_free_daggerRetract (M : RightModules A) :
    h.daggerModule M ↔ ∃ (X : C) (p : Retract M ((rightModuleMonad A).free.obj X)), dagger p.i.f = p.r.f := by
  constructor
  · intro m
    refine ⟨M.A, (rightModuleSeparation _ h.frobenius h.special).freeRetract M, ?_⟩
    change dagger ((rightModuleSeparation _ h.frobenius h.special).liftMap M) = M.a
    rw [← m, DaggerCategory.dagger_dagger]
  · rintro ⟨X, p, adj⟩
    exact h.daggerModule_of_retract (h.daggerModule_free X) p adj

end CatLib.IsNormalizedQSystem

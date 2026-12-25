/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:18:04 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.GluingProjection
public import CatLib.CategoryTheory.Abelian.Endomorphisms.Cofree
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.FractionRing

/-! # The cofree assertion of Davydov's Proposition 1 over the integers

Use the paper's adjunction definition of a cogenerator. Objects are
arrows `X ⟶ ℚ ⊗[ℤ] Y` of abelian groups. All three functors preserve
colimits. The functor being tested is even exact.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
namespace IntegerArrow
open CommaExact Gluing MonoidalCategory
open scoped ModuleCat

abbrev Base := ModuleCat.{0} ℤ
abbrev P : Base := ModuleCat.of ℤ ℤ
abbrev Q : Base := ModuleCat.of ℤ ℚ
abbrev rationalize : Base ⥤ Base := tensorLeft Q

instance exactRationalize : PreservesFiniteLimits rationalize := by
  have : Module.Flat ℤ Q := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  infer_instance

/-- An arrow `X ⟶ ℚ ⊗[ℤ] Y`. -/
abbrev Arrows := Comma (𝟭 Base) rationalize

abbrev forget : Arrows ⥤ Base := total rationalize
abbrev right : Base ⥤ Arrows := cofree rationalize
abbrev left : Arrows ⥤ Base := Comma.fst (𝟭 Base) rationalize
abbrev E := right.obj P

def adj : forget ⊣ right := adjunction rationalize

theorem separator : IsSeparator P := by
  apply (isSeparator_def P).mpr
  intro X Y f g h
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have e := congrArg (fun t : P ⟶ Y => t (1 : ℤ)) (h (ModuleEilenbergWatts.element x))
  change f (ModuleEilenbergWatts.element (X := X) x (1 : ℤ)) =
    g (ModuleEilenbergWatts.element (X := X) x (1 : ℤ)) at e
  rw [ModuleEilenbergWatts.element_apply, one_smul] at e
  exact e

theorem no_functionals (f : Q ⟶ P) : f = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change f x = (0 : ℤ)
  let n := (f x : ℤ).natAbs + 1
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by unfold n; omega)
  have e : n • (x / (n : ℚ)) = (x : ℚ) := by rw [nsmul_eq_mul, mul_div_cancel₀ _ hn]
  have d : (n : ℤ) ∣ f x := by
    refine ⟨f (x / (n : ℚ)), ?_⟩
    exact (congrArg f e.symm).trans ((map_nsmul f.hom _ _).trans (nsmul_eq_mul _ _))
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)

def upToUnit : rationalize.obj P ≅ Q := ρ_ Q

theorem nonzero : 𝟙 (rationalize.obj P) ≠ 0 := by
  intro h
  have z : 𝟙 Q = 0 := by
    rw [← upToUnit.inv_hom_id, ← id_comp upToUnit.hom, h, zero_comp, comp_zero]
  exact one_ne_zero (α := ℚ) (congrArg (fun g : Q ⟶ Q => g (1 : ℚ)) z)

theorem no_dual (f : rationalize.obj P ⟶ P) : f = 0 := by
  apply (cancel_epi upToUnit.inv).mp
  rw [comp_zero]
  exact no_functionals _

/-- Evaluation fails to be surjective although every unit is monic. -/
theorem counterexample :
    (∀ X, Mono (adj.unit.app X)) ∧ ¬ Function.Surjective (evaluation ℤ left E) :=
  ⟨fun _ => inferInstance,
    evaluation_not_surjective rationalize P ℤ separator nonzero no_dual⟩

/-- The adjoint pair and the functor being evaluated all preserve
copowers. The projection `left` preserves finite limits as well. -/
theorem hypotheses :
    forget.Faithful ∧ (∀ X, Mono (adj.unit.app X)) ∧
      PreservesColimitsOfSize.{0,0} forget ∧ PreservesColimitsOfSize.{0,0} right ∧
      PreservesColimitsOfSize.{0,0} left ∧ PreservesFiniteLimits left ∧
      forget.Linear ℤ ∧ right.Linear ℤ ∧ left.Linear ℤ := by
  let : forget.IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
  have h : PreservesColimitsOfSize.{0,0} left := {}
  exact ⟨inferInstance, fun _ => inferInstance, inferInstance, inferInstance, h,
    inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem injective : Function.Injective (evaluation ℤ left E) := by
  have : PreservesColimitsOfSize.{0,0} left := hypotheses.2.2.2.2.1
  intro s t h
  exact End.ext (injective_ext adj (congrArg (fun a => a.val.asHom) h))

end IntegerArrow
end CatLib.Endomorphisms

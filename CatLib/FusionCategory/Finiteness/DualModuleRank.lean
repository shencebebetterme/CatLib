/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:49:47 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.FixedRankModules
public import CatLib.TensorCategory.Module.Conjugation
public import CatLib.TensorCategory.Module.DoubleDualExact

/-! # Finiteness of dual categories for module categories of bounded rank -/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) [Field k] {C : Type*} [Category* C]

section Congruence
variable [Abelian C] [Linear k C] [MonoidalCategory C]

/-- Conjugating by a module equivalence is a linear monoidal equivalence of dual categories. -/
theorem exists_equivalence_of_moduleEquivalence {M N : Type*} [Category* M] [Category* N]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [LinearModuleCategory C M k] [LinearModuleCategory C N k] (e : ModuleEquivalence C M N) :
    ∃ t : DualModuleCategory C M k ≌ DualModuleCategory C N k,
      t.functor.Linear k ∧ Nonempty t.functor.Monoidal := by
  let : e.toFunctor.Linear k := ModuleFunctor.linearOfAction k e.toModuleFunctor
  let a := ModuleFunctor.congrExact e e k
  exact ⟨reversedEquivalence a, ⟨fun f r => congrArg Quiver.Hom.mop (a.functor.map_smul r f.unmop)⟩,
    ⟨inferInstanceAs (reversedEquivalence a).functor.Monoidal⟩⟩

end Congruence

variable [IsAlgClosed k] [CharZero k] [MultifusionCategory k C] {J : Type*} {M : J → Type v} [∀ j, Category.{u} (M j)]
    [∀ j, Abelian (M j)] [∀ j, Linear k (M j)] [∀ j, MonoidalLeftAction C (M j)]
    [∀ j, LinearModuleCategory C (M j) k] [∀ j, Finite (SimpleClass (M j))]

/-- The duals of a family of finite semisimple module categories of bounded rank
over one multifusion category have finitely many linear tensor equivalence classes. -/
theorem finite_of_bounded_module_rank (ss : ∀ j (X : M j), IsFiniteSemisimple X)
    {r : ℕ} (bound : ∀ j, Nat.card (SimpleClass (M j)) ≤ r) :
    ∃ T : Finset J, ∀ j, ∃ t ∈ T, ∃ e : DualModuleCategory C (M t) k ≌ DualModuleCategory C (M j) k,
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  classical
  let ft (j : J) := Fintype.ofFinite (SimpleClass (M j))
  let rank (j : J) := Fintype.card (SimpleClass (M j))
  have hr : (Set.range rank).Finite := (Set.finite_Iic r).subset (by
    rintro _ ⟨j,rfl⟩
    simpa only [Set.mem_Iic, rank, ← Nat.card_eq_fintype_card] using bound j)
  apply finite_representatives_of_finite_range rank hr
  intro n _
  let K := {j : J // rank j = n}
  let l (j : K) : Fin n ≃ SimpleClass (M j) :=
    (finCongr j.property.symm).trans (Fintype.equivFin _).symm
  obtain ⟨T, hT⟩ := SemisimpleModuleModel.finite_family_of_fixed_rank k C
    (N := fun j : K => M j.val) (fun j => ss j.val) l
  refine ⟨T, fun j => ?_⟩
  obtain ⟨t, ht, ⟨e⟩⟩ := hT j
  exact ⟨t, ht, exists_equivalence_of_moduleEquivalence k e⟩

end CatLib.DualModuleCategory

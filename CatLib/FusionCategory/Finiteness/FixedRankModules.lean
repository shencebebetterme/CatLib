/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:24:40 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ActionMultiplicityBound
public import CatLib.FusionCategory.Finiteness.ModuleCategories

/-! # Finite semisimple module categories of fixed rank

A reciprocal pair of simple objects makes the total action matrix symmetric,
even when the module category is decomposable. The resulting coefficient
bound gives only finitely many numbered tables at each fixed rank.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Module
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [MultifusionCategory k C]
open scoped Classical
local notation "I" => SimpleClass C
local notation "B" => GrothendieckRing.semisimpleBasedRingData k (IsMultifusionCategory.semisimple (C := C) k)

namespace SemisimpleModuleModel
variable [CharZero k] {J : Type*} {N : J → Type v}
  [∀ j, Category.{u} (N j)] [∀ j, Abelian (N j)] [∀ j, Linear k (N j)]
  [∀ j, MonoidalLeftAction C (N j)] [∀ j, LinearModuleCategory C (N j) k]
  (ssN : ∀ j (X : N j), IsFiniteSemisimple X)

include ssN in
/-- The fixed-rank assertion of EGNO 9.1.6(i) for a multifusion source. The
semisimple module categories in the family may be decomposable or zero. -/
theorem finite_family_of_fixed_rank {n : ℕ} (l : ∀ j, Fin n ≃ SimpleClass (N j)) :
    ∃ s : Finset J, ∀ j, ∃ i ∈ s, Nonempty (ModuleEquivalence C (N i) (N j)) := by
  classical
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite I
  let (j : J) : Fintype (SimpleClass (N j)) := Fintype.ofEquiv (Fin n) (l j)
  let b := PositiveModuleBasis.tableBound (B).toPositiveBasis
  let table (j : J) (i : I) (a c : Fin n) : Fin (b+1) :=
    ⟨_,Nat.lt_succ_of_le (moduleActionMultiplicity_le k C (ssN j) i (l j a) (l j c))⟩
  apply finite_representatives_of_finite_range table (Set.toFinite _)
  intro d hd
  let K := {j : J // table j = d}
  apply finite_family_of_table k C (M := fun j : K => N j.val) (fun j => ssN j.val)
    (fun j => Equiv.ulift.{u}.trans (l j.val)) (fun i a c => (d i a.down c.down).val)
  intro j i a c
  exact congrArg Fin.val (congrFun (congrFun (congrFun j.property i) a.down) c.down)

end SemisimpleModuleModel
end CatLib

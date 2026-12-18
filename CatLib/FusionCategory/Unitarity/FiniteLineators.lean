/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:00:36 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Semisimple
public import CatLib.FusionCategory.Finiteness.Functors
public import CatLib.CategoryTheory.Semisimple.LinearTransformations

/-! # Finiteness of module structures on one equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe v
variable {C M N : Type*} [Category.{v} C] [Category.{v} M] [Category.{v} N]
  [FusionCategory ℂ C]
  [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
  [Abelian N] [Linear ℂ N] [FiniteAbelianCategory ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]

variable (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n)
include sM sN

/-- A sequence of lineators on a fixed equivalence repeats up to module
isomorphism, even for decomposable module categories. -/
theorem repetition (F : M ⥤ N) [F.IsEquivalence] [F.Additive] [F.Linear ℂ] (L : ℕ → F.LeftLinear C) :
    ∃ i j : ℕ, i < j ∧ Nonempty (({toFunctor := F, linear := L i} : ModuleFunctor C M N) ≅ {toFunctor := F, linear := L j}) := by
  let := RightExactModuleFunctor.abelian ℂ C M N
  let := RightExactModuleFunctor.finiteAbelian ℂ C M N
  let A := RightExactModuleFunctor C M N ℂ
  let T (i : ℕ) : A := ⟨{toFunctor := F, linear := L i},inferInstanceAs (PreservesFiniteColimits F),inferInstanceAs (F.Linear ℂ)⟩
  let U := (rightExactModuleFunctor C M N ℂ).ι ⋙ ModuleFunctor.forget
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := A)
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := M)
  let d (s : SimpleClass A) := Module.finrank ℂ (U.obj s.rep ⟶ F)
  have bd (s : SimpleClass A) (i : ℕ) : Module.finrank ℂ (s.rep ⟶ T i) ≤ d s := by
    let : (U.obj s.rep).Linear ℂ := s.rep.property.2
    let : (U.obj s.rep).Additive := rightExactFunctor_le_additiveFunctor _ _ _ s.rep.property.1
    let := Semisimple.finiteDimensional_natTrans ℂ (split_of_isAlgClosed M ℂ) sM (U.obj s.rep) F
    exact LinearMap.finrank_le_finrank_of_injective
      (f := U.mapLinearMap ℂ (X := s.rep) (Y := T i)) U.map_injective
  let q (i : ℕ) (s : SimpleClass A) : Fin (d s + 1) := ⟨_,Nat.lt_succ_of_le (bd s i)⟩
  obtain ⟨i,j,lt,e⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := q) (fun _ => Set.mem_univ _)
  have ss := RightExactModuleFunctor.semisimple_of_multifusion (C := C) ℂ sM sN
  let p := (ss (T i)).isoOfHomDimensions ℂ (ss (T j))
    (fun s => congrArg Fin.val (congrFun e s))
  exact ⟨i,j,lt,⟨(rightExactModuleFunctor C M N ℂ).ι.mapIso p⟩⟩

end CatLib.Unitary.Modules

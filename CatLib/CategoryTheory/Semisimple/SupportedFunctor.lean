/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:39:31 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso
public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # Corepresenting a finitely supported functor on a split semisimple category -/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Limits Opposite
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
universe v

/-- A split semisimple category may have infinitely many simple classes. A linear
vector-valued functor of finite support is corepresented by the direct sum of the
supported representatives with their value dimensions as multiplicities (BK 5.3.1). -/
theorem corepresentable_of_finiteSupport (k : Type*) [Field k] {C : Type*}
    [Category.{v} C] [Abelian C] [Linear k C] [LocallyFinite k C]
    (split : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X)
    (F : C ⥤ ModuleCat.{v} k) [F.Additive] [F.Linear k]
    [∀ X, FiniteDimensional k (F.obj X)] (s : Finset (SimpleClass C))
    (support : ∀ j ∉ s, Module.finrank k (F.obj (SimpleClass.rep j)) = 0) :
    ∃ T : C, Nonempty ((linearCoyoneda k C).obj (op T) ≅ F) := by
  let dim (j : SimpleClass C) := Module.finrank k (F.obj j.rep)
  let I := (a : s) × Fin (dim a)
  let V (a : I) := a.1.val.rep
  let T := ⨁ V
  have schur (a b : SimpleClass C) :
      Module.finrank k (a.rep ⟶ b.rep) = if a = b then 1 else 0 := by
    split_ifs with h
    · subst b
      let e := AlgEquiv.ofBijective (Algebra.ofId k (End a.rep)) (split a.rep)
      rw [← (End.linearEquiv (R := k) (X := a.rep)).finrank_eq, ← e.toLinearEquiv.finrank_eq,
        Module.finrank_self]
    · exact finrank_hom_simple_simple_eq_zero_of_not_iso k fun e =>
        h (by simpa using SimpleClass.of_eq_iff.mpr ⟨e⟩)
  have dims (j : SimpleClass C) : Module.finrank k (T ⟶ j.rep) = dim j := by
    rw [(biproductHomLinearEquiv k V j.rep).finrank_eq, Module.finrank_pi_fintype,
      Fintype.sum_sigma]
    by_cases hj : j ∈ s
    · lift j to s using hj
      simp [V, schur]
    · have ne (a : s) : a.val ≠ j := fun e => hj (e ▸ a.property)
      simp [V, schur, ne, dim, support j hj]
  refine ⟨T, ⟨isoOfSimpleComponents k split ss _ F (fun j => ?_)⟩⟩
  exact (LinearEquiv.ofFinrankEq _ _ (dims j)).toModuleIso

/-- Natural transformations of two corepresented linear functors correspond to
morphisms between their corepresenting objects in the reverse direction (BK 5.3.1(iii)). -/
def corepresentedNatEquiv (k : Type*) [Field k] {C : Type*} [Category.{v} C]
    [Preadditive C] [Linear k C] {T U : C} {F G : C ⥤ ModuleCat.{v} k}
    (f : (linearCoyoneda k C).obj (op T) ≅ F) (g : (linearCoyoneda k C).obj (op U) ≅ G) :
    (F ⟶ G) ≃ (U ⟶ T) :=
  (Iso.homCongr f.symm g.symm).trans
    ((Functor.FullyFaithful.ofFullyFaithful (linearCoyoneda k C)).homEquiv.symm.trans
      Quiver.Hom.opEquiv.symm)

end CatLib.Semisimple

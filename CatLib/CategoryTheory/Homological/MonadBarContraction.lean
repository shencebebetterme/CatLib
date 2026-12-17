/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:17:05 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.MonadBar
public import CatLib.CategoryTheory.SeparableMonad

/-! # Contracting the bar cochain complex of a split source algebra

The last bar slot carries the splitting. Its alternating sign is incorporated
in the recursion so that the two copies of the outer action cancel.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonadBar
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] (T : Monad C) [T.toFunctor.Additive]
  (M N : T.Algebra) (s : M.A ⟶ T.obj M.A)

/-- Signed extra codegeneracy, given by the splitting in the final bar slot. -/
def insertSection : (n : ℕ) → (term T M.A n ⟶ term T M.A (n+1))
  | 0 => -s
  | n+1 => -T.map (insertSection n)

theorem tail_insertSection (split : s ≫ M.a = 𝟙 M.A)
    (linear : T.map s ≫ T.μ.app M.A = M.a ≫ s) (n : ℕ) :
    tail T M n ≫ insertSection T M s n + insertSection T M s (n+1) ≫ tail T M (n+1) =
      -(𝟙 (term T M.A (n+1))) := by
  induction n with
  | zero =>
    change (M.a ≫ (-s)) + ((-T.map (-s)) ≫ ((show T.obj (T.obj M.A) ⟶ T.obj M.A from T.μ.app M.A) - T.map M.a)) = -(𝟙 (T.obj M.A))
    rw [T.map_neg,neg_neg,Preadditive.comp_neg,Preadditive.comp_sub,linear,
      ← T.map_comp,split,T.map_id]
    abel
  | succ n ih =>
    let u := insertSection T M s n
    let d := tail T M n
    let d' := tail T M (n+1)
    change ((show T.obj (T.obj (term T M.A n)) ⟶ T.obj (term T M.A n) from T.μ.app _) - T.map d) ≫ (-T.map u) + (-T.map (-T.map u)) ≫ ((show T.obj (T.obj (term T M.A (n+1))) ⟶ T.obj (term T M.A (n+1)) from T.μ.app _) - T.map d') = _
    rw [T.map_neg,neg_neg,Preadditive.comp_neg,Preadditive.sub_comp,Preadditive.comp_sub,
      Monad.mu_naturality C T u]
    have lift := congrArg T.map ih
    change T.map (d ≫ u + (-T.map u) ≫ d') = T.map (-(𝟙 _)) at lift
    simp only [T.map_add,T.map_comp,T.map_neg,T.map_id,Preadditive.neg_comp] at lift
    change _ = -(𝟙 (T.obj (term T M.A (n+1))))
    rw [← lift]
    change -((show T.obj (term T M.A (n+1)) ⟶ T.obj (term T M.A (n+1)) from T.μ.app (term T M.A n) ≫ T.map u) - (T.map d ≫ T.map u)) +
      ((show T.obj (term T M.A (n+1)) ⟶ T.obj (term T M.A (n+1)) from T.μ.app (term T M.A n) ≫ T.map u) - (T.map (T.map u) ≫ T.map d')) =
      (T.map d ≫ T.map u) + (-(T.map (T.map u) ≫ T.map d'))
    abel

/-- The contracting homotopy identity in every positive degree. -/
theorem contractingHomotopy (split : s ≫ M.a = 𝟙 M.A) (linear : T.map s ≫ T.μ.app M.A = M.a ≫ s)
    (n : ℕ) (f : term T M.A (n+1) ⟶ N.A) :
    differential T M N n (insertSection T M s n ≫ f) +
      insertSection T M s (n+1) ≫ differential T M N (n+1) f = f := by
  have e := congrArg (· ≫ f) (tail_insertSection T M s split linear n)
  simp only [Preadditive.add_comp,Preadditive.neg_comp,Category.id_comp,Category.assoc] at e
  rw [differential,differential,T.map_comp,Category.assoc,Preadditive.comp_sub]
  change (T.map (insertSection T M s n) ≫ T.map f ≫ N.a - _) +
    ((-T.map (insertSection T M s n)) ≫ T.map f ≫ N.a - _) = f
  rw [Preadditive.neg_comp]
  calc
    _ = -(tail T M n ≫ insertSection T M s n ≫ f +
        insertSection T M s (n+1) ≫ tail T M (n+1) ≫ f) := by abel
    _ = f := by rw [e,neg_neg]

/-- Every positive-degree cocycle is a coboundary if the source action splits linearly. -/
theorem exists_primitive_of_split (split : s ≫ M.a = 𝟙 M.A) (linear : T.map s ≫ T.μ.app M.A = M.a ≫ s)
    (n : ℕ) (f : term T M.A (n+1) ⟶ N.A) (hf : differential T M N (n+1) f = 0) :
    ∃ g, differential T M N n g = f := by
  refine ⟨insertSection T M s n ≫ f,?_⟩
  simpa only [hf,Limits.comp_zero,add_zero] using contractingHomotopy T M N s split linear n f

/-- A separable monad admits the above contraction for every pair of algebras. -/
theorem exists_primitive_of_separable (sep : MonadSeparation T)
    (n : ℕ) (f : term T M.A (n+1) ⟶ N.A) (hf : differential T M N (n+1) f = 0) :
    ∃ g, differential T M N n g = f :=
  exists_primitive_of_split T M N (sep.liftMap M)
    (congrArg Monad.Algebra.Hom.f (sep.freeRetract M).retract) (sep.lift_linear M) n f hf

end CatLib.MonadBar

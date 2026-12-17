/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:08:48 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Cobar
public import Mathlib.CategoryTheory.Monad.Algebra

/-! # Cochains of the monad bar construction

The source and target are algebras for the same additive monad. The
uncontracted object in degree n is the n-fold iterate of the monad applied
to the source. Its internal faces use the monad multiplication and the
last face the source action. The first coface uses the target action.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonadBar

open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] (T : Monad C) [T.toFunctor.Additive]
  (M N : T.Algebra)

/-- The underlying term after removing the outer free algebra. -/
abbrev term := Cobar.term T.toFunctor

/-- Alternating sum of the internal faces and the final algebra action. -/
def tail : (n : ℕ) → T.obj (term T M.A n) ⟶ term T M.A n
  | 0 => M.a
  | n+1 => (show T.obj (T.obj (term T M.A n)) ⟶ T.obj (term T M.A n) from T.μ.app _) - T.map (tail n)

omit [T.toFunctor.Additive] in
@[simp] theorem tail_zero : tail T M 0 = M.a := rfl
omit [T.toFunctor.Additive] in
theorem tail_succ (n : ℕ) : tail T M (n+1) = (show T.obj (T.obj (term T M.A n)) ⟶ T.obj (term T M.A n) from T.μ.app _) - T.map (tail T M n) := rfl

/-- Associativity and naturality of multiplication cancel the adjacent internal faces. -/
theorem tail_assoc (n : ℕ) :
    T.μ.app (term T M.A n) ≫ tail T M n = T.map (tail T M n) ≫ tail T M n := by
  induction n with
  | zero => exact M.assoc
  | succ n ih =>
    rw [tail_succ]
    simp only [Functor.map_sub, Preadditive.comp_sub, Preadditive.sub_comp]
    rw [← T.assoc (term T M.A n), Monad.mu_naturality C T (tail T M n),
      ← Functor.map_comp, ← Functor.map_comp, ih]
    abel_nf
    rw [sub_zero]

@[reassoc (attr := simp)] theorem tail_sq (n : ℕ) :
    tail T M (n+1) ≫ tail T M n = 0 := by rw [tail_succ, Preadditive.sub_comp, tail_assoc, sub_self]

/-- Hochschild differential on the reduced bar terms, before specializing to bimodules. -/
def differential (n : ℕ) (f : term T M.A n ⟶ N.A) : term T M.A (n+1) ⟶ N.A :=
  T.map f ≫ N.a - tail T M n ≫ f

theorem differential_sq (n : ℕ) (f : term T M.A n ⟶ N.A) :
    differential T M N (n+1) (differential T M N n f) = 0 := by
  change T.map (T.map f ≫ N.a - tail T M n ≫ f) ≫ N.a -
    tail T M (n+1) ≫ (T.map f ≫ N.a - tail T M n ≫ f) = 0
  rw [Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub,
    ← Category.assoc _ (tail T M n) f, tail_sq, zero_comp, sub_zero, tail_succ,
    Preadditive.sub_comp, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← N.assoc, Monad.mu_naturality_assoc C T f]
  abel

variable (k : Type*) [CommRing k] [Linear k C] [T.toFunctor.Linear k]

/-- The bar differential as a linear map. -/
def linearDifferential (n : ℕ) : (term T M.A n ⟶ N.A) →ₗ[k] (term T M.A (n+1) ⟶ N.A) where
  toFun := differential T M N n
  map_add' f g := by simp [differential, Preadditive.add_comp,Preadditive.comp_add]; abel
  map_smul' r f := by simp [differential, Linear.smul_comp,Linear.comp_smul,smul_sub]

/-- The bar cochain complex of two algebras over an additive linear monad. -/
def complex : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of k (term T M.A n ⟶ N.A))
    (fun n => ModuleCat.ofHom (linearDifferential T M N k n)) (fun n => by
      ext f
      exact differential_sq T M N n f)

end CatLib.MonadBar

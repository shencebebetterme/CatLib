/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:08:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantAction
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Module.GradedModule

/-! # The ordinary invariant algebra of the braid coinvariants

The homogeneous maps in `InvariantAction` give a commutative algebra
`R = ⨁ n, Hom(𝟙, Bₙ)` and an `R`-module `⨁ n, Hom(U, Bₙ)` for every `U`.
Both direct sums are ordinary spaces of finitely supported families.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Abelian C] (X : C)

/-- The ordinary invariant algebra `R` of §2. -/
abbrev InvariantAlgebra := DirectSum ℕ (invariants X)

/-- The graded space on which `R` acts by multiplication. -/
abbrev ColumnModule (U : C) := DirectSum ℕ (columns X U)

private theorem graded_eq {U : C} {a b : ℕ} {u : columns X U a} {v : columns X U b}
    (h : a = b) (hv : u ≫ eqToHom (congrArg (obj X) h) = v) :
    GradedMonoid.mk (A := columns X U) a u = GradedMonoid.mk b v := by
  subst b
  simp only [eqToHom_refl, Category.comp_id] at hv
  rw [hv]

variable [RigidCategory C] [MonoidalPreadditive C]

instance : GradedMonoid.GOne (invariants X) where
  one := π X 0

instance : GradedMonoid.GMul (invariants X) where
  mul r s := act X r s

instance instGCommRing : DirectSum.GCommRing (invariants X) where
  mul_zero := act_zero X
  zero_mul := zero_act X
  mul_add := act_add X
  add_mul := add_act X
  natCast n := n • (π X 0 : invariants X 0)
  natCast_zero := zero_smul ..
  natCast_succ n := by
    change (n + 1) • (π X 0 : invariants X 0) = n • π X 0 + π X 0
    rw [add_smul, one_smul]
  intCast n := n • (π X 0 : invariants X 0)
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by
    change (-((n + 1 : ℕ) : ℤ)) • π X 0 = -((n + 1) • π X 0)
    rw [neg_smul, natCast_zsmul]
  one_mul := by
    rintro ⟨j, f⟩
    exact graded_eq X (Nat.zero_add j) (act_unit X f)
  mul_one := by
    rintro ⟨i, r⟩
    apply graded_eq X (Nat.add_zero i)
    rw [eqToHom_refl, Category.comp_id]
    exact act_unit_right X r
  mul_assoc := by
    rintro ⟨a, r⟩ ⟨b, s⟩ ⟨c, f⟩
    exact graded_eq X (Nat.add_assoc a b c) (act_assoc X r s f)
  mul_comm := by
    rintro ⟨a, r⟩ ⟨b, s⟩
    exact graded_eq X (Nat.add_comm a b) (act_comm X r s)

instance instGAlgebra (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C] :
    DirectSum.GAlgebra k (invariants X) where
  toFun :=
    { toFun := fun t => t • (π X 0 : invariants X 0)
      map_zero' := zero_smul ..
      map_add' := fun _ _ => add_smul .. }
  map_one := one_smul ..
  map_mul r s := by
    change GradedMonoid.mk (A := invariants X) 0 ((r * s) • π X 0) =
      GradedMonoid.mk 0 (act X (r • π X 0) (s • π X 0))
    rw [smul_act, act_smul, act_unit_right, mul_smul]
  commutes _ _ := _root_.mul_comm _ _
  smul_def t := by
    rintro ⟨j, f⟩
    symm
    apply graded_eq X (u := act X (t • π X 0) f) (v := t • f) (Nat.zero_add j)
    rw [smul_act, Linear.smul_comp, act_unit]

instance instGmodule (U : C) : DirectSum.Gmodule (invariants X) (columns X U) where
  smul r f := act X r f
  smul_zero := act_zero X
  zero_smul := zero_act X
  smul_add := act_add X
  add_smul := add_act X
  one_smul := by
    rintro ⟨j, f⟩
    exact graded_eq X (Nat.zero_add j) (act_unit X f)
  mul_smul := by
    rintro ⟨a, r⟩ ⟨b, s⟩ ⟨c, f⟩
    exact graded_eq X (Nat.add_assoc a b c) (act_assoc X r s f)

variable {a b : ℕ} {U : C}

theorem of_mul_of (r : invariants X a) (s : invariants X b) :
    DirectSum.of (invariants X) a r * DirectSum.of (invariants X) b s =
      DirectSum.of (invariants X) (a + b) (act X r s) :=
  DirectSum.of_mul_of r s

theorem of_smul_of (r : invariants X a) (f : columns X U b) :
    DirectSum.of (invariants X) a r • DirectSum.of (columns X U) b f =
      DirectSum.of (columns X U) (a + b) (act X r f) :=
  DirectSum.Gmodule.of_smul_of _ _ r f

end CatLib.Frobenius.BraidCoinvariants

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:52:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.AlgebraLocalization
public import CatLib.CategoryTheory.Monoidal.GeneratedOperators
public import CatLib.CategoryTheory.Monoidal.OperatorDetection

/-! # A splitting algebra from surviving symmetric powers

The degree-`n` truncated operators detect the `n`th power of the
contraction. Instead of imposing the equation δ = 1 in a free algebra,
invert δ in their generated algebra, then divide the covector by δ.
The compactness of the unit guarantees a nonzero algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits OperatorFamily EndLocalization
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C]
    (k : Type*) [Field k]

section
variable [Preadditive C] [Linear k C] {R : C} [MonObj R] {W : ℕ → C}
    (u : OperatorFamily W R) (one : u.pre η[R] = unit W) (mul : u.pre μ[R] = u.product u)

include one mul in
/-- The operator of an internal power is the corresponding power of the operator. -/
theorem OperatorFamily.scalar_power (z : 𝟙_ C ⟶ R) (n : ℕ) :
    scalar k W (u.pre (η[R] ≫ (times z ^ n).asHom)) = scalar k W (u.pre z) ^ n := by
  induction n with
  | zero =>
    change scalar k W (u.pre (η[R] ≫ 𝟙 R)) = _
    rw [Category.comp_id, one, scalar_one, pow_zero]
  | succ n ih =>
    rw [pow_succ', pow_succ]
    change scalar k W (u.pre (η[R] ≫ (times z ^ n).asHom ≫ (times z).asHom)) = _
    rw [← Category.assoc, times_apply, ← pre_comp, ← pre_comp, mul,
      ← product_natural, scalar_mul, ih]

end

variable [SymmetricCategory C] [Abelian C] [MonoidalPreadditive C] [MonoidalClosed C]
    [HasProducts.{0} C] [HasCoproducts.{0} C] [HasColimitsOfShape ℕ C]
    [IsFinitelyPresentable.{0} (𝟙_ C)] [Linear k C] [MonoidalLinear k C] [CharZero k]
    (X : C) [HasRightDual X]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The algebra and the two generators of EGNO 9.10.8, with the contraction
relation and nonvanishing proved for a rigid object in the module category. -/
theorem exists_contraction_algebra (hs : ∀ n, symmetrizer k X n ≠ 0) :
    ∃ (B : C) (_ : MonObj B) (_ : IsCommMonObj B)
      (v : X ⟶ B) (w : (Xᘁ : C) ⟶ B),
      ¬ IsZero B ∧ (η_ X (Xᘁ)) ≫ (v ⊗ₘ w) ≫ μ[B] = η[B] := by
  obtain ⟨W,a,b,p,hn⟩ := exists_nonnilpotent_pair_of_dual k X hs
  obtain ⟨R,m,c,u,f,g,hf,hg,one,mul⟩ := p.generated
  let z := (η_ X (Xᘁ)) ≫ (f ⊗ₘ g) ≫ μ[R]
  have hz : u.pre z = (a.product b).pre (η_ X (Xᘁ)) := by
    unfold z
    rw [← pre_comp, ← pre_comp, mul, ← product_natural, hf, hg]
  have nz (n : ℕ) : η[R] ≫ (times z ^ n).asHom ≠ 0 := by
    intro h
    apply hn
    refine ⟨n, ?_⟩
    rw [← hz, ← u.scalar_power k one mul, h, pre_zero, map_zero]
  let L := EndLocalization.obj (times z)
  let j := stage (times z)
  let : MonObj L := algebra z
  let : IsCommMonObj L := commutative z
  refine ⟨L, inferInstance, inferInstance, f ≫ j 0, g ≫ j 1, ?_, ?_⟩
  · intro h
    exact survives (times z) _ nz (h.eq_of_tgt _ _)
  · change _ ≫ ((f ≫ j 0) ⊗ₘ (g ≫ j 1)) ≫ EndLocalization.mul z = η[R] ≫ j 0
    rw [← tensorHom_comp_tensorHom_assoc, stage_mul, ← Category.assoc,
      ← Category.assoc, Category.assoc _ _ μ[R]]
    change z ≫ j 1 = η[R] ≫ j 0
    exact (congrArg (· ≫ j 1) (one_times z).symm).trans (by
      rw [Category.assoc]
      exact congrArg (η[R] ≫ ·) (step (times z) 0))

end CatLib

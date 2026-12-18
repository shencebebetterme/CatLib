/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:21:13 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Transparent
public import CatLib.FusionCategory.Signature.SignedRows

/-! # The total dimension of a pseudounitary braided fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Abelian.hasFiniteBiproducts
universe u v

theorem step {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C]
    (pu : IsPseudoUnitary C)
    (ih : ∀ (D : Type (max u v)) [Category.{v} D] [BraidedFusionCategory ℂ D],
      IsPseudoUnitary D → fusionGlobalFPDim (C := D) ℂ + 1 ≤ fusionGlobalFPDim (C := C) ℂ →
      CommutingOrbit (root (intrinsic D))) : CommutingOrbit (root (intrinsic C)) := by
  let := SimpleClass.fintype ℂ C
  by_cases h : IsMugerNondegenerate C ∨ IsSlightlyDegenerate ℂ C
  · exact orbit_of_small_center pu h
  obtain ⟨nd,ns⟩ := not_or.mp h
  obtain ⟨D,dc,db,pd,m,gt,dim⟩ := reduce_center pu nd ns
  have md : 2 ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have pos : Positive (m : ℂ) := fun τ => ⟨m,by linarith,by rw [map_natCast,Complex.ofReal_natCast]⟩
  have eq : intrinsic C = intrinsic D * m := by
    rw [intrinsic_of_pu pu,intrinsic_of_pu pd,dim,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [eq,(positive D).product pos]
  apply CommutingOrbit.mul
  · apply ih D pd
    rw [dim]
    nlinarith [one_le_fusionGlobalFPDim ℂ D]
  · exact CommutingOrbit.of_square fun σ => by rw [pos.sq,map_natCast]

theorem commuting (C : Type u) [Category.{v} C] [BraidedFusionCategory ℂ C]
    (pu : IsPseudoUnitary C) : CommutingOrbit (root (intrinsic C)) := by
  have bound (n : ℕ) : ∀ (D : Type (max u v)) [Category.{v} D] [BraidedFusionCategory ℂ D],
      IsPseudoUnitary D → fusionGlobalFPDim (C := D) ℂ ≤ n → CommutingOrbit (root (intrinsic D)) := by
    induction n with
    | zero =>
      intro D _ _ _ le
      exact False.elim (by have := one_le_fusionGlobalFPDim ℂ D; simp at le; linarith)
    | succ n ih =>
      intro D _ _ pd le
      apply step pd
      intro E _ _ pe h
      apply ih E pe
      push_cast at le
      linarith
  apply step pu
  intro D _ _ pd _
  obtain ⟨n,hn⟩ := exists_nat_gt (fusionGlobalFPDim (C := D) ℂ)
  exact bound n D pd hn.le

/-- Ng–Rowell–Wang–Zhang, Theorem 2.3. Combined with `root_totallyReal`,
the positive square root of the global dimension is a totally real cyclotomic integer. -/
theorem cyclotomic (C : Type u) [Category.{v} C] [BraidedFusionCategory ℂ C]
    (pu : IsPseudoUnitary C) : IsCyclotomicInteger (root (intrinsic C)) := by
  let := SimpleClass.fintype ℂ C
  exact (commuting C pu).cyclotomic (root_integral pu)

end CatLib.Signature

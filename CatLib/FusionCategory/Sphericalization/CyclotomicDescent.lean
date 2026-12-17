/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:28:28 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.CyclotomicTransfer
public import CatLib.FusionRing.MatrixCoefficientDescent
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # A rank-one criterion for cyclotomic descent (EGNO 9.3.13)

The character field controls the traces. For higher-dimensional simple
modules one still needs to split the corresponding simple algebra.
Here a single rank-one element in a cyclotomic span suffices. The root
used for that span can be different from the one used for the traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCategory
open CategoryTheory Module
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false

variable {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]

omit [IsAlgClosed L] in
private theorem mem_cyclotomic_of_pow {n : ℕ} [NeZero n] {u z : L}
    (prim : IsPrimitiveRoot u n) (h : z ^ n = 1) : z ∈ ℚ⟮u⟯ := by
  obtain ⟨i,_,e⟩ := prim.eq_pow_of_pow_eq_one h
  rw [← e]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ u) i

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category.{0} C] [FusionCategory k C]
  {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
  (ρ : GrothendieckRing C →+* Module.End L V)

/-- If the cyclotomic span of the action contains a rank-one operator,
there is one basis and one cyclotomic field for all action matrices. -/
theorem cyclotomic_basis_of_rank_one
    (irr : ∀ W : Submodule L V, (∀ a : GrothendieckRing C, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : V} {f : V →ₗ[L] L} (hv : v ≠ 0) (hf : f ≠ 0)
    {n : ℕ} {z : L} (hn : 0 < n) (hz : z ^ n = 1)
    (h : f.smulRight v ∈ Submodule.span ℚ⟮z⟯ (Set.range ρ)) :
    ∃ d : ℕ, ∃ u : L, 0 < d ∧ IsPrimitiveRoot u d ∧
      ∃ b : Basis (Fin (finrank L V)) L V,
        ∀ a i j, LinearMap.toMatrix b b (ρ a) i j ∈ ℚ⟮u⟯ := by
  obtain ⟨m,w,hm,hw,tr⟩ := representation_traces_cyclotomic k ρ
  have pos := Nat.mul_pos hn hm
  let : NeZero (n * m) := ⟨pos.ne'⟩
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (n * m)
  have le : ℚ⟮z⟯ ≤ ℚ⟮u⟯ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨rfl⟩
    exact mem_cyclotomic_of_pow hu (by rw [pow_mul, hz, one_pow])
  have sub : Algebra.adjoin ℤ ({w} : Set L) ≤ ℚ⟮u⟯.toSubalgebra.restrictScalars ℤ := by
    apply Algebra.adjoin_le
    rintro _ ⟨rfl⟩
    exact mem_cyclotomic_of_pow hu (by rw [Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow])
  exact ⟨_,u,pos,hu,exists_basis_of_matrix_coefficient ρ irr ℚ⟮u⟯ hv hf
    (matrix_coefficient_mem_of_rank_one ρ ℚ⟮u⟯ (fun x => sub (tr x)) le h)⟩

end CatLib.FusionCategory

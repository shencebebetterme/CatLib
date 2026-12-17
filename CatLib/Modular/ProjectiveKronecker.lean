/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:07:33 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-! # Projecting tensor-product operators onto a projective factor -/

@[expose] public section
noncomputable section
namespace CatLib
open Matrix
open scoped MatrixGroups Kronecker
variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The Kronecker product of invertible matrices is multiplicative on pairs. -/
def kroneckerGL : GL I K × GL J K →* GL (I × J) K where
  toFun x := ⟨x.1.val ⊗ₖ x.2.val, x.1.inv ⊗ₖ x.2.inv, by
    rw [←mul_kronecker_mul, x.1.val_inv,x.2.val_inv,one_kronecker_one], by
    rw [←mul_kronecker_mul, x.1.inv_val,x.2.inv_val,one_kronecker_one]⟩
  map_one' := Units.ext one_kronecker_one
  map_mul' x y := Units.ext (mul_kronecker_mul _ _ _ _)

/-- If a Kronecker product is the identity, its first factor is a scalar matrix. -/
theorem kronecker_projective_kernel [Nonempty I] [Nonempty J] :
    (kroneckerGL (I:=I) (J:=J) (K:=K)).rangeRestrict.ker ≤
      (ProjGenLinGroup.mk.comp (MonoidHom.fst (GL I K) (GL J K))).ker := by
  rintro ⟨a,b⟩ h
  have eq : a.val ⊗ₖ b.val = 1 := congrArg (fun z : kroneckerGL.range => z.val.val) h
  let i₀ : I := Classical.choice inferInstance
  let j₀ : J := Classical.choice inferInstance
  have entry (i j : I) : a.val i j * b.val j₀ j₀ = if i=j then 1 else 0 := by
    simpa only [kronecker_apply,Matrix.one_apply,Prod.mk.injEq,and_true] using
      congrFun (congrFun eq (i,j₀)) (j,j₀)
  have nz : b.val j₀ j₀ ≠ 0 := by
    intro z
    simpa [z] using entry i₀ i₀
  let c := (Units.mk0 (b.val j₀ j₀) nz)⁻¹
  have scalar : a = GeneralLinearGroup.scalar I c := by
    apply Units.ext
    ext i j
    change a.val i j = Matrix.diagonal (fun _ : I => (b.val j₀ j₀)⁻¹) i j
    have e := entry i j
    by_cases h : i=j
    · subst j
      rw [Matrix.diagonal_apply_eq,←one_div]
      exact (eq_div_iff nz).mpr (by simpa using e)
    · simpa [Matrix.diagonal_apply,h,nz] using e
  change ProjGenLinGroup.mk a = 1
  rw [scalar,ProjGenLinGroup.mk_scalar]

/-- An invertible tensor product determines its first factor up to scalar. -/
def projectiveKroneckerFactor [Nonempty I] [Nonempty J] :
    (kroneckerGL (I:=I) (J:=J) (K:=K)).range →* PGL(I,K) :=
  kroneckerGL.rangeRestrict.liftOfSurjective kroneckerGL.rangeRestrict_surjective
    ⟨ProjGenLinGroup.mk.comp (MonoidHom.fst _ _),kronecker_projective_kernel⟩

@[simp] theorem projectiveKroneckerFactor_apply [Nonempty I] [Nonempty J] (a : GL I K) (b : GL J K) :
    projectiveKroneckerFactor (kroneckerGL.rangeRestrict (a,b)) = ProjGenLinGroup.mk a :=
  MonoidHom.liftOfRightInverse_comp_apply ..

end CatLib

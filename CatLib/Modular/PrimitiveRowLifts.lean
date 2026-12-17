/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:50:43 +08:00
-/
module

public import CatLib.Modular.CongruenceDescent

/-! # Positive primitive representatives of finite modular rows -/

@[expose] public section
namespace CatLib.CongruenceProjection
open Matrix ModularGroup
open scoped MatrixGroups
variable {N : ℕ} [NeZero N]

private theorem positive_shear (x y : ℤ) (cop : IsCoprime x y) (nz : y ≠ 0) :
    ∃ z : ℤ, 0 < z ∧ (z : ZMod N) = x ∧ IsCoprime z y := by
  let q := (N : ℤ)*y
  let z := x + q^2*(|x|+1)
  have nonzero : q ≠ 0 := mul_ne_zero (by exact_mod_cast NeZero.ne N) nz
  have lower : 1 ≤ q^2 := Int.add_one_le_iff.mpr (sq_pos_of_ne_zero nonzero)
  have scale := mul_le_mul_of_nonneg_right lower (show 0 ≤ |x|+1 by positivity)
  refine ⟨z,by dsimp [z]; linarith only [neg_abs_le x,scale],?_,?_⟩
  · simp [z,q]
  · obtain ⟨a,b,h⟩ := cop
    exact ⟨a,b-a*(N:ℤ)^2*y*(|x|+1),by dsimp [z,q]; linear_combination h⟩

/-- Every first row in the finite modular group has two strictly positive
coprime integer representatives. The positive representatives are written
as successors to match positive-degree indicator indices. -/
theorem exists_positive_primitive_row (x : SL(2,ZMod N)) :
    ∃ a b : ℕ, IsCoprime ((a+1:ℕ):ℤ) ((b+1:ℕ):ℤ) ∧
      ((a+1:ℕ):ZMod N) = x 0 0 ∧ ((b+1:ℕ):ZMod N) = x 0 1 := by
  obtain ⟨g,rg⟩ := reduction_surjective N x
  let a := g 0 0
  let b := g 0 1
  have det := g.property
  rw [Matrix.det_fin_two] at det
  have prim : IsCoprime a b := ⟨g 1 1,-g 1 0,by dsimp [a,b]; linear_combination det⟩
  have ra : (a:ZMod N) = x 0 0 := congrArg (fun y : SL(2,ZMod N) => y 0 0) rg
  have rb : (b:ZMod N) = x 0 1 := congrArg (fun y : SL(2,ZMod N) => y 0 1) rg
  have useB : ∃ c : ℤ, c ≠ 0 ∧ (c:ZMod N) = x 0 1 ∧ IsCoprime a c := by
    by_cases zero : b = 0
    · have unit : IsUnit a := isCoprime_zero_right.mp (zero ▸ prim)
      refine ⟨(N:ℤ),by exact_mod_cast NeZero.ne N,by simpa [zero] using rb,?_⟩
      obtain ⟨u,hu⟩ := unit
      exact ⟨(↑u⁻¹:ℤ),0,by rw [←hu]; simp⟩
    · exact ⟨b,zero,rb,prim⟩
  obtain ⟨c,nc,rc,ac⟩ := useB
  obtain ⟨u,pu,ru,uc⟩ := positive_shear (N:=N) a c ac nc
  obtain ⟨v,pv,rv,vu⟩ := positive_shear (N:=N) c u uc.symm pu.ne'
  let A := u.toNat-1
  let B := v.toNat-1
  have eu : ((A+1:ℕ):ℤ) = u := by dsimp [A]; omega
  have ev : ((B+1:ℕ):ℤ) = v := by dsimp [B]; omega
  refine ⟨A,B,by rw [eu,ev]; exact vu.symm,?_,?_⟩
  · simpa only [Int.cast_natCast] using (congrArg (fun z : ℤ => (z:ZMod N)) eu).trans (ru.trans ra)
  · simpa only [Int.cast_natCast] using (congrArg (fun z : ℤ => (z:ZMod N)) ev).trans (rv.trans rc)

end CatLib.CongruenceProjection

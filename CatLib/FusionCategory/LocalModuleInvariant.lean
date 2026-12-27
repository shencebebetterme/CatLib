/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:51:20 +08:00
-/
module

public import CatLib.FusionCategory.LocalModuleSMatrix
public import CatLib.Modular.Invariant

/-! # The extension invariant of a connected étale algebra

Contracting the local index of the branching matrix gives a physical
modular invariant of the ambient category. Its vacuum row records the
simple multiplicities of the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Matrix FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k I J : Type*} [Field k] [Fintype I] [Fintype J]

theorem commute_branchGram {S : Matrix I I k} {T : Matrix J J k} {B : Matrix I J k}
    {a : k} (s : Sᵀ = S) (t : Tᵀ = T) (e : S * B = a • (B * T)) :
    Commute S (B * Bᵀ) := by
  have q := congrArg Matrix.transpose e
  rw [transpose_mul,transpose_smul,transpose_mul,s,t] at q
  change S * (B * Bᵀ) = (B * Bᵀ) * S
  rw [← Matrix.mul_assoc,e,Matrix.mul_assoc B Bᵀ,q,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc]

omit [Fintype I] in
/-- A nonnegative integral Gram matrix has a zero row whenever its
corresponding diagonal entry vanishes. -/
theorem branchGram_zero [CharZero k] {B : Matrix I J k} (nat : ∀ i j, ∃ n : ℕ, B i j = n)
    (i : I) (h : (B * Bᵀ) i i = 0) (l : I) : (B * Bᵀ) i l = 0 := by
  choose n hn using nat
  have z : ∑ j, n i j * n i j = 0 := by
    simp only [Matrix.mul_apply,transpose_apply,hn] at h
    exact_mod_cast h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have ne := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => Nat.zero_le (n i t * n i t))).mp z j hj
  simp only [mul_eq_zero,or_self] at ne
  rw [hn,ne,Nat.cast_zero,zero_mul]

namespace LocalModules
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
    [Fintype (SimpleClass C)] [Fintype (SimpleClass (LocalModules A))]
local notation "B" => branchMatrixOver k A

/-- The ambient Gram matrix of the local branching coefficients. -/
def extensionMatrix := B * (B)ᵀ

omit [Fintype (SimpleClass C)] in
include h in
theorem extensionMatrix_unit (i : SimpleClass C) :
    extensionMatrix k A (fusionUnitClass k) i = (Module.finrank k (i.rep ⟶ A) : k) := by
  let := h.1.1
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let u := fusionUnitClass (C:=LocalModules A) k
  rw [extensionMatrix,Matrix.mul_apply,Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · rw [branch_unit_over k A h,ite_eq_left rfl,one_mul,transpose_apply]
    let e := ((forget A).mapIso (fusionUnitClassRepIso k (C:=LocalModules A)))
    exact congrArg (Nat.cast : ℕ → k) (Linear.homCongr k (Iso.refl i.rep) e).finrank_eq
  · intro j _ ne
    rw [branch_unit_over k A h,ite_eq_right (Ne.symm ne),zero_mul]

theorem extensionMatrix_invariant (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A)
    (h : IsConnectedEtaleAlgebraObject k A) : r.IsInvariant k (extensionMatrix k A) := by
  let := h.1.1
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let l := ribbon k A h r ht
  constructor
  · intro i j
    refine ⟨∑ a : SimpleClass (LocalModules A), Module.finrank k (i.rep ⟶ a.rep.obj.A) *
      Module.finrank k (j.rep ⟶ a.rep.obj.A), ?_⟩
    simp [extensionMatrix,Matrix.mul_apply,branchMatrixOver]
  · rw [extensionMatrix_unit k A h,
      (Linear.homCongr k (fusionUnitClassRepIso k) (Iso.refl A)).finrank_eq,h.2,Nat.cast_one]
  · refine commute_branchGram (T:=l.sMatrix k) ?_ ?_ (sMatrix_restriction_over k r A h ht)
    · exact Matrix.ext fun i j => TensorCategory.sMatrix_symm k r.θ j i
    · exact Matrix.ext fun i j => TensorCategory.sMatrix_symm k l.θ j i
  · apply IsModularInvariant.diagonal_iff.mp
    refine commute_branchGram (T:=Matrix.diagonal (twistScalar k l)) (a:=1)
      (by simp) (by simp) ?_
    rw [one_smul]
    exact twist_restriction_matrix k A h r ht

end LocalModules
end CatLib

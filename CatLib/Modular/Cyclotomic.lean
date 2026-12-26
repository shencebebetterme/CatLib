/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The S-matrix, the dimensions and the Gauss sums of modular and pre-modular categories lie in
the maximal cyclotomic subfield.
-/
public import CatLib.TensorCategory.SphericalDimNeZero.Properties
public import CatLib.NumberTheory.Cyclotomic.Maximal
public import CatLib.TensorCategory.Center.FusionPivotal.Properties
public import CatLib.TensorCategory.CongruenceKernel
public import CatLib.TensorCategory.GlobalDimRibbon
public import CatLib.TensorCategory.Center.Fusion.Embedding

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Cyclotomicity of the S-matrix, the dimensions and the Gauss sums -/

open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

universe w v u

open scoped ComplexConjugate

namespace ModularData

open Matrix MatrixGroups ModularGroup CongruenceSubgroup

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]

/-- **The field of definition of the S-matrix, in matrix form.**  Let `ρ` be a homomorphism from
`SL(2, ℤ)` to the projective general linear group sending `S` and `T` to the classes of `A` and
of `B = diagonal θ`, with `θ a ^ N = 1`, and let `s` be a matrix with `A * s` a non-zero scalar
matrix, with `s zero zero = 1`, with symmetric and nowhere zero column `zero`.  Let `F` be a
subfield containing the traces of the endomorphisms of finite-dimensional spaces whose `N`-th
power is the identity.  Suppose that for every index `a` the matrices `ΘL a m l` and `ΘR a l m`
have as entries the traces of the `l`-th and `m`-th powers of endomorphisms whose `m`-th and
`l`-th powers are the ratios `θ c / θ b` and `θ c / θ i`, that `s * ΘL a m l = ΘR a l m * s`, and
that `s * ΘL a 1 0 = diagonal (s i a / s i zero) * s`.  Then every entry of `s` lies in `F`:
the quotient `s b a / s b zero` is the trace of an endomorphism whose `N`-th power is the
identity. -/
theorem mem_of_trace_families
    (ρ : SL(2, ℤ) →* ProjGenLinGroup ι k) {A B : GL ι k}
    (hS : ρ S = ProjGenLinGroup.mk A) (hT : ρ T = ProjGenLinGroup.mk B)
    {s : Matrix ι ι k} {θ : ι → k} {c : k} {zero : ι} {N : ℕ} (hN : 0 < N)
    (hAs : (A : Matrix ι ι k) * s = c • (1 : Matrix ι ι k)) (hc : c ≠ 0)
    (hB : (B : Matrix ι ι k) = Matrix.diagonal θ) (hθ : ∀ a, θ a ^ N = 1)
    (hs00 : s zero zero = 1) (hsymm : ∀ a, s a zero = s zero a) (hs0 : ∀ a, s a zero ≠ 0)
    (F : Subfield k)
    (hInt : ∀ (V : Type w) [AddCommGroup V] [Module k V] [Module.Finite k V]
      (E : Module.End k V), E ^ N = 1 → LinearMap.trace k V E ∈ F)
    (ΘL ΘR : ι → ℕ → ℕ → Matrix ι ι k)
    (hL : ∀ a m x b, 1 ≤ m → ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ m = (θ x / θ b) • (1 : Module.End k V) ∧
        ∀ l, ΘL a m l x b = LinearMap.trace k V (E ^ l))
    (hR : ∀ a l i x, 1 ≤ l → ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ l = (θ x / θ i) • (1 : Module.End k V) ∧
        ∀ m, ΘR a l m i x = LinearMap.trace k V (E ^ m))
    (hF : ∀ a m l, 1 ≤ m → 1 ≤ l → s * ΘL a m l = ΘR a l m * s)
    (hV : ∀ a, s * ΘL a 1 0 = Matrix.diagonal (fun i => s i a / s i zero) * s)
    (b a : ι) : s b a ∈ F := by
  classical
  let _ : MulAction SL(2, ℤ) (Matrix ι ι k) := conjAction ρ
  have hAinv : ((A⁻¹ : GL ι k) : Matrix ι ι k) = c⁻¹ • s :=
    coe_inv_eq_smul_of_mul_eq_smul hAs hc
  have hsA : s * (A : Matrix ι ι k) = c • (1 : Matrix ι ι k) :=
    mul_eq_smul_of_mul_eq_smul hAs hc
  have hθ0 : ∀ a, θ a ≠ 0 := by
    intro a h
    have h2 := hθ a
    rw [h, zero_pow hN.ne'] at h2
    exact zero_ne_one h2
  have hBinv : ((B⁻¹ : GL ι k) : Matrix ι ι k) = Matrix.diagonal fun a => (θ a)⁻¹ := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hB, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hθ0 a)
  -- the action of the generators
  have actSinv : ∀ M : Matrix ι ι k,
      (S⁻¹ : SL(2, ℤ)) • M = c⁻¹ • (s * M * (A : Matrix ι ι k)) := by
    intro M
    rw [conjAction_smul, map_inv, hS, ← map_inv, projConj_mk, inv_inv, hAinv, Matrix.smul_mul,
      Matrix.smul_mul]
  have actT : ∀ (M : Matrix ι ι k) (i j : ι),
      ((T : SL(2, ℤ)) • M) i j = θ i * M i j * (θ j)⁻¹ := by
    intro M i j
    rw [conjAction_smul, hT, projConj_mk, hBinv, hB, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have actTinv : ∀ (M : Matrix ι ι k) (i j : ι),
      ((T⁻¹ : SL(2, ℤ)) • M) i j = (θ i)⁻¹ * M i j * θ j := by
    intro M i j
    rw [conjAction_smul, map_inv, hT, ← map_inv, projConj_mk, inv_inv, hBinv, hB,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  -- `T ^ N` acts trivially
  have hTN : ∀ x : Matrix ι ι k, (T : SL(2, ℤ)) ^ N • x = x := by
    intro x
    have h1 : B ^ N = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hB, Matrix.diagonal_pow, Units.val_one, ← Matrix.diagonal_one]
      congr 1
      funext a
      exact hθ a
    rw [conjAction_smul, map_pow, hT, ← map_pow, h1, map_one, map_one, Equiv.Perm.one_apply]
  -- the diagonal form of the fusion matrices
  obtain ⟨D, hD⟩ : ∃ D : ι → Matrix ι ι k,
      ∀ a, D a = Matrix.diagonal (fun i => s i a / s i zero) := ⟨_, fun _ => rfl⟩
  have hSinvn : ∀ a, (S⁻¹ : SL(2, ℤ)) • ΘL a 1 0 = D a := by
    intro a
    rw [actSinv, hV a, Matrix.mul_assoc, hsA, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hc, one_smul, hD]
  have hTD : ∀ (a : ι) (e : ℤ), (T : SL(2, ℤ)) ^ e • D a = D a := by
    intro a e
    have h1 : (T : SL(2, ℤ)) ∈ MulAction.stabilizer SL(2, ℤ) (D a) := by
      rw [MulAction.mem_stabilizer_iff]
      ext i j
      rw [actT]
      rcases eq_or_ne i j with rfl | hij
      · rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (hθ0 i), one_mul]
      · rw [hD, Matrix.diagonal_apply_ne _ hij, mul_zero, zero_mul]
    exact MulAction.mem_stabilizer_iff.1 (Subgroup.zpow_mem _ h1 e)
  -- the hypotheses of the abstract congruence lemma, for every index
  have hLT : ∀ a m l, 1 ≤ m → ΘL a m (l + m) = (T : SL(2, ℤ)) • ΘL a m l := by
    intro a m l hm
    ext x b
    obtain ⟨V, _, _, _, E, hE, htr⟩ := hL a m x b hm
    rw [actT, htr, htr, pow_add, hE, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
    field_simp
  have hRT : ∀ a l m, 1 ≤ l → ΘR a l (m + l) = (T⁻¹ : SL(2, ℤ)) • ΘR a l m := by
    intro a l m hl
    ext i x
    obtain ⟨V, _, _, _, E, hE, htr⟩ := hR a l i x hl
    rw [actTinv, htr, htr, pow_add, hE, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
    field_simp
  have hSS : ∀ a m l, 1 ≤ m → 1 ≤ l → ΘR a l m = (S⁻¹ : SL(2, ℤ)) • ΘL a m l := by
    intro a m l hm hl
    rw [actSinv, hF a m l hm hl, Matrix.mul_assoc, hsA, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hU : ∀ (a : ι) (e : ℤ), (S * T ^ e * S⁻¹ : SL(2, ℤ)) • ΘL a 1 0 = ΘL a 1 0 := by
    intro a e
    rw [mul_smul, mul_smul, hSinvn, hTD, ← hSinvn, smul_inv_smul]
  -- Euclid: the diagonal form is a matrix of traces
  have hEuclid : ∀ a, ΘL a N 1 = D a := by
    intro a
    have h1 := thetaL_eq_smul (ΘL := ΘL a) (ΘR := ΘR a) (n := ΘL a 1 0) rfl (hLT a) (hRT a)
      (fun m l => hSS a m l) (hU a) (m := N) (l := 1) hN
      (g := S * T ^ (-(N : ℤ)) * S⁻¹ * (S⁻¹ * 1))
      (by rw [lower_mul_apply_zero_one, S_inv_mul_apply_zero_one]; simp)
      (by rw [lower_mul_apply_one_one, S_inv_mul_apply_zero_one, S_inv_mul_apply_one_one]; simp)
    have h2 : (T : SL(2, ℤ)) ^ (-(N : ℤ)) • (S⁻¹ : SL(2, ℤ)) • D a = (S⁻¹ : SL(2, ℤ)) • D a := by
      have := T_zpow_mul_smul_of_pow_smul hTN (-1) ((S⁻¹ : SL(2, ℤ)) • D a)
      rwa [mul_neg_one] at this
    rw [h1, mul_one, mul_smul, mul_smul, mul_smul, hSinvn, h2, smul_inv_smul]
  -- the entries of `s` lie in `F`
  have hratio : ∀ a b, s b a / s b zero ∈ F := by
    intro a b
    obtain ⟨V, _, _, _, E, hE, htr⟩ := hL a N b b hN
    have h1 := htr 1
    rw [hEuclid a, hD, Matrix.diagonal_apply_eq, pow_one] at h1
    rw [h1]
    apply hInt V E
    rw [hE, div_self (hθ0 b), one_smul]
  have h1 : ∀ a, s zero a ∈ F := by
    intro a
    have := hratio a zero
    rwa [hs00, div_one] at this
  have h2 : s b a = s b a / s b zero * s b zero := by
    field_simp [hs0 b]
  rw [h2]
  exact F.mul_mem (hratio a b) (by rw [hsymm b]; exact h1 b)

end ModularData

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Matrix MatrixGroups

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

section Fintype

variable [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- **The S-matrix of a modular category is cyclotomic, from two families of traces.**  Let `N`
be the order of the diagonal matrix of the twists of a modular category over an algebraically
closed field of characteristic zero.  Under the hypotheses of
`CatLib.TensorCategory.IsModular.Gamma_le_ker_modularRep_of_trace_families` on two families of matrices of
traces, every entry of the S-matrix lies in the subfield generated by the `N`-th roots of
unity. -/
theorem IsModular.sMatrix_mem_adjoin_of_trace_families {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ)
    (ΘL ΘR : SimpleClass C → ℕ → ℕ → Matrix (SimpleClass C) (SimpleClass C) k)
    (hL : ∀ a m x b, 1 ≤ m → ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ m = (twistScalar k θ x.rep / twistScalar k θ b.rep) • (1 : Module.End k V) ∧
        ∀ l, ΘL a m l x b = LinearMap.trace k V (E ^ l))
    (hR : ∀ a l i x, 1 ≤ l → ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ l = (twistScalar k θ x.rep / twistScalar k θ i.rep) • (1 : Module.End k V) ∧
        ∀ m, ΘR a l m i x = LinearMap.trace k V (E ^ m))
    (hF : ∀ a m l, 1 ≤ m → 1 ≤ l → sMatrix k θ * ΘL a m l = ΘR a l m * sMatrix k θ)
    (h0 : ∀ a x b, ΘL a 1 0 x b = (fusionMultiplicity k a.rep b.rep x.rep : k))
    (a b : SimpleClass C) :
    sMatrix k θ a b ∈ IntermediateField.adjoin ℚ {x : k | x ^
      orderOf (Matrix.diagonal fun a : SimpleClass C => twistScalar k θ a.rep) = 1} := by
  have := h.1.1
  have hr := h.1.2
  obtain ⟨A, B, hA, hB, hS, hT⟩ := h.exists_modularRep k
  have hNpos := (h.isOfFinOrder_diagonal_twistScalar k).orderOf_pos
  set N := orderOf (Matrix.diagonal fun a : SimpleClass C => twistScalar k θ a.rep) with hNdef
  have : NeZero N := ⟨hNpos.ne'⟩
  have : NeZero (N : k) := ⟨Nat.cast_ne_zero.mpr hNpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k N
  have hd : ∀ x : SimpleClass C, ribbonScalarDim k θ x.rep ≠ 0 :=
    fun x => ribbonScalarDim_ne_zero k θ x.rep
  -- the matrix of `S` is inverse to the S-matrix, up to the global dimension
  have hsA := ModularData.S_mul_dualS (N := fun x y z : SimpleClass C =>
      fusionMultiplicity k x.rep y.rep z.rep) (dual := SimpleClass.dual k)
    (one := SimpleClass.unit C k) (S := sMatrix k θ)
    (d := fun x => ribbonScalarDim k θ x.rep)
    (h.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.rep y.rep z.rep)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) hd (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
  have hc := ModularData.sum_dim_sq_ne_zero (N := fun x y z : SimpleClass C =>
      fusionMultiplicity k x.rep y.rep z.rep) (dual := SimpleClass.dual k)
    (one := SimpleClass.unit C k) (S := sMatrix k θ)
    (d := fun x => ribbonScalarDim k θ x.rep)
    (h.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.rep y.rep z.rep)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) hd (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
  have hEq : (Matrix.of fun a b : SimpleClass C => sMatrix k θ (SimpleClass.dual k a) b) =
      (A : Matrix (SimpleClass C) (SimpleClass C) k) := by
    ext a b
    rw [Matrix.of_apply, hA]
    exact (endScalar_sPairing_rightDual_out k θ a b).symm
  rw [hEq] at hsA
  have hAs : (A : Matrix (SimpleClass C) (SimpleClass C) k) * sMatrix k θ =
      (∑ x : SimpleClass C, ribbonScalarDim k θ x.rep ^ 2) •
        (1 : Matrix (SimpleClass C) (SimpleClass C) k) := by
    have h1 : ((∑ x : SimpleClass C, ribbonScalarDim k θ x.rep ^ 2)⁻¹ • sMatrix k θ) *
        (A : Matrix (SimpleClass C) (SimpleClass C) k) = 1 := by
      rw [Matrix.smul_mul, hsA, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have h2 := mul_eq_one_comm.mp h1
    rw [Matrix.mul_smul] at h2
    rw [← one_smul k ((A : Matrix (SimpleClass C) (SimpleClass C) k) * sMatrix k θ),
      ← mul_inv_cancel₀ hc, ← smul_smul, h2]
  have hone : ∀ x : SimpleClass C,
      sMatrix k θ x (SimpleClass.unit C k) = ribbonScalarDim k θ x.rep :=
    sMatrix_unit_right k θ
  refine ModularData.mem_of_trace_families (modularRep k θ) hS hT
    (s := sMatrix k θ) (θ := fun a => twistScalar k θ a.rep) (zero := SimpleClass.unit C k)
    hNpos hAs hc hB (fun a => twistScalar_pow_orderOf_diagonal k θ a) ?_ ?_ ?_
    (IntermediateField.adjoin ℚ {x : k | x ^ N = 1}).toSubfield ?_
    ΘL ΘR hL hR hF ?_ a b
  · rw [hone, ribbonScalarDim_unit_out k θ hr.1]
  · intro a
    rw [sMatrix_symm]
  · intro a
    rw [hone]
    exact hd a
  · intro V _ _ _ E hE
    have h := Module.End.trace_pow_mem_adjoin_of_pow_eq_one hNpos hζ hE 1
    rwa [pow_one] at h
  · intro a
    have h1 := ModularData.S_mul_fusionMatrix (N := fun x y z : SimpleClass C =>
      fusionMultiplicity k x.rep y.rep z.rep) (S := sMatrix k θ)
      (d := fun x => ribbonScalarDim k θ x.rep) (sMatrix_mul_sMatrix k θ hr.1) hd a
    have h2 : ΘL a 1 0 = Matrix.of fun w z : SimpleClass C =>
        (fusionMultiplicity k a.rep z.rep w.rep : k) := by
      ext x b
      rw [h0, Matrix.of_apply]
    rw [h2, h1]
    congr 2
    funext i
    rw [hone]

/-- **The S-matrix of a modular category is cyclotomic** (Ng and Schauenburg).  In a modular
category over an algebraically closed field of characteristic zero, every entry of the S-matrix
lies in the subfield generated by the `N`-th roots of unity, `N` being the order of the diagonal
matrix of the twists of the simple objects. -/
theorem IsModular.sMatrix_mem_adjoin {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (a b : SimpleClass C) :
    sMatrix k θ a b ∈ IntermediateField.adjoin ℚ {x : k | x ^
      orderOf (Matrix.diagonal fun a : SimpleClass C => twistScalar k θ a.rep) = 1} := by
  obtain ⟨ΘL, ΘR, h1, h2, h3, h4⟩ := h.exists_trace_families k
  exact h.sMatrix_mem_adjoin_of_trace_families k ΘL ΘR h1 h2 h3 h4 a b

end Fintype

/-- In a modular category over an algebraically closed field of characteristic zero, every
entry of the S-matrix lies in the maximal cyclotomic subfield. -/
theorem IsModular.sMatrix_mem_maxCyclotomic {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (a b : SimpleClass C) : sMatrix k θ a b ∈ maxCyclotomic k := by
  classical
  obtain ⟨hfin, -⟩ := h.2
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  exact maxCyclotomic.mem_of_mem_adjoin_pow_eq_one
    (h.isOfFinOrder_diagonal_twistScalar k).orderOf_pos.ne' (h.sMatrix_mem_adjoin k a b)

/-- In a modular category over an algebraically closed field of characteristic zero, the
dimension of every simple object lies in the maximal cyclotomic subfield. -/
theorem IsModular.ribbonScalarDim_mem_maxCyclotomic {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (a : SimpleClass C) : ribbonScalarDim k θ a.rep ∈ maxCyclotomic k := by
  have := h.1.1
  rw [← sMatrix_unit_right k θ a]
  exact h.sMatrix_mem_maxCyclotomic k a (SimpleClass.unit C k)

section Spherical

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [PivotalStructure C] [TraceSpherical C]

/-- **The dimensions of a braided spherical fusion category are cyclotomic.**  Over an
algebraically closed field of characteristic zero, the dimension of a simple object of a braided
spherical fusion category lies in the maximal cyclotomic subfield: the object, with the
half-braiding given by the braiding, is a simple object of the Drinfeld centre, a modular
category, of the same dimension. -/
theorem scalarDim_mem_maxCyclotomic (hC : AdmitsFusion k C) (X : C) [Simple X] :
    ChosenPivotal.scalarRightDim k X ∈ maxCyclotomic k := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hdim : ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0 :=
    ChosenPivotal.categoryDim_out_ne_zero k
  have hZ : AdmitsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion k hC hdim
  have hmod : IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist k hC hdim
  -- the object `X` with the half-braiding of the braiding is simple in the centre
  have hend : Function.Bijective (algebraMap k (End ((DrinfeldCenter.ofBraided C).obj X))) := by
    have hX := AdmitsLocallyFinite.bijective_algebraMap_end k X
    have hmap : ∀ c : k, (DrinfeldCenter.forget C).map
        (algebraMap k (End ((DrinfeldCenter.ofBraided C).obj X)) c).asHom =
          (algebraMap k (End X) c).asHom := by
      intro c
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact DrinfeldCenter.forget_map_smul k c (𝟙 ((DrinfeldCenter.ofBraided C).obj X))
    constructor
    · intro a b hab
      apply hX.1
      exact End.ext ((hmap a).symm.trans ((congrArg (DrinfeldCenter.forget C).map
        (congrArg End.asHom hab)).trans (hmap b)))
    · intro f
      obtain ⟨c, hc⟩ := hX.2 (End.of ((DrinfeldCenter.forget C).map f.asHom))
      exact ⟨c, End.ext (DrinfeldCenter.hom_ext ((hmap c).trans (congrArg End.asHom hc)))⟩
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := (DrinfeldCenter C))
  have hsimple : Simple ((DrinfeldCenter.ofBraided C).obj X) :=
    simple_of_finrank_end_eq_one k _ ((CategoryTheory.bijective_algebraMap_end_iff_finrank _).mp hend)
  obtain ⟨e⟩ := SimpleClass.rep_iso ((DrinfeldCenter.ofBraided C).obj X)
  have key := hmod.ribbonScalarDim_mem_maxCyclotomic k
    (SimpleClass.of ((DrinfeldCenter.ofBraided C).obj X))
  rw [ribbonScalarDim_pivotalTwist, ChosenPivotal.scalarRightDim_eq_of_iso k e,
    DrinfeldCenter.scalarDim_eq_forget] at key
  exact key

end Spherical

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A twist is the twist of the pivotal structure that it determines. -/
theorem IsTwist.pivotalTwist_twistPivotal (h : IsTwist θ) :
    @pivotalTwist C _ _ _ _ (twistPivotal θ h).iso.app
      (fun f => (twistPivotal θ h).iso.hom.naturality f) = θ := by
  ext X
  have h₁ : (twistPivotal θ h).iso.hom.app X =
      θ.hom.app X ≫ drinfeldMorphism X := rfl
  simp [pivotalTwist, h₁]

/-- The pivotal structure of a ribbon structure is spherical. -/
theorem IsRibbon.isSpherical_twistPivotal (h : IsRibbon θ) :
    @TraceSpherical C _ _ _ (twistPivotal θ h.1) := by
  let _ : PivotalStructure C := twistPivotal θ h.1
  refine ⟨fun {X} f => ?_⟩
  change ChosenPivotal.leftTrace f = ChosenPivotal.rightTrace f
  symm
  rw [← leftTrace_twistedPairing_pivotalTwist, ← rightTrace_twistedPairing_pivotalTwist,
    show pivotalTwist C ChosenPivotal.pivotalIso ChosenPivotal.pivotalIso_naturality = θ from
      h.1.pivotalTwist_twistPivotal]
  exact h.leftTrace_eq_rightTrace X Xᘁ f

end Twist

section Premodular

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **The dimensions of a pre-modular category are cyclotomic.**  In a pre-modular category
over an algebraically closed field of characteristic zero, the dimension of every simple object
lies in the maximal cyclotomic subfield. -/
theorem IsPremodular.ribbonScalarDim_mem_maxCyclotomic {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (X : C) [Simple X] : ribbonScalarDim k θ X ∈ maxCyclotomic k := by
  let _ : PivotalStructure C := twistPivotal θ h.2.1
  have hsph : TraceSpherical C := h.2.isSpherical_twistPivotal
  have key := scalarDim_mem_maxCyclotomic k h.1 X
  rwa [← ribbonScalarDim_pivotalTwist, h.2.1.pivotalTwist_twistPivotal] at key

end Premodular

section GaussSum

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **The Gauss sums of a pre-modular category are cyclotomic.**  In a pre-modular category over
an algebraically closed field of characteristic zero the twists of the simple objects are roots
of unity and their dimensions lie in the maximal cyclotomic subfield, so both Gauss sums lie in
it. -/
theorem IsPremodular.gaussSum_mem_maxCyclotomic {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (ε : ℤˣ) : gaussSum k θ ε ∈ maxCyclotomic k := by
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [h.gaussSum_eq_sum k]
  refine Subfield.sum_mem _ fun a _ => Subfield.mul_mem _ ?_ ?_
  · exact Subfield.zpow_mem _ (maxCyclotomic.mem_of_isOfFinOrder (h.isOfFinOrder_twistScalar k a))
      _
  · exact Subfield.pow_mem _ (h.ribbonScalarDim_mem_maxCyclotomic k a.rep) 2

/-- In a pre-modular category over an algebraically closed field of characteristic zero, the
complex conjugation of the maximal cyclotomic subfield fixes the dimensions of the simple
objects: under a ring homomorphism to `ℂ` the dimensions form a character of the fusion rules,
whose value at a dual class is the complex conjugate. -/
theorem IsPremodular.cyclotomicConj_ribbonScalarDim {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (a : SimpleClass C) {z : maxCyclotomic k} (hz : (z : k) = ribbonScalarDim k θ a.rep) :
    cyclotomicConj k z = z := by
  have := h.1
  have hr := h.2
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨ι⟩ := maxCyclotomic.nonempty_ringHom_complex (k := k)
  let d : SimpleClass C → maxCyclotomic k := fun x =>
    ⟨ribbonScalarDim k θ x.rep, h.ribbonScalarDim_mem_maxCyclotomic k x.rep⟩
  have hza : z = d a := Subtype.ext hz
  have hmul : ∀ x y, ι (d x) * ι (d y) =
      ∑ w, (fusionMultiplicity k x.rep y.rep w.rep : ℂ) * ι (d w) := by
    intro x y
    have h1 := ModularData.dim_mul_dim_eq_sum (N := fun x y z : SimpleClass C =>
      fusionMultiplicity k x.rep y.rep z.rep) (one := SimpleClass.unit C k) (S := sMatrix k θ)
      (d := fun x => ribbonScalarDim k θ x.rep) (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ)
      (sMatrix_unit_right k θ) (ribbonScalarDim_unit_out k θ hr.1) x y
    have h2 : d x * d y = ∑ w, (fusionMultiplicity k x.rep y.rep w.rep : maxCyclotomic k) * d w := by
      apply Subtype.ext
      push_cast
      exact h1
    rw [← map_mul, h2, map_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [map_mul, map_natCast]
  have h0 : (fun x => ι (d x)) ≠ 0 := by
    intro h0
    have h1 : ι (d (SimpleClass.unit C k)) = 0 := congrFun h0 _
    have h2 : d (SimpleClass.unit C k) = 1 := Subtype.ext (ribbonScalarDim_unit_out k θ hr.1)
    rw [h2, map_one] at h1
    exact one_ne_zero h1
  have hconj := ModularData.conj_apply_eq_apply_dual (N := fun x y z : SimpleClass C =>
      fusionMultiplicity k x.rep y.rep z.rep) (dual := SimpleClass.dual k)
    (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.rep y.rep z.rep) hmul h0 a
  have hdual : d (SimpleClass.dual k a) = d a := Subtype.ext (hr.ribbonScalarDim_dual_out k a)
  rw [hza]
  exact cyclotomicConj.apply_eq_self_of_conj_eq ι (by rw [hconj, hdual])

/-- **The Gauss sums of a pre-modular category are complex conjugate.**  In a pre-modular
category over an algebraically closed field of characteristic zero, the complex conjugation of
the maximal cyclotomic subfield exchanges the two Gauss sums: it inverts the twists, which are
roots of unity, and fixes the dimensions. -/
theorem IsPremodular.cyclotomicConj_gaussSum {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) (ε : ℤˣ)
    {z : maxCyclotomic k} (hz : (z : k) = gaussSum k θ ε) :
    (cyclotomicConj k z : k) = gaussSum k θ (-ε) := by
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let d : SimpleClass C → maxCyclotomic k := fun x =>
    ⟨ribbonScalarDim k θ x.rep, h.ribbonScalarDim_mem_maxCyclotomic k x.rep⟩
  let t : SimpleClass C → maxCyclotomic k := fun x =>
    ⟨twistScalar k θ x.rep, maxCyclotomic.mem_of_isOfFinOrder (h.isOfFinOrder_twistScalar k x)⟩
  have hzsum : z = ∑ a, t a ^ (ε : ℤ) * d a ^ 2 := by
    apply Subtype.ext
    rw [hz, h.gaussSum_eq_sum k]
    push_cast
    rfl
  have ht : ∀ a, cyclotomicConj k (t a) = (t a)⁻¹ := by
    intro a
    obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (h.isOfFinOrder_twistScalar k a)
    exact cyclotomicConj.apply_eq_inv hn.ne' (Subtype.ext hx)
  have hd : ∀ a, cyclotomicConj k (d a) = d a := fun a =>
    h.cyclotomicConj_ribbonScalarDim k a rfl
  rw [hzsum, map_sum, h.gaussSum_eq_sum k]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, map_zpow₀, map_pow, ht, hd, _root_.zpow_neg, ← _root_.inv_zpow]
  rfl

end GaussSum

end CatLib.TensorCategory

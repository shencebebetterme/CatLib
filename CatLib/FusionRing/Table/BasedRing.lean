/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionRing.Table.Subrings
public import CatLib.FusionRing.PositiveBasis
public import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Tactic

/-! # The integral based fusion ring of a multiplication table

We act on the free integral module of labels by left multiplication. The unit
column records the original element. The regular matrices of the labels
therefore form a basis of their span, and duality acts by matrix transposition.
-/

@[expose] public section

noncomputable section

namespace CatLib.FusionTable

open CatLib
open scoped Classical
variable {n : ℕ} {t : CatLib.FusionTable n} {u : Fin n} {d : Fin n → Fin n}

/-- Left multiplication by one label, with the input in columns and the output in rows. -/
def regular (t : CatLib.FusionTable n) (a : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  fun k j => (t a j k : ℤ)

namespace Laws

variable (h : t.Laws u d)
include h

theorem regular_unit : t.regular u = 1 := by
  ext k j
  simp [regular, h.leftUnit, Matrix.one_apply, eq_comm]

theorem regular_mul (i j : Fin n) :
    t.regular i * t.regular j = ∑ a, (t i j a : ℤ) • t.regular a := by
  ext k l
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  simp only [Matrix.mul_apply, zsmul_eq_mul, Int.cast_id, regular]
  exact_mod_cast (Finset.sum_congr rfl (fun a _ => Nat.mul_comm (t i a k) (t j l a))).trans
    (h.assoc i j l k).symm

theorem regular_dual (i : Fin n) : t.regular (d i) = (t.regular i).transpose := by
  ext k j
  change (t (d i) j k : ℤ) = (t i k j : ℤ)
  exact_mod_cast (h.reciprocity i k j).symm

theorem regular_independent : LinearIndependent ℤ t.regular := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i u) ha
  simp only [Matrix.sum_apply, Matrix.smul_apply] at he
  simpa [regular, h.rightUnit] using he

/-- The integral matrix algebra spanned by the labels of a valid fusion table. -/
def regularAlgebra : Subalgebra ℤ (Matrix (Fin n) (Fin n) ℤ) := by
  let S := Submodule.span ℤ (Set.range t.regular)
  have mem (i : Fin n) : t.regular i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  refine S.toSubalgebra (h.regular_unit ▸ mem u) ?_
  intro x y hx hy
  apply Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ S) _ _ _ _ _ _ _ hx hy
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    rw [h.regular_mul]
    exact S.sum_mem (fun a _ => S.smul_mem _ (mem a))
  · intro; simp [S]
  · intro; simp [S]
  · intro a b c _ _ _ ha hb; simpa only [add_mul] using S.add_mem ha hb
  · intro a b c _ _ _ hb hc; simpa only [mul_add] using S.add_mem hb hc
  · intro z a b _ _ hab; simpa only [smul_mul_assoc] using S.smul_mem z hab
  · intro z a b _ _ hab; simpa only [mul_smul_comm] using S.smul_mem z hab

/-- Distinguished basis of the table ring. -/
def basis : Module.Basis (Fin n) ℤ h.regularAlgebra := Module.Basis.span h.regular_independent

@[simp] theorem basis_val (i : Fin n) : (h.basis i).val = t.regular i :=
  Module.Basis.coe_span_apply _ i

@[simp] theorem basis_unit : h.basis u = 1 := Subtype.ext <| (h.basis_val u).trans h.regular_unit

theorem basis_mul (i j : Fin n) : h.basis i * h.basis j = ∑ a, (t i j a : ℤ) • h.basis a := by
  apply Subtype.ext
  change h.regularAlgebra.val (h.basis i * h.basis j) = h.regularAlgebra.val _
  simpa only [map_mul, map_sum, map_zsmul, show ∀ k, h.regularAlgebra.val (h.basis k) = t.regular k
    from h.basis_val] using h.regular_mul i j

/-- The multiplication constants of the integral basis recover the input table exactly. -/
theorem basis_mul_coeff (i j k : Fin n) :
    h.basis.repr (h.basis i * h.basis j) k = (t i j k : ℤ) := by
  rw [h.basis_mul]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finset.sum_apply', Finsupp.smul_apply,
    Finsupp.single_apply, smul_ite, smul_zero, zsmul_one, Int.cast_id, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem transpose_mem {M : Matrix (Fin n) (Fin n) ℤ} (hM : M ∈ h.regularAlgebra) :
    M.transpose ∈ h.regularAlgebra := by
  let S := Submodule.span ℤ (Set.range t.regular)
  change M.transpose ∈ S
  change M ∈ S at hM
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨i, rfl⟩ := hM
    rw [← h.regular_dual]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => exact S.zero_mem
  | add a b _ _ ha hb => exact S.add_mem ha hb
  | smul z a _ ha => exact S.smul_mem z ha

def transposeAnti : h.regularAlgebra ≃+* h.regularAlgebraᵐᵒᵖ where
  toFun a := MulOpposite.op ⟨a.val.transpose, h.transpose_mem a.property⟩
  invFun a := ⟨a.unop.val.transpose, h.transpose_mem a.unop.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := MulOpposite.unop_injective (Subtype.ext rfl)
  map_add' _ _ := MulOpposite.unop_injective (Subtype.ext rfl)
  map_mul' a b := MulOpposite.unop_injective (Subtype.ext (Matrix.transpose_mul a.val b.val))

/-- The integral ring, its positive basis and the duality anti-involution in the sense of EGNO. -/
def basedRingData : BasedRingData (Fin n) h.regularAlgebra := by
  let P : PositiveBasis (Fin n) h.regularAlgebra := {
    basis := h.basis
    mul_nonneg := fun i j k => (h.basis_mul_coeff i j k) ▸ Int.natCast_nonneg _
    one_nonneg := fun i => by
      rw [← h.basis_unit, Module.Basis.repr_self, Finsupp.single_apply]; split <;> decide }
  have tau (i) : P.tau (h.basis i) = if i = u then 1 else 0 := by
    change P.tau (P.basis i) = _
    rw [P.tau_basis]
    change (if h.basis.repr 1 i = 0 then 0 else 1) = _
    rw [← h.basis_unit, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hi : i = u <;> simp [hi, Ne.symm]
  have inv : Function.Involutive d := h.dual_involutive
  refine {
    toPositiveBasis := P
    dual := inv.toPerm d
    dual_involutive := h.dual_involutive
    anti := h.transposeAnti
    anti_basis := fun i => Subtype.ext ?_
    tau_mul := fun i j => ?_ }
  · change (h.basis _).val.transpose = (h.basis _).val
    rw [h.basis_val, h.basis_val]
    exact (h.regular_dual _).symm
  · change P.tau (h.basis i * h.basis j) = _
    rw [h.basis_mul, map_sum]
    simp only [map_smul, tau, smul_ite, zsmul_one, Int.cast_id, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hinv : d i = j ↔ i = d j := ⟨fun z => by rw [← z, h.dual_involutive], fun z => by rw [z, h.dual_involutive]⟩
    by_cases he : i = d j <;> simp [h.coeff_unit, hinv, he, Function.Involutive.toPerm, inv _]

theorem basedRingData_isFusion : h.basedRingData.IsFusion :=
  ⟨inferInstanceAs (Finite (Fin n)), u, h.basis_unit⟩

theorem basedRingData_coeff (i j k) : h.basedRingData.coeff i j k = (t i j k : ℤ) :=
  h.basis_mul_coeff i j k

/-- A ring with a labeled integral basis satisfying the table's products is canonically
isomorphic to the regular algebra. -/
def ringEquivOfBasis {I A : Type*} [Ring A] (B : Module.Basis I ℤ A) (e : Fin n ≃ I)
    (hmul : ∀ i j, B (e i) * B (e j) = ∑ k, (t i j k : ℤ) • B (e k)) :
    h.regularAlgebra ≃+* A := by
  let L := h.basis.equiv B e
  have hb (i) : L (h.basis i) = B (e i) := h.basis.equiv_apply i B e
  have hm (i j) : L (h.basis i * h.basis j) = L (h.basis i) * L (h.basis j) := by
    rw [h.basis_mul, map_sum, hb, hb, hmul]
    simp only [map_smul, hb]
  refine { L.toAddEquiv with map_mul' := ?_ }
  intro x y
  change L (x * y) = L x * L y
  conv_lhs => rw [← h.basis.sum_repr x, ← h.basis.sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, hm]
  conv_rhs => rw [← h.basis.sum_repr x, ← h.basis.sum_repr y]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

@[simp] theorem ringEquivOfBasis_basis {I A : Type*} [Ring A] (B : Module.Basis I ℤ A)
    (e : Fin n ≃ I) (hmul : ∀ i j, B (e i) * B (e j) = ∑ k, (t i j k : ℤ) • B (e k))
    (i : Fin n) : h.ringEquivOfBasis B e hmul (h.basis i) = B (e i) :=
  h.basis.equiv_apply i B e

end Laws

variable {s : CatLib.FusionTable n} {v : Fin n} {c : Fin n → Fin n}

/-- A relabeling preserving all structure constants extends to an integral ring isomorphism.
Conversely, a ring isomorphism carrying each distinguished vector to its relabeling
preserves the multiplication table. -/
theorem isomorphic_iff_based_ring_equiv (ht : t.Laws u d) (hs : s.Laws v c) :
    t.Isomorphic s ↔ ∃ (e : Equiv.Perm (Fin n)) (f : ht.regularAlgebra ≃+* hs.regularAlgebra),
      ∀ i, f (ht.basis i) = hs.basis (e i) := by
  constructor
  · rintro ⟨e, he⟩
    have hm (i j) : hs.basis (e i) * hs.basis (e j) = ∑ k, (t i j k : ℤ) • hs.basis (e k) := by
      rw [hs.basis_mul, ← Equiv.sum_comp e (fun k => (s (e i) (e j) k : ℤ) • hs.basis k)]
      simp only [he]
    exact ⟨e, ht.ringEquivOfBasis hs.basis e hm, ht.ringEquivOfBasis_basis hs.basis e hm⟩
  · rintro ⟨e, f, hf⟩
    refine ⟨e, fun i j k => ?_⟩
    have hm := congrArg f (ht.basis_mul i j)
    simp only [map_mul, map_sum, map_zsmul, hf] at hm
    rw [hs.basis_mul, ← Equiv.sum_comp e (fun l => (s (e i) (e j) l : ℤ) • hs.basis l)] at hm
    have hk := congrArg (fun z => hs.basis.repr z (e k)) hm
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finset.sum_apply', Finsupp.smul_apply,
      Finsupp.single_apply, smul_ite, smul_zero, zsmul_one, Int.cast_id, Equiv.apply_eq_iff_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hk
    exact_mod_cast hk.symm

end CatLib.FusionTable

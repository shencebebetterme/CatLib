/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:54:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimitiveReduction

/-! # Flags of relations for simultaneous eigenvectors

For each subset of a family of characteristic-zero eigenvectors the
space of relations has the expected codimension after reduction. A
shift by the eigenvalue at a new index maps into the next relation
space, even if eigenvalues coincide in the residue field.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open Finset Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "Zbar" => integralClosure ℤ ℂ
variable {P : Ideal (integralClosure ℤ ℂ)} {ι J : Type*} [Fintype ι]

open Residue
attribute [local instance] Ideal.Quotient.field

variable [P.IsMaximal] {u : J → ι → ℂ}
local notation "κ" => ((Zbar) ⧸ P)
local notation "π" => Ideal.Quotient.mk P

variable (P) in
def relationLayer (u : J → ι → ℂ) (S : Finset J) : Submodule (κ) (ι → κ) :=
  exactRelations P (fun r : S => u r.val)

omit [P.IsMaximal] in
theorem layer_iff {S : Finset J} {v : ι → κ} :
    v ∈ relationLayer P u S ↔
    ∃ c : ι → Zbar, (∀ r ∈ S, ∑ i, (c i : ℂ) * u r i = 0) ∧ ∀ i, π (c i) = v i := by
  constructor
  · rintro ⟨c,e,h⟩
    exact ⟨c,fun r hr => e ⟨r,hr⟩,h⟩
  rintro ⟨c,e,h⟩
  exact ⟨c,fun r => e r.val r.property,h⟩

omit [P.IsMaximal] in
theorem layer_anti : Antitone (relationLayer P u) := by
  intro S T sub v hv
  obtain ⟨c,e,h⟩ := layer_iff.mp hv
  exact layer_iff.mpr ⟨c,fun r hr => e r (sub hr),h⟩

theorem layer_rank (li : LinearIndependent ℂ u) (hu : ∀ r i, IsIntegral ℤ (u r i))
    (S : Finset J) :
    finrank (κ) ((ι → κ) ⧸ relationLayer P u S) = S.card := by
  obtain ⟨e,h⟩ := reduction_exact (P := P)
    (li.comp (fun r : S => r.val) Subtype.val_injective) (fun r => hu r.val)
  rw [e,Fintype.card_coe] at h
  exact h

theorem full_layer [Fintype J] (li : LinearIndependent ℂ u)
    (hu : ∀ r i, IsIntegral ℤ (u r i)) :
    relationLayer P u univ = reducedRelations P u := by
  rw [(reduction_exact (P := P) li hu).1]
  ext v
  rw [layer_iff]
  simp only [mem_univ,forall_true_left]
  rfl

def actRow {R : Type*} [CommRing R] (N : ι → ι → ℤ) (v : ι → R) (j : ι) : R :=
  ∑ i, v i * (N i j : R)

private theorem actRow_eval (N : ι → ι → ℤ) (w : ι → ℂ) (z : ℂ)
    (eig : ∀ i, ∑ j, (N i j : ℂ) * w j = z * w i) (c : ι → (Zbar)) :
    ∑ j, ((actRow N c j : Zbar) : ℂ) * w j = z * ∑ i, (c i : ℂ)*w i := by
  have val (j : ι) : ((actRow N c j : Zbar) : ℂ) = ∑ i, (c i : ℂ) * (N i j : ℂ) := by
    change (Zbar).val (actRow N c j) = _
    simp only [actRow,map_sum,map_mul,map_intCast]
    rfl
  simp only [val,sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc,← mul_sum,eig]
  ring

omit [P.IsMaximal] in
theorem layer_shift {S : Finset J} {v : ι → κ} (hv : v ∈ relationLayer P u S)
    (N : ι → ι → ℤ) (z : J → Zbar)
    (eig : ∀ r i, ∑ j, (N i j : ℂ) * u r j = (z r : ℂ) * u r i)
    (t : J) :
    actRow N v - π (z t) • v ∈ relationLayer P u (insert t S) := by
  obtain ⟨c,e,h⟩ := layer_iff.mp hv
  refine layer_iff.mpr ⟨actRow N c - z t • c,?_,?_⟩
  · intro r hr
    simp only [Pi.sub_apply,Subalgebra.coe_sub,Pi.smul_apply,smul_eq_mul,Subalgebra.coe_mul,
      sub_mul,sum_sub_distrib,actRow_eval _ _ _ (eig r) c,mul_assoc,← mul_sum]
    rcases mem_insert.mp hr with rfl | hr
    · exact sub_self _
    rw [e r hr,mul_zero,mul_zero,sub_zero]
  intro i
  simp only [Pi.sub_apply,map_sub,Pi.smul_apply,smul_eq_mul,map_mul,h,actRow,map_sum,map_intCast]

end CatLib.Frobenius.Tower.OrbitDegree

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:54:21 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Matching

/-! # An adjoint highest tensor in the E₈ adjoint square

The zero-weight correction is a normalized cofactor column. With
that choice each nonzero simple raising arrow of the 58 selected
vectors has coefficient one. The two parts of the coproduct cancel
after reindexing by the matching involution.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8.Matching
open DynkinType QuantumGroup QuantumGroup.Lusztig QuantumGroup.E8Vector
open MinusculeOrbit TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable (k : ℕ)
local notation "D" => DynkinType.quantumDatum E₈ k
local notation "X" => E8Adjoint.adjoint k
local notation "M" => WeightModule.tensor (X) (X)
local notation "B" => graph.basis (D) valid
local notation "δ" => graph.two (D)

def middle : (X).obj.V := (determinant (δ))⁻¹ • zeroVector k (cofactor (δ))

theorem middle_raise (hk : 1 ≤ k) (i : Fin 8) :
    (X).obj.ρ (dp (D) .pos i 1) (middle k) =
      if i = 7 then (B) (simple i) else 0 := by
  rw [middle,map_smul,zero_raise,output_cofactor]
  split
  · rw [smul_smul,inv_mul_cancel₀ (determinant_ne k hk),one_smul]
  rw [zero_smul,smul_zero]

def atom (j : Fin 58) : (X).obj.V := if j = 57 then middle k else (B) (vertex j)

theorem atom_proj (j : Fin 58) : (X).p.proj (degree j) (atom k j) = atom k j := by
  unfold atom
  split
  next h =>
    subst j
    change (X).p.proj 0 (middle k) = middle k
    have e (i : Fin 8) : (X).p.degree (zeroVertex i) = 0 := zero_label i
    change (X).p.proj 0 ((determinant (δ))⁻¹ •
      ∑ i, cofactor (δ) i • (X).p.basis (zeroVertex i)) = _
    simp only [map_smul,map_sum,WeightBasis.proj_basis,e,ite_true]
    rfl
  next =>
    change (X).p.proj ((X).p.degree (vertex j)) ((X).p.basis (vertex j)) = _
    rw [WeightBasis.proj_basis,ite_eq_left rfl]
    rfl

theorem atom_weight (j : Fin 58) : HasWeight (D) (X).obj (degree j) (atom k j) :=
  (X).hasWeight_of_proj (atom_proj k j)

theorem atom_kill (hk : 1 ≤ k) (i : Fin 8) (j : Fin 58) (h : target i j = none) :
    (X).obj.ρ (dp (D) .pos i 1) (atom k j) = 0 := by
  by_cases e : j = 57
  · simp [target,e] at h
    rw [atom,ite_eq_left e,middle_raise k hk,ite_eq_right h]
  rw [atom,ite_eq_right e]
  exact graph_kill k (by simpa [target,e] using h)

theorem atom_step (hk : 1 ≤ k) (i : Fin 8) (j l : Fin 58)
    (h : target i j = some (vertex l,0)) (hl : l ≠ 57) :
    (X).obj.ρ (dp (D) .pos i 1) (atom k j) = atom k l := by
  rw [atom,atom,ite_eq_right hl]
  by_cases e : j = 57
  · rw [ite_eq_left e,middle_raise k hk]
    by_cases hi : i = 7
    · have he : simple i = vertex l := by simpa [target,e,hi] using h
      rw [ite_eq_left hi,he]
    simp [target,e,hi] at h
  have he : arrow .pos i (vertex j) = some (vertex l,0) := by simpa [target,e] using h
  rw [ite_eq_right e,graph_action k he,pow_zero,one_smul]

def scalar (j : Fin 58) : ℂ := (-1 : ℂ) ^ height j * weight (E₈.q k) (power j)

def contraction : (M).obj.V :=
  ∑ j, scalar k j • (atom k j ⊗ₜ[ℂ] atom k (other j))

theorem projected : (M).p.proj (degree 0) (contraction k) = contraction k := by
  rw [contraction,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,← total j,WeightModule.proj_tmul (X) (X) (atom_proj k j) (atom_proj k (other j))]

theorem nonzero : contraction k ≠ 0 := by
  intro h
  let P := TensorProduct.map ((X).p.proj (degree 1))
    (LinearMap.id : (X).obj.V →ₗ[ℂ] (X).obj.V)
  have e := congrArg P h
  rw [contraction,map_sum,map_zero,Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)] at e
  · unfold P at e
    rw [map_smul,map_tmul,atom_proj,LinearMap.id_apply] at e
    have hs : scalar k 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      ((E₈.q k) ^ power 1).ne_zero
    apply ((B).tensorProduct (B)).ne_zero (vertex 1,vertex (other 1))
    rw [Module.Basis.tensorProduct_apply]
    have h₀ : atom k 1 = (B) (vertex 1) := ite_eq_right (by decide)
    have h₁ : atom k (other 1) = (B) (vertex (other 1)) := ite_eq_right (by decide)
    rw [← h₀,← h₁]
    exact (smul_eq_zero.mp e).resolve_left hs
  intro j _ hj
  have hp := (X).p.projectors.apply_of_mem (b := degree j)
    (x := atom k j) ⟨_,atom_proj k j⟩ (degree 1)
  rw [ite_eq_right (fun e => hj (degree_one j e))] at hp
  change (X).p.proj (degree 1) (atom k j) = 0 at hp
  unfold P
  rw [map_smul,map_tmul,hp,zero_tmul,smul_zero]

def raised (i : Fin 8) (j : Fin 58) : (X).obj.V :=
  (X).obj.ρ (dp (D) .pos i 1) (atom k j)

theorem kill_one (hk : 1 ≤ k) (i : Fin 8) :
    (M).obj.ρ (dp (D) .pos i 1) (contraction k) = 0 := by
  let L := fun j => scalar k j • weight (E₈.q k) (degree (other j) i) •
    (raised k i j ⊗ₜ[ℂ] atom k (other j))
  let R := fun j => scalar k j • (atom k j ⊗ₜ[ℂ] raised k i (other j))
  have eq : (M).obj.ρ (dp (D) .pos i 1) (contraction k) = ∑ j, (L j + R j) := by
    rw [contraction,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    change scalar k j • (FiniteModuleRep.tensor (X).obj (X).obj).ρ _
      (atom k j ⊗ₜ[ℂ] atom k (other j)) = _
    rw [step_tensor _ .pos i (atom_weight k j) (atom_weight k (other j)),
      rightExp,weight_zero,one_smul,smul_add,leftExp,param_eq]
    rfl
  let σ : Equiv.Perm (Fin 58) := ⟨exchange i,exchange i,involutive i,involutive i⟩
  rw [eq,Finset.sum_add_distrib,← Equiv.sum_comp σ R,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  change L j + R (exchange i j) = 0
  unfold L R raised
  rcases paired i j with ⟨hl,hr⟩|⟨hl,hl',hr,hr',ht,hp⟩
  · rw [atom_kill k hk _ _ hl,atom_kill k hk _ _ hr]
    simp
  rw [atom_step k hk _ _ _ hl hl',atom_step k hk _ _ _ hr hr',smul_smul,← add_smul]
  have he : scalar k j * weight (E₈.q k) (degree (other j) i) + scalar k (exchange i j) = 0 := by
    rw [scalar,scalar,ht,hp,pow_succ,weight_add]
    ring
  rw [he,zero_smul]

end CatLib.WZW.TypeE8.Matching

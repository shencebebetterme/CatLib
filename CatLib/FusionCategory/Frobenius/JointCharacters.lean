/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:28:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullRows
public import CatLib.NumberTheory.DimensionEmbeddings

/-! # Distinct simultaneous characters on the same orbit

No commutation of the endomorphisms is required. Separate a chosen
character from the others one at a time, keeping the chosen vector.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open Finset Module
open scoped Classical

theorem joint_bound {J K L : Type*} [Fintype J] [Fintype K]
    (A : L → Module.End ℂ (K → ℂ)) (v : J → K → ℂ) (c : J → L → ℂ)
    (nz : ∀ i, v i ≠ 0) (sep : Function.Injective c)
    (eig : ∀ i a, A a (v i) = c i a • v i) :
    Fintype.card J ≤ Fintype.card K := by
  have li : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w rel i
    have step (s : Finset J) (out : i ∉ s) (z : J → ℂ) (t : ℂ)
        (eq : ∑ j ∈ s, z j • v j = t • v i) : t = 0 := by
      induction s using Finset.induction_on generalizing z t with
      | empty =>
        rw [sum_empty] at eq
        exact (smul_eq_zero.mp eq.symm).resolve_right (nz i)
      | @insert j s hj ih =>
        simp only [mem_insert,not_or] at out
        obtain ⟨a,ne⟩ := Function.ne_iff.mp (mt (@sep i j) out.1)
        let D := A a - c j a • (LinearMap.id : Module.End ℂ (K → ℂ))
        have act (k : J) : D (v k) = (c k a - c j a) • v k := by
          simp [D,sub_smul,eig]
        have e := congrArg D eq
        rw [sum_insert hj,map_add,map_smul,act,sub_self,zero_smul,smul_zero,zero_add,
          map_sum,map_smul,act,smul_smul] at e
        simp only [map_smul,act,smul_smul] at e
        exact (mul_eq_zero.mp (ih out.2 _ _ e)).resolve_right (sub_ne_zero.mpr ne)
    rw [← add_sum_erase _ _ (mem_univ i)] at rel
    apply neg_eq_zero.mp
    apply step (univ.erase i) (notMem_erase _ _) w
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans rel)
  simpa using li.fintype_card_le_finrank


open IntermediateField

theorem conjugate_rows {ι : Type*} (a : ι → ℂ)
    [FiniteDimensional ℚ (adjoin ℚ (Set.range a))] :
    ∃ τ : Fin (finrank ℚ (adjoin ℚ (Set.range a))) → (ℂ ≃ₐ[ℚ] ℂ),
      Function.Injective (fun j => τ j ∘ a) := by
  let E := adjoin ℚ (Set.range a)
  let := Fintype.ofFinite (E →ₐ[ℚ] ℂ)
  have size : Fintype.card (E →ₐ[ℚ] ℂ) = Fintype.card (Fin (finrank ℚ E)) := by
    rw [Fintype.card_fin,Fintype.card_eq_nat_card,← Field.finSepDegree_eq_of_isAlgClosed,
      Field.finSepDegree_eq_finrank_of_isSeparable]
  let g := (Fintype.equivOfCardEq size).symm
  choose τ ext using fun j => extend_complex_embedding E (g j)
  refine ⟨τ,fun i j e => g.injective ?_⟩
  apply adjoin_algHom_ext ℚ
  rintro _ ⟨k,rfl⟩
  rw [← ext,← ext]
  exact congrFun e k

theorem disjoint_rows {J K L : Type*} {τ : J → (ℂ ≃ₐ[ℚ] ℂ)} {ρ : K → (ℂ ≃ₐ[ℚ] ℂ)}
    {u v : L → ℂ}
    (left : Function.Injective (fun i => τ i ∘ u))
    (right : Function.Injective (fun i => ρ i ∘ v))
    (apart : ¬ ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ a, σ (u a) = v a) :
    Function.Injective (Sum.elim (fun i => τ i ∘ u) (fun i => ρ i ∘ v)) := by
  have no (i : J) (j : K) (eq : τ i ∘ u = ρ j ∘ v) : False := by
    apply apart
    refine ⟨(τ i).trans (ρ j).symm,fun a => ?_⟩
    exact (congrArg (ρ j).symm (congrFun eq a)).trans ((ρ j).symm_apply_apply _)
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (left e)
  · exact (no i j e).elim
  · exact (no j i e.symm).elim
  exact congrArg Sum.inr (right e)

end CatLib.Frobenius.Tower.OrbitDegree

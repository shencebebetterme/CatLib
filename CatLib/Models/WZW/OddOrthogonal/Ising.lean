/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:40:05 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.CentralCharge
public import CatLib.Models.WZW.OddOrthogonal.Family
public import CatLib.FusionCategory.Fermionic.BaseChange

/-! # Consequences of the odd orthogonal conformal embedding relation -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open Signature
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The odd powers supplied by equation (6.23).
Only the parity of the Ising exponent matters, allowing any choice of generator. -/
def IsingRelation : Prop := ∀ i : ℕ, ∃ b : ℕ, Odd b ∧
  2 • diagonalClass i = b • Witt.classOf Ising.model

theorem isingRelation : IsingRelation := by
  intro i
  exact ⟨(2*rankAt i+1)^2,(show Odd (2*rankAt i+1) from ⟨_,rfl⟩).pow,witt_square (rank_ge i)⟩

theorem quantum_order {n : ℕ} (hn : 2 ≤ n) :
    addOrderOf (quantumClass (.B n hn) (2*n+1)) = 32 :=
  Fermionic.root_order (show Odd (2*n+1) from ⟨_,rfl⟩).pow (witt_square hn)

theorem IsingRelation.order (h : IsingRelation) (i : ℕ) :
    addOrderOf (diagonalClass i) = 32 := by
  obtain ⟨_,hb,e⟩ := h i
  exact Fermionic.root_order hb e

/-- Distinct square roots, even after quotienting out pointed classes. -/
theorem IsingRelation.roots (h : IsingRelation) :
    ∃ x : ℕ → WittGroup ℂ, (∀ i, 2 • x i = Witt.classOf Ising.model) ∧
      Separated (Witt.pointedSubgroup ℂ) x := by
  choose b hb he using h
  refine ⟨fun i => b i ^ 3 • diagonalClass i,?_,separated.odd (fun i => (hb i).pow)⟩
  intro i
  rw [smul_comm,he,Fermionic.odd_inverse (hb i)]

theorem IsingRelation.infinite_roots (h : IsingRelation) :
    Set.Infinite ((QuotientAddGroup.mk' (Witt.pointedSubgroup ℂ)) ''
      {x : WittGroup ℂ | 2 • x = Witt.classOf Ising.model}) := by
  obtain ⟨x,hx,hs⟩ := h.roots
  apply (Set.infinite_range_of_injective hs.injective).mono
  rintro y ⟨i,rfl⟩
  exact ⟨x i,hx i,rfl⟩

/-- A countable independent family of involutions modulo the pointed image. -/
theorem IsingRelation.super_rank (h : IsingRelation) :
    ∃ y : ℕ → SuperWittGroup ℂ ⧸ pointedImage, (∀ i, addOrderOf (y i) = 2) ∧
      Function.Injective (fun s : Finset ℕ => ∑ i ∈ s, y i) := by
  let y := fun i => QuotientAddGroup.mk' pointedImage (superDiagonal i)
  have inj : Function.Injective (fun s : Finset ℕ => ∑ i ∈ s, y i) := by
    simpa only [map_sum] using distinct_super_sums
  refine ⟨y,?_,inj⟩
  intro i
  have ne : y i ≠ 0 := by
    intro e
    have bad : ({i} : Finset ℕ) = ∅ := inj (by simpa using e)
    simp at bad
  apply addOrderOf_eq_prime _ ne
  obtain ⟨b,_,e⟩ := h i
  dsimp only [y,superDiagonal]
  rw [← map_nsmul,← map_nsmul,e,map_nsmul,Fermionic.baseChange_ising,smul_zero,map_zero]

/-- Theorem 7.2 for each Ising generator. -/
theorem infinite_roots {b : ℕ} (h : Odd b) :
    Set.Infinite ((QuotientAddGroup.mk' (Witt.pointedSubgroup ℂ)) ''
      {x : WittGroup ℂ | 2 • x = b • Witt.classOf Ising.model}) := by
  obtain ⟨x,hx,hs⟩ := isingRelation.roots
  have H := hs.odd (u:=fun _ => b) (fun _ => h)
  apply (Set.infinite_range_of_injective H.injective).mono
  rintro y ⟨i,rfl⟩
  exact ⟨b • x i,by rw [Set.mem_ofPred_eq,smul_comm,hx],rfl⟩

theorem super_rank :
    ∃ y : ℕ → SuperWittGroup ℂ ⧸ pointedImage, (∀ i, addOrderOf (y i) = 2) ∧
      Function.Injective (fun s : Finset ℕ => ∑ i ∈ s, y i) :=
  isingRelation.super_rank

end CatLib.WZW.TypeB

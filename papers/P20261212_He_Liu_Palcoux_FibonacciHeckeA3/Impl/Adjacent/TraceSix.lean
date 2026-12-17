/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Trace
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Identifying the Morita dual for 𝟙 ⊞ X₆

The Gram factor F spans the module group after inverting three.
Centrality of X₆ gives F (1 + N₆) = (F Fᵀ) F. Consequently the trace
of N₆ is 34 - 6 = 28, incompatible with the other rank-six vacuum.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction Matrix
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

namespace RankSixX6

private theorem trace_of_span {J : Type*} [Fintype J] (F : Matrix (Fin 7) J ℤ)
    (N : Matrix J J ℤ) (he : F * Fᵀ = gram)
    (span : ∀ j : J, ∃ c : Fin 7 → ℤ, ∀ l, ∑ i, c i * F i l = if j = l then 3 else 0)
    (mul : F * (1 + N) = gram * F) (card : Fintype.card J = 6) :
    Matrix.trace N = 28 := by
  choose c hc using span
  let L : Matrix J (Fin 7) ℤ := Matrix.of c
  have inv : L * F = (3 : ℤ) • (1 : Matrix J J ℤ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    change ∑ k, c i k * F k j = _
    rw [hc]
    split <;> simp
  have eq : 1 + N = Fᵀ * F := by
    rw [← he, Matrix.mul_assoc] at mul
    have q := congrArg (L * ·) mul
    simp only [← Matrix.mul_assoc, inv, Matrix.smul_mul, Matrix.one_mul] at q
    ext i j
    have a := congrArg (fun B => B i j) q
    simp only [Matrix.smul_apply,smul_eq_mul] at a
    omega
  have z := congrArg Matrix.trace eq
  rw [Matrix.trace_add, Matrix.trace_one, Matrix.trace_mul_comm, he, card,
    show Matrix.trace gram = 34 from by decide +kernel] at z
  omega

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (e : Fin 7 ≃ SimpleClass C) (unit : (e 0).rep ≅ 𝟙_ C)
    (fusion : ∀ i j, fusionMultiplicity ℂ (e i).rep (e 6).rep (e j).rep = rightX6 i j)
    (dims : Row.r2.Realizes e) (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (obj : ∀ i, Module.finrank ℂ ((e i).rep ⟶ A.X) = support i)

local notation "M" => RightModules A.X
local notation "J" => SimpleClass (RightModules A.X)

include fusion sep in
private theorem intertwine (cen : ∀ X : C, (e 6).rep ⊗ X ≅ X ⊗ (e 6).rep)
    [Fintype J] (F : Matrix (Fin 7) J ℤ)
    (carrier : ∀ i j, F i j = (Module.finrank ℂ ((e i).rep ⟶ j.rep.A) : ℤ))
    (N : Matrix J J ℤ)
    (entry : ∀ j l, N j l = (Module.finrank ℂ (j.rep ⟶ (e 6).rep ⊙ₗ l.rep) : ℤ)) :
    F * (1 + N) = gram * F := by
  let := SimpleClass.fintype ℂ C
  let := RightModules.finiteAbelian ℂ A
  let S := RightModules.semisimple_of_fusion ℂ sep
  let U := (rightModuleMonad A.X).forget
  let R : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j => (rightX6 j i : ℤ)
  have G : gram = 1 + R := by
    ext i j
    simp only [gram, R, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  rw [G, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext i j
  have q := (S ((e 6).rep ⊙ₗ j.rep)).finrank_map_sum ℂ U (e i).rep
  have r := hom_finrank_map_eq_sum_simples ℂ (tensorRight (e 6).rep) (e i).rep j.rep.A
  rw [← e.sum_comp] at r
  calc
    _ = (Module.finrank ℂ ((e i).rep ⟶ (e 6).rep ⊗ j.rep.A) : ℤ) := by
      rw [Matrix.mul_apply, ← show U.obj ((e 6).rep ⊙ₗ j.rep) = (e 6).rep ⊗ j.rep.A from rfl,
        q, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [carrier,entry,Nat.cast_mul,mul_comm]
      rfl
    _ = (Module.finrank ℂ ((e i).rep ⟶ j.rep.A ⊗ (e 6).rep) : ℤ) :=
      congrArg Nat.cast (Linear.homCongr ℂ (Iso.refl _) (cen j.rep.A)).finrank_eq
    _ = _ := by
      rw [Matrix.mul_apply]
      change (Module.finrank ℂ ((e i).rep ⟶ (tensorRight (e 6).rep).obj j.rep.A) : ℤ) = _
      rw [r,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [carrier,Nat.cast_mul,mul_comm]
      exact congrArg (fun n : ℕ => (n : ℤ) * _) (fusion l i)

include unit fusion dims sep obj in
/-- The trace of the distinguished simple on modules over any separable
algebra on 𝟙 ⊞ X₆. -/
theorem trace_six (cen : ∀ X : C, (e 6).rep ⊗ X ≅ X ⊗ (e 6).rep) :
    let _ := RightModules.finiteAbelian ℂ A
    let _ := SimpleClass.fintype ℂ M
    ∑ j : J, Module.finrank ℂ (j.rep ⟶ (e 6).rep ⊙ₗ j.rep) = 28 := by
  let := RightModules.finiteAbelian ℂ A
  let := SimpleClass.fintype ℂ M
  have conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 :=
    (Linear.homCongr ℂ unit.symm (Iso.refl A.X)).finrank_eq.trans (obj 0)
  obtain ⟨F,g,_,carrier⟩ := Actions.RankTen.gram_of_algebra_carrier ℂ e A sep conn
  obtain ⟨card,span⟩ := rank_and_span e unit fusion dims A sep obj
  have he : F * Fᵀ = gram := Matrix.ext fun i j => (g i j).trans (free_gram e unit fusion A obj i j)
  let N : Matrix J J ℤ := Matrix.of fun j l => (Module.finrank ℂ (j.rep ⟶ (e 6).rep ⊙ₗ l.rep) : ℤ)
  have mul := intertwine e fusion A sep cen F carrier N (fun _ _ => rfl)
  simp_rw [← carrier] at span
  rw [Nat.card_eq_fintype_card] at card
  have q := trace_of_span F N he span mul card
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum]
  exact q

end RankSixX6

namespace HeckeCenter

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    {D : Type*} [Category* D] [FusionCategory ℂ D]
    (h : HeckeCenter C) (hm : h.m = candidate 2 1)
    (e : Fin 7 ≃ SimpleClass C) (unit : (e 0).rep ≅ 𝟙_ C)
    (fusion : ∀ i j, fusionMultiplicity ℂ (e i).rep (e 6).rep (e j).rep = RankSixX6.rightX6 i j)
    (dims : Row.r2.Realizes e) (largest : h.X 9 ≅ (e 6).rep)
    (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (obj : ∀ i, Module.finrank ℂ ((e i).rep ⟶ A.X) = RankSixX6.support i)
    (t : MoritaDualEquivalence (C := C) (D := D) ℂ (RightModules A.X))
    (ex : IsExactModuleAction C (RightModules A.X))

include hm unit fusion dims largest sep obj in
/-- Theorem 4.3, identifying the transported central column. -/
theorem along_six : (h.along t ex).m = candidate 2 0 := by
  have six : exceptionalRank (h.along t ex).m = 6 :=
    (h.exceptional_along t ex hm).trans (RankSixX6.rank_of_algebra e unit fusion dims A sep obj)
  rcases (h.along t ex).fixed.exceptionalRank_six_iff.mp six with yes|alt
  · exact yes
  let := RightModules.finiteAbelian ℂ A
  let := SimpleClass.fintype ℂ (RightModules A.X)
  let cen (X : C) : (e 6).rep ⊗ X ≅ X ⊗ (e 6).rep :=
    largest.symm ▷ᵢ X ≪≫ ((h.e 9).rep.2.β X) ≪≫ X ◁ᵢ largest
  have a := h.along_trace_other t ex hm alt (e 6) largest
  have b := RankSixX6.trace_six e unit fusion dims A sep obj cen
  exact False.elim ((by decide : (26 : ℕ) ≠ 28) (a.symm.trans b))

end HeckeCenter

end CatLib.MoritaClassification

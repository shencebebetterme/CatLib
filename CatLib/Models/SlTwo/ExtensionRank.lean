/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:00:56 +08:00
-/
module

public import CatLib.Models.SlTwo.InductionGram
public import CatLib.Models.SlTwo.E6Induction
public import CatLib.Models.SlTwo.E8Induction
public import CatLib.Models.SlTwo.ForkInduction

/-! # Ranks of right module categories of SU(2) extensions

We count all simple right modules, including the nonlocal ones. The
exceptional blocks have split integral Gram certificates. In the D series,
the central row has norm squared two and the remaining rows pair up.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : ℕ}

theorem rank_vacuum (A : SU2 k) [MonObj A] (sep : IsSeparableAlgebraObject A)
    (sup : ∀ a, Module.finrank ℂ (line k a ⟶ A) = if a.val ∈ ({0} : Finset ℕ) then 1 else 0) :
    Nat.card (SimpleClass (RightModules A)) = k+1 := by
  let := RightModules.finiteAbelian_of_separable ℂ A sep
  let := SimpleClass.fintype ℂ (RightModules A)
  have g : inductionMatrix A * (inductionMatrix A)ᵀ = (1 : Matrix (Weight k) (Weight k) ℤ) := by
    ext i j
    rw [induction_gram_support A sep sup]
    have e : Finset.univ.filter (fun a : Weight k => a.val ∈ ({0} : Finset ℕ)) = {0} := by
      ext a; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Fin.ext_iff,Fin.val_zero]
    rw [e,Finset.sum_singleton,fusion_comm,fusion_zero_left,Matrix.one_apply]
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    split_ifs <;> grind
  rw [Nat.card_eq_fintype_card]
  have h := IntegralGram.card (inductionMatrix A) (1 : Matrix (Weight k) (Weight k) ℤ) 1 (by simpa using g) (by simp) (inductionMatrix_dom A)
  exact h.trans (Weight_card k)

theorem rank_e6 (A : SU2 10) [MonObj A] (sep : IsSeparableAlgebraObject A)
    (sup : ∀ a, Module.finrank ℂ (line 10 a ⟶ A) = if a.val ∈ ({0,6} : Finset ℕ) then 1 else 0) :
    Nat.card (SimpleClass (RightModules A)) = 6 := by
  let := RightModules.finiteAbelian_of_separable ℂ A sep
  let := SimpleClass.fintype ℂ (RightModules A)
  have g : inductionMatrix A * (inductionMatrix A)ᵀ = e6Induction * e6Inductionᵀ := by
    ext i j
    rw [induction_gram_support A sep sup]
    have e : Finset.univ.filter (fun a : Weight 10 => a.val ∈ ({0,6} : Finset ℕ)) = {0,6} := by
      ext a; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,Fin.val_zero]; rfl
    rw [e,Finset.sum_insert (by decide),Finset.sum_singleton,e6Induction_gram]
  rw [Nat.card_eq_fintype_card,IntegralGram.card (inductionMatrix A) e6Induction e6Sections
    g e6Sections_left (inductionMatrix_dom A),Fintype.card_fin]

theorem rank_e8 (A : SU2 28) [MonObj A] (sep : IsSeparableAlgebraObject A)
    (sup : ∀ a, Module.finrank ℂ (line 28 a ⟶ A) = if a.val ∈ ({0,10,18,28} : Finset ℕ) then 1 else 0) :
    Nat.card (SimpleClass (RightModules A)) = 8 := by
  let := RightModules.finiteAbelian_of_separable ℂ A sep
  let := SimpleClass.fintype ℂ (RightModules A)
  have g : inductionMatrix A * (inductionMatrix A)ᵀ = e8Induction * e8Inductionᵀ := by
    ext i j
    rw [induction_gram_support A sep sup]
    have e : Finset.univ.filter (fun a : Weight 28 => a.val ∈ ({0,10,18,28} : Finset ℕ)) = {0,10,18,28} := by
      ext a; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,Fin.val_zero]; rfl
    rw [e,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton,e8Induction_gram]
  rw [Nat.card_eq_fintype_card,IntegralGram.card (inductionMatrix A) e8Induction e8Sections
    g e8Sections_left (inductionMatrix_dom A),Fintype.card_fin]

theorem rank_fork (hk : 0 < k) (even : Even k)
    (A : SU2 k) [MonObj A] (sep : IsSeparableAlgebraObject A)
    (sup : ∀ a, Module.finrank ℂ (line k a ⟶ A) = if a.val ∈ ({0,k} : Finset ℕ) then 1 else 0) :
    Nat.card (SimpleClass (RightModules A)) = k/2 + 2 := by
  let := RightModules.finiteAbelian_of_separable ℂ A sep
  let := SimpleClass.fintype ℂ (RightModules A)
  rw [Nat.card_eq_fintype_card]
  apply IntegralGram.reflection_card even (inductionMatrix A)
    _ (fun _ _ => Nat.cast_nonneg _) (inductionMatrix_dom A)
  intro i j
  let m : Weight k := ⟨k,Nat.lt_succ_self k⟩
  have e : Finset.univ.filter (fun a : Weight k => a.val ∈ ({0,k} : Finset ℕ)) = {0,m} := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,
      Fin.ext_iff,Fin.val_zero,m]
  have last : fusion k j m i = if i.val+j.val=k then 1 else 0 := by
    simp only [fusion,fusionCoeff,m,Nat.even_iff]
    split_ifs <;> omega
  rw [induction_gram_support A sep sup,e,Finset.sum_insert (by
    simp only [Finset.mem_singleton,Fin.ext_iff,Fin.val_zero,m]; omega),Finset.sum_singleton,
    last,fusion_comm,fusion_zero_left]
  simp only [eq_comm (a:=j) (b:=i),Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

/-- The support of the vacuum and the rank of the category of modules
are linked, including at levels with more than one extension. -/
theorem extension_support_rank (A : SU2 k) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (ht : (RibbonCategory.ribbon (C:=SU2 k)).θ.hom.app A = 𝟙 A) :
    let r := Nat.card (SimpleClass (RightModules A))
    ∃ s : Finset ℕ, ((s = {0} ∧ r = k+1) ∨
      (4 ≤ k ∧ 4 ∣ k ∧ s = {0,k} ∧ r = k/2+2) ∨
      (k = 10 ∧ s = {0,6} ∧ r = 6) ∨ (k = 28 ∧ s = {0,10,18,28} ∧ r = 8)) ∧
      ∀ a, Module.finrank ℂ (line k a ⟶ A) = if a.val ∈ s then 1 else 0 := by
  obtain ⟨s,hs,e⟩ := extension_support A h ht
  refine ⟨s,?_,e⟩
  rcases hs with rfl|⟨l,d,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rank_vacuum A h.1.2 e⟩
  · exact .inr (.inl ⟨l,d,rfl,rank_fork (by omega) (Nat.even_iff.mpr (by omega)) A h.1.2 e⟩)
  · exact .inr (.inr (.inl ⟨rfl,rfl,rank_e6 A h.1.2 e⟩))
  · exact .inr (.inr (.inr ⟨rfl,rfl,rank_e8 A h.1.2 e⟩))

end CatLib.SlTwo.SU2

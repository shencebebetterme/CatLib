/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:00:56 +08:00
-/
module

public import CatLib.Models.SlTwo.InductionGram
public import CatLib.Models.SlTwo.E6Induction
public import CatLib.Models.SlTwo.E7Induction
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

/-- A split integral Gram factor computes the number of simple modules
from the support of a multiplicity-free algebra. -/
theorem rank_of_gram (A : SU2 k) [MonObj A] (sep : IsSeparableAlgebraObject A)
    {s : Finset ℕ} (sup : ∀ a, Module.finrank ℂ (line k a ⟶ A) =
      if a.val ∈ s then 1 else 0) {r : ℕ}
    (H : Matrix (Weight k) (Fin r) ℤ) (L : Matrix (Fin r) (Weight k) ℤ) (left : L * H = 1)
    (gram : ∀ i j, (H * Hᵀ) i j =
      ∑ a ∈ Finset.univ.filter (fun a : Weight k => a.val ∈ s), (fusion k j a i : ℤ)) :
    Nat.card (SimpleClass (RightModules A)) = r := by
  let := RightModules.finiteAbelian_of_separable ℂ A sep
  let := SimpleClass.fintype ℂ (RightModules A)
  have g : inductionMatrix A * (inductionMatrix A)ᵀ = H * Hᵀ :=
    Matrix.ext fun i j => (induction_gram_support A sep sup i j).trans (gram i j).symm
  rw [Nat.card_eq_fintype_card,IntegralGram.card (inductionMatrix A) H L g left
    (inductionMatrix_dom A),Fintype.card_fin]

theorem e6_gram (i j : Weight 10) :
    (e6Induction * e6Inductionᵀ) i j =
      ∑ a ∈ Finset.univ.filter (fun a : Weight 10 => a.val ∈ ({0,6} : Finset ℕ)),
        (fusion 10 j a i : ℤ) := by
  have e : Finset.univ.filter (fun a : Weight 10 => a.val ∈ ({0,6} : Finset ℕ)) = {0,6} := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,Fin.ext_iff,Fin.val_zero]
    rfl
  rw [e6Induction_gram,e,Finset.sum_insert (by decide),Finset.sum_singleton]

theorem rank_e6 (A : SU2 10) [MonObj A] (sep : IsSeparableAlgebraObject A)
    (sup : ∀ a, Module.finrank ℂ (line 10 a ⟶ A) = if a.val ∈ ({0,6} : Finset ℕ) then 1 else 0) :
    Nat.card (SimpleClass (RightModules A)) = 6 :=
  rank_of_gram A sep sup e6Induction e6Sections e6Sections_left e6_gram

theorem e7_gram (i j : Weight 16) :
    (e7Induction * e7Inductionᵀ) i j =
      ∑ a ∈ Finset.univ.filter (fun a : Weight 16 => a.val ∈ ({0,8,16} : Finset ℕ)),
        (fusion 16 j a i : ℤ) := by
  have e : Finset.univ.filter (fun a : Weight 16 => a.val ∈ ({0,8,16} : Finset ℕ)) = {0,8,16} := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,Fin.ext_iff,Fin.val_zero]
    rfl
  rw [e7Induction_gram,e,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]

theorem rank_e7 (A : SU2 16) [MonObj A] (sep : IsSeparableAlgebraObject A)
    (sup : ∀ a, Module.finrank ℂ (line 16 a ⟶ A) = if a.val ∈ ({0,8,16} : Finset ℕ) then 1 else 0) :
    Nat.card (SimpleClass (RightModules A)) = 7 :=
  rank_of_gram A sep sup e7Induction e7Sections e7Sections_left e7_gram

theorem e8_gram (i j : Weight 28) :
    (e8Induction * e8Inductionᵀ) i j =
      ∑ a ∈ Finset.univ.filter (fun a : Weight 28 => a.val ∈ ({0,10,18,28} : Finset ℕ)),
        (fusion 28 j a i : ℤ) := by
  have e : Finset.univ.filter (fun a : Weight 28 => a.val ∈ ({0,10,18,28} : Finset ℕ)) = {0,10,18,28} := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,Fin.ext_iff,Fin.val_zero]
    rfl
  rw [e8Induction_gram,e,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]

theorem rank_e8 (A : SU2 28) [MonObj A] (sep : IsSeparableAlgebraObject A)
    (sup : ∀ a, Module.finrank ℂ (line 28 a ⟶ A) = if a.val ∈ ({0,10,18,28} : Finset ℕ) then 1 else 0) :
    Nat.card (SimpleClass (RightModules A)) = 8 :=
  rank_of_gram A sep sup e8Induction e8Sections e8Sections_left e8_gram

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

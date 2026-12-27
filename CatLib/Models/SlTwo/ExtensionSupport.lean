/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:53:29 +08:00
-/
module

public import CatLib.Models.SlTwo.CategoricalADE
public import CatLib.FusionCategory.LocalModuleInvariant

/-! # Vacuum supports of connected étale SU(2) algebras

A Gram invariant cannot have a nonzero off-diagonal entry in a row with
zero diagonal. This excludes the odd D and E₇ matrices and leaves just
the four possible types of vacuum supports.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The vacuum block as a set of highest weights. -/
def ExtensionSupport (k : ℕ) (s : Finset ℕ) : Prop :=
  s = {0} ∨ (4 ≤ k ∧ 4 ∣ k ∧ s = {0,k}) ∨
    (k = 10 ∧ s = {0,6}) ∨ (k = 28 ∧ s = {0,10,18,28})

theorem ADE.extensionSupport {k : ℕ} {Z : Matrix (Weight k) (Weight k) ℂ}
    (h : ADE k Z) (zero : ∀ i, Z i i = 0 → ∀ j, Z i j = 0) :
    ∃ s, ExtensionSupport k s ∧ ∀ a, Z 0 a = if a.val ∈ s then 1 else 0 := by
  cases h with
  | A k =>
    refine ⟨{0},.inl rfl,fun a => ?_⟩
    simp only [Matrix.one_apply,Fin.ext_iff,Fin.val_zero,Finset.mem_singleton,eq_comm (a:= (0:ℕ))]
  | D k hk even =>
    have div : 4 ∣ k := by
      by_contra ne
      let i : Weight k := ⟨1,by omega⟩
      let j : Weight k := ⟨k-1,by omega⟩
      have z : dSeriesMatrix k i i = 0 := by
        simp [dSeriesMatrix,ne,i,show 1+1 ≠ k by omega]
      have hz := zero i z j
      simp [dSeriesMatrix,ne,i,j,show 1+(k-1) = k by omega] at hz
    refine ⟨{0,k},.inr (.inl ⟨hk,div,rfl⟩),fun a => ?_⟩
    simp only [dSeriesMatrix,Matrix.of_apply,ite_eq_left div,Fin.val_zero,show Even (0:ℕ) by decide,
      true_and,zero_add,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
    simp only [Nat.even_iff]
    split_ifs <;> norm_num <;> omega
  | E6 =>
    refine ⟨{0,6},.inr (.inr (.inl ⟨rfl,rfl⟩)),fun a => ?_⟩
    simp [exceptionalE6,Matrix.vecMulVec,labelVector]
  | E7 =>
    have z : exceptionalE7 2 2 = 0 := by
      norm_num [exceptionalE7,Matrix.vecMulVec,labelVector]
    have hz := zero 2 z 8
    norm_num [exceptionalE7,Matrix.vecMulVec,labelVector] at hz
  | E8 =>
    refine ⟨{0,10,18,28},.inr (.inr (.inr ⟨rfl,rfl⟩)),fun a => ?_⟩
    simp [exceptionalE8,Matrix.vecMulVec,labelVector]

namespace SU2
variable {k : ℕ} (A : SU2 k) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (ht : (RibbonCategory.ribbon (C:=SU2 k)).θ.hom.app A = 𝟙 A)

include h ht in
/-- Each allowed simple occurs once and all other multiplicities vanish. -/
theorem extension_support :
    ∃ s, ExtensionSupport k s ∧ ∀ a, Module.finrank ℂ (line k a ⟶ A) =
      if a.val ∈ s then 1 else 0 := by
  let := LocalModules.braidedFusion ℂ A h
  let := (LocalModules.braidedFusion ℂ A h).rigid
  let := SimpleClass.fintype ℂ (SU2 k)
  let := SimpleClass.fintype ℂ (LocalModules A)
  let Z := LocalModules.extensionMatrix ℂ A
  have inv := LocalModules.extensionMatrix_invariant ℂ A _ ht h
  have ade := (invariant_iff_ade k Z).mp inv
  obtain ⟨s,supp,eq⟩ := ade.extensionSupport (by
    intro i hz j
    exact branchGram_zero (B:=LocalModules.branchMatrixOver ℂ A) (fun l p => ⟨_,rfl⟩)
      (labels k i) hz (labels k j))
  refine ⟨s,supp,fun a => ?_⟩
  have v := eq a
  rw [Matrix.submatrix_apply,label_zero] at v
  have vm := (LocalModules.extensionMatrix_unit ℂ A h (labels k a)).symm.trans v
  have e : Module.finrank ℂ ((labels k a).rep ⟶ A) = Module.finrank ℂ (line k a ⟶ A) :=
    (Linear.homCongr ℂ (SimpleClass.repOfIso (line k a)) (Iso.refl A)).finrank_eq
  rw [e] at vm
  split_ifs at vm ⊢ <;> exact_mod_cast vm

end SU2
end CatLib.SlTwo

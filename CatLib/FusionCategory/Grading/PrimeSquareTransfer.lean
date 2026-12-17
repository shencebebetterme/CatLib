/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:14:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimePowerDescent
public import CatLib.FusionCategory.Grading.DimensionFour
public import CatLib.Models.Ising.TambaraYamagami
public import CatLib.Models.TambaraYamagami.ClassificationTheorem
public import CatLib.Models.TambaraYamagami.IsingParameter

/-! # Prime-square classification in characteristic zero (EGNO 9.14.9)

The complex model determines the fusion table in the nonpointed case.
Apply the Tambara–Yamagami classification to the original category over
its given field. The two Ising associators are indexed by the two values
of the normalized scalar attached to primitive eighth roots.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory TambaraYamagami
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [CategoryTheory.Category.{0} C] [FusionCategory k C]

/-- The only squared simple dimensions in prime-square dimension are 1 and p. -/
theorem simple_sq_of_prime_square_of_charZero {p : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p^2 : ℕ) : ℝ)) (i : SimpleClass C) :
    fusionFPDim k i.rep ^ 2 = 1 ∨ fusionFPDim k i.rep ^ 2 = (p : ℝ) := by
  obtain ⟨D,c,f,e,_,fp,eq,_⟩ := FusionCategory.exists_complex_simpleClasses k C
  let := SimpleClass.fintype k C
  let := Fintype.ofEquiv _ e
  rw [fp]
  exact simple_sq_of_prime_square hp (eq.symm.trans dim) (e i)

theorem pointed_of_odd_prime_square_of_charZero {p : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p^2 : ℕ) : ℝ)) (odd : Odd p) :
    IsPointedTensorCategory (C := C) := by
  obtain ⟨D,c,f,e,_,_,eq,pointed⟩ := FusionCategory.exists_complex_simpleClasses k C
  let := SimpleClass.fintype k C
  let := Fintype.ofEquiv _ e
  exact pointed.mpr (pointed_of_odd_prime_square hp (eq.symm.trans dim) odd)

private def spinLabels : Fin 3 ≃ Label (ZMod 2) :=
  (Equiv.swap 1 2).trans Ising.tambaraYamagamiLabels

private theorem spinTable : ∀ a b c : Fin 3, RankThree.table .ising a b c =
    fusion (spinLabels a) (spinLabels b) (spinLabels c) := by decide +kernel

/-- A nonpointed category of dimension four has the Ising fusion rules.
The numbering uses the group of order two and one extra label for spin. -/
theorem isingTable_of_four_nonpointed (dim : fusionGlobalFPDim (C := C) k = 4)
    (nonpointed : ¬ IsPointedTensorCategory (C := C)) :
    ∃ e : Label (ZMod 2) ≃ SimpleClass C, ∀ a b c,
      fusionMultiplicity k (e a).rep (e b).rep (e c).rep = fusion a b c := by
  obtain ⟨D,c,f,t,mult,_,eq,pointed⟩ := FusionCategory.exists_complex_simpleClasses k C
  let := SimpleClass.fintype k C
  let := Fintype.ofEquiv _ t
  obtain ⟨Q⟩ := isingBasedRing_of_four_nonpointed (eq.symm.trans dim) (mt pointed.mpr nonpointed)
  obtain ⟨n,_,table⟩ := RankThree.model_numbering Q
  refine ⟨(spinLabels.symm.trans n).trans t.symm,fun a b c => ?_⟩
  rw [mult]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  change categoryTable ℂ n (spinLabels.symm a) (spinLabels.symm b) (spinLabels.symm c) = _
  rw [table,spinTable,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- EGNO 9.14.9. The equivalence is k-linear and strong monoidal. -/
theorem prime_square_classification_of_charZero {p : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p^2 : ℕ) : ℝ)) :
    IsPointedTensorCategory (C := C) ∨
      (p = 2 ∧ ∃ (q : k) (hq : IsPrimitiveRoot q 8)
        (E : C ≌ TambaraYamagami.Category (isingPairing k) (isingTau q hq)),
        Nonempty E.functor.Monoidal ∧ E.functor.Linear k) := by
  by_cases pointed : IsPointedTensorCategory (C := C)
  · exact Or.inl pointed
  rcases hp.eq_two_or_odd' with two | odd
  · subst p
    norm_num at dim
    obtain ⟨e,h⟩ := isingTable_of_four_nonpointed k dim pointed
    obtain ⟨χ,τ,params,E,mono,lin⟩ := TambaraYamagami.classification k e h
    obtain rfl := eq_isingPairing χ
    have norm : 2 * τ ^ 2 = 1 := by simpa using params.card_mul_sq
    obtain ⟨q,hq,rfl⟩ := exists_isingTau τ norm
    exact Or.inr ⟨rfl,q,hq,E,mono,lin⟩
  · exact (pointed (pointed_of_odd_prime_square_of_charZero k hp dim odd)).elim

end CatLib.FusionGrading

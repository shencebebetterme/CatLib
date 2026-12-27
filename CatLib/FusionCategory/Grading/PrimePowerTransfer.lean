/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:09:27 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.NumberFieldForm
public import CatLib.FusionCategory.Finiteness.CountableForm
public import CatLib.FusionCategory.Grading.PrimePowerComplex
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Pointed.Rank

/-! # Cyclic gradings over arbitrary algebraically closed fields of characteristic zero

The class equation argument of EGNO 9.14.1 applies to a complex model of
the category. A faithful grading is determined by the multiplication table,
so it transfers back along the identification of simples from EGNO 9.1.8.
We then classify the original category in prime dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C]

/-- Simultaneous transfer of the multiplicities, FP dimensions and
pointedness of a fusion category to a complex model. -/
theorem FusionCategory.exists_complex_simpleClasses (C : Type*) [Category* C]
    [FusionCategory k C] :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory ℂ D)
      (e : SimpleClass C ≃ SimpleClass D),
      (∀ i j l : SimpleClass C, fusionMultiplicity k i.rep j.rep l.rep =
        fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep) ∧
      (∀ i : SimpleClass C, fusionFPDim k i.rep = fusionFPDim ℂ (e i).rep) ∧
      fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) ℂ ∧
      (IsPointedTensorCategory (C := C) ↔ IsPointedTensorCategory (C := D)) := by
  let := SimpleClass.fintype k C
  let a := (Fintype.equivFin (SimpleClass C)).symm
  obtain ⟨L,_,_,_,B,_,_,b',eq'⟩ := exists_small_field_table k a
  obtain ⟨D,c,f,b,h⟩ := exists_complex_categoryTable L b'
  have eq := eq'.trans h
  let := Fintype.ofEquiv _ b
  let e := a.symm.trans b
  have dim := (categoryTable_globalFPDim k a).symm.trans
    ((congrArg FusionTable.globalFPDim eq).trans (categoryTable_globalFPDim ℂ b))
  refine ⟨D,c,f,e,?_,?_,dim,?_⟩
  · intro i j l
    simp only [e,Equiv.trans_apply]
    simpa only [categoryTable,Equiv.apply_symm_apply] using
      congrFun (congrFun (congrFun eq (a.symm i)) (a.symm j)) (a.symm l)
  · intro i
    simpa only [e,Equiv.trans_apply,Equiv.apply_symm_apply] using
      (categoryTable_fpDim k a (a.symm i)).symm.trans
        ((congrArg (fun t => FusionTable.fpDim t (a.symm i)) eq).trans
          (categoryTable_fpDim ℂ b (a.symm i)))
  · rw [pointed_iff_globalFPDim_eq_rank k,pointed_iff_globalFPDim_eq_rank ℂ,
      Fintype.card_congr e,dim]

namespace FusionGrading
variable [Fintype (SimpleClass C)]

/-- EGNO 9.14.1, with no choice of embedding of the ground field in ℂ. -/
theorem exists_prime_grading_of_charZero {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (dim : fusionGlobalFPDim (C := C) k = ((p^n : ℕ) : ℝ)) :
    ∃ q : FusionGrading k C (Multiplicative (ZMod p)), Function.Surjective q.degree := by
  obtain ⟨D,c,f,e,mult,_,eq,_⟩ := FusionCategory.exists_complex_simpleClasses k C
  let := Fintype.ofEquiv _ e
  obtain ⟨d,faithful⟩ := exists_prime_grading hp hn (eq.symm.trans dim)
  refine ⟨⟨d.degree ∘ e,?_⟩,faithful.comp e.surjective⟩
  intro i j l h
  apply d.mul_degree
  have eq' : (fusionPositiveBasis k).coeff i j l =
      (fusionPositiveBasis ℂ).coeff (e i) (e j) (e l) :=
    (fusionClassBasis_mul_coeff k i j l).trans ((congrArg Nat.cast (mult i j l)).trans
      (fusionClassBasis_mul_coeff ℂ (e i) (e j) (e l)).symm)
  exact eq' ▸ h

theorem pointed_of_prime_globalFPDim_of_charZero {p : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) k = (p : ℝ)) : IsPointedTensorCategory (C := C) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,h⟩ := exists_prime_grading_of_charZero k (C := C) hp
    (n := 1) one_ne_zero (by simpa using dim)
  exact (bijective_and_pointed k d h (by simpa using dim)).2

end FusionGrading

/-- EGNO 9.14.5. The cocycle and the tensor equivalence are both defined
over the given field. -/
theorem PointedFusionCategory.primePresentation_of_charZero (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{0} C]
    [FusionCategory k C] {p : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) k = (p : ℝ)) :
    ∃ (ω : Multiplicative (ZMod p) → Multiplicative (ZMod p) → Multiplicative (ZMod p) → kˣ)
      (hω : IsAssociatorCocycle ω) (E : TwistedGradedVec ω hω ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  let : Fact p.Prime := ⟨hp⟩
  let := SimpleClass.fintype k C
  obtain ⟨d,h⟩ := FusionGrading.exists_prime_grading_of_charZero k (C := C) hp
    (n := 1) one_ne_zero (by simpa using dim)
  obtain ⟨ω,hω,E,lin,mon,_⟩ := FusionGrading.exists_twistedEquivalence k d h (by simpa using dim)
  exact ⟨ω,hω,E,lin,mon⟩

end CatLib

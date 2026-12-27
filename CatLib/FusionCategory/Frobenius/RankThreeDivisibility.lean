/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:49:47 +08:00
-/
module

public import CatLib.Classification.RankThree.Classification
public import CatLib.FusionCategory.Frobenius.Statements
public import CatLib.FusionCategory.Frobenius.TowerObstruction

/-! # Frobenius divisibility in rank three

The classification supplies a spherical character and a list of possible tables.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter RankThree CharacterProjector
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private theorem rankThreeQuotient (a : Model) (d : Fin 3 → ℂ)
    (nz : ∀ i, d i ≠ 0) (integ : ∀ i, IsIntegral ℤ (d i))
    (h : ∀ i j, d i * d j = ∑ k, (table a i j k : ℂ) * d k) (i : Fin 3) :
    IsIntegral ℤ ((∑ j, d j ^ 2) / d i) := by
  let D := ∑ j, d j ^ 2
  have intD : IsIntegral ℤ D := IsIntegral.sum _ fun j _ => (integ j).pow 2
  have unit : d 0 = 1 := by
    apply mul_right_cancel₀ (nz 0)
    rw [one_mul]
    have e := h 0 0
    cases a <;> simpa [Fin.sum_univ_three,table,selfDualTable,pointedTable, FusionTable.ofAdd] using e
  have inv (j : Fin 3) (u : ℂ) (hu : IsIntegral ℤ u) (eq : d j * u = 1) :
      IsIntegral ℤ (D / d j) := by
    rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_right eq]
    exact intD.mul hu
  have near (m : ℕ) (xx : d 1*d 1 = 1 + m*d 1 + d 2) (xy : d 1*d 2 = d 1) :
      IsIntegral ℤ (D / d i) := by
    have y : d 2 = 1 := mul_left_cancel₀ (nz 1) (xy.trans (mul_one _).symm)
    fin_cases i
    · simpa [unit] using intD
    · have q : D / d 1 = d 1 + d 1 - m := by
        apply (div_eq_iff (nz 1)).mpr
        rw [show D = _ from Fin.sum_univ_three (fun j => d j ^ 2),unit,y]
        rw [y] at xx
        linear_combination -xx
      exact q.symm ▸ (((integ 1).add (integ 1)).sub (isIntegral_natCast m))
    · simpa [y] using intD
  have xx := h 1 1
  have xy := h 1 2
  have yy := h 2 2
  have triv : IsIntegral ℤ (D / d 0) := by rw [unit,div_one]; exact intD
  change IsIntegral ℤ (D / d i)
  cases a with
  | pointed =>
    have e : d 1 * d 2 = 1 := by
      simpa [Fin.sum_univ_three,table,pointedTable, FusionTable.ofAdd,unit] using xy
    fin_cases i
    · exact triv
    · exact inv 1 _ (integ 2) e
    · exact inv 2 _ (integ 1) ((mul_comm ..).trans e)
  | ising => apply near 0 <;> simp_all [table,selfDualTable,Fin.sum_univ_three]
  | repS3 => apply near 1 <;> simp_all [table,selfDualTable,Fin.sum_univ_three]
  | evenE6 => apply near 2 <;> simp_all [table,selfDualTable,Fin.sum_univ_three]
  | evenSU2Five =>
    simp [table,selfDualTable,Fin.sum_univ_three,unit] at xx xy yy
    fin_cases i
    · exact triv
    · apply inv 1 _ ((integ 1).sub (integ 2))
      linear_combination xx - xy
    · apply inv 2 _ ((isIntegral_one.sub (integ 1)).add (integ 2))
      linear_combination yy - xy

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem rankThreePresentation (hr : Fintype.card (SimpleClass C) = 3) :
    ∃ (a : Model) (e : Fin 3 ≃ SimpleClass C), categoryTable ℂ e = table a := by
  let l := (Fintype.equivFinOfCardEq hr).symm
  let f := (Equiv.swap 0 (l.symm (fusionUnitClass ℂ))).trans l
  have hf : f 0 = fusionUnitClass ℂ := by simp [f]
  obtain ⟨a,g,h⟩ := category_classification f hf
  refine ⟨a,g.symm.trans f,?_⟩
  funext i j k
  exact (h (g.symm i) (g.symm j) (g.symm k)).trans (by simp)

/-- Rank three requires neither a braiding nor pseudo-unitarity. -/
theorem divisibility_of_rank_three (hr : Fintype.card (SimpleClass C) = 3) :
    Divisibility C := by
  obtain ⟨a,e,he⟩ := rankThreePresentation hr
  obtain ⟨p,hp⟩ := category_admits_spherical hr
  apply (divisibility_iff_spherical p hp).mpr
  intro X _
  let d (i : Fin 3) := pivotalDimension ℂ p (e i).rep
  have prod (i j : Fin 3) : d i * d j = ∑ k, (table a i j k : ℂ) * d k := by
    rw [← he]
    have h := congrArg (pivotalCharacter p) (categoryTable_grothendieck_mul ℂ e i j)
    simpa [d,zsmul_eq_mul] using h
  obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of X)
  have dim : d i = pivotalDimension ℂ p X := by
    unfold d
    rw [hi]
    exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
      (pivotalDimension_iso p (SimpleClass.repOfIso X))
  rw [← e.sum_comp (fun i => pivotalDimension ℂ p i.rep ^ 2),← dim]
  exact rankThreeQuotient a d (fun j => simple_quantumDimension_ne_zero ℂ (X := (e j).rep) (p.iso.app (e j).rep))
    (fun j => pivotalDimension_isIntegral ℂ p _) prod i

theorem Tower.Obstruction.excluded (e : Fin 3 ≃ SimpleClass C) :
    categoryTable ℂ e ≠ Tower.Obstruction.table := by
  intro h
  obtain ⟨a,f,hf⟩ := rankThreePresentation (C := C) (by simpa using (Fintype.card_congr e).symm)
  have iso : Tower.Obstruction.table.Isomorphic (RankThree.table a) := by
    rw [← h,← hf]
    exact ⟨e.trans f.symm,fun i j k => by simp [categoryTable]⟩
  have no : ∀ a, Tower.Obstruction.table.normSq ≠ (RankThree.table a).normSq := by decide
  exact no a iso.normSq_eq

end CatLib.Frobenius

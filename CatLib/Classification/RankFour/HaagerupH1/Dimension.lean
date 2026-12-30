/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:20:36 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Recognition
public import CatLib.Classification.RankFour.Sphericality
public import CatLib.FusionCategory.Grothendieck.FullSquare
public import CatLib.FusionCategory.Grothendieck.TablePivotal
public import CatLib.Modular.SplitCriterion

/-! # Dimensions of the four Haagerup simples -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open FusionTable TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "L" => Model.haagerupH1.table_laws
variable (P : Realization ℂ L)

open FusionCenter
local notation "T" => Model.haagerupH1.table

theorem unique_pivot : Subsingleton (PivotalStructure P.C) :=
  categoryTable_unique_pivot ℂ P.labels P.table_eq 3 (by decide +kernel)

theorem spherical : ∃! p : PivotalStructure P.C, p.IsSpherical := by
  obtain ⟨p,t⟩ := spherical_of_rank_four ((Nat.card_congr P.labels.symm).trans (Nat.card_fin 4))
  exact ⟨p,t,fun _ _ => (unique_pivot P).elim _ _⟩

def parameter : Parameter := ⟨loopScalar P,loopScalar_sq P⟩

private theorem values (q : Parameter) {x y z : ℂ}
    (s : q.a ^ 2 = x * x)
    (u : x*x = 1+z) (v : x*y = y+z) (w : x*z = x+y+z) :
    x = q.a ∧ y = q.b ∧ z = q.c := by
  have nx : x ≠ 0 := fun e => (pow_ne_zero 2 q.a_ne) (s.trans (by rw [e,mul_zero]))
  have oz : z = q.a + 2 := by linear_combination q.sq - s - u
  rw [oz] at v w
  have e : x = q.a := by
    apply mul_left_cancel₀ nx
    apply mul_left_cancel₀ q.b_ne
    unfold Parameter.b
    linear_combination (x-1)*w + v - x*q.sq
  subst x
  exact ⟨rfl,by unfold Parameter.b; linear_combination q.sq - w,oz⟩

/-- The sign ambiguity in the square of the norm is removed by fusion. -/
theorem pivotal_labels (p : PivotalStructure P.C) (i : Vertex) :
    pivotalDimension ℂ p (line P i) = (parameter P).d i := by
  have unit : pivotalDimension ℂ p (P.labels 0).rep = 1 := by
    rw [(Model.haagerupH1.table_laws.simple_labels ℂ P.labels P.table_eq).1]
    exact pivotalDimension_unit_class ℂ p
  have s := pairingNorm_eq ℂ (pairing P) (pairing P) (p.iso.app (line P 1))
  have d : pivotalDimension ℂ p (line P 1) = pivotalDimension ℂ p ((line P 1)ᘁ : P.C) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := P.C)).symm
      (pivotalDimension_iso p (rightDualIso (pairing P) (HasRightDual.exact (X := line P 1))))
  rw [pairingNorm,squaredNorm_pivotal,← d,← pow_two] at s
  have a := categoryTable_pivotal ℂ p P.labels 1 1
  have b := categoryTable_pivotal ℂ p P.labels 1 2
  have c := categoryTable_pivotal ℂ p P.labels 1 3
  simp only [P.table_eq,Fin.sum_univ_four,Model.table,selfDualTable,Matrix.cons_val,
    Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,zero_add,add_zero,unit] at a b c
  obtain ⟨x,y,z⟩ := values (parameter P) s a b c
  fin_cases i
  · exact unit
  · exact x
  · exact y
  · exact z

theorem global_dimension :
    TensorCategory.globalDim ℂ P.C = 15 + 9 * loopScalar P := by
  obtain ⟨p,t,_⟩ := spherical P
  let := Fintype.ofEquiv _ P.labels
  rw [FusionCategory.intrinsicDim_eq ℂ P.C (fun i => p.iso.app i.rep),
    spherical_dimension_sum ℂ p t,← P.labels.sum_comp]
  change ∑ i : Vertex, pivotalDimension ℂ p (line P i) ^ 2 = _
  simp only [pivotal_labels,Fin.sum_univ_four]
  change 1 ^ 2 + loopScalar P ^ 2 + (loopScalar P + 1) ^ 2 + (loopScalar P + 2) ^ 2 = _
  linear_combination 3 * loopScalar_sq P

theorem same_dimension_iff (Q : Realization ℂ L) :
    TensorCategory.globalDim ℂ P.C = TensorCategory.globalDim ℂ Q.C ↔
      IsTensorEquivalent ℂ P.C Q.C := by
  rw [global_dimension,global_dimension,add_right_inj,← loopScalar_eq_iff]
  exact mul_right_inj' (by norm_num)

end CatLib.RankFour.HaagerupH1

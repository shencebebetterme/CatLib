/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:48:30 +08:00
-/
module

public import CatLib.Classification.RankFour.Sphericality
public import CatLib.Models.RankFour.Invariants
public import CatLib.FusionCategory.Frobenius.Statements
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionCategory.Grothendieck.TablePivotal

/-! # Rank-four tensor autoequivalences moving a simple class

A tensor autoequivalence preserves the length of the square, the trace of
the fusion matrix and the squared norm. In a Fibonacci product of intrinsic
dimension five, the two labels of equal square length have distinct norms.
Consequently moving a simple class rules out the exceptional branch of the
rank-four dimension dichotomy.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  (F : C ⥤ C) [F.IsEquivalence] [F.Monoidal] [F.Linear ℂ] [F.Additive]

/-- Three based-ring quantities invariant under a permutation of the basis. -/
def Model.labelData (m : Model) (i : Fin 4) : ℕ × ℕ × ℕ :=
  (m.table i i i, ∑ j, m.table i i j, ∑ j, m.table i j j)

/-- Identify a pair of labels exchanged or moved by a tensor
autoequivalence, including the actual isomorphism in the category. -/
theorem moved_pair {m : Model} {e : Fin 4 ≃ SimpleClass C} (table : categoryTable ℂ e = m.table)
    {x : SimpleClass C} (moved : ¬ Nonempty (F.obj x.rep ≅ x.rep)) :
    ∃ i j : Fin 4, i ≠ j ∧ m.labelData i = m.labelData j ∧
      Nonempty ((e j).rep ≅ F.obj (e i).rep) := by
  let E := SimpleClass.equivOfEquivalence F.asEquivalence
  let π := (e.trans E).trans e.symm
  have eq (i : Fin 4) : e (π i) = E (e i) := e.apply_symm_apply _
  have val (i j l) : m.table i j l = m.table (π i) (π j) (π l) := by
    rw [← table]
    unfold categoryTable
    rw [eq,eq,eq]
    exact ((fusionMultiplicity_congr ℂ (SimpleClass.mapRepIso F (e i))
      (SimpleClass.mapRepIso F (e j)) (SimpleClass.mapRepIso F (e l))).trans
        (fusionMultiplicity_map ℂ F _ _ _)).symm
  obtain ⟨i,rfl⟩ := e.surjective x
  have iso : (e (π i)).rep ≅ F.obj (e i).rep :=
    eqToIso (congrArg SimpleClass.rep (eq i)) ≪≫ SimpleClass.mapRepIso F _
  refine ⟨i,π i,fun h => moved ⟨iso.symm ≪≫ eqToIso (congrArg (fun j => (e j).rep) h.symm)⟩,
    ?_,⟨iso⟩⟩
  exact Prod.ext (val i i i) (Prod.ext (Fintype.sum_equiv π _ _ fun j => val i i j)
    (Fintype.sum_equiv π (fun j => m.table i j j) (fun j => m.table (π i) j j)
      fun j => val i j j))

private theorem fibonacci_moved {i j : Fin 4} (ne : i ≠ j)
    (same : Model.fibonacciSquared.labelData i = Model.fibonacciSquared.labelData j) :
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  exact (by decide +kernel : ∀ i j : Fin 4, i ≠ j →
    Model.fibonacciSquared.labelData i = Model.fibonacciSquared.labelData j →
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) i j ne same

/-- No linear tensor autoequivalence of the mixed Fibonacci product
can act nontrivially on simple classes. -/
theorem fixes_fibonacci_of_dim_five
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (fib : Model.fibonacciSquared.Represents C) (five : categoricalDimOfIso ℂ s = 5)
    (x : SimpleClass C) : Nonempty (F.obj x.rep ≅ x.rep) := by
  by_contra moved
  obtain ⟨e,h⟩ := fib.numbering
  let := Fintype.ofEquiv (Fin 4) e
  obtain ⟨i,j,ne,same,⟨iso⟩⟩ := moved_pair F h moved
  let := simple_obj F (e i).rep
  let f := p.iso.app (F.obj (e i).rep)
  have norm : squaredNormOfIso ℂ (s (e j)) = squaredNormOfIso ℂ (s (e i)) :=
    (squaredNormOfIso_congr ℂ iso _ f).trans (squaredNormOfIso_map ℂ F _ f)
  rw [Frobenius.squaredNorm_eq_pivotal_sq p hs,Frobenius.squaredNorm_eq_pivotal_sq p hs] at norm
  let z (i : Fin 4) := pivotalDimension ℂ p (e i).rep
  have pair : z 1 ^ 2 = z 2 ^ 2 := by
    rcases fibonacci_moved ne same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact norm.symm
    · exact norm
  have unit : z 0 = 1 := by
    dsimp only [z]
    rw [(Model.fibonacciSquared.table_laws.simple_labels ℂ e h).1]
    exact pivotalDimension_unit_class ℂ p
  have mul (a b : Fin 4) : z a * z b = ∑ l, (Model.fibonacciSquared.table a b l : ℂ) * z l := by
    rw [← h]
    exact categoryTable_pivotal ℂ p e a b
  have sq₁ := mul 1 1
  have prod := mul 1 2
  norm_num [Model.table,selfDualTable,Fin.sum_univ_four,unit] at sq₁ prod
  rw [intrinsic_eq_spherical s p hs,← e.sum_comp,Fin.sum_univ_four] at five
  change z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 5 at five
  rw [unit,←prod,mul_pow,←pair] at five
  have zero : z 1 = 0 := by
    linear_combination (five - (z 1 ^ 2 + z 1 + 4) * sq₁) / 5
  rw [zero] at sq₁
  norm_num at sq₁

/-- Moving any simple class forces one Galois conjugate of the intrinsic
dimension to equal the Frobenius–Perron dimension. -/
theorem conjugate_dimension_of_moved (rank : Nat.card (SimpleClass C) = 4)
    {x : SimpleClass C} (moved : ¬ Nonempty (F.obj x.rep ≅ x.rep))
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (categoricalDimOfIso ℂ s) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  obtain ⟨⟨p,hp⟩,ok|⟨five,fib,_⟩⟩ := dimension_dichotomy_of_rank_four rank s
  · exact ok
  exact (moved (fixes_fibonacci_of_dim_five F s p hp fib five x)).elim

end CatLib.RankFour

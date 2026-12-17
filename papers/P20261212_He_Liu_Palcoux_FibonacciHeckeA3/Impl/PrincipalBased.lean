/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.PrincipalRing
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.PrincipalIndex
public import CatLib.FusionRing.Table.CodegreeMatrix

/-! # The exceptional based ring from the principal graph alone

In the numbering of the exceptional table, label 1 is the depth-two
object. Its right multiplication follows from the incidence Gram.
Dimensions, self-duality at depth two and noncommutativity determine
duality. These data force the other six columns by linear equations.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Principal
open CategoryTheory MonoidalCategory
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {A : FusionModel.{0,0,0} ℂ} (P : Principal A)

/-- Send the label in the exceptional table to the even principal vertex. -/
def vertex : Equiv.Perm (Fin 7) where
  toFun := ![0,2,3,5,6,4,1]
  invFun := ![0,6,1,2,5,3,4]
  left_inv := by intro i; revert i; decide
  right_inv := by intro i; revert i; decide

/-- The simple numbering exhibited by the principal graph. -/
def labels : Fin 7 ≃ SimpleClass A.carrier := vertex.trans P.e

theorem labels_unit : P.labels 0 = fusionUnitClass ℂ := P.unit

theorem labels_dims : Row.r2.Realizes P.labels := by
  intro i
  change fusionFPDim ℂ (P.e (vertex i)).rep = _
  rw [P.dim]
  change Fin 7 at i
  fin_cases i <;> norm_num [vertex,weights,Row.dim,Row.a,Row.b]

theorem depth_two (i k : Fin 7) :
    categoryTable ℂ P.labels i 1 k = HeckeCenter.Exceptional.based i 1 k := by
  have e := (show ∀ x y, B (vertex x) (vertex y) =
      (HeckeCenter.Exceptional.based x 1 y : ℤ) by decide +kernel) i k
  exact Int.ofNat_injective ((P.column (vertex i) (vertex k)).trans e)

private theorem some_asymmetry :
    ¬ ∀ i j k, categoryTable ℂ P.labels i j k = categoryTable ℂ P.labels j i k := by
  let := SimpleClass.fintype ℂ A.carrier
  intro comm
  apply P.noncommuting
  change GrothendieckRing.of (P.labels 2).rep * GrothendieckRing.of (P.labels 4).rep =
    GrothendieckRing.of (P.labels 4).rep * GrothendieckRing.of (P.labels 2).rep
  rw [categoryTable_grothendieck_mul ℂ P.labels,categoryTable_grothendieck_mul ℂ P.labels]
  exact Finset.sum_congr rfl fun k _ => by rw [comm 2 4 k]

private theorem determine_dual {t : FusionTable 7} {d : Fin 7 → Fin 7}
    (h : t.Laws 0 d) (self : t 1 1 0 = 1) (dims : ∀ i, Row.r2.dim (d i) = Row.r2.dim i)
    (nc : ¬ ∀ i j k, t i j k = t j i k) : d = HeckeCenter.Exceptional.dual := by
  have one : d 1 = 1 := by
    rw [h.coeff_unit] at self
    split at self <;> first | assumption | contradiction
  have equal (i : Fin 7) :
      d i = i ∨ (d i = 1 ∧ i = 2) ∨ (d i = 2 ∧ i = 1) ∨
        (d i = 3 ∧ i = 4) ∨ (d i = 4 ∧ i = 3) := by
    have u := GoldenRatio.coeff_nat (dims i)
    exact (show ∀ i j : Fin 7, Row.r2.a j = Row.r2.a i ∧ Row.r2.b j = Row.r2.b i →
        j = i ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 1) ∨
          (j = 3 ∧ i = 4) ∨ (j = 4 ∧ i = 3) by decide +kernel) i (d i) u
  have inj := Function.Involutive.injective h.dual_involutive
  have two : d 2 ≠ d 1 := fun e => (by decide : (2 : Fin 7) ≠ 1) (inj e)
  have common (i : Fin 7) (ne : i ≠ 3) (ne' : i ≠ 4) : d i = i := by
    rcases equal i with e | ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact e
    · exact False.elim (two (e.trans one.symm))
    · exact one
    · exact False.elim (ne' rfl)
    · exact False.elim (ne rfl)
  have third : d 3 = 4 := by
    by_contra e
    have three := equal 3
    have four := equal 4
    have different : d 3 ≠ d 4 := fun u => (by decide : (3 : Fin 7) ≠ 4) (inj u)
    have all (i) : d i = i := by
      by_cases u : i = 3
      · subst i; omega
      by_cases w : i = 4
      · subst i; omega
      exact common i u w
    apply nc
    intro i j k
    simpa only [all] using h.dual_mul i j k
  have fourth : d 4 = 3 := by rw [← third,h.dual_involutive]
  funext i
  fin_cases i
  · exact common _ (by decide) (by decide)
  · exact one
  · exact common _ (by decide) (by decide)
  · exact third
  · exact fourth
  · exact common _ (by decide) (by decide)
  · exact common _ (by decide) (by decide)

theorem labels_table : categoryTable ℂ P.labels = HeckeCenter.Exceptional.based := by
  let := SimpleClass.fintype ℂ A.carrier
  have law := categoryTable_laws ℂ P.labels
  rw [← P.labels_unit,P.labels.symm_apply_apply] at law
  have d := determine_dual law (P.depth_two 1 0) (fun i => by
    have e := law.fpDim_dual i
    rw [categoryTable_fpDim,categoryTable_fpDim] at e
    exact (P.labels_dims _).symm.trans (e.trans (P.labels_dims _))) P.some_asymmetry
  rw [d] at law
  exact HeckeCenter.Exceptional.of_column law P.depth_two

include P in
/-- A numbered realization of the exceptional ring, with no hypothesis
on the center, pivotal structure or multiplication table. -/
theorem based : ∃ e : Fin 7 ≃ SimpleClass A.carrier, e 0 = fusionUnitClass ℂ ∧
    categoryTable ℂ e = HeckeCenter.Exceptional.based ∧ Row.r2.Realizes e :=
  ⟨P.labels,P.labels_unit,P.labels_table,P.labels_dims⟩

end CatLib.MoritaClassification.Principal

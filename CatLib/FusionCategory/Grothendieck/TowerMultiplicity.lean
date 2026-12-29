/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:35:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorLinkPowers
public import CatLib.FusionCategory.Grothendieck.TableLabels
import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # Tensor powers of numbered simples

The right fusion matrix computes the multiplicities of the left-associated
tower. They determine the dimensions of all morphism spaces between powers,
including those in two different towers. When the multiplicities at one
level distinguish the non-unit labels, even an unmarked tensor equivalence
identifying just those two objects has to preserve all labels.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory

variable {r : ℕ} {t : FusionTable r} {u x : Fin r} {d : Fin r → Fin r} {n : ℕ}

namespace FusionTable

/-- Counts of right multiplication paths from the unit label. -/
def powerMultiplicity (t : FusionTable r) (u x : Fin r) : ℕ → Fin r → ℕ
  | 0, i => if i = u then 1 else 0
  | m+1, i => ∑ j, powerMultiplicity t u x m j * t j x i

/-- One power distinguishes the labelled simples, allowing for the fact that
a tensor equivalence already identifies the units. -/
def PowerSeparates (t : FusionTable r) (u x : Fin r) (n : ℕ) : Prop :=
  ∀ i j, (i = u ↔ j = u) → t.powerMultiplicity u x n i = t.powerMultiplicity u x n j → i = j

end FusionTable

namespace TensorLink
open scoped Classical

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    {e : Fin r ≃ SimpleClass C} {f : Fin r ≃ SimpleClass D}
    (h : categoryTable k e = t) (h' : categoryTable k f = t)

include h in
/-- The fusion graph path count is the multiplicity in the actual tower. -/
theorem tower_multiplicity (l : t.Laws u d) (x : Fin r) (n : ℕ) (i : Fin r) :
    Module.finrank k ((e i).rep ⟶ tower (e x).rep n) = t.powerMultiplicity u x n i := by
  let := Fintype.ofEquiv (Fin r) e
  induction n generalizing i with
  | zero =>
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    rw [tower,finrank_hom_simple_simple k,← SimpleClass.of_eq_iff,SimpleClass.of_rep]
    change (if e i = fusionUnitClass k then 1 else 0) = _
    simp only [← (l.simple_labels k e h).1, Equiv.apply_eq_iff_eq, FusionTable.powerMultiplicity]
  | succ m ih =>
    change Module.finrank k ((e i).rep ⟶ (tensorRight (e x).rep).obj (tower (e x).rep m)) = _
    rw [hom_finrank_map_eq_sum_simples, ← e.sum_comp,FusionTable.powerMultiplicity]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ * categoryTable k e j x i = _
    rw [ih,h]

include h in
/-- The dimension pairing is the dot product of the multiplicity vectors. -/
theorem tower_hom_finrank (l : t.Laws u d) (x y : Fin r) (n m : ℕ) :
    Module.finrank k (tower (e x).rep n ⟶ tower (e y).rep m) =
      ∑ i, t.powerMultiplicity u y m i * t.powerMultiplicity u x n i := by
  let := Fintype.ofEquiv (Fin r) e
  have a := hom_finrank_map_eq_sum_simples k (𝟭 C) (tower (e x).rep n) (tower (e y).rep m)
  rw [← e.sum_comp] at a
  refine a.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg₂ (· * ·) (tower_multiplicity h l y m i)
    ((simple_hom_finrank_swap k (e i).rep _).symm.trans (tower_multiplicity h l x n i))

include h h'

/-- Hom dimensions agree across two realizations of a multiplication table. -/
theorem towers_hom_finrank_eq (x y : Fin r) (n m : ℕ) :
    Module.finrank k (tower (e x).rep n ⟶ tower (e y).rep m) =
    Module.finrank k (tower (f x).rep n ⟶ tower (f y).rep m) := by
  let := Fintype.ofEquiv (Fin r) e
  have l := categoryTable_laws k e
  rw [h] at l
  exact (tower_hom_finrank h l x y n m).trans (tower_hom_finrank h' l x y n m).symm

/-- Comparison on a single tower. -/
theorem tower_hom_finrank_eq (x : Fin r) (n m : ℕ) :
    Module.finrank k (tower (e x).rep n ⟶ tower (e x).rep m) =
    Module.finrank k (tower (f x).rep n ⟶ tower (f x).rep m) :=
  towers_hom_finrank_eq h h' x x n m

/-- In particular the tower algebras have the same dimension at every level. -/
theorem tower_end_finrank_eq (x : Fin r) (n : ℕ) :
    Module.finrank k (End (tower (e x).rep n)) =
    Module.finrank k (End (tower (f x).rep n)) := by
  rw [(End.linearEquiv (R := k) (X := tower (e x).rep n)).finrank_eq,
      (End.linearEquiv (R := k) (X := tower (f x).rep n)).finrank_eq]
  exact tower_hom_finrank_eq h h' x n n

/-- A power separating all non-unit labels rigidifies the numbering.
No choice of generators or coherence of the power isomorphism is needed. -/
theorem labels_of_tower (l : t.Laws u d) (sep : t.PowerSeparates u x n)
    (F : C ≌ D) (lin : F.functor.Linear k) (mon : Nonempty F.functor.Monoidal)
    (a : F.functor.obj (tower (e x).rep n) ≅ tower (f x).rep n)
    (i : Fin r) : SimpleClass.equivOfEquivalence F (e i) = f i := by
  let := Functor.additive_of_preserves_binary_products F.functor
  let := mon.some
  let g := e.trans (SimpleClass.equivOfEquivalence F)
  have hg : categoryTable k g = t := (categoryTable_of_equivalence F e).trans h
  let j := f.symm (g i)
  have hj : f j = g i := f.apply_symm_apply _
  have hu : i = u ↔ j = u := by
    rw [← g.injective.eq_iff,← f.injective.eq_iff,(l.simple_labels k g hg).1,
      (l.simple_labels k f h').1,hj]
  have w : Module.finrank k ((e i).rep ⟶ tower (e x).rep n) =
      Module.finrank k ((f j).rep ⟶ tower (f x).rep n) := by
    rw [hj]
    let m := LinearEquiv.ofBijective (F.functor.mapLinearMap k
      (X := (e i).rep) (Y := tower (e x).rep n)) ⟨F.functor.map_injective,F.functor.map_surjective⟩
    exact m.finrank_eq.trans
      (Linear.homCongr k (SimpleClass.mapRepIso F.functor (e i)).symm a).finrank_eq
  rw [tower_multiplicity h l,tower_multiplicity h' l] at w
  exact hj.symm.trans (congrArg f (sep i j hu w).symm)

end TensorLink
end CatLib

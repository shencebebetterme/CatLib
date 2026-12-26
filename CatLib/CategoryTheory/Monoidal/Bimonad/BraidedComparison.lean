/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:50:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Classification
public import CatLib.CategoryTheory.Monoidal.Bimonad.Adjunction

/-! # The quasitriangular monad of a braided monadic source -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

section
variable (e : C ≌ D) [e.functor.Monoidal] [BraidedCategory C]

@[instance_reducible]
def transported : BraidedCategory D :=
  letI := e.inverseMonoidal
  BraidedCategory.ofFullyFaithful e.inverse

@[instance_reducible]
def inverse_braided :
    letI := e.inverseMonoidal
    letI := transported e
    e.inverse.Braided := by
  letI := e.inverseMonoidal
  letI := transported e
  refine { braided := ?_ }
  intro X Y
  simp +instances [transported,BraidedCategory.ofFullyFaithful,BraidedCategory.ofFaithful]

@[instance_reducible]
def forward_braided :
    letI := transported e
    e.functor.Braided := by
  letI := transported e
  letI := e.inverseMonoidal
  letI := inverse_braided e
  letI : e.unitIso.hom.IsMonoidal := inferInstanceAs e.unit.IsMonoidal
  letI : (e.functor ⋙ e.inverse).LaxBraided := Functor.LaxBraided.ofNatIso e.unitIso
  refine { (inferInstance : e.functor.Monoidal) with braided := ?_ }
  intro X Y
  apply e.inverse.map_injective
  apply (cancel_epi (μ e.inverse (e.functor.obj X) (e.functor.obj Y))).mp
  simp only [Functor.map_comp,Functor.LaxBraided.braided_assoc]
  have h := Functor.LaxBraided.braided (F := e.functor ⋙ e.inverse) X Y
  change (_ ≫ e.inverse.map (μ e.functor X Y)) ≫ _ =
    _ ≫ _ ≫ e.inverse.map (μ e.functor Y X) at h
  simpa only [Category.assoc,Functor.comp_obj,Functor.comp_map] using h

end

variable [BraidedCategory D] {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U)
  [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal] [(Monad.comparison a).IsEquivalence]

@[instance_reducible]
def comparisonBraiding : BraidedCategory a.toMonad.Algebra :=
  letI : (Monad.comparison a).asEquivalence.functor.Monoidal := comparisonMonoidal a
  transported (Monad.comparison a).asEquivalence

def comparisonMatrix : RMatrix a.toMonad := RMatrix.ofBraiding (comparisonBraiding a)

theorem comparison_braiding : (comparisonMatrix a).braiding = comparisonBraiding a :=
  (RMatrix.classification a.toMonad).apply_symm_apply _

@[instance_reducible]
def comparisonBraided :
    letI := (comparisonMatrix a).braiding
    (Monad.comparison a).Braided := by
  -- Transport only the braiding equation. The monoidal constraints
  -- must still reduce to those of the comparison functor.
  letI := (comparisonMatrix a).braiding
  refine { (comparisonMonoidal a) with braided := ?_ }
  rw [comparison_braiding]
  let : (Monad.comparison a).asEquivalence.functor.Monoidal := comparisonMonoidal a
  exact (forward_braided (Monad.comparison a).asEquivalence).braided

end CatLib.Bimonad

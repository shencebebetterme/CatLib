/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:24:14 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.NumberedComponents
public import CatLib.Classification.RankTwo.FibonacciRule

/-! # Working on the two Fibonacci generators

For an additive linear functor out of a Fibonacci category it suffices
to prescribe comparison maps on the unit and the nonunit simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Numbering
open CategoryTheory MonoidalCategory Limits Semisimple
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] (N : Numbering C)
    [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- Test a morphism on the actual unit and nonunit simple. -/
theorem test {X : C} {Y : D} {a b : F.obj X ⟶ Y}
    (u : ∀ f : 𝟙_ C ⟶ X, F.map f ≫ a = F.map f ≫ b)
    (v : ∀ f : (N.label 1).rep ⟶ X, F.map f ≫ a = F.map f ≫ b) :
    a = b := by
  apply map_ext_simple F (IsMultifusionCategory.semisimple (k := ℂ) X)
  intro i f
  obtain ⟨i,rfl⟩ := N.label.surjective i
  fin_cases i
  · let e : (N.label 0).rep ≅ 𝟙_ C :=
      eqToIso (congrArg SimpleClass.rep N.unit) ≪≫ fusionUnitClassRepIso ℂ
    apply (cancel_epi (F.map e.inv)).mp
    simpa only [F.map_comp,Category.assoc] using u (e.inv ≫ f)
  · exact v f

variable [Linear ℂ D] [F.Linear ℂ] (G : C ⥤ D) [G.Additive] [G.Linear ℂ]

/-- Extend the prescribed isomorphisms, with the first comparison on
the actual tensor unit. -/
theorem extendIso (u : F.obj (𝟙_ C) ≅ G.obj (𝟙_ C))
    (v : F.obj (N.label 1).rep ≅ G.obj (N.label 1).rep) :
    ∃ e : F ≅ G, e.app (𝟙_ C) = u ∧ e.app (N.label 1).rep = v := by
  let V : Fin 2 → C := ![𝟙_ C,(N.label 1).rep]
  let r : ∀ i, (N.label i).rep ≅ V i := Fin.cases
    (eqToIso (congrArg SimpleClass.rep N.unit) ≪≫ fusionUnitClassRepIso ℂ)
    (Fin.cases (Iso.refl _) (fun i => Fin.elim0 i))
  let w : ∀ i, F.obj (V i) ≅ G.obj (V i) := Fin.cases u (Fin.cases v (fun i => Fin.elim0 i))
  obtain ⟨e,h⟩ := exists_iso_of_numbering ℂ (split_of_isAlgClosed _ ℂ)
    (IsMultifusionCategory.semisimple (k := ℂ)) F G N.label V r w
  exact ⟨e,h 0,h 1⟩

end CatLib.Fibonacci.Numbering

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:44:14 +08:00
-/
module

import CatLib.FusionCategory.Fermionic.SplitDetection
import CatLib.FusionCategory.SuperWitt.Simple.UnitaryFactors

/-! # Unitarizability, condensation and common centers -/

open CatLib CategoryTheory MonoidalCategory CondensableAlgebraClass GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

section
variable {C D : Type*} [Category.{0} C] [Category.{0} D] [FusionCategory ℂ C] [FusionCategory ℂ D]

example (e : HaveEquivalentCenters ℂ C D) (u : Nonempty (UnitaryModel C)) :
    Nonempty (UnitaryModel D) :=
  e.unitaryModel_iff.mp u

example [BraidedCategory C] (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ]
    (p : TensorFunctor.UnitCrossing F) (dom : IsDominant F) (u : Nonempty (UnitaryModel C)) :
    IsPseudoUnitary D :=
  (p.unitaryModel dom u).some.pseudoUnitary

example [BraidedCategory C] {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (u : Nonempty (UnitaryModel C)) :
    letI := h.1.1
    Nonempty (UnitaryModel (RightModules A)) ∧ Nonempty (UnitaryModel (LocalModules A)) :=
  ⟨RightModules.unitaryModel h u,LocalModules.unitaryModel h u⟩

end

section
variable (X Y : NondegenerateBraidedFusion ℂ)
    {A : X.C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A) (m : IsMax (of h))

include m in
example (e : X.wittClass = Y.wittClass) (u : Nonempty (UnitaryModel Y.C)) :
    Nonempty (UnitaryModel (X.localModel h).C) :=
  (X.wittClass_mem_unitarizable_iff_local h m).mp (e.symm ▸ Y.wittClass_mem_unitarizable u)

include m in
example (u : X.wittClass ∈ Witt.unitarizableSubgroup) :
    IsPseudoUnitary (X.localModel h).C :=
  (X.wittClass_mem_unitary_iff_local h m).mp (Witt.unitarizableSubgroup_le u)

end

section
open CatLib.SuperWitt

variable (X Y : Model ℂ) {A : X.C} [MonObj A] {B : Y.C} [MonObj B]
    (h : IsConnectedEtaleAlgebraObject ℂ A) (g : IsConnectedEtaleAlgebraObject ℂ B)
    (m : IsMax (of h)) (n : IsMax (of g))

include m n in
example (u : Nonempty (UnitaryModel X.C)) (v : Nonempty (UnitaryModel Y.C)) :
    letI := h.1.1
    letI := g.1.1
    Nonempty (LinearBraidedEquivalence ℂ (LocalModules A) (LocalModules B)) ↔
      ∃ (D : Type 1) (_ : Category.{0} D) (_ : UFC D) (T : Over ℂ D),
        Nonempty (Product X Y.reverse T.center) :=
  (class_eq_iff_local X Y h g m n).symm.trans (class_eq_iff_unitary_commonRelativeCenter u v)

include m in
example (x : WittGroup ℂ) (e : baseChange ℂ x = classOf X) :
    letI := h.1.1
    Nonempty (UnitaryModel (LocalModules A)) ↔ x ∈ Witt.unitarizableSubgroup :=
  (mem_unitarizable_iff_local X h m).symm.trans (by rw [← e,baseChange_mem_unitarizable_iff])

end

section
open CatLib.SuperWitt ClosedSimpleClasses
open scoped Classical
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable (X : Model ℂ) [Fintype (SimpleClass X.C)]
  (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C)
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C

include nt

-- Compare arbitrary subcategories, allowing either to miss the odd line.
example (S T : Sub) (a : S ⊓ P ≤ T ⊓ P) (b : factors X (S ⊔ E) ≤ factors X (T ⊔ E)) :
    S ≤ T := (fullFactorOrder X nt).le_iff_le.mp ⟨a,b⟩

example (S : Sub) (n : ¬ E ≤ S) :
    Nonempty (LinearBraidedEquivalence ℂ (ordinaryPiece X nt n).tensorSVec.C (S ⊔ E).Category) :=
  ⟨X.saturationEquivalence ((nondegenerate_iff_not_contains_center X nt S).mpr n)⟩

example (S T : Sub) (n : ¬ E ≤ S) (t : T ∈ factors X (S ⊔ E)) :
    IsAtom (S ⊓ T) ∧ IsMugerNondegenerate (S ⊓ T).Category ∧
      factors X (S ⊓ (S ⊓ T).centralizer ⊔ E) = (factors X (S ⊔ E)).erase T :=
  ⟨restrict_factor_isAtom X n t,
    (nondegenerate_iff_not_contains_center X nt _).mpr (fun h => n (h.trans inf_le_left)),
    factors_remove X nt t⟩

example (S : Sub) (p : ∀ T ∈ factors X (S ⊔ E), Nonempty (UnitaryModel (S ⊓ T).Category)) :
    IsPseudoUnitary S.Category :=
  ((unitaryModel_subcategory_iff X nt S).mpr p).some.pseudoUnitary

-- Splitting over sVec is preserved by joins, even with overlapping factors.
example (S T : Sub) (s : E ≤ S) (t : E ≤ T) :
    Fermionic.Split (piece X (S ⊔ T) (s.trans le_sup_left) nt) ↔
      Fermionic.Split (piece X S s nt) ∧ Fermionic.Split (piece X T t nt) := by
  obtain ⟨Q,_,_,test⟩ := Fermionic.greatest_split X nt
  rw [test,test,test,sup_le_iff]

end

section
open CatLib.SuperWitt
attribute [local instance] ClosedSimpleClasses.fusionCategory

-- A single maximal algebra in the base tests every ordinary Witt lift.
example (X : Model ℂ) {A : X.C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (m : IsMax (of h)) (x : WittGroup ℂ) (e : baseChange ℂ x = classOf X) :
    let Y := X.condense A h
    letI := SimpleClass.fintype ℂ Y.C
    x ∈ Witt.unitarizableSubgroup ↔
      ∀ T ∈ factors Y ⊤, Nonempty (UnitaryModel T.Category) := by
  rw [← baseChange_mem_unitarizable_iff,e]
  exact mem_unitarizable_iff_local_factors X h m

end

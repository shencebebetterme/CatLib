/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:59:58 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenWitt
public import CatLib.Models.SlTwo.OddRule
public import CatLib.Classification.Modular.Pointed.TwoWitt
public import CatLib.FusionCategory.Witt.PointedProduct
public import CatLib.FusionCategory.Witt.ProductRule
public import CatLib.FusionCategory.Witt.RuleClassification
public import CatLib.FusionCategory.Witt.ThreeFactors
import CatLib.FusionCategory.Grothendieck.TableSubcategory
import CatLib.FusionCategory.Pointed.GroupRule
import CatLib.FusionCategory.Grading.PrimePowerComplex

/-! # The factors of every odd-level SU(2) modular fusion rule

Cut out the even labels in an arbitrary nondegenerate realization.
This is a nondegenerate adjoint factor. Its Müger complement has
Perron dimension two, and is therefore one of the two semions.
Conversely every pair of such factors gives a realization.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.OddWitt
open CategoryTheory MonoidalCategory FusionTable Witt LowRankPointed
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

/-- Realizations of the full rule, forgetting a choice of labels. -/
abbrev Realizes (k : ℕ) (Z : Model ℂ) : Prop := RealizesRule (table k) Z

variable {k : ℕ} (odd : k % 2 = 1) (pos : 3 ≤ k) {Z : Model ℂ}

/-- A product witness is a pair of fully faithful braided embeddings
whose images are one another's centralizers. -/
theorem factors (h : Realizes k Z) (ho : k % 2 = 1) (hp : 3 ≤ k) :
    ∃ (X Y : Model ℂ), Nonempty (Product X Y Z) ∧
      Relabels (categoryRule ℂ X.C) (evenTable k) ∧ fusionGlobalFPDim (C:=Y.C) ℂ = 2 := by
  let := SimpleClass.fintype ℂ Z.C
  obtain ⟨e,he⟩ := h.exists_categoryTable
  obtain ⟨S,a,t,_⟩ := (table_laws k).subcategory e he (evenWeight k) (evenWeight_closed k)
  let := BraidedFusionCategory.ofExisting ℂ S.Category
  let X := ofCategory ℂ S.Category (even_nondegenerate ho hp a t)
  let j : LinearBraidedEmbedding ℂ X.C Z.C :=
    { F := S.property.ι, ff := S.property.fullyFaithfulι }
  let p := complementProduct X Z j
  refine ⟨X,_,⟨p⟩,relabels_iff_exists_categoryTable.mpr ⟨a,t⟩,p.right_dimension ?_⟩
  change 2 * fusionGlobalFPDim (C:=S.Category) ℂ = _
  rw [← categoryTable_globalFPDim ℂ a,t,← categoryTable_globalFPDim ℂ e,he]
  change 2 * (evenTable k).globalFPDim = _
  suffices ∀ n, 2 * (evenTable (2*n+1)).globalFPDim = (table (2*n+1)).globalFPDim by
    obtain ⟨n,rfl⟩ := Nat.odd_iff.mpr ho
    exact this n
  intro n
  rw [evenTable_globalFPDim]
  ring

include odd pos in
/-- Every realization is itself the minimal representative of its Witt class. -/
theorem anisotropic (h : Realizes k Z) : IsCompletelyAnisotropic ℂ Z.C := by
  obtain ⟨X,Y,⟨p⟩,r,d⟩ := factors h odd pos
  obtain ⟨a,t⟩ := r.exists_categoryTable
  let := SimpleClass.fintype ℂ Y.C
  exact p.anisotropic_of_propertyS_pointed (even_propertyS odd pos a t)
    (anisotropic_of_lt_four (X:=Y) (by rw [d];norm_num))
    (FusionGrading.pointed_of_prime_globalFPDim Nat.prime_two (by simpa using d))

/-- A primitive braid parameter and the sign of the self-crossing of
the nontrivial invertible. -/
abbrev Label (k : ℕ) := RootLabel (k+2) × Fin 2

local notation "A" => EvenWitt.family odd pos

def value (x : Label k) : WittGroup ℂ := classOf ((A).model x.1) + Two.value x.2

def model (x : Label k) : Model ℂ := ((A).model x.1).tensor (Two.label x.2).wittModel

theorem model_class (x : Label k) : classOf (model odd pos x) = value odd pos x :=
  (((A).model x.1).tensorProduct (Two.label x.2).wittModel).add.symm

theorem realizes (x : Label k) : Realizes k (model odd pos x) := by
  let p := ((A).model x.1).tensorProduct (Two.label x.2).wittModel
  have a : Relabels (categoryRule ℂ ((A).model x.1).C) (evenTable k) :=
    relabels_iff_exists_categoryTable.mpr ⟨_,EvenWitt.table odd pos x.1⟩
  exact (p.relabels a ((Two.label x.2).groupOfSimples.relabels ℂ).symm).trans
    (odd_product_rule odd)

theorem exists_value (h : Realizes k Z) : ∃ x, value odd pos x = classOf Z := by
  obtain ⟨X,Y,⟨p⟩,r,d⟩ := factors h odd pos
  obtain ⟨a,t⟩ := r.exists_categoryTable
  obtain ⟨i,⟨E⟩⟩ := Two.exists_equivalence (X:=Y) d
  exact ⟨(⟨_,evenOrientation_primitive odd pos a t inferInstance⟩,i),
    (congrArg₂ (· + ·) (EvenWitt.class_eq (X:=X) odd pos a t).symm
      (of_equivalence (X:=(Two.label i).wittModel) (Y:=Y) E)).trans p.add⟩

end CatLib.SlTwo.OddWitt

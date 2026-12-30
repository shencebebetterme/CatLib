/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:17:50 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.WhiteheadLinear
public import CatLib.TwoCategory.Modules.Unitary.Biequivalence

/-! # Coherent unitary presentations

For any choice of unitary presentation of every module category, all
module functors and module natural transformations lift simultaneously.
The chosen comparisons are the components of a pseudonatural equivalence.
The lifting pseudofunctor is again locally complex-linear.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.UnitaryModCat
open CategoryTheory Bicategory Pseudofunctor MonoidalCategory Unitary.Modules
open scoped Pseudofunctor.StrongTrans
universe v u t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {C : Type t} [Category.{v} C] [UFC C]
  (P : ∀ M : ModCat.{v,u} ℂ C, Presentation.{u} C M)

/-- A pseudoinverse realizing the chosen models on the nose. -/
def coherent : ModCat.{v,u} ℂ C ⥤ᵖ UnitaryModCat.{v,u} C :=
  Whitehead.inverse (forget C).toPseudofunctor (fun M => ofPresentation (P M))
    (fun M => comparison (P M))

@[simp] theorem coherent_obj (M : ModCat.{v,u} ℂ C) :
    (coherent P).obj M = ofPresentation (P M) := rfl

instance coherent_isBiequivalence : IsBiequivalence (coherent P) :=
  Whitehead.inverse_isBiequivalence _ _ _

instance coherent_additive (M N : ModCat.{v,u} ℂ C) :
    ((coherent P).mapFunctor M N).Additive := by
  unfold coherent
  infer_instance

instance coherent_linear (M N : ModCat.{v,u} ℂ C) :
    ((coherent P).mapFunctor M N).Linear ℂ := by
  unfold coherent
  infer_instance

/-- The pseudonatural comparison to the original module categories. -/
def evaluation :
    (coherent P).comp (forget C).toPseudofunctor ⟶ Pseudofunctor.id (ModCat.{v,u} ℂ C) :=
  Whitehead.counitTrans (forget C).toPseudofunctor (fun M => ofPresentation (P M))
    (fun M => comparison (P M))

@[simp] theorem evaluation_app (M : ModCat.{v,u} ℂ C) :
    (evaluation P).app M = (comparison (P M)).hom := rfl

theorem evaluation_isEquivalence : Bicategory.IsEquivalence (evaluation P) :=
  StrongTrans.isEquivalence_of_app _ (fun M => (comparison (P M)).isEquivalence)

/-- Both composites are equivalent to the respective identity pseudofunctors. -/
theorem inverse_equivalences :
    Nonempty (Bicategory.Equivalence (Pseudofunctor.id (ModCat.{v,u} ℂ C))
      ((coherent P).comp (forget C).toPseudofunctor)) ∧
    Nonempty (Bicategory.Equivalence (Pseudofunctor.id (UnitaryModCat.{v,u} C))
      ((forget C).toPseudofunctor.comp (coherent P))) :=
  Whitehead.inverse_equivalences (forget C).toPseudofunctor (fun M => ofPresentation (P M))
    (fun M => comparison (P M))

end CatLib.TwoCategory.UnitaryModCat

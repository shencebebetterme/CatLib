/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:42:06 +08:00
-/
module

public import CatLib.TwoCategory.Comparison
public import CatLib.TwoCategory.Condensation.Splitting
public import CatLib.TensorCategory.Module.Reconstruction
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Internal Hom of the generating leg of a split adjunction

For an adjunction `f ⊣ g` in a bicategory, the mate correspondence
identifies `[f,n]` in the module `Hom(G,X)` with `n ≫ g`. If the counit
splits, evaluation is split epic. Internal composition at `f` recovers
the multiplication of the monad `f ≫ g`. This connects the comparison
of Douglas–Reutter, §1.4, to internal End reconstruction in EGNO, §7.10.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
attribute [local instance] Comparison.action
set_option backward.isDefEq.respectTransparency false
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] {G X : B} {f : G ⟶ X} {g : X ⟶ G}

/-- For any adjunction `f ⊣ g`, the 2-cells `t ⟶ n ≫ g` are naturally
in bijection with `t ≫ f ⟶ n` for all `t : G ⟶ G`. -/
def internalHomOfAdjunction (a : Bicategory.Adjunction f g) (n : G ⟶ X) :
    ModuleInternalHom (G ⟶ G) f n (n ≫ g) where
  homEquiv {t} := (a.homEquiv₂ (g := t) (h := n)).symm
  homEquiv_comp θ v := by
    change (θ ≫ v) ▷ f ≫ (α_ n g f).hom ≫ n ◁ a.counit ≫ (ρ_ n).hom =
      θ ▷ f ≫ v ▷ f ≫ (α_ n g f).hom ≫ n ◁ a.counit ≫ (ρ_ n).hom
    rw [comp_whiskerRight, Category.assoc]

namespace SeparableAdjunction

variable (a : SeparableAdjunction f g)

/-- The representing object for `[f,n]` is `n ≫ g`. -/
def internalHom (n : G ⟶ X) : ModuleInternalHom (G ⟶ G) f n (n ≫ g) :=
  internalHomOfAdjunction a.toAdjunction n

/-- Evaluation contracts the adjacent pair `g ≫ f` by the counit. -/
theorem internalHom_eval (n : G ⟶ X) :
    (a.internalHom n).eval = (α_ n g f).hom ≫ n ◁ a.counit ≫ (ρ_ n).hom := by
  change 𝟙 (n ≫ g) ▷ f ≫ _ = _
  rw [id_whiskerRight, Category.id_comp]

/-- A section of evaluation inserts the given section of the counit. -/
def evalSplitEpi (n : G ⟶ X) : SplitEpi (a.internalHom n).eval where
  section_ := (ρ_ n).inv ≫ n ◁ a.section_ ≫ (α_ n g f).inv
  id := by
    rw [internalHom_eval, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc (n ◁ _), ← whiskerLeft_comp, a.section_counit, whiskerLeft_id,
      Category.id_comp, Iso.inv_hom_id]

/-- The evaluation maps are epic, so the internal Hom functor is faithful. -/
theorem internalHom_eval_epi (n : G ⟶ X) : Epi (a.internalHom n).eval := by
  let : IsSplitEpi (a.internalHom n).eval := IsSplitEpi.mk' (a.evalSplitEpi n)
  infer_instance

/-- The internal endomorphism object of `f` is the adjunction monad `f ≫ g`. -/
theorem endAlgebra_X : (a.internalHom f).endAlgebra.X = f ≫ g := rfl

/-- The internal identity at `f` is the adjunction unit. -/
theorem endAlgebra_one : (a.internalHom f).endAlgebra.mon.one = a.unit := by
  change a.toAdjunction.homEquiv₂ (g := 𝟙 G) (h := f) (λ_ f).hom = a.unit
  rw [Bicategory.Adjunction.homEquiv₂_apply]
  bicategory

/-- Composition in the internal endomorphism algebra is the contraction
`f ◁ a.counit ▷ g` that multiplies the condensation monad. -/
theorem endAlgebra_mul :
    (a.internalHom f).endAlgebra.mon.mul = a.toCondensation.mul := by
  let e := a.toAdjunction.homEquiv₂ (g := (f ≫ g) ≫ f ≫ g) (h := f)
  apply e.symm.injective
  change e.symm (e ((α_ (f ≫ g) (f ≫ g) f).hom ≫
    (f ≫ g) ◁ (a.internalHom f).eval ≫ (a.internalHom f).eval)) = e.symm _
  rw [Equiv.symm_apply_apply, internalHom_eval]
  dsimp only [e, toCondensation, Condensation.mul]
  rw [Bicategory.Adjunction.homEquiv₂_symm_apply]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ ((g ≫ f) ◁ a.counit ≫ a.counit ▷ 𝟙 X) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end SeparableAdjunction
end CatLib.TwoCategory

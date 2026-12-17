/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:52:33 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.Averaging

/-!
# Translation invariance of the cochain average

For a family `t(X)` averaging to `a`, the family `t(Y ⊗ X)` averages in `X`
to `a ▷ FY` after transport along the tensorator. This is the compatibility
between the last two cochain faces and the central splitting.
-/

@[expose] public section
noncomputable section

namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

local notation "A" => cochainEnd k F

/-- Evaluation at a product is one crossing followed by evaluation at its last factor. -/
@[reassoc] theorem evaluate_tensor (Y X : C) :
    A ◁ μ F Y X ≫ evaluate k F (Y ⊗ X) =
      (α_ A (F.obj Y) (F.obj X)).inv ≫ ((coinducedUnit k F).2.β Y).hom ▷ F.obj X ≫
      (α_ (F.obj Y) A (F.obj X)).hom ≫ F.obj Y ◁ evaluate k F X ≫ μ F Y X := by
  have h := (coinducedUnit k F).2.monoidal Y X
  simp only [μIso_hom] at h
  unfold evaluate
  erw [← Category.assoc, h]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]
  monoidal

/-- The end coefficient is moved past the translated variable by its crossing. -/
def translate {P Q : D} (g : P ⟶ Q ⊗ A) (Y : C) :
    P ⊗ F.obj Y ⟶ (Q ⊗ F.obj Y) ⊗ A :=
  g ▷ F.obj Y ≫ (α_ Q A (F.obj Y)).hom ≫ Q ◁ ((coinducedUnit k F).2.β Y).hom ≫ (α_ Q (F.obj Y) A).inv

/-- Translation of the end coefficient realizes `t(Y ⊗ X)`. -/
theorem evaluateAt_translate {P Q : D} (g : P ⟶ Q ⊗ A) (Y X : C) :
    evaluateAt k F (translate k F g Y) X =
      (α_ P (F.obj Y) (F.obj X)).hom ≫ P ◁ μ F Y X ≫
        evaluateAt k F g (Y ⊗ X) ≫ Q ◁ δ F Y X ≫ (α_ Q (F.obj Y) (F.obj X)).inv := by
  simp only [evaluateAt, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    evaluate_tensor, ← whiskerLeft_comp_assoc]
  simp only [Category.assoc, μ_δ, Category.comp_id]
  unfold translate
  monoidal

variable [HasSplitCentralUnit k C]

/-- Translation invariance follows from centrality of the splitting. -/
theorem integrate_translate {P Q : D} (g : P ⟶ Q ⊗ A) (Y : C) :
    integrate k F (translate k F g Y) = integrate k F g ▷ F.obj Y := by
  have h := (integral k F).comm Y
  change (integral k F).f ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom ≫ (ρ_ (F.obj Y)).inv =
    ((coinducedUnit k F).2.β Y).hom ≫ F.obj Y ◁ (integral k F).f at h
  unfold integrate translate
  calc
    _ = g ▷ F.obj Y ≫ (α_ Q A (F.obj Y)).hom ≫
        Q ◁ (((coinducedUnit k F).2.β Y).hom ≫ F.obj Y ◁ (integral k F).f) ≫ Q ◁ (ρ_ (F.obj Y)).hom := by
      monoidal
    _ = _ := by rw [← h]; monoidal

variable {k F}

/-- Averaging the translated last variable produces the right whiskering by `FY`. -/
theorem Averages.whiskerRight {P Q : D} {t : ∀ X : C, P ⊗ F.obj X ⟶ Q ⊗ F.obj X}
    {a : P ⟶ Q} (h : Averages k F t a) (Y : C) :
    Averages k F (fun X => (α_ P (F.obj Y) (F.obj X)).hom ≫ P ◁ μ F Y X ≫
      t (Y ⊗ X) ≫ Q ◁ δ F Y X ≫ (α_ Q (F.obj Y) (F.obj X)).inv) (a ▷ F.obj Y) := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨translate k F g Y, fun X => by simp only [evaluateAt_translate, hg],
    integrate_translate k F g Y⟩

end CatLib.DavydovYetter

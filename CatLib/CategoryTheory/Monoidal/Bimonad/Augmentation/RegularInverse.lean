/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:40:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Equivalence

/-! # The inverse in Lemma 5.16 with the left unitor explicit -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]
namespace Augmentation
variable {T : Monad C} [IsBimonad T] (a : Augmentation T)

/-- On a trivial algebra the inverse Hopf operator formula gives the
inverse regular comparison, including the unit constraint. -/
theorem inverse_formula (h : LeftPreHopf T) (X : C) :
    letI := h X
    ((Regular.mk a (a.regular h)).uIso X).inv =
      T.obj (𝟙_ C) ◁ T.η.app X ≫ inv (leftFusion T (𝟙_ C) X) ≫
        T.map ((𝟙_ C) ◁ a.e.app X) ≫ T.map (λ_ X).hom := by
  let := h X
  let b := Regular.mk a (a.regular h)
  let p := leftFamily T (𝟙_ C)
  let (Y : C) : IsIso (p.app (T.free.obj Y)) := h Y
  apply (cancel_epi (b.uIso X).hom).mp
  rw [Iso.hom_inv_id]
  change 𝟙 _ = (T.map (λ_ X).inv ≫ p.app (a.trivial X)) ≫
    T.obj (𝟙_ C) ◁ T.η.app X ≫ inv (leftFusion T (𝟙_ C) X) ≫
      T.map ((𝟙_ C) ◁ a.e.app X) ≫ T.map (λ_ X).hom
  have e : T.obj (𝟙_ C) ◁ T.η.app X ≫ inv (leftFusion T (𝟙_ C) X) ≫
      T.map ((𝟙_ C) ◁ a.e.app X) = p.inverse (a.trivial X) := rfl
  rw [assoc,← assoc _ (T.map _),← assoc _ _ (T.map (λ_ X).hom),e]
  erw [← assoc (p.app _),p.app_inverse,id_comp,← T.map_comp,Iso.inv_hom_id,T.map_id]

end Augmentation
end CatLib.Bimonad

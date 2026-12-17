/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:56:23 +08:00
-/
module

public import CatLib.TensorCategory.Center.EndLift
public import Mathlib.CategoryTheory.Adjunction.Basic

/-! # Central induction from a compatible half-braiding

The crossing evaluation and the half-braiding hexagon make the canonical lift a
central morphism. Pairing lifts with evaluation at the unit gives the adjunction.
-/

@[expose] public section
noncomputable section

namespace CatLib.CentralEnd

open CategoryTheory MonoidalCategory CatLib.FusionCenter

variable {C : Type*} [Category* C] [MonoidalCategory C] (P : Presentation C)

set_option backward.isDefEq.respectTransparency false

section Lift
variable {V : C} (b : HalfBraiding (P.obj V))
    (det : DetectsTensorEnd (P.ev V))
    (hc : CrossingEvaluation (P.ev V) b.β)

include det hc in
/-- The hexagon on Z makes the canonical end lift intertwine its half-braiding with b. -/
theorem endLift_comm (Z : Center C) (f : Z.1 ⟶ V) (T : C) :
    endLift P Z f ▷ T ≫ (b.β T).hom = (Z.2.β T).hom ≫ T ◁ endLift P Z f := by
  apply det
  intro U
  let g := endLift P Z f
  let ev := P.ev V
  calc
    _ = (α_ Z.1 T U).hom ≫ (g ▷ (T ⊗ U) ≫ ev.app (T ⊗ U)) ≫ (α_ T U V).hom := by
      simp only [comp_whiskerRight, Category.assoc]
      rw [hc T U]
      monoidal
    _ = ((Z.2.β T).hom ▷ U) ≫ (α_ T Z.1 U).hom ≫ T ◁ ((Z.2.β U).hom ≫ U ◁ f) := by
      rw [show g ▷ (T ⊗ U) ≫ ev.app (T ⊗ U) = _ from endLift_evaluation P Z f _, Z.2.monoidal]
      monoidal
    _ = _ := by
      rw [← endLift_evaluation P Z f U]
      monoidal

include hc in
/-- The crossing at the tensor unit recovers every evaluation from the counit. -/
theorem crossing_endCounit (T : C) :
    (b.β T).hom ≫ T ◁ endCounit P V = (P.ev V).app T := by
  let E := P.obj V
  let ev := P.ev V
  have hn : E ◁ (ρ_ T).inv ≫ ev.app (T ⊗ 𝟙_ C) = ev.app T ≫ (ρ_ T).inv ▷ V :=
    ev.naturality (ρ_ T).inv
  change (b.β T).hom ≫ T ◁ ((ρ_ E).inv ≫ ev.app (𝟙_ C) ≫ (λ_ V).hom) = _
  calc
    _ = (ρ_ (E ⊗ T)).inv ≫ ((b.β T).hom ▷ (𝟙_ C) ≫ (α_ T E (𝟙_ C)).hom ≫
        T ◁ ev.app (𝟙_ C)) ≫ T ◁ (λ_ V).hom := by monoidal
    _ = (E ◁ (ρ_ T).inv ≫ ev.app (T ⊗ 𝟙_ C)) ≫ (ρ_ T).hom ▷ V := by rw [hc]; monoidal
    _ = _ := by rw [hn]; simp [ev]

include hc in
/-- Lifting the counit of the central end gives its identity. -/
theorem endLift_self_counit :
    endLift P (⟨P.obj V, b⟩ : Center C) (endCounit P V) = 𝟙 _ := by
  apply (P.homEquiv _ V).injective
  rw [endLift, Equiv.apply_symm_apply]
  ext T
  rw [P.homEquiv_app, id_whiskerRight, Category.id_comp]
  exact crossing_endCounit P b hc T

/-- The universal central lift. -/
def centralEndLift (Z : Center C) (f : Z.1 ⟶ V) : Z ⟶ (⟨P.obj V, b⟩ : Center C) where
  f := endLift P Z f
  comm := endLift_comm P b det hc Z f

/-- The central end represents maps from the underlying object to V. -/
def centralEndHomEquiv (Z : Center C) :
    ((Center.forget C).obj Z ⟶ V) ≃ (Z ⟶ (⟨P.obj V, b⟩ : Center C)) where
  toFun := centralEndLift P b det hc Z
  invFun g := g.f ≫ endCounit P V
  left_inv := endLift_counit P Z
  right_inv g := by
    ext
    change endLift P Z (g.f ≫ endCounit P V) = g.f
    rw [endLift_natural P g, endLift_self_counit P b hc, Category.comp_id]

include det hc in
/-- Every right adjoint to central forgetting has the same underlying induction end,
via the canonical comparison defined by its counit. -/
theorem isIso_inductionComparison {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) :
    IsIso (inductionComparison P adj V) := by
  let W : Center C := ⟨P.obj V, b⟩
  let g : W ⟶ I.obj V := (adj.homEquiv W V) (endCounit P V)
  let c : I.obj V ⟶ W := centralEndLift P b det hc (I.obj V) (adj.counit.app V)
  have he : g.f ≫ adj.counit.app V = endCounit P V := (adj.homEquiv W V).symm_apply_apply _
  have hcg : c ≫ g = 𝟙 _ := by
    apply (adj.homEquiv (I.obj V) V).symm.injective
    change (c.f ≫ g.f) ≫ adj.counit.app V = (𝟙 _) ≫ _
    rw [Category.assoc, he, Category.id_comp]
    exact endLift_counit P _ _
  refine ⟨g.f, congrArg Center.Hom.f hcg, ?_⟩
  change ((adj.homEquiv W V) (endCounit P V)).f ≫ inductionComparison P adj V = _
  exact (adjunct_inductionComparison P adj _).trans (endLift_self_counit P b hc)

end Lift

/-- The objects furnished by the universal end assemble into a right adjoint. -/
def centralInductionAdjunction (b : ∀ V : C, HalfBraiding (P.obj V))
    (det : ∀ V : C, DetectsTensorEnd (P.ev V))
    (hc : ∀ V : C, CrossingEvaluation (P.ev V) (b V).β) :
    Σ I : C ⥤ Center C, Center.forget C ⊣ I := by
  let e := fun (Z : Center C) (V : C) => centralEndHomEquiv P (b V) (det V) (hc V) Z
  have h : ∀ (Z' Z : Center C) (V : C) (f : Z' ⟶ Z) (g : (Center.forget C).obj Z ⟶ V),
      e Z' V ((Center.forget C).map f ≫ g) = f ≫ e Z V g := by
    intro Z' Z V f g
    ext
    exact endLift_natural P f g
  exact ⟨Adjunction.rightAdjointOfEquiv (F := Center.forget C) e h,
    Adjunction.adjunctionOfEquivRight e h⟩

end CatLib.CentralEnd

module

public import CatLib.FusionCategory.Center.EndHalfBraiding

/-! # Central induction from the universal end

The crossing evaluation and the half-braiding hexagon make the canonical lift a
central morphism. Pairing lifts with evaluation at the unit gives the adjunction.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib
namespace CatLib.FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
set_option backward.isDefEq.respectTransparency false

section Lift
variable {V : C} (b : HalfBraiding (inductionEnd V))
    (det : DetectsTensorEnd (endEvaluation k V))
    (hc : CrossingEvaluation (endEvaluation k V) b.β)

/-- The lift evaluated on any tensor factor is the given central crossing followed by f. -/
theorem endLift_evaluation (Z : Center C) (f : Z.1 ⟶ V) (T : C) :
    endLift k Z f ▷ T ≫ (endEvaluation k V).app T = (Z.2.β T).hom ≫ T ◁ f := by
  rw [← inductionEndEquiv_app]
  exact congrArg (fun p : tensorLeft Z.1 ⟶ tensorRight V => p.app T)
    ((inductionEndEquiv k _ V).apply_symm_apply (centralFamily Z f))

include det hc in
/-- The hexagon on Z makes the canonical end lift intertwine its half-braiding with b. -/
theorem endLift_comm (Z : Center C) (f : Z.1 ⟶ V) (T : C) :
    endLift k Z f ▷ T ≫ (b.β T).hom = (Z.2.β T).hom ≫ T ◁ endLift k Z f := by
  apply det
  intro U
  let g := endLift k Z f
  let ev := endEvaluation k V
  calc
    _ = (α_ Z.1 T U).hom ≫ (g ▷ (T ⊗ U) ≫ ev.app (T ⊗ U)) ≫ (α_ T U V).hom := by
      simp only [comp_whiskerRight, Category.assoc]
      rw [hc T U]
      monoidal
    _ = ((Z.2.β T).hom ▷ U) ≫ (α_ T Z.1 U).hom ≫ T ◁ ((Z.2.β U).hom ≫ U ◁ f) := by
      rw [show g ▷ (T ⊗ U) ≫ ev.app (T ⊗ U) = _ from endLift_evaluation k Z f _, Z.2.monoidal]
      monoidal
    _ = _ := by
      rw [← endLift_evaluation k Z f U]
      monoidal

include hc in
/-- The crossing at the tensor unit recovers every evaluation from the counit. -/
theorem crossing_endCounit (T : C) :
    (b.β T).hom ≫ T ◁ endCounit k V = (endEvaluation k V).app T := by
  let E := inductionEnd V
  let ev := endEvaluation k V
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
    endLift k (⟨inductionEnd V, b⟩ : Center C) (endCounit k V) = 𝟙 _ := by
  apply (inductionEndEquiv k _ V).injective
  rw [endLift, Equiv.apply_symm_apply]
  ext T
  exact crossing_endCounit k b hc T

/-- The universal central lift. -/
def centralEndLift (Z : Center C) (f : Z.1 ⟶ V) : Z ⟶ (⟨inductionEnd V, b⟩ : Center C) where
  f := endLift k Z f
  comm := endLift_comm k b det hc Z f

/-- The central end represents maps from the underlying object to V. -/
def centralEndHomEquiv (Z : Center C) :
    ((Center.forget C).obj Z ⟶ V) ≃ (Z ⟶ (⟨inductionEnd V, b⟩ : Center C)) where
  toFun := centralEndLift k b det hc Z
  invFun g := g.f ≫ endCounit k V
  left_inv := endLift_counit k Z
  right_inv g := by
    ext
    change endLift k Z (g.f ≫ endCounit k V) = g.f
    rw [endLift_natural k g, endLift_self_counit k b hc, Category.comp_id]

include det hc in
/-- Every right adjoint to central forgetting has the same underlying induction end,
via the canonical comparison defined by its counit. -/
theorem isIso_inductionComparison {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) :
    IsIso (inductionComparison k adj V) := by
  let W : Center C := ⟨inductionEnd V, b⟩
  let g : W ⟶ I.obj V := (adj.homEquiv W V) (endCounit k V)
  let c : I.obj V ⟶ W := centralEndLift k b det hc (I.obj V) (adj.counit.app V)
  have he : g.f ≫ adj.counit.app V = endCounit k V := (adj.homEquiv W V).symm_apply_apply _
  have hcg : c ≫ g = 𝟙 _ := by
    apply (adj.homEquiv (I.obj V) V).symm.injective
    change (c.f ≫ g.f) ≫ adj.counit.app V = (𝟙 _) ≫ _
    rw [Category.assoc, he, Category.id_comp]
    exact endLift_counit k _ _
  refine ⟨g.f, congrArg Center.Hom.f hcg, ?_⟩
  change ((adj.homEquiv W V) (endCounit k V)).f ≫ inductionComparison k adj V = _
  exact (adjunct_inductionComparison k adj _).trans (endLift_self_counit k b hc)

end Lift

/-- The objects furnished by the universal end assemble into a right adjoint. -/
def centralInductionAdjunction (b : ∀ V : C, HalfBraiding (inductionEnd V))
    (det : ∀ V : C, DetectsTensorEnd (endEvaluation k V))
    (hc : ∀ V : C, CrossingEvaluation (endEvaluation k V) (b V).β) :
    Σ I : C ⥤ Center C, Center.forget C ⊣ I := by
  let e := fun (Z : Center C) (V : C) => centralEndHomEquiv k (b V) (det V) (hc V) Z
  have h : ∀ (Z' Z : Center C) (V : C) (f : Z' ⟶ Z) (g : (Center.forget C).obj Z ⟶ V),
      e Z' V ((Center.forget C).map f ≫ g) = f ≫ e Z V g := by
    intro Z' Z V f g
    ext
    exact endLift_natural k f g
  exact ⟨Adjunction.rightAdjointOfEquiv (F := Center.forget C) e h,
    Adjunction.adjunctionOfEquivRight e h⟩

end CatLib.FusionCenter

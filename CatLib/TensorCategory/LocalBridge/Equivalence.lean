/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.BraidedEquivalence.Over
public import CatLib.FusionCategory.ModularExtension.Laws
/-
Local modules over a separable commutative algebra and the centralizer of the central functor:
the braided equivalence and the free local modules.
-/
public import CatLib.FusionCategory.ModularExtension.Sixteen.Structure
public import CatLib.TensorCategory.LocalBridge.CenterLift
public import CatLib.TensorCategory.LocalBridge.FreeMonoidal
public import CatLib.TensorCategory.LocalBridge.Monoidal

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
/-! # Local modules are the centralizer of the central functor, as braided categories -/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory MonObj Idempotents Limits

namespace CatLib.TensorCategory

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

omit [BraidedCategory C] [MonObj A] [IsCommMonObj A] in
/-- A computation in a monoidal category: a morphism `q` into `Y ⊗ A`, moved along `b` and
evaluated by `t'` through an action `a'`, is its evaluation by `t` through `a` followed by a
morphism `g` of actions with `b ≫ t' = t ≫ g`. -/
private theorem whiskerRight_comp_whiskerRight_act {X Y Y' Z Z' : C} (q : X ⟶ Y ⊗ A)
    (b : Y ⟶ Y') (t' : Y' ⟶ Z') (t : Y ⟶ Z) (g : Z ⟶ Z') (a : Z ⊗ A ⟶ Z) (a' : Z' ⊗ A ⟶ Z')
    (t₀ : X ⟶ Z) (h1 : b ≫ t' = t ≫ g) (h2 : a ≫ g = g ▷ A ≫ a') (h3 : q ≫ t ▷ A ≫ a = t₀) :
    (q ≫ b ▷ A) ≫ t' ▷ A ≫ a' = t₀ ≫ g := by
  rw [Category.assoc, ← comp_whiskerRight_assoc, h1, comp_whiskerRight, Category.assoc, ← h2,
    ← h3, Category.assoc, Category.assoc]

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The unit morphism of `toProjMod hA` commutes with the half-braidings of the unit of the
centre and of the unit local module. -/
theorem ε_whiskerRight_comp_halfBraiding (hA : IsSeparableAlgebra A) (U : ProjMod A) :
    Functor.LaxMonoidal.ε (toProjMod hA) ▷ U ≫ ((halfBraiding hA (𝟙_ (LocalMod A))).β U).hom =
      ((𝟙_ (Center (ProjMod A))).2.β U).hom ≫ U ◁ Functor.LaxMonoidal.ε (toProjMod hA) :=
  Center.whiskerRight_comp_halfBraiding_of_centralizer_essImage (ProjMod.central A)
    ProjMod.exists_retract_forget_central
    (Y := 𝟙_ (Center (ProjMod A))) (centralizer_unit _) (centralizer_mk hA _)
    (Functor.LaxMonoidal.ε (toProjMod hA)) U

/-- The tensorators of `toProjMod hA` commute with the half-braidings of the tensor product,
in the centre, of two local modules and of their tensor product over `A`. -/
theorem μ_whiskerRight_comp_halfBraiding (hA : IsSeparableAlgebra A) (M N : LocalMod A)
    (U : ProjMod A) :
    Functor.LaxMonoidal.μ (toProjMod hA) M N ▷ U ≫ ((halfBraiding hA (M ⊗ N)).β U).hom =
      ((α_ ((toProjMod hA).obj M) ((toProjMod hA).obj N) U).hom ≫
        (toProjMod hA).obj M ◁ ((halfBraiding hA N).β U).hom ≫
          (α_ ((toProjMod hA).obj M) U ((toProjMod hA).obj N)).inv ≫
            ((halfBraiding hA M).β U).hom ▷ (toProjMod hA).obj N ≫
              (α_ U ((toProjMod hA).obj M) ((toProjMod hA).obj N)).hom) ≫
        U ◁ Functor.LaxMonoidal.μ (toProjMod hA) M N :=
  Center.whiskerRight_comp_halfBraiding_of_centralizer_essImage (ProjMod.central A)
    ProjMod.exists_retract_forget_central
    (Y := Sigma.mk _ (halfBraiding hA M) ⊗ Sigma.mk _ (halfBraiding hA N))
    (centralizer_tensor (centralizer_mk hA M) (centralizer_mk hA N)) (centralizer_mk hA _)
    (Functor.LaxMonoidal.μ (toProjMod hA) M N) U

/-- The functor from the local modules to the Drinfeld centre of the retracts of free modules
is monoidal, with the structure morphisms of `toProjMod hA`. -/
noncomputable instance centerLiftMonoidal (hA : IsSeparableAlgebra A) :
    (centerLift hA).Monoidal :=
  Center.liftFunctorMonoidal (toProjMod hA) (halfBraiding hA)
    (map_whiskerRight_comp_halfBraiding hA) (ε_whiskerRight_comp_halfBraiding hA)
    (μ_whiskerRight_comp_halfBraiding hA)

/-- The inverse braiding of local modules is induced by the inverse braiding of the ambient
category. -/
theorem tensorπ_braiding_inv (M N : LocalMod A) :
    tensorπ N M ≫ (β_ M N).inv.1 = (β_ M.X N.X).inv ≫ tensorπ M N :=
  tensorπ_desc _ (braid_inv_condition M N)

/-- The tensorators of `toProjMod hA` carry the inverse of the braiding of two local modules to
the half-braiding of the first at the second. -/
theorem μ_comp_map_braiding_inv (hA : IsSeparableAlgebra A) (M N : LocalMod A) :
    Functor.LaxMonoidal.μ (toProjMod hA) M N ≫ (toProjMod hA).map (β_ N M).inv =
      ((halfBraiding hA M).β ((toProjMod hA).obj N)).hom ≫
        Functor.LaxMonoidal.μ (toProjMod hA) N M := by
  apply toProjMod_hom_ext
  rw [ev_comp_map, ev_comp, ev_μ, ev_μ]
  have hp := p_ev hA (Functor.LaxMonoidal.μ (toProjMod hA) M N)
  rw [ev_μ] at hp
  have hb : ((halfBraiding hA M).β ((toProjMod hA).obj N)).hom.f.hom =
      ((toProjMod hA).obj M ⊗ (toProjMod hA).obj N).p.hom ≫ (β_ N.X M.X).inv ▷ A := by
    rw [halfBraiding_β_hom_f]
    exact FreeMod.comp_inc_hom (V := FreeMod.of M.X ⊗ FreeMod.of N.X)
      (W := FreeMod.of M.X ⊗ FreeMod.of N.X) (U := FreeMod.of N.X ⊗ FreeMod.of M.X) _ _
  rw [hb]
  exact (whiskerRight_comp_whiskerRight_act _ _ _ _ _ _ _ _ (tensorπ_braiding_inv N M).symm
    (β_ N M).inv.2 hp).symm

/-- The functor from the local modules to the Drinfeld centre of the retracts of free modules
is braided for the reverse braiding of the local modules. -/
@[instance_reducible]
noncomputable def centerLiftBraided (hA : IsSeparableAlgebra A) :
    @Functor.Braided (LocalMod A) _ _ (reverseBraiding (LocalMod A))
      (Center (ProjMod A)) _ _ _ (centerLift hA) :=
  @Center.liftFunctorBraided (LocalMod A) _ (ProjMod A) _ _ (toProjMod hA) (halfBraiding hA)
    (map_whiskerRight_comp_halfBraiding hA) _ _ (ε_whiskerRight_comp_halfBraiding hA)
    (μ_whiskerRight_comp_halfBraiding hA) (reverseBraiding (LocalMod A))
    (μ_comp_map_braiding_inv hA)

/-- The functor from the local modules to the centralizer of the image of the central functor
is monoidal, with the structure morphisms of `toProjMod hA`. -/
noncomputable instance toCentralizerMonoidal (hA : IsSeparableAlgebra A) :
    (toCentralizer hA).Monoidal :=
  SubcategoryLift.monoidal (braidedCentralizer (ProjMod.central A).essImage) (centerLift hA)
    (centralizer_centerLift hA)

/-- The functor from the local modules to the centralizer of the image of the central functor,
taken with the reverse braiding, is braided. -/
noncomputable instance toCentralizerBraided (hA : IsSeparableAlgebra A) :
    (toCentralizer hA).Braided where
  braided X Y := by
    have hb : Functor.LaxMonoidal.μ (centerLift hA) Y X ≫ (centerLift hA).map (β_ X Y).inv =
        (β_ ((centerLift hA).obj Y) ((centerLift hA).obj X)).hom ≫
          Functor.LaxMonoidal.μ (centerLift hA) X Y :=
      (centerLiftBraided hA).braided Y X
    refine ObjectProperty.hom_ext (braidedCentralizer (ProjMod.central A).essImage) ?_
    change Functor.LaxMonoidal.μ (centerLift hA) X Y ≫ (centerLift hA).map (β_ X Y).hom =
      (β_ ((centerLift hA).obj Y) ((centerLift hA).obj X)).inv ≫
        Functor.LaxMonoidal.μ (centerLift hA) Y X
    rw [Iso.eq_inv_comp, ← reassoc_of% hb, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D] (G : D ⥤ C)
  [G.Braided] (h : ∀ d, Centralizes (G.obj d) A)

end LocalMod

end CatLib.TensorCategory

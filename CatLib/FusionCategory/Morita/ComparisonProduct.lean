/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:40:01 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RealizeCenterProduct
public import CatLib.TensorCategory.Module.TranslationIntertwiners

/-!
# Functoriality of products of central translations

Every pair of central translations descends canonically to the relative
tensor product. Intertwiners of the input translations induce intertwiners
on the product. Equality of such maps can be tested on translations on
an invertible target.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalRightAction Limits
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u z
variable {k : Type u} [Field k] {C D E : Type z}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{z,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{z,u} k C E}

namespace CentralTranslationComparison
variable {U V : Center C ⥤ Center E} [U.Monoidal] [V.Monoidal]

/-- The crossing on the output category, natural in its module argument. -/
def crossingNat (a : CentralTranslationComparison P.carrier (U ⋙ CenterOpposite.functor E))
    (Z : Center C) : MonoidalLeftAction.actionLeft P.carrier Z.1 ⟶ actionRight P.carrier (U.obj Z).1 :=
  ⟨fun m => (a.iso Z m).hom, fun _ _ f => a.naturality Z f⟩

/-- Faithfulness of the right action detects maps on central transports. -/
theorem Intertwines.unique_of_rightActionDual [P.rightActionDual.Faithful]
    {a : CentralTranslationComparison P.carrier (U ⋙ CenterOpposite.functor E)}
    {b : CentralTranslationComparison P.carrier (V ⋙ CenterOpposite.functor E)}
    {u v : U ⟶ V} (h : a.Intertwines b u) (j : a.Intertwines b v) : u = v := by
  apply NatTrans.ext
  funext Z
  apply Center.ext
  apply Quiver.Hom.mop_inj
  apply P.rightActionDual.map_injective
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  apply NatTrans.ext
  funext m
  exact (cancel_epi (a.iso Z m).hom).mp ((h Z m).trans (j Z m).symm)

/-- Uniqueness of the map `U ⟶ V` between specified central comparisons
on an invertible bimodule. -/
theorem Intertwines.unique (p : P.HasInverse)
    {a : CentralTranslationComparison P.carrier (U ⋙ CenterOpposite.functor E)}
    {b : CentralTranslationComparison P.carrier (V ⋙ CenterOpposite.functor E)}
    {u v : U ⟶ V} (h : a.Intertwines b u) (j : a.Intertwines b v) : u = v := by
  obtain ⟨L,⟨i⟩⟩ := p
  let := i.fullyFaithful_dual.faithful
  exact h.unique_of_rightActionDual j

end CentralTranslationComparison

namespace BimoduleTensorProduct
variable (T : BimoduleTensorProduct.{u,z} k C D E M.carrier N.carrier P.carrier)
    {F F' : Center C ⥤ Center D} {G G' : Center D ⥤ Center E}
    {H H' : Center C ⥤ Center E}
    [F.Monoidal] [F'.Monoidal] [G.Monoidal] [G'.Monoidal] [H.Monoidal] [H'.Monoidal]
    (e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D))
    (d : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E))

/-- Compose central translations on a relative tensor product. -/
def comparisonProduct :
    CentralTranslationComparison P.carrier ((F ⋙ G) ⋙ CenterOpposite.functor E) :=
  (T.exists_central_comparison_on_pure e d).choose

/-- On pure tensors the product comparison is precisely the balanced crossing. -/
theorem comparisonProduct_app (Z : Center C) (m : M.carrier) (n : N.carrier) :
    ((T.comparisonProduct e d).iso Z (T.tensor.obj.toFunctor.obj (m,n))).hom =
      (T.outer.centralIso e d Z m n).hom :=
  (T.exists_central_comparison_on_pure e d).choose_spec Z m n

/-- It suffices to verify an intertwining equation on the balanced generators. -/
theorem intertwines_of_pure
    {a : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor E)}
    {b : CentralTranslationComparison P.carrier (H' ⋙ CenterOpposite.functor E)}
    {u : H ⟶ H'} (h : ∀ Z m n,
      (a.iso Z (T.tensor.obj.toFunctor.obj (m,n))).hom ≫
        T.tensor.obj.toFunctor.obj (m,n) ⊴ᵣ (u.app Z).f =
          (b.iso Z (T.tensor.obj.toFunctor.obj (m,n))).hom) : a.Intertwines b u := by
  intro Z p
  let t := a.crossingNat Z ≫ (curriedAction E P.carrier).map (u.app Z).f
  exact NatTrans.congr_app
    (T.toRelativeDeligneTensorProduct.natTrans_ext (α := t) (β := b.crossingNat Z) (h Z)) p

variable {T e d}

/-- A product realizing `v` gives its intertwining equation for every
module object, including those not of the form `m ⊠ n`. -/
theorem Realizes.intertwines
    {f : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor E)}
    {v : F ⋙ G ≅ H} (h : T.Realizes e d f v) :
    (T.comparisonProduct e d).Intertwines f v.hom := by
  apply T.intertwines_of_pure
  intro Z m n
  rw [comparisonProduct_app]
  exact h Z m n

variable (T)

/-- Intertwiners induce the horizontal composite on all central translations. -/
theorem comparisonProduct_intertwines
    {e' : CentralTranslationComparison M.carrier (F' ⋙ CenterOpposite.functor D)}
    {d' : CentralTranslationComparison N.carrier (G' ⋙ CenterOpposite.functor E)}
    {u : F ⟶ F'} {v : G ⟶ G'}
    (hu : e.Intertwines e' u) (hv : d.Intertwines d' v) :
    (T.comparisonProduct e d).Intertwines (T.comparisonProduct e' d')
      (Functor.whiskerRight u G ≫ Functor.whiskerLeft F' v) := by
  apply T.intertwines_of_pure
  intro Z m n
  rw [comparisonProduct_app, comparisonProduct_app]
  exact T.outer.centralIso_intertwines hu hv Z m n

end BimoduleTensorProduct
end CatLib

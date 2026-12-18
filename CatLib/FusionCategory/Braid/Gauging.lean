/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:23:31 +08:00
-/
module

public import CatLib.FusionCategory.Braid.PointedNeutral
public import CatLib.FusionCategory.Braid.Reverse

/-! # Descent of Property F from the center to a gauging -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open ArtinBraid DiagonalBraid
section
variable {A E D : Type*} [Category* A] [Category* E] [Category* D]
  [MonoidalCategory A] [MonoidalCategory E] [MonoidalCategory D]
  [BraidedCategory A] [BraidedCategory E] (F : A ⥤ D) [F.Monoidal]
  (H : E ⥤ D) [H.Monoidal] [H.Faithful] (X : A) (Y : E)

theorem finite_of_lift (u : F.obj X ≅ H.obj Y)
    (h : F.map (β_ X X).hom ≫ pairMap u.hom u.hom =
      pairMap u.hom u.hom ≫ H.map (β_ Y Y).hom)
    (fin : PropertyF A) (n : ℕ) : Finite (rep Y n).range := by
  have a := finite_restriction u.hom u.inv h n (fin X n)
  have e : repeatMap (u.inv ≫ u.hom) n = 𝟙 _ := by
    clear a
    induction n with
    | zero => rfl
    | succ n ih => rw [repeatMap,ih,u.inv_hom_id,id_tensorHom_id]; rfl
  simp only [e,Category.id_comp] at a
  apply finite_of_observation (rep Y n) _ a
  intro i j eq
  apply Aut.ext
  apply Iso.ext
  exact H.map_injective ((cancel_epi (word H Y n).hom).mp eq)
end

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {γ : FusionGrading k C G}

    [CategoricalGroupAction G C] [TensorGroupAction k G C] (B : CrossedBraiding γ)
open CategoricalGroupAction EquivariantObject
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

theorem gauging_propertyF (fin : PropertyF (Center C)) :
    letI := B.gauging
    PropertyF (EquivariantObject G C) := by
  have rev := fin.reverse
  let := B.gauging
  let := reverseBraiding (Center C)
  intro X n
  refine finite_of_lift (Center.forget C) (EquivariantObject.forget G C)
    (B.negative X) X (Iso.refl X.obj) ?_ rev n
  have m : Functor.LaxMonoidal.μ (EquivariantObject.forget G C) X X = 𝟙 _ := rfl
  simp only [pairMap,Center.forget_δ,m,Iso.refl_hom,
    Category.id_comp,Category.comp_id]
  erw [id_tensorHom_id,Category.comp_id,Category.id_comp]
  change inv (B.exchange X.obj X).inv = (B.exchange X.obj X).hom
  simp

theorem pointed_gauging [Fintype G] [CharZero k] (int : IsIntegralFusion (C := C) k)
    (pt : IsPointedTensorCategory (C := γ.Component 1))
    (nd : letI := B.neutralBraided; IsMugerNondegenerate (γ.Component 1)) :
    letI := B.gauging
    PropertyF (EquivariantObject G C) :=
  B.gauging_propertyF (B.center_propertyF int pt nd)

end CatLib.CrossedBraiding

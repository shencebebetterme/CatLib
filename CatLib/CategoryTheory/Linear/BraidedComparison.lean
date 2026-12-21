/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:58:49 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BraidedGenerators

/-! # A comparison between braided tensor generators is braided -/
@[expose] public section
noncomputable section
namespace CatLib.TensorGenerators
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] {H C D : Type (u+1)} [Category.{u} H] [Category.{u} C]
  [Category.{u} D] [Preadditive H] [Preadditive C] [Preadditive D]
  [Linear k H] [Linear k C] [Linear k D] [MonoidalCategory H] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalPreadditive H] [MonoidalPreadditive C]
  [MonoidalPreadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
  [BraidedCategory H] [b : BraidedCategory C] [BraidedCategory D]

variable (J : TensorGenerators k H C)

/-- The braiding equation for the tensorator belonging to the generators. -/
def RespectsBraiding : Prop :=
  ∀ X Y, μ J.functor X Y ≫ J.functor.map (β_ X Y).hom =
    (β_ (J.functor.obj X) (J.functor.obj Y)).hom ≫ μ J.functor Y X

@[instance_reducible] def braided_of_generators (E : C ⥤ D) [E.Monoidal] [E.Full] [E.Faithful]
    (j : J.RespectsBraiding)
    (r : ∀ X Y, μ (J.functor ⋙ E) X Y ≫ (J.functor ⋙ E).map (β_ X Y).hom =
      (β_ ((J.functor ⋙ E).obj X) ((J.functor ⋙ E).obj Y)).hom ≫ μ (J.functor ⋙ E) Y X) :
    E.Braided := by
  have h (X Y : H) : μ E (J.functor.obj X) (J.functor.obj Y) ≫
      E.map (β_ (J.functor.obj X) (J.functor.obj Y)).hom =
      (β_ (E.obj (J.functor.obj X)) (E.obj (J.functor.obj Y))).hom ≫
        μ E (J.functor.obj Y) (J.functor.obj X) := by
    apply (cancel_mono (E.map (μ J.functor Y X))).mp
    rw [Category.assoc,Category.assoc,← E.map_comp,← j,
      E.map_comp,← Category.assoc]
    exact r X Y
  have eq : b = BraidedCategory.ofFullyFaithful E := by
    apply J.braiding_ext
    intro X Y
    apply Iso.ext
    apply E.map_injective
    apply (cancel_epi (μ E _ _)).mp
    exact (h X Y).trans (by
      let := BraidedCategory.ofFullyFaithful E
      let := pullBraided E
      exact (Functor.LaxBraided.braided (F := E) _ _).symm)
  refine { (inferInstance : E.Monoidal) with braided := fun X Y => ?_ }
  subst b
  let := BraidedCategory.ofFullyFaithful E
  let := pullBraided E
  exact Functor.LaxBraided.braided (F := E) X Y

variable {J} {F : TensorGenerators k H D}

@[instance_reducible] def Comparison.braided (e : J.Comparison F) (j : J.RespectsBraiding)
    (f : F.RespectsBraiding) : e.equiv.functor.Braided := by
  apply J.braided_of_generators _ j
  let : e.iso.symm.hom.IsMonoidal := inferInstanceAs e.iso.inv.IsMonoidal
  let : F.functor.LaxBraided := { F.monoidal with braided := f }
  exact (Functor.LaxBraided.ofNatIso e.iso.symm).braided

end CatLib.TensorGenerators
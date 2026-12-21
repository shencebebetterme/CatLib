/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:58:10 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.UnimodularMultitensor

/-! # Unimodularity is invariant under linear equivalences preserving the unit -/

@[expose] public section
noncomputable section
namespace CatLib.Radford.Pairing
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k]
    (i : e.functor.obj (𝟙_ C) ≅ 𝟙_ D)

def transportHom (X Y : C) : (X ⟶ Y) ≃ₗ[k] (e.functor.obj X ⟶ e.functor.obj Y) :=
  LinearEquiv.ofBijective (e.functor.mapLinearMap k)
    ⟨e.functor.map_injective,fun g => ⟨e.functor.preimage g,e.functor.map_preimage g⟩⟩

def transportAlong {U : C} {V : D} (j : e.functor.obj U ≅ V)
    (p : Radford.Pairing k V) : Radford.Pairing k U where
  form P _ := by
    let := (e.map_projective_iff P).mpr inferInstance
    exact (transportHom k e P _).trans <|
      (Linear.homCongr k (Iso.refl _) j).trans <|
      (p.form (e.functor.obj P)).trans
        ((transportHom k e _ P).trans (Linear.homCongr k i (Iso.refl _))).dualMap
  natural {P Q} _ _ f g a := by
    let := (e.map_projective_iff P).mpr inferInstance
    let := (e.map_projective_iff Q).mpr inferInstance
    change p.form (e.functor.obj P) ((𝟙 _ ≫ e.functor.map (f ≫ g)) ≫ j.hom)
      ((i.inv ≫ e.functor.map a) ≫ 𝟙 _) =
      p.form (e.functor.obj Q) ((𝟙 _ ≫ e.functor.map g) ≫ j.hom)
        ((i.inv ≫ e.functor.map (a ≫ f)) ≫ 𝟙 _)
    rw [id_comp,id_comp,comp_id,comp_id,e.functor.map_comp,e.functor.map_comp,
      assoc,p.natural,assoc]

def transport (p : Radford.Pairing k (𝟙_ D)) : Radford.Pairing k (𝟙_ C) :=
  transportAlong k e i i p

end CatLib.Radford.Pairing

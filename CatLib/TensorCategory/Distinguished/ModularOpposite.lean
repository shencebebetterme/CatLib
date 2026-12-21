/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:51:23 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.ModularRadford
public import CatLib.TensorCategory.Center.Finite
public import CatLib.TensorCategory.Module.PrecompositionExact

/-! # Reversing the tensor product or the arrows in the modular object -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveNakayama.Pair
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Linear k C] [Abelian D] [Linear k D]
    (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k]
    {A : C} {B : D} (i : e.functor.obj A ≅ B)

def transportHom (X Y : C) : (X ⟶ Y) ≃ₗ[k] (e.functor.obj X ⟶ e.functor.obj Y) :=
  LinearEquiv.ofBijective (e.functor.mapLinearMap k)
    ⟨e.functor.map_injective,fun g => ⟨e.functor.preimage g,e.functor.map_preimage g⟩⟩

def transportAlong {U : C} {V : D} (j : e.functor.obj U ≅ V)
    (p : Pair k B V) : Pair k A U where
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

end CatLib.ProjectiveNakayama.Pair

namespace CatLib.Radford
open CategoryTheory MonoidalCategory Opposite MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteMultitensorCategory k C]

/-- Corollary 3.15, reversing the tensor product. -/
theorem modular_reverse :
    letI := FiniteMultitensorCategory.reverseTensor k C
    Nonempty (unmop (modular k Cᴹᵒᵖ) ≅ modular k C) := by
  let := FiniteMultitensorCategory.reverseTensor k C
  let e := unmopEquiv C
  let : e.functor.Additive := inferInstanceAs (unmopFunctor C).Additive
  let : e.functor.Linear k := inferInstanceAs ((unmopFunctor C).Linear k)
  exact modular_equivalence k e (Iso.refl _)

/-- The coend defining the modular object on the opposite abelian category
is represented by the dual of the original modular object. -/
def modular_opposite : ProjectiveNakayama.Pair k (op (𝟙_ C)) (op (modular k C)ᘁ) := by
  let e := rightDualEquivalence C
  let : e.functor.Additive := {
    map_add := by
      intro X Y f g
      apply Quiver.Hom.unop_inj
      change (f + g)ᘁ = fᘁ + gᘁ
      simp [rightAdjointMate,Preadditive.add_comp,Preadditive.comp_add] }
  let : e.functor.Linear k := {
    map_smul := by
      intro X Y f r
      apply Quiver.Hom.unop_inj
      change (r • f)ᘁ = r • fᘁ
      simp [rightAdjointMate,Linear.smul_comp,Linear.comp_smul] }
  let i : op (𝟙_ C) ≅ e.functor.obj (𝟙_ C) :=
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).op
  let := CategoryTheory.Equivalence.inverseLinear k e
  let : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  let : e.symm.functor.Linear k := ‹e.inverse.Linear k›
  exact ProjectiveNakayama.Pair.transportAlong k e.symm
    (e.inverse.mapIso i ≪≫ e.unitIso.symm.app _) (e.unitIso.symm.app _)
    (modularPair k C).nakayama

end CatLib.Radford

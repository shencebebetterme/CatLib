/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:17:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeCoefficients
public import CatLib.TensorCategory.Equivariantization.GeneratorAction
public import CatLib.CategoryTheory.Monoidal.TensorGenerators

/-!
# The action on the relative center of a graded category

Restriction from the Drinfeld center generates the relative center
under retracts. The transported coefficients therefore extend to an
action on the whole category. The equivariance on the generators
determines the tensorators.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
open CategoricalGroupAction

variable [Fact γ.NeutralNonzero] (hf : γ.IsFaithful)

/-- The action on the full subcategory of restrictions. -/
def restrictionAction : GeneratorAction G (J).obj where
  dense := γ.relativeRetracts
  move g _ _ f := γ.translatedCoefficient hf g f
  id := γ.translatedCoefficient_id hf
  comp g _ _ _ f p := γ.translatedCoefficient_comp hf g f p
  one := γ.translatedCoefficient_one hf
  mul g h _ _ f := γ.translatedCoefficient_mul hf g h f

/-- The action on the relative center, before specifying tensorators. -/
@[instance_reducible] def relativeAction : CategoricalGroupAction G R :=
  (γ.restrictionAction hf).action

/-- Equivariant structures on restricted objects inducing the prescribed
transport on all relative morphisms. -/
structure RelativeTranslation [CategoricalGroupAction G R] where
  u (g : G) (Z : Center C) : (act R g).obj ((J).obj Z) ≅ (J).obj Z
  move (g : G) {Z W : Center C} (f : (J).obj Z ⟶ (J).obj W) :
    (act R g).map f ≫ (u g W).hom = (u g Z).hom ≫ γ.translatedCoefficient hf g f
  mul (g h : G) (Z : Center C) : (mulIso R g h).hom.app ((J).obj Z) ≫ (u (g*h) Z).hom =
    (act R g).map (u h Z).hom ≫ (u g Z).hom
  one (Z : Center C) : (oneIso G R).hom.app ((J).obj Z) = (u 1 Z).hom

/-- The action constructed by splitting the translated projectors realizes
these equivariant structures. -/
def relativeTranslation :
    letI := γ.relativeAction hf
    γ.RelativeTranslation hf := by
  letI := γ.relativeAction hf
  let s := γ.restrictionAction hf
  refine ⟨s.u, s.map_u, fun g h Z => s.product_hom g h rfl Z, ?_⟩
  intro Z
  apply (cancel_mono (s.u 1 Z).inv).mp
  rw [Iso.hom_inv_id]
  have e : (s.u 1 Z).inv = s.unit.inv.app ((J).obj Z) := by
    apply (cancel_epi (s.u 1 Z).hom).mp
    rw [Iso.hom_inv_id, ← s.unit_hom, Iso.hom_inv_id_app]
  rw [e]
  exact (oneIso G R).hom_inv_id_app _

namespace RelativeTranslation

variable {γ hf}
variable [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] (s : RelativeTranslation γ hf)
local notation "T" g:max => act R g

attribute [reassoc] move mul

omit [Fact γ.NeutralNonzero] in
@[reassoc] theorem map_u (g : G) {Z W : Center C} (f : Z ⟶ W) :
    (T g).map ((J).map f) ≫ (s.u g W).hom = (s.u g Z).hom ≫ (J).map f := by
  rw [s.move, γ.translatedCoefficient_map]

def tensorOnImage (g : G) (p : Center C × Center C) :
    (T g).obj ((J).obj p.1) ⊗ (T g).obj ((J).obj p.2) ≅
      (T g).obj ((J).obj p.1 ⊗ (J).obj p.2) :=
  tensorIso (s.u g _) (s.u g _) ≪≫ (s.u g (p.1 ⊗ p.2)).symm

omit [Fact γ.NeutralNonzero] in
theorem tensorOnImage_natural (g : G) {p q : Center C × Center C}
    (f : ((J).obj p.1,(J).obj p.2) ⟶ ((J).obj q.1,(J).obj q.2)) :
    ((T g).map f.1 ⊗ₘ (T g).map f.2) ≫ (s.tensorOnImage g q).hom =
      (s.tensorOnImage g p).hom ≫ (T g).map (f.1 ⊗ₘ f.2) := by
  apply (cancel_mono (s.u g (q.1 ⊗ q.2)).hom).mp
  have h := s.move g (Z := p.1 ⊗ p.2) (W := q.1 ⊗ q.2) (f.1 ⊗ₘ f.2)
  rw [γ.translatedCoefficient_tensor] at h
  simp only [tensorOnImage, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom, s.move, s.move, tensorHom_comp_tensorHom]

omit [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] in
theorem dense : GeneratesByRetracts (J).obj := γ.relativeRetracts

/-- Tensorator extended simultaneously in both variables. -/
def tensorator (g : G) :
    (T g).prod (T g) ⋙ tensor R ≅ tensor R ⋙ (T g) :=
  let d := dense (γ := γ)
  (d.prod d).extendIso (F := (T g).prod (T g) ⋙ tensor R) (H := tensor R ⋙ (T g))
    (s.tensorOnImage g) (s.tensorOnImage_natural g)

@[reassoc] theorem tensorator_u (g : G) (Z W : Center C) :
    (s.tensorator g).hom.app ((J).obj Z, (J).obj W) ≫ (s.u g (Z ⊗ W)).hom =
      (s.u g Z).hom ⊗ₘ (s.u g W).hom := by
  let d := dense (γ := γ)
  have eq := (d.prod d).extendIso_hom (F := (T g).prod (T g) ⋙ tensor R) (H := tensor R ⋙ (T g))
    (s.tensorOnImage g) (s.tensorOnImage_natural g) (Z,W)
  exact (congrArg (· ≫ (s.u g (Z ⊗ W)).hom) eq).trans
    (by simp only [tensorOnImage, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id])

end RelativeTranslation
end CatLib.FusionGrading

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:01:54 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Rep.Pseudonatural
public import CatLib.TwoCategory.Morita.Intertwiner

/-! # Recovering intertwiners from pseudonaturality

The component at the single object carries a lineator given by the
inverse naturality comparison. The two pseudonaturality laws for
identity and composite arrows give the two module functor axioms.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.WeakAction
open CategoryTheory Pseudofunctor StrongTrans MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Morita.Actions
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v t
variable {k : Type u} [Field k] {A : Type t} [Category.{v} A] [MonoidalCategory A]
    {M N : WeakAction k A} (η : M.deloop ⟶ N.deloop)
local notation "pt" => MonoidalSingleObj.star Aᴹᵒᵖ

/-- The linear functor at the unique object. -/
abbrev component : M.carrier ⥤ N.carrier := (η.app pt).obj
local notation "J" => component η

/-- The inverse pseudonaturality comparison at a symmetry and an object. -/
abbrev lineatorOfStrong (a : A) (m : M) : a ⊙ₗ (J).obj m ⟶ (J).obj (a ⊙ₗ m) :=
  (η.naturality (a := pt) (b := pt) (mop a)).inv.hom.app m

/-- Give the underlying functor the lineator read off from the
pseudonaturality isomorphism. -/
@[instance_reducible] def componentLax : (J).LaxLeftLinear A where
  μₗ := lineatorOfStrong η
  μₗ_naturality_left {a b} f m := by
    have h := naturality_square η (x := pt) (y := pt) (a := mop a) (b := mop b) f.mop
    exact congrArg (fun t => t.hom.app m) h
  μₗ_naturality_right a _ _ f := (η.naturality (mop a)).inv.hom.naturality f
  μₗ_associativity a b m := by
    have h := congrArg (fun t => t.hom.app m)
      (comp_square η (x := pt) (y := pt) (z := pt) (mop b) (mop a))
    change lineatorOfStrong η (a ⊗ b) m ≫ (J).map (αₗ a b m).hom =
      (αₗ a b ((J).obj m)).hom ≫ 𝟙 _ ≫ a ⊴ₗ lineatorOfStrong η b m ≫ 𝟙 _ ≫
        lineatorOfStrong η a (b ⊙ₗ m) ≫ 𝟙 _ at h
    rw [Category.id_comp, Category.id_comp, Category.comp_id] at h
    exact h
  μₗ_unitality m := by
    have h := congrArg (fun t => t.hom.app m) (unit_square η pt)
    change (λₗ[A] ((J).obj m)).hom =
      lineatorOfStrong η (𝟙_ A) m ≫ (J).map (λₗ[A] m).hom ≫ 𝟙 _ ≫ 𝟙 _ at h
    rw [Category.id_comp, Category.comp_id] at h
    exact h

/-- Recover the intertwiner without changing its underlying functor. -/
def recover : M ⟶ N := by
  letI := componentLax η
  let (a : A) (m : M) : IsIso (μₗ (J) a m) := by
    let F := (rightExactLinear k M.carrier N.carrier).ι
    exact Iso.isIso_inv ((F.mapIso (η.naturality (mop a))).app m)
  exact ⟨{ toFunctor := J, linear := ModuleInternalHom.leftLinearOfIsIso (C := A) J },
    (η.app pt).property⟩

/-- Applying the comparison to the recovered functor gives the original
transformation, via identity components. -/
def strongRecover : strong (recover η) ≅ η :=
  StrongTrans.isoMk (fun x => by cases x; exact Iso.refl _) (by
    rintro ⟨⟩ ⟨⟩ f
    change Bicategory.whiskerLeft _ (𝟙 _) ≫ _ = _ ≫ Bicategory.whiskerRight (𝟙 _) _
    rw [Bicategory.whiskerLeft_id, Category.id_comp, Bicategory.id_whiskerRight, Category.comp_id]
    apply Iso.ext_iff.mp
    have h : (η.naturality f).symm = intertwine (recover η) (unmop f) := Iso.ext rfl
    exact congrArg Iso.symm h)

/-- The module-functor description of intertwiners agrees with the
pseudonatural one, including all modifications. -/
instance (M N : WeakAction k A) : (onIntertwiners M N).IsEquivalence where
  essSurj := ⟨fun η => ⟨recover η, ⟨strongRecover η⟩⟩⟩

end CatLib.TwoCategory.Pointed.WeakAction

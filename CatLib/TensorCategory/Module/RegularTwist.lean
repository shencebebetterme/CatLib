/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:50:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimodulePresentation
public import CatLib.TensorCategory.Module.BimoduleBaseChange

/-! # Twisting the regular bimodule by an algebra endomorphism

The outer left action changes by restriction. The balanced quotient is
unchanged, so the left unitor implements composition of endomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits MonObj
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : Mon C}

/-- Restrict only the left action on the regular bimodule. -/
def regularTwist (f : A ⟶ A) : Bimod A A := by
  let M := Bimod.regular A
  letI := Mod.scalarRestriction f.hom (right M)
  exact ofLeftAction A (right M)

theorem regularTwist_left (f : A ⟶ A) :
    (regularTwist f).actLeft = f.hom ▷ A.X ≫ μ[A.X] := by
  change (f.hom ⊗ₘ 𝟙 A.X) ≫ μ[A.X] = _
  rw [tensorHom_id]

def regularTwist_id (A : Mon C) : regularTwist (𝟙 A) ≅ Bimod.regular A :=
  Bimod.isoOfIso (Iso.refl A.X) (by
    rw [regularTwist_left]
    change (𝟙 A.X ▷ A.X ≫ μ[A.X]) ≫ 𝟙 _ = A.X ◁ 𝟙 _ ≫ μ[A.X]
    simp) (by
    change μ[A.X] ≫ 𝟙 _ = 𝟙 A.X ▷ A.X ≫ μ[A.X]
    simp)

/-- The action of an algebra on its regular module detects its morphisms. -/
theorem regular_action_injective {V : C} {f g : V ⟶ A.X}
    (h : f ▷ A.X ≫ μ[A.X] = g ▷ A.X ≫ μ[A.X]) : f = g := by
  apply ((rightModuleMonad A.X).adj.homEquiv V (RightModules.regular A.X)).symm.injective
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
  exact Monad.Algebra.Hom.ext h

/-- A commuting left action on the regular module is an algebra endomorphism. -/
theorem exists_regularTwist (P : Bimod A A) (e : right P ≅ RightModules.regular A.X) :
    ∃ f : A ⟶ A, Nonempty (P ≅ regularTwist f) := by
  let : IsMonHom (Iso.refl A.X).hom := inferInstanceAs (IsMonHom (𝟙 A.X))
  let a := ModObj.ofIso (Iso.refl A.X) e
  let R := RightModules.regular A.X
  let Q := @ofLeftAction _ _ _ A A R a
  let t : P ≅ Q := isoOfRightIso e (by
    change γ[A.X,right P] ≫ e.hom =
      A.X ⊴ₗ e.hom ≫ (𝟙 A.X ⊙ₗₘ e.inv) ≫ γ[A.X,right P] ≫ e.hom
    rw [id_actionHom, ← actionHomRight_comp_assoc, Iso.hom_inv_id, actionHomRight_id,
      Category.id_comp])
  let E := (rightModuleMonad A.X).adj.homEquiv A.X R
  let f : A.X ⟶ A.X := E a.smul
  have eq : f ▷ A.X ≫ μ[A.X] = Q.actLeft := by
    have t' := congrArg Monad.Algebra.Hom.f (E.symm_apply_apply a.smul)
    unfold E at t'
    rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv] at t'
    unfold f E
    rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
    exact t'
  have unity : η[A.X] ▷ A.X ≫ Q.actLeft = (λ_ A.X).hom := Q.one_actLeft
  have assoc : μ[A.X] ▷ A.X ≫ Q.actLeft =
      (α_ A.X A.X A.X).hom ≫ A.X ◁ Q.actLeft ≫ Q.actLeft := Q.left_assoc
  have un : η[A.X] ≫ f = η[A.X] := by
    apply regular_action_injective (A := A)
    rw [comp_whiskerRight, Category.assoc, eq, unity, MonObj.one_mul]
  have mul : μ[A.X] ≫ f = (f ⊗ₘ f) ≫ μ[A.X] := by
    apply regular_action_injective (A := A)
    rw [comp_whiskerRight, Category.assoc, eq, assoc, ← eq, comp_whiskerRight,
      Category.assoc, MonObj.mul_assoc]
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      associator_naturality_left_assoc, whiskerLeft_comp]
    rw [whisker_exchange_assoc f μ[A.X], whisker_exchange_assoc f (f ▷ A.X)]
  let : IsMonHom f := ⟨un,mul⟩
  let F : A ⟶ A := Mon.Hom.mk f
  refine ⟨F,⟨t ≪≫ Bimod.isoOfIso (Iso.refl A.X) ?_ ?_⟩⟩
  · rw [regularTwist_left]
    change Q.actLeft ≫ 𝟙 A.X = A.X ◁ 𝟙 A.X ≫ f ▷ A.X ≫ μ[A.X]
    rw [whiskerLeft_id, Category.id_comp]
    exact (Category.comp_id Q.actLeft).trans eq.symm
  · change μ[A.X] ≫ 𝟙 _ = 𝟙 A.X ▷ A.X ≫ μ[A.X]
    simp

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The product of the twists by f and g is the twist by g after f. -/
def regularTwist_comp (f g : A ⟶ A) :
    (regularTwist f).tensorBimod (regularTwist g) ≅ regularTwist (f ≫ g) := by
  let P := regularTwist f
  let Q := regularTwist g
  let E := Bimod.leftUnitorBimod Q
  let e := (Bimod.forget A (B := A)).mapIso E
  refine Bimod.isoOfIso e ?_ E.hom.right_act_hom
  let p := tensorProjection P Q
  have hp : p ≫ e.hom = Q.actLeft := coequalizer.π_desc ..
  let : Epi (A.X ◁ p) := (tensorLeft A.X).map_epi (coequalizer.π _ _)
  apply (cancel_epi (A.X ◁ p)).mp
  rw [tensorProjection_left_assoc, hp, ← whiskerLeft_comp_assoc, hp]
  have t : (regularTwist (f ≫ g)).actLeft = f.hom ▷ Q.X ≫ Q.actLeft := by
    rw [regularTwist_left]
    change (f.hom ≫ g.hom) ▷ A.X ≫ μ[A.X] = f.hom ▷ A.X ≫ (regularTwist g).actLeft
    rw [regularTwist_left,comp_whiskerRight,Category.assoc]
  rw [t]
  change (α_ A.X A.X Q.X).inv ≫ (regularTwist f).actLeft ▷ Q.X ≫ Q.actLeft =
    A.X ◁ Q.actLeft ≫ f.hom ▷ Q.X ≫ Q.actLeft
  rw [whisker_exchange_assoc f.hom Q.actLeft, regularTwist_left f,
    comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
    Q.left_assoc, Iso.inv_hom_id_assoc]

end CatLib.Bimodule

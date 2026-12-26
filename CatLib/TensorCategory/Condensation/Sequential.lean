/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:57:33 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.ExtensionEquivalence
public import CatLib.TensorCategory.Module.ModuleBaseChange

/-! # Successive local module categories

For a commutative algebra `B` in `C_A⁰`, a local `B`-module there has
an ambient action `U(M) ⊗ U(B) ⟶ U(M ⊗_A B) ⟶ U(M)`. Its action of
`A` is recovered by restriction along `A ⟶ U(B)`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

/-- Locality survives restriction along `u : A ⟶ B` by naturality of monodromy. -/
theorem isLocalModule_restrict {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {A B : C} [MonObj A] [MonObj B] (u : A ⟶ B) [IsMonHom u]
    (M : RightModules B) (h : IsLocalModule B M) :
    IsLocalModule A ((RightModules.restrictScalars u).obj M) := by
  change (doubleBraiding M.A A).hom ≫ M.A ◁ u ≫ M.a = M.A ◁ u ≫ M.a
  have nat : M.A ◁ u ≫ (doubleBraiding M.A B).hom = (doubleBraiding M.A A).hom ≫ M.A ◁ u := by
    simp [doubleBraiding]
  rw [← Category.assoc, ← nat, Category.assoc, h]

namespace LocalModules

/-- Restrict an action along a morphism of algebras. Locality is inherited
from the image of the underlying module under restriction of scalars. -/
def restrictScalars {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {A B : C} [MonObj A] [MonObj B] (u : A ⟶ B) [IsMonHom u] : LocalModules B ⥤ LocalModules A :=
  (IsLocalModule A).lift ((IsLocalModule B).ι ⋙ RightModules.restrictScalars u)
    (fun M => isLocalModule_restrict u M.obj M.property)

open RightModules
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  (B : CommMon (LocalModules A))
local notation "F" => forget A
local notation "D" => ambientAlgebra A

/-- Compose the relative action with the balanced projection `q_{M,B}`. -/
abbrev flatten : RightModules B.X ⥤ RightModules ((D).obj B).X :=
  laxImage (F) B.toMon

@[reassoc] theorem flatten_action (M : RightModules B.X) :
    ((flatten A B).obj M).a = tensorQuotient M.A.obj B.X.obj ≫ (F).map M.a := by
  change Functor.LaxMonoidal.μ (F) M.A B.X ≫ _ = _
  rw [forget_tensorator]

/-- Restricting the flattened action along the extension map recovers `ρ_M^A`. -/
@[reassoc] theorem flatten_restrict_action (M : RightModules B.X) :
    M.A.obj.A ◁ (extensionMap A B).hom.hom ≫ ((flatten A B).obj M).a = M.A.obj.a := by
  rw [flatten_action]
  have nat := Functor.LaxMonoidal.μ_natural_right (F) M.A η[B.X]
  simp only [forget_tensorator] at nat
  change (F).obj M.A ◁ (F).map η[B.X] ≫ _ ≫ _ = _
  rw [← Category.assoc, nat, Category.assoc, ← Functor.map_comp]
  erw [M.action.unit]
  exact quotient_rightUnitor A M.A.obj

/-- A relative module is local exactly when its flattened action is local.
Both monodromies agree after precomposition with `q_{M,B}`. -/
theorem flatten_local_iff (M : RightModules B.X) :
    IsLocalModule ((D).obj B).X ((flatten A B).obj M) ↔ IsLocalModule B.X M := by
  let q := tensorQuotient M.A.obj B.X.obj
  have mono : q ≫ (F).map (doubleBraiding M.A B.X).hom =
      (doubleBraiding M.A.obj.A B.X.obj.A).hom ≫ q := by
    simp only [q, doubleBraiding, Iso.trans_hom, Functor.map_comp, Category.assoc]
    erw [quotient_braiding_assoc, quotient_braiding]
  change (doubleBraiding M.A.obj.A B.X.obj.A).hom ≫ ((flatten A B).obj M).a =
      ((flatten A B).obj M).a ↔ (doubleBraiding M.A B.X).hom ≫ M.a = M.a
  rw [flatten_action, ← Category.assoc, ← mono, Category.assoc, ← Functor.map_comp]
  exact ⟨fun h => (F).map_injective ((cancel_epi q).mp h), fun h => by rw [h]⟩

/-- Forget one stage of condensation, `(C_A⁰)_B⁰ ⥤ C_{U(B)}⁰`. -/
def flattenLocal : LocalModules B.X ⥤ LocalModules ((D).obj B).X :=
  (IsLocalModule _).lift ((IsLocalModule B.X).ι ⋙ flatten A B)
    (fun M => (flatten_local_iff A B M.obj).mpr M.property)

/-- Every map of flattened modules preserves the recovered `A`-action and
descends uniquely to a map of relative `B`-modules. -/
def flattenFullyFaithful : (flatten A B).FullyFaithful where
  preimage {M N} f := by
    let m : M.A ⟶ N.A := (IsLocalModule A).homMk {
      f := f.f
      h := by
        rw [← flatten_restrict_action A B N, ← flatten_restrict_action A B M]
        change f.f ▷ A ≫ N.A.obj.A ◁ _ ≫ _ = (_ ≫ _) ≫ f.f
        erw [← whisker_exchange_assoc, Category.assoc, f.h]
        rfl }
    refine ⟨m, ?_⟩
    apply (F).map_injective
    apply (cancel_epi (tensorQuotient M.A.obj B.X.obj)).mp
    change _ ≫ (F).map (m ▷ B.X ≫ N.a) = _ ≫ (F).map (M.a ≫ m)
    have nat := Functor.LaxMonoidal.μ_natural_left (F) m B.X
    simp only [forget_tensorator] at nat
    rw [Functor.map_comp, ← Category.assoc, ← nat, Category.assoc, ← flatten_action,
      Functor.map_comp, ← Category.assoc, ← flatten_action]
    exact f.h
  map_preimage _ := Monad.Algebra.Hom.ext rfl
  preimage_map _ := Monad.Algebra.Hom.ext ((IsLocalModule A).hom_ext (Monad.Algebra.Hom.ext rfl))

/-- Restrict a local module over `U(B)` to the base algebra of the extension. -/
def restrictLocal (M : LocalModules ((D).obj B).X) : LocalModules A := by
  let u : A ⟶ ((D).obj B).X := (extensionMap A B).hom.hom
  let : IsMonHom u := (extensionMap A B).hom.isMonHom_hom
  exact (restrictScalars u).obj M

private theorem leftAction_extension :
    B.X.obj.action.braidedLeftAction = (extensionMap A B).hom.hom ▷ B.X.obj.A ≫ μ[((D).obj B).X] := by
  let U := ((D).obj B).X
  let : IsCommMonObj U := ((D).obj B).comm
  change (β_ A B.X.obj.A).hom ≫ B.X.obj.a = _
  rw [← action_eq_extension A B]
  change (β_ A U).hom ≫ U ◁ (extensionMap A B).hom.hom ≫ μ[U] = _
  erw [← BraidedCategory.braiding_naturality_left_assoc, IsCommMonObj.mul_comm]
  rfl

theorem liftAction_balanced (M : LocalModules ((D).obj B).X) :
    (restrictLocal A B M).obj.a ▷ B.X.obj.A ≫ M.obj.a =
      (α_ M.obj.A A B.X.obj.A).hom ≫ M.obj.A ◁ B.X.obj.action.braidedLeftAction ≫ M.obj.a := by
  let u := (extensionMap A B).hom.hom
  rw [leftAction_extension]
  change (M.obj.A ◁ u ≫ M.obj.a) ▷ B.X.obj.A ≫ _ = _
  simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  have eq := M.obj.assoc
  change ((α_ _ _ _).hom ≫ M.obj.A ◁ μ[((D).obj B).X]) ≫ M.obj.a = M.obj.a ▷ _ ≫ M.obj.a at eq
  erw [← eq, Category.assoc]
  erw [associator_naturality_middle_assoc]
  rfl

/-- The ambient module action induces `M ⊗_A B ⟶ M` on restricted local modules. -/
def liftAction (M : LocalModules ((D).obj B).X) : restrictLocal A B M ⊗ B.X ⟶ restrictLocal A B M := by
  let N := (restrictLocal A B M).obj
  let a := tensorDesc N B.X.obj M.obj.a (liftAction_balanced A B M)
  have qa : tensorQuotient N B.X.obj ≫ a = M.obj.a := tensorQuotient_desc ..
  refine (IsLocalModule A).homMk ⟨a, ?_⟩
  apply (cancel_epi (tensorQuotient N B.X.obj ▷ A)).mp
  change _ ≫ a ▷ A ≫ N.a = _ ≫ (N ⊗ B.X.obj).a ≫ a
  rw [← comp_whiskerRight_assoc, qa, tensorQuotient_action_assoc, qa, ← action_eq_extension A B,
    whiskerLeft_comp, Category.assoc]
  change M.obj.a ▷ A ≫ M.obj.A ◁ (extensionMap A B).hom.hom ≫ M.obj.a = _
  erw [← whisker_exchange_assoc, ← associator_naturality_right_assoc]
  have eq := M.obj.assoc.symm
  change M.obj.a ▷ _ ≫ M.obj.a = ((α_ _ _ _).hom ≫ M.obj.A ◁ μ[((D).obj B).X]) ≫ M.obj.a at eq
  erw [eq, Category.assoc]
  rfl

@[reassoc] theorem quotient_liftAction (M : LocalModules ((D).obj B).X) :
    tensorQuotient (restrictLocal A B M).obj B.X.obj ≫ (F).map (liftAction A B M) = M.obj.a :=
  tensorQuotient_desc _ _ _ (liftAction_balanced A B M)

theorem liftAction_unit (M : LocalModules ((D).obj B).X) :
    restrictLocal A B M ◁ η[B.X] ≫ liftAction A B M = (ρ_ _).hom := by
  let N := restrictLocal A B M
  apply (F).map_injective
  apply (cancel_epi (tensorQuotient N.obj (𝟙_ (RightModules A)))).mp
  have nat := Functor.LaxMonoidal.μ_natural_right (F) N η[B.X]
  simp only [forget_tensorator] at nat
  rw [Functor.map_comp, ← Category.assoc]
  erw [← nat, Category.assoc, quotient_liftAction, quotient_rightUnitor]
  rfl

theorem liftAction_assoc (M : LocalModules ((D).obj B).X) :
    restrictLocal A B M ◁ μ[B.X] ≫ liftAction A B M = (α_ _ _ _).inv ≫ liftAction A B M ▷ B.X ≫ liftAction A B M := by
  let N := restrictLocal A B M
  let G := forget A
  let (X Y : LocalModules A) : Epi (Functor.LaxMonoidal.μ G X Y) := by
    rw [forget_tensorator]; infer_instance
  let (X Y Z : LocalModules A) : Epi (G.obj X ◁ Functor.LaxMonoidal.μ G Y Z) := by
    rw [forget_tensorator]; infer_instance
  have act : Functor.LaxMonoidal.μ G N B.X ≫ G.map (liftAction A B M) = M.obj.a := by
    rw [forget_tensorator]; exact quotient_liftAction A B M
  have prod : Functor.LaxMonoidal.μ G B.X B.X ≫ G.map μ[B.X] = μ[((D).obj B).X] := rfl
  apply G.map_injective
  apply (cancel_epi (Functor.LaxMonoidal.μ G N (B.X ⊗ B.X))).mp
  apply (cancel_epi (G.obj N ◁ Functor.LaxMonoidal.μ G B.X B.X)).mp
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_right_assoc,
    ← whiskerLeft_comp_assoc, prod, act, Functor.LaxMonoidal.associativity_inv_assoc,
    ← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc, act]
  exact M.obj.action.assoc

/-- Recover a module in two stages by factoring its action through `⊗_A`. -/
def unflattenObj (M : LocalModules ((D).obj B).X) : RightModules B.X :=
  ofAction ⟨liftAction A B M, liftAction_unit A B M, liftAction_assoc A B M⟩

/-- Flattening the reconstructed module gives the original ambient action. -/
def flattenUnflattenIso (M : LocalModules ((D).obj B).X) :
    (flatten A B).obj (unflattenObj A B M) ≅ M.obj :=
  Monad.Algebra.isoMk (Iso.refl _) (by
    change 𝟙 _ ▷ _ ≫ M.obj.a = ((flatten A B).obj (unflattenObj A B M)).a ≫ 𝟙 _
    rw [id_whiskerRight, Category.id_comp, Category.comp_id, flatten_action]
    exact (quotient_liftAction A B M).symm)

/-- Sequential condensation gives an equivalence of the underlying local
module categories, `(C_A⁰)_B⁰ ≌ C_{U(B)}⁰`. -/
def sequentialEquivalence : LocalModules B.X ≌ LocalModules ((D).obj B).X := by
  let G := flattenLocal A B
  let ff := flattenFullyFaithful A B
  let full : G.FullyFaithful := {
    preimage := fun f => (IsLocalModule _).homMk (ff.preimage f.hom)
    map_preimage := fun f => ObjectProperty.hom_ext _ (ff.map_preimage f.hom)
    preimage_map := fun f => ObjectProperty.hom_ext _ (ff.preimage_map f.hom) }
  let : G.IsEquivalence := {
    full := full.full
    faithful := full.faithful
    essSurj := ⟨fun M => by
      let N := unflattenObj A B M
      let e := flattenUnflattenIso A B M
      let : Mono e.hom.f := inferInstanceAs (Mono (𝟙 M.obj.A))
      let L : LocalModules B.X := ⟨N, (flatten_local_iff A B N).mp (isLocalModule_of_mono e.hom M.property)⟩
      exact ⟨L, ⟨(IsLocalModule _).isoMk e⟩⟩⟩ }
  exact G.asEquivalence

end LocalModules
end CatLib

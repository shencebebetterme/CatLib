/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:11:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Comonoidal

/-! # Tensor and unit maps of the lifted functors -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w r
variable {D : Type u} [Category.{v} D] {C : D → Type w} [∀ i, Category.{r} (C i)]
    (T : Polyad C) {i j k l : D}
open Functor.OplaxMonoidal
variable [∀ i, MonoidalCategory (C i)] [T.Comonoidal]
variable [T.Exact]
attribute [local instance] Exact.preserves
variable (a : j ⟶ i)

def counit : (T.arrow a).obj (𝟙_ (T.Fiber j)) ⟶ 𝟙_ (T.Fiber i) :=
  T.descend a _ _ (η (T.F a))
    (Comonoidal.mul_one (T := T) a (𝟙 j) (Category.id_comp a))
    (Comonoidal.mul_one (T := T) (𝟙 i) a (Category.comp_id a)).symm

@[reassoc] theorem π_counit :
    T.π a (𝟙_ (T.Fiber j)) ≫ (T.counit a).f = η (T.F a) := T.π_descend ..

def split (X Y : T.Fiber j) :
    (T.arrow a).obj (X ⊗ Y) ⟶ (T.arrow a).obj X ⊗ (T.arrow a).obj Y :=
  T.descend a _ _ (δ (T.F a) X.A Y.A ≫ (T.π a X ⊗ₘ T.π a Y)) (by
    change (T.src a).app (X.A ⊗ Y.A) ≫ _ =
      (T.F a).map (δ (T.F (𝟙 j)) X.A Y.A ≫ (X.a ⊗ₘ Y.a)) ≫ _
    unfold src
    erw [Comonoidal.mul_tensor_assoc,Functor.map_comp,Category.assoc,← δ_natural_assoc,
      tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,T.balance,T.balance]) (by
    change (T.F (𝟙 i)).map _ ≫ δ (T.F (𝟙 i)) _ _ ≫
      (((T.arrow a).obj X).a ⊗ₘ ((T.arrow a).obj Y).a) =
      (T.tgt a).app (X.A ⊗ Y.A) ≫ _
    unfold tgt
    erw [Comonoidal.mul_tensor_assoc,Functor.map_comp,Category.assoc,← δ_natural_assoc,
      tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,T.map_π_act,T.map_π_act])

@[reassoc] theorem π_split (X Y : T.Fiber j) :
    T.π a (X ⊗ Y) ≫ (T.split a X Y).f = δ (T.F a) X.A Y.A ≫ (T.π a X ⊗ₘ T.π a Y) :=
  T.π_descend ..

theorem split_nat {X Y U V : T.Fiber j} (f : X ⟶ Y) (g : U ⟶ V) :
    T.split a X U ≫ ((T.arrow a).map f ⊗ₘ (T.arrow a).map g) =
      (T.arrow a).map (f ⊗ₘ g) ≫ T.split a Y V := by
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (T.π a (X ⊗ U))).mp
  change T.π a (X ⊗ U) ≫ (T.split a X U).f ≫ (((T.arrow a).map f).f ⊗ₘ ((T.arrow a).map g).f) =
    T.π a (X ⊗ U) ≫ ((T.arrow a).map (f ⊗ₘ g)).f ≫ (T.split a Y V).f
  erw [T.π_split_assoc,T.π_map_assoc,T.π_split,tensorHom_comp_tensorHom,T.π_map,T.π_map,
    ← δ_natural_assoc (T.F a) f.f g.f,tensorHom_comp_tensorHom]

@[instance_reducible] def arrowOplax : (T.arrow a).OplaxMonoidal where
  η := T.counit a
  δ := T.split a
  δ_natural_left f X := by simpa using T.split_nat a f (𝟙 X)
  δ_natural_right X f := by simpa using T.split_nat a (𝟙 X) f
  oplax_associativity X Y Z := by
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (T.π a ((X ⊗ Y) ⊗ Z))).mp
    change T.π a ((X ⊗ Y) ⊗ Z) ≫ (T.split a _ _).f ≫
      ((T.split a X Y).f ▷ T.carrier a Z) ≫ (α_ _ _ _).hom =
      T.π a ((X ⊗ Y) ⊗ Z) ≫ ((T.arrow a).map (α_ X Y Z).hom).f ≫
        (T.split a _ _).f ≫ (T.carrier a X ◁ (T.split a Y Z).f)
    erw [T.π_split_assoc,T.π_map_assoc,T.π_split_assoc,
      ← tensorHom_id,← id_tensorHom,tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom,
      Category.comp_id,Category.comp_id,T.π_split,T.π_split]
    have l := tensorHom_comp_tensorHom (δ (T.F a) X.A Y.A) (𝟙 ((T.F a).obj Z.A))
      (T.π a X ⊗ₘ T.π a Y) (T.π a Z)
    have r := tensorHom_comp_tensorHom (𝟙 ((T.F a).obj X.A)) (δ (T.F a) Y.A Z.A)
      (T.π a X) (T.π a Y ⊗ₘ T.π a Z)
    rw [Category.id_comp,tensorHom_id] at l
    rw [Category.id_comp,id_tensorHom] at r
    erw [← l,← r,Category.assoc,associator_naturality,associativity_assoc (T.F a) X.A Y.A Z.A]
    rfl
  oplax_left_unitality X := by
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (T.π a X)).mp
    change T.π a X ≫ (λ_ _).inv =
      T.π a X ≫ ((T.arrow a).map (λ_ X).inv).f ≫ (T.split a _ X).f ≫
      (T.counit a).f ▷ T.carrier a X
    erw [T.π_map_assoc,T.π_split_assoc,← tensorHom_id,tensorHom_comp_tensorHom,
      T.π_counit,Category.comp_id,tensorHom_def,← Category.assoc _ _ (_ ◁ T.π a X),
      ← Category.assoc _ _ (_ ◁ T.π a X),← left_unitality, leftUnitor_inv_naturality]
    rfl
  oplax_right_unitality X := by
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (T.π a X)).mp
    change T.π a X ≫ (ρ_ _).inv =
      T.π a X ≫ ((T.arrow a).map (ρ_ X).inv).f ≫ (T.split a X _).f ≫
      T.carrier a X ◁ (T.counit a).f
    erw [T.π_map_assoc,T.π_split_assoc,← id_tensorHom,tensorHom_comp_tensorHom,
      T.π_counit,Category.comp_id,tensorHom_def',← Category.assoc _ _ (T.π a X ▷ _),
      ← Category.assoc _ _ (T.π a X ▷ _),← right_unitality, rightUnitor_inv_naturality]
    rfl

instance liftComonoidal : T.lift.Comonoidal where
  oplax := T.arrowOplax
  unit_one i := by
    apply Monad.Algebra.Hom.ext
    change ((T.unit i).app _ ≫ T.π (𝟙 i) _) ≫ (T.counit (𝟙 i)).f = 𝟙 _
    erw [Category.assoc,T.π_counit,Comonoidal.unit_one]
    rfl
  unit_tensor i X Y := by
    apply Monad.Algebra.Hom.ext
    change ((T.unit i).app _ ≫ T.π (𝟙 i) _) ≫ (T.split (𝟙 i) X Y).f =
      (((T.unit i).app X.A ≫ T.π (𝟙 i) X) ⊗ₘ ((T.unit i).app Y.A ≫ T.π (𝟙 i) Y))
    erw [Category.assoc,T.π_split,Comonoidal.unit_tensor_assoc,tensorHom_comp_tensorHom]
  mul_one {i j k} a b c p := by
    apply T.compose_ext a b (𝟙_ (T.Fiber k))
    change _ ≫ _ ≫ (T.compose a b p _).f ≫ (T.counit c).f =
      _ ≫ _ ≫ ((T.arrow a).map (T.counit b)).f ≫ (T.counit a).f
    erw [T.π_compose_assoc,T.partial_fac_assoc,T.π_counit,Comonoidal.mul_one,
      T.π_map_assoc,T.π_counit,← Category.assoc,← Functor.map_comp,T.π_counit]
  mul_tensor {i j k} a b c p X Y := by
    apply T.compose_ext a b (X ⊗ Y)
    change _ ≫ _ ≫ (T.compose a b p _).f ≫ (T.split c X Y).f =
      _ ≫ _ ≫ ((T.arrow a).map (T.split b X Y)).f ≫ (T.split a _ _).f ≫
        ((T.compose a b p X).f ⊗ₘ (T.compose a b p Y).f)
    erw [T.π_compose_assoc,T.partial_fac_assoc,T.π_split,Comonoidal.mul_tensor_assoc,
      T.π_map_assoc,T.π_split_assoc,← Category.assoc ((T.F a).map (T.π b (X ⊗ Y))),
      ← Functor.map_comp,T.π_split,Functor.map_comp,Category.assoc,← δ_natural_assoc,
      tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      T.π_compose,T.π_compose,T.partial_fac,T.partial_fac]

end CatLib.Polyad

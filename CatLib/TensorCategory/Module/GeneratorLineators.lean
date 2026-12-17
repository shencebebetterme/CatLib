/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:54:53 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedGeneratorsDescent

/-! # Extending lineators through a dense family of generators

A natural family of lineators `A · J(x) ≅ J(A · x)` is a strong module
structure if the action equations hold at generators detecting linear
right-exact natural transformations. The generators need not be closed
under the actions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v

section
variable {k C D I : Type*} [Field k] {M X : Type u} [Category* C] [Category* D]
    [Category.{v} M] [Category.{v} X] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [Abelian M] [Abelian X] [Linear k M] [Linear k X]

/-- A family of generator isomorphisms descends as soon as the forward
maps commute with every generating arrow. -/
theorem BalancedGenerators.IsDense.liftIso {J : BalancedGenerators C D I M} (hJ : J.IsDense k)
    {F G : M ⥤ X} (hF : rightExactLinear k M X F) (hG : rightExactLinear k M X G)
    (a : ∀ i, F.obj (J.obj i) ≅ G.obj (J.obj i))
    (h : ∀ i j f, J.arrow i j f → F.map f ≫ (a j).hom = (a i).hom ≫ G.map f) :
    ∃ t : F ≅ G, ∀ i, t.hom.app (J.obj i) = (a i).hom := by
  obtain ⟨s,hs⟩ := hJ.lift hF hG (fun i => (a i).hom) h
  obtain ⟨t,ht⟩ := hJ.lift hG hF (fun i => (a i).inv) (by
    intro i j f hf
    apply (cancel_mono (a j).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h i j f hf, Iso.inv_hom_id_assoc])
  refine ⟨⟨s,t,hJ.ext hF hF ?_, hJ.ext hG hG ?_⟩,hs⟩
  · intro i
    rw [NatTrans.comp_app,hs,ht,Iso.hom_inv_id,NatTrans.id_app]
  · intro i
    rw [NatTrans.comp_app,hs,ht,Iso.inv_hom_id,NatTrans.id_app]

end

variable {k C X Y I : Type*} [Field k] [Category* C] [MonoidalCategory C]
    [Category* X] [Category* Y] [MonoidalLeftAction C X] [MonoidalLeftAction C Y] [Abelian X] [Abelian Y] [Linear k X] [Linear k Y]

local notation "L" A:max => actionLeft X A
local notation "L'" A:max => actionLeft Y A

/-- Check the module functor axioms of `J` on any detecting family `G`. -/
@[instance_reducible] def leftLinearOfGenerators (G : I → X)
    (ext : ∀ {F H : X ⥤ Y}, rightExactLinear k X Y F → rightExactLinear k X Y H →
      ∀ {s t : F ⟶ H}, (∀ i, s.app (G i) = t.app (G i)) → s = t)
    (J : X ⥤ Y) (hJ : rightExactLinear k X Y J)
    (act : ∀ A : C, rightExactLinear k X X (L A))
    (act' : ∀ A : C, rightExactLinear k Y Y (L' A))
    (μ : ∀ A : C, J ⋙ L' A ≅ L A ⋙ J)
    (nat : ∀ {A B : C} (f : A ⟶ B) i, f ⊵ₗ J.obj (G i) ≫ (μ B).hom.app (G i) =
      (μ A).hom.app (G i) ≫ J.map (f ⊵ₗ G i))
    (assoc : ∀ A B i, (μ (A ⊗ B)).hom.app (G i) ≫ J.map (αₗ A B (G i)).hom =
      (αₗ A B (J.obj (G i))).hom ≫ A ⊴ₗ (μ B).hom.app (G i) ≫ (μ A).hom.app (B ⊙ₗ G i))
    (unit : ∀ i, (λₗ[C] (J.obj (G i))).hom = (μ (𝟙_ C)).hom.app (G i) ≫ J.map (λₗ[C] (G i)).hom) :
    J.LeftLinear C := by
  letI : J.LaxLeftLinear C := {
    μₗ := fun A x => (μ A).hom.app x
    μₗ_naturality_right := fun A {_ _} g => (μ A).hom.naturality g
    μₗ_naturality_left := by
      intro A B f x
      let z : L A ⟶ L B := (curriedAction C X).map f
      let z' : L' A ⟶ L' B := (curriedAction C Y).map f
      have e := ext (rightExactLinear_comp k Y hJ (act' A)) (rightExactLinear_comp k Y (act B) hJ)
        (s := Functor.whiskerLeft J z' ≫ (μ B).hom)
        (t := (μ A).hom ≫ Functor.whiskerRight z J) (nat f)
      exact NatTrans.congr_app e x
    μₗ_associativity := by
      intro A B x
      let z : L (A ⊗ B) ⟶ L B ⋙ L A := {
        app y := (αₗ A B y).hom
        naturality := by intro i j g; simp }
      let z' : L' (A ⊗ B) ⟶ L' B ⋙ L' A := {
        app y := (αₗ A B y).hom
        naturality := by intro i j g; simp }
      let l : J ⋙ L' (A ⊗ B) ⟶ (L B ⋙ L A) ⋙ J := (μ _).hom ≫ Functor.whiskerRight z J
      let r : J ⋙ L' (A ⊗ B) ⟶ (L B ⋙ L A) ⋙ J :=
        Functor.whiskerLeft J z' ≫ (Functor.associator J (L' B) (L' A)).inv ≫
        Functor.whiskerRight (μ B).hom (L' A) ≫ (Functor.associator (L B) J (L' A)).hom ≫
        Functor.whiskerLeft (L B) (μ A).hom ≫ (Functor.associator (L B) (L A) J).inv
      have e := ext (rightExactLinear_comp k Y hJ (act' (A ⊗ B)))
        (rightExactLinear_comp k Y (rightExactLinear_comp k X (act B) (act A)) hJ)
        (s := l) (t := r) (fun i => by
          simp only [l, r, NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
            Category.id_comp, Category.comp_id]
          exact assoc A B i)
      have q := NatTrans.congr_app e x
      simp only [l,r,NatTrans.comp_app,Functor.associator_hom_app,Functor.associator_inv_app,
        Category.id_comp, Category.comp_id] at q
      exact q
    μₗ_unitality := by
      intro x
      let z : L (𝟙_ C) ⟶ 𝟭 X := {
        app y := (λₗ[C] y).hom
        naturality := by intro i j g; exact (actionUnitIso_hom_naturality (C := C) g).symm }
      let z' : L' (𝟙_ C) ⟶ 𝟭 Y := {
        app y := (λₗ[C] y).hom
        naturality := by intro i j g; exact (actionUnitIso_hom_naturality (C := C) g).symm }
      have e := ext (rightExactLinear_comp k Y hJ (act' (𝟙_ C))) hJ
        (s := Functor.whiskerLeft J z' ≫ J.rightUnitor.hom)
        (t := (μ _).hom ≫ Functor.whiskerRight z J ≫ J.leftUnitor.hom) (fun i => by
          change (λₗ[C] (J.obj (G i))).hom ≫ 𝟙 _ =
            (μ (𝟙_ C)).hom.app (G i) ≫ J.map (λₗ[C] (G i)).hom ≫ 𝟙 _
          erw [Category.comp_id, Category.comp_id]
          exact unit i)
      have q : (λₗ[C] (J.obj x)).hom ≫ 𝟙 _ =
          (μ (𝟙_ C)).hom.app x ≫ J.map (λₗ[C] x).hom ≫ 𝟙 _ := NatTrans.congr_app e x
      erw [Category.comp_id, Category.comp_id] at q
      exact q }
  letI (A : C) (x : X) : IsIso (Functor.LaxLeftLinear.μₗ J A x) :=
    inferInstanceAs (IsIso ((μ A).hom.app x))
  exact ModuleInternalHom.leftLinearOfIsIso (C := C) J

end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:42:19 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Transport
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! # Regular tensor action on a component of a connection

The right translation by an object restricts on the regular component
to tensoring by that object. We use this identification to read the
two parenthesizations of a threefold tensor product in one path basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {𝕜 : Type*} [Field 𝕜] {A C : Type*} [Category* A] [Category* C]
    [Preadditive A] [Linear 𝕜 A] [MonoidalCategory A]
    [Preadditive C] [Linear 𝕜 C] {G X : C ⥤ C} {χ : G ⋙ X ≅ X ⋙ G}
    {U : A} {R S : C}

/-- The regular component, with the usual associator for tensoring on
the right. Binary arrows act as vertical intertwining transformations
on the entire connection. -/
structure Regular (𝕜 : Type*) [Field 𝕜] [Linear 𝕜 A] [Linear 𝕜 C]
    (χ : G ⋙ X ≅ X ⋙ G) (R : C) (U : A) where
  F : A ⥤ C
  add : F.Additive
  lin : F.Linear 𝕜
  ff : F.FullyFaithful
  root : R ≅ F.obj (𝟙_ A)
  a : F ⋙ X ≅ tensorRight U ⋙ F
  mul (f : U ⊗ U ⟶ U) : X ⋙ X ⟶ X
  ev (p : U ⊗ U ⟶ 𝟙_ A) : X ⋙ X ⟶ 𝟭 C
  flat_mul : ∀ f, FlatTri χ (mul f)
  flat_ev : ∀ p, FlatCap χ (ev p)
  mul_app : ∀ f M, (mul f).app (F.obj M) ≫ a.hom.app M =
    X.map (a.hom.app M) ≫ a.hom.app (M ⊗ U) ≫ F.map ((α_ M U U).hom ≫ M ◁ f)
  ev_app : ∀ p M, (ev p).app (F.obj M) =
    X.map (a.hom.app M) ≫ a.hom.app (M ⊗ U) ≫ F.map ((α_ M U U).hom ≫ M ◁ p ≫ (ρ_ M).hom)

namespace Regular
attribute [instance] add lin
variable (r : Regular 𝕜 χ R U) (e : X.obj R ≅ S)

def next {M : A} {B : C} (b : B ≅ r.F.obj M) : X.obj B ≅ r.F.obj (M ⊗ U) :=
  X.mapIso b ≪≫ r.a.app M

def top : S ≅ r.F.obj U := e.symm ≪≫ r.next r.root ≪≫ r.F.mapIso (λ_ U)

def identify {M L : A} {B D : C} (b : B ≅ r.F.obj M) (d : D ≅ r.F.obj L) :
    (M ⟶ L) ≃ₗ[𝕜] (B ⟶ D) :=
  LinearEquiv.ofBijective (r.F.mapLinearMap 𝕜) (r.ff.homEquiv (X := M) (Y := L)).bijective ≪≫ₗ
    (Linear.homCongr 𝕜 b d).symm

theorem identify_apply {M L : A} {B D : C} (b : B ≅ r.F.obj M) (d : D ≅ r.F.obj L)
    (f : M ⟶ L) : r.identify b d f = b.hom ≫ r.F.map f ≫ d.inv := rfl

abbrev two := r.identify (r.next (r.top e)) (r.top e)
abbrev cap := r.identify (r.next (r.top e)) r.root
abbrev three := r.identify (r.next (r.next (r.top e))) (r.top e)
abbrev unit := r.identify (r.next (r.next (r.top e))) r.root

theorem left {M L W : A} {B D Z : C}
    (b : B ≅ r.F.obj M) (d : D ≅ r.F.obj L) (z : Z ≅ r.F.obj W)
    (f : M ⟶ L) (g : L ⊗ U ⟶ W) :
    r.identify (r.next b) z (f ▷ U ≫ g) =
      X.map (r.identify b d f) ≫ r.identify (r.next d) z g := by
  have h : X.map (r.F.map f) ≫ r.a.hom.app L = r.a.hom.app M ≫ r.F.map (f ▷ U) :=
    r.a.hom.naturality f
  simp only [identify_apply,next,Iso.trans_hom,Functor.mapIso_hom,Iso.app_hom,
    Category.assoc,Functor.map_comp]
  rw [← Category.assoc (X.map d.inv),← X.map_comp d.inv,d.inv_hom_id,
    X.map_id,Category.id_comp,← Category.assoc (X.map (r.F.map f)),h,Category.assoc]

theorem leftCap (p : U ⊗ U ⟶ 𝟙_ A) :
    r.three e (p ▷ U ≫ (λ_ U).hom) = X.map (r.cap e p) ≫ e.hom := by
  rw [three,r.left _ r.root]
  simp [identify_apply,top]

theorem right {W : A} {Z : C} (z : Z ≅ r.F.obj W) (f : U ⊗ U ⟶ U) (g : U ⊗ U ⟶ W) :
    r.identify (r.next (r.next (r.top e))) z ((α_ U U U).hom ≫ U ◁ f ≫ g) =
    (r.mul f).app S ≫ r.identify (r.next (r.top e)) z g := by
  have h : (r.mul f).app S ≫ X.map (r.top e).hom =
      X.map (X.map (r.top e).hom) ≫ (r.mul f).app (r.F.obj U) :=
    ((r.mul f).naturality (r.top e).hom).symm
  simp only [identify_apply,next,Iso.trans_hom,Functor.mapIso_hom,Iso.app_hom,
    Category.assoc,Functor.map_comp,← Category.assoc ((r.mul f).app S),h]
  rw [← Category.assoc ((r.mul f).app (r.F.obj U)),r.mul_app]
  simp only [Functor.map_comp,Category.assoc]

theorem rightCap (p : U ⊗ U ⟶ 𝟙_ A) :
    r.three e ((α_ U U U).hom ≫ U ◁ p ≫ (ρ_ U).hom) = (r.ev p).app S := by
  have h : (r.ev p).app S ≫ (r.top e).hom =
      X.map (X.map (r.top e).hom) ≫ (r.ev p).app (r.F.obj U) :=
    ((r.ev p).naturality (r.top e).hom).symm
  rw [← cancel_mono (r.top e).hom,h,r.ev_app]
  simp [three,identify_apply,next]

theorem atRoot (f : U ⊗ U ⟶ U) :
    (r.mul f).app R ≫ e.hom = X.map e.hom ≫ r.two e f := by
  have H : (r.mul f).app R ≫ X.map r.root.hom =
      X.map (X.map r.root.hom) ≫ (r.mul f).app (r.F.obj (𝟙_ A)) :=
    ((r.mul f).naturality r.root.hom).symm
  have he : r.identify (r.next r.root) (r.top e) (λ_ U).hom = e.hom := by
    simp [identify_apply,top]
  have left := r.left (r.next r.root) (r.top e) (r.top e) (λ_ U).hom f
  rw [he] at left
  rw [two,← left,← he,identify_apply,identify_apply]
  have h : (α_ (𝟙_ A) U U).hom ≫ (𝟙_ A) ◁ f ≫ (λ_ U).hom = (λ_ U).hom ▷ U ≫ f := by
    simp
  simp only [next,Iso.trans_hom,Functor.mapIso_hom,Iso.app_hom,
    Category.assoc,Functor.map_comp]
  rw [← Category.assoc ((r.mul f).app R),H,Category.assoc,
    ← Category.assoc ((r.mul f).app _),r.mul_app]
  rw [← Category.assoc, ← Category.assoc]
  simp only [Category.assoc,← r.F.map_comp,h]
  rw [Functor.map_comp,Category.assoc]

theorem evRoot (p : U ⊗ U ⟶ 𝟙_ A) :
    (r.ev p).app R = X.map e.hom ≫ r.cap e p := by
  have H : (r.ev p).app R ≫ r.root.hom =
      X.map (X.map r.root.hom) ≫ (r.ev p).app (r.F.obj (𝟙_ A)) :=
    ((r.ev p).naturality r.root.hom).symm
  have he : r.identify (r.next r.root) (r.top e) (λ_ U).hom = e.hom := by
    simp [identify_apply,top]
  have left := r.left (r.next r.root) (r.top e) r.root (λ_ U).hom p
  rw [he] at left
  rw [cap,← left,← cancel_mono r.root.hom,H,r.ev_app]
  have h : (α_ (𝟙_ A) U U).hom ≫ (𝟙_ A) ◁ p ≫ (ρ_ (𝟙_ A)).hom =
      (λ_ U).hom ▷ U ≫ p := by simp [unitors_inv_equal]
  rw [h]
  simp [identify_apply,next]

end Regular
end CatLib.Connection

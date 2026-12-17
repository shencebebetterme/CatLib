/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:54:04 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.AveragingShift
public import CatLib.FusionCategory.Deformation.FunctorInfinitesimal
public import CatLib.FusionCategory.Deformation.FunctorFormal

/-!
# Ocneanu rigidity for tensor functors in conventional cochains

For a two-cocycle `t` of `F`, average `t(X,Y) ≫ δ(X,Y)` over `Y`. The resulting
natural endomorphism `a` satisfies `d₁ a = t`. This gives `H²_DY(F) = 0` and
trivializes formal deformations by actual monoidal natural isomorphisms.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §§2.7 and 7.
-/

@[expose] public section
noncomputable section

namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

section Faces
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal]

/-- Endomorphism coordinates for a tensorator variation. -/
abbrev TwoCochain.endo (t : TwoCochain F) (X Y : C) : F.obj X ⊗ F.obj Y ⟶ F.obj X ⊗ F.obj Y :=
  t.atPair X Y ≫ δ F X Y

theorem TwoCochain.endo_natural_right (t : TwoCochain F) (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    F.obj X ◁ F.map f ≫ t.endo X Y' = t.endo X Y ≫ F.obj X ◁ F.map f := by
  have ht : F.obj X ◁ F.map f ≫ t.atPair X Y' = t.atPair X Y ≫ F.map (X ◁ f) :=
    (t.app X).naturality f
  rw [endo, endo, ← Category.assoc, ht, Category.assoc, Category.assoc, δ_natural_right]

theorem TwoCochain.endo_natural_left (t : TwoCochain F) {X X' : C} (f : X ⟶ X') (Y : C) :
    F.map f ▷ F.obj Y ≫ t.endo X' Y = t.endo X Y ≫ F.map f ▷ F.obj Y := by
  have ht : F.map f ▷ F.obj Y ≫ t.atPair X' Y = t.atPair X Y ≫ F.map (f ▷ Y) :=
    NatTrans.congr_app (t.naturality f) Y
  rw [endo, endo, ← Category.assoc, ht, Category.assoc, Category.assoc, δ_natural_left]

variable [Preadditive D] [MonoidalPreadditive D] (k : Type*) [CommRing k]
    [Linear k D] [MonoidalLinear k D]

/-- Express the cocycle equation with common last factor `FZ`, ready for averaging. -/
theorem twoCocycle_faces (t : TwoCochain F) (ht : d₂ F k t = 0) (X Y Z : C) :
    ((α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ t.endo Y Z ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv) ≫ μ F X Y ▷ F.obj Z +
      ((α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ μ F Y Z ≫
        t.endo X (Y ⊗ Z) ≫ F.obj X ◁ δ F Y Z ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv) ≫ μ F X Y ▷ F.obj Z =
    t.atPair X Y ▷ F.obj Z + μ F X Y ▷ F.obj Z ≫ t.endo (X ⊗ Y) Z := by
  have h := NatTrans.congr_app (NatTrans.congr_app (NatTrans.congr_app ht X) Y) Z
  rw [d₂_app, NatTrans.app_zero, NatTrans.app_zero, NatTrans.app_zero, sub_eq_zero] at h
  apply (cancel_mono (μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom)).mp
  simp only [TwoCochain.endo, Preadditive.add_comp, Category.assoc,
    Functor.LaxMonoidal.associativity, Iso.inv_hom_id_assoc, whiskerLeft_δ_μ_assoc, δ_μ_assoc, δ_μ, Category.comp_id,
    whiskerLeft_comp]
  simpa only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc] using h

end Faces

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category* C] [Category* D] [MultifusionCategory k C]
    [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D] [Linear k D]
    [MonoidalLinear k D] (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    [∀ X Y : D, Module.Finite k (X ⟶ Y)]

/-- The relative central end provides a primitive of every conventional two-cocycle. -/
theorem twoCocycle_exact (t : TwoCochain F) (ht : d₂ F k t = 0) :
    ∃ a : F ⟶ F, d₁ F k a = t := by
  let hd (X : C) : HasRightDual (F.obj X) :=
    { rightDual := F.obj (Xᘁ), exact := mapExactPairing F X (Xᘁ) }
  choose a ha using fun X => exists_average k F (t.endo X) (fun f => t.endo_natural_right X f)
  let b : F ⟶ F := {
    app := a
    naturality := by
      intro X Y f
      exact ((ha Y).precomp (F.map f)).unique
        (((ha X).postcomp (F.map f)).congr fun Z => (t.endo_natural_left f Z).symm) }
  refine ⟨b, ?_⟩
  ext X Y
  have h₁ := ((ha Y).whiskerLeft (F.obj X)).postcomp (μ F X Y)
  have h₂ := ((ha X).whiskerRight Y).postcomp (μ F X Y)
  have h₃ := (ha (X ⊗ Y)).precomp (μ F X Y)
  have h := ((h₁.add h₂).congr (twoCocycle_faces k t ht X Y)).unique
    ((averages_const k F (t.atPair X Y)).add h₃)
  rw [d₁_app, Preadditive.add_comp, sub_eq_iff_eq_add, add_comm]
  exact h

/-- Ocneanu vanishing `H²_DY(F) = 0` on the conventional cochain complex. -/
theorem subsingleton_H2 : Subsingleton (H2 F k) := by
  constructor
  intro x y
  obtain ⟨x, rfl⟩ := surjective_classOf F k x
  obtain ⟨y, rfl⟩ := surjective_classOf F k y
  exact (classOf_eq_iff F k x y).mpr (twoCocycle_exact k F _ (x - y).property)

/-- Infinitesimal rigidity of a tensor functor, up to monoidal natural isomorphism
reducing to the identity. -/
theorem tensor_infinitesimal_rigidity (x y : TensorDeformation F) : x.Gauge y := by
  have := subsingleton_H2 k F
  exact TensorDeformation.rigidity_of_subsingleton_H2 k x y

/-- Every formal deformation of the monoidal structure on `F` is trivialized by
a monoidal natural isomorphism whose constant coefficient is the identity. -/
theorem tensor_formal_rigidity (x : FormalDeformation F) :
    ∃ e : formalLift F ≅ formalLift F,
      (∀ X, FormalSeries.coeff (e.hom.app X) 0 = 𝟙 (F.obj X)) ∧ x.Trivializes e := by
  have := subsingleton_H2 k F
  exact FormalDeformation.rigidity_of_subsingleton_H2 k x

end CatLib.DavydovYetter

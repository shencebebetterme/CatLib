/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:14:26 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneChange
public import CatLib.TensorCategory.Module.RegularModuleFunctors
public import CatLib.TensorCategory.Module.InducedLineators
public import CatLib.TensorCategory.Module.SliceLineator
public import CatLib.TensorCategory.Module.GeneratorLineators

/-! # Free module categories presented by a Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib.FreeModulePresentation
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CategoryTheory.Prod
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
universe v u
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalLeftAction C N]
    [Abelian C] [Abelian M] [Abelian N] [Linear k C] [Linear k M] [Linear k N]
    {P : Type u} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]

section
variable (C) (I : M ⥤ N)
/-- The exterior functor of a module presented by a generating category. -/
def pair : C × M ⥤ N where
  obj p := p.1 ⊙ₗ I.obj p.2
  map f := f.1 ⊙ₗₘ I.map f.2
  map_id _ := by simp
  map_comp f g := by simp

variable (k) in
/-- Acting on the specified slice presents N as the Deligne product C ⊠ M. -/
def IsFree : Prop :=
  ∃ T : DeligneTensorProduct.{v,u} k C M N, Nonempty (T.tensor.obj ≅ pair C I)

end

variable {I : M ⥤ N} (h : IsFree.{v,u} k C I)

/-- Choose the presentation with exactly the action on pairs. -/
def IsFree.product : DeligneTensorProduct.{v,u} k C M N :=
  h.choose.change h.choose_spec.some

include h in
theorem IsFree.slice : rightExactLinear k M N I :=
  rightExactLinear_of_iso ((h.product.tensor.property.2 (𝟙_ C)))
    (NatIso.ofComponents (fun m => λₗ[C] (I.obj m)) (by
      intro m n f
      change (𝟙 (𝟙_ C) ⊙ₗₘ I.map f) ≫ _ = _
      rw [id_actionHom]
      exact (actionUnitIso_hom_naturality _).symm))

theorem pair_rex (G : M ⥤ P) (g : rightExactLinear k M P G)
    (l : ∀ X : C, rightExactLinear k P P (actionLeft P X))
    (r : ∀ n : P, rightExactLinear k C P (actionRight C n)) :
    rightExactBilinear k C M P (pair C G) := by
  constructor
  · intro m
    exact rightExactLinear_of_iso (r (G.obj m)) (NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X Y f
      change f ⊵ₗ G.obj m ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊙ₗₘ G.map (𝟙 m))
      simp))
  · intro X
    exact rightExactLinear_of_iso (rightExactLinear_comp k P g (l X))
      (NatIso.ofComponents (fun m => Iso.refl _) (by
        intro m n f
        change X ⊴ₗ G.map f ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 X ⊙ₗₘ G.map f)
        simp))

variable (G : M ⥤ P) (H : N ⥤ P) (e : pair C I ⋙ H ≅ pair C G)

abbrev orbit (I : M ⥤ N) (m : M) : ModuleFunctor C C N := actionRightModuleFunctor (I.obj m)

omit [Abelian C] [Abelian M] [Abelian N] in
theorem pair_map (X : C) {Y Z : C} {m n : M} (f : Y ⟶ Z) (g : m ⟶ n) :
    X ⊴ₗ (pair C I).map (f ×ₘ g) ≫ μₗ (orbit I n).toFunctor X Z =
      μₗ (orbit I m).toFunctor X Y ≫ (pair C I).map ((X ◁ f) ×ₘ g) := by
  change X ⊴ₗ (f ⊙ₗₘ I.map g) ≫ (αₗ X Z _).inv = (αₗ X Y _).inv ≫ ((X ◁ f) ⊙ₗₘ I.map g)
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa only [id_actionHom, id_tensorHom] using
    (actionAssocIso_hom_naturality (𝟙 X) f (I.map g)).symm

def onPairs (X : C) : pair C I ⋙ H ⋙ actionLeft P X ≅ pair C I ⋙ actionLeft N X ⋙ H :=
  NatIso.ofComponents (fun p => ModuleFunctor.inducedLineator H (orbit I p.2) (orbit G p.2)
    (fun Y => e.app (Y,p.2)) X p.1) (by
      rintro ⟨Y,m⟩ ⟨Z,n⟩ ⟨f,g⟩
      exact ModuleFunctor.inducedLineator_naturality H (orbit I m) (orbit G m)
        (fun A => e.app (A,m)) (F' := orbit I n) (G' := orbit G n)
        (fun A => e.app (A,n)) (m := Y) (n := Z) X _ _ _ _
        (e.hom.naturality (f ×ₘ g)) (e.hom.naturality ((X ◁ f) ×ₘ g))
        (pair_map X f g) (pair_map X f g))

end CatLib.FreeModulePresentation

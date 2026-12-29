/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:21:46 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.LineatorCocycle
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.Equivariantization.TensorComparisons
import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Equivalences of equivariantizations from the multiplication square

Given an equivalence with natural lineators, the action multiplication
square forces the unit square. If the lineators are monoidal, the induced
equivalence of equivariantizations is a tensor equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction.Lineator
open CategoryTheory MonoidalCategory Functor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {G C D : Type*} [Group G] [Category* C] [Category* D]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D]
    {F : C ⥤ D} (u : ∀ g : G, F ⋙ act D g ≅ act C g ⋙ F)
open MonoidalLeftAction Functor.LaxLeftLinear EquivariantObject
open scoped MonoidalLeftAction
variable (p : ∀ g h, successive u g h = direct u g h)
include p

theorem unit (X : C) :
    (u 1).hom.app X ≫ F.map ((oneIso G C).hom.app X) = (oneIso G D).hom.app (F.obj X) := by
  let g : G := 1
  have q := congrArg (fun e => e.hom.app X) (p g 1)
  change (successive u g 1).hom.app X = (direct u g 1).hom.app X at q
  replace q := congrArg (· ≫ F.map (eqToHom (congrArg (fun i => (act C i).obj X) (mul_one g)))) q
  have n := (u g).hom.naturality ((oneIso G C).hom.app X)
  simp only [Functor.comp_map] at n
  simp only [successive_app,direct_app,Category.assoc] at q
  rw [← F.map_comp,← map_oneIso,transport u (mul_one g),← Category.assoc ((mulIso D g 1).hom.app (F.obj X)),
    ← map_oneIso,← n,← Category.assoc,← Functor.map_comp] at q
  exact (act D g).map_injective ((cancel_mono _).mp q)

theorem product (g h : G) (X : C) :
    (u (g*h)).hom.app X ≫ F.map ((mulIso C g h).inv.app X) =
      (mulIso D g h).inv.app (F.obj X) ≫ (act D g).map ((u h).hom.app X) ≫
        (u g).hom.app ((act C h).obj X) := by
  apply (cancel_epi ((mulIso D g h).hom.app (F.obj X))).mp
  have q := congrArg (fun e => e.hom.app X) (p g h)
  change (successive u g h).hom.app X = (direct u g h).hom.app X at q
  rw [direct_app,successive_app] at q
  rw [← Category.assoc,← q,Iso.hom_inv_id_app_assoc,Category.assoc,Category.assoc,
    ← F.map_comp,Iso.hom_inv_id_app]
  erw [F.map_id,Category.comp_id]

variable [F.IsEquivalence]

def moduleEquivalence : ModuleEquivalence (Discrete G) C D := by
  letI : F.LaxLeftLinear (Discrete G) := {
    μₗ g X := (u g.as).hom.app X
    μₗ_naturality_left := by
      rintro ⟨g⟩ ⟨h⟩ f X
      obtain rfl : g = h := Discrete.eq_of_hom f
      rw [Subsingleton.elim f (𝟙 _),id_actionHomLeft,id_actionHomLeft,
        F.map_id,Category.id_comp,Category.comp_id]
    μₗ_naturality_right g _ _ f := (u g.as).hom.naturality f
    μₗ_associativity g h X := product u p g.as h.as X
    μₗ_unitality X := (unit u p X).symm }
  letI (g : Discrete G) (X : C) : IsIso (μₗ F g X) := inferInstanceAs (IsIso ((u g.as).hom.app X))
  exact { toFunctor := F, linear := ModuleInternalHom.leftLinearOfIsIso F,
          isEquivalence := inferInstanceAs F.IsEquivalence }

variable (k : Type*) [Field k] [Abelian C] [Abelian D] [Linear k C] [Linear k D]
  [MonoidalCategory C] [MonoidalCategory D] [TensorGroupAction k G C] [TensorGroupAction k G D]
  [F.Linear k] [F.Monoidal]

theorem tensor_equivalence (m : ∀ g, (u g).hom.IsMonoidal) :
    TensorCategory.IsTensorEquivalent k (EquivariantObject G C) (EquivariantObject G D) := by
  let J := moduleEquivalence u p
  let : J.toFunctor.Monoidal := (inferInstance : F.Monoidal)
  let : J.toFunctor.Linear k := (inferInstance : F.Linear k)
  let K := mapFunctor J.toModuleFunctor
  let : K.Monoidal := mapFunctorMonoidal J.toModuleFunctor m
  let : K.IsEquivalence := inferInstanceAs (mapEquivalence J).functor.IsEquivalence
  let : K.Linear k := inferInstanceAs ((mapFunctor J.toModuleFunctor).Linear k)
  let : K.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨K,inferInstance,IsFaithfulExactLinear.of_isEquivalence _,inferInstance⟩

end CatLib.CategoricalGroupAction.Lineator

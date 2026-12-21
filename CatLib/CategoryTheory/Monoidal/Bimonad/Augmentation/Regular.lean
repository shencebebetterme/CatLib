/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 18:01:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.LeftDescent

/-! # Augmentations and regularity

The two regularity maps at X are Hopf operators evaluated on the trivial
algebra on X. In the regular case the left map realizes the free algebra
as T(𝟙) ⊗ X, and maps out of it are determined on generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal MonadAlgebras
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsBimonad T]

structure Augmentation (T : Monad C) [IsBimonad T] where
  e : T.toFunctor ⟶ 𝟭 C
  unit (X : C) : T.η.app X ≫ e.app X = 𝟙 X
  mul (X : C) : T.μ.app X ≫ e.app X = T.map (e.app X) ≫ e.app X
  tensor (X Y : C) : δ T.toFunctor X Y ≫ (e.app X ⊗ₘ e.app Y) = e.app (X ⊗ Y)
  one : e.app (𝟙_ C) = η T.toFunctor

namespace Augmentation
variable (a : Augmentation T)

def trivial (X : C) : T.Algebra := ⟨X,a.e.app X,a.unit X,a.mul X⟩

def map {X Y : C} (f : X ⟶ Y) : a.trivial X ⟶ a.trivial Y :=
  ⟨f,a.e.naturality f⟩

def pair (X Y : C) : a.trivial (X ⊗ Y) ≅ a.trivial X ⊗ a.trivial Y :=
  Monad.Algebra.isoMk (Iso.refl (X ⊗ Y)) (by
    change T.map (𝟙 _) ≫ δ T.toFunctor X Y ≫ (a.e.app X ⊗ₘ a.e.app Y) =
      a.e.app (X ⊗ Y) ≫ 𝟙 _
    rw [T.map_id,id_comp,a.tensor,comp_id])

def unitIso : a.trivial (𝟙_ C) ≅ 𝟙_ T.Algebra :=
  Monad.Algebra.isoMk (Iso.refl (𝟙_ C)) (by
    change T.map (𝟙 (𝟙_ C)) ≫ η T.toFunctor = a.e.app (𝟙_ C) ≫ 𝟙 _
    rw [T.map_id,id_comp,a.one,comp_id])

local notation "A" => T.free.obj (𝟙_ C)

def u (X : C) : T.free.obj X ⟶ A ⊗ a.trivial X :=
  T.free.map (λ_ X).inv ≫ leftOperator (𝟙_ C) (a.trivial X)

def v (X : C) : T.free.obj X ⟶ a.trivial X ⊗ A :=
  T.free.map (ρ_ X).inv ≫ rightOperator (a.trivial X) (𝟙_ C)

@[reassoc] theorem u_unit (X : C) :
    T.η.app X ≫ (a.u X).f = (λ_ X).inv ≫ T.η.app (𝟙_ C) ▷ X := by
  rw [u,Monad.Algebra.comp_f,← assoc,unit_free_map,assoc]
  exact congrArg ((λ_ X).inv ≫ ·) (leftOperator_unit (𝟙_ C) (a.trivial X))

@[reassoc] theorem v_unit (X : C) :
    T.η.app X ≫ (a.v X).f = (ρ_ X).inv ≫ X ◁ T.η.app (𝟙_ C) := by
  rw [v,Monad.Algebra.comp_f,← assoc,unit_free_map,assoc]
  exact congrArg ((ρ_ X).inv ≫ ·) (rightOperator_unit (a.trivial X) (𝟙_ C))

theorem regular (h : LeftPreHopf T) (X : C) : IsIso (a.u X) := by
  have := (left_iff T (𝟙_ C)).mp h (a.trivial X)
  unfold u
  infer_instance

theorem regular_right (h : RightPreHopf T) (X : C) : IsIso (a.v X) := by
  have := (right_iff T (𝟙_ C)).mp (rightPreHopf_iff.mp h) (a.trivial X)
  unfold v
  infer_instance

end Augmentation

structure Regular (T : Monad C) [IsBimonad T] extends Augmentation T where
  iso (X : C) : IsIso (toAugmentation.u X)

namespace Regular
variable (a : Regular T)
local notation "A" => T.free.obj (𝟙_ C)
local notation "H" => T.obj (𝟙_ C)

def comparison (X : C) : T.free.obj X ≅ A ⊗ a.trivial X :=
  letI := a.iso X
  asIso (a.u X)

def σ (X : C) : A ⊗ a.trivial X ⟶ a.trivial X ⊗ A :=
  (a.comparison X).inv ≫ a.v X

def product : A ⊗ a.trivial H ⟶ A :=
  (a.comparison H).inv ≫ action A

theorem ext {X : C} {N : T.Algebra} {f g : A ⊗ a.trivial X ⟶ N}
    (h : T.η.app (𝟙_ C) ▷ X ≫ f.f = T.η.app (𝟙_ C) ▷ X ≫ g.f) : f = g := by
  have := a.iso X
  apply (cancel_epi (a.u X)).mp
  apply free_ext
  erw [Monad.Algebra.comp_f,Monad.Algebra.comp_f,a.u_unit_assoc,a.u_unit_assoc]
  exact congrArg ((λ_ X).inv ≫ ·) h

@[reassoc] theorem generator (X : C) :
    T.η.app (𝟙_ C) ▷ X ≫ (a.comparison X).inv.f = (λ_ X).hom ≫ T.η.app X := by
  apply (cancel_epi (λ_ X).inv).mp
  rw [← assoc,← a.u_unit,Iso.inv_hom_id_assoc,assoc]
  change T.η.app X ≫ ((a.comparison X).hom ≫ (a.comparison X).inv).f = _
  simp
  exact comp_id _

@[reassoc] theorem σ_one (X : C) :
    T.η.app (𝟙_ C) ▷ X ≫ (a.σ X).f =
      (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ T.η.app (𝟙_ C) := by
  rw [σ,Monad.Algebra.comp_f,a.generator_assoc,a.v_unit]

@[reassoc] theorem one_product :
    T.η.app (𝟙_ C) ▷ H ≫ a.product.f = (λ_ H).hom := by
  change _ ≫ (a.comparison H).inv.f ≫ T.μ.app _ = _
  erw [a.generator_assoc,T.left_unit,comp_id]

theorem σ_iso (h : RightPreHopf T) (X : C) : IsIso (a.σ X) := by
  have := a.regular_right h X
  unfold σ
  infer_instance

end Regular
end CatLib.Bimonad

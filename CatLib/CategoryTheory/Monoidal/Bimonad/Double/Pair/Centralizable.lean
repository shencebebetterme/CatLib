/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:30:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Restriction
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Forget
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Functoriality

/-! # Centralizability and lifting through modules over a Hopf monad -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Pair
open Bimonad MonadAlgebras
variable {T : Monad C} {Q : T.Algebra ⥤ T.Algebra}
local notation "U" => T.forget
local notation "F" => T.free
variable [IsBimonad T] [RightRigidCategory C] [RigidCategory T.Algebra]
set_option maxHeartbeats 550000

variable (M : T.Algebra)

def upper (p : Universal (tensorLeft M.A) (cross Q)) : Universal (tensorLeft M) Q :=
  lift (A := tensorLeft M) (B := Q) (base p)

def lowerUniversal (p : Universal (tensorLeft M) Q) :
    Universal (tensorLeft M.A) (cross Q) :=
  fromBase (forget p)

theorem centralizable_at :
    Nonempty (Universal (tensorLeft M) Q) ↔ Nonempty (Universal (tensorLeft M.A) (cross Q)) :=
  ⟨Nonempty.map (lowerUniversal M),Nonempty.map (upper M)⟩

theorem centralizable : Nonempty (Centralizer Q) ↔
    ∀ L : T.Algebra, Nonempty (Universal (tensorLeft L.A) (cross Q)) :=
  ⟨fun ⟨p⟩ L => ⟨lowerUniversal L (p L)⟩,
    fun h => ⟨fun L => upper L (h L).some⟩⟩

variable (p : Universal (tensorLeft M.A) (cross Q))

theorem upper_formula (N : T.Algebra) :
    ((upper M p).part.app N).f = p.part.app N.A ≫ (Q.map (action N)).f ▷ p.obj := rfl

theorem unique_action :
    ∃! r : T.obj p.obj ⟶ p.obj, ∀ N : T.Algebra,
      T.map ((base p).part.app N) ≫ Functor.OplaxMonoidal.δ T.toFunctor (Q.obj N).A p.obj ≫
        ((Q.obj N).a ⊗ₘ r) = (M ⊗ N).a ≫ (base p).part.app N := by
  refine ⟨(upper M p).obj.a,?_,fun r hr =>
    structureMap_unique (A := tensorLeft M) (B := Q) (base p) r hr⟩
  intro N
  exact ((upper M p).part.app N).h

def lifted (P : Centralizer (cross Q)) : Centralizer Q := fun L => upper L (P L.A)

variable (P : Centralizer (cross Q))

@[reassoc]
theorem lifted_free (Y : C) :
    M.A ◁ T.η.app Y ≫ (((lifted P) M).part.app (T.free.obj Y)).f = (P M.A).part.app Y :=
  base_free _ _

theorem lifted_map {L : T.Algebra} (f : M ⟶ L) :
    ((lifted P).map f).f = P.map f.f := by
  apply (P M.A).hom_ext
  intro Y
  have h := congrArg T.forget.map ((lifted P).natural f (T.free.obj Y))
  change (((lifted P) M).part.app (T.free.obj Y)).f ≫
      (Q.obj (T.free.obj Y)).A ◁ ((lifted P).map f).f =
    f.f ▷ T.obj Y ≫ (((lifted P) L).part.app (T.free.obj Y)).f at h
  erw [P.natural,← lifted_free,← lifted_free,assoc,h,whisker_exchange_assoc]
  rfl

end Pair
end CatLib.HopfDouble

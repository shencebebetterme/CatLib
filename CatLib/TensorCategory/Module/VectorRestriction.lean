/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:28:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeSeparator
public import CatLib.CategoryTheory.Abelian.DeligneHomTensor

/-! # Finite vector space valued balanced restriction -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Opposite
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod Classical
set_option maxHeartbeats 650000
universe l v
variable {k : Type l} [Field k] {A M N P : Type*}
    [Category* A] [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [MonoidalCategory A] [MonoidalRightAction A M] [MonoidalLeftAction A N]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N] [Abelian P] [Linear k P]
set_option backward.isDefEq.respectTransparency false
/-- Finite-dimensional values distinguish the dual of a finite abelian
category from its ind-completion. -/
def finiteValues (k : Type l) [Field k] (P : Type*) [Category.{v} P] [Abelian P] [Linear k P] :
    ObjectProperty (RightExactLinearFunctor k P (ModuleCat.{v} k)) :=
  fun F => ∀ p, Module.Finite k (F.obj.obj p)

def finiteBalancedValues (k : Type l) [Field k] (A M N : Type*) [Category* A]
    [Category.{v} M] [Category.{v} N] [MonoidalCategory A]
    [MonoidalRightAction A M] [MonoidalLeftAction A N]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N] :
    ObjectProperty (RightExactBalancedFunctor A M N (ModuleCat.{v} k) k) :=
  fun F => ∀ m n, Module.Finite k (F.obj.toFunctor.obj (m,n))

abbrev FiniteVectorDual (k : Type l) [Field k] (P : Type*) [Category.{v} P] [Abelian P] [Linear k P] :=
  (finiteValues k P).FullSubcategory

variable (T : RightExactBalancedFunctor A M N P k)

def vectorRestriction :
    FiniteVectorDual k P ⥤ (finiteBalancedValues k A M N).FullSubcategory :=
  (finiteBalancedValues k A M N).lift
    ((finiteValues k P).ι ⋙ relativeDeligneRestriction (ModuleCat.{v} k) k T)
    (fun F m n => F.property (T.obj.toFunctor.obj (m,n)))

namespace vectorRestriction

theorem extend [e : (vectorRestriction T).EssSurj]
    (H : RightExactBalancedFunctor A M N (ModuleCat.{v} k) k) (fin : finiteBalancedValues k A M N H) :
    ∃ G : FiniteVectorDual k P, Nonempty ((relativeDeligneRestriction (ModuleCat.{v} k) k T).obj G.obj ≅ H) := by
  obtain ⟨G,⟨φ⟩⟩ := e.mem_essImage ⟨H,fin⟩
  exact ⟨G,⟨(finiteBalancedValues k A M N).ι.mapIso φ⟩⟩

theorem lift [e : (vectorRestriction T).Full] (F G : FiniteVectorDual k P)
    (φ : (relativeDeligneRestriction (ModuleCat.{v} k) k T).obj F.obj ⟶ (relativeDeligneRestriction (ModuleCat.{v} k) k T).obj G.obj) :
    ∃ α : F.obj ⟶ G.obj, (relativeDeligneRestriction (ModuleCat.{v} k) k T).map α = φ := by
  obtain ⟨a,h⟩ := (vectorRestriction T).map_surjective (X := F) (Y := G) (ObjectProperty.homMk φ)
  exact ⟨a.hom,congrArg (fun u => (finiteBalancedValues k A M N).ι.map u) h⟩

theorem detect [e : (vectorRestriction T).Faithful] (F G : FiniteVectorDual k P)
    {α β : F.obj ⟶ G.obj} (eq : (relativeDeligneRestriction (ModuleCat.{v} k) k T).map α = (relativeDeligneRestriction (ModuleCat.{v} k) k T).map β) : α = β := by
  have h : (ObjectProperty.homMk α : F ⟶ G) = ObjectProperty.homMk β :=
    (vectorRestriction T).map_injective (ObjectProperty.hom_ext _ eq)
  exact congrArg (fun u => (finiteValues k P).ι.map u) h

end vectorRestriction
end CatLib

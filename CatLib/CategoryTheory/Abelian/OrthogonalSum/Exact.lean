/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:36:15 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.OrthogonalSum.Decomposition
public import CatLib.CategoryTheory.Abelian.Topologizing.Parameter

/-! # Exactness on orthogonal sums reduces to exactness on pairs of summands -/
@[expose] public section
noncomputable section
namespace CatLib.OrthogonalSum
open CategoryTheory Category Limits
open scoped Classical ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u} {D : Type (u+1)} [Category.{u} D] [Abelian D]
attribute [local instance] abelian
open Topologizing

def towards (D : Type (u+1)) [Category.{u} D] [Abelian D] (i : I) :
    D ⥤ (part D i).obj.FullSubcategory := (part D i).obj.lift (insertAt D i) (inserted i)

instance (i : I) : (towards D i).IsEquivalence where
  faithful := ⟨fun h => (insertAt D i).map_injective (congrArg (part D i).obj.ι.map h)⟩
  full := ⟨fun f => ⟨(insertAt D i).preimage f.hom,(part D i).obj.hom_ext ((insertAt D i).map_preimage f.hom)⟩⟩
  essSurj := ⟨fun X => by
    obtain ⟨V,⟨e⟩⟩ := represent X.property
    exact ⟨V,⟨(part D i).obj.isoMk e⟩⟩⟩

instance insert_left (i : I) : PreservesFiniteLimits (insertAt D i) := by
  have := (part D i).obj.preservesKernels_ι
  let : PreservesFiniteLimits (part D i).obj.ι :=
    Functor.preservesFiniteLimits_of_preservesKernels _
  exact inferInstanceAs (PreservesFiniteLimits (towards D i ⋙ (part D i).obj.ι))

instance insert_right (i : I) : PreservesFiniteColimits (insertAt D i) := by
  have := (part D i).obj.preservesCokernels_ι
  let : PreservesFiniteColimits (part D i).obj.ι :=
    Functor.preservesFiniteColimits_of_preservesCokernels _
  exact inferInstanceAs (PreservesFiniteColimits (towards D i ⋙ (part D i).obj.ι))

variable {N : Type*} [Category* N] [Abelian N]

theorem exact_on (F : Total I D ⥤ N) [F.Additive]
    (h : ∀ i, PreservesFiniteLimits (insertAt D i ⋙ F) ∧ PreservesFiniteColimits (insertAt D i ⋙ F)) :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  have a (i : I) : PreservesFiniteLimits ((part D i).obj.ι ⋙ F) ∧
      PreservesFiniteColimits ((part D i).obj.ι ⋙ F) := by
    let E := (towards D i).asEquivalence
    have := (h i).1
    have := (h i).2
    let p : E.inverse ⋙ insertAt D i ⋙ F ≅ (part D i).obj.ι ⋙ F :=
      Functor.isoWhiskerRight E.counitIso ((part D i).obj.ι ⋙ F) ≪≫ Functor.leftUnitor _
    exact ⟨preservesFiniteLimits_of_natIso p,preservesFiniteColimits_of_natIso p⟩
  exact ⟨(decompose I D).leftExact F (fun i => (a i).1),
    (decompose I D).rightExact F (fun i => (a i).2)⟩

theorem exact_pairs (F : Total I D ⥤ Total I D ⥤ N) [F.Additive] [∀ x, (F.obj x).Additive]
    (h : ∀ i j X, PreservesFiniteLimits (insertAt D j ⋙ F.obj ((insertAt D i).obj X)) ∧
      PreservesFiniteColimits (insertAt D j ⋙ F.obj ((insertAt D i).obj X))) (x : Total I D) :
    PreservesFiniteLimits (F.obj x) ∧ PreservesFiniteColimits (F.obj x) := by
  apply (decompose I D).exact_parameter F x
  intro i
  obtain ⟨V,⟨e⟩⟩ := represent ((decompose I D).pieceObj i x).property
  obtain ⟨a,b⟩ := exact_on (F.obj ((insertAt D i).obj V)) (fun j => h i j V)
  exact ⟨preservesFiniteLimits_of_natIso (F.mapIso e),preservesFiniteColimits_of_natIso (F.mapIso e)⟩

end CatLib.OrthogonalSum

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:30:19 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Generators

/-! # Gluing a family of linear functors on independent summands -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}

variable {ι : Type*} {P : ι → Topologizing M}

variable {k : Type*} [Field k] [Linear k M]
    {N : Type*} [Category* N] [Preadditive N] [Linear k N]
    (F : ∀ i, (P i).obj.FullSubcategory ⥤ N)
    [∀ i, (F i).Additive] [∀ i, (F i).Linear k]

def value (a : Piece P) : N := (F a.index).obj ⟨a.obj,a.mem⟩

variable (k)
open scoped Classical

def linearMap (a b : Piece P) : (piece P a ⟶ piece P b) →ₗ[k] (value F a ⟶ value F b) := by
  rcases a with ⟨i,X,p⟩
  rcases b with ⟨j,Y,q⟩
  by_cases e : i = j
  · subst j
    let lift (f : X ⟶ Y) : (⟨X,p⟩ : (P i).obj.FullSubcategory) ⟶ ⟨Y,q⟩ := (P i).obj.homMk f
    exact {
      toFun := fun f => (F i).map (lift f)
      map_add' := fun f g => (F i).map_add (f := lift f) (g := lift g)
      map_smul' := fun r f => (F i).map_smul r (lift f) }
  · exact 0

theorem linearMap_same {i : ι} (p : (P i).obj X) (q : (P i).obj Y) (f : X ⟶ Y) :
    linearMap k F ⟨i,X,p⟩ ⟨i,Y,q⟩ f = (F i).map ((P i).obj.homMk f) := by
  simp [linearMap]

namespace Decomposition
variable (D : Decomposition P)

def data : SumGenerators.Data k (piece P) (value F) where
  map := linearMap k F
  id := by
    rintro ⟨i,X,p⟩
    rw [linearMap_same]
    exact (F i).map_id _
  comp := by
    rintro ⟨i,X,p⟩ ⟨j,Y,q⟩ ⟨l,Z,r⟩ f g
    by_cases e : i = j
    · subst j
      by_cases w : i = l
      · subst l
        rw [linearMap_same,linearMap_same,linearMap_same]
        rw [← (F i).map_comp]
        rfl
      · rw [D.disjoint q r w g,comp_zero,map_zero,map_zero,comp_zero]
    · rw [D.disjoint p q e f,zero_comp,map_zero,map_zero,zero_comp]

variable [HasFiniteBiproducts N]

def glue := (D.data k F).extension D.generates

instance additive : (D.glue k F).Additive := by
  unfold glue
  infer_instance

instance linear : (D.glue k F).Linear k := by
  unfold glue
  infer_instance

def glueIso (i : ι) : (P i).obj.ι ⋙ D.glue k F ≅ F i :=
  NatIso.ofComponents (fun x => (D.data k F).compare D.generates ⟨i,x.obj,x.property⟩)
    (by
      intro x y f
      have t := (D.data k F).natural D.generates ⟨i,x.obj,x.property⟩ ⟨i,y.obj,y.property⟩ f.hom
      unfold data at t
      dsimp only at t
      rw [linearMap_same] at t
      exact t)

end Decomposition
end CatLib.Topologizing

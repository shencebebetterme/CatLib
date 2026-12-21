/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:25:40 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Operations

/-! # Regrouping a decomposition along an arbitrary map on indices -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}

variable {ι : Type*} {P : ι → Topologizing M}

variable {κ : Type*}

namespace Decomposition
variable (D : Decomposition P) (q : ι → κ)
include D

theorem restricted (j : κ) :
    Separated (fun i : {i // q i = j} => P i.val) :=
  fun _ _ e => D.separated fun w => e (Subtype.ext w)

def block (j : κ) : Topologizing M :=
  join (fun i : {i // q i = j} => P i.val) (D.restricted q j)

theorem present {i : ι} {j : κ} (e : q i = j) : (P i).obj ≤ (D.block q j).obj :=
  fun _ h => Span.single (P := fun i : {i // q i = j} => P i.val) ⟨i,e⟩ h

theorem block_le (j : κ) (Q : Topologizing M)
    (h : ∀ i, q i = j → (P i).obj ≤ Q.obj) : (D.block q j).obj ≤ Q.obj :=
  join_le (D.restricted q j) Q fun i => h _ i.property

theorem regroup : Decomposition (D.block q) where
  separated := by
    intro j k e X h v
    by_contra n
    obtain ⟨⟨i,a⟩,Y,y,b,w⟩ :=
      exists_overlap (P := fun i : {i // q i = j} => P i.val) (D.block q k) h v n
    obtain ⟨⟨l,c⟩,Z,z,t,u⟩ :=
      exists_overlap (P := fun i : {i // q i = k} => P i.val) (P i) y b w
    exact u (D.separated (show i ≠ l from fun p => e (a.symm.trans (p ▸ c))) Z z t)
  total X := by
    obtain ⟨s,f,p,t⟩ := D.total X
    unfold Span
    rw [← t]
    apply Supported.sum
    intro i m
    obtain ⟨A,h,a,b,e⟩ := p i m
    exact Supported.single (q i) ⟨_,D.present q rfl _ h,a,b,e⟩

theorem block_map (F : M ⥤ M) [F.Additive] {j k : κ}
    (h : (D.block q j).obj X)
    (t : ∀ i, q i = j → ∀ Y, (P i).obj Y → (D.block q k).obj (F.obj Y)) :
    (D.block q k).obj (F.obj X) :=
  Span.map (P := fun i : {i // q i = j} => P i.val)
    (Q := fun i : {i // q i = k} => P i.val) F h (fun i => t _ i.property)

end Decomposition
end CatLib.Topologizing

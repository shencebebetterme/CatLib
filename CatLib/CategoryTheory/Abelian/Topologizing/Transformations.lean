/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:31:20 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Glue

/-! # Natural transformations detected and extended on the homogeneous summands -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}

variable {ι : Type*} {P : ι → Topologizing M}

namespace Decomposition
variable (D : Decomposition P) {N : Type*} [Category* N] [Preadditive N]
    {F G : M ⥤ N} [F.Additive] [G.Additive]
include D

omit [G.Additive] in
theorem hom_ext {Y : N} {f g : F.obj X ⟶ Y}
    (t : ∀ ⦃i A⦄, (P i).obj A → ∀ a : A ⟶ X, F.map a ≫ f = F.map a ≫ g) : f = g :=
  D.generates.hom_ext F fun i => t i.mem

omit [G.Additive] in
theorem nat_ext {u v : F ⟶ G} (t : ∀ ⦃i A⦄, (P i).obj A → u.app A = v.app A) :
    u = v := D.generates.ext fun i => t i.mem

def glueNat (u : ∀ i, (P i).obj.ι ⋙ F ⟶ (P i).obj.ι ⋙ G) : F ⟶ G :=
  D.generates.extend (fun i => (u i.index).app ⟨i.obj,i.mem⟩) (by
    rintro ⟨i,A,p⟩ ⟨j,B,q⟩ a
    by_cases e : i = j
    · subst j
      exact (u i).naturality (show (⟨A,p⟩ : (P i).obj.FullSubcategory) ⟶ ⟨B,q⟩ from
        (P i).obj.homMk a)
    · rw [D.disjoint p q e a,F.map_zero,G.map_zero,zero_comp,comp_zero])

theorem glueNat_app (u : ∀ i, (P i).obj.ι ⋙ F ⟶ (P i).obj.ι ⋙ G)
    {i} (p : (P i).obj X) : (D.glueNat u).app X = (u i).app ⟨X,p⟩ := by
  unfold glueNat
  exact D.generates.extend_app _ _ ⟨i,X,p⟩

def glueNatIso (u : ∀ i, (P i).obj.ι ⋙ F ≅ (P i).obj.ι ⋙ G) : F ≅ G where
  hom := D.glueNat fun i => (u i).hom
  inv := D.glueNat fun i => (u i).inv
  hom_inv_id := by
    apply D.nat_ext
    intro i X p
    rw [NatTrans.comp_app,D.glueNat_app _ p,D.glueNat_app _ p]
    exact (u i).hom_inv_id_app _
  inv_hom_id := by
    apply D.nat_ext
    intro i X p
    rw [NatTrans.comp_app,D.glueNat_app _ p,D.glueNat_app _ p]
    exact (u i).inv_hom_id_app _

end Decomposition
end CatLib.Topologizing

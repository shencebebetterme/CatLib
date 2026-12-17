/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:47:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DualCoordinate
public import CatLib.FusionCategory.Frobenius.DelignePivot
public import CatLib.FusionCategory.Frobenius.DeligneTrace

/-! # Pairs of words in a Deligne product

A box records the two presentations as well as their identification
with the exterior product. The second factor has reversed tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Module Limits
open scoped NNReal Classical TensorProduct CategoryTheory.Prod
attribute [local instance] FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory k C] [FusionCategory k E]
    {I S : Type} {L : I → C}
    {T : DeligneTensorProduct.{0,1} k C Cᴹᵒᵖ E} {A B D G : E}
local notation "J" => T.tensor.obj

structure Box (T : DeligneTensorProduct.{0,1} k C Cᴹᵒᵖ E) (L : I → C) (A : E) where
  x : FusionTree I
  y : FusionTree I
  iso : T.tensor.obj.obj (x.obj L, mop (y.obj L)) ≅ A

namespace Box
variable (a : Box T L A) (b : Box T L B) (c : Box T L D) (e : Box T L G)
    {d : FusionTree I × FusionTree I → ℕ} (l : Lattice k L d) (w : AbsoluteValue k ℝ≥0)

def map (f : a.x.obj L ⟶ b.x.obj L) (g : a.y.obj L ⟶ b.y.obj L) : A ⟶ B :=
  a.iso.inv ≫ (J).map (f ×ₘ g.mop) ≫ b.iso.hom

def hom : ((a.x.obj L ⟶ b.x.obj L) ⊗[k] (a.y.obj L ⟶ b.y.obj L)) ≃ₗ[k] (A ⟶ B) :=
  deligneHom k T _ _ _ _ ≪≫ₗ Linear.homCongr k a.iso b.iso

theorem hom_tmul (f : a.x.obj L ⟶ b.x.obj L) (g : a.y.obj L ⟶ b.y.obj L) :
    a.hom b (f ⊗ₜ[k] g) = a.map b f g := by
  rw [hom,LinearEquiv.trans_apply,deligneHom_tmul,Linear.homCongr_apply, Category.assoc]
  rfl

theorem map_id : a.map a (𝟙 _) (𝟙 _) = 𝟙 A := by
  change a.iso.inv ≫ (J).map (𝟙 _) ≫ a.iso.hom = _
  rw [(J).map_id, Category.id_comp, Iso.inv_hom_id]

theorem comp (f : a.x.obj L ⟶ b.x.obj L) (g : a.y.obj L ⟶ b.y.obj L)
    (u : b.x.obj L ⟶ c.x.obj L) (v : b.y.obj L ⟶ c.y.obj L) :
    a.map b f g ≫ b.map c u v = a.map c (f ≫ u) (g ≫ v) := by
  simp only [map, Category.assoc, Iso.hom_inv_id_assoc, ← (J).map_comp_assoc]
  rfl

def basis :
    Basis (Fin (d (a.x,b.x)) × Fin (d (a.y,b.y))) k (A ⟶ B) :=
  ((l a.x b.x).tensorProduct (l a.y b.y)).map (a.hom b)

theorem basis_apply (i j) :
    a.basis b l (i,j) = a.map b (l a.x b.x i) (l a.y b.y j) := by
  rw [basis, Basis.map_apply, Basis.tensorProduct_apply, hom_tmul]

theorem map_le (f : a.x.obj L ⟶ b.x.obj L) (g : a.y.obj L ⟶ b.y.obj L) :
    basisSize w (a.basis b l) (a.map b f g) ≤
      l.sizes w a.x b.x f * l.sizes w a.y b.y g := by
  rw [← hom_tmul]
  simp only [basisSize, basis, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact basisSize.tmul w _ _ _ _

variable [T.tensor.obj.Monoidal]

def tensor : Box T L (A ⊗ B) where
  x := node a.x b.x
  y := node b.y a.y
  iso := (Functor.Monoidal.μIso (J) (a.x.obj L, mop (a.y.obj L))
    (b.x.obj L, mop (b.y.obj L))).symm ≪≫ (a.iso ⊗ᵢ b.iso)

theorem map_tensor (f : a.x.obj L ⟶ b.x.obj L) (g : a.y.obj L ⟶ b.y.obj L)
    (u : c.x.obj L ⟶ e.x.obj L) (v : c.y.obj L ⟶ e.y.obj L) :
    a.map b f g ⊗ₘ c.map e u v = (a.tensor c).map (b.tensor e) (f ⊗ₘ u) (v ⊗ₘ g) := by
  simp only [map, tensor, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc,
    ← tensorHom_comp_tensorHom]
  change _ = _ ≫ Functor.LaxMonoidal.μ (J) _ _ ≫ (J).map ((f ×ₘ g.mop) ⊗ₘ (u ×ₘ v.mop)) ≫ _
  rw [← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.μ_δ_assoc]
  rfl

end Box
end CatLib.Frobenius.FusionTree

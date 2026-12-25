/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:02:47 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Centralizer


/-! # All order maps act on bar tensors and their diagonal centralizers
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
variable {G : Type*} [Ring G] [Bialgebra k G] (f : G →ₐc[k] H)
open SimplexCategory Simplicial
variable {l m n : ℕ}

variable (k H)

/-- The order maps on bar tensors. The interval formula below will identify
these maps on the individual tensor factors. -/
def barAct (g : Fin (n+1) →o Fin (m+1)) : power k H n →ₐ[k] power k H m :=
  (equiv k H m).symm.toAlgHom.comp ((actAlg k g).comp (equiv k H n).toAlgHom)

variable {k H}

theorem equiv_barAct (g : Fin (n+1) →o Fin (m+1)) (x : power k H n) :
    equiv k H m (barAct k H g x) = act g (equiv k H n x) :=
  (equiv k H m).apply_symm_apply _

@[simp] theorem barAct_id (x : power k H n) : barAct k H OrderHom.id x = x := by
  apply (equiv k H n).injective
  rw [equiv_barAct, act_id]

theorem barAct_comp (g : Fin (n+1) →o Fin (m+1)) (h : Fin (m+1) →o Fin (l+1))
    (x : power k H n) :
    barAct k H (h.comp g) x = barAct k H h (barAct k H g x) := by
  apply (equiv k H l).injective
  rw [equiv_barAct, act_comp, equiv_barAct, equiv_barAct]

theorem restrictEquiv_act (g : Fin (n+1) →o Fin (m+1))
    (x : Cochains (pull 𝒱 f) (Fin (n+1))) :
    barAct k H g (restrictEquiv f n x).val = (restrictEquiv f m (act g x)).val := by
  apply (equiv k H m).injective
  rw [equiv_barAct, restrictEquiv_forget, restrictEquiv_forget, inclusion_act]

theorem barAct_mem (g : Fin (n+1) →o Fin (m+1))
    {x : power k H n} (hx : x ∈ centralizer f n) :
    barAct k H g x ∈ centralizer f m := by
  rw [← in_range_iff] at hx ⊢
  obtain ⟨y,hy⟩ := hx
  rw [equiv_barAct, ← hy]
  exact ⟨act g y, inclusion_act f g y⟩

variable (k H)

/-- The bar cosimplicial algebra over a commutative ground ring. -/
def algebra : CosimplicialObject (AlgCat.{u} k) where
  obj I := power k H I.len
  map g := AlgCat.ofHom (barAct k H g.toOrderHom)
  map_id _ := AlgCat.hom_ext _ (AlgHom.ext barAct_id)
  map_comp g h := AlgCat.hom_ext _ (AlgHom.ext (barAct_comp g.toOrderHom h.toOrderHom))

variable {k H}

/-- The cosimplicial subalgebra of invariants for the restricted action. -/
def invariants : CosimplicialObject (AlgCat.{u} k) where
  obj I := AlgCat.of k (centralizer f I.len)
  map {I J} g := AlgCat.ofHom (((barAct k H g.toOrderHom).comp (centralizer f I.len).val).codRestrict
    (centralizer f J.len) (fun x => barAct_mem f _ x.property))
  map_id _ := AlgCat.hom_ext _ (AlgHom.ext fun x => Subtype.ext (barAct_id x.val))
  map_comp g h := AlgCat.hom_ext _ (AlgHom.ext fun x =>
    Subtype.ext (barAct_comp g.toOrderHom h.toOrderHom x.val))

end CatLib.ModuleObjects.Diagonal.Bar

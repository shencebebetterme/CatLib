/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:47:24 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Resolution
public import CatLib.CategoryTheory.Linear.ModuleObjects.Basic

/-! # Isomorphisms of copowers and of module objects
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

variable {M N : ModuleObjects k K C}

/-- Transport an isomorphism intertwining the actions. -/
def isoOfUnderlying (e : M.obj ≅ N.obj)
    (h : ∀ a, (M.ρ a).asHom ≫ e.hom = e.hom ≫ (N.ρ a).asHom) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun a => by
    apply (cancel_mono e.hom).mp
    rw [assoc, e.inv_hom_id, comp_id, assoc, h, e.inv_hom_id_assoc]⟩
  hom_inv_id := ext e.hom_inv_id
  inv_hom_id := ext e.inv_hom_id

namespace DualFamily
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (p : DualFamily k V) (q : DualFamily k W) [HasFiniteBiproducts C] [HasCokernels C]

def changeMap (e : V →ₗ[k] W) (X : C) : p.obj X ⟶ q.obj X :=
  p.desc ((q.ι X).comp e)

@[reassoc] theorem ι_changeMap (e : V →ₗ[k] W) (X : C) (v : V) :
    p.ι X v ≫ p.changeMap q e X = q.ι X (e v) := p.ι_desc _ _

@[reassoc] theorem changeMap_natural (e : V →ₗ[k] W) {X Y : C} (f : X ⟶ Y) :
    p.map f ≫ p.changeMap q e Y = p.changeMap q e X ≫ q.map f := by
  apply p.hom_ext
  intro v
  rw [ι_map_assoc, ι_changeMap, ι_changeMap_assoc, ι_map]

def changeIso (e : V ≃ₗ[k] W) (X : C) : p.obj X ≅ q.obj X where
  hom := p.changeMap q e.toLinearMap X
  inv := q.changeMap p e.symm.toLinearMap X
  hom_inv_id := p.hom_ext fun v => by
    rw [ι_changeMap_assoc, ι_changeMap, comp_id]
    simp
  inv_hom_id := q.hom_ext fun v => by
    rw [ι_changeMap_assoc, ι_changeMap, comp_id]
    simp

/-- If all endomorphisms of X are scalars, inclusion into a copower identifies
the hom space from X with the module of coefficients. -/
def ιEquiv (X : C) (h : Function.Bijective (fun a : k => a • 𝟙 X)) :
    V ≃ₗ[k] (X ⟶ p.obj X) := by
  refine LinearEquiv.ofBijective (p.ι X) ⟨?_, ?_⟩
  · intro a b hab
    have eq : ∀ l : V →ₗ[k] k, l a = l b := fun (l : V →ₗ[k] k) => h.1 (by
      dsimp only
      rw [← p.ι_π, ← p.ι_π, hab])
    rw [← p.total a, ← p.total b]
    exact Finset.sum_congr rfl (fun i _ => by rw [eq (p.coord i)])
  · intro f
    choose a ha using fun i => h.2 (f ≫ p.π X (p.coord i))
    refine ⟨∑ i, a i • p.vector i, ?_⟩
    calc
      _ = f ≫ 𝟙 _ := by
        rw [← p.resolution, Preadditive.comp_sum, map_sum]
        simp only [map_smul, ← assoc, ← ha, Linear.smul_comp, id_comp]
      _ = _ := comp_id _
end DualFamily

end CatLib.ModuleObjects

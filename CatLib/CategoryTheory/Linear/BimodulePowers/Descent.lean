/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:14:53 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Products


/-! # The balanced universal property on module elements
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
local notation "𝓜" => Modules k R
local notation "𝒱" => ground k
local notation "A" => object k R

variable (M N : Modules k R)
variable {V : Type u} [AddCommGroup V] [Module k V]

theorem pair_ext {f g : (M ⊗ N).X →ₗ[k] V}
    (h : ∀ m n, f (pair M N m n) = g (pair M N m n)) : f = g := by
  have e : f.comp (project M N) = g.comp (project M N) := TensorProduct.ext' h
  exact LinearMap.ext fun x => by
    obtain ⟨y,rfl⟩ := project_surjective M N x
    exact LinearMap.congr_fun e y

variable (f : M.X →ₗ[k] N.X →ₗ[k] V)
  (e : ∀ a m n, f (right M a m) n = f m (left N a n))

include e in
theorem factors :
    ∃ g : (M ⊗ N).X →ₗ[k] V, ∀ m n, g (pair M N m n) = f m n := by
  let t : M.X ⊗ N.X ⟶ ModuleCat.of k V := ModuleCat.ofHom (TensorProduct.lift f)
  have p : M.actRight ▷ N.X ≫ t =
      ((α_ M.X (A) N.X).hom ≫ M.X ◁ N.actLeft) ≫ t := by
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun x n => ?_
    induction x using TensorProduct.inductionOn with
    | tmul m a => exact e a m n
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  let g : (M ⊗ N).X ⟶ ModuleCat.of k V := coequalizer.desc t p
  have u : BimoduleCenter.q M N ≫ g = t := coequalizer.π_desc ..
  exact ⟨g.hom, fun m n => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom u) (m ⊗ₜ[k] n)⟩

/-- Descend a balanced bilinear map along the balancing projection. -/
def desc : (M ⊗ N).X →ₗ[k] V := (factors M N f e).choose

theorem desc_pair (m : M.X) (n : N.X) : desc M N f e (pair M N m n) = f m n :=
  (factors M N f e).choose_spec m n

end CatLib.BimodulePowers

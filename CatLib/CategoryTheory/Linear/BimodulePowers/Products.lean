/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:14:19 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Actions


/-! # Pure balanced tensors and the two outer actions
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

variable {M N P Q : Modules k R}

/-- The balancing projection. -/
def project (M N : Modules k R) : (M.X ⊗[k] N.X) →ₗ[k] (M ⊗ N).X :=
  (BimoduleCenter.q M N).hom

theorem project_surjective (M N : Modules k R) : Function.Surjective (project M N) :=
  (ModuleCat.epi_iff_surjective (BimoduleCenter.q M N)).mp inferInstance

def pair (M N : Modules k R) : M.X →ₗ[k] N.X →ₗ[k] (M ⊗ N).X :=
  TensorProduct.curry (project M N)

theorem project_tmul (m : M.X) (n : N.X) : project M N (m ⊗ₜ[k] n) = pair M N m n := rfl

theorem balanced (a : R) (m : M.X) (n : N.X) :
    pair M N (right M a m) n = pair M N m (left N a n) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (BimoduleCenter.balance M N))
    ((m ⊗ₜ[k] a) ⊗ₜ[k] n)

theorem left_pair (a : R) (m : M.X) (n : N.X) :
    left (M ⊗ N) a (pair M N m n) = pair M N (left M a m) n :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (BimoduleCenter.left M N))
    (a ⊗ₜ[k] (m ⊗ₜ[k] n))

theorem right_pair (a : R) (m : M.X) (n : N.X) :
    right (M ⊗ N) a (pair M N m n) = pair M N m (right N a n) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (BimoduleCenter.rightAct M N))
    ((m ⊗ₜ[k] n) ⊗ₜ[k] a)

theorem map_pair (f : M ⟶ P) (g : N ⟶ Q) (m : M.X) (n : N.X) :
    underlying (f ⊗ₘ g) (pair M N m n) = pair P Q (underlying f m) (underlying g n) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (BimoduleCenter.q_natural f g)) (m ⊗ₜ[k] n)

theorem reassociate (m : M.X) (n : N.X) (p : P.X) :
    underlying (α_ M N P).hom (pair (M ⊗ N) P (pair M N m n) p) =
      pair M (N ⊗ P) m (pair N P n p) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (BimoduleCenter.q_assoc M N P))
    ((m ⊗ₜ[k] n) ⊗ₜ[k] p)

theorem pair_left (a : R) (m : M.X) :
    underlying (λ_ M).hom (pair (𝟙_ 𝓜) M a m) = left M a m :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (BimoduleCenter.q_left M)) (a ⊗ₜ[k] m)

theorem pair_right (a : R) (m : M.X) :
    underlying (ρ_ M).hom (pair M (𝟙_ 𝓜) m a) = right M a m :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (BimoduleCenter.q_right M)) (m ⊗ₜ[k] a)

end CatLib.BimodulePowers

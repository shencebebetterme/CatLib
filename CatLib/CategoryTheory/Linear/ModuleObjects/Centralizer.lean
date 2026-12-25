/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:37:11 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.RawEquiv
public import CatLib.CategoryTheory.Linear.ModuleObjects.Equivariance
public import CatLib.CategoryTheory.Linear.ModuleObjects.TensorCentralizer

/-! # Reduction of base change to a centralizer in ordinary algebras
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

open scoped TensorProduct
variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k]

theorem representation_one (a : K) :
    representation k K F (a ⊗ₜ[k] 1) = actionMap k K F a :=
  End.ext (NatTrans.ext (funext fun _ => id_comp _))

theorem restrict_baseChange (x : Subalgebra.center k K ⊗[k] End F) :
    restrict k K F (baseChange k K F x) =
      representation k K F (inclusion k K (End F) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a s => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable [Module.Finite k K] [Module.Projective k K] [HasFiniteBiproducts C] [HasCokernels C]

/-- Isomorphism before imposing equivariance. -/
def rawEquiv : K ⊗[k] End F ≃ₐ[k] End (underlying k K F) :=
  (DualFamily.ofProjective k K).underlyingEquiv F

theorem rawEquiv_one (a : K) : rawEquiv k K F (a ⊗ₜ[k] 1) = actionMap k K F a :=
  representation_one k K F a

theorem rawEquiv_mem (x : K ⊗[k] End F) :
    x ∈ centralizer k K (End F) ↔ rawEquiv k K F x ∈ equivariant k K F := by
  rw [mem_equivariant, mem_centralizer]
  refine forall_congr' fun a => ?_
  rw [← rawEquiv_one, Commute, Commute, SemiconjBy, SemiconjBy, ← map_mul, ← map_mul,
    (rawEquiv k K F).injective.eq_iff]

def restrictEquiv : centralizer k K (End F) ≃ₐ[k] equivariant k K F where
  toEquiv := Equiv.subtypeEquiv (rawEquiv k K F).toEquiv (rawEquiv_mem k K F)
  map_mul' x y := Subtype.ext (map_mul (rawEquiv k K F) x.val y.val)
  map_add' x y := Subtype.ext (map_add (rawEquiv k K F) x.val y.val)
  commutes' r := Subtype.ext ((rawEquiv k K F).commutes r)

/-- For any finite projective K the endomorphism algebra is the
centralizer of K inside K ⊗ End(F). -/
def centralizerEquiv : centralizer k K (End F) ≃ₐ[k] End (lift k K F) :=
  (restrictEquiv k K F).trans (equivariantEquiv k K F).symm

theorem centralizerEquiv_apply (x : Subalgebra.center k K ⊗[k] End F) :
    centralizerEquiv k K F (fromCenter k K (End F) x) = baseChange k K F x :=
  (restrict_injective k K F) (restrict_baseChange k K F x).symm

/-- The precise remaining condition on the two algebras in Proposition 3. -/
theorem centralizer_criterion :
    Function.Bijective (baseChange k K F) ↔ Function.Bijective (fromCenter k K (End F)) := by
  have h : ⇑(baseChange k K F) = centralizerEquiv k K F ∘ fromCenter k K (End F) :=
    funext fun x => (centralizerEquiv_apply k K F x).symm
  rw [h, Function.Bijective.of_comp_iff' (centralizerEquiv k K F).bijective]

end CatLib.ModuleObjects

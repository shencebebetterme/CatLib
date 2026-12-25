/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:27:41 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Regular

/-! # Values of pure tensors on families
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w

namespace Families
open MonoidalCategory
open scoped ModuleCat TensorProduct
variable (k : Type u) [CommRing k] (I : Type u)

variable (K : Type u) [CommRing K] [Algebra k K]

/-- The ground ring in each component. -/
abbrev ground := (CategoryTheory.Functor.const (Discrete I)).obj (ModuleCat.of k k)

def extendGround : ground k I ⟶ (regular k I K).obj :=
  Discrete.natTrans fun _ => ModuleCat.ofHom (Algebra.linearMap k K)

variable {k I K}

def groundValue (s : End (𝟭 (Objects k I))) (i : I) : k :=
  ((s.asHom.app (ground k I)).app ⟨i⟩).hom (1 : k)

/-- Naturality for the map sending 1 to 1 is already enough. -/
theorem scalar_value (s : End (𝟭 (Objects k I))) (i : I) :
    ((s.asHom.app (regular k I K).obj).app ⟨i⟩).hom (1 : K) =
      algebraMap k K (groundValue s i) := by
  have h := NatTrans.congr_app (s.asHom.naturality (extendGround k I K)) ⟨i⟩
  have p := congrArg (fun f => ModuleCat.Hom.hom f (1 : k)) h
  change ((s.asHom.app (regular k I K).obj).app ⟨i⟩).hom (algebraMap k K 1) = _ at p
  rw [map_one] at p
  exact p

theorem tmul_value (a : Subalgebra.center k K) (s : End (𝟭 (Objects k I))) (i : I) :
    value (baseChange k K (𝟭 (Objects k I)) (a ⊗ₜ[k] s)) i = groundValue s i • a.val := by
  change @HMul.hMul K K K _ a.val ( ((s.asHom.app (regular k I K).obj).app ⟨i⟩).hom (1 : K)) = _
  rw [scalar_value, mul_comm, ← Algebra.smul_def]

theorem smul_value (a : K) (s : End (𝟭 (Objects k I))) (i : I) :
    value (scalarChange k K (𝟭 (Objects k I)) (a ⊗ₜ[k] s)) i = groundValue s i • a :=
  tmul_value (center k K a) s i

end Families

end CatLib.ModuleObjects

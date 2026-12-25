/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:04:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Unary
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Linked
public import CatLib.Algebra.Cosimplicial.Tangent.Lie
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Monoidal automorphisms and infinitesimal derivations

In degree one the two cocycle equations recover the multiplicative
and additive tensor compatibility conditions on natural transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram TensorReassociation Twisting SimplexCategory Simplicial
namespace Low
open CatLib.Cosimplicial
variable (F : C ⥤ D) [F.Monoidal]

theorem end_commutative (R : Type*) [CommRing R] [Preadditive D] [Linear R D]
    [MonoidalPreadditive D] [MonoidalLinear R D] :
    CommutativeTo 1 (endomorphisms F R) :=
  fun _ _ h => act_one h

theorem aut_commutative : GroupCommutativeTo 1 (automorphisms F) := by
  intro I J f g h x y
  apply aut_toEnd_injective
  exact (act_one h x.toEnd y.toEnd).eq

theorem aut_commutative_id (C : Type*) [Category* C] [MonoidalCategory C] :
    GroupCommutativeTo 2 (automorphisms (𝟭 C)) := by
  intro I J f g h x y
  apply aut_toEnd_injective
  exact (act_two h x.toEnd y.toEnd).eq

theorem face10 (a : Aut F) :
    (automorphisms F).δ 0 (oneAut F a) = twoAut F (addLeft (ofMonoidal D) F F a) :=
  aut_toEnd_injective (unary_zero F a.toEnd)

theorem face11 (a : Aut F) :
    (automorphisms F).δ 1 (oneAut F a) =
      twoAut F (merge (comparison (inferInstance : F.Monoidal)) a) :=
  aut_toEnd_injective (unary_one F a.toEnd)

theorem face12 (a : Aut F) :
    (automorphisms F).δ 2 (oneAut F a) = twoAut F (addRight (ofMonoidal D) F F a) :=
  aut_toEnd_injective (unary_two F a.toEnd)

/-- §4. The actual cocycles are exactly the monoidal automorphisms. -/
theorem cycle_one (a : Aut F) : Cycle (automorphisms F) (oneAut F a) ↔
    MonoidalBetween (inferInstance : F.Monoidal) inferInstance a.asIso := by
  erw [cycle_one_iff, face10, face12, face11, ← map_mul, (twoAut F).injective.eq_iff,
    ← oneCycles_iff_monoidal, oneCycles_iff]

variable (R : Type*) [CommRing R] [Preadditive D] [Linear R D]

def oneAlg : End F ≃ₐ[R] Cochains F (Fin 2) :=
  (endAlgEquivOfPrecomp R (unary C) F).trans (endAlgEquivOfIso R (oneIso F))

def twoAlg : End (two (ofMonoidal D) F) ≃ₐ[R] Cochains F (Fin 3) :=
  (endAlgEquivOfPrecomp R (binary C) _).trans (endAlgEquivOfIso R (twoIso F))

variable [MonoidalPreadditive D] [MonoidalLinear R D]

open CategoryTheory.Functor.Monoidal in
/-- §5. The derivation identity expressed on the original objects. -/
theorem derivation_iff (s : End F) :
    oneAlg F R s ∈ Tangent.derivations (end_commutative F R) ↔
      ∀ U V, (μIso F U V).hom ≫ s.asHom.app (U ⊗ V) =
        (F.obj U ◁ s.asHom.app V + s.asHom.app U ▷ F.obj V) ≫ (μIso F U V).hom := by
  rw [Tangent.mem_derivations]
  change act (δ (n := 1) 0).toOrderHom (oneEnd F s) +
    act (δ (n := 1) 2).toOrderHom (oneEnd F s) = act (δ (n := 1) 1).toOrderHom (oneEnd F s) ↔ _
  rw [unary_zero, unary_two, unary_one]
  change twoAlg F R _ + twoAlg F R _ = twoAlg F R _ ↔ _
  rw [← map_add, (twoAlg F R).injective.eq_iff]
  have p (U V : C) : (leftEnd F s + rightEnd F s).asHom.app (U,V) =
      (middleEnd F s).asHom.app (U,V) ↔
      (μIso F U V).hom ≫ s.asHom.app (U ⊗ V) =
        (F.obj U ◁ s.asHom.app V + s.asHom.app U ▷ F.obj V) ≫ (μIso F U V).hom := by
    rw [End.add_asHom, NatTrans.app_add, left, right, middle, ← Category.assoc,
      Iso.eq_comp_inv, eq_comm]
  exact ⟨fun e U V => (p U V).mp (by rw [e]), fun e =>
    End.ext (NatTrans.ext (funext fun X => (p X.1 X.2).mpr (e X.1 X.2)))⟩

end Low

end CatLib.TensorNerve

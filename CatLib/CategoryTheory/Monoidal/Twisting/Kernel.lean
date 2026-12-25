/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:46:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Forget

/-! # Second cohomology as a kernel

Davydov §§3–4. The kernel calculation also applies after restricting the allowed
autoequivalences to any subgroup on the side of the underlying functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C} {B : TensorReassociation D} {P : TensorReassociation E}

namespace TensorAut
variable [A.Coherent]

def toFiber (p : A.Comparison A (𝟭 C)) : (forget A).ker :=
  ⟨fixed p, (mem_ker _).mpr ⟨p,rfl⟩⟩

theorem toFiber_eq (p q : A.Comparison A (𝟭 C)) :
    toFiber p = toFiber q ↔ second p = second q :=
  Subtype.ext_iff.trans ((fixed_eq p q).trans (second_eq p q).symm)

omit [A.Coherent] in
theorem onto : Function.Surjective (toFiber (A := A)) := by
  intro x
  obtain ⟨p,h⟩ := (mem_ker _).mp x.property
  exact ⟨p, Subtype.ext h.symm⟩

/-- The group isomorphism from `h²(id)` to the kernel of forgetting the comparison. -/
def kernelEquiv (A : TensorReassociation C) [A.Coherent] :
    hTwo (identity A) ≃* (forget A).ker where
  toFun x := toFiber ((second_surjective A x).choose)
  invFun x := second ((onto x).choose)
  left_inv x := by
    exact ((toFiber_eq _ _).mp (onto _).choose_spec).trans (second_surjective A x).choose_spec
  right_inv x := by
    exact ((toFiber_eq _ _).mpr (second_surjective A (second (onto x).choose)).choose_spec).trans
      (onto x).choose_spec
  map_mul' x y := by
    let p := (second_surjective A x).choose
    let q := (second_surjective A y).choose
    have e : toFiber (q.comp p) = toFiber p * toFiber q := Subtype.ext (fixed_mul p q)
    refine Eq.trans ?_ e
    rw [toFiber_eq, second_comp]
    exact (second_surjective A (x * y)).choose_spec.trans
      (congrArg₂ (· * ·) (second_surjective A x).choose_spec (second_surjective A y).choose_spec).symm

theorem kernelEquiv_second (p : A.Comparison A (𝟭 C)) :
    (kernelEquiv A (second p)).val = fixed p :=
  congrArg Subtype.val ((toFiber_eq _ p).mpr (second_surjective A (second p)).choose_spec)

end TensorAut

end CatLib.Twisting

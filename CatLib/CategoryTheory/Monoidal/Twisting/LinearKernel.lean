/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:47:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Kernel
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # The kernel on linear autoequivalences

Restricting the forgetful homomorphism to a subgroup on the underlying side
does not change its kernel. Apply this to linear functors for Davydov §3.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable (k : Type*) [Semiring k] [Preadditive C] [Linear k C]
  (A : TensorReassociation C)

/-- The subgroup formed by the classes of linear equivalences. -/
def linearAut : Subgroup (ProductAut A) where
  carrier := {x | ∃ f : Multiplicative A A, ProductAut.of f = x ∧ f.equiv.functor.Linear k}
  one_mem' := ⟨.refl A, rfl, (inferInstance : (𝟭 C).Linear k)⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl,h⟩ ⟨g,rfl,j⟩
    exact ⟨g.trans f, rfl, (inferInstance : (g.equiv.functor ⋙ f.equiv.functor).Linear k)⟩
  inv_mem' := by
    rintro _ ⟨f,rfl,h⟩
    exact ⟨f.symm, ProductAut.of_symm f, (inferInstance : f.equiv.inverse.Linear k)⟩

theorem mem_linearAut (f : Multiplicative A A) :
    ProductAut.of f ∈ linearAut k A ↔ f.equiv.functor.Linear k := by
  constructor
  · rintro ⟨g,e,h⟩
    obtain ⟨u⟩ := (ProductAut.of_eq _ _).mp e
    exact CategoryTheory.Functor.linear_of_iso k u
  · exact fun h => ⟨f,rfl,h⟩

theorem mem_linearTensorAut (f : Strong A A) :
    TensorAut.of f ∈ (linearAut k A).comap (TensorAut.forget A) ↔ f.equiv.functor.Linear k :=
  mem_linearAut k A f.forget

/-- Restrict a homomorphism to the inverse image of a subgroup. -/
def subgroupKernel {G H : Type*} [Group G] [Group H] (f : G →* H) (S : Subgroup H) :
    f.ker ≃* (f.subgroupComap S).ker where
  toFun x :=
    ⟨⟨x.val, Subgroup.mem_comap.mpr ((MonoidHom.mem_ker.mp x.property).symm ▸ S.one_mem)⟩,
      MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp x.property))⟩
  invFun y := ⟨y.val.val,
    MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp y.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Davydov §§3–4 over the given ground ring, with no finiteness condition. -/
def linearKernelEquiv [A.Coherent] :
    hTwo (identity A) ≃* ((TensorAut.forget A).subgroupComap (linearAut k A)).ker :=
  (TensorAut.kernelEquiv A).trans (subgroupKernel _ _)

end CatLib.Twisting

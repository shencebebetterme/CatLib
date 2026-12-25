/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:53:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Action

/-! # The two equivalence relations on monoidal structures

Allowing a subgroup of autoequivalences gives the orbit set for that subgroup.
This includes all autoequivalences preserving the bifunctor, and over a ground
ring precisely the linear ones if desired.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C}

namespace Forms
variable (S : Subgroup (ProductAut A))

/-- Allow any monoidal equivalence whose underlying class belongs to `S`. -/
def EquivalentBy (u v : Structures A) : Prop :=
  ∃ f : Strong (replace u.val) (replace v.val), ProductAut.of (underlying f) ∈ S

theorem equivalentBy_iff (u v : Structures A) :
    EquivalentBy S u v ↔ (MulAction.orbitRel S (Forms A)).r (of u) (of v) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨f,h⟩
    have e : Carries (ProductAut.of (underlying f)) u v := ⟨f,rfl⟩
    exact ⟨⟨_, S.inv_mem h⟩, smul_eq_iff.mpr e.symm⟩
  · rintro ⟨a,h⟩
    have k : Carries a.val v u := smul_eq_iff.mp h
    obtain ⟨f,hf⟩ := k.symm
    exact ⟨f,hf.symm ▸ S.inv_mem a.property⟩

/-- Equivalence relation stated directly in terms of monoidal equivalences. -/
def equivalences : Setoid (Structures A) where
  r := EquivalentBy S
  iseqv := by
    have eq : EquivalentBy S = fun u v => (MulAction.orbitRel S (Forms A)).r (of u) (of v) :=
      funext fun u => funext fun v => propext (equivalentBy_iff S u v)
    rw [eq]
    exact (Setoid.comap of (MulAction.orbitRel S (Forms A))).iseqv

/-- Davydov §3. First quotient by the identity functor, then take orbits. -/
def orbitEquiv :
    Quotient (equivalences S) ≃ Quotient (MulAction.orbitRel S (Forms A)) :=
  Equiv.ofBijective (Quotient.map of (fun _ _ h => (equivalentBy_iff S _ _).mp h)) (by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y fun u v e => Quotient.sound ?_
      exact (equivalentBy_iff S u v).mpr (Quotient.exact e)
    · intro x
      refine Quotient.inductionOn x fun y => ?_
      exact Quotient.inductionOn y fun u => ⟨Quotient.mk _ u, rfl⟩)

theorem equivalentBy_top (u v : Structures A) :
    EquivalentBy ⊤ u v ↔ Nonempty (Strong (replace u.val) (replace v.val)) :=
  ⟨fun ⟨f,_⟩ => ⟨f⟩, fun ⟨f⟩ => ⟨f,trivial⟩⟩

theorem equivalentBy_linear (k : Type*) [Semiring k] [Preadditive C] [Linear k C]
    (u v : Structures A) :
    EquivalentBy (linearAut k A) u v ↔
      ∃ f : Strong (replace u.val) (replace v.val), f.equiv.functor.Linear k :=
  exists_congr fun f => mem_linearAut k A (underlying f)

end Forms

end CatLib.Twisting

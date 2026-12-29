/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:03:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.SelfPairing
public import CatLib.TensorCategory.Pivotal.PairingNorm

/-! # Self-pairing traces under isomorphisms and tensor functors

A self-pairing on a simple object has intrinsic loop value. Its image
under a linear tensor functor has a self-pairing with the same value,
even if that image is no longer simple.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
set_option backward.isDefEq.respectTransparency false

/-- Self-pairing traces on isomorphic simples agree, independently of
the exact pairings. -/
theorem SelfPairing.trace_eq_of_iso (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] {X Y : C} [Simple Y]
    (p : ExactPairing X X) (q : ExactPairing Y Y) (e : X ≅ Y) :
    pairingTrace k p p = pairingTrace k q q := by
  obtain ⟨s,hs⟩ := SelfPairing.transport e p
  have h := SelfPairing.loop_eq (k := k) s q fun f => by
    obtain ⟨c,hc⟩ := exists_smul_id_eq (split_of_isAlgClosed C k Y) f
    exact ⟨c,hc.symm⟩
  exact (pairingTrace_eq_iff _ _ _ _).mpr (hs.symm.trans (h.trans (pairingTrace_asHom _ _ _)))

/-- Carry a self-pairing across a strong linear tensor functor and an
isomorphism to any chosen representative of the image. -/
theorem SelfPairing.transport_trace (k : Type*) [Field k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    {X : C} {Y : D} (p : ExactPairing X X) (e : F.obj X ≅ Y) :
    ∃ q : ExactPairing Y Y, pairingTrace k p p = pairingTrace k q q := by
  let := p
  obtain ⟨q,h⟩ := SelfPairing.transport e (mapExactPairing F X X)
  exact ⟨q, (pairingTrace_map k F (X := X) (Y := X)).symm.trans
    ((pairingTrace_eq_iff _ _ _ _).mpr (h.symm.trans (pairingTrace_asHom _ _ _)))⟩

end CatLib

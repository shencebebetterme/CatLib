/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:37:46 +08:00
-/
module

public import CatLib.FusionCategory.Witt.IsingDimension
public import CatLib.FusionCategory.Grading.DeligneTowers
public import CatLib.FusionCategory.Grading.PrimePowerDescent
public import CatLib.FusionCategory.Grading.NilpotentCentralizer

/-! # Categorical characterization of the pointed and Ising subgroup

A Witt class in this subgroup admits a nilpotent representative. Its
completely anisotropic representative is itself nilpotent. This also
characterizes the classes admitting any weakly group-theoretical model.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory Signature.Pointed
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {X : Model k} {x : WittGroup k}

theorem nilpotent_representative (h : x ∈ pointedSubgroup k ⊔ isingSubgroup k) :
    ∃ Y : Model k, classOf Y = x ∧ IsNilpotentFusion Y.C := by
  obtain ⟨p,hp,i,hi,rfl⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨_,B,rfl,b,_⟩ := presents_iff.mp hp
  obtain ⟨I,rfl,d⟩ := ising_iff_dimension_four.mp hi
  have ni : IsNilpotentFusion I.C := nilpotent_of_primePower_of_charZero k (n:=2)
    Nat.prime_two (by norm_num;exact d)
  exact ⟨B.tensor I,tensor_class B I,(nilpotent_of_pointed (k:=k) b).deligne k ni⟩

theorem mem_pointed_ising_iff_weak :
    x ∈ pointedSubgroup k ⊔ isingSubgroup k ↔
      ∃ Y : Model k, classOf Y = x ∧ IsWeaklyGroupTheoreticalFusion k Y.C := by
  constructor
  · intro h
    obtain ⟨Y,rfl,n⟩ := nilpotent_representative h
    exact ⟨Y,rfl,weaklyGroupTheoretical_of_nilpotent k _ n⟩
  rintro ⟨Y,rfl,w⟩
  exact weak_mem_pointed_ising_over (X:=Y) w

/-- Minimal representatives recognize the subgroup without an existential
quantifier or a choice of Morita partner. -/
theorem anisotropic_nilpotent_iff (a : IsCompletelyAnisotropic k X.C) :
    IsNilpotentFusion X.C ↔ classOf X ∈ pointedSubgroup k ⊔ isingSubgroup k := by
  refine ⟨fun n => weak_mem_pointed_ising_over (X:=X)
    (weaklyGroupTheoretical_of_nilpotent k _ n),fun h => ?_⟩
  obtain ⟨Y,e,w⟩ := mem_pointed_ising_iff_weak.mp h
  obtain ⟨Z,_,b,v,t⟩ := weak_representative (X:=Y) w
  obtain ⟨E⟩ := anisotropic_unique (e.symm.trans t) a b
  exact (nilpotent_of_anisotropic (X:=Z) v b).of_embedding k E.equiv.functor
    E.equiv.fullyFaithfulFunctor

end CatLib.Witt

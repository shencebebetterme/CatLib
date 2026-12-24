/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:31:08 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.KaroubianSemisimplification
public import CatLib.CategoryTheory.Linear.TraceScaling

/-! # Spherical semisimplification without a bound on the simple classes

Apply the Karoubian proof of Etingof–Ostrik 2.6 to a tensor category.
Cyclicity kills nilpotent endomorphisms by image factorization, so
sphericity supplies all remaining trace assumptions in Proposition 2.4.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalStructure
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [TensorCategory k C]
    (p : PivotalStructure C) (hs : p.IsTraceSpherical)
local notation "T" => p.cyclicTrace k
local notation "Q" => CyclicTrace.Quot (p.cyclicTrace k)
local instance sphericalHomFinite (X Y : C) : FiniteDimensional k (X ⟶ Y) := LocallyFinite.hom_finite X Y
local instance sphericalEndFinite (X : C) : FiniteDimensional k (X ⟶ X) := LocallyFinite.hom_finite X X

/-- The semisimple tensor structure on the trace quotient of any spherical
tensor category. No finiteness or smallness condition on simple classes. -/
@[instance_reducible] def sphericalSemisimplification : TensorCategory k Q :=
  p.karoubianTensorCategory k (T).killsNilpotents_of_abelian
    (fun X _ => by rw [hs]) (IsTensorCategory.unit_scalars (k := k) (C := C))

theorem sphericalSemisimplification_semisimple :
    letI := p.sphericalSemisimplification k hs
    ∀ X : Q, IsFiniteSemisimple X :=
  (T).karoubian_semisimple (T).killsNilpotents_of_abelian

theorem sphericalSemisimplification_fusion_iff :
    letI := p.sphericalSemisimplification k hs
    IsFusionCategory k Q ↔ Finite (T).Label :=
  p.karoubian_fusion_iff k (T).killsNilpotents_of_abelian
    (fun X _ => by rw [hs]) (IsTensorCategory.unit_scalars (k := k) (C := C))

end CatLib.PivotalStructure

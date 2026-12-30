/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:30:19 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleTransport
public import CatLib.CategoryTheory.Monoidal.GrothendieckFaithful
public import CatLib.TensorCategory.GroupRingCategorification

/-! # Transporting a based Grothendieck-ring identification

The map induced on the Grothendieck ring takes each marked basis
element to the corresponding simple class. This argument uses neither
a finite rank nor a comparison between the two ground fields.
-/

@[expose] public section
noncomputable section
namespace CatLib.Categorification
open CategoryTheory

variable {I A : Type*} [Ring A] {R : BasedRingData I A}
    {k l : Type*} [Field k] [Field l]
    {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [SemisimpleMultitensorCategory k C]
    {D : Type*} [Category* D] [Abelian D] [Linear l D] [MonoidalCategory D]
    [RigidCategory D] [MonoidalPreadditive D] [SemisimpleMultitensorCategory l D]

/-- Push forward a marking by the induced ring isomorphism. -/
def transport (Q : Categorification R k C) (E : C ≌ D) [E.functor.Monoidal] :
    Categorification R l D where
  ringEquiv := Q.ringEquiv.trans (GrothendieckRing.mapEquiv E.functor)
  indices := Q.indices.trans (SimpleClass.equivOfEquivalence E)
  on_basis i := by
    rw [RingEquiv.trans_apply, Q.on_basis, GrothendieckRing.mapEquiv_apply,
      GrothendieckRing.map_of]
    exact (GrothendieckRing.of_iso (SimpleClass.mapRepIso E.functor _)).symm

@[simp] theorem transport_indices (Q : Categorification R k C) (E : C ≌ D) [E.functor.Monoidal] :
    (Q.transport (l := l) E).indices = Q.indices.trans (SimpleClass.equivOfEquivalence E) := rfl

@[simp] theorem transport_ringEquiv (Q : Categorification R k C) (E : C ≌ D) [E.functor.Monoidal] :
    (Q.transport (l := l) E).ringEquiv = Q.ringEquiv.trans (GrothendieckRing.mapEquiv E.functor) :=
  rfl

/-- Tensor equivalences identify the full sets of markings. -/
def equivOfEquivalence (E : C ≌ D) [E.functor.Monoidal] :
    Categorification R k C ≃ Categorification R l D := by
  letI : E.symm.functor.Monoidal := E.inverseMonoidal
  exact
    { toFun Q := Q.transport E
      invFun Q := Q.transport E.symm
      left_inv Q := ext_indices (Equiv.ext fun i =>
        (SimpleClass.equivOfEquivalence E).symm_apply_apply (Q.indices i))
      right_inv Q := ext_indices (Equiv.ext fun i =>
        (SimpleClass.equivOfEquivalence E).apply_symm_apply (Q.indices i)) }

theorem transport_trans {m : Type*} [Field m]
    {B : Type*} [Category* B] [Abelian B] [Linear m B] [MonoidalCategory B]
    [RigidCategory B] [MonoidalPreadditive B] [SemisimpleMultitensorCategory m B]
    (Q : Categorification R k C) (E : C ≌ D) [E.functor.Monoidal]
    (F : D ≌ B) [F.functor.Monoidal] :
    letI : (E.trans F).functor.Monoidal := inferInstanceAs (E.functor ⋙ F.functor).Monoidal
    Q.transport (l := m) (E.trans F) = (Q.transport (l := l) E).transport F := by
  apply ext_indices
  exact Equiv.ext fun i => SimpleClass.equivOfEquivalence_trans E F (Q.indices i)

end CatLib.Categorification

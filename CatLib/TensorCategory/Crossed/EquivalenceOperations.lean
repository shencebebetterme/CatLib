/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:49:24 +08:00
-/
module

public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Crossed.GaugingClasses
public import CatLib.TensorCategory.Equivariantization.MonoidalInverse

/-! # Identity, inverse and composition of crossed braided equivalences

Equivariantization sends the identity, composite and inverse to their
ordinary counterparts by monoidal comparison isomorphisms. Detection
of the grading and crossings on induced objects then recovers all the
crossed coherence conditions. This also makes the relation used in
the gauging quotient effective.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroupAction EquivariantObject
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace CrossedBraiding
universe u
variable {k : Type u} {G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {C D R : Type*}
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    [Category* R] [FusionCategory k R] [Fintype (SimpleClass R)]
    [CategoricalGroupAction G R] [TensorGroupAction k G R]
    {γ : FusionGrading k C G} {τ : FusionGrading k D G} {η : FusionGrading k R G}
    {B : CrossedBraiding γ} {A : CrossedBraiding τ} {Z : CrossedBraiding η}

namespace CrossedFunctor
/-- The identity functor as a crossed braided functor. -/
def id (B : CrossedBraiding γ) : CrossedFunctor B B := by
  let P := ModuleFunctor.id (Discrete G) C
  let : P.toFunctor.Additive := (inferInstance : (𝟭 C).Additive)
  let : P.toFunctor.Linear k := (inferInstance : (𝟭 C).Linear k)
  let : P.toFunctor.Monoidal := (inferInstance : (𝟭 C).Monoidal)
  refine ofPreservesGauging P (id_lineator_monoidal C) ?_
  apply preservesGauging_of_braided B B P (id_lineator_monoidal C)
  let := B.gauging
  let : (ModuleFunctor.id (Discrete G) C).toFunctor.Monoidal := ‹P.toFunctor.Monoidal›
  let := mapFunctorMonoidal (ModuleFunctor.id (Discrete G) C) (id_lineator_monoidal C)
  let : (mapIdIso G C).hom.IsMonoidal := mapIdIso_monoidal G C
  let : (mapIdIso G C).symm.hom.IsMonoidal := inferInstanceAs (mapIdIso G C).inv.IsMonoidal
  let : (mapFunctor (ModuleFunctor.id (Discrete G) C)).LaxBraided := Functor.LaxBraided.ofNatIso (mapIdIso G C).symm
  exact Functor.LaxBraided.braided (F := mapFunctor (ModuleFunctor.id (Discrete G) C))

/-- Compose the tensor functors and their lineators. -/
def comp (a : CrossedFunctor B A) (b : CrossedFunctor A Z) : CrossedFunctor B Z := by
  let P := a.toModuleFunctor.comp b.toModuleFunctor
  let : P.toFunctor.Additive := (inferInstance : (a.toFunctor ⋙ b.toFunctor).Additive)
  let : P.toFunctor.Linear k := (inferInstance : (a.toFunctor ⋙ b.toFunctor).Linear k)
  let : P.toFunctor.Monoidal := (inferInstance : (a.toFunctor ⋙ b.toFunctor).Monoidal)
  let t := fun g => lineatorIso_comp_monoidal a.toModuleFunctor b.toModuleFunctor
    g (a.lineator g) (b.lineator g)
  refine ofPreservesGauging P t ?_
  apply preservesGauging_of_braided B Z P t
  let := B.gauging
  let := A.gauging
  let := Z.gauging
  let := a.gaugingBraided
  let := b.gaugingBraided
  let : (a.toModuleFunctor.comp b.toModuleFunctor).toFunctor.Monoidal := ‹P.toFunctor.Monoidal›
  let := mapFunctorMonoidal (a.toModuleFunctor.comp b.toModuleFunctor) t
  let j := mapCompIso a.toModuleFunctor b.toModuleFunctor
  let : j.hom.IsMonoidal := mapCompIso_monoidal _ _ a.lineator b.lineator
  let : j.symm.hom.IsMonoidal := inferInstanceAs j.inv.IsMonoidal
  let : (mapFunctor (a.toModuleFunctor.comp b.toModuleFunctor)).LaxBraided := Functor.LaxBraided.ofNatIso j.symm
  exact Functor.LaxBraided.braided (F := mapFunctor (a.toModuleFunctor.comp b.toModuleFunctor))

end CrossedFunctor

namespace CrossedEquivalence

/-- The identity functor as a crossed braided equivalence. -/
def refl (B : CrossedBraiding γ) : CrossedEquivalence B B :=
  { CrossedFunctor.id B with isEquivalence := inferInstanceAs (𝟭 C).IsEquivalence }

/-- Compose crossed equivalences using composition of crossed functors. -/
def trans (a : CrossedEquivalence B A) (b : CrossedEquivalence A Z) : CrossedEquivalence B Z :=
  { a.toCrossedFunctor.comp b.toCrossedFunctor with
    isEquivalence := (a.equiv.trans b.equiv).isEquivalence }

/-- The inverse module equivalence with the mate tensor and action comparisons. -/
def symm (a : CrossedEquivalence B A) : CrossedEquivalence A B := by
  let P := a.equiv.inverse
  let E := a.equiv.toFunctor.asEquivalence
  let : E.functor.Linear k := a.kLinear
  let : E.functor.Monoidal := a.monoidal
  let : P.toFunctor.Linear k := Equivalence.inverseLinear k E
  let : P.toFunctor.Monoidal := E.inverseMonoidal
  let t := fun g => inverse_lineator_monoidal a.equiv g (a.lineator g)
  refine ofPreservesGauging P t ?_
  apply preservesGauging_of_braided A B P.toModuleFunctor t
  let := B.gauging
  let := A.gauging
  let e := mapEquivalence a.equiv
  let : e.functor.Braided := a.gaugingBraided
  let : e.inverse.Monoidal := mapFunctorMonoidal P.toModuleFunctor t
  let : e.counitIso.hom.IsMonoidal := mapEquivalence_counit_monoidal a.equiv a.lineator
  let := inverseBraidedOfCounit e
  exact Functor.LaxBraided.braided (F := e.inverse)

end CrossedEquivalence
end CrossedBraiding

namespace Gauging
open CrossedBraiding
universe v w u
variable {k : Type u} {G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]

theorem Crossed.equivalence : Equivalence (Crossed.Equivalent.{v,w} (k := k) (G := G)) :=
  ⟨fun X => ⟨CrossedEquivalence.refl X.crossing⟩, fun ⟨a⟩ => ⟨a.symm⟩,
    fun ⟨a⟩ ⟨b⟩ => ⟨a.trans b⟩⟩

/-- Equality in the crossed quotient gives an actual crossed braided equivalence. -/
theorem Crossed.mk_eq_iff {X Y : Crossed.{v,w} k G} :
    Quot.mk Crossed.Equivalent X = Quot.mk Crossed.Equivalent Y ↔ X.Equivalent Y := by
  rw [Quot.eq, (Crossed.equivalence.{v,w} (k := k) (G := G)).eqvGen_iff]

end Gauging
end CatLib

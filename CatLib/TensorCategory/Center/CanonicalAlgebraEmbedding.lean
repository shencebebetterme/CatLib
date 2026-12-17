/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:12:57 +08:00
-/
module

public import CatLib.TensorCategory.Center.TransportedInduction
public import CatLib.TensorCategory.Condensation.AlgebraIso
public import CatLib.TensorCategory.Module.BlockMoritaDual

/-! # Reconstruction from an embedding of canonical central algebras

This is the last step of Ostrik–Utiralova, Corollary 5.14, which corrects
the proof of EGNO 8.12.3. In any characteristic a center equivalence carrying
one canonical algebra into the other recovers a linear tensor equivalence.
-/

@[expose] public section
noncomputable section

namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {B C : Type*} [Category* B] [Category* C]
  [FiniteTensorCategory k B] [FiniteTensorCategory k C]
  {I : B ⥤ Center B} (a : Center.forget B ⊣ I) (E : LinearBraidedEquivalence k (Center B) (Center C))
  {J : C ⥤ Center C} (b : Center.forget C ⊣ J)
  (f : transportedAlgebra a E ⟶ TensorFunctor.inducedUnitAlgebra b) [Mono f.hom]
attribute [local instance] FusionCenter.centerRigid
local notation "L" => transportedAlgebra a E
local notation "P" => TensorFunctor.inducedUnitAlgebra b
local instance : IsCommMonObj (L).X := (E.equiv.functor.mapCommMon.obj
  (CommMon.mk (TensorFunctor.inducedUnitAlgebra a).X)).comm
local instance : IsIso f := isIso_of_mono_transportedAlgebra a E b f

/-- The underlying equivalence uses induction, change of scalars along the
algebra isomorphism, then the inverse of induction in the target. -/
def equivalenceOfCanonicalEmbedding : B ≌ C :=
  ((transportedAlgebraModules a E).trans (RightModules.restrictIsoEquivalence (asIso f).symm)).trans
    (inducedModulesEquivalence k b).symm

instance : (equivalenceOfCanonicalEmbedding a E b f).functor.Linear k :=
  inferInstanceAs ((((transportedAlgebraModules a E).functor ⋙
    (RightModules.restrictIsoEquivalence (asIso f).symm).functor) ⋙ (inducedModulesEquivalence k b).inverse).Linear k)

instance : (equivalenceOfCanonicalEmbedding a E b f).functor.Monoidal := by
  letI := RightModules.negativeMonoidal (L).X
  letI := RightModules.negativeMonoidal (P).X
  letI := transportedAlgebraModulesMonoidal a E
  letI := RightModules.restrictIsoEquivalenceNegativeMonoidal (asIso f).symm
  letI := inducedModulesEquivalenceMonoidal k b
  letI := (inducedModulesEquivalence k b).inverseMonoidal
  exact inferInstanceAs (((transportedAlgebraModules a E).functor ⋙
    (RightModules.restrictIsoEquivalence (asIso f).symm).functor) ⋙ (inducedModulesEquivalence k b).inverse).Monoidal

universe u v

include f in
/-- In particular, the presentation of one canonical algebra inside that of a
known Morita dual supplies the desired Morita witness, preserving its universe. -/
theorem morita_of_canonical_embedding {D : Type*} [Category* D] [FiniteTensorCategory k D]
    (h : AreCategoricallyMoritaEquivalent.{u,v} k D C) : AreCategoricallyMoritaEquivalent.{u,v} k D B := by
  let d : D ≌ D := CategoryTheory.Equivalence.refl
  let : d.functor.Linear k := inferInstanceAs ((𝟭 D).Linear k)
  let : d.functor.Monoidal := inferInstanceAs (𝟭 D).Monoidal
  exact h.ofEquivalences d (equivalenceOfCanonicalEmbedding a E b f)

end CatLib.CentralEnd

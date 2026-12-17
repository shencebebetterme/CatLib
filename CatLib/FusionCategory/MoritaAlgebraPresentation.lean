/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:23:44 +08:00
-/
module

public import CatLib.FusionCategory.MoritaWitness
public import CatLib.FusionCategory.SimpleModuleGenerator
public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.FusionCategory.Witt.InternalEndSeparability
public import CatLib.TensorCategory.Module.CanonicalDimension
public import CatLib.TensorCategory.Module.MoritaTransport

/-! # Connected algebra presentations for categorical Morita equivalence

Pick a simple object in a Morita module category and apply reconstruction
to its internal endomorphism algebra. The transported Morita comparison
uses right modules over a connected separable algebra. This is the first
step of the proof of EGNO Lemma 9.8.3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
set_option backward.isDefEq.respectTransparency false

universe v w
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{v} C] [FusionCategory k C]
    {D : Type*} [Category* D] [FusionCategory k D]

/-- In characteristic zero a Morita equivalence between fusion categories
can be presented by a connected separable algebra in the source. -/
theorem AreCategoricallyMoritaEquivalent.exists_connected_presentation
    (mor : AreCategoricallyMoritaEquivalent.{w,v} k C D) :
    ∃ A : Mon C, IsSeparableAlgebraObject A.X ∧ Module.finrank k (𝟙_ C ⟶ A.X) = 1 ∧
      Nonempty (MoritaDualEquivalence (C := C) (D := D) k (RightModules A.X)) := by
  obtain ⟨M, cat, ab, lin, act, lmod, ex, ⟨p⟩⟩ := mor
  let : Projective (𝟙_ C) :=
    projective_of_semisimple (IsMultifusionCategory.semisimple (C := C) (k := k)) _
  let ss := ex.semisimple k
  let i := Classical.choice (p.nonempty_simples ss)
  choose H rep using fun n : M => exists_rep (C := C) k i.rep n
  let h (n : M) := (rep n).some
  let A := endAlgebra (h i.rep)
  let K := reconstructionFromSimple ss (p.indecomposable ss) i h
  let : K.toFunctor.Linear k := ModuleFunctor.linearOfAction k K.toModuleFunctor
  exact ⟨A, separable_endAlgebra k h ss, CanonicalAlgebra.connected_internalEnd k (h i.rep),
    ⟨p.transport K⟩⟩

end CatLib

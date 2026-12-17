/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:26:28 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ModuleInternalHom
public import CatLib.FusionCategory.SimpleModuleGenerator

/-! # Reconstruction by a stabilizer algebra

For an indecomposable semisimple Vec_G^ω-module category, choose a simple i.
Its internal End is an algebra on the sum of the lines of Stab_G(i), and
[i,−] identifies the module category with right modules over this algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] [IsAlgClosed k]
  (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)
local notation "T" => TwistedGradedVec ω hω
variable {M : Type*} [Category.{u} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction (TwistedGradedVec ω hω) M] [LinearModuleCategory (TwistedGradedVec ω hω) M k]

/-- At each simple i there is an algebra A with carrier ⨁_{g∈Stab(i)} k_g
and a module equivalence M ≃ Mod_{Vec_G^ω}(A). The multiplication of A is internal composition. -/
theorem exists_stabilizerAlgebra (ss : ∀ n : M, IsFiniteSemisimple n)
    (irr : IsIndecomposableSemisimpleAction (C := T) (M := M)) (i : SimpleClass M) :
    letI := simpleAction ω hω M
    ∃ A : Mon T, Nonempty (A.X ≅ (GradedVec.supportedLines k (MulAction.stabilizer G i) (Set.toFinite _) : T)) ∧
      Nonempty (ModuleEquivalence T M (RightModules A.X)) := by
  let := simpleAction ω hω M
  let rep := fun n : M => ModuleInternalHom.fusionWitness (C := T) k i.rep n
  let : (actionRight T i.rep).Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨ModuleInternalHom.endAlgebra (rep i.rep), ⟨internalEndIsoStabilizer i (rep i.rep)⟩,
    ⟨ModuleInternalHom.reconstructionFromSimple ss irr i rep⟩⟩

end CatLib.TwistedGradedVec

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:33:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Average
public import CatLib.TensorCategory.Module.SimpleAlgebraDual
public import CatLib.TensorCategory.Pivotal.SphericalTrace

/-! # The dimension of a simple nondegenerate algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory Limits MonoidalCategory MonObj Bimodule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] (p : PivotalStructure C) (A : Mon C)
  [Simple ((toActionModules A A).obj (Bimod.regular A))]
set_option quotPrecheck false
local notation "R" => (toActionModules A A).obj (Bimod.regular A)

theorem average_scalar (h : Nondegenerate p A.X) (f : 𝟙_ C ⟶ A.X) :
    ∃ a : k, average h (leftProduct f) = a • 𝟙 A.X := by
  let g : Bimod.regular A ⟶ Bimod.regular A := {
    hom := average (A := A.X) h (leftProduct f)
    left_act_hom := average_left h _
    right_act_hom := average_right h (product_right_linear f) }
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  let := Bimodule.linearModuleCategory k A
  let F := (leftActionMonad (RightModules A.X) A.X).forget ⋙ (rightModuleMonad A.X).forget
  let : FiniteDimensional k ((R) ⟶ (R)) :=
    FiniteDimensional.of_injective (F.mapLinearMap k) F.map_injective
  obtain ⟨a,w⟩ := endomorphism_simple_eq_smul_id k ((toActionModules A A).map g)
  exact ⟨a,congrArg (fun u : (R) ⟶ (R) => u.f.f) w.symm⟩

omit [IsAlgClosed k] in
include k in
theorem trace_ne_zero (h : Nondegenerate p A.X) : regularTrace p A.X ≠ 0 := by
  intro zero
  have e := ComonObj.comul_counit (X := A.X) (self := canonical h)
  change (canonical h).comul ≫ A.X ◁ regularTrace p A.X = _ at e
  rw [zero] at e
  have z : 𝟙 A.X = 0 := by
    simpa using congrArg (fun x => x ≫ (ρ_ A.X).hom) e.symm
  apply id_nonzero (R)
  apply Monad.Algebra.Hom.ext
  apply Monad.Algebra.Hom.ext
  exact z

include k in
/-- Simplicity as a bimodule forces nonzero categorical dimension, with
no positivity assumption on the pivot. -/
theorem simple_dimension (hs : p.IsSpherical) (h : Nondegenerate p A.X) :
    (p.dim A.X).asHom ≠ 0 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let := FusionCategory.projective_simple k (𝟙_ C)
  let t := regularTrace p A.X
  let : Epi t := epi_of_nonzero_to_simple (trace_ne_zero k p A h)
  let f := Projective.factorThru (𝟙 (𝟙_ C)) t
  have w : f ≫ regularTrace p A.X = 𝟙 _ := Projective.factorThru_comp _ _
  obtain ⟨a,e⟩ := average_scalar k p A h f
  have eq := average_trace h (leftProduct f)
  rw [e,← p.isTraceSpherical_of_isSpherical k hs (leftProduct f),product_trace,w,
    Linear.smul_comp,Category.id_comp,Linear.comp_smul,trace_unit] at eq
  intro zero
  rw [zero,smul_zero] at eq
  exact id_nonzero (𝟙_ C) eq.symm

end CatLib.FrobeniusPairing

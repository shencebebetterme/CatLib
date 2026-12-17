/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:13:57 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.AdjointBranches
public import CatLib.FusionCategory.ModularHeight.IsingCondense

/-! # The three branches of the symplectic adjoint embedding

The two condensations preserve charge. The dimension-four local category
therefore has the Ising twists, so its three underlying branches in the
first condensation have separate support and equal squared norm.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour
open CategoryTheory MonoidalCategory Limits FusionCenter ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts regular
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 200000

theorem E_charge [Fintype (SimpleClass E.C)] :
    multiplicativeCentralCharge ribbon = Ising.ζ ^ 5 := by
  let := SimpleClass.fintype ℂ S
  let T' : ambient.C := T
  let : MonObj T' := regular
  let : Fintype (SimpleClass (LocalModules T')) :=
    inferInstanceAs (Fintype (SimpleClass E.C))
  let : Fintype (SimpleClass ambient.C) := inferInstanceAs (Fintype (SimpleClass S))
  exact (Witt.charge_local (X := ambient) T' regular_etale S_positive).trans S_charge

private theorem prim : IsPrimitiveRoot (Ising.ζ ^ 5) 16 :=
  Ising.ζ_primitive.pow_of_coprime 5 (by decide)

/-- The Ising factor with its branch and ribbon data. -/
theorem exists_ising_extension :
    ∃ P : IsingExtension E (Ising.ζ ^ 5) (Ising.ζ ^ 5),
    letI := LocalModules.braidedFusion ℂ P.K P.hK
    letI := (LocalModules.braidedFusion ℂ P.K P.hK).rigid
    fusionFPDim ℂ P.F.s ^ 2 = 2 := by
  obtain ⟨K,m,hK,two,half⟩ := exists_adjoint_local
  let := SimpleClass.fintype ℂ E.C
  exact exists_ising_extension_of_half (X := E) E_positive K hK E_charge prim half two

end CatLib.WZW.SymplecticFour

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:27:30 +08:00
-/
module

public import CatLib.FusionCategory.LocalModuleRibbon
public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.Modular.NondegenerateSMatrix

/-! # Modularity and twists of local modules

The restriction matrix of a twist-preserving linear functor intertwines the
diagonal twists. This applies to the forgetful functor on local modules even
though the tensor product over the condensed algebra is a quotient.

See Kirillov and Ostrik, *On a q-analog of the McKay correspondence and
the ADE classification of sl₂ conformal field theories*, Theorems 4.1 and 4.5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C]

/-- A simple summand `i` of `F(j)` has the twist of `j` whenever
`F.map (θⱼ) = θ_{F(j)}`. The functor need only be linear. -/
theorem FusionCenter.twistScalar_eq_of_restriction
    {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
    (r : RibbonStructure C) (s : RibbonStructure D) (F : D ⥤ C) [F.Linear k]
    (ht : ∀ X, F.map (s.θ.hom.app X) = r.θ.hom.app (F.obj X))
    (i : SimpleClass C) (j : SimpleClass D) (h : restrictionCoeff k F i j ≠ 0) :
    twistScalar k r i = twistScalar k s j := by
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (Nat.pos_of_ne_zero (show Module.finrank k (i.rep ⟶ F.obj j.rep) ≠ 0 from h))
  have nat := r.θ.hom.naturality f
  change f ≫ r.θ.hom.app (F.obj j.rep) = r.θ.hom.app i.rep ≫ f at nat
  erw [← ht, ← twistScalar_smul_id k r, ← twistScalar_smul_id k s,
    F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.comp_id, Category.id_comp] at nat
  exact smul_left_injective k hf nat.symm

namespace LocalModules
variable (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
  (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A)

/-- At a local simple `j` and an ambient simple `i`, the restriction matrix
`Bᵢⱼ = dim Hom(i, U(j))` satisfies `θᵢ Bᵢⱼ = Bᵢⱼ θⱼ`. -/
theorem twist_restriction (i : SimpleClass C) (j : SimpleClass (LocalModules A)) :
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    let b : k := restrictionCoeff k (forget A) i j
    twistScalar k r i * b = b * twistScalar k (ribbon k A h r ht) j := by
  let := h.1.1
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  dsimp only
  by_cases z : restrictionCoeff k (forget A) i j = 0
  · simp [z]
  rw [twistScalar_eq_of_restriction k r (ribbon k A h r ht) (forget A) (fun _ => rfl) i j z,
    mul_comm]

/-- With `B` the matrix of multiplicities in the forgetful functor, the
diagonal twist matrices satisfy `T_C * B = B * T_{C_A⁰}`. -/
theorem twist_restriction_matrix [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    [Fintype (SimpleClass (LocalModules A))] [DecidableEq (SimpleClass (LocalModules A))] :
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    let B := Matrix.of fun i j => (restrictionCoeff k (forget A) i j : k)
    Matrix.diagonal (twistScalar k r) * B =
      B * Matrix.diagonal (twistScalar k (ribbon k A h r ht)) := by
  let := h.1.1
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  dsimp only
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  exact twist_restriction k A h r ht i j

/-- If `C` has trivial Müger center and `θ_A = 𝟙 A`, the descended ribbon
on `C_A⁰` has invertible categorical S-matrix. -/
@[instance_reducible] def modular [CharZero k] (nd : IsMugerNondegenerate C) :
    ModularFusionCategory k (LocalModules A) := by
  letI := braidedFusion k A h
  letI := premodular k A h r ht
  exact ModularFusionCategory.ofModular k
    ((ribbon k A h r ht).isModular_of_isMugerNondegenerate k (nondegenerate k A h nd))

end LocalModules
end CatLib

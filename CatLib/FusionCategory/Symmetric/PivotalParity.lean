/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:39:48 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.Pivotal
public import CatLib.TensorCategory.Tannaka.SuperTrace
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.TensorCategory.Pivotal.SimpleDimension

/-! # The parity between two spherical structures

On any fusion category the ratio `q ≫ p⁻¹` of two spherical pivots
squares to the identity. For the pivot determined by a symmetry, the
Koszul modification by this ratio changes the dimension from `dimₚ` to `dim_q`.

See Etingof et al., *Tensor Categories*, Remark 8.10.16 and Corollary 9.9.14.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

namespace PivotalStructure
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  (p q : PivotalStructure C)

omit [IsAlgClosed k] in
theorem ratio_comp (X : C) : (p.ratio q).app X ≫ p.iso.hom.app X = q.iso.hom.app X := by
  change (q.iso.hom.app X ≫ p.iso.inv.app X) ≫ p.iso.hom.app X = _
  simp

/-- For a simple object, the ratio is exactly the ratio of spherical dimensions. -/
theorem ratio_simple (X : C) [Simple X] :
    (p.ratio q).app X = (pivotalDimension k q X / pivotalDimension k p X) • 𝟙 X := by
  obtain ⟨z, hz⟩ := endomorphism_simple_eq_smul_id k ((p.ratio q).app X)
  have nz : pivotalDimension k p X ≠ 0 :=
    fun e => simple_quantumDimension_ne_zero (X := X) k (p.iso.app X) e
  have dim : pivotalDimension k q X = z * pivotalDimension k p X := by
    change quantumDimensionLinear k X (q.iso.hom.app X) = z • quantumDimensionLinear k X (p.iso.hom.app X)
    rw [← p.ratio_comp k q X, ← hz, Linear.smul_comp, Category.id_comp, map_smul]
  rw [← hz, dim, mul_div_cancel_right₀ _ nz]

variable (hp : p.IsSpherical) (hq : q.IsSpherical)
include hp hq

/-- The squared dimension of a simple object is independent of its spherical pivot. -/
theorem dim_sq_eq (X : C) [Simple X] :
    pivotalDimension k p X ^ 2 = pivotalDimension k q X ^ 2 := by
  have bal (r : PivotalStructure C) (h : r.IsSpherical) : Balanced (r.iso.app X) :=
    (h X).trans (congrArg leftQuantumTrace
      (pivotal_dual_component r (Iso.ext (pivotal_unit_component r)) X))
  change quantumDimension k (p.iso.app X).hom ^ 2 = quantumDimension k (q.iso.app X).hom ^ 2
  rw [← squaredNorm_of_balanced k (bal p hp), ← squaredNorm_of_balanced k (bal q hq),
    squaredNormOfIso_independent (X := X) k (p.iso.app X) (q.iso.app X)]

include k in
/-- The monoidal automorphism `q ≫ p⁻¹` is involutive on every object. -/
theorem ratio_square (X : C) :
    (p.ratio q).app X ≫ (p.ratio q).app X = 𝟙 X := by
  refine Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := k) X) ?_
  intro i a
  change a ≫ _ ≫ _ = a ≫ 𝟙 X
  rw [(p.ratio q).naturality_assoc, (p.ratio q).naturality, ← Category.assoc,
    ratio_simple k, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
    ← pow_two, div_pow, dim_sq_eq k p q hp hq, div_self, one_smul, Category.id_comp,
    Category.comp_id]
  exact pow_ne_zero _ fun e => simple_quantumDimension_ne_zero (X := i.rep) k (q.iso.app i.rep) e

/-- The canonical parity relating two spherical pivots. -/
def parity : Parity C where
  app := (p.ratio q).app
  natural := (p.ratio q).naturality
  square := p.ratio_square k q hp hq
  tensor := (p.ratio q).app_tensor

end PivotalStructure
end CatLib

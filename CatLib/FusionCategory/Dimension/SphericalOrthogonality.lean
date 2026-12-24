/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:12:34 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.MultifusionCodegree
public import CatLib.FusionRing.Codegree.Orthogonality
public import CatLib.FusionRing.Codegree.Positive

/-! # Positive codegrees and orthogonality for Grothendieck rings

The algebraic part of Etingof, Nikshych and Ostrik, §3. Both the
matrix formula and positivity work even for multifusion categories.
Sphericality enters only in the global dimension estimate.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GrothendieckRing FusionCenter
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace InducedUnit
variable {C : Type*} [Category* C] [MultifusionCategory ℂ C] [Fintype (SimpleClass C)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ)
include irr

theorem representationCodegree_positive : 0 < representationCodegree ρ := by
  have := Codegree.finite_of_simple (multifusionBasis ℂ C) ρ
    (by simpa only [multifusionBasis_apply,IsIrreducibleFusionRepresentation] using irr)
  have t := Codegree.formal_positive (multifusionBasis ℂ C) ρ
    (by simpa only [multifusionBasis_apply,IsIrreducibleFusionRepresentation] using irr)
  simpa only [Codegree.formal,multifusionBasis_apply,multifusionBasis_dual,
    representationCodegree] using t

theorem representation_orthogonality (v w : V) (f g : Module.Dual ℂ V) :
    ∑ i : SimpleClass C, f (ρ (of i.rep) v) * g (ρ (of (fusionDualClass ℂ i).rep) w) =
      representationCodegree ρ * g v * f w := by
  have t := Codegree.matrix_orthogonality (multifusionBasis ℂ C) ρ
    (by simpa only [multifusionBasis_apply,IsIrreducibleFusionRepresentation] using irr) v w f g
  simpa only [Codegree.formalOver,multifusionBasis_apply,multifusionBasis_dual,
    representationCodegree] using t

end InducedUnit

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem sphericalGlobalDimension_positive (p : PivotalStructure C) (hs : p.IsSpherical) :
    0 < ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 := by
  apply lt_of_le_of_ne _ (sphericalGlobalDimension_ne_zero p hs).symm
  apply Finset.sum_nonneg
  intro i _
  rw [← Complex.conj_eq_iff_re.mp (sphericalDimension_real p hs i.rep),← Complex.ofReal_pow]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

theorem complex_div_positive {a b : ℂ} (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
  have e {x : ℂ} (h : 0 < x) : (x.re : ℂ) = x := Complex.ext rfl (Complex.pos_iff.mp h).2
  rw [← e ha,← e hb,← Complex.ofReal_div]
  exact Complex.zero_lt_real.mpr (div_pos (Complex.pos_iff.mp ha).1 (Complex.pos_iff.mp hb).1)

end CatLib

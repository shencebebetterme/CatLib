/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:40:03 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Duality
public import CatLib.Models.GradedHilbert.Recoupling
public import CatLib.Models.GradedHilbert.RecouplingRibbon
public import CatLib.Models.GradedHilbert.UnitaryFusion
public import CatLib.TensorCategory.Unitary.StandardDuality

/-! # Standard duality solutions for self-dual Hilbert lines

The unit-channel projection on the square of a based line has adjoint the
unit-channel inclusion. The vacuum coefficient of the associator determines
the length of the cup needed by the snake identities.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionChannels

namespace CatLib.GradedHilbert
variable {I : Type} [DecidableEq I]

/-- The orthonormal homogeneous line with basis vector one in degree `a`. -/
abbrev line (a : I) : GradedHilbert I where
  obj := GradedVec.line ℂ a
  index b := PLift (a = b)
  finiteIndex _ := inferInstance
  basis b := Pi.basisFun ℂ (PLift (a = b))

theorem line_basis (a : I) (u : (line a).index a) :
    (line a).basis a u = lineOne a := by
  funext t
  change (Pi.basisFun ℂ (PLift (a = a)) u) t = 1
  rw [Pi.basisFun_apply, Subsingleton.elim t u, Pi.single_eq_same]

variable [Fintype I] (N : FusionChannels I)

/-- The vacuum projection has the unscaled vacuum inclusion as its adjoint. -/
theorem dagger_lineCap (a : I) :
    dagger (InducedCategory.homMk (N.lineCap a) : tensor N (line a) (line a) ⟶ tensorUnit N) =
      InducedCategory.homMk (N.lineCup a 1) := by
  classical
  apply block_ext
  intro c
  ext ⟨⟨⟨b,d⟩,h⟩,i,j⟩ u
  obtain rfl : N.unit = c := u.down
  obtain rfl : a = b := i.down
  obtain rfl : a = d := j.down
  rw [block_dagger, Matrix.conjTranspose_apply, block_apply, block_apply, tensor_basis,
    line_basis, line_basis, show (tensorUnit N).basis N.unit u = N.unitGenerator from line_basis N.unit u]
  change star (((tensorUnit N).basis N.unit).repr (component (N.lineCap a) N.unit _) u) =
    ((tensor N (line a) (line a)).basis N.unit).repr (component (N.lineCup a 1) N.unit N.unitGenerator) _
  rw [N.lineCap_generator a h, N.lineCup_generator, one_smul, tensor_repr_pure, coord_same, coord_same]
  have hu : (tensorUnit N).basis N.unit u = N.unitGenerator := line_basis N.unit u
  rw [← line_basis a i, ← hu]
  simp [Subsingleton.elim i j]

/-- Inclusion followed by projection has scalar one precisely on an allowed vacuum channel. -/
theorem lineCup_comp_lineCap (a : I) (ha : N.allows a a N.unit) (s : ℂ) :
    N.lineCup a s ≫ N.lineCap a = s • 𝟙 _ := by
  apply from_line_ext
  change component (N.lineCup a s ≫ N.lineCap a) N.unit N.unitGenerator = s • N.unitGenerator
  rw [component_comp, N.lineCup_generator, map_smul, N.lineCap_generator a ha]

/-- The vacuum coefficient acts by ordinary scalar multiplication on the inclusion. -/
theorem lineCup_smul (a : I) (s : ℂ) : N.lineCup a s = s • N.lineCup a 1 := by
  apply from_line_ext
  change component (N.lineCup a s) _ N.unitGenerator = s • component (N.lineCup a 1) _ N.unitGenerator
  simp

/-- In the based Hilbert category the square of the norm of the raw cap is one. -/
theorem dagger_lineCap_comp (a : I) (ha : N.allows a a N.unit) :
    let cap : tensor N (line a) (line a) ⟶ tensorUnit N := InducedCategory.homMk (N.lineCap a)
    dagger cap ≫ cap = 𝟙 _ := by
  dsimp only
  rw [dagger_lineCap]
  apply GradedHilbert.forget.map_injective
  change N.lineCup a 1 ≫ N.lineCap a = 𝟙 (N.tensorUnit ℂ)
  simpa only [one_smul] using lineCup_comp_lineCap N a ha 1

/-- The squared norm of the cup is the squared modulus of its coefficient. -/
theorem lineCup_comp_dagger (a : I) (ha : N.allows a a N.unit) (s : ℂ) :
    let cup : tensorUnit N ⟶ tensor N (line a) (line a) := InducedCategory.homMk (N.lineCup a s)
    cup ≫ dagger cup = (s * star s) • 𝟙 _ := by
  let cap : tensor N (line a) (line a) ⟶ tensorUnit N := InducedCategory.homMk (N.lineCap a)
  have cup : (InducedCategory.homMk (N.lineCup a s) : tensorUnit N ⟶ tensor N (line a) (line a)) =
      s • dagger cap := by
    rw [show dagger cap = _ from dagger_lineCap N a]
    exact congrArg InducedCategory.homMk (lineCup_smul N a s)
  dsimp only
  rw [cup, dagger_smul, dagger_dagger, Linear.comp_smul, Linear.smul_comp]
  rw [show dagger cap ≫ cap = _ from dagger_lineCap_comp N a ha, smul_smul, mul_comm]

/-- A real cup coefficient contributes its ordinary square to the Hilbert closure. -/
theorem lineCup_comp_dagger_real (a : I) (ha : N.allows a a N.unit) (d : ℝ) :
    let cup : tensorUnit N ⟶ tensor N (line a) (line a) := InducedCategory.homMk (N.lineCup a (d : ℂ))
    cup ≫ dagger cup = ((d ^ 2 : ℝ) : ℂ) • 𝟙 _ := by
  have scale : (d : ℂ) * star (d : ℂ) = ((d ^ 2 : ℝ) : ℂ) := by
    rw [show star (d : ℂ) = _ from Complex.conj_ofReal d, Complex.ofReal_pow, sq]
  exact (lineCup_comp_dagger N a ha (d : ℂ)).trans (congrArg (fun z : ℂ => z • 𝟙 (tensorUnit N)) scale)

namespace Recoupled

variable {N} (A : N.Recoupling ℂ)

/-- The algebraic self-pairing lifted to the canonically based Hilbert line. -/
@[instance_reducible] def linePairing (a : I) (ha : N.allows a a N.unit)
    (hF : A.F a a a a N.unit N.unit ≠ 0) :
    ExactPairing (C := Recoupled A) (line a) (line a) :=
  pairing A (A.linePairing a ha hF)

section Closures

local instance : DaggerCategory (Recoupled A) := GradedHilbert.instDaggerCategory I
local instance : Preadditive (Recoupled A) := inferInstanceAs (Preadditive (GradedHilbert I))
local instance : Linear ℂ (Recoupled A) := inferInstanceAs (Linear ℂ (GradedHilbert I))

/-- The raw cap closure of the identity is one. -/
theorem capClosure_linePairing (a : I) (ha : N.allows a a N.unit)
    (hF : A.F a a a a N.unit N.unit ≠ 0) :
    DualitySolution.capClosure (linePairing A a ha hF) (𝟙 _) = 𝟙 _ := by
  simp only [DualitySolution.capClosure, whiskerLeft_id, Category.id_comp]
  exact dagger_lineCap_comp N a ha

/-- The raw cup closure is the square of the real reciprocal vacuum coefficient. -/
theorem cupClosure_linePairing (a : I) (ha : N.allows a a N.unit)
    (hF : A.F a a a a N.unit N.unit ≠ 0) (d : ℝ)
    (hInv : (A.F a a a a N.unit N.unit)⁻¹ = (d : ℂ)) :
    DualitySolution.cupClosure (linePairing A a ha hF) (𝟙 _) =
      ((d ^ 2 : ℝ) : ℂ) • 𝟙 (𝟙_ (Recoupled A)) := by
  simp only [DualitySolution.cupClosure, id_whiskerRight, Category.id_comp]
  let cup : ℂ → (tensorUnit N ⟶ tensor N (line a) (line a)) := fun z => InducedCategory.homMk (N.lineCup a z)
  change cup (A.F a a a a N.unit N.unit)⁻¹ ≫ GradedHilbert.dagger (cup (A.F a a a a N.unit N.unit)⁻¹) = _
  rw [hInv]
  exact lineCup_comp_dagger_real N a ha d

end Closures

variable [RigidCategory A.Space]
variable (realF : ∀ a b c d x y, star (A.F a b c d x y) = A.F a b c d x y)

/-- The positive standard self-pairing of the Hilbert line of dimension `d`.
Its raw cup has squared length `d ^ 2` and its raw cap has squared length one. -/
@[instance_reducible] def normalizedLinePairing (a : I) (ha : N.allows a a N.unit)
    (d : ℝ) (hd : 0 < d) (hdF : (d : ℂ) * A.F a a a a N.unit N.unit = 1) :
    ExactPairing (C := Recoupled A) (line a) (line a) := by
  letI : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
  exact DualitySolution.normalized (linePairing A a ha (right_ne_zero_of_mul_eq_one hdF))
    (d ^ 2) d (sq_pos_of_pos hd) hd

private theorem sqrt_div_sq (d : ℝ) (hd : 0 < d) : Real.sqrt (d / d ^ 2) = (Real.sqrt d)⁻¹ := by
  rw [show d / d ^ 2 = d⁻¹ by field_simp [hd.ne'], Real.sqrt_inv]

/-- Normalization multiplies the raw cup by the reciprocal square root of the dimension,
and the raw cap by the square root of the dimension. -/
theorem normalizedLinePairing_maps (a : I) (ha : N.allows a a N.unit)
    (d : ℝ) (hd : 0 < d) (hdF : (d : ℂ) * A.F a a a a N.unit N.unit = 1) :
    letI : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
    let p := linePairing A a ha (right_ne_zero_of_mul_eq_one hdF)
    let q := normalizedLinePairing A realF a ha d hd hdF
    q.coevaluation' = (Real.sqrt d : ℂ)⁻¹ • p.coevaluation' ∧
      q.evaluation' = (Real.sqrt d : ℂ) • p.evaluation' := by
  let : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
  let p := linePairing A a ha (right_ne_zero_of_mul_eq_one hdF)
  change (Real.sqrt (d / d ^ 2) : ℂ) • p.coevaluation' = _ ∧
    (Real.sqrt (d / d ^ 2) : ℂ)⁻¹ • p.evaluation' = _
  simp only [sqrt_div_sq d hd, Complex.ofReal_inv, inv_inv, and_self]

/-- The normalized line pairing is standard, and both identity closures are the
given positive dimension. -/
theorem normalizedLinePairing_standard (a : I) (ha : N.allows a a N.unit) (d : ℝ) (hd : 0 < d)
    (hdF : (d : ℂ) * A.F a a a a N.unit N.unit = 1) :
    letI : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
    let L : Recoupled A := line a
    let q := normalizedLinePairing A realF a ha d hd hdF
    DualitySolution.IsStandard q ∧
      DualitySolution.cupClosure q (𝟙 L) = (d : ℂ) • 𝟙 (𝟙_ (Recoupled A)) ∧
      DualitySolution.capClosure q (𝟙 L) = (d : ℂ) • 𝟙 (𝟙_ (Recoupled A)) := by
  let : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
  let L : Recoupled A := line a
  have hF : A.F a a a a N.unit N.unit ≠ 0 := right_ne_zero_of_mul_eq_one hdF
  let : Simple L := (simple_obj_iff (forget A) L).mp (GradedVec.simple_line ℂ a)
  apply DualitySolution.standard_rescale_of_closures (linePairing A a ha hF) (d^2) 1 d
    (sq_pos_of_pos hd) hd (mul_one _)
  · exact cupClosure_linePairing A a ha hF d (eq_inv_of_mul_eq_one_left hdF).symm
  · simpa only [Complex.ofReal_one, one_smul] using capClosure_linePairing A a ha hF

/-- Both closures compute the chosen ribbon trace on every endomorphism of the line
when its ribbon dimension is the positive inverse vacuum entry. -/
theorem normalizedLinePairing_trace [BraidedCategory A.Space] (r : RibbonStructure A.Space)
    (a : I) (ha : N.allows a a N.unit) (d : ℝ) (hd : 0 < d)
    (hdF : (d : ℂ) * A.F a a a a N.unit N.unit = 1)
    (ht : (r.trace (𝟙 (show A.Space from GradedVec.line ℂ a))).asHom = (d : ℂ) • 𝟙 (𝟙_ A.Space)) :
    letI U : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
    letI : RigidCategory (Recoupled A) := U.rigid
    let L : Recoupled A := line a
    let q := normalizedLinePairing A realF a ha d hd hdF
    ∀ f : L ⟶ L, DualitySolution.cupClosure q f = ((ribbon A r).trace f).asHom ∧
      DualitySolution.capClosure q f = ((ribbon A r).trace f).asHom := by
  let U : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
  let : RigidCategory (Recoupled A) := U.rigid
  let L : Recoupled A := line a
  let : Simple L := (simple_obj_iff (forget A) L).mp (GradedVec.simple_line ℂ a)
  obtain ⟨hs, cup, _⟩ := normalizedLinePairing_standard A realF a ha d hd hdF
  apply DualitySolution.closures_eq_ribbonTrace _ (ribbon A r) hs (cup.trans ?_)
  apply (forget A).map_injective
  rw [forget_trace]
  change (d : ℂ) • 𝟙 (𝟙_ A.Space) = (r.trace (𝟙 (show A.Space from GradedVec.line ℂ a))).asHom
  exact ht.symm

/-- A positive inverse vacuum entry determines a standard duality solution on the
Hilbert line. Both dagger closures of its identity compute that same dimension. -/
theorem exists_standard_line (a : I) (ha : N.allows a a N.unit) (d : ℝ) (hd : 0 < d)
    (hdF : (d : ℂ) * A.F a a a a N.unit N.unit = 1) :
    letI : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
    let L : Recoupled A := line a
    ∃ q : ExactPairing L L, DualitySolution.IsStandard q ∧
      DualitySolution.cupClosure q (𝟙 L) = (d : ℂ) • 𝟙 (𝟙_ (Recoupled A)) ∧
      DualitySolution.capClosure q (𝟙 L) = (d : ℂ) • 𝟙 (𝟙_ (Recoupled A)) :=
  ⟨_, normalizedLinePairing_standard A realF a ha d hd hdF⟩

/-- The normalized solution computes the chosen ribbon trace on every endomorphism
of the line whenever the ribbon dimension is the positive inverse vacuum entry. -/
theorem exists_standard_ribbon_line [BraidedCategory A.Space] (r : RibbonStructure A.Space)
    (a : I) (ha : N.allows a a N.unit) (d : ℝ) (hd : 0 < d)
    (hdF : (d : ℂ) * A.F a a a a N.unit N.unit = 1)
    (ht : (r.trace (𝟙 (show A.Space from GradedVec.line ℂ a))).asHom = (d : ℂ) • 𝟙 (𝟙_ A.Space)) :
    letI U : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
    letI : RigidCategory (Recoupled A) := U.rigid
    let L : Recoupled A := line a
    ∃ q : ExactPairing L L, DualitySolution.IsStandard q ∧ ∀ f : L ⟶ L,
      DualitySolution.cupClosure q f = ((ribbon A r).trace f).asHom ∧
      DualitySolution.capClosure q f = ((ribbon A r).trace f).asHom :=
  ⟨_, (normalizedLinePairing_standard A realF a ha d hd hdF).1,
    normalizedLinePairing_trace A realF r a ha d hd hdF ht⟩

end Recoupled
end CatLib.GradedHilbert

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:38:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Grading
public import CatLib.FusionCategory.Center.IntrinsicDimensionSquare
public import CatLib.FusionCategory.Dimension.BlockNonvanishing
public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.FusionCategory.Grading.NeutralDescentDimension

/-! # Off-diagonal squared norms and the module-category reduction

Theorem 1.2 of Burciu and Palcoux, Hexagon 2612.01644v2. A presentation of a module
category in a linking multifusion category provides the two simple units
at which to evaluate the traces. The construction of the graded corner
of §9.3, including the dimension identities (9.4), is an explicit input.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter BlockMorita
open scoped MonoidalLeftAction Classical
attribute [local instance] blockFusion FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C M A : Type*} [Category* C] [Category* M] [Category* A]
  [FusionCategory ℂ C] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
  [MultifusionCategory ℂ A] {U V : A} [Simple U] [Simple V]
  {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}

/-- Identify the acting category with the `(1,1)` block and the module
with the `(1,2)` block. The action corresponds on objects to block multiplication. -/
structure ModuleLink (C M : Type*) [Category* C] [Category* M] [FusionCategory ℂ C]
    [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A)) where
  distinct : IsEmpty (U ≅ V)
  base : C ≌ Block u u
  [baseLinear : base.functor.Linear ℂ]
  [baseMonoidal : base.functor.Monoidal]
  objects : M ≌ Block u v
  [objectsAdditive : objects.functor.Additive]
  [objectsLinear : objects.functor.Linear ℂ]
  action (X : C) (J : M) :
    objects.functor.obj (X ⊙ₗ J) ≅ blockTensor u v (base.functor.obj X) (objects.functor.obj J)

attribute [instance] ModuleLink.objectsAdditive ModuleLink.objectsLinear

namespace ModuleLink
variable (L : ModuleLink C M u v)

/-- The object of the linking category representing `J`, with supports `u,v`. -/
abbrev image (J : M) : A := (L.objects.functor.obj J).obj

omit [Simple V] in
theorem image_block (J : M) : block u v (L.image J) := (L.objects.functor.obj J).property

omit [Simple V] in
/-- The fully faithful linear inclusion takes simples to ambient simples. -/
theorem image_simple [FiniteAbelianCategory ℂ M] (J : M) [Simple J] : Simple (L.image J) := by
  let F := L.objects.functor ⋙ (block u v).ι
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  let e := LinearEquiv.ofBijective (F.mapLinearMap ℂ (X := J) (Y := J)) (ff.map_bijective J J)
  exact (IsMultifusionCategory.semisimple (k := ℂ) (L.image J)).simple_of_end_finrank_one ℂ
    (e.finrank_eq.symm.trans (finrank_endomorphism_simple_eq_one ℂ J))

/-- The two opposite cup–cap composites are evaluated at different
unit summands. Their product is the module squared norm `|J|²`. -/
def squaredNorm (J : M) : ℂ :=
  blockNormOfIso ℂ u v
    (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) (L.image J)).some

/-- The computed norm agrees with either choice of double-dual comparison. -/
theorem squaredNorm_eq [FiniteAbelianCategory ℂ M] (J : M) [Simple J]
    (a : L.image J ≅ (doubleDual A).obj (L.image J)) :
    L.squaredNorm J = blockNormOfIso ℂ u v a := by
  let := L.image_simple J
  exact blockNormOfIso_independent ℂ u v _ _

private theorem norm_formula {X : A} (a : X ≅ (doubleDual A).obj X) :
    blockNormOfIso ℂ u v a = unitComponent ℂ u (leftQuantumTrace a.hom) *
      unitComponent ℂ v (leftQuantumTrace (rightAdjointMate a.inv)) := by
  have h := dualQuantumTrace_eq_closure a (𝟙 X)
  simp only [rightAdjointMate_id, whiskerLeft_id, Category.id_comp] at h
  exact congrArg (unitComponent ℂ u (leftQuantumTrace a.hom) * ·)
    (congrArg (unitComponent ℂ v) (End.ext h.symm))

/-- The explicit trace formula `t_J(a) * t_{J*}((a⁻¹)*)`, evaluated on
the two simple units of the linking category. -/
theorem squaredNorm_traces [FiniteAbelianCategory ℂ M] (J : M) [Simple J]
    (a : L.image J ≅ (doubleDual A).obj (L.image J)) :
    L.squaredNorm J = unitComponent ℂ u (leftQuantumTrace a.hom) *
      unitComponent ℂ v (leftQuantumTrace (rightAdjointMate a.inv)) :=
  (L.squaredNorm_eq J a).trans (norm_formula a)

private theorem trace_transport {X Y : A} (e : X ≅ Y) (a : Y ⟶ (doubleDual A).obj Y) :
    leftQuantumTrace (e.hom ≫ a ≫ (doubleDual A).map e.inv) = leftQuantumTrace a := by
  rw [leftQuantumTrace_cyclic, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    (doubleDual A).map_id, Category.comp_id]

/-- Passing to the dual exchanges the two endpoint traces, giving the
identity `|J*|² = |J|²` used in the odd coefficient of (9.4). -/
theorem squaredNorm_dual [FiniteAbelianCategory ℂ M] (J : M) [Simple J]
    (a : L.image J ≅ (doubleDual A).obj (L.image J)) :
    blockNormOfIso ℂ v u (dualIso a).symm = L.squaredNorm J := by
  rw [norm_formula, L.squaredNorm_traces J a, mul_comm]
  have eq : leftQuantumTrace ((doubleDual A).map a.hom) = leftQuantumTrace a.hom := by
    simpa using (leftQuantumTrace_cyclic a.hom (𝟙 _)).symm
  exact congrArg (· * unitComponent ℂ v (leftQuantumTrace (rightAdjointMate a.inv)))
    (congrArg (unitComponent ℂ u) eq)

/-- Each module squared norm is a positive real algebraic integer. -/
theorem squaredNorm_positive_integral [FiniteAbelianCategory ℂ M] (J : M) [Simple J] :
    (∃ r : ℝ, 0 < r ∧ L.squaredNorm J = (r : ℂ)) ∧ IsIntegral ℤ (L.squaredNorm J) := by
  let := L.image_simple J
  let i := SimpleClass.of (L.image J)
  let e : i.rep ≅ L.image J := SimpleClass.repOfIso _
  let a := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) (L.image J)).some
  let b := e ≪≫ a ≪≫ (doubleDual A).mapIso e.symm
  have hb : block u v i.rep := block_of_retract u v (Retract.ofIso e) (L.image_block J)
  have eq : L.squaredNorm J = blockNorm ℂ u v i := by
    rw [L.squaredNorm_traces J a, blockNorm, blockNormOfIso_independent ℂ u v _ b, norm_formula]
    have ha : leftQuantumTrace b.hom = leftQuantumTrace a.hom := trace_transport e a.hom
    have hd : leftQuantumTrace (rightAdjointMate b.inv) = leftQuantumTrace (rightAdjointMate a.inv) := by
      simp only [b, Iso.trans_inv, comp_rightAdjointMate, Category.assoc]
      exact trace_transport (dualIso e).symm (rightAdjointMate a.inv)
    rw [ha, hd]
  rw [eq]
  exact ⟨blockNorm_positive u v hb, (blockNorm_totallyPositive ℂ u v hb).2⟩

theorem squaredNorm_ne_zero [FiniteAbelianCategory ℂ M] (J : M) [Simple J] :
    L.squaredNorm J ≠ 0 := by
  let := L.image_simple J
  exact blockPairingNorm_ne_zero ℂ u v _ _ (L.image_block J)

/-- The intrinsic assertion of Theorem 1.2 for a specified linking presentation. -/
def Divides : Prop :=
  ∀ (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (J : M) [Simple J],
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / L.squaredNorm J)

end ModuleLink

section Corner
variable {B : Type*} [Category* B] [FusionCategory ℂ B] [Fintype (SimpleClass B)]
  (γ : FusionGrading ℂ B ℤˣ)

/-- The presence of an odd simple already implies faithfulness of a parity grading. -/
theorem faithful_of_odd (Y : B) [Simple Y] (odd : γ.degree (SimpleClass.of Y) = -1) :
    γ.IsFaithful := by
  intro g
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact ⟨fusionUnitClass ℂ, γ.degree_unit⟩
  · exact ⟨SimpleClass.of Y, odd⟩

/-- The two dimension formulas for the neutral component suffice to
transfer pseudo-unitarity from the base to the entire graded corner. -/
theorem pseudoUnitary_of_corner (hf : γ.IsFaithful) (pu : IsPseudoUnitary C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass (γ.Component 1), i.rep ≅ (doubleDual _).obj i.rep)
    (dim : categoricalDimOfIso ℂ t = categoricalDimOfIso ℂ s ^ 2)
    (fp : fusionGlobalFPDim (C := γ.Component 1) ℂ = fusionGlobalFPDim (C := C) ℂ ^ 2) :
    IsPseudoUnitary B := by
  obtain ⟨a,ha⟩ := pu
  refine ⟨simpleDoubleDualIso ℂ, ?_⟩
  rw [γ.categoricalDim_complex hf _ t, dim, categoricalDimOfIso_independent ℂ s a, ha,
    γ.faithful_iff_fpDim.mp hf, ← γ.globalFPDim_neutral_eq, fp, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow]

end Corner

namespace ModuleLink
variable (L : ModuleLink C M u v)

/-- The graded corner of §9.3. A single parity-graded
fusion category must realize all the simple module objects by odd simples.
The two equalities on odd objects are precisely (9.4). -/
def HasGradedCorner (d : M → ℝ) : Prop :=
  ∃ (B : Type 1) (_ : Category.{0} B) (_ : FusionCategory ℂ B)
    (_ : Fintype (SimpleClass B)) (γ : FusionGrading ℂ B ℤˣ)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass (γ.Component 1), i.rep ≅ (doubleDual _).obj i.rep),
    categoricalDimOfIso ℂ t = categoricalDimOfIso ℂ s ^ 2 ∧
    fusionGlobalFPDim (C := γ.Component 1) ℂ = fusionGlobalFPDim (C := C) ℂ ^ 2 ∧
    ∀ (J : M) [Simple J], ∃ (Y : B) (_ : Simple Y) (b : Y ≅ (doubleDual B).obj Y),
      γ.degree (SimpleClass.of Y) = -1 ∧ squaredNormOfIso ℂ b = L.squaredNorm J ^ 2 ∧
        fusionFPDim ℂ Y = d J ^ 2

section Product
open DeligneTensorProduct
attribute [local instance] fusionProductCategory
universe w

/-- For a neutral component equivalent to `C ⊠ D`, with `D` Morita dual
to `C`, both dimension identities follow from Morita invariance and
Deligne multiplicativity. It remains to construct the odd simples of (9.4). -/
theorem hasGradedCorner_of_product
    {C D B : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} B]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ B]
    [MonoidalLeftAction C M] [Fintype (SimpleClass B)]
    (L : ModuleLink C M u v) (d : M → ℝ)
    (γ : FusionGrading ℂ B ℤˣ) (morita : AreCategoricallyMoritaEquivalent.{w,0} ℂ C D)
    (e : γ.Component 1 ≌ FusionProduct ℂ C D) [e.functor.Monoidal] [e.functor.Linear ℂ]
    (odd : ∀ (J : M) [Simple J], ∃ (Y : B) (_ : Simple Y) (b : Y ≅ (doubleDual B).obj Y),
      γ.degree (SimpleClass.of Y) = -1 ∧ squaredNormOfIso ℂ b = L.squaredNorm J ^ 2 ∧
        fusionFPDim ℂ Y = d J ^ 2) : L.HasGradedCorner d := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  let := SimpleClass.fintype ℂ (FusionProduct ℂ C D)
  let := SimpleClass.fintype ℂ (γ.Component 1)
  let s := simpleDoubleDualIso (C := C) ℂ
  let r := simpleDoubleDualIso (C := D) ℂ
  let t := simpleDoubleDualIso (C := γ.Component 1) ℂ
  let z := simpleDoubleDualIso (C := FusionProduct ℂ C D) ℂ
  refine ⟨B, inferInstance, inferInstance, inferInstance, γ, s, t, ?_, ?_, odd⟩
  · rw [categoricalDimOfIso_equivalence ℂ t z e, categoricalDim_deligne ℂ s r z,
      ← morita.categoricalDim s r, pow_two]
  · let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
    rw [fusionGlobalFPDim_equivalence ℂ e, fusionProduct_globalFPDim, ← morita.globalFPDim, pow_two]

end Product

variable (h : ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E], Divisibility E)
include h

/-- The odd object of (9.4) makes the graded divisibility quotient the
square of the desired quotient `D² / |J|²`. -/
theorem divides_of_corner {d : M → ℝ} (corner : L.HasGradedCorner d) : L.Divides := by
  obtain ⟨B, c, f, a, γ, s, t, dim, -, odd⟩ := corner
  intro r J _
  obtain ⟨Y, y, b, deg, norm, -⟩ := odd J
  have hi := graded_divisibility h γ (faithful_of_odd γ Y deg) t Y b
  rw [dim, norm, ← div_pow] at hi
  rw [categoricalDimOfIso_independent ℂ r s]
  exact IsIntegral.of_pow (by decide : 0 < 2) hi

/-- The FP identity in (9.4) similarly gives the strong Frobenius quotient
for the dimension function realized by the corner. -/
theorem fpDim_of_corner {d : M → ℝ} (corner : L.HasGradedCorner d) (pu : IsPseudoUnitary C)
    (J : M) [Simple J] : IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / d J) := by
  obtain ⟨B, c, f, a, γ, s, t, dim, fp, odd⟩ := corner
  obtain ⟨Y, y, b, deg, -, eq⟩ := odd J
  have hf := faithful_of_odd γ Y deg
  have hi := graded_divisibility_fpDim h γ hf Y (pseudoUnitary_of_corner γ hf pu s t dim fp)
  rw [fp, eq, ← div_pow] at hi
  exact IsIntegral.of_pow (by decide : 0 < 2) hi

variable [Fintype (SimpleClass M)]

/-- Conditional Theorem 1.2. Use a normalized module dimension vector, whose
existence and uniqueness follow from `existsUnique_moduleFPDimension`.
`ModuleLink.gradedCorner` in `ParityCorner` supplies the realization of
that vector and the two traces in (9.4). -/
theorem module_divisibility [FiniteAbelianCategory ℂ M] [LinearModuleCategory C M ℂ]
    [Nonempty (SimpleClass M)]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ J : M, IsFiniteSemisimple J)
    (construct : ∀ d : M → ℝ, IsModuleFPDimension (C := C) ℂ d →
      (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ → L.HasGradedCorner d) :
    L.Divides ∧ (IsPseudoUnitary C → ∀ d : M → ℝ, IsModuleFPDimension (C := C) ℂ d →
      (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ →
      ∀ (J : M) [Simple J], IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / d J)) := by
  obtain ⟨d, ⟨hd, norm⟩, unique⟩ := existsUnique_moduleFPDimension ℂ irr ss
  have corner := construct d hd norm
  refine ⟨L.divides_of_corner h corner, ?_⟩
  intro pu w hw eq
  rw [unique w ⟨hw, eq⟩]
  exact L.fpDim_of_corner h corner pu

end ModuleLink

end CatLib.Frobenius

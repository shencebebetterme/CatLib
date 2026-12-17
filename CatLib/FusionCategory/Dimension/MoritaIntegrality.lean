/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:40:43 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Morita
public import CatLib.FusionCategory.Dimension.Lagrange
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.Center.MoritaCriterion

/-! # Integrality under categorical Morita equivalence

Evaluation on a simple module expresses each dual dimension as a ratio
of two dimensions in the source. For integral source categories the
ratio is rational, hence integral by algebraic integrality. In particular
all group-theoretical categories have integral simple dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe v u w

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Rationality suffices for an object to have integer FP dimension. -/
theorem integral_fpDim_of_rat {X : C} (q : ℚ) (eq : fusionFPDim k X = q) :
    ∃ n : ℤ, fusionFPDim k X = n := by
  have int := fusionFPDim_isIntegral k X
  rw [eq] at int
  have qi : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℝ)).mp (by simpa using int)
  obtain ⟨n,en⟩ := IsIntegrallyClosed.isIntegral_iff.mp qi
  exact ⟨n, by rw [eq,← en]; simp⟩

/-- Every object of a pointed category has integral dimension, given by
the number of simple summands counted with multiplicity. -/
theorem integral_of_pointed (h : IsPointedTensorCategory (C := C)) : IsIntegralFusion (C := C) k := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  intro X
  refine ⟨↑(∑ i : SimpleClass C, Module.finrank k (i.rep ⟶ X)),?_⟩
  rw [fusionFPDim_sum_simples]
  simp [fun i : SimpleClass C => fusionFPDim_rep_of_invertible k i (h _ inferInstance)]

end

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [FusionCategory k C]
  {D : Type*} [Category* D] [FusionCategory k D]

/-- A categorical Morita comparison carries integrality to the dual fusion
category. Neither category needs a braiding or a pivotal structure. -/
theorem AreCategoricallyMoritaEquivalent.integral (h : AreCategoricallyMoritaEquivalent.{w,v} k C D)
    (hc : IsIntegralFusion (C := C) k) : IsIntegralFusion (C := D) k := by
  obtain ⟨M,cat,ab,lin,act,lmod,ex,⟨e⟩⟩ := h
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let ss := ex.semisimple k
  let := e.finiteAbelian ex
  obtain ⟨A,⟨T⟩⟩ := ModuleInternalHom.exists_moduleEquivalence (C := C) k ss
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  let E := T.toFunctor.asEquivalence.symm
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have ss' := isFiniteSemisimple_of_equivalence E ss
  let K := e.transport T
  let ne := K.nonempty_simples ss'
  let i := Classical.choice ne
  let := FusionCategory.reverseTensor (k := k) (C := D)
  intro X
  have ev := DualModuleCategory.fpDim_evaluation_of_equivalence k A K.equiv ss'
    (K.indecomposable ss') (mop X) i.rep
  have pos : 0 < fusionFPDim k i.rep.A :=
    (RightModules.carrier_isModuleFPDimension k A.X).simple_pos i
  obtain ⟨a,ha⟩ := hc ((K.equiv.functor.obj (mop X)).unmop.obj.toFunctor.obj i.rep).A
  obtain ⟨b,hb⟩ := hc i.rep.A
  apply integral_fpDim_of_rat k ((a : ℚ)/b)
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,← ha,← hb,ev,mul_div_cancel_right₀ _ pos.ne']
  exact (fusionFPDim_reverse k (mop X)).symm

/-- In characteristic zero the pointed Morita partner witnesses integrality
of a group-theoretical fusion category. -/
theorem IsGroupTheoreticalFusion.integral [CharZero k] (h : IsGroupTheoreticalFusion k C) :
    IsIntegralFusion (C := C) k := by
  obtain ⟨P,pt,z⟩ := h
  obtain ⟨E⟩ := z.nonempty_linearBraidedEquivalence
  exact E.moritaOfCenters.integral (integral_of_pointed k pt)

end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:09:20 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.RegularDualOrbit
public import CatLib.TensorCategory.RelativeSequence.SubquotientDominance
public import CatLib.TensorCategory.Center.FiniteProducts
public import CatLib.TensorCategory.Growth

/-! # Realizing the relative index in the dual of the middle term -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe a b c m n
variable {k : Type v} [Field k] [IsAlgClosed k] {A : Type a} {B : Type b} {C : Type c}
    {M : Type m} {N : Type n}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {T : DeligneTensorProduct.{v,v+1} k C M N}

/-- Etingof–Gelaki, Proposition 2.16. Starting from the original
action with exterior translations, the B-dual and its index object
are outputs. Normality and a kernel condition are unnecessary. -/
theorem ExteriorTranslations.realize_index (tr : ExteriorTranslations i T)
    (ta : TransitiveAction A M) (tb : TransitiveAction B N) (m0 : ∃ x : M, ¬ IsZero x) :
    ∃ (E : Type (max b n v)) (_ : Category.{v} E) (_ : FiniteTensorCategory k E)
      (_ : DualModel k B N E) (Y : E),
      globalFPDim k B / (globalFPDim k A * globalFPDim k C) = fpDim k Y ∧
      ∃ f : 𝟙_ E ⟶ Y, Mono f := by
  let := RingCategory.simpleUnit (C := C) k
  have tc := FiniteFactorization.regular_transitive (D := C) k
  obtain ⟨x,hx⟩ := m0
  have nz : ∃ y : N, ¬ IsZero y := ⟨_,slice_nonzero (T := T) hx⟩
  obtain ⟨Q,_,_,a,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k ta) (ta.indecomposable k) ⟨x,hx⟩
  obtain ⟨E,_,_,b,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k tb) (tb.indecomposable k) nz
  obtain ⟨D,_,_,c,_,_,_,_,_,ev⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k tc) (tc.indecomposable k) ⟨𝟙_ C,Simple.not_isZero _⟩
  obtain ⟨U,_,_,_,_,⟨S⟩⟩ := exists_finiteAbelianDeligne.{v,v+1} k Q C
  obtain ⟨_,_,j,_,_,_,_,ext,_,res⟩ := regular_dual_extension S tb ta ⟨x,hx⟩ a b c ev tr
  have td := c.transitive (ModuleWeight.exact k tc) ev
  have tu := res.transitive ext (ModuleWeight.exact k ta) (ModuleWeight.exact k tb)
  let := c.regular_equivalence ev
  obtain ⟨Y,eq,t⟩ := ext.realized_ratio_mono td tu (𝟙_ C) (Simple.not_isZero _)
  rw [b.dimension tb nz,c.dimension tc ⟨𝟙_ C,Simple.not_isZero _⟩,
    a.dimension ta ⟨x,hx⟩,mul_comm (globalFPDim k C)] at eq
  exact ⟨E,inferInstance,inferInstance,b,Y,eq,t⟩

open GrothendieckRing in
theorem ExteriorTranslations.integral_index (tr : ExteriorTranslations i T)
    (ta : TransitiveAction A M) (dom : IsDominant (action B T)) (m0 : ∃ x : M, ¬ IsZero x) :
    IsIntegral ℤ (globalFPDim k B / (globalFPDim k A * globalFPDim k C)) := by
  obtain ⟨E,_,_,_,Y,h,_⟩ := tr.realize_index ta (tr.extends_action.transitive_of_subquotients dom ta) m0
  let := FiniteAbelianCategory.finite_simples (k := k) (C := E)
  let := Fintype.ofFinite (SimpleClass E)
  rw [h,fpDim_eq_dimensionCharacter]
  exact (compositionPositiveBasis k).fpDim_integral
    (compositionPositiveBasis_isUnital k)
    (compositionPositiveBasis_isTransitive k) _

/-- The relative index has a gap above one. The excess over one is
the FP dimension of the cokernel of the internal unit. -/
theorem ExteriorTranslations.index_gap (tr : ExteriorTranslations i T)
    (ta : TransitiveAction A M) (tb : TransitiveAction B N) (m0 : ∃ x : M, ¬ IsZero x) :
    let r := globalFPDim k B / (globalFPDim k A * globalFPDim k C)
    r = 1 ∨ 2 ≤ r := by
  obtain ⟨E,_,_,_,Y,h,f,mf⟩ := tr.realize_index ta tb m0
  have ex : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have eq := fpDim_shortExact k _ ex
  change fpDim k Y = fpDim k (𝟙_ E) + fpDim k (cokernel f) at eq
  dsimp only
  rw [h,eq,fpDim_unit]
  by_cases z : IsZero (cokernel f)
  · exact Or.inl (by rw [(fpDim_eq_zero_iff k _).mpr z,add_zero])
  · exact Or.inr (by linarith [one_le_fpDim_of_nonzero k z])

/-- With exterior translations, exactness can be recognized by
subquotient dominance and the strict bound on the index. -/
theorem ExteriorTranslations.exact_iff_index_lt_two (tr : ExteriorTranslations i T)
    (ta : TransitiveAction A M) (m0 : ∃ x : M, ¬ IsZero x) :
    IsExact i T ↔ IsDominant (action B T) ∧
      globalFPDim k B / (globalFPDim k A * globalFPDim k C) < 2 := by
  have e := tr.extends_action
  have pos := mul_pos (QuasiTensorStructure.global_dimension_pos (D := A) k)
    (QuasiTensorStructure.global_dimension_pos (D := C) k)
  constructor
  · intro h
    refine ⟨fun Y => ?_,?_⟩
    · obtain ⟨X,p,ep⟩ := h.1 Y
      exact ⟨X,_,𝟙 _,p,inferInstance,ep⟩
    · rw [(e.dimension ta (e.transitive h.1 ta) m0).2.mp h.2,div_self pos.ne']
      norm_num
  · rintro ⟨dom,lt⟩
    have tb := e.transitive_of_subquotients dom ta
    have eq := (tr.index_gap ta tb m0).resolve_right (not_le.mpr lt)
    refine ⟨?_,(e.dimension ta tb m0).2.mpr ((div_eq_one_iff_eq pos.ne').mp eq)⟩
    let := RestrictAction.action i N
    obtain ⟨act,_⟩ := tr
    exact surjective i T (act.linear (𝟙_ C)) ta tb m0

end CatLib.RelativeSequence

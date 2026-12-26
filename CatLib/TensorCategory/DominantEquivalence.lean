/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:53:07 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.RegularImageConsequences
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Dominance and equality of FP dimensions (EGNO 6.3.4)

By EGNO 6.2.4, equality of category dimensions makes the right adjoint
preserve object dimensions. The unit is then an isomorphism by faithfulness.
The triangle identity shows that the right adjoint kills the kernel of the
counit. Positivity detects that this kernel is zero. The same dimension
argument now applies to the counit, with no semisimplicity assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Forget the associativity coherence of an EGNO tensor functor. -/
def IsTensorFunctor.toQuasiTensorStructure (k : Type*) [Field k]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [Linear k C] [Linear k D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [h : IsTensorFunctor k F] :
    QuasiTensorStructure k F where
  faithful := h.toFaithful
  linear := h.toLinear
  exactSeq := h.exactSeq
  tensorIso := NatIso.ofComponents (fun X => Functor.Monoidal.μIso F X.1 X.2)
    (fun f => Functor.LaxMonoidal.μ_natural F f.1 f.2)
  unitIso := Functor.Monoidal.εIso F

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]

namespace FiniteTensorCategory

/-- The projective-cover dimension of an object is the value of the
dimension character on its Grothendieck class. -/
theorem fpDim_eq_dimensionCharacter [Fintype (SimpleClass C)] (X : C) :
    fpDim k X = dimensionCharacter k (of X) :=
  (SimpleProjectiveCovers.choose k C).fpDim_eq_dimensionCharacter k X

theorem fpDim_iso {X Y : C} (e : X ≅ Y) : fpDim k X = fpDim k Y :=
  SimpleProjectiveCovers.fpDim_congr k _ _ e

@[simp] theorem fpDim_unit : fpDim k (𝟙_ C) = 1 := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fpDim_eq_dimensionCharacter, of_unit, map_one]

/-- FP dimension detects the zero object. -/
theorem fpDim_eq_zero_iff (X : C) : fpDim k X = 0 ↔ IsZero X := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fpDim_eq_dimensionCharacter]
  constructor
  · intro h
    by_contra nz
    exact (fpDim_of_pos k X nz).ne' h
  · intro h
    rw [← ofCoordinates_class k X, objectGrothendieckClass_zero k h, map_zero, map_zero]

/-- FP dimension adds along every short exact sequence. -/
theorem fpDim_shortExact (S : ShortComplex C) (h : S.ShortExact) :
    fpDim k S.X₂ = fpDim k S.X₁ + fpDim k S.X₃ := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  simp only [fpDim_eq_dimensionCharacter, of_shortExact S h, map_add]

/-- A subobject of full FP dimension is the whole object. -/
theorem isIso_of_mono_of_fpDim_eq {X Y : C} (f : X ⟶ Y) [Mono f]
    (eq : fpDim k X = fpDim k Y) : IsIso f := by
  have seq : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have h := fpDim_shortExact k _ seq
  change fpDim k Y = fpDim k X + fpDim k (cokernel f) at h
  have hz := (fpDim_eq_zero_iff k (cokernel f)).mp (add_eq_left.mp (h.symm.trans eq.symm))
  have := Preadditive.epi_of_isZero_cokernel f hz
  exact isIso_of_mono_of_epi f

end FiniteTensorCategory

open FiniteTensorCategory

namespace QuasiTensorStructure
variable {F : C ⥤ D} [F.Additive] (q : QuasiTensorStructure k F)
include q

/-- A quasi-tensor functor between finite tensor categories preserves the
dimensions computed using projective covers. -/
theorem finiteFPDim_map (X : C) : fpDim k (F.obj X) = fpDim k X := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass D)
  rw [fpDim_eq_dimensionCharacter, fpDim_eq_dimensionCharacter]
  exact q.fpDim_map k X

set_option maxHeartbeats 600000 in
/-- EGNO 6.3.4, also valid for a quasi-tensor functor. Dominance bounds
the global dimension, with equality precisely for equivalences. -/
theorem surjectiveDimension (dom : IsDominant F) :
    globalFPDim k D ≤ globalFPDim k C ∧
      (globalFPDim k C = globalFPDim k D ↔ F.IsEquivalence) := by
  have pos := global_dimension_pos (D := D) k
  refine ⟨(one_le_div pos).mp (q.one_le_dimensionRatio k dom), ?_⟩
  let := q.faithful
  let := q.linear
  let : PreservesFiniteColimits F :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr
      fun S h => ⟨(q.exactSeq S h).exact, (q.exactSeq S h).epi_g⟩
  let : F.IsLeftAdjoint := FiniteRightAdjoint.isLeftAdjoint k F
  let G := F.rightAdjoint
  let adj : F ⊣ G := Adjunction.ofIsLeftAdjoint F
  constructor
  · intro eq
    have dim (Y : D) : fpDim k (G.obj Y) = fpDim k Y := by
      rw [q.rightAdjointDimension k dom adj, eq, div_self pos.ne', one_mul]
    let (X : C) : IsIso (adj.unit.app X) := by
      apply isIso_of_mono_of_fpDim_eq k
      change fpDim k X = fpDim k (G.obj (F.obj X))
      rw [dim, q.finiteFPDim_map k]
    let := adj.isRightAdjoint
    let := Functor.additive_of_preserves_binary_products G
    let (Y : D) : IsIso (adj.counit.app Y) := by
      let ε := adj.counit.app Y
      have : IsIso (G.map ε) :=
        isIso_of_hom_comp_eq_id (adj.unit.app (G.obj Y)) (adj.right_triangle_components Y)
      have hz : IsZero (G.obj (kernel ε)) := by
        apply IsZero.of_mono_eq_zero (G.map (kernel.ι ε))
        apply (cancel_mono (G.map ε)).mp
        rw [← G.map_comp, kernel.condition, G.map_zero, zero_comp]
      have hk : IsZero (kernel ε) :=
        (fpDim_eq_zero_iff k _).mp ((dim _).symm.trans ((fpDim_eq_zero_iff k _).mpr hz))
      have := Preadditive.mono_of_isZero_kernel ε hk
      apply isIso_of_mono_of_fpDim_eq k ε
      change fpDim k (F.obj (G.obj Y)) = fpDim k Y
      rw [q.finiteFPDim_map k, dim]
    exact adj.toEquivalence.isEquivalence_functor
  · intro h
    have e := fpDim_iso k (asIso (adj.unit.app (𝟙_ C)))
    change fpDim k (𝟙_ C) = fpDim k (G.obj (F.obj (𝟙_ C))) at e
    rw [q.rightAdjointDimension k dom adj, q.finiteFPDim_map k, fpDim_unit, mul_one] at e
    exact (div_eq_one_iff_eq pos.ne').mp e.symm

end QuasiTensorStructure

/-- EGNO 6.3.4 for a surjective tensor functor of finite tensor categories. -/
theorem IsTensorFunctor.surjectiveDimension (F : C ⥤ D) [F.Additive] [F.Monoidal]
    [IsTensorFunctor k F] (dom : IsDominant F) :
    globalFPDim k D ≤ globalFPDim k C ∧
      (globalFPDim k C = globalFPDim k D ↔ F.IsEquivalence) :=
  (IsTensorFunctor.toQuasiTensorStructure k F).surjectiveDimension k dom

end CatLib

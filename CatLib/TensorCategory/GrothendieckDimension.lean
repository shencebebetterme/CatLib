/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:59:40 +08:00
-/
module

public import CatLib.TensorCategory.GrothendieckBasis
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit
public import CatLib.FusionRing.Dimension.FPDimFunctoriality

/-! # Positive simple bases and quasi-tensor functors (EGNO 4.5.4 and 4.5.7)

The unit embeds into `X ⊗ Xᘁ` and is a quotient of `Xᘁ ⊗ X` for simple `X`.
The two inclusions of the unit in the composition factors give transitivity
in both directions. No duality on the opposite side is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C]

namespace GrothendieckRing

section
variable [MultiringCategory k C]

/-- Every object represents a nonnegative vector in the simple basis. -/
theorem coordinates_nonneg (X : C) (i : SimpleClass C) : 0 ≤ coordinates k (of X) i := by
  rw [coordinates_count k (LocallyFinite.finite_length (k := k) X).some]
  exact Int.natCast_nonneg _

include k in
/-- If a linear map is nonzero somewhere, it is nonzero on a simple class. -/
private theorem exists_simple_image (f : GrothendieckRing C →ₗ[ℤ] GrothendieckRing C)
    (l : SimpleClass C) (x : GrothendieckRing C) (h : coordinates k (f x) l ≠ 0) :
    ∃ i : SimpleClass C, coordinates k (f (of i.rep)) l ≠ 0 := by
  by_contra! hz
  let L : GrothendieckRing C →ₗ[ℤ] ℤ :=
    (Finsupp.lapply l).comp ((coordinates k).toLinearMap.comp f)
  have he : L = 0 := by
    apply (compositionBasis k).ext
    intro i
    rw [compositionBasis_apply]
    exact hz i
  exact h (show L x = 0 by rw [he]; rfl)

end

variable [RightRigidCategory C] [RingCategory k C]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- With EGNO left duals the unit of a ring category is simple, so its
basis vector represents the identity of the ring. -/
theorem compositionPositiveBasis_isUnital :
    (compositionPositiveBasis (C := C) k).IsUnital := by
  have := RingCategory.simpleUnit (C := C) k
  refine ⟨SimpleClass.of (𝟙_ C), ?_⟩
  change compositionBasis k _ = _
  rw [compositionBasis_apply, of_iso (SimpleClass.repOfIso (𝟙_ C)), of_unit]

/-- EGNO 4.5.4. For every pair of simples `X, Z`, some simple `Y` has
`Z` as a factor of `X ⊗ Y`, and some simple `Y'` does so for `Y' ⊗ X`. -/
theorem compositionPositiveBasis_isTransitive :
    (compositionPositiveBasis (C := C) k).IsTransitive := by
  have := RingCategory.simpleUnit (C := C) k
  intro i l
  let X := i.rep
  let Z := l.rep
  have cl : coordinates k (of Z) l = 1 := by
    simp [Z, objectGrothendieckClass_simple]
  obtain ⟨hi, hp⟩ := coevaluation_mono_evaluation_epi X (Xᘁ) (id_nonzero _)
  have left : of X * of (Xᘁ) = 1 + of (cokernel (η_ X (Xᘁ))) := by
    have ex : (ShortComplex.mk _ _ (cokernel.condition (η_ X (Xᘁ)))).ShortExact :=
      { exact := ShortComplex.exact_cokernel _ }
    simpa using of_shortExact _ ex
  have right : of (Xᘁ) * of X = of (kernel (ε_ X (Xᘁ))) + 1 := by
    have ex : (ShortComplex.mk _ _ (kernel.condition (ε_ X (Xᘁ)))).ShortExact :=
      { exact := ShortComplex.exact_kernel _ }
    simpa using of_shortExact _ ex
  have coeff (a b : SimpleClass C) : (compositionPositiveBasis k).coeff a b l =
      coordinates k (of a.rep * of b.rep) l := by
    change coordinates k (compositionBasis k _ * compositionBasis k _) l = _
    rw [compositionBasis_apply, compositionBasis_apply]
  simp only [coeff]
  constructor
  · refine exists_simple_image k (LinearMap.mul ℤ _ (of X)) l (of (Xᘁ) * of Z) ?_
    rw [LinearMap.mul_apply', ← mul_assoc, left, add_mul, one_mul, map_add,
      Finsupp.add_apply, cl, ← of_tensor]
    exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (coordinates_nonneg k _ _))
  · refine exists_simple_image k ((LinearMap.mul ℤ _).flip (of X)) l (of Z * of (Xᘁ)) ?_
    change coordinates k (of Z * of (Xᘁ) * of X) l ≠ 0
    rw [mul_assoc, right, mul_add, mul_one, map_add, Finsupp.add_apply, cl, ← of_tensor]
    exact ne_of_gt (add_pos_of_nonneg_of_pos (coordinates_nonneg k _ _) zero_lt_one)

end GrothendieckRing

namespace QuasiTensorStructure
open GrothendieckRing
variable {D : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
    {F : C ⥤ D} [F.Additive] (q : QuasiTensorStructure k F)

/-- Exactness and the tensor and unit isomorphisms give a ring homomorphism
`[X] ↦ [F(X)]`. No coherence assumption on the tensor isomorphisms is used. -/
def grothendieckMap : GrothendieckRing C →+* GrothendieckRing D :=
  GrothendieckRing.lift (fun X => of (F.obj X))
    (fun e => of_iso (F.mapIso e))
    (fun S h => of_shortExact _ (q.exactSeq S h))
    (fun X Y => (of_iso (q.tensorIso.app (X,Y)).symm).trans (of_tensor _ _))
    ((of_iso q.unitIso.symm).trans of_unit)

omit [MonoidalPreadditive C] in
@[simp] theorem grothendieckMap_of (X : C) : q.grothendieckMap k (of X) = of (F.obj X) :=
  lift_of ..

variable [RingCategory k C] [RightRigidCategory C] [MonoidalPreadditive D]
    [RingCategory k D] [RightRigidCategory D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]

include q in
/-- EGNO 4.5.7. Quasi-tensor functors preserve Frobenius–Perron dimension
whenever there are only finitely many simple classes on both sides.
As in 4.5.4, duals on the EGNO left suffice. -/
theorem fpDim_map (X : C) :
    (compositionPositiveBasis k).fpDim (of (F.obj X)) =
      (compositionPositiveBasis k).fpDim (of X) := by
  rw [← q.grothendieckMap_of k X]
  refine PositiveBasis.fpDim_map _ _ (compositionPositiveBasis_isUnital k)
    (compositionPositiveBasis_isTransitive k) (compositionPositiveBasis_isUnital k)
    (compositionPositiveBasis_isTransitive k) _ ?_ _
  intro i j
  change 0 ≤ coordinates k (q.grothendieckMap k (compositionBasis k i)) j
  rw [compositionBasis_apply, grothendieckMap_of]
  exact coordinates_nonneg k _ _

end QuasiTensorStructure
end CatLib

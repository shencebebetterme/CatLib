/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.RankBound

@[expose] public section
open CatLib
/-!
# The Frobenius–Perron dimension of the Drinfeld centre

The Frobenius–Perron dimension of the Drinfeld centre of a fusion category `C` over an
algebraically closed field is the square of that of `C`
(`CatLib.TensorCategory.DrinfeldCenter.FPdimCat_eq_sq`), whenever the centre is a fusion category.

The forgetful functor from the centre is an exact monoidal functor, so it preserves the
Frobenius–Perron dimensions of objects; the dimension of a class `z` of simple objects of the
centre is therefore `∑ₓ [z : x] FPdim x`, with the matrix `CenterInduction.forgetMult` of the
forgetful functor. The induction identity for this matrix,
`CenterInduction.sum_forgetMult_mul_forgetMult'`, and the fusion rule for the dimensions then
give `∑_z FPdim(z)² = (∑ₓ FPdim(x)²)²` (`ModularData.sum_pushforward_sq`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section Center

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [AdmitsFusion k C]

omit [CharZero k] in
/-- The Frobenius–Perron dimension of the Drinfeld centre of a fusion category over an
algebraically closed field is the square of that of the category, whenever the centre is a
fusion category (as it is in characteristic zero). -/
theorem DrinfeldCenter.FPdimCat_eq_sq [AdmitsFusion k (DrinfeldCenter C)] :
    FPdimCat k (DrinfeldCenter C) = FPdimCat k C ^ 2 := by
  classical
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_admits k _
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_admits k _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  -- the forgetful functor preserves the Frobenius–Perron dimension
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := (DrinfeldCenter C))
  have hG : ∀ z : SimpleClass (DrinfeldCenter C),
      FPdim z.rep =
        ∑ x : SimpleClass C, (CenterInduction.forgetMult k z x : ℝ) * FPdim x.rep := by
    intro z
    let _ := AdmitsLocallyFinite.toAbelian k C
    obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian k (DrinfeldCenter.forget C)
    rw [← FrobeniusPerron.FPdim_map_obj k k (DrinfeldCenter.forget C) z.rep,
      FrobeniusPerron.FPdim_eq_sum_finrank_mul k]
    rfl
  rw [FPdimCat, FPdimCat, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [hG]
  exact ModularData.sum_pushforward_sq (FrobeniusPerron.FPdim_out_mul_out k (C := C))
    (FrobeniusPerron.FPdim_dual_out k) (CenterInduction.sum_forgetMult_mul_forgetMult' k (C := C))

end Center

end CatLib.TensorCategory

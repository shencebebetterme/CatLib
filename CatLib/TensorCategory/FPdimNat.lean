/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.FSymbol.GrothendieckRing
public import CatLib.TensorCategory.FPdimValues

@[expose] public section
open CatLib
/-! # Integral Frobenius–Perron dimensions as a function on the classes of simple objects -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

namespace FrobeniusPerron

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsFusion k C]

/-- The Frobenius–Perron dimensions of the representatives of the classes of simple objects of
a fusion category satisfy the fusion rule. -/
theorem FPdim_out_mul_out [Fintype (SimpleClass C)] (x y : SimpleClass C) :
    FPdim x.rep * FPdim y.rep
      = ∑ z : SimpleClass C, (fusionMultiplicity k x.rep y.rep z.rep : ℝ) * FPdim z.rep := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  classical
  have := AdmitsLocallyFinite.hasKernels k C
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨χ, hχ⟩ := exists_ringHom_eq_FPdim k (C := C)
  rw [← FPdim_tensor k, ← hχ,
    GrothendieckRing.mk_eq_sum_finrank_zsmul (k := k) (fun a : SimpleClass C => a.rep)
      SimpleClass.homOrthogonal_out (fun Y hY => SimpleClass.exists_iso_rep Y hY)
      (x.rep ⊗ y.rep), map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_zsmul, hχ, zsmul_eq_mul, Int.cast_natCast]
  rfl

end FrobeniusPerron

end CatLib.TensorCategory

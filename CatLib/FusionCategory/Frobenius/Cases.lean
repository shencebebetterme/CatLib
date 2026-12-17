/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:39:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Converse
public import CatLib.FusionCategory.Frobenius.Pivotal
public import CatLib.FusionCategory.Pointed.CategoricalDimension
public import CatLib.FusionCategory.GoodReduction.Dimension
public import CatLib.Modular.RibbonDivisibility

/-! # Independent cases of Frobenius divisibility

For pointed categories the squared norms are one. When simple objects
admit central lifts, the modular class equation in the center supplies
divisibility. In particular this applies to braided spherical categories.
These arguments do not require the estimate in §§5–8.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Theorem 1.1 for pointed fusion categories with no chosen pivot. -/
theorem divisibility_of_pointed (pt : IsPointedTensorCategory (C := C)) :
    Divisibility C := by
  intro s X hX u
  rw [categoricalDimOfIso_of_pointed pt s, (pt X hX).squaredNorm_eq_one u, div_one]
  exact (isIntegral_natCast _).pow 2

/-- In a pseudo-unitary category the squared assertion implies ordinary
Frobenius–Perron divisibility of every simple object. -/
theorem Divisibility.fpDim (h : Divisibility C) (pu : IsPseudoUnitary C)
    (X : C) [Simple X] :
    IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / fusionFPDim ℂ X) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨s, hs⟩ := id pu
  let u := BalancedCover.comparison.app X
  have hi := h s X u
  rw [hs, squaredNorm_eq_fpDim_sq pu (X := X), ← div_pow, ← Complex.ofReal_div,
    ← Complex.ofReal_pow] at hi
  apply IsIntegral.of_pow (by decide : 0 < 2)
  exact (isIntegral_algebraMap_iff (B := ℂ)).mp hi

variable (p : PivotalStructure C) (hs : p.IsSpherical)
include hs

/-- A half-braiding on each simple object suffices. No compatibility
between the half-braidings chosen for different simples is required. -/
theorem divisibility_of_central_lifts
    (lift : ∀ X : C, ∀ [Simple X], Nonempty (HalfBraiding X)) :
    Divisibility C := by
  let := SimpleClass.fintype ℂ C
  apply (divisibility_iff_spherical p hs).mpr
  intro X hX
  obtain ⟨c⟩ := lift X
  let A : Center C := ⟨X, c⟩
  let : Simple ((Center.forget C).obj A) := hX
  let : Simple A := (Center.forget C).simple_of_simple_obj A
  exact sphericalClass_divisibility ℂ p hs A

/-- A braided spherical fusion category satisfies Theorem 1.1,
including when the braiding is degenerate. -/
theorem divisibility_of_braided_spherical [BraidedCategory C] : Divisibility C :=
  divisibility_of_central_lifts p hs (fun X _ ↦ ⟨(Center.ofBraidedObj X).2⟩)

/-- In this case the finite-place bound itself follows independently,
via the monic annihilator of the full diagonal. -/
theorem centralBounds_of_braided [BraidedCategory C] [Fintype (SimpleClass C)] :
    CentralBounds p :=
  (centralBounds_iff p).mpr ((divisibility_iff_spherical p hs).mp (divisibility_of_braided_spherical p hs))

end CatLib.Frobenius

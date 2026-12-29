/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:36:47 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.FieldKernel

/-! # Weakly group-theoretical Witt classes over arbitrary fields

Pass to the completely anisotropic representative before descending to
a small base field. The integral simples of that representative are
invertible, a condition read directly on the Frobenius–Perron dimensions.
Consequently the small model is nilpotent and the pointed/Ising theorem
for small fields applies.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {X : Model k}

namespace SmallForm
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] [Algebra K k]

/-- In a small form of a completely anisotropic weakly group-theoretical
category, the integral subcategory is still pointed. -/
theorem nilpotent (s : SmallForm K X) (w : IsWeaklyGroupTheoreticalFusion k X.C)
    (a : IsCompletelyAnisotropic k X.C) : IsNilpotentFusion s.model.C := by
  let := SimpleClass.fintype K s.model.C
  let := SimpleClass.fintype k X.C
  have i : IsWeaklyIntegralFusion (C:=s.model.C) K := by
    obtain ⟨n,e⟩ := w.weaklyIntegral
    exact ⟨n,s.a.common.globalFPDim.trans e⟩
  apply (integralClasses K s.model.C).nilpotent_of_adjoint_le _
    (i.adjoint_le_integral K)
  apply nilpotent_of_pointed (k:=K)
  apply (pointed_iff_le_invertibles _).mpr
  have pt := (pointed_iff_le_invertibles _).mp
    ((weaklyAnisotropic_of_anisotropic (X:=X) a).integral_pointed w)
  rintro t ⟨n,eq⟩
  have d := s.a.common.fpDim t
  have inv : IsTensorInvertible (s.a.common.labels t).rep := pt ⟨n,d.symm.trans eq⟩
  exact tensorInvertible_of_fusionFPDim_sq K t
    (by rw [d,fusionFPDim_rep_of_invertible k _ inv,one_pow])

variable (f : ∀ Y : Model k, SmallForm K Y)
    (e : K ≃+* algebraicClosure ℚ k) (he : BraidedBaseChange.scalarMap e = algebraMap K k)

include he in
theorem map_pointed :
    (pointedSubgroup k).map (hom f) = pointedSubgroup K := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap,pointedSubgroup,AddSubgroup.closure_le]
    rintro _ ⟨Y,p,rfl⟩
    exact AddSubgroup.subset_closure ⟨(f Y).model,
      ((f Y).a.pointed (X:=(f Y).model) (Y:=Y)).mp p,(hom_classOf f Y).symm⟩
  · rw [pointedSubgroup,AddSubgroup.closure_le]
    rintro _ ⟨Y,p,rfl⟩
    obtain ⟨Z,b,h⟩ := exists_extension e he Y
    exact ⟨classOf Z,pointed_mem (X:=Z) ((b.pointed (X:=Y) (Y:=Z)).mpr p),
      hom_form (X:=Z) ⟨Y,b,h⟩ f⟩

end SmallForm

/-- Natale's Witt-group decomposition in any universe of coefficients. -/
theorem weak_mem_pointed_ising_over (w : IsWeaklyGroupTheoreticalFusion k X.C) :
    classOf X ∈ pointedSubgroup k ⊔ isingSubgroup k := by
  obtain ⟨Y,_,a,v,h⟩ := weak_representative (X:=X) w
  obtain ⟨K,b,c,d,⟨e⟩⟩ := BraidedBaseChange.exists_small_field k
  let := (BraidedBaseChange.scalarMap e).toAlgebra
  let f (Z : Model k) : SmallForm K Z := (SmallForm.exists_form e rfl Z).some
  rw [h,← AddSubgroup.mem_map_iff_mem (SmallForm.injective f),AddSubgroup.map_sup,
    SmallForm.map_pointed f e rfl,SuperWitt.map_ising_of_descent f e rfl,SmallForm.hom_classOf]
  exact weak_mem_pointed_ising (Z:=(f Y).model)
    (weaklyGroupTheoretical_of_nilpotent K _ ((f Y).nilpotent v a))

end CatLib.Witt

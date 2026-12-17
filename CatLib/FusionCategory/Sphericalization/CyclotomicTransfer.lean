/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:25:04 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.NumberFieldForm
public import CatLib.FusionCategory.Sphericalization.CyclotomicTraces
public import CatLib.FusionRing.CyclotomicTraceTransfer

/-! # Cyclotomicity over arbitrary characteristic-zero ground fields

Use a number-field form to realize the original numbered fusion rules
over ℂ. The complex proof by sphericalization and the modular center
then applies to the same integral ring. Specialization transfers the
trace theorem to any algebraically closed coefficient field.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCategory

open CategoryTheory
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type*) [Category.{0} C] [FusionCategory k C]
  {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]

/-- The integral Grothendieck ring admits a complex categorification
with the same simple basis. -/
theorem exists_complex_grothendieck :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory ℂ D)
      (f : GrothendieckRing C ≃+* GrothendieckRing D)
      (g : SimpleClass C ≃ SimpleClass D),
      ∀ i, f (GrothendieckRing.of i.rep) = GrothendieckRing.of (g i).rep := by
  let := SimpleClass.fintype k C
  let e := (Fintype.equivFin (SimpleClass C)).symm
  obtain ⟨D,cat,fus,d,eq⟩ := exists_complex_categoryTable k e
  let := Fintype.ofEquiv _ d
  obtain ⟨Q⟩ := (categorification_iff_isomorphic ℂ d (categoryTable_laws k e)).mpr
    ⟨Equiv.refl _, fun i j l => congrFun (congrFun (congrFun eq i) j) l⟩
  refine ⟨D,cat,fus,(categoryTableRingEquiv k e).symm.trans Q.ringEquiv,
    e.symm.trans Q.indices, fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [RingEquiv.trans_apply, ← categoryTableRingEquiv_basis k e, RingEquiv.symm_apply_apply,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  exact Q.on_basis j

variable {C}

/-- EGNO 9.3.11. One root works for the entire representation, even if
it is reducible. The coefficient field L may differ from the base k. -/
theorem representation_traces_cyclotomic {V : Type*} [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (ρ : GrothendieckRing C →+* Module.End L V) :
    ∃ n : ℕ, ∃ ζ : L, 0 < n ∧ IsPrimitiveRoot ζ n ∧
      ∀ x, LinearMap.trace L V (ρ x) ∈ Algebra.adjoin ℤ ({ζ} : Set L) := by
  let := SimpleClass.fintype k C
  refine cyclotomic_traces_of_complex (simpleBasis k) ?_ ρ
  intro m σ
  obtain ⟨D,cat,fus,f,g,_⟩ := exists_complex_grothendieck k C
  let := Fintype.ofEquiv _ g
  obtain ⟨n,z,pos,prim,tr⟩ := IntrinsicSphericalization.representation_traces_cyclotomic D
    (σ.comp f.symm.toRingHom)
  exact ⟨n,z,pos,prim,fun x => by simpa using tr (f x)⟩

/-- The character case of 9.3.13, with the stronger integral conclusion. -/
theorem character_values_cyclotomic (χ : GrothendieckRing C →+* L) :
    ∃ n : ℕ, ∃ ζ : L, 0 < n ∧ IsPrimitiveRoot ζ n ∧
      ∀ x, χ x ∈ Algebra.adjoin ℤ ({ζ} : Set L) := by
  obtain ⟨n,z,pos,prim,tr⟩ := representation_traces_cyclotomic k
    ((algebraMap L (Module.End L L)).comp χ)
  refine ⟨n,z,pos,prim,fun x => ?_⟩
  simpa only [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one,
    Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one] using tr x

/-- The actual field of definition of a one-dimensional representation. -/
theorem character_defined_over_cyclotomic (χ : GrothendieckRing C →+* L) :
    ∃ n : ℕ, ∃ ζ : L, 0 < n ∧ IsPrimitiveRoot ζ n ∧
      ∃ χ₀ : GrothendieckRing C →+* ℚ⟮ζ⟯, ∀ x, (χ₀ x : L) = χ x := by
  obtain ⟨n,z,pos,prim,mem⟩ := character_values_cyclotomic k χ
  have sub : Algebra.adjoin ℤ ({z} : Set L) ≤ ℚ⟮z⟯.toSubalgebra.restrictScalars ℤ := by
    apply Algebra.adjoin_le
    rintro _ ⟨rfl⟩
    exact IntermediateField.mem_adjoin_simple_self ℚ z
  exact ⟨n,z,pos,prim,χ.codRestrict ℚ⟮z⟯.toSubring (fun x => sub (mem x)),fun _ => rfl⟩

/-- EGNO 9.3.14. All FP dimensions lie in one cyclotomic integer ring. -/
theorem fusionFPDim_cyclotomic (C : Type*) [Category.{0} C] [FusionCategory k C] :
    ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧
      ∀ X : C, (fusionFPDim k X : ℂ) ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
  let := SimpleClass.fintype k C
  obtain ⟨n,z,pos,prim,mem⟩ := character_values_cyclotomic k
    (Complex.ofRealHom.comp (fusionFPCharacter (C := C) k))
  refine ⟨n,z,pos,prim,fun X => ?_⟩
  have h := mem (GrothendieckRing.of X)
  change ((fusionFPCharacter k (GrothendieckRing.of X) : ℝ) : ℂ) ∈ _ at h
  rwa [fusionFPCharacter_of] at h

end CatLib.FusionCategory

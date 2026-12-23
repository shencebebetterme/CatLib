/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:58:20 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Properties
public import CatLib.FusionRing.Dimension.DimensionFields

/-! # Weak integrality in a finite factorization

Realize the global FP dimension by an object surjecting onto the unit.
The product in the ambient category thus surjects onto each factor's
realization. Apply positivity for the composition basis to each quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]
open GrothendieckRing

/-- Membership in any number field passes to quotient objects. -/
theorem fpDim_quotient_mem (K : IntermediateField ℚ ℂ) {X Y : B} (p : X ⟶ Y) [Epi p]
    (h : (fpDim k X : ℂ) ∈ K) : (fpDim k Y : ℂ) ∈ K := by
  let := FiniteAbelianCategory.finite_simples (C := B) (k := k)
  let := Fintype.ofFinite (SimpleClass B)
  have ex : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have eq := fpDim_shortExact k _ ex
  change fpDim k X = fpDim k (kernel p) + fpDim k Y at eq
  rw [eq,add_comm,fpDim_eq_dimensionCharacter,fpDim_eq_dimensionCharacter] at h
  rw [fpDim_eq_dimensionCharacter]
  apply (compositionPositiveBasis k).fpDim_mem_of_add (compositionPositiveBasis_isUnital k)
    (compositionPositiveBasis_isTransitive k) K (a := of Y) (b := of (kernel p))
    (coordinates_nonneg k Y) (coordinates_nonneg k _)
  rw [map_add]
  exact h

/-- A rational Frobenius–Perron dimension is a natural number. -/
theorem fpDim_nat_of_mem_bot (Y : B) (r : (fpDim k Y : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ)) :
    ∃ n : ℕ, fpDim k Y = n := by
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp r
  have eq : (q : ℝ) = fpDim k Y := by
    apply Complex.ofReal_injective
    simpa using hq
  let := FiniteAbelianCategory.finite_simples (C := B) (k := k)
  let := Fintype.ofFinite (SimpleClass B)
  have int : _root_.IsIntegral ℤ q := by
    apply (isIntegral_ratCast_iff (K := ℝ)).mp
    rw [eq,fpDim_eq_dimensionCharacter]
    exact (compositionPositiveBasis k).fpDim_integral (compositionPositiveBasis_isUnital k)
      (compositionPositiveBasis_isTransitive k) _
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  change (z : ℚ) = q at hz
  have ez : (z : ℝ) = fpDim k Y := by rw [← eq,← hz]; simp
  have pos : 0 ≤ (z : ℝ) := by rw [ez,fpDim_eq_dimensionCharacter]; exact fpDim_of_nonneg k Y
  have nn : 0 ≤ z := by exact_mod_cast pos
  exact ⟨z.toNat,by rw [← ez]; exact_mod_cast (Int.toNat_of_nonneg nn).symm⟩

theorem fpDim_quotient_nat {X Y : B} (p : X ⟶ Y) [Epi p]
    (h : ∃ n : ℕ, fpDim k X = n) : ∃ n : ℕ, fpDim k Y = n := by
  obtain ⟨n,e⟩ := h
  have r := fpDim_quotient_mem (k := k) ⊥ p (by rw [e,Complex.ofReal_natCast]; exact natCast_mem _ _)
  exact fpDim_nat_of_mem_bot _ r

/-- The object here uses tensor products of simples with their covers.
It realizes the dimension, without weights in a real Grothendieck group. -/
theorem realize (k : Type l) [Field k] [IsAlgClosed k] (D : Type*) [Category.{v} D]
    [FiniteTensorCategory k D] :
    ∃ (R : D) (p : R ⟶ 𝟙_ D), Epi p ∧ fpDim k R = globalFPDim k D := by
  let := RingCategory.simpleUnit (C := D) k
  let := FiniteAbelianCategory.finite_simples (C := D) (k := k)
  let := Fintype.ofFinite (SimpleClass D)
  let P := SimpleProjectiveCovers.choose k D
  let V (s : SimpleClass D) := s.rep ⊗ P.obj s
  let u := SimpleClass.of (𝟙_ D)
  let a := (SimpleClass.repOfIso (𝟙_ D)).hom
  let := (P.isCover u).epi
  let b := P.π u ≫ a
  let := MultiringCategory.epi_tensorHom k a b
  refine ⟨⨁ V,biproduct.π V u ≫ (a ⊗ₘ b) ≫ (λ_ _).hom,by infer_instance,?_⟩
  rw [fpDim_biproduct,globalFPDim_eq_sum]
  exact Finset.sum_congr rfl fun _ _ => fpDim_tensor k _ _

theorem weak_left (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (j : C ⥤ B) [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    (h : ∃ n : ℕ, globalFPDim k A * globalFPDim k C = n) :
    ∃ n : ℕ, globalFPDim k A = n := by
  obtain ⟨R,_,_,r⟩ := realize k A
  obtain ⟨S,p,ep,s⟩ := realize k C
  let := TensorFunctor.colimits k (F := j)
  let b := j.map p ≫ (Functor.Monoidal.εIso j).inv
  let a := 𝟙 (i.obj R)
  let := MultiringCategory.epi_tensorHom k a b
  let f := (a ⊗ₘ b) ≫ (ρ_ _).hom
  rw [← r,← (IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k R]
  apply fpDim_quotient_nat f
  rw [fpDim_tensor,(IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
    (IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k,r,s]
  exact h

theorem Exact.weakly_integral (a : Exact (k := k) i j) :
    (∃ n : ℕ, globalFPDim k B = n) ↔
      (∃ n : ℕ, globalFPDim k A = n) ∧ (∃ n : ℕ, globalFPDim k C = n) := by
  rw [(dimension_criterion a.disjoint a.exact).2.mp a]
  refine ⟨fun h => ⟨weak_left (k := k) i j h,weak_left (k := k) j i (by rw [mul_comm]; exact h)⟩,?_⟩
  rintro ⟨⟨n,r⟩,⟨m,s⟩⟩
  exact ⟨n*m,by rw [r,s,Nat.cast_mul]⟩

end FiniteFactorization
end CatLib

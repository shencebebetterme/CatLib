/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:45:34 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.Condensation
public import CatLib.CategoryTheory.Linear.SmallUnitHom
public import CatLib.FusionCategory.Dimension.Dominant
public import CatLib.FusionCategory.Trivialization
public import CatLib.TensorCategory.Tannaka.Reconstruction

/-! # Symmetric fiber functors by condensation induction

A positive symmetric category of rank one has the fiber functor `Hom(𝟙,−)`.
For a proper connected étale algebra `A`, a fiber functor on `C_A⁰` pulls
back along the symmetric free module functor. This reduces the existence
of a fiber functor to finding a single proper algebra in each nontrivial
positive symmetric fusion category.

See Deligne, *Catégories tensorielles*, and Etingof–Gelaki–Nikshych–Ostrik,
*Tensor Categories*, §§8.23 and 9.11.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u v w

section Fiber
variable (k : Type w) [Field k] [IsAlgClosed k]

/-- When the unit is scalar and generates under sums, the small coordinate
model of `Hom(𝟙,−)` preserves the tensor product and braiding. -/
@[instance_reducible] def UnitHom.Small.braided {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [HasFiniteBiproducts C] [MonoidalCategory C] [BraidedCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [∀ X : C, Module.Finite k (𝟙_ C ⟶ X)]
    (scalar : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (units : ∀ X : C, IsSumOfTensorUnits X) :
    (UnitHom.Small.functor (C := C) k).Braided := by
  let F := UnitHom.Small.functor (C := C) k
  letI : IsIso (Functor.LaxMonoidal.ε F) := UnitHom.Small.isIso_unitMap k scalar
  letI (X Y : C) : IsIso (Functor.LaxMonoidal.μ F X Y) :=
    isIso_tensorator_of_sumOfUnits F (units X) Y
  exact { toMonoidal := Functor.Monoidal.ofLaxMonoidal F
          braided := Functor.LaxBraided.braided (F := F) }

/-- In rank one the braided equivalence `Hom(𝟙,−) : C ≌ Vecₖ` gives
a fiber functor into all `k`-modules. -/
theorem isTannakian_of_unitClass (C : Type u) [Category.{v} C] [FusionCategory k C]
    [SymmetricCategory C] (h : ∀ i : SimpleClass C, i = fusionUnitClass k) : IsTannakian k C := by
  let units := (fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits k).mp
    ((fusionGlobalFPDim_eq_one_iff_unitClass k).mpr h)
  let scalars := IsTensorCategory.unit_scalars (C := C) (k := k)
  let := UnitHom.Small.braided k scalars units
  let := UnitHom.Small.faithful k units
  let F := UnitHom.Small.functor (C := C) k
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  have ex := exact_of_all_projective F
  exact ⟨F, inferInstance, inferInstance, inferInstance, ex.1, ex.2,
    fun X => UnitHom.Small.finite k X⟩

variable {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [SymmetricCategory C] [SymmetricCategory D]

/-- Pull back a symmetric fiber functor along a linear braided tensor functor.
Semisimplicity gives exactness and preservation of FP dimension gives faithfulness. -/
theorem IsTannakian.of_braided (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    (h : IsTannakian k D) : IsTannakian k C := by
  obtain ⟨H,b,w⟩ := h
  let := w.linear
  let := w.faithful
  let := w.preservesFiniteLimits
  let : H.Additive := Functor.additive_of_preserves_binary_products _
  let := faithful_of_fusionTensorFunctor k F
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  have ex := exact_of_all_projective (F ⋙ H)
  exact ⟨F ⋙ H, inferInstance, inferInstance, inferInstance, ex.1, ex.2, fun X => w.finite (F.obj X)⟩

/-- A fiber functor on the local modules gives one on `C` via `X ↦ X ⊗ A`. -/
theorem IsTannakian.of_localModules (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
    (t : letI := h.1.1
         letI := LocalModules.braidedFusion k A h
         IsTannakian k (LocalModules A)) : IsTannakian k C := by
  let := h.1.1
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  let F := LocalModules.symmetricFree A
  let : F.Additive := ⟨by
    intro X Y f g
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    change (f + g) ▷ A = f ▷ A + g ▷ A
    simp⟩
  let : F.Linear k := ⟨by
    intro X Y f a
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    change (a • f) ▷ A = a • (f ▷ A)
    simp⟩
  exact IsTannakian.of_braided k F t

end Fiber

/-- Symmetric condensation induction. A single proper connected étale algebra
in every positive category of rank greater than one suffices for reconstruction.
Each step strictly decreases `⌊FPdim(C)⌋₊`. -/
theorem isTannakian_of_proper_condensation_over (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (step : ∀ (D : Type (max u v)) [Category.{v} D] [FusionCategory k D] [SymmetricCategory D],
      IsPositiveSymmetricOver k D → (∃ i : SimpleClass D, i ≠ fusionUnitClass k) →
      ¬ IsCompletelyAnisotropic k D)
    (C : Type u) [Category.{v} C] [FusionCategory k C] [SymmetricCategory C]
    (pos : IsPositiveSymmetricOver k C) : IsTannakian k C := by
  classical
  -- Passing once to modules over the tensor unit puts objects and all
  -- subsequent module categories in the same universe.
  suffices claim : ∀ (D : Type (max u v)) [Category.{v} D] [FusionCategory k D]
      [SymmetricCategory D], IsPositiveSymmetricOver k D → IsTannakian k D by
    let h := isConnectedEtale_tensorUnit k (IsTensorCategory.unit_scalars (C := C) (k := k))
    let := LocalModules.braidedFusion k (𝟙_ C) h
    let := (LocalModules.braidedFusion k (𝟙_ C) h).rigid
    exact IsTannakian.of_localModules k (𝟙_ C) h (claim _ (pos.localModules _ h))
  clear pos
  intro C _ _ _ pos
  generalize hn : ⌊fusionGlobalFPDim (C := C) k⌋₊ = n
  induction n using Nat.strong_induction_on generalizing C with
  | h n ih =>
    by_cases h : ∃ i : SimpleClass C, i ≠ fusionUnitClass k
    · have witness := step C pos h
      unfold IsCompletelyAnisotropic at witness
      push Not at witness
      obtain ⟨A,m,hA,proper⟩ := witness
      let := hA.1.1
      let := LocalModules.braidedFusion k A hA
      let := (LocalModules.braidedFusion k A hA).rigid
      have drop := LocalModules.height_lt_of_symmetric k A hA (fun e => proper.false e.some)
      rw [hn] at drop
      exact IsTannakian.of_localModules k A hA (ih _ drop _ (pos.localModules A hA) rfl)
    · push Not at h
      exact isTannakian_of_unitClass k C h

theorem isTannakian_of_proper_condensation
    (step : ∀ (D : Type (max u v)) [Category.{v} D] [FusionCategory ℂ D] [SymmetricCategory D],
      IsPositiveSymmetric D → (∃ i : SimpleClass D, i ≠ fusionUnitClass ℂ) →
      ¬ IsCompletelyAnisotropic ℂ D)
    (C : Type u) [Category.{v} C] [FusionCategory ℂ C] [SymmetricCategory C]
    (pos : IsPositiveSymmetric C) : IsTannakian ℂ C :=
  isTannakian_of_proper_condensation_over ℂ (fun D _ _ _ h => step D h.toComplex) C pos.toOver

end CatLib

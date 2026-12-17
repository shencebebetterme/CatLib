/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:43:41 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.PositiveOver
public import CatLib.FusionCategory.LocalModuleTrace
public import CatLib.FusionCategory.Dimension.LocalModules
public import CatLib.FusionCategory.Witt.Anisotropic
public import CatLib.FusionCategory.Witt.FreeLocalEmbedding

/-! # Condensation in a symmetric fusion category

All right modules are local in the symmetric case, so the relative tensor
has a symmetry. The trace and FP dimension formulas for the forgetful
functor show that positivity descends. Each proper connected étale
condensation reduces `⌊FPdim(C)⌋₊` by at least one.

See Deligne, *Catégories tensorielles*, and Davydov–Müger–Nikshych–Ostrik,
*The Witt group of non-degenerate braided fusion categories*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false

section Symmetric
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] (A : C) [MonObj A]

/-- Symmetry makes every module local, since `c_{A,M} c_{M,A} = id`. -/
theorem isLocalModule_of_symmetric (M : RightModules A) : IsLocalModule A M :=
  isLocalModule_of_centralizes M (SymmetricCategory.symmetry M.A A)

/-- The inclusion `C_A⁰ → C_A` is an equivalence for symmetric `C`. -/
instance LocalModules.inclusionEquivalenceOfSymmetric : (IsLocalModule A).ι.IsEquivalence where
  essSurj := ⟨fun M => ⟨⟨M, isLocalModule_of_symmetric A M⟩, ⟨Iso.refl M⟩⟩⟩

variable [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The local crossing is symmetric, as can be checked after precomposing
with the epimorphism `M ⊗ N ⟶ M ⊗_A N`. -/
instance LocalModules.symmetric : SymmetricCategory (LocalModules A) where
  symmetry M N := by
    apply (LocalModules.forget A).map_injective
    apply (cancel_epi (RightModules.tensorQuotient M.obj N.obj)).mp
    erw [Functor.map_comp, (LocalModules.forget A).map_id, LocalModules.quotient_braiding_assoc,
      LocalModules.quotient_braiding, SymmetricCategory.symmetry_assoc,
      Category.comp_id]

/-- Free induction `X ↦ X ⊗ A` with its canonical locality witness. -/
def LocalModules.symmetricFree : C ⥤ LocalModules A :=
  LocalModules.freeOn (𝟭 C) A (fun X => SymmetricCategory.symmetry X A)

/-- The free functor preserves the symmetry on the relative tensor product. -/
instance LocalModules.symmetricFreeBraided : (LocalModules.symmetricFree A).Braided :=
  LocalModules.freeOnBraided _ _ _

end Symmetric

namespace LocalModules

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [SymmetricCategory C] (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

/-- In a symmetric category the dimension formula has denominator `FPdim(A)`,
since every right module belongs to `C_A⁰`. -/
theorem globalFPDim_of_symmetric :
    letI := h.1.1
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    fusionGlobalFPDim (C := LocalModules A) k = fusionGlobalFPDim (C := C) k / fusionFPDim k A := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let F := (IsLocalModule A).ι
  let : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  let : F.asEquivalence.functor.Additive := inferInstanceAs F.Additive
  let : F.asEquivalence.functor.Linear k := inferInstanceAs (F.Linear k)
  exact (fusionGlobalFPDim_equivalence k F.asEquivalence).trans
    (RightModules.globalFPDim k A h)

/-- A proper connected étale algebra satisfies `FPdim(A) ≥ 2`, giving a
strictly decreasing natural measure for symmetric condensation. -/
theorem height_lt_of_symmetric (proper : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) :
    letI := h.1.1
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    ⌊fusionGlobalFPDim (C := LocalModules A) k⌋₊ < ⌊fusionGlobalFPDim (C := C) k⌋₊ := by
  let := h.1.1
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  have d := two_le_fusionFPDim_of_nontrivial_algebra k A h.not_isZero proper
  have eq := (eq_div_iff (by linarith : fusionFPDim k A ≠ 0)).mp (globalFPDim_of_symmetric k A h)
  have low := one_le_fusionGlobalFPDim k (LocalModules A)
  apply Nat.le_floor
  rw [Nat.cast_succ]
  nlinarith [Nat.floor_le (fusionGlobalFPDim_nonneg (C := LocalModules A) k)]

end LocalModules

theorem FusionCenter.ribbonTrace_id_eq_symmetricDimension (k : Type*) [Field k]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C] (X : C) :
    ribbonTrace k (symmetricRibbon C) X (𝟙 X) = symmetricDimension k X := by
  let r := symmetricRibbon C
  change quantumDimension k (𝟙 X ≫ r.θ.hom.app X ≫ (drinfeldIso X).hom) = _
  rw [Category.id_comp]
  rfl

/-- Positivity of the symmetry descends along connected étale condensation.
Both dimensions of `UM` are those of `M` multiplied by the dimension of `A`. -/
theorem IsPositiveSymmetricOver.localModules {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C]
    [SymmetricCategory C] (pos : IsPositiveSymmetricOver k C) (A : C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) :
    letI := h.1.1
    letI := LocalModules.braidedFusion k A h
    letI := (LocalModules.braidedFusion k A h).rigid
    IsPositiveSymmetricOver k (LocalModules A) := by
  let := h.1.1
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  have nz : ribbonTrace k (symmetricRibbon C) A (𝟙 A) ≠ 0 := by
    rw [ribbonTrace_id_eq_symmetricDimension]
    exact pos.dim_ne_zero A h.not_isZero
  intro i
  let M := i.rep
  have tr := LocalModules.ribbonTrace_forget k A h (symmetricRibbon C) rfl nz M (𝟙 M)
  rw [(LocalModules.forget A).map_id] at tr
  change ribbonTrace k (symmetricRibbon C) M.obj.A (𝟙 _) =
    _ * ribbonTrace k (symmetricRibbon (LocalModules A)) M (𝟙 M) at tr
  rw [ribbonTrace_id_eq_symmetricDimension, ribbonTrace_id_eq_symmetricDimension,
    ribbonTrace_id_eq_symmetricDimension] at tr
  obtain ⟨a,ha,ea,_⟩ := pos.exists_dim_pos A h.not_isZero
  obtain ⟨d,ed,_⟩ := pos.dimensions M.obj.A
  obtain ⟨z,ez⟩ := symmetricDimension_int k M
  rw [ed,ea,ez] at tr
  have eq : (d : ℤ) = (a : ℤ) * z := by exact_mod_cast tr
  have nonneg : 0 ≤ z := by
    by_contra! hn
    have := mul_neg_of_pos_of_neg (show (0 : ℤ) < a by omega) hn
    omega
  exact ⟨z.toNat, ez.trans (by rw [← Int.cast_natCast, Int.toNat_of_nonneg nonneg])⟩

theorem IsPositiveSymmetric.localModules {C : Type*} [Category* C] [FusionCategory ℂ C]
    [SymmetricCategory C] (pos : IsPositiveSymmetric C) (A : C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject ℂ A) :
    letI := h.1.1
    letI := LocalModules.braidedFusion ℂ A h
    letI := (LocalModules.braidedFusion ℂ A h).rigid
    IsPositiveSymmetric (LocalModules A) := by
  let := h.1.1
  let := LocalModules.braidedFusion ℂ A h
  let := (LocalModules.braidedFusion ℂ A h).rigid
  exact (pos.toOver.localModules A h).toComplex

end CatLib

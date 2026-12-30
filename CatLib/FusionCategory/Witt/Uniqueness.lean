/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:06:47 +08:00
-/
module

public import CatLib.FusionCategory.Witt.CentralFunctor
public import CatLib.FusionCategory.Witt.CentralEquivalence
public import CatLib.FusionCategory.Center.LagrangianRank

/-! # Uniqueness of anisotropic factors of a center

Given an actual product decomposition `C ⊠ Dʳᵉᵛ ≃ Z(B)` with completely
anisotropic factors, each underlying functor to `B` is fully faithful.
Their dimensions multiply to `FPdim(B)²` and neither can exceed `FPdim(B)`,
so both are equivalences. The centralizing half-braidings then identify
the braiding of `C` with that of `D`.

See Davydov, Müger, Nikshych and Ostrik, *The Witt group of non-degenerate
braided fusion categories*, Theorem 5.13.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits MonObj FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false

section
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C]

/-- Reversing the braiding preserves complete anisotropy since
`c_{A,A} ≫ μ = μ` is equivalent to `c_{A,A}⁻¹ ≫ μ = μ`. -/
theorem IsCompletelyAnisotropic.reverse (h : IsCompletelyAnisotropic k C) :
    letI := reverseBraiding C
    IsCompletelyAnisotropic k C := by
  intro A a ha
  have c : (β_ A A).inv ≫ μ[A] = μ[A] := ha.1.1.mul_comm
  apply h A
  refine ⟨⟨⟨?_⟩, ha.1.2⟩, ha.2⟩
  apply (cancel_epi (β_ A A).inv).mp
  rw [Iso.inv_hom_id_assoc, c]

variable [IsAlgClosed k] {D : Type*} [Category* D] [FusionCategory k D]

omit [BraidedCategory C] in
/-- A fully faithful linear tensor functor between fusion categories satisfies
`FPdim(C) ≤ FPdim(D)`, by its full fusion image. -/
theorem FusionImage.globalFPDim_le (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) :
    fusionGlobalFPDim (C := C) k ≤ fusionGlobalFPDim (C := D) k := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass D)
  rw [← FusionImage.fpDim k F ff, ← ClosedSimpleClasses.fpDim_top]
  exact ClosedSimpleClasses.strictMono_fpDim.monotone le_top
end

universe v

/-- For anisotropic sources of two central functors, full faithfulness
and the equality of dimensions already force both forgetful composites
to be equivalences. This applies to ordinary and relative centers. -/
theorem FusionCenter.anisotropicFactorEquivalences
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y B : Type*} [Category.{v} X] [Category.{v} Y] [Category.{v} B]
    [FusionCategory k X] [FusionCategory k Y] [FusionCategory k B]
    [BraidedCategory X] [BraidedCategory Y]
    (F : X ⥤ Center B) (G : Y ⥤ Center B) [F.Braided] [G.Braided]
    [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (hx : IsCompletelyAnisotropic k X) (hy : IsCompletelyAnisotropic k Y)
    (eq : fusionGlobalFPDim (C := X) k * fusionGlobalFPDim (C := Y) k =
      fusionGlobalFPDim (C := B) k ^ 2) :
    (F ⋙ Center.forget B).IsEquivalence ∧ (G ⋙ Center.forget B).IsEquivalence := by
  let ff := TensorFunctor.fullyFaithfulOfAnisotropic k F hx
  let gg := TensorFunctor.fullyFaithfulOfAnisotropic k G hy
  have h₁ := FusionImage.globalFPDim_le (k := k) _ ff
  have h₂ := FusionImage.globalFPDim_le (k := k) _ gg
  have pos : 0 < fusionGlobalFPDim (C := B) k := lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k B)
  have ex : fusionGlobalFPDim (C := X) k = fusionGlobalFPDim (C := B) k := by
    refine le_antisymm h₁ (le_of_mul_le_mul_right ?_ pos)
    rw [← sq, ← eq]
    exact mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (one_le_fusionGlobalFPDim k X))
  rw [ex, sq] at eq
  exact ⟨FusionImage.isEquivalence_of_globalFPDim k _ ff ex,
    FusionImage.isEquivalence_of_globalFPDim k _ gg (mul_left_cancel₀ pos.ne' eq)⟩

namespace Witt.Product
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X Y Z : Model k}

/-- The two complementary full braided images satisfy the product formula
`FPdim(X) FPdim(Y) = FPdim(Z)`. -/
theorem globalFPDim (p : Product X Y Z) :
    fusionGlobalFPDim (C := X.C) k * fusionGlobalFPDim (C := Y.C) k =
      fusionGlobalFPDim (C := Z.C) k := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := X.C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Y.C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Z.C)
  let := Fintype.ofFinite (SimpleClass X.C)
  let := Fintype.ofFinite (SimpleClass Y.C)
  let := Fintype.ofFinite (SimpleClass Z.C)
  have eq := (FusionImage.classes k p.F p.ff).fpDim_mul_centralizer_of_ambient_nondegenerate Z.nd
  rwa [FusionImage.centralizer_eq k p.F p.ff p.G p.gg p.centralizer, FusionImage.fpDim,
    FusionImage.fpDim] at eq

variable {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

/-- For two completely anisotropic factors of the Drinfeld center, both
forgetful composites to the original fusion category are tensor equivalences. -/
theorem anisotropicFactorEquivalences (p : Product X Y (center k B))
    (hx : IsCompletelyAnisotropic k X.C) (hy : IsCompletelyAnisotropic k Y.C) :
    (p.F ⋙ Center.forget B).IsEquivalence ∧ (p.G ⋙ Center.forget B).IsEquivalence := by
  let F : X.C ⥤ Center B := p.F
  let G : Y.C ⥤ Center B := p.G
  let : F.Braided := p.brF
  let : G.Braided := p.brG
  let : F.Additive := p.addF
  let : G.Additive := p.addG
  let : F.Linear k := p.linF
  let : G.Linear k := p.linG
  exact FusionCenter.anisotropicFactorEquivalences F G hx hy
    (p.globalFPDim.trans (globalFPDim_center (C := B) k))

/-- Uniqueness for a categorical center witness. If `C ⊠ Dʳᵉᵛ ≃ Z(B)` and
both `C,D` are completely anisotropic, then `C ≃ᵇʳ D` by comparing their
actual central lifts, with the tensorators inherited from those functors. -/
def anisotropicEquivalence (p : Product X Y.reverse (center k B))
    (hx : IsCompletelyAnisotropic k X.C) (hy : IsCompletelyAnisotropic k Y.C) :
    LinearBraidedEquivalence k X.C Y.C := by
  obtain ⟨hf,hg⟩ := p.anisotropicFactorEquivalences hx hy.reverse
  let F : X.C ⥤ Center B := p.F
  let G : Y.reverse.C ⥤ Center B := p.G
  letI : F.Braided := p.brF
  letI : G.Braided := p.brG
  letI : F.Additive := p.addF
  letI : G.Additive := p.addG
  letI : F.Linear k := p.linF
  letI : G.Linear k := p.linG
  letI : (F ⋙ Center.forget B).IsEquivalence := hf
  letI : (G ⋙ Center.forget B).IsEquivalence := hg
  exact equivalenceOfCentralizingLifts F G k
    (fun V W => (p.centralizer _).mp (p.G.obj_mem_essImage W) V)

end Witt.Product
end CatLib

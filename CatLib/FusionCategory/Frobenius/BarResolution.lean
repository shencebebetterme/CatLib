/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:41:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarDifferential
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The two-sided bar resolution in a monoidal abelian category

The bar differential is exact by a contracting homotopy after forgetting
both actions. For the regular coefficient, every term is isomorphic to
a free bimodule with the expected tensor power in the middle.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    (P : Bimod (Mon.mk B) (Mon.mk B))
local notation "Reg" => Bimod.regular (Mon.mk B)
local notation "D" => Bimod (Mon.mk B) (Mon.mk B)

/-- The middle tensor power with the empty word represented by the unit. -/
def middle : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => middle n ⊗ B

def splitLeft : (n : ℕ) → (word B Reg n).X ≅ B ⊗ middle B n
  | 0 => (ρ_ B).symm
  | n + 1 => whiskerRightIso (splitLeft n) B ≪≫ (α_ B (middle B n) B)

theorem splitLeft_linear (n : ℕ) :
    (word B Reg n).actLeft ≫ (splitLeft B n).hom =
      B ◁ (splitLeft B n).hom ≫ freeLeft B (middle B n) := by
  induction n with
  | zero =>
    change μ[B] ≫ (ρ_ B).inv = B ◁ (ρ_ B).inv ≫ freeLeft B (𝟙_ C)
    unfold freeLeft
    monoidal
  | succ n h =>
    change extend B (word B Reg n).actLeft ≫
        (splitLeft B n).hom ▷ B ≫ (α_ B (middle B n) B).hom =
      B ◁ ((splitLeft B n).hom ▷ B ≫ (α_ B (middle B n) B).hom) ≫
        freeLeft B (middle B n ⊗ B)
    rw [← Category.assoc, extend_map B h]
    unfold extend freeLeft
    monoidal

/-- Every term of the bar resolution is free on a tensor power. -/
def freeIso (n : ℕ) : word B Reg (n + 1) ≅ freeBimod B (middle B n) :=
  Bimod.isoOfIso (whiskerRightIso (splitLeft B n) B)
    (extend_map B (splitLeft_linear B n)) (right_map B (splitLeft B n).hom)

variable [Abelian C] [MonoidalPreadditive C]
    [PreservesFiniteColimits (tensorLeft B)] [PreservesFiniteColimits (tensorRight B)]
attribute [local instance] bimodAbelian bimod_forget_additive

omit [MonoidalPreadditive C] in
theorem projective (n : ℕ) [Projective (middle B n)] :
    Projective (word B Reg (n + 1)) :=
  Projective.of_iso (freeIso B n).symm (freeBimod_projective B _)

theorem d_hom (n : ℕ) :
    (d B P n).hom = (-1 : ℤ) ^ n • (reversed B P n).hom :=
  (Bimod.forget (Mon.mk B) (B := Mon.mk B)).map_zsmul

omit [MonoidalCategory C] [MonoidalPreadditive C] in
private theorem sign_cancel {A D' : C} (n : ℕ) (f : A ⟶ D') :
    (-1 : ℤ) ^ n • (-1 : ℤ) ^ n • f = f := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

theorem signed_contraction (n : ℕ) :
    ((-1 : ℤ) ^ (n + 1) • unitMap B P (n + 1)) ≫ (d B P (n + 1)).hom +
      (d B P n).hom ≫ ((-1 : ℤ) ^ n • unitMap B P n) = 𝟙 _ := by
  rw [d_hom, d_hom, Preadditive.zsmul_comp, Preadditive.comp_zsmul, sign_cancel,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, sign_cancel, contraction]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
private theorem exact_of_contraction (S : ShortComplex C) (s : S.X₂ ⟶ S.X₁)
    (t : S.X₃ ⟶ S.X₂) (h : s ≫ S.f + S.g ≫ t = 𝟙 _) : S.Exact := by
  rw [S.exact_iff_iCycles_pOpcycles_zero, ← Category.id_comp S.pOpcycles, ← h,
    Preadditive.add_comp, Category.assoc, S.f_pOpcycles, Limits.comp_zero, zero_add,
    Category.assoc, ← Category.assoc, S.iCycles_g, Limits.zero_comp]

theorem exact (n : ℕ) :
    (ShortComplex.mk (d B P (n + 1)) (d B P n) (d_comp B P n)).Exact := by
  apply (bimod_exact_iff _ _ _).mpr
  exact exact_of_contraction _ _ _ (signed_contraction B P n)

/-- The unaugmented complex has degree zero P ⊗ B. -/
def complex : ChainComplex D ℕ :=
  ChainComplex.of (fun n => word B P (n + 1)) (fun n => d B P (n + 1))
    (fun n => d_comp B P (n + 1))

theorem complex_d (n : ℕ) :
    (complex B P).d (n + 1) n = d B P (n + 1) := by
  simp only [complex, ChainComplex.of, ChainComplex.of_d]

theorem exactAt_succ (n : ℕ) : (complex B P).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', complex,
    ChainComplex.of, ChainComplex.of_d]
  exact exact B P (n + 1)

omit [PreservesFiniteColimits (tensorLeft B)] [PreservesFiniteColimits (tensorRight B)] in
theorem augmentation_epi : Epi (d B P 0) := by
  rw [d_zero]
  constructor
  intro Q f g h
  apply Bimod.hom_ext
  have t := congrArg (fun u => insert B P.X ≫ u.hom) h
  change insert B P.X ≫ (last B P).hom ≫ f.hom =
    insert B P.X ≫ (last B P).hom ≫ g.hom at t
  rwa [← Category.assoc, ← Category.assoc, insert_last, Category.id_comp, Category.id_comp] at t

/-- The two-sided bar complex resolves the regular bimodule whenever
its middle tensor powers are projective. -/
def resolution (proj : ∀ n, Projective (middle B n)) :
    ProjectiveResolution Reg where
  complex := complex B Reg
  projective n :=
    let := proj n
    projective B n
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨d B Reg 0, by
    rw [complex_d]
    exact d_comp B Reg 0⟩
  quasiIso := ⟨fun n => by
    cases n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨exact B Reg 0, augmentation_epi B Reg⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [complex, ChainComplex.of.d]) (by simp)
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · apply exactAt_succ
      · apply ChainComplex.exactAt_succ_single_obj⟩

end CatLib.Frobenius.Hochschild.Bar

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:48:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarFaces

/-! # Ordinary cycles inside the third invariant homology

Package the comparison as a map of short complexes and test its image
on individual classes. The criterion keeps the boundary witness needed
for the period argument.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

section Cycles
variable {k : Type*} [Field k] {S T : ShortComplex (ModuleCat k)}

/-- Class of a concrete cycle in categorical homology. -/
def cycleClass (S : ShortComplex (ModuleCat k)) (x : S.X₂) (hx : S.g x = 0) : S.homology :=
  S.homologyπ (S.moduleCatCyclesIso.inv ⟨x, hx⟩)

theorem cycleClass_ι (x : S.X₂) (hx : S.g x = 0) :
    S.homologyι (cycleClass S x hx) = S.pOpcycles x := by
  rw [cycleClass, ← ModuleCat.comp_apply, ShortComplex.homology_π_ι, ModuleCat.comp_apply,
    ← ModuleCat.comp_apply S.moduleCatCyclesIso.inv S.iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

/-- Membership in the image amounts to a lift up to an explicit boundary. -/
theorem class_in_range_iff (φ : S ⟶ T) (z : T.X₂) (hz : T.g z = 0) :
    cycleClass T z hz ∈ LinearMap.range (ShortComplex.homologyMap φ).hom ↔
      ∃ x : S.X₂, S.g x = 0 ∧ ∃ y : T.X₁, z - φ.τ₂ x = T.f y := by
  have h (a : S.cycles) :
      T.homologyι (ShortComplex.homologyMap φ (S.homologyπ a)) =
        T.pOpcycles (φ.τ₂ (S.iCycles a)) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ShortComplex.π_homologyMap_ι]
    rfl
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance b
    refine ⟨S.iCycles a, ?_, ?_⟩
    · rw [← ModuleCat.comp_apply, S.iCycles_g]
      rfl
    · have e := h a
      change ShortComplex.homologyMap φ (S.homologyπ a) = cycleClass T z hz at hb
      rw [hb, cycleClass_ι] at e
      obtain ⟨y,hy⟩ := (T.moduleCat_pOpcycles_eq_iff _ _).mp e
      exact ⟨y, hy.symm⟩
  · rintro ⟨x,hx,y,hy⟩
    refine ⟨cycleClass S x hx, ?_⟩
    apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
    change T.homologyι (ShortComplex.homologyMap φ (S.homologyπ _)) = _
    rw [h, cycleClass_ι, ← ModuleCat.comp_apply S.moduleCatCyclesIso.inv S.iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles]
    symm
    exact (T.moduleCat_pOpcycles_eq_iff _ _).mpr ⟨y,hy.symm⟩

end Cycles

universe v
variable {C : Type*} [Category.{v} C] [MonoidalCategory C] (B : C) [MonObj B]
    [Abelian C] [MonoidalPreadditive C] (k : Type*) [Field k] [Linear k C]
    [MonoidalLinear k C]
local notation "Reg" => Bimod.regular (Mon.mk B)

local instance ordinaryFourGroup : AddCommGroup (OrdinaryFour B k) :=
  TensorProduct.addCommGroup (R := k) (M := OrdinaryThree B k) (N := 𝟙_ C ⟶ B)

/-- Ordinary Hochschild chains in degrees 4, 3, 2. -/
def ordinaryWindow : ShortComplex (ModuleCat.{v} k) :=
  ShortComplex.moduleCatMk (R := k) (X₁ := OrdinaryFour B k) (X₂ := OrdinaryThree B k)
    (X₃ := OrdinaryTwo B k) (ordinaryFour B k) (ordinaryThree B k) (by
      exact ordinaryThree_comp_ordinaryFour B k)

variable {k} (p : Rotation k C)

abbrev invWindow := (invariantComplex B p Reg).sc' 4 3 2

/-- Tensoring invariant vectors gives a morphism into the actual bar complex. -/
def compareWindow : ordinaryWindow B k ⟶ invWindow B p where
  τ₁ := ModuleCat.ofHom (compareFour B k)
  τ₂ := ModuleCat.ofHom (compareThree B k)
  τ₃ := ModuleCat.ofHom (compareTwo B k)
  comm₁₂ := by
    simp only [invWindow, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
      invariantComplex, ChainComplex.of, ChainComplex.of.d, show 4 = 3 + 1 from rfl,
      dite_true, eqToHom_refl, Category.id_comp]
    exact ModuleCat.hom_ext (compare_four B p)
  comm₂₃ := by
    simp only [invWindow, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
      invariantComplex, ChainComplex.of, ChainComplex.of.d, show 3 = 2 + 1 from rfl,
      dite_true, eqToHom_refl, Category.id_comp]
    exact ModuleCat.hom_ext (compare_three B p)

/-- The third comparison before any localization or grading restriction. -/
def mapThree : (ordinaryWindow B k).homology ⟶ (invariantComplex B p Reg).homology 3 :=
  ShortComplex.homologyMap (compareWindow B p) ≫
    ((invariantComplex B p Reg).homologyIsoSc' 4 3 2 (by simp) (by simp)).inv

/-- Class of an invariant three-cycle in the full complex. -/
def classThree (z : ChainsThree B) (hz : boundary B p Reg 2 z = 0) :
    (invariantComplex B p Reg).homology 3 :=
  ((invariantComplex B p Reg).homologyIsoSc' 4 3 2 (by simp) (by simp)).inv
    (cycleClass (invWindow B p) z hz)

/-- The image test in the coordinates of the pentagon argument. -/
theorem classThree_in_range_iff (z : ChainsThree B) (hz : boundary B p Reg 2 z = 0) :
    classThree B p z hz ∈ LinearMap.range (mapThree B p).hom ↔
      ∃ x : OrdinaryThree B k, ordinaryThree B k x = 0 ∧
        ∃ y : ChainsFour B, z - compareThree B k x = boundary B p Reg 3 y := by
  have h := class_in_range_iff (compareWindow B p) z hz
  let e := (invariantComplex B p Reg).homologyIsoSc' 4 3 2 (by simp) (by simp)
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, (ModuleCat.mono_iff_injective e.inv).mp inferInstance hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, congrArg e.inv hu⟩

end CatLib.Frobenius.Hochschild.Bar

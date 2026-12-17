/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:45:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarComparison
public import CatLib.FusionCategory.Frobenius.BarScalars
public import CatLib.FusionCategory.Frobenius.LocalizedCokernel

/-! # Local lifting of ordinary Hochschild cycles

It suffices to clear a denominator separately for each categorical cycle.
The boundary witness is allowed to depend on the chosen denominator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory HomologicalComplex Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

theorem local_surjective {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (L : Submodule R M) (S : Submonoid R)
    (lift : ∀ x : M, ∃ r ∈ S, r • x ∈ L) :
    Function.Surjective (LocalizedModule.map S L.subtype) := by
  intro y
  induction y using LocalizedModule.induction_on with
  | h x s =>
    obtain ⟨r, hr, hx⟩ := lift x
    let t : S := ⟨r,hr⟩
    refine ⟨LocalizedModule.mk (⟨_,hx⟩ : L) (t * s), ?_⟩
    rw [LocalizedModule.map_mk]
    exact LocalizedModule.mk_cancel_common_left t s x

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [Abelian C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
    (p : Rotation k C)
local notation "P" => Bimod.regular (Mon.mk B)
local notation "K" => invariantComplex B p P

theorem classThree_surjective (z : (K).homology 3) :
    ∃ (x : ChainsThree B) (hx : boundary B p P 2 x = 0), classThree B p x hx = z := by
  let S := invWindow B p
  let e := (K).homologyIsoSc' 4 3 2 (by simp) (by simp)
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective e.inv).mp inferInstance z
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance x
  obtain ⟨v,rfl⟩ := (ModuleCat.epi_iff_surjective S.moduleCatCyclesIso.inv).mp inferInstance y
  exact ⟨v.val,v.property,rfl⟩

theorem classThree_map (t : K ⟶ K) (x : ChainsThree B) (hx : boundary B p P 2 x = 0) :
    ∃ h : boundary B p P 2 (t.f 3 x) = 0,
      homologyMap t 3 (classThree B p x hx) = classThree B p (t.f 3 x) h := by
  let S := invWindow B p
  let u := (shortComplexFunctor' _ _ 4 3 2).map t
  let v := (shortComplexFunctor _ _ 3).map t
  let j := ((K).isoSc' 4 3 2 (by simp) (by simp)).inv
  have e : u ≫ j = j ≫ v := (natIsoSc' _ _ 4 3 2 (by simp) (by simp)).inv.naturality t
  have h : S.g (u.τ₂ x) = 0 := by
    rw [← ModuleCat.comp_apply, u.comm₂₃, ModuleCat.comp_apply,
      show S.g x = 0 from hx]
    exact map_zero u.τ₃.hom
  refine ⟨h, ?_⟩
  change ShortComplex.homologyMap v (ShortComplex.homologyMap j (cycleClass S x hx)) =
    ShortComplex.homologyMap j (cycleClass S (u.τ₂ x) h)
  rw [← ModuleCat.comp_apply, ← ShortComplex.homologyMap_comp, ← e,
    ShortComplex.homologyMap_comp, ModuleCat.comp_apply]
  apply congrArg (ShortComplex.homologyMap j)
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  change S.homologyι (ShortComplex.homologyMap u (S.homologyπ _)) = _
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ShortComplex.π_homologyMap_ι,
    ModuleCat.comp_apply, ← ModuleCat.comp_apply S.moduleCatCyclesIso.inv S.iCycles,
    ShortComplex.moduleCatCyclesIso_inv_iCycles, cycleClass_ι]
  rfl

variable [BraidedCategory C] [IsCommMonObj B] [MonoidalLinear k C]
    [PreservesFiniteColimits (tensorLeft B)] [PreservesFiniteColimits (tensorRight B)]

/-- An ordinary cycle and a four-chain witnessing the lift after multiplying
the coefficient of x by a. -/
def Lifts (a : 𝟙_ C ⟶ B) (x : ChainsThree B) : Prop :=
  ∃ u : OrdinaryThree B k, ordinaryThree B k u = 0 ∧
    ∃ y : ChainsFour B, (show ChainsThree B from x ≫ Invariant.left B (word B P 3) a) - compareThree B k u =
      boundary B p P 3 y

theorem lifts_iff (a : 𝟙_ C ⟶ B) (x : ChainsThree B) (hx : boundary B p P 2 x = 0) :
    Lifts B p a x ↔
      homologyMap (coefficient B p P a) 3 (classThree B p x hx) ∈
        LinearMap.range (mapThree B p).hom := by
  obtain ⟨h,he⟩ := classThree_map B p (coefficient B p P a) x hx
  rw [he, classThree_in_range_iff, coefficient_apply]
  rfl

end CatLib.Frobenius.Hochschild.Bar

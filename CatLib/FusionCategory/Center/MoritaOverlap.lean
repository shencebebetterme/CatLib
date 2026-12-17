/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:03:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.ModuleOverlap
public import CatLib.FusionCategory.Center.Morita
public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Vacuum overlaps under a Morita equivalence

The braided equivalence from an exact Morita witness carries a central
object to one whose underlying object acts as the original central
translation. Evaluating regular module functors at the tensor unit
identifies their unit multiplicities. This transports the regular-module
overlap calculation to the two given fusion categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

section Transport
variable {k : Type*} [Field k]
    {C B M : Type*} [Category* C] [FusionCategory k C] [Category* B] [FusionCategory k B]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (e : MoritaDualEquivalence (C := C) (D := B) k M)
    (ex : IsExactModuleAction C M)

local instance (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local notation "D" => DualModuleCategory C M k
local notation "R" => DualModuleCategory B B k

/-- The comparison in the dual between the transported object and the
original equivariant translation. -/
def underlyingTranslation (Z : Center C) :
    e.equiv.functor.obj (mop (((e.braidedCenterEquivalence ex).equiv.functor.obj Z).1)) ≅
      centralActionObj (M := M) k Z := by
  let (X : B) : (actionLeft B X).Additive := inferInstanceAs (tensorLeft X).Additive
  let (X : B) : (actionLeft B X).Linear k := inferInstanceAs ((tensorLeft X).Linear k)
  let (X : B) : (actionRight B X).Additive := inferInstanceAs (tensorRight X).Additive
  let (X : B) : (actionRight B X).Linear k := inferInstanceAs ((tensorRight X).Linear k)
  let : (doubleDualAction k B B).IsEquivalence := regularDoubleDualIsEquivalence k B
  let b := centerEquivalence k B B
  let p := FusionCenter.linearMapEquivalence (k := k) e.equiv.functor
  let r := regularMoritaDualEquivalence k B
  let q := FusionCenter.linearMapEquivalence (k := k) r.equiv.functor
  let Y := (centerAction C M k).obj Z
  let W := p.equiv.inverse.obj Y
  let T := q.equiv.functor.obj W
  letI := reverseBraiding (Center R)
  let V := b.equiv.inverse.obj T
  let eq := (Center.forget R).mapIso (b.equiv.counitIso.app T)
  let ev : V.1 ⊗ 𝟙_ B ≅ 𝟙_ B ⊗ W.1.unmop := (actionRight R (𝟙_ B)).mapIso eq
  let d := (ρ_ V.1).symm ≪≫ ev ≪≫ (λ_ W.1.unmop)
  exact e.equiv.functor.mapIso d.mop ≪≫ (Center.forget D).mapIso (p.equiv.counitIso.app Y)

/-- The two multiplicity spaces in the overlap calculation agree linearly. -/
def vacuumEquiv (Z : Center C) :
    (𝟙_ B ⟶ ((e.braidedCenterEquivalence ex).equiv.functor.obj Z).1) ≃ₗ[k]
      (𝟙_ D ⟶ centralActionObj (M := M) k Z) := by
  let X := ((e.braidedCenterEquivalence ex).equiv.functor.obj Z).1
  let op : (𝟙_ B ⟶ X) ≃ₗ[k] (𝟙_ Bᴹᵒᵖ ⟶ mop X) :=
    { toFun f := f.mop
      invFun f := f.unmop
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let q := LinearEquiv.ofBijective (e.equiv.functor.mapLinearMap k (X := 𝟙_ Bᴹᵒᵖ) (Y := mop X))
    (e.equiv.fullyFaithfulFunctor.map_bijective _ _)
  exact op ≪≫ₗ q ≪≫ₗ Linear.homCongr k (Functor.Monoidal.εIso e.equiv.functor).symm
    (e.underlyingTranslation ex Z)


end Transport

attribute [local instance] centerRigid fusionCategory_center
variable {C B M : Type*} [Category* C] [FusionCategory ℂ C] [Category* B] [FusionCategory ℂ B]
    [Category* M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    (e : MoritaDualEquivalence (C := C) (D := B) ℂ M)
    (ex : IsExactModuleAction C M)

local instance (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

/-- On a simple label, the vacuum column of the Morita partner is its
multiplicity as a module transformation from the identity. -/
theorem vacuum_map (b : SimpleClass (Center C)) :
    Restriction.vacuum (SimpleClass.mapEquivalence (e.braidedCenterEquivalence ex).equiv.functor b) =
      Module.finrank ℂ (𝟙_ (DualModuleCategory C M ℂ) ⟶ centralActionObj (M := M) ℂ b.rep) := by
  rw [Restriction.vacuum_eq]
  let q := (Center.forget B).mapIso
    (SimpleClass.mapRepIso (e.braidedCenterEquivalence ex).equiv.functor b)
  exact (Linear.homCongr ℂ (Iso.refl (𝟙_ B)) q ≪≫ₗ e.vacuumEquiv ex b.rep).finrank_eq

/-- The rank of the Morita module is the overlap of the two induced-unit
multiplicity vectors in a common labeling of the centers. -/
theorem overlap [Fintype (SimpleClass (Center C))] :
    ∑ b : SimpleClass (Center C), Restriction.vacuum b *
      Restriction.vacuum (SimpleClass.mapEquivalence (e.braidedCenterEquivalence ex).equiv.functor b) =
      Nat.card (SimpleClass M) := by
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let := e.finiteAbelian ex
  let := FiniteAbelianCategory.finite_simples (C := M) (k := ℂ)
  let : Projective (𝟙_ C) := FusionCategory.projective ℂ _
  refine Eq.trans ?_ (ModuleProjection.regular_overlap ℂ (C := C) (M := M) (ex.semisimple ℂ))
  apply Finset.sum_congr rfl
  intro b _
  rw [e.vacuum_map ex, Restriction.vacuum_eq]

end CatLib.MoritaDualEquivalence

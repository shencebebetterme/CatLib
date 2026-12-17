/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:20:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarTrace
public import CatLib.FusionCategory.Frobenius.BimoduleInvariants
public import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Invariant scalars on the bar complex

The lift by left multiplication on every term of the two-sided bar
resolution acts by multiplication on the coefficient after taking trace.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [BraidedCategory C] [IsCommMonObj B]
local notation "D" => Bimod (Mon.mk B) (Mon.mk B)

omit [BraidedCategory C] [IsCommMonObj B] in
theorem left_step (M : D) (a : 𝟙_ C ⟶ B) :
    Invariant.left B (step B M) a = Invariant.left B M a ▷ B := by
  change (λ_ (M.X ⊗ B)).inv ≫ a ▷ _ ≫ extend B M.actLeft =
    ((λ_ M.X).inv ≫ a ▷ M.X ≫ M.actLeft) ▷ B
  unfold extend
  monoidal

theorem leftEnd_step (M : D) (a : 𝟙_ C ⟶ B) :
    Invariant.leftEnd B (step B M) a =
      (stepFunctor B).map (Invariant.leftEnd B M a) :=
  Bimod.hom_ext _ _ (left_step B M a)

variable {k : Type*} [Field k] [Abelian C] [MonoidalPreadditive C] [Linear k C]
    (p : Rotation k C) (P : Bimod (Mon.mk B) (Mon.mk B))
    [PreservesFiniteColimits (tensorLeft B)] [PreservesFiniteColimits (tensorRight B)]
attribute [local instance] bimodAbelian Rotation.trace_additive

def leftChain (K : ChainComplex D ℕ) (a : 𝟙_ C ⟶ B) : K ⟶ K where
  f n := Invariant.leftEnd B (K.X n) a
  comm' i j _ := Invariant.leftEnd_natural B (K.d i j) a

/-- Invariant action transported from the bar resolution. -/
def coefficient (a : 𝟙_ C ⟶ B) :
    invariantComplex B p P ⟶ invariantComplex B p P :=
  (comparison B p P).hom ≫
    ((Rotation.traceFunctor B p).mapHomologicalComplex _).map (leftChain B (complex B P) a) ≫
    (comparison B p P).inv

/-- In arbitrary degree only the initial coefficient is multiplied.
The action on a word with one extra factor is given by `left_step`. -/
theorem coefficient_apply (a : 𝟙_ C ⟶ B) (n : ℕ) (x : chains B P n) :
    (coefficient B p P a).f n x = x ≫ Invariant.left B (word B P n) a := by
  change traceStep B p (word B P n)
    ((Rotation.traceFunctor B p).map (Invariant.leftEnd B (step B (word B P n)) a)
      ((traceStep B p (word B P n)).symm x)) = _
  rw [leftEnd_step]
  exact trace_step_map B p (Invariant.leftEnd B (word B P n) a) x

local notation "Reg" => Bimod.regular (Mon.mk B)
local notation "T" => Rotation.traceFunctor B p

/-- Compatibility of the comparison with the derived action, computed
using the lift on the two-sided bar resolution. -/
theorem coefficient_homology [HasProjectiveResolutions D]
    (proj : ∀ n, Projective (middle B n)) (a : 𝟙_ C ⟶ B) (n : ℕ) :
    let H := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ) n
    let e := H.mapIso (comparison B p Reg) ≪≫
      ((resolution B proj).isoLeftDerivedObj T n).symm
    H.map (coefficient B p Reg a) ≫ e.hom =
      e.hom ≫ ((T).leftDerived n).map (Invariant.leftEnd B Reg a) := by
  intro H e
  let Q := resolution B proj
  let u := leftChain B Q.complex a
  let v := ((T).mapHomologicalComplex _).map u
  let i := comparison B p Reg
  have h : (Q.isoLeftDerivedObj T n).inv ≫
      ((T).leftDerived n).map (Invariant.leftEnd B Reg a) =
      H.map v ≫ (Q.isoLeftDerivedObj T n).inv :=
    ProjectiveResolution.isoLeftDerivedObj_inv_naturality _ Q Q u
      (Invariant.leftEnd_natural B (Q.π.f 0) a) T n
  change H.map (i.hom ≫ v ≫ i.inv) ≫ H.map i.hom ≫ (Q.isoLeftDerivedObj T n).inv =
    (H.map i.hom ≫ (Q.isoLeftDerivedObj T n).inv) ≫ _
  rw [Category.assoc (H.map i.hom), h, ← Category.assoc, ← H.map_comp,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    H.map_comp, Category.assoc]

def derivedIso [HasProjectiveResolutions D]
    (proj : ∀ n, Projective (middle B n)) (n : ℕ) :
    (invariantComplex B p Reg).homology n ≅ ((T).leftDerived n).obj Reg :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ) n).mapIso
    (comparison B p Reg) ≪≫ ((resolution B proj).isoLeftDerivedObj T n).symm

theorem coefficient_natural [HasProjectiveResolutions D]
    (proj : ∀ n, Projective (middle B n)) (a : 𝟙_ C ⟶ B) (n : ℕ) :
    HomologicalComplex.homologyMap (coefficient B p Reg a) n ≫ (derivedIso B p proj n).hom =
      (derivedIso B p proj n).hom ≫ ((T).leftDerived n).map (Invariant.leftEnd B Reg a) :=
  coefficient_homology B p proj a n

end CatLib.Frobenius.Hochschild.Bar

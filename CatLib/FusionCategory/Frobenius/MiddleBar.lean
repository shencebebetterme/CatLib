/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:03:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MiddleProjector
public import CatLib.FusionCategory.Frobenius.ImageComplex
public import CatLib.FusionCategory.Frobenius.TraceInsertion

/-! # The two-sided bar with restricted middle slots

The inclusion is a chain map of bimodules. Its trace lands in the
selected invariant chains. If the selected three-chains are ordinary
and the ordinary two-chains embed, this proves insertion on cycles.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [Abelian C] [MonoidalPreadditive C] [PreservesFiniteColimits (tensorLeft B)]
    [PreservesFiniteColimits (tensorRight B)]
    (q : B ⟶ B) (hq : q ≫ q = q)
    (hc : (q ⊗ₘ q) ≫ μ[B] ≫ q = (q ⊗ₘ q) ≫ μ[B])
attribute [local instance] bimodAbelian Rotation.trace_additive
local notation "D" => Bimod (Mon.mk B) (Mon.mk B)
local notation "P" => Bimod.regular (Mon.mk B)

include hq hc in
theorem middle_closed (n : ℕ) :
    middleProjector B P q (n+1) ≫ (complex B P).d (n+1) n ≫ middleProjector B P q n =
      middleProjector B P q (n+1) ≫ (complex B P).d (n+1) n := by
  rw [complex_d]
  exact middleProjector_d B P q hq hc n

def middleBar : ChainComplex D ℕ :=
  ImageComplex.subcomplex (complex B P) (middleProjector B P q) (middle_closed B q hq hc)

def middleInclusion : middleBar B q hq hc ⟶ complex B P :=
  ImageComplex.inclusion (complex B P) (middleProjector B P q) (middle_closed B q hq hc)

local notation "G" => middleBar B q hq hc
local notation "j" => middleInclusion B q hq hc

theorem middleInclusion_fixed (n : ℕ) :
    (j).f n ≫ middleProjector B P q n = (j).f n :=
  ImageComplex.inclusion_fixed _ _ (middle_closed B q hq hc) n (middleProjector_idem B P q hq n)

variable {k : Type*} [Field k] [Linear k C] (p : Rotation k C)
local notation "T" => Rotation.traceFunctor B p

omit [MonoidalPreadditive C] [PreservesFiniteColimits (tensorLeft B)]
    [PreservesFiniteColimits (tensorRight B)] in
theorem trace_middleProjector (n : ℕ) (x : (T).obj (word B P (n+1))) :
    traceStep B p (word B P n) ((T).map (middleProjector B P q n) x) =
      traceStep B p (word B P n) x ≫ selectSlots B P q n := by
  obtain ⟨y,rfl⟩ := (traceStep B p (word B P n)).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  change Rotation.cyclic B p (word B P n).actLeft
    ((y ≫ insert B _) ≫ selectSlots B P q n ▷ B) = _
  rw [Category.assoc, insert_natural, ← Category.assoc]
  exact Rotation.cyclic_insert B p (word B P n).one_actLeft _

theorem trace_middle_fixed (n : ℕ) (x : (T).obj ((G).X n)) :
    (traceComparison B p G j).f n x ≫ selectSlots B P q n =
      (traceComparison B p G j).f n x := by
  change traceStep B p (word B P n) ((T).map ((j).f n) x) ≫ selectSlots B P q n =
    traceStep B p (word B P n) ((T).map ((j).f n) x)
  rw [← trace_middleProjector]
  have h := congrArg (fun u => (T).map u) (middleInclusion_fixed B q hq hc n)
  change (T).map (_ ≫ _) = (T).map _ at h
  rw [Functor.map_comp] at h
  exact congrArg (traceStep B p (word B P n)) (congrArg (fun u => u x) h)

variable [MonoidalLinear k C]

theorem inserts_middle
    (h₃ : ∀ z : ChainsThree B, z ≫ selectSlots B P q 3 = z →
      ∃ y : OrdinaryThree B k, compareThree B k y = z)
    (h₂ : Function.Injective (compareTwo B k)) :
    Inserts B p G j := by
  intro x hx
  let t := traceComparison B p G j
  obtain ⟨y,hy⟩ := h₃ (t.f 3 x) (trace_middle_fixed B q hq hc p 3 x)
  refine ⟨y,?_,hy.symm⟩
  apply h₂
  rw [map_zero, ← LinearMap.comp_apply, ← compare_three B p]
  change boundary B p P 2 (compareThree B k y) = 0
  rw [hy]
  change (invariantComplex B p P).d 3 2 (t.f 3 x) = 0
  rw [← ModuleCat.comp_apply, t.comm, ModuleCat.comp_apply, hx]
  exact map_zero (t.f 2).hom

end CatLib.Frobenius.Hochschild.Bar

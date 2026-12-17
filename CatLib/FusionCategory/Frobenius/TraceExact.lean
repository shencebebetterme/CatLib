/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:34:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BimoduleExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.CategoryTheory.Linear.Yoneda

/-! # Right exactness of the trace functor

The invariant left and right actions coincide on the trace. For exactness,
lift a relation along the quotient tensored on the right by B, then use
projectivity of the unit to lift the corrected representative.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Rotation
open CategoryTheory MonoidalCategory MonObj Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    {k : Type*} [Field k]

section Trace
variable [Preadditive C] [Linear k C] (p : Rotation k C)

/-- The two actions of an invariant algebra element agree on trace classes. -/
theorem trace_balance (P : Bimod (Mon.mk B) (Mon.mk B))
    (a : 𝟙_ C ⟶ B) (x : 𝟙_ C ⟶ P.X) :
    (Submodule.Quotient.mk (pair x a ≫ P.actRight) :
      traceSpace B p P.actLeft P.actRight) = Submodule.Quotient.mk (pair a x ≫ P.actLeft) := by
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨pair x a, ?_⟩
  change pair x a ≫ P.actRight - p.rot P.X B (pair x a) ≫ P.actLeft = _
  rw [p.onPair]

/-- The unit insertion in (3.1) commutes with maps of the middle object. -/
theorem trace_free_natural {V W : C} (f : V ⟶ W) (x : 𝟙_ C ⟶ B ⊗ V) :
    (traceFunctor B p).map ((freeBimodFunctor B).map f)
      ((traceFunctor_free B p V).symm x) =
        (traceFunctor_free B p W).symm (x ≫ B ◁ f) := by
  change (Submodule.Quotient.mk ((x ≫ insert B _) ≫ ((freeBimodFunctor B).map f).hom) :
    traceSpace B p (freeBimod B W).actLeft (freeBimod B W).actRight) =
      Submodule.Quotient.mk ((x ≫ B ◁ f) ≫ insert B _)
  rw [freeBimodFunctor_map, Category.assoc, insert_natural, Category.assoc]

attribute [local instance] bimodPreadditive

theorem trace_additive [MonoidalPreadditive C] : (traceFunctor B p).Additive where
  map_add {P Q} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective
      (LinearMap.range (traceRelation B p P.actLeft P.actRight)) a
    change (Submodule.Quotient.mk (x ≫ (f.hom + g.hom)) :
      traceSpace B p Q.actLeft Q.actRight) =
        Submodule.Quotient.mk (x ≫ f.hom) + Submodule.Quotient.mk (x ≫ g.hom)
    rw [Preadditive.comp_add]
    rfl

end Trace

variable [Abelian C] [MonoidalPreadditive C] [Linear k C] (p : Rotation k C)
    [PreservesFiniteColimits (tensorLeft B)] [PreservesFiniteColimits (tensorRight B)]
    [Projective (𝟙_ C)]

attribute [local instance] bimodAbelian trace_additive

/-- The functor defined by the two trace relations preserves finite colimits. -/
theorem trace_rightExact : PreservesFiniteColimits (traceFunctor B p) := by
  apply ((Functor.preservesFiniteColimits_tfae (traceFunctor B p)).out 1 4).mp
  intro S hs
  have he := (bimod_shortExact_iff _ _ S).mp hs
  let : Epi S.g.hom := he.epi_g
  let : Epi (S.g.hom ▷ B) := inferInstanceAs (Epi ((tensorRight B).map S.g.hom))
  constructor
  · apply (ShortComplex.moduleCat_exact_iff_ker_sub_range _).mpr
    intro a ha
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective
      (LinearMap.range (traceRelation B p S.X₂.actLeft S.X₂.actRight)) a
    change (Submodule.Quotient.mk (x ≫ S.g.hom) : traceSpace B p S.X₃.actLeft S.X₃.actRight) = 0 at ha
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp ha
    let t := Projective.factorThru z (S.g.hom ▷ B)
    let y := traceRelation B p S.X₂.actLeft S.X₂.actRight t
    have hy : (x - y) ≫ S.g.hom = 0 := by
      unfold y t
      rw [Preadditive.sub_comp, traceRelation_map, Projective.factorThru_comp, hz, sub_self]
    let u := he.exact.liftFromProjective (x - y) hy
    have hu : u ≫ S.f.hom = x - y := he.exact.liftFromProjective_comp _ _
    refine ⟨Submodule.Quotient.mk u, ?_⟩
    change (Submodule.Quotient.mk (u ≫ S.f.hom) :
      traceSpace B p S.X₂.actLeft S.X₂.actRight) = Submodule.Quotient.mk x
    symm
    apply (Submodule.Quotient.eq _).mpr
    rw [hu, sub_sub_cancel]
    exact ⟨t, rfl⟩
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro a
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective
      (LinearMap.range (traceRelation B p S.X₃.actLeft S.X₃.actRight)) a
    refine ⟨Submodule.Quotient.mk (Projective.factorThru x S.g.hom), ?_⟩
    change (Submodule.Quotient.mk (Projective.factorThru x S.g.hom ≫ S.g.hom) :
      traceSpace B p S.X₃.actLeft S.X₃.actRight) = Submodule.Quotient.mk x
    rw [Projective.factorThru_comp]

end CatLib.Frobenius.Hochschild.Rotation

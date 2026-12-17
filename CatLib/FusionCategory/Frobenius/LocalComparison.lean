/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:56:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ClearComparison
public import CatLib.FusionCategory.Frobenius.BarScalars

/-! # Local comparison to a two-sided bar resolution

A local splitting and termwise local lifting in the auxiliary complex
force the image of its trace to contain a scalar multiple of every
invariant Hochschild class. The scalar is uniform in a fixed degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [BraidedCategory C] [IsCommMonObj B] [Abelian C] [MonoidalPreadditive C]
    {k : Type*} [Field k] [Linear k C] (p : Rotation k C)
    [PreservesFiniteColimits (tensorLeft B)] [PreservesFiniteColimits (tensorRight B)]
attribute [local instance] bimodAbelian Rotation.trace_additive
local notation "D" => Bimod (Mon.mk B) (Mon.mk B)
local notation "M" => Bimod.regular (Mon.mk B)
local notation "T" => Rotation.traceFunctor B p

/-- Trace of a comparison, in the invariant tensor coordinates. -/
def traceComparison (G : ChainComplex D ℕ) (j : G ⟶ complex B M) :
    ((T).mapHomologicalComplex _).obj G ⟶ invariantComplex B p M :=
  ((T).mapHomologicalComplex _).map j ≫ (comparison B p M).inv

theorem local_factor [HasProjectiveResolutions D]
    (proj : ∀ n, Projective (middle B n))
    {S : Type*} [Monoid S] (σ : S → (𝟭 D ⟶ 𝟭 D))
    (hone : ∀ Z, (σ 1).app Z = 𝟙 Z)
    (hmul : ∀ s t Z, (σ (s*t)).app Z = (σ s).app Z ≫ (σ t).app Z)
    (a : S → (𝟙_ C ⟶ B)) (ha : ∀ s, (σ s).app M = Invariant.leftEnd B M (a s))
    (P : ProjectiveResolution M) (G : ChainComplex D ℕ)
    {U : D} (ε : G.X 0 ⟶ U) [Epi ε] (ex : LocalExactFor σ P G ε)
    (j : G ⟶ complex B M) (m : U ⟶ M) (hj : j.f 0 ≫ d B M 0 = ε ≫ m)
    (split : ∃ (s : S) (v : M ⟶ U), v ≫ m = (σ s).app M)
    (n : ℕ) :
    ∃ (s : S) (u : (invariantComplex B p M).homology n ⟶
      (((T).mapHomologicalComplex _).obj G).homology n),
      homologyMap (coefficient B p M (a s)) n =
        u ≫ homologyMap (traceComparison B p G j) n := by
  let Q := resolution B proj
  have h : j.f 0 ≫ Q.π.f 0 = ε ≫ m := by
    simpa [Q, resolution] using hj
  obtain ⟨s,u,hu⟩ := clear_derived σ P G ε hone hmul ex Q j m h split T n
  rw [ha] at hu
  let e := derivedIso B p proj n
  let E := Q.isoLeftDerivedObj T n
  let i := (homologyFunctor (ModuleCat k) _ n).mapIso (comparison B p M)
  let f := homologyMap (coefficient B p M (a s)) n
  let v := homologyMap (((T).mapHomologicalComplex _).map j) n
  have eq : f ≫ e.hom = e.hom ≫ ((T).leftDerived n).map (Invariant.leftEnd B M (a s)) :=
    coefficient_natural B p proj (a s) n
  refine ⟨s,e.hom ≫ u,?_⟩
  rw [traceComparison, homologyMap_comp]
  change f = (e.hom ≫ u) ≫ v ≫ i.inv
  have hi : e.inv = E.hom ≫ i.inv := rfl
  calc
    f = (f ≫ e.hom) ≫ e.inv := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by
      rw [eq, hi, Category.assoc, ← Category.assoc _ E.hom, hu, Category.assoc, Category.assoc]
      rfl

end CatLib.Frobenius.Hochschild.Bar

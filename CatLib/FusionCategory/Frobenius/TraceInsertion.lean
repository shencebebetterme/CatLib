/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:57:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarComparison
public import CatLib.FusionCategory.Frobenius.LocalComparison

/-! # Recognizing the trace of insertion in degree three

It suffices to identify ordinary chain coordinates at the middle term
and check that cycles go to ordinary cycles. There is no need to choose
a simultaneous identification of all the homology groups.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k]

theorem image_of_cycles {S W T : ShortComplex (ModuleCat k)} (t : S ⟶ T) (f : W ⟶ T)
    (ins : ∀ x : S.X₂, S.g x = 0 → ∃ y : W.X₂, W.g y = 0 ∧ t.τ₂ x = f.τ₂ y)
    (z : S.homology) :
    ShortComplex.homologyMap t z ∈ LinearMap.range (ShortComplex.homologyMap f).hom := by
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance z
  have hx : S.g (S.iCycles x) = 0 := by rw [← ModuleCat.comp_apply, S.iCycles_g]; rfl
  obtain ⟨y,hy,e⟩ := ins _ hx
  refine ⟨cycleClass W y hy, ?_⟩
  apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
  change T.homologyι (ShortComplex.homologyMap f (W.homologyπ _)) = _
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ShortComplex.π_homologyMap_ι,
    ← ModuleCat.comp_apply (ShortComplex.homologyMap t) T.homologyι,
    ← ModuleCat.comp_apply S.homologyπ, ShortComplex.π_homologyMap_ι,
    ModuleCat.comp_apply, ← ModuleCat.comp_apply W.moduleCatCyclesIso.inv W.iCycles,
    ShortComplex.moduleCatCyclesIso_inv_iCycles]
  change T.pOpcycles (f.τ₂ y) = T.pOpcycles (t.τ₂ (S.iCycles x))
  rw [e]

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [Abelian C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] (p : Rotation k C)
local notation "P" => Bimod.regular (Mon.mk B)
local notation "K" => invariantComplex B p P

theorem insertion_image {L : ChainComplex (ModuleCat k) ℕ} (t : L ⟶ K)
    (ins : ∀ x : L.X 3, L.d 3 2 x = 0 → ∃ y : OrdinaryThree B k,
      ordinaryThree B k y = 0 ∧ t.f 3 x = compareThree B k y)
    (z : L.homology 3) : homologyMap t 3 z ∈ LinearMap.range (mapThree B p).hom := by
  let e := (K).homologyIsoSc' 4 3 2 (by simp) (by simp)
  let j := (K).isoSc' 4 3 2 (by simp) (by simp)
  let v := (shortComplexFunctor _ _ 3).map t
  have hi (x : (L.sc 3).X₂) (hx : (L.sc 3).g x = 0) :
      ∃ y : (ordinaryWindow B k).X₂, (ordinaryWindow B k).g y = 0 ∧
        (v ≫ j.hom).τ₂ x = (compareWindow B p).τ₂ y := by
    have hz : L.d 3 2 x = 0 := by
      change L.d 3 ((ComplexShape.down ℕ).next (2+1)) x = 0 at hx
      rwa [ChainComplex.next_nat_succ] at hx
    obtain ⟨y,hy,h⟩ := ins _ hz
    refine ⟨y,hy,?_⟩
    change (t.f 3 ≫ 𝟙 _) x = _
    rw [Category.comp_id]
    exact h
  obtain ⟨y,hy⟩ := image_of_cycles (v ≫ j.hom) (compareWindow B p) hi z
  rw [ShortComplex.homologyMap_comp] at hy
  refine ⟨y, ?_⟩
  change e.inv (ShortComplex.homologyMap (compareWindow B p) y) = _
  rw [show ShortComplex.homologyMap (compareWindow B p) y = e.hom (homologyMap t 3 z)
    from hy, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]

variable [BraidedCategory C] [IsCommMonObj B]
    [PreservesFiniteColimits (tensorLeft B)] [PreservesFiniteColimits (tensorRight B)]
attribute [local instance] bimodAbelian Rotation.trace_additive
local notation "D" => Bimod (Mon.mk B) (Mon.mk B)
local notation "T" => Rotation.traceFunctor B p

/-- The trace comparison is given by ordinary insertion on three-cycles. -/
def Inserts (G : ChainComplex D ℕ) (j : G ⟶ complex B P) : Prop :=
  let L := ((T).mapHomologicalComplex _).obj G
  ∀ x : L.X 3, L.d 3 2 x = 0 → ∃ y : OrdinaryThree B k,
    ordinaryThree B k y = 0 ∧ (traceComparison B p G j).f 3 x = compareThree B k y

/-- Obtain ordinary lifts of all third classes after a common scalar. -/
theorem local_factor_image [HasProjectiveResolutions D]
    (proj : ∀ n, Projective (middle B n))
    {S : Type*} [Monoid S] (σ : S → (𝟭 D ⟶ 𝟭 D))
    (hone : ∀ Z, (σ 1).app Z = 𝟙 Z)
    (hmul : ∀ s t Z, (σ (s*t)).app Z = (σ s).app Z ≫ (σ t).app Z)
    (a : S → (𝟙_ C ⟶ B)) (ha : ∀ s, (σ s).app P = Invariant.leftEnd B P (a s))
    (A : ProjectiveResolution P) (G : ChainComplex D ℕ)
    {U : D} (ε : G.X 0 ⟶ U) [Epi ε] (ex : LocalExactFor σ A G ε)
    (j : G ⟶ complex B P) (m : U ⟶ P) (hj : j.f 0 ≫ d B P 0 = ε ≫ m)
    (split : ∃ (s : S) (v : P ⟶ U), v ≫ m = (σ s).app P)
    (ins : Inserts B p G j) :
    ∃ s : S, ∀ z : (K).homology 3, homologyMap (coefficient B p P (a s)) 3 z ∈
      LinearMap.range (mapThree B p).hom := by
  obtain ⟨s,u,h⟩ := local_factor B p proj σ hone hmul a ha A G ε ex j m hj split 3
  refine ⟨s,fun z => ?_⟩
  rw [h, ModuleCat.comp_apply]
  exact insertion_image B p (traceComparison B p G j) ins (u z)

end CatLib.Frobenius.Hochschild.Bar

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:07:25 +08:00
-/
import CatLib.FusionCategory.Frobenius.CenteredAction
import integrations.gln.LocalFrobenius
import Lean.Util.CollectAxioms

/-! # From a profinite marking to a tame tower of the triply punctured line -/

noncomputable section
namespace CatLib.Frobenius.Gln.Tripod
open Function Set PadicSections PadicSections.GrothendieckTeichmullerTheory
open External.Companion External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000


local instance scalarTower : Rational.Over ℚ := Rational.rational_over
local instance algebraic : Algebra.IsAlgebraic (Base Qb tt) RatFuncClosure₂ := Rational.algebraic ℚ
local instance galois : IsGalois (Base Qb tt) RatFuncClosure₂ := Rational.galois ℚ

abbrev Geom := Γ Qb tt
abbrev Map := GeometricGaloisGroup₂ →ₜ* F2

def geo : Geom →* GeometricGaloisGroup₂ :=
  (Rational.includeGeo ℚ).codRestrict GeometricGaloisGroup₂
    fun g => (Rational.image ℚ _).mp ⟨g,rfl⟩

theorem geo_continuous : Continuous geo := (Rational.includeGeo_continuous ℚ).subtype_mk _

theorem geo_onto : Surjective geo := by
  intro g
  obtain ⟨d,e⟩ := (Rational.image ℚ g.val).mpr g.property
  exact ⟨d,Subtype.ext e⟩

theorem geo_injective : Injective geo :=
  fun _ _ e => Rational.includeGeo_injective ℚ (congrArg Subtype.val e)

theorem inertia_iff (V : ValuationSubring RatFuncClosure₂) (g : Geom) :
    geo g ∈ Ine V ↔ g ∈ Axis.stabilizing (Base Qb tt) V :=
  ⟨fun h => ⟨stable_of_inert (g := g.toRingEquiv) h,h⟩,fun h => h.2⟩

variable {π : Map} {j : Qb →+* ℂ} {p : ℕ}

def mark (π : Map) : Geom →* F2 := π.toMonoidHom.comp geo

theorem continuous_mark (π : Map) : Continuous (mark π) := π.continuous.comp geo_continuous

theorem onto (h : Mark j π) : Surjective (mark π) := h.onto.comp geo_onto

theorem tame (h : Mark j π) : TameKernel p (mark π) (outside Qb tt) := by
  let D := ⋃ V ∈ {V : ValuationSubring RatFuncClosure₂ | Geo V ∧ V.valuation tt = 1 ∧
    V.valuation (1-tt) = 1}, Ine V
  have mem (g : Geom) : geo g ∈ D ↔ g ∈ outside Qb tt := by
    simp only [D,mem_iUnion,mem_ofPred_eq,exists_prop,inertia_iff]
    constructor
    · rintro ⟨V,⟨a,b,c⟩,u⟩
      exact ⟨V,a,b,c,u⟩
    rintro ⟨V,a,b,c,u⟩
    exact ⟨V,⟨a,b,c⟩,u⟩
  have k (g : Geom) : mark π g = 1 ↔ geo g ∈ (Subgroup.closure D).topologicalClosure := by
    change geo g ∈ π.toMonoidHom.ker ↔ _
    rw [h.ker]
    rfl
  refine TameKernel.of_generators (fun g r => (k g).mpr
    ((Subgroup.closure D).le_topologicalClosure (Subgroup.subset_closure ((mem g).mpr r)))) ?_
  let U := (Subgroup.normalClosure (outside Qb tt)).topologicalClosure
  have cl : IsClosed (U.map geo : Set GeometricGaloisGroup₂) := by
    have : CompactSpace Geom := geometric_compact
    exact ((Subgroup.isClosed_topologicalClosure _).isCompact.image geo_continuous).isClosed
  have le : (Subgroup.closure D).topologicalClosure ≤ U.map geo := by
    apply Subgroup.topologicalClosure_minimal _ _ cl
    apply (Subgroup.closure_le _).mpr
    intro x
    obtain ⟨g,rfl⟩ := geo_onto x
    exact fun m => ⟨g,(Subgroup.normalClosure _).le_topologicalClosure
      (Subgroup.subset_normalClosure ((mem g).mp m)),rfl⟩
  intro g e
  obtain ⟨u,a,b⟩ := le ((k g).mp e)
  exact geo_injective b ▸ (show u ∈ U from a)

abbrev P (p : ℕ) := primeToGroup F2 p
abbrev proj (p : ℕ) : F2 →* P p := primeToMap F2 p
def map (π : Map) (p : ℕ) := (proj p).comp (mark π)

theorem tower (h : Mark j π) (hp : p.Prime) : Tower p (map π p) := by
  have : CompactSpace Geom := geometric_compact
  have : T2Space Geom := krullTopology_t2
  exact ⟨hp,primeToGroup_away hp,primeToMap_continuous.comp (continuous_mark _),
    primeToMap_surjective.comp (onto h),(tame h).postcompose hp (continuous_mark _)
      (onto h) (primeToMap_covers hp) primeToMap_continuous,
    FreeGroup (Fin 2),inferInstance,inferInstance,(proj p).comp Hat.of,
    primeToMap_surjective.denseRange.comp Hat.dense primeToMap_continuous⟩

end CatLib.Frobenius.Gln.Tripod

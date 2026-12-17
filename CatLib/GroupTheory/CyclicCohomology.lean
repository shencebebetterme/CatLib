/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:29:25 +08:00
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Integral cohomology of a finite cyclic group (EGNO 1.7.4)

For the trivial representation on ℤ the periodic resolution gives alternating
differentials 0 and multiplication by the order of the group. Its cohomology
is ℤ in degree zero, zero in odd degrees and ℤ/n in positive even degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Rep.FiniteCyclicGroup

universe u

/-- EGNO 1.7.1. The fourth differential in EGNO starts at cochains of degree three. -/
theorem fourthDifferential {R G : Type u} [CommRing R] [Group G] (A : Rep R G)
    (f : G → G → G → A) (g h k l : G) :
    inhomogeneousCochains.d A 3 (fun p => f (p 0) (p 1) (p 2)) ![g,h,k,l] =
      A.ρ g (f h k l) - f (g*h) k l + f g (h*k) l - f g h (k*l) + f g h k := by
  change (inhomogeneousCochains.d A 3).hom _ _ = _
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_four]
  change A.ρ g (f h k l) + ((-1 : R)^1 • f (g*h) k l +
    (-1 : R)^2 • f g (h*k) l + (-1 : R)^3 • f g h (k*l) +
    (-1 : R)^4 • f g h k) = _
  simp [pow_succ]
  abel

namespace CyclicCohomology

/-- Degree zero for trivial integral coefficients, with no cyclicity assumption. -/
def zeroIso (G : Type) [Group G] :
    groupCohomology (Rep.trivial ℤ G ℤ) 0 ≅ ModuleCat.of ℤ ℤ :=
  groupCohomology.H0IsoOfIsTrivial _

variable (G : Type) [CommGroup G] [Fintype G]
local notation "Z" => Rep.trivial ℤ G ℤ

/-- The norm for the trivial integral action is multiplication by the group order. -/
theorem norm_apply (x : ℤ) :
    (Z).norm.asHom.hom.toLinearMap x = (Fintype.card G : ℤ) * x := by
  change (Representation.trivial ℤ G ℤ).norm x = _
  simp [Representation.norm, LinearMap.sum_apply]

variable [IsCyclic G]

set_option backward.isDefEq.respectTransparency false in
/-- Odd cohomology vanishes since the integral norm is injective. -/
theorem odd (i : ℕ) (hi : Odd i) : IsZero (groupCohomology Z i) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := G)
  have hs := (ModuleCat.epi_iff_surjective (groupCohomologyπOdd Z g hg i hi)).mp
    (by unfold groupCohomologyπOdd; infer_instance)
  have hz (x : groupCohomology Z i) : x = 0 := by
    obtain ⟨a,rfl⟩ := hs x
    rw [groupCohomologyπOdd_eq_zero_iff]
    have h : (Fintype.card G : ℤ) * (a.val : ℤ) = 0 := by
      rw [← norm_apply G]
      exact a.property
    have ha : (a.val : ℤ) = 0 :=
      (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
    rw [ha]
    exact Submodule.zero_mem _
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => (hz x).trans (hz y).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- In positive even degrees the map ℤ → Hⁱ is surjective with kernel nℤ. -/
theorem even_presentation (i : ℕ) [NeZero i] (hi : Even i) :
    ∃ q : ℤ →ₗ[ℤ] groupCohomology Z i, Function.Surjective q ∧
      ∀ x, q x = 0 ↔ (Fintype.card G : ℤ) ∣ x := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := G)
  let ι := LinearMap.codRestrict
    (LinearMap.ker ((Z).applyAsHom g - 𝟙 Z).hom.toLinearMap) (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
    (fun x => by simp [Rep.sub_hom, Rep.applyAsHom])
  let π := groupCohomologyπEven Z g hg i hi
  refine ⟨π.hom.comp ι, ?_, fun x => ?_⟩
  · intro y
    obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective π).mp
      (by unfold π groupCohomologyπEven; infer_instance) y
    exact ⟨a.val,rfl⟩
  · change groupCohomologyπEven Z g hg i hi (ι x) = 0 ↔ _
    rw [groupCohomologyπEven_eq_zero_iff, LinearMap.mem_range]
    change (∃ y : ℤ, (Z).norm.asHom.hom.toLinearMap y = x) ↔ _
    simp_rw [norm_apply G]
    exact ⟨fun ⟨y,h⟩ => ⟨y,h.symm⟩, fun ⟨y,h⟩ => ⟨y,h.symm⟩⟩

/-- EGNO Example 1.7.4. For positive even i, Hⁱ(G,ℤ) ≅ ℤ/n as ℤ-modules. -/
def evenIso (i : ℕ) [NeZero i] (hi : Even i) :
    groupCohomology Z i ≅ ModuleCat.of ℤ (ZMod (Fintype.card G)) := by
  let q := (even_presentation G i hi).choose
  have hq := (even_presentation G i hi).choose_spec
  let p := (Int.castAddHom (ZMod (Fintype.card G))).toIntLinearMap
  have hker : LinearMap.ker q = LinearMap.ker p := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hq.2]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd x _).symm
  exact ((q.quotKerEquivOfSurjective hq.1).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    p.quotKerEquivOfSurjective ZMod.intCast_surjective).toModuleIso

section ZMod
variable (n : ℕ) [NeZero n]

/-- Positive even cohomology for G = ℤ/n. -/
def evenZModIso (i : ℕ) [NeZero i] (hi : Even i) :
    groupCohomology (Rep.trivial ℤ (Multiplicative (ZMod n)) ℤ) i ≅ ModuleCat.of ℤ (ZMod n) := by
  have h : Fintype.card (Multiplicative (ZMod n)) = n :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card n)
  exact evenIso (Multiplicative (ZMod n)) i hi ≪≫
    eqToIso (congrArg (fun m => ModuleCat.of ℤ (ZMod m)) h)

/-- Odd cohomology for G = ℤ/n. -/
theorem oddZMod (i : ℕ) (hi : Odd i) :
    IsZero (groupCohomology (Rep.trivial ℤ (Multiplicative (ZMod n)) ℤ) i) :=
  odd (Multiplicative (ZMod n)) i hi

end ZMod
end CyclicCohomology
end CatLib

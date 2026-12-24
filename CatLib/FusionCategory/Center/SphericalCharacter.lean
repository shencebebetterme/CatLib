/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:26:30 +08:00
-/
module

public import CatLib.FusionCategory.Center.SphericalMoment
public import CatLib.FusionCategory.Center.CentralOrthogonality

/-! # One-dimensional spherical moments

Etingof, Nikshych and Ostrik, Corollary 4.5. The characters can be
chosen independently. Existence of a full family of characters, hence
commutativity of the fusion ring, is not needed here.
-/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCharacter
open CategoryTheory MonoidalCategory Semisimple InducedUnit GrothendieckRing FusionCenter
open PiTensorProduct
open scoped Classical ComplexOrder TensorProduct
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {J : Type*} {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "K" => GrothendieckRing C
local notation "L" => SimpleClass (Center C)
local notation "G" => (∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)

include hs in
theorem exists_line (χ : K →+* ℂ) : ∃ b, Line p b χ := by
  let : Finite L := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite L
  exact line_of_character p hs χ

def centralClass (hs : p.IsSpherical) (χ : K →+* ℂ) : L := (exists_line p hs χ).choose

theorem line (χ : K →+* ℂ) : Line p (centralClass p hs χ) χ := (exists_line p hs χ).choose_spec

def centralObject (hs : p.IsSpherical) (χ : K →+* ℂ) : Center C := (centralClass p hs χ).rep

theorem normalized (χ : K →+* ℂ) :
    ∃ (u : 𝟙_ C ⟶ (centralObject p hs χ).1) (f : (centralObject p hs χ).1 ⟶ 𝟙_ C),
      pair u f = 1 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let Z := centralObject p hs χ
  obtain ⟨s,ns⟩ := (line p hs χ).vector
  let e := (functionalEquiv Z).trans (simplePairingEquiv ℂ (𝟙_ C) Z.1)
  have t : e s ≠ 0 := (map_ne_zero_iff e e.injective).mpr ns
  obtain ⟨u,hu⟩ : ∃ u, e s u ≠ 0 := by
    by_contra! h
    exact t (LinearMap.ext h)
  refine ⟨u,(e s u)⁻¹ • functionalEquiv Z s,?_⟩
  rw [map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ hu

theorem central_nontrivial (χ : K →+* ℂ) : Nontrivial (𝟙_ C ⟶ (centralObject p hs χ).1) := by
  obtain ⟨u,f,h⟩ := normalized p hs χ
  refine ⟨u,0,fun e => ?_⟩
  rw [e,← vectorEquiv_apply,map_zero,LinearMap.zero_apply] at h
  exact zero_ne_one h

theorem coefficient_eq (χ : K →+* ℂ) {u : 𝟙_ C ⟶ (centralObject p hs χ).1}
    {f : (centralObject p hs χ).1 ⟶ 𝟙_ C} (h : pair u f = 1) (X : C) :
    coefficient p (centralObject p hs χ) u f X = χ (of X) := by
  rw [← coefficient_action]
  have e : ∀ s, transferRepresentation p (centralObject p hs χ) (of X) s = χ (of X) • s :=
    (line p hs χ).act _
  rw [e,map_smul,coefficientDual,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,h,smul_eq_mul,mul_one]

variable [Fintype J]

/-- The invariant `Iₙ`, using an arbitrary finite indexing type. -/
def invariant (χ : J → K →+* ℂ) : ℂ :=
  ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 *
      ∏ j, χ j (of i.rep) / pivotalDimension ℂ p i.rep

theorem invariant_pairing (χ : J → K →+* ℂ) (l : List J) (nd : l.Nodup) (all : ∀ j, j ∈ l)
    (u : ∀ j, 𝟙_ C ⟶ (centralObject p hs (χ j)).1)
    (f : ∀ j, (centralObject p hs (χ j)).1 ⟶ 𝟙_ C) (h : ∀ j, pair (u j) (f j) = 1) :
    invariant p χ =
      G * pair (centralVectors (fun j => centralObject p hs (χ j)) l nd all (tprod ℂ u))
        (centralFunctionals (fun j => centralObject p hs (χ j)) l nd all (tprod ℂ f)) := by
  rw [← spherical_moment _ _ _ _ p hs]
  simp only [invariant,coefficient_eq p hs _ (h _)]

end CatLib.SphericalCharacter

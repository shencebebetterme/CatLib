/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:38:29 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Annihilator
public import CatLib.FusionCategory.Center.TransferCoordinates
public import CatLib.FusionCategory.NearIntegral.FourConstituents

/-! # The two lines supported at the exceptional object -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

local notation "U" => centralInductionObj ℂ (𝟙_ C)

local notation "K" => GrothendieckRing C
local notation "V" => averageUnit (C:=C)
local notation "S" => inducedUnitSupport (C:=C)


include h in
omit [Fintype (SimpleClass (Center C))] in
theorem exceptional_character (χ : K →+* ℂ) (ne : χ (of ρ.rep) ≠ 0) :
    (∀ i : I, i ≠ ρ → χ (of i.rep) = (n i : ℂ)) ∧
    χ (of ρ.rep) ^ 2 = (N : ℂ) + κ * χ (of ρ.rep) := by
  have ev (i : I) (hi : i ≠ ρ) : χ (of i.rep) = (fusionFPDim ℂ i.rep : ℂ) := by
    apply mul_right_cancel₀ ne
    rw [← map_mul,← of_tensor,of_eq_sum_simples ℂ,map_sum,sum_eq_single ρ]
    · change χ ((fusionMultiplicity ℂ i.rep ρ.rep ρ.rep : ℤ) • of ρ.rep) = _
      rw [h.fusion_natural hi,Complex.ofReal_natCast,zsmul_eq_mul,map_mul,map_intCast,Int.cast_natCast]
    · intro j _ hj
      change χ ((fusionMultiplicity ℂ i.rep ρ.rep j.rep : ℤ) • of j.rep) = _
      simp [h.no_other_constituent hi hj]
    · exact fun hn => (hn (Finset.mem_univ ρ)).elim
  refine ⟨fun i hi => by rw [ev _ hi,h.fusion_natural hi,Complex.ofReal_natCast,Int.cast_natCast],?_⟩
  rw [sq,← map_mul,← of_tensor,of_eq_sum_simples ℂ,map_sum]
  simpa only [zsmul_eq_mul,map_mul,map_intCast,map_natCast,Int.cast_natCast,fusionMultiplicity] using
    h.square_sum (fun i => χ (of i.rep)) ev

/-- Together the two exceptional lines contribute one copy of the ordinary
dimension character to the normalized trace. -/
structure ExceptionalPair where
  a : L
  b : L
  φ : K →+* ℂ
  ψ : K →+* ℂ
  left : Line p a φ
  right : Line p b ψ
  ne : a ≠ b
  first : φ (of ρ.rep) ≠ 0
  second : ψ (of ρ.rep) ≠ 0
  agree : ∀ i : I, i ≠ ρ → φ (of i.rep) = (n i : ℂ) ∧ ψ (of i.rep) = (n i : ℂ)
  total : (N : ℂ) * (pivotalDimension ℂ p a.rep.1 + pivotalDimension ℂ p b.rep.1) = G
  exhaust : ∀ (j : L) (χ : K →+* ℂ), Line p j χ → j ≠ a → j ≠ b → χ (of ρ.rep) = 0

include h in
theorem exceptional_pair (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    Nonempty (ExceptionalPair (ρ:=ρ) p) := by
  obtain ⟨σ,ne,swap⟩ := h.swap_roots p irr
  let φ := pivotalCharacter p
  let ψ := σ.toRingEquiv.toRingHom.comp φ
  obtain ⟨a,l⟩ := line_of_character p hs φ
  obtain ⟨b,r⟩ := line_of_character p hs ψ
  have tx : φ (of ρ.rep) = x := pivotalCharacter_of _ _
  have ty : ψ (of ρ.rep) = σ x := congrArg σ tx
  have nx : x ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := ρ.rep) (p.iso.app ρ.rep)
  have ny := (_root_.map_ne_zero σ).mpr nx
  have f := h.exceptional_character φ (tx.trans_ne nx)
  have g := h.exceptional_character ψ (ty.trans_ne ny)
  refine ⟨⟨a,b,φ,ψ,l,r,?_,tx.trans_ne nx,ty.trans_ne ny,fun i hi => ⟨f.1 i hi,g.1 i hi⟩,?_,?_⟩⟩
  · intro e
    subst b
    exact ne (ty.symm.trans ((DFunLike.congr_fun (r.unique l) _).trans tx))
  · have u : φ V = G := by
      rw [averageUnit_eq_sum,map_sum]
      apply sum_congr rfl
      intro i _
      have d : pivotalDimension ℂ p (i.repᘁ : C) = pivotalDimension ℂ p i.rep :=
        congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (hs i.rep).symm
      simp only [φ,map_mul,pivotalCharacter_of,d,sq]
    have w : ψ V = σ G := congrArg σ u
    have i := l.value hs
    have j := r.value hs
    rw [u] at i
    rw [w] at j
    have one := mul_left_cancel₀ (sphericalGlobalDimension_ne_zero p hs) (i.trans (mul_one _).symm)
    rw [one]
    have prod : σ x * x = -(N : ℂ) := by linear_combination x * swap - h.pivotal_quadratic p
    apply mul_left_cancel₀ ((_root_.map_ne_zero σ).mpr (sphericalGlobalDimension_ne_zero p hs))
    rw [h.pivotal_global,map_add,map_intCast,map_pow] at j ⊢
    linear_combination (N : ℂ) * j - (σ x * x - (N : ℂ)) * prod
  · intro j χ m ja jb
    by_contra nz
    obtain ⟨ev,eq⟩ := h.exceptional_character χ nz
    have q : χ (of ρ.rep) = x ∨ χ (of ρ.rep) = σ x := by
      rw [← sub_eq_zero,← sub_eq_zero (a:=χ (of ρ.rep)) (b:=σ x),← mul_eq_zero]
      linear_combination eq - h.pivotal_quadratic p - (χ (of ρ.rep) - x) * swap
    have ext (η : K →+* ℂ) (t : χ (of ρ.rep) = η (of ρ.rep))
        (e : ∀ i : I, i ≠ ρ → η (of i.rep) = (n i : ℂ)) : χ = η := by
      suffices χ.toIntLinearMap = η.toIntLinearMap from RingHom.ext fun y => LinearMap.congr_fun this y
      apply (simpleBasis ℂ).ext
      intro i
      rw [simpleBasis_apply]
      by_cases hi : i = ρ
      · subst i; exact t
      exact (ev i hi).trans (e i hi).symm
    rcases q with t|t
    · have e := ext φ (t.trans tx.symm) f.1
      subst χ
      exact ja (m.constituent hs l)
    · have e := ext ψ (t.trans ty.symm) g.1
      subst χ
      exact jb (m.constituent hs r)

end CatLib.IsNearIntegralAt

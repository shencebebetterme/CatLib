/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:25:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.HopfBimoduleSocle
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The pairing at the tensor unit for the Radford comparison

To compute the two sides of (7.64) we will evaluate against projective
objects. The two copies of the regular bimodule in (7.55) are detected by
moving tensor factors across this pairing. Here `D` is the distinguished
object `Xρ` of §6.4, the inverse of the object denoted by `D` on p. 177.
-/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {D : C}

/-- A perfect pairing of maps to the distinguished object with maps
from the unit, natural on projectives. -/
structure Pairing (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    (D : C) where
  form (P : C) [Projective P] : (P ⟶ D) ≃ₗ[k] Module.Dual k (𝟙_ C ⟶ P)
  natural {P Q : C} [Projective P] [Projective Q] (f : P ⟶ Q) (g : Q ⟶ D) (a : 𝟙_ C ⟶ P) :
    form P (f ≫ g) a = form Q g (a ≫ f)

section Cover
variable [Simple D] {Q : C} {p : Q ⟶ D} (hp : IsProjectiveCover p)
  (i : 𝟙_ C ⟶ Q) [Mono i]

include hp i in
/-- A map to the cover vanishing on the top kills all maps from the unit. -/
theorem kills_socle {P : C} [Projective P] (x : P ⟶ Q) (hx : x ≫ p = 0)
    (a : 𝟙_ C ⟶ P) : a ≫ x = 0 := by
  have := RingCategory.simpleUnit (C := C) k
  have := injective_of_projective P
  let b := Injective.factorThru a i
  obtain ⟨r, hr, h⟩ := hp.scalar_top_socle_of_split k i
    (RingCategory.unit_scalars (k := k) (C := C)).surjective (b ≫ x)
  have z : r • p = 0 := by rw [← h, Category.assoc, hx, comp_zero]
  have := hp.epi
  have np : p ≠ 0 := fun e => Simple.not_isZero _ (IsZero.of_epi_eq_zero p e)
  rw [(smul_eq_zero.mp z).resolve_right np, zero_smul, ← Category.assoc] at hr
  rwa [show i ≫ b = a from Injective.comp_factorThru _ _] at hr

include hp i in
/-- Different lifts to the cover induce exactly the same map on the socle. -/
theorem lift_eq {P : C} [Projective P] (x y : P ⟶ Q) (h : x ≫ p = y ≫ p)
    (a : 𝟙_ C ⟶ P) : a ≫ x = a ≫ y := by
  have t := kills_socle (k := k) hp i (x - y) (by rw [Preadditive.sub_comp, h, sub_self]) a
  rwa [Preadditive.comp_sub, sub_eq_zero] at t

variable (ℓ : (𝟙_ C ⟶ Q) ≃ₗ[k] k)

/-- Pair `f` with `a` by lifting `f` along the cover and evaluating on `a`. -/
def coverForm (P : C) [Projective P] :
    (P ⟶ D) →ₗ[k] Module.Dual k (𝟙_ C ⟶ P) := by
  have := hp.epi
  refine {
    toFun := fun f => {
      toFun := fun a => ℓ (a ≫ Projective.factorThru f p)
      map_add' := fun a b => by rw [Preadditive.add_comp, map_add]
      map_smul' := fun r a => by simp [Linear.smul_comp] }
    map_add' := ?_
    map_smul' := ?_ }
  · intro f g
    ext a
    change ℓ (a ≫ Projective.factorThru (f + g) p) =
      ℓ (a ≫ Projective.factorThru f p) + ℓ (a ≫ Projective.factorThru g p)
    rw [← map_add, ← Preadditive.comp_add]
    exact congrArg ℓ (lift_eq hp i _ _ (by simp [Preadditive.add_comp]) a)
  · intro r f
    ext a
    change ℓ (a ≫ Projective.factorThru (r • f) p) = r • ℓ (a ≫ Projective.factorThru f p)
    rw [← map_smul, ← Linear.comp_smul]
    exact congrArg ℓ (lift_eq hp i _ _ (by simp [Linear.smul_comp]) a)

theorem coverForm_injective (P : C) [Projective P] : Function.Injective (coverForm hp i ℓ P) := by
  have := hp.epi
  have := hp.projective
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro f h
  by_contra nf
  have := epi_of_nonzero_to_simple nf
  let s := Projective.factorThru p f
  have z : ℓ ((i ≫ s) ≫ Projective.factorThru f p) = 0 := DFunLike.congr_fun h (i ≫ s)
  rw [Category.assoc, lift_eq hp i _ (𝟙 Q) (by simp [s]) i, Category.comp_id] at z
  have := RingCategory.simpleUnit (C := C) k
  exact Simple.not_isZero _ (IsZero.of_mono_eq_zero i ((map_eq_zero_iff ℓ ℓ.injective).mp z))

end Cover

/-- Upgrade the dimension identity of §6.4 to a natural perfect pairing. -/
def pairing (k : Type*) [Field k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] {D : C} (h : IsDistinguishedObject D) : Pairing k D := by
  apply Classical.choice
  have := h.1
  have := RingCategory.simpleUnit (C := C) k
  obtain ⟨Q, p, hp⟩ := FiniteAbelianCategory.exists_cover (k := k) D
  have := hp.projective
  have := hp.epi
  have d : Module.finrank k (𝟙_ C ⟶ Q) = 1 := by
    rw [← h.finrank_hom k, ← (hp.homToSimpleEquiv k D).finrank_eq]
    exact h.finrank_end k
  obtain ⟨i, ni, _⟩ := finrank_eq_one_iff'.mp d
  have := mono_of_nonzero_from_simple ni
  let ℓ : (𝟙_ C ⟶ Q) ≃ₗ[k] k := LinearEquiv.ofFinrankEq _ _ (d.trans (Module.finrank_self k).symm)
  let φ (P : C) [Projective P] : (P ⟶ D) ≃ₗ[k] Module.Dual k (𝟙_ C ⟶ P) :=
    LinearEquiv.ofBijective (coverForm hp i ℓ P)
      ⟨coverForm_injective hp i ℓ P, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [h.finrank_hom k, Subspace.dual_finrank_eq])).mp (coverForm_injective hp i ℓ P)⟩
  refine ⟨⟨φ, ?_⟩⟩
  intro P R _ _ f g a
  change ℓ (a ≫ Projective.factorThru (f ≫ g) p) = ℓ ((a ≫ f) ≫ Projective.factorThru g p)
  rw [Category.assoc]
  exact congrArg ℓ (lift_eq hp i _ _ (by simp) a)

end CatLib.Radford

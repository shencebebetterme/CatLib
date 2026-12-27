/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:03:34 +08:00
-/
module

public import CatLib.ModularFunctor.CharacteristicSublink
public import CatLib.LinearAlgebra.IntegralForm.BinaryDiagonal
public import CatLib.LinearAlgebra.IntegralForm.PresentationCharacters

/-! # Characteristic degrees of an integral presentation

The binary characteristic equation always has a solution. Mapping a
negative sign to the distinguished involution gives a base point in any
abelian coefficient group. Translation by that solution identifies the
remaining choices with homomorphisms out of the presented group.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.GradedSurgery
open Matrix Finset
open scoped Classical
variable {ι G H : Type*} [Fintype ι] [CommGroup G] [AddCommGroup H]
  {A : Matrix ι ι ℤ} {φ : (ι → ℤ) →+ H} {c : G}

/-- Every symmetric integral matrix admits a characteristic sublink. -/
theorem exists_characteristic_sublink (ha : A.IsSymm) :
    ∃ s, IsCharacteristicSublink A s := by
  let M := A.map (Int.cast : ℤ → ZMod 2)
  have hm : M.IsSymm := ha.map _
  obtain ⟨x, hx⟩ := hm.exists_mulVec_eq_diag
  refine ⟨univ.filter (fun i => x i = 1), fun i => ?_⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  have he := congrFun hx i
  simp only [M, mulVec, dotProduct, Matrix.map_apply, diag_apply] at he
  rw [Int.cast_sum, sum_filter]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) he
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x j) with h|h <;> simp [h]

/-- An arbitrary order-dividing-two coefficient gives a solution. -/
theorem exists_characteristic (ha : A.IsSymm) (hc : c * c = 1) :
    ∃ y, IsCharacteristic A c y := by
  obtain ⟨s, hs⟩ := exists_characteristic_sublink ha
  refine ⟨fun i => if i ∈ s then c else 1, fun i => ?_⟩
  rw [sublink_prod_zpow]
  apply zpow_eq_zpow_iff_modEq.mpr
  have d : orderOf c ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two, hc])
  exact (hs i).of_dvd (by exact_mod_cast d)

/-- The ordinary kernel equation parametrizes homomorphisms from the presented group. -/
def kernelEquiv (ha : A.IsSymm) (hp : A.Presents φ) :
    (H →+ Additive G) ≃ {y : ι → G // IsCharacteristic A 1 y} := by
  let e := (Equiv.refl ι).arrowCongr (Additive.toMul (α := G))
  refine (hp.homEquiv (Additive G)).trans (Equiv.subtypeEquiv e ?_)
  intro y
  unfold IsCharacteristic
  apply forall_congr'
  intro i
  rw [← Additive.toMul.injective.eq_iff (a := ∑ j, A j i • y j)]
  simp only [toMul_sum, toMul_zsmul, toMul_zero, one_zpow, ha.apply i]
  rfl

/-- Multiplication by a characteristic tuple identifies the kernel with its translate. -/
def translationEquiv {z : ι → G} (hz : IsCharacteristic A c z) :
    {y : ι → G // IsCharacteristic A 1 y} ≃ {y : ι → G // IsCharacteristic A c y} := by
  refine Equiv.subtypeEquiv (Equiv.mulRight z) ?_
  intro y
  unfold IsCharacteristic
  apply forall_congr'
  intro i
  change _ ↔ ∏ j, (y * z) j ^ A i j = c ^ A i i
  simp only [Pi.mul_apply, mul_zpow, prod_mul_distrib, hz i, one_zpow,
    mul_eq_right]

/-- The choice of base degree is the only choice needed in the parametrization. -/
def characteristicEquiv (ha : A.IsSymm) (hp : A.Presents φ) {z : ι → G}
    (hz : IsCharacteristic A c z) :
    (H →+ Additive G) ≃ {y : ι → G // IsCharacteristic A c y} :=
  (kernelEquiv ha hp).trans (translationEquiv hz)

/-- The value on a generator is its character multiplied by the base value. -/
theorem characteristicEquiv_apply [DecidableEq ι] (ha : A.IsSymm) (hp : A.Presents φ)
    {z : ι → G} (hz : IsCharacteristic A c z) (f : H →+ Additive G) (i : ι) :
    (characteristicEquiv ha hp hz f).val i = (f (φ (Pi.single i 1))).toMul * z i := by
  change ((hp.homEquiv (Additive G) f).val i).toMul * z i = _
  rw [hp.homEquiv_apply]

/-- Finiteness follows without any rank assumption on the presentation matrix. -/
theorem finite_hom_of_presentation (ha : A.IsSymm) (hp : A.Presents φ) [Finite G] :
    Finite (H →+ Additive G) :=
  Finite.of_equiv _ (kernelEquiv ha hp).symm

/-- Summation over choices of characteristic degrees, based at any solution. -/
theorem sum_characteristic [DecidableEq ι] [Fintype G] [Fintype (H →+ Additive G)]
    (ha : A.IsSymm) (hp : A.Presents φ) {z : ι → G} (hz : IsCharacteristic A c z)
    {k : Type*} [AddCommMonoid k] (F : (ι → G) → k) :
    ∑ y with IsCharacteristic A c y, F y =
      ∑ f : H →+ Additive G, F (fun i => (f (φ (Pi.single i 1))).toMul * z i) := by
  rw [sum_subtype (p := IsCharacteristic A c) (univ.filter (IsCharacteristic A c)) (by simp) F]
  symm
  exact Fintype.sum_equiv (characteristicEquiv ha hp hz) _ _ fun f =>
    congrArg F (funext fun i => (characteristicEquiv_apply ha hp hz f i).symm)

/-- The number of characteristic degrees depends only on the presented group. -/
theorem card_characteristic (ha : A.IsSymm) (hp : A.Presents φ) (hc : c * c = 1) :
    Nat.card {y : ι → G // IsCharacteristic A c y} = Nat.card (H →+ Additive G) := by
  obtain ⟨z, hz⟩ := exists_characteristic ha hc
  exact Nat.card_congr (characteristicEquiv ha hp hz).symm

end CatLib.ModularFunctor.GradedSurgery

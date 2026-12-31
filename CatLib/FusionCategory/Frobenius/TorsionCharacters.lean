/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:05:31 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.PrincipalPhases
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-! # Separation by characters of finite pointwise order

Only finitely many values will be needed in any one representation.
Using the full torsion subgroup keeps the specialization independent
of the choice of generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "K" => PadicAlgCl ℓ
variable {u v : Samples} {f g : ℕ → ℂˣ}

abbrev Roots := CommGroup.torsion ℂˣ

theorem unit_divisible {n : ℕ} (hn : n ≠ 0) (x : ℂˣ) : ∃ y : ℂˣ, y^n = x := by
  obtain ⟨z,t⟩ := IsAlgClosed.exists_pow_nat_eq (x:ℂ) (Nat.pos_of_ne_zero hn)
  have nz : z ≠ 0 := fun e => x.ne_zero (by rw [← t,e,zero_pow hn])
  exact ⟨Units.mk0 z nz,Units.ext (by rw [Units.val_pow_eq_pow_val,Units.val_mk0,t])⟩

theorem roots_divisible {n : ℕ} (hn : n ≠ 0) (x : Roots) : ∃ y : Roots, y^n = x := by
  obtain ⟨z,t⟩ := unit_divisible hn x.val
  have h : IsOfFinOrder (z^n) := t.symm ▸ (show IsOfFinOrder x.val from x.property)
  exact ⟨⟨z,h.of_pow hn⟩,Subtype.ext t⟩

theorem continue_hom {G H T : Type*} [CommGroup G] [CommGroup H] [CommGroup T]
    (d : ∀ {n : ℕ}, n ≠ 0 → ∀ x : T, ∃ y : T, y^n = x)
    {f : G →* H} (i : Injective f) (g : G →* T) :
    ∃ h : H →* T, ∀ x, h (f x) = g x := by
  let : DivisibleBy (Additive T) ℕ :=
    divisibleByOfSMulRightSurj _ _ fun {_} hn x => by
      obtain ⟨y,e⟩ := d hn x.toMul
      exact ⟨.ofMul y,by dsimp only; rw [← ofMul_pow,e]; rfl⟩
  let := AddGroup.divisibleByIntOfDivisibleByNat (Additive T)
  obtain ⟨h,t⟩ := (Module.Baer.of_divisible _).extension_property_addMonoidHom
    (MonoidHom.toAdditive f) (fun a b k => i k) (MonoidHom.toAdditive g)
  exact ⟨MonoidHom.toAdditive.symm h,fun x =>
    congrArg Additive.toMul (DFunLike.congr_fun t (Additive.ofMul x))⟩

def signUnit : Roots := ⟨-1, isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by simp⟩⟩

theorem sign_ne : signUnit ≠ 1 := by
  intro e
  have h : (-1 : ℂ) = 1 := congrArg (fun x : Roots => (x.val : ℂ)) e
  norm_num at h

variable {G : Type*} [CommGroup G] [IsMulTorsionFree G]

theorem character_separates {x : G} (nx : x ≠ 1) :
    ∃ χ : G →* Roots, χ x ≠ 1 := by
  have i : Injective (zpowersHom G x) := by
    intro a b e
    exact Multiplicative.toAdd.injective
      ((injective_zpow_iff_not_isOfFinOrder.mpr (not_isOfFinOrder_of_isMulTorsionFree nx)) e)
  obtain ⟨χ,hχ⟩ := continue_hom roots_divisible i (zpowersHom Roots signUnit)
  have e : χ (x^(1:ℤ)) = signUnit^(1:ℤ) := hχ (.ofAdd 1)
  rw [zpow_one,zpow_one] at e
  exact ⟨χ,e.symm ▸ sign_ne⟩

def evaluate_char (x : G) : (G →* Roots) →* ℂ where
  toFun χ := (χ x).val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem distinct_characters : Injective (evaluate_char (G := G)) := by
  intro x y t
  by_contra ne
  obtain ⟨χ,k⟩ := character_separates (div_ne_one.mpr ne)
  exact k (by rw [map_div,div_eq_one]; exact Subtype.ext (Units.ext (DFunLike.congr_fun t χ)))

theorem independent_characters :
    LinearIndependent ℂ (fun x : G => fun χ : G →* Roots => ((χ x).val : ℂ)) :=
  (linearIndependent_monoidHom (G →* Roots) ℂ).comp _ distinct_characters

instance (κ : ℂ ≃+* PadicAlgCl ℓ) : IsMulTorsionFree (phases κ) := by
  constructor
  intro n hn a b _ e
  apply sample_injective κ
  ext1 j
  apply ((phase κ a).near j).pow_injective ((phase κ b).near j) (Nat.pos_of_ne_zero hn)
  simpa only [map_pow,Pi.pow_apply] using congrFun (congrArg (sample κ) e) j

end CatLib.Frobenius.Growth.Torus

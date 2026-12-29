/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:23:07 +08:00
-/
module

public import CatLib.Classification.RankFive.RepD14.Action
public import CatLib.Models.RepD14.Support

/-! # Orbits of seventh roots for the order-fourteen dihedral rule

The two nontrivial square classes modulo seven give two orbits of
length three. Using exponents modulo fourteen keeps these calculations
in the same coordinates as the quadratic forms in the braided models.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepD14
open LowRankPointed
open CatLib.RepD14 (Root root_ne_zero)
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

abbrev Exponent := {i : ZMod 14 // 7 • i = 0}

def seventh (i : Exponent) : Root := by
  refine ⟨(root i.val : ℂ),?_⟩
  rw [← Units.val_pow_eq_pow_val,← root_nsmul,i.property,root_zero]
  rfl

def roots : Exponent ≃ Root := Equiv.ofBijective seventh (by
  constructor
  · intro i j e
    exact Subtype.ext (root_injective (Units.ext (congrArg (fun z : Root => z.val) e)))
  · intro z
    let u := Units.mk0 z.val (root_ne_zero z)
    have hu : u ^ 7 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact z.property)
    obtain ⟨i,hi⟩ := exists_root (n := 14) u (by rw [show 14 = 7 * 2 by decide,pow_mul,hu,one_pow])
    have h : 7 • i = 0 := root_injective (by rw [root_nsmul,hi,hu,root_zero])
    exact ⟨⟨i,h⟩,Subtype.ext (congrArg Units.val hi)⟩)

def orbit (i : Exponent) : Fin 3 :=
  if i.val = 0 then 0 else if i.val = 2 ∨ i.val = 4 ∨ i.val = 8 then 1 else 2

def representative (t : Fin 3) : Exponent :=
  ⟨(form t).q (Cyclic.gen 7), (by decide +kernel :
    ∀ a, 7 • (form a).q (Cyclic.gen 7) = 0) t⟩

def tensorIndex (z : Root) : Fin 3 := orbit (roots.symm z)

theorem index_representative (t : Fin 3) : tensorIndex (roots (representative t)) = t := by
  rw [tensorIndex,Equiv.symm_apply_apply]
  exact (by decide +kernel : ∀ s, orbit (representative s) = s) t

theorem index_zero (z : Root) : tensorIndex z = 0 ↔ (z : ℂ) = 1 := by
  obtain ⟨i,rfl⟩ := roots.surjective z
  rw [tensorIndex,Equiv.symm_apply_apply]
  change orbit i = 0 ↔ (root i.val : ℂ) = (1 : ℂˣ).val
  rw [← Units.ext_iff,← root_zero (n := 14),root_injective.eq_iff]
  exact (by decide +kernel : ∀ j, orbit j = 0 ↔ j.val = 0) i

theorem index_iff (x y : Root) : tensorIndex x = tensorIndex y ↔ (x : ℂ) = y ∨
    (x : ℂ) = (y : ℂ) ^ 2 ∨ (x : ℂ) = (y : ℂ) ^ 4 := by
  obtain ⟨i,rfl⟩ := roots.surjective x
  obtain ⟨j,rfl⟩ := roots.surjective y
  rw [tensorIndex,tensorIndex,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  change orbit i = orbit j ↔ (root i.val : ℂ) = root j.val ∨
    (root i.val : ℂ) = (root j.val : ℂ) ^ 2 ∨ (root i.val : ℂ) = (root j.val : ℂ) ^ 4
  simp only [← Units.val_pow_eq_pow_val,← Units.ext_iff,← root_nsmul,root_injective.eq_iff]
  exact (by decide +kernel : ∀ a b, orbit a = orbit b ↔ a.val = b.val ∨
    a.val = 2 • b.val ∨ a.val = 4 • b.val) i j

theorem card_orbit (t : Fin 3) :
    Nat.card {i : Exponent // orbit i = t} = if t = 0 then 1 else 3 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases t <;> decide +kernel

end CatLib.RankFive.RepD14

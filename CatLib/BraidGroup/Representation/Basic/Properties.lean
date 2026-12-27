/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, BraidRep.Basic.
Copyright (c) 2026 Ce Shen.
The tensor power comparison generalizes CatLib.TensorCategory.SchurGrowth.
-/
module
public import Mathlib.CategoryTheory.Conj
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import CatLib.TensorCategory.TensorPower
public import CatLib.BraidGroup.Laws

@[expose] public section
open CatLib (tensorPowerObject tensorPowerShift tensorPowerSplit)
/-! # Braid group representations on tensor powers -/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [BraidedCategory C]

/-- The braiding of the first two tensor factors of `X ⊗ (X ⊗ Y)`, as an automorphism. -/
def braidFirst (X Y : C) : Aut (X ⊗ (X ⊗ Y)) :=
  Aut.of ((α_ X X Y).symm ≪≫ whiskerRightIso (β_ X X) Y ≪≫ α_ X X Y)

theorem braidFirst_hom (X Y : C) :
    (braidFirst X Y).asIso.hom = (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom := rfl

/-- The automorphism of `X^{⊗(n+1)}` that braids the tensor factors in positions `i` and `i + 1`
(counted from `0`) by `c_{X,X}` and is the identity on the other factors. -/
def gen (X : C) : (n : ℕ) → Fin n → Aut (tensorPowerObject X (n + 1))
  | 0, i => i.elim0
  | n + 1, i =>
    Fin.cases (braidFirst X (tensorPowerObject X n)) (fun j => Aut.of (whiskerLeftIso X (gen X n j).asIso)) i

theorem braidFirst_comm (X : C) {Y : C} (g : Y ⟶ Y) :
    (braidFirst X Y).asIso.hom ≫ X ◁ X ◁ g = X ◁ X ◁ g ≫ (braidFirst X Y).asIso.hom := by
  simp only [braidFirst_hom, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

/-- The reassociation `(X ⊗ (X ⊗ X)) ⊗ Y ≅ X ⊗ (X ⊗ (X ⊗ Y))`. -/
def reassoc (X Y : C) : (X ⊗ (X ⊗ X)) ⊗ Y ≅ X ⊗ (X ⊗ (X ⊗ Y)) :=
  α_ X (X ⊗ X) Y ≪≫ whiskerLeftIso X (α_ X X Y)

theorem braidFirst_tensor_hom (X Y : C) : (braidFirst X (X ⊗ Y)).asIso.hom =
    (reassoc X Y).inv ≫
      ((α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom) ▷ Y ≫ (reassoc X Y).hom := by
  simp only [braidFirst_hom, reassoc, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

theorem whiskerLeft_braidFirst_hom (X Y : C) : X ◁ (braidFirst X Y).asIso.hom =
    (reassoc X Y).inv ≫ (X ◁ (β_ X X).hom) ▷ Y ≫ (reassoc X Y).hom := by
  simp only [braidFirst_hom, reassoc, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

omit [MonoidalCategory C] [BraidedCategory C] in
theorem conj_braid_rel {A B : C} (φ : A ≅ B) (s t : A ⟶ A) (h : s ≫ t ≫ s = t ≫ s ≫ t) :
    (φ.inv ≫ s ≫ φ.hom) ≫ (φ.inv ≫ t ≫ φ.hom) ≫ (φ.inv ≫ s ≫ φ.hom) =
      (φ.inv ≫ t ≫ φ.hom) ≫ (φ.inv ≫ s ≫ φ.hom) ≫ (φ.inv ≫ t ≫ φ.hom) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h]

/-- The Yang–Baxter equation for the first three tensor factors of `X ⊗ (X ⊗ (X ⊗ Y))`. -/
theorem braidFirst_yang_baxter (X Y : C) :
    (braidFirst X (X ⊗ Y)).asIso.hom ≫ X ◁ (braidFirst X Y).asIso.hom ≫ (braidFirst X (X ⊗ Y)).asIso.hom =
      X ◁ (braidFirst X Y).asIso.hom ≫ (braidFirst X (X ⊗ Y)).asIso.hom ≫ X ◁ (braidFirst X Y).asIso.hom := by
  rw [braidFirst_tensor_hom, whiskerLeft_braidFirst_hom]
  apply conj_braid_rel
  have h := congrArg (fun f => f ▷ Y) (BraidedCategory.yang_baxter X X X)
  simpa only [comp_whiskerRight, Category.assoc] using h

end BraidRep

namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (X : C)
local notation "P" => InvolutiveCrossing.power (tensorRight X) (𝟙_ C)

/-- Identify the left-associated power carrying the action with the
right-associated power in the growth hypothesis. -/
def tensorPowerIso : ∀ d, P d ≅ tensorPowerObject X d
  | 0 => Iso.refl _
  | d+1 => ((tensorPowerIso d) ⊗ᵢ Iso.refl X) ≪≫ β_ (tensorPowerObject X d) X

theorem tensorPowerIso_succ (n : ℕ) :
    (tensorPowerIso X (n+1)).hom = (tensorPowerIso X n).hom ▷ X ≫
      (β_ (tensorPowerObject X n) X).hom := by
  rw [tensorPowerIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id]

private theorem last_first (Y : C) :
    (lastCrossing X Y).hom ≫ (β_ Y X).hom ▷ X ≫ (β_ (X ⊗ Y) X).hom =
      (β_ Y X).hom ▷ X ≫ (β_ (X ⊗ Y) X).hom ≫ (BraidRep.braidFirst X Y).asIso.hom := by
  have t : (β_ Y X).hom ▷ X ≫ (β_ (X ⊗ Y) X).hom =
      (α_ Y X X).hom ≫ (β_ Y (X ⊗ X)).hom ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom := by
    simp only [braiding_tensor_left_hom, braiding_tensor_right_hom, Category.assoc,
      Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((β_ Y X).hom ▷ X), t, lastCrossing, BraidRep.braidFirst_hom]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, braiding_naturality_right_assoc]

/-- A placed crossing in either convention has the same Artin index. -/
theorem tensorPowerIso_crossing (n : ℕ) (i : Fin n) :
    (crossing X (𝟙_ C) (n+1) i).hom ≫ (tensorPowerIso X (n+1)).hom =
      (tensorPowerIso X (n+1)).hom ≫ (BraidRep.gen X n i).asIso.hom := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change (lastCrossing X (P n)).hom ≫ _ =
        _ ≫ (BraidRep.braidFirst X (tensorPowerObject X n)).asIso.hom
      rw [tensorPowerIso_succ, tensorPowerIso_succ, comp_whiskerRight, Category.assoc]
      have e := lastCrossing_natural X (tensorPowerIso X n).hom
      change _ ▷ X ▷ X ≫ _ = _ ≫ _ ▷ X ▷ X at e
      rw [← Category.assoc, ← e, Category.assoc]
      simp only [tensorPowerObject, Category.assoc, last_first]
    | succ i =>
      change (crossing X (𝟙_ C) (n+1) i).hom ▷ X ≫ _ =
        _ ≫ X ◁ (BraidRep.gen X n i).asIso.hom
      rw [tensorPowerIso_succ, ← comp_whiskerRight_assoc, ih, comp_whiskerRight, Category.assoc,
        braiding_naturality_left, Category.assoc]

theorem tensorPowerIso_conj_gen (n : ℕ) (i : Fin n) :
    (BraidRep.gen X n i).asIso.hom = (tensorPowerIso X (n+1)).inv ≫
      (crossing X (𝟙_ C) (n+1) i).hom ≫ (tensorPowerIso X (n+1)).hom :=
  ((Iso.inv_comp_eq _).mpr (tensorPowerIso_crossing X n i)).symm

end CatLib

namespace BraidRep
open CategoryTheory MonoidalCategory CatLib CatLib.ArtinBraid
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Generators braiding disjoint pairs of tensor factors commute (on morphisms). -/
theorem gen_hom_comm (X : C) : ∀ (n : ℕ) (i j : Fin n), (i : ℕ) + 2 ≤ (j : ℕ) →
    (gen X n i).asIso.hom ≫ (gen X n j).asIso.hom = (gen X n j).asIso.hom ≫ (gen X n i).asIso.hom
  | n, i, j, h => by
    rw [tensorPowerIso_conj_gen, tensorPowerIso_conj_gen X n j]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% crossing_distant X (𝟙_ C) (n+1) i j h (by omega)]

/-- Adjacent generators satisfy the braid relation (on morphisms). -/
theorem gen_hom_braid (X : C) : ∀ (n : ℕ) (i j : Fin n), (i : ℕ) + 1 = (j : ℕ) →
    (gen X n i).asIso.hom ≫ (gen X n j).asIso.hom ≫ (gen X n i).asIso.hom =
      (gen X n j).asIso.hom ≫ (gen X n i).asIso.hom ≫ (gen X n j).asIso.hom
  | n, i, j, h => by
    rw [tensorPowerIso_conj_gen, tensorPowerIso_conj_gen X n j]
    apply conj_braid_rel
    rw [← h]
    exact crossing_braid X (𝟙_ C) (n+1) i (by omega)

/-- Generators braiding disjoint pairs of tensor factors commute. -/
theorem gen_comm (X : C) (n : ℕ) (i j : Fin n) (h : (i : ℕ) + 2 ≤ (j : ℕ)) :
    gen X n i * gen X n j = gen X n j * gen X n i :=
  Aut.ext (Iso.ext (gen_hom_comm X n i j h).symm)

/-- Adjacent generators satisfy the braid relation. -/
theorem gen_braid (X : C) (n : ℕ) (i j : Fin n) (h : (i : ℕ) + 1 = (j : ℕ)) :
    gen X n i * gen X n j * gen X n i = gen X n j * gen X n i * gen X n j :=
  Aut.ext <| Iso.ext (by
    change (gen X n i).asIso.hom ≫ (gen X n j).asIso.hom ≫ (gen X n i).asIso.hom =
      (gen X n j).asIso.hom ≫ (gen X n i).asIso.hom ≫ (gen X n j).asIso.hom
    exact gen_hom_braid X n i j h)

/-- The braid group representation attached to an object `X` of a braided monoidal category:
the homomorphism from the braid group `B_n` to the automorphism group of `X^{⊗n}` that sends the
Artin generator `σ_i` to `1^{⊗(i-1)} ⊗ c_{X,X} ⊗ 1^{⊗(n-i-1)}`, the braiding `c_{X,X}` applied to
the `i`-th and `(i+1)`-st tensor factors.

See more: naidu-rowell-finiteness-property p.1
Convention: with factors and generators numbered from 0, `σ i` braids the factors `i`, `i + 1` of the right-bracketed power by `c_{X,X}` (not its inverse); a product of braids acts as the composite, the right factor first. -/
def rep (X : C) : (n : ℕ) → Braid.BraidGroup n →* Aut (tensorPowerObject X n)
  | 0 => 1
  | n + 1 => Braid.BraidGroup.lift (gen X n) (gen_comm X n) (gen_braid X n)

end BraidRep

namespace CatLib
open CategoryTheory MonoidalCategory ArtinBraid
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (X : C)

/-- The canonical Artin action and the right-associated braid representation
are conjugate as homomorphisms. -/
theorem tensorPowerIso_action (n : ℕ) :
    (tensorPowerIso X n).conjAut.toMonoidHom.comp (action X (𝟙_ C) n) = BraidRep.rep X n := by
  apply Braid.BraidGroup.hom_ext
  intro i
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [MonoidHom.comp_apply, BraidRep.rep, Braid.BraidGroup.lift_σ]
    apply Aut.ext
    apply Iso.ext
    change ((tensorPowerIso X (n+1)).conjAut
      (action X (𝟙_ C) (n+1) (generator (n+1) i))).asIso.hom = _
    rw [Iso.conjAut_apply, action_generator]
    exact (tensorPowerIso_conj_gen X n i).symm

/-- The intertwining equation as an equality of morphisms. -/
theorem tensorPowerIso_action_hom (n : ℕ) (g : GroupOn n) :
    (action X (𝟙_ C) n g).asIso.hom ≫ (tensorPowerIso X n).hom =
      (tensorPowerIso X n).hom ≫ (BraidRep.rep X n g).asIso.hom := by
  apply (Iso.inv_comp_eq _).mp
  rw [← tensorPowerIso_action, MonoidHom.comp_apply]
  exact congrArg Iso.hom ((tensorPowerIso X n).conjAut_apply (action X (𝟙_ C) n g)).symm

end CatLib

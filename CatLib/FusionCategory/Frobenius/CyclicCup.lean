/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:39:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ScalarResidue

/-! # Detecting a nonzero character on a cyclic cover

When a character d is nonzero modulo ℓ, pass to its cyclic cover and
put opposite residues at two of the lifts of the puncture. Sum this
character over the sheets, with and without the sheet number as weight.
The two sums give a character a and a primitive for d ∪ a whose
residue is one. This includes ℓ = 2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Multiplicative Set Filter Topology
variable {B : Type} [Group B] [TopologicalSpace B] {D : Set B} {t : B}
  {ℓ : ℕ}


structure ModCharacter (ℓ : ℕ) (D : Set B) where
  val : B → ZMod ℓ
  lc : IsLocallyConstant val
  mul : ∀ x y, val (x*y) = val x + val y
  kill : ∀ x ∈ D, val x = 0

namespace ModCharacter

variable (d : ModCharacter ℓ D)

theorem one : d.val 1 = 0 := add_left_cancel ((d.mul 1 1).symm.trans (by rw [one_mul,add_zero]))

theorem inv (g) : d.val g⁻¹ = -d.val g :=
  eq_neg_of_add_eq_zero_left (by rw [← d.mul,inv_mul_cancel,d.one])

def hom : B →* Multiplicative (ZMod ℓ) where
  toFun g := ofAdd (d.val g)
  map_one' := by rw [d.one,ofAdd_zero]
  map_mul' x y := by rw [d.mul,ofAdd_add]

theorem open_ker : IsOpen (d.hom.ker : Set B) := d.lc.isOpen_fiber 0

theorem zero (h : CyclicRelation ℓ D t) : d.val t = 0 := by
  have e := h 1
  rw [pow_one] at e
  exact congrArg toAdd (e d.hom d.open_ker (fun g m => congrArg ofAdd (d.kill g m)))

theorem sections [Fact ℓ.Prime] {b : B} (h : d.val b = 1) : ∃ s : ZMod ℓ → B, ∀ i : ZMod ℓ, d.val (s i) = i := by
  have e (m : ℕ) : d.val (b^m) = m := by
    induction m with
    | zero => rw [pow_zero,d.one,Nat.cast_zero]
    | succ n ih => rw [pow_succ,d.mul,ih,h,Nat.cast_succ]
  exact ⟨fun i => b^i.val,fun i => (e _).trans (ZMod.natCast_zmod_val _)⟩

variable (s : ZMod ℓ → B) (e : ∀ i, d.val (s i) = i)
def sheet (e : ∀ i, d.val (s i) = i) (g : B) (i : ZMod ℓ) : d.hom.ker :=
  ⟨s i * g * (s (i + d.val g))⁻¹,by
    change d.val (s i * g * (s (i + d.val g))⁻¹) = 0
    rw [d.mul,d.inv,d.mul,e,e,add_neg_cancel]⟩

include e in
theorem sheet_mul (g h : B) (i : ZMod ℓ) :
    d.sheet s e (g*h) i = d.sheet s e g i * d.sheet s e h (i + d.val g) := by
  apply Subtype.ext
  simp only [sheet,Subgroup.coe_mul,d.mul,add_assoc]
  group

variable [IsTopologicalGroup B]

include e in
theorem sheet_cont (i : ZMod ℓ) : Continuous fun g => d.sheet s e g i := by
  apply Continuous.subtype_mk
  have c : Continuous fun g => s (i + d.val g) :=
    (d.lc.comp (fun x => s (i+x))).continuous
  exact (continuous_const.mul continuous_id).mul c.inv

end ModCharacter

/-- The two prescribed residues are at lifts numbered zero and one. -/
def CoverResidues (ℓ : ℕ) [Fact ℓ.Prime] (D : Set B) (t : B) : Prop :=
  ∀ (d : ModCharacter ℓ D) (s : ZMod ℓ → B) (e : ∀ i, d.val (s i) = i),
    ∃ χ : d.hom.ker →* Multiplicative (ZMod ℓ), IsOpen (χ.ker : Set d.hom.ker) ∧
      (∀ g ∈ D, ∀ i, χ (d.sheet s e g i) = 1) ∧
      ∀ i, toAdd (χ (d.sheet s e t i)) =
        (if i = 0 then 1 else 0) - (if i = 1 then 1 else 0)

/-- Nondegeneracy formulated without choosing primitives. -/
def DetectsCup (ℓ : ℕ) (D : Set B) (t : B) : Prop :=
  ∀ (d : ModCharacter ℓ D) (b : B), d.val b = 1 →
    ∃ a : ModCharacter ℓ D, ∀ u : B → ZMod ℓ,
      IsLocallyConstant u → (∀ g ∈ D, u g = 0) →
      (∀ g h, u (g*h) = u g + u h + d.val g * a.val h) → u t ≠ 0

variable [Fact ℓ.Prime] [IsTopologicalGroup B]

theorem CoverResidues.detects (h : CoverResidues ℓ D t)
    (rel : CyclicRelation ℓ D t) : DetectsCup ℓ D t := by
  intro d b hb
  obtain ⟨s,e⟩ := d.sections hb
  obtain ⟨χ,o,k,v⟩ := h d s e
  have lc : IsLocallyConstant χ := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(fun g => x⁻¹ * g) ⁻¹' χ.ker,o.preimage (continuous_const.mul continuous_id),
      by simp,fun y hy => ?_⟩
    have he : χ (x⁻¹*y) = 1 := hy
    rw [map_mul,map_inv,inv_mul_eq_one] at he
    exact he.symm
  let w (g : B) (i : ZMod ℓ) := toAdd (χ (d.sheet s e g i))
  have wc : IsLocallyConstant w := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have l (i : ZMod ℓ) : IsLocallyConstant fun g => w g i :=
      (lc.comp_continuous (d.sheet_cont s e i)).comp toAdd
    exact (eventually_all.2 (fun i => (l i).eventually_eq g)).mono fun _ h => funext h
  have wm (g h : B) (i : ZMod ℓ) : w (g*h) i = w g i + w h (i+d.val g) := by
    simp only [w,d.sheet_mul s e,map_mul,toAdd_mul]
  have wk (g : B) (m : g ∈ D) (i : ZMod ℓ) : w g i = 0 := by
    simp only [w,k _ m,toAdd_one]
  let a : ModCharacter ℓ D :=
    { val := fun g => ∑ i, w g i
      lc := wc.comp (fun f => ∑ i, f i)
      mul := by
        intro g h
        simp only [wm,Finset.sum_add_distrib]
        exact congrArg _ (Equiv.sum_comp (Equiv.addRight (d.val g)) (w h))
      kill := fun g m => Finset.sum_eq_zero fun i _ => wk g m i }
  let β (g : B) := -∑ i, i * w g i
  have c : IsLocallyConstant β := wc.comp (fun f => -∑ i, i * f i)
  have km (g : B) (m : g ∈ D) : β g = 0 := by simp [β,wk _ m]
  have bm (g h : B) : β (g*h) = β g + β h + d.val g * a.val h := by
    have e₁ : ∑ i, (i + d.val g) * w h (i+d.val g) = ∑ i, i * w h i :=
      Equiv.sum_comp (Equiv.addRight (d.val g)) (fun i => i * w h i)
    have e₂ : ∑ i, w h (i+d.val g) = ∑ i, w h i :=
      Equiv.sum_comp (Equiv.addRight (d.val g)) (w h)
    simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,e₂] at e₁
    simp only [β,a,wm,mul_add,Finset.sum_add_distrib,← e₁]
    ring
  have bt : β t = 1 := by
    simp [β,w,v,mul_sub,Finset.sum_sub_distrib,mul_ite]
  refine ⟨a,fun u cu ku mu => ?_⟩
  let r : ModCharacter ℓ D :=
    { val := fun g => u g - β g
      lc := cu.comp₂ c (· - ·)
      mul := fun g h => by rw [mu,bm]; ring
      kill := fun g m => by rw [ku _ m,km _ m,sub_self] }
  have e₃ : u t = β t := sub_eq_zero.mp (r.zero rel)
  rw [e₃,bt]
  exact one_ne_zero

end CatLib.Frobenius.External.Companion

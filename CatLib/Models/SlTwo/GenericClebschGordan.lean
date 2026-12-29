/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:48:59 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RankOneClebschGordan
public import CatLib.HopfAlgebra.Quantum.MinusculeSpecialization
public import CatLib.Models.SlTwo.GenericParameter
public import CatLib.Models.SlTwo.GenericCharacters
public import CatLib.HopfAlgebra.Quantum.HighestWeight.GenericEquivalence

/-! # The generic rank-one quantum tensor rule

The fundamental module comes from the two-point minuscule orbit.
At infinite order the strings exhaust the simples. Restricting to
ordinary modules identifies the entire Grothendieck ring with the
inversion-invariant Laurent polynomials and the strings with their
characters. Their product rule follows from the Laurent identity.
-/

@[expose] public section
namespace CatLib.SlTwo.Generic
open CategoryTheory MonoidalCategory CategoryTheory.Limits
open QuantumGroup QuantumGroup.Lusztig
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Rank one at a complex level outside the rationals. -/
noncomputable def datum {κ : ℂ} (irr : ∀ r : ℚ, κ ≠ (r : ℂ)) : Datum ℂ (Fin 1) where
  A := fun _ _ => 2
  diag := fun _ => rfl
  offDiag_nonpos i j h := (h (Subsingleton.elim i j)).elim
  d := fun _ => 1
  pos := fun _ => Nat.zero_lt_one
  symm := fun _ _ => rfl
  q := genericParameter 1 κ
  admissible _ := by
    rw [pow_one]
    let q := genericParameter 1 κ
    have ho : orderOf ((q : ℂ)^2) = 0 := orderOf_exp_parameter_sq irr one_ne_zero
    intro h
    have e : (q : ℂ)^2 = 1 := by
      rw [pow_two]
      exact (congrArg ((q : ℂ) * ·) h).trans (mul_inv_cancel₀ q.ne_zero)
    simp [e] at ho

theorem infiniteOrder {κ : ℂ} (irr : ∀ r : ℚ, κ ≠ (r : ℂ)) :
    orderOf (((datum irr).param 0 : ℂ)^2) = 0 := by
  simp only [Datum.param, datum, pow_one]
  exact orderOf_exp_parameter_sq irr one_ne_zero

variable (D : Datum ℂ (Fin 1))

/-- The two weights ±1 form the minuscule orbit. Tensoring the highest
line with itself realizes every nonnegative integral highest weight. -/
theorem realizable (n : ℕ) : Realizable D (fun _ => n) := by
  let o : MinusculeOrbit D.A Bool := {
    label := ⟨fun a _ => if a then 1 else -1, by
      intro a b h
      have := congrFun h 0
      cases a <;> cases b <;> simp_all⟩
    reflect := fun _ a => !a
    coord := by
      intro i a j
      rw [Subsingleton.elim j i, D.diag]
      cases a <;> norm_num
    bound := by intro a i; cases a <;> norm_num }
  let X : WeightModule D := ⟨o.representation D, Bool, o.weightBasis D⟩
  have h : Realizable D (fun _ => 1) := by
    refine ⟨X, o.basis D true, o.highest D true _ (fun _ => rfl), (o.basis D).ne_zero _, ?_⟩
    change X.p.proj _ (X.p.basis true) = _
    rw [WeightBasis.proj_basis, ite_eq_left (by rfl)]
    rfl
  have e : n • (fun _ : Fin 1 => (1 : ℕ)) = (fun _ => n) := by funext i; simp
  rw [← e]
  exact h.nsmul n

variable (inf : orderOf ((D.param 0 : ℂ)^2) = 0)
include inf in
theorem factorial (n : ℕ) : quantumFactorial (D.param 0) n ≠ 0 :=
  D.generic_factorial_ne_zero (not_isOfFinOrder D inf) 0 n

/-- The simple string of highest weight n. -/
noncomputable abbrev V (n : ℕ) := RankOne.line D n (factorial D inf n) (realizable D n)

/-- Tensoring with the fundamental module splits before taking classes. -/
theorem split (n : ℕ) :
    Nonempty (V D inf 1 ⊗ V D inf (n+1) ≅ V D inf n ⊞ V D inf (n+2)) :=
  RankOne.split D n (factorial D inf n) (realizable D n)
    (factorial D inf 1) (factorial D inf _) (factorial D inf _)
    (realizable D 1) (realizable D _) (realizable D _)

noncomputable def cls (n : ℕ) : GrothendieckRing (WeightModule D) :=
  GrothendieckRing.of (V D inf n)

/-- The ordinary dominant weight represented by the divided-power string. -/
theorem restrict_V (n : ℕ) :
    Nonempty ((WeightModule.restrict D).obj (V D inf n) ≅
      FiniteTypeOne.highestObject (not_isOfFinOrder D inf) (isFiniteType D)
        ⟨fun _ => (n : ℤ), fun _ => Int.natCast_nonneg n⟩) :=
  (RankOne.top D n (factorial D inf n) (realizable D n)).restrict_iso_highestObject
    (not_isOfFinOrder D inf) (isFiniteType D)

/-- Every simple object of the integral weight category is a unique string. -/
theorem existsUnique_string (X : WeightModule D) [Simple X] :
    ∃! n, Nonempty (X ≅ V D inf n) := by
  have hq := not_isOfFinOrder D inf
  have hD := isFiniteType D
  let F := WeightModule.restrict D
  let : F.Full := WeightModule.restrict_full hq
  obtain ⟨x, ⟨e⟩, hx⟩ := WeightModule.existsUnique_highestWeight hq hD two_ne_zero X
  let n := (x.val 0).toNat
  have he : x = ⟨fun _ => (n : ℤ), fun _ => Int.natCast_nonneg n⟩ := by
    ext i
    rw [Subsingleton.elim i 0]
    exact (Int.toNat_of_nonneg (x.property 0)).symm
  refine ⟨n, ?_, ?_⟩
  · rw [he] at e
    exact ⟨F.preimageIso (e ≪≫ (restrict_V D inf n).some.symm)⟩
  · rintro m ⟨g⟩
    have a := hx _ ⟨F.mapIso g ≪≫ (restrict_V D inf m).some⟩
    simpa [n] using congrArg (fun v => (v.val 0).toNat) a

/-- The full Grothendieck ring at an infinite-order parameter. -/
noncomputable def characterRingEquiv :
    GrothendieckRing (WeightModule D) ≃+* inversionInvariants :=
  (WeightModule.characterRingEquiv (not_isOfFinOrder D inf) (isFiniteType D)).trans
    (characterEquiv D)

@[simp] theorem characterRingEquiv_cls (n : ℕ) :
    (characterRingEquiv D inf (cls D inf n)).val = LieTheory.RankOne.string n := by
  have hc := (FiniteTypeOne.formalCharacter_eq_iff (not_isOfFinOrder D inf)
    (isFiniteType D) two_ne_zero _ _).mpr (restrict_V D inf n)
  rw [characterRingEquiv, RingEquiv.trans_apply, characterEquiv_apply, cls,
    WeightModule.characterRingEquiv_of, hc, FiniteTypeOne.formalCharacter_highestObject]
  exact weightEquiv_weylCharacter D n

theorem cls_zero : cls D inf 0 = 1 := by
  apply (characterRingEquiv D inf).injective
  rw [map_one]
  exact Subtype.ext (by simp [LieTheory.RankOne.string])

theorem cls_step (n : ℕ) :
    cls D inf 1 * cls D inf (n+1) = cls D inf n + cls D inf (n+2) := by
  unfold cls
  rw [← GrothendieckRing.of_tensor, GrothendieckRing.of_iso (split D inf n).some,
    GrothendieckRing.of_biprod]

local notation "a" => cls D inf

/-- The complete rank-one tensor rule in the Grothendieck ring of the
divided-power weight category, for arbitrary ordered weights m ≤ m+d. -/
theorem clebschGordan (m d : ℕ) :
    a m * a (m+d) = ∑ i ∈ Finset.range (m+1), a (d+2*i) := by
  apply (characterRingEquiv D inf).injective
  apply inversionInvariants.subtype_injective
  simp only [map_mul, map_sum, Subring.subtype_apply, characterRingEquiv_cls]
  simpa using LieTheory.RankOne.clebsch_gordan (Nat.le_add_right m d)

/-- In the divided-power category the rank-one tensor product is
isomorphic to the direct sum of the same strings. -/
theorem tensorStrings (m d : ℕ) :
    Nonempty (V D inf m ⊗ V D inf (m+d) ≅
      ⨁ fun i : Fin (m+1) => V D inf (d + 2*i.val)) := by
  apply (WeightModule.class_eq_iff (not_isOfFinOrder D inf) (isFiniteType D) _ _).mp
  rw [GrothendieckRing.of_tensor, GrothendieckRing.of_biproduct]
  exact (clebschGordan D inf m d).trans
    (Fin.sum_univ_eq_sum_range (fun i => a (d+2*i)) (m+1)).symm

include inf in
/-- Commutativity on all virtual objects follows from the character ring. -/
theorem mul_comm (x y : GrothendieckRing (WeightModule D)) : x * y = y * x := by
  apply (characterRingEquiv D inf).injective
  simp only [map_mul, _root_.mul_comm]

theorem commute (m n : ℕ) : Commute (a m) (a n) :=
  mul_comm D inf _ _

end CatLib.SlTwo.Generic

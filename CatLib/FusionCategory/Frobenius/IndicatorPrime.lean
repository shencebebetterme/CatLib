/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:40:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ScalarKernel
public import CatLib.FusionCategory.Frobenius.ProjectorResidue

/-! # Central restriction rows surviving every virtual indicator test -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "R" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
open PrimeOrbit

def inductionEntry (r : I → ℤ) (j : J) : ℤ := ∑ i, r i * R i j

/-- Central rows detected by a common scalar divisor test, allowing
the additional element ℓD in the ideal. -/
def RowDivisorTest (p : PivotalStructure C) (V : Set I) (l : ℕ) : Prop :=
  let D := ∑ i : I, pivotalDimension ℂ p i.rep ^ 2
  ∀ (c : J → ℤ) (m : ℤ), ¬ (l : ℤ) ∣ m →
    (∀ a : ℂ, IsIntegral ℤ (l * D / a) →
      (∀ j, IsIntegral ℤ (c j * pivotalDimension ℂ p j.rep.1 / a)) →
      IsIntegral ℤ (m * D / a)) →
    ∃ j : J, Protected V l (c j • row j) ∧
      ∃ i ∈ V, Protected V l ((c j * R i j) • single i)

/-- The same test after adjoining the dimension of any fusion relation
to the common divisor problem. -/
def RelationDivisorTest (p : PivotalStructure C) (V : Set I) (l : ℕ) : Prop :=
  let D := ∑ i : I, pivotalDimension ℂ p i.rep ^ 2
  ∀ r : I → ℤ, Relation V r → ∀ (c : J → ℤ) (m : ℤ), ¬ (l : ℤ) ∣ m →
    (∀ a : ℂ, IsIntegral ℤ (l * D / a) →
      IsIntegral ℤ ((∑ i, (r i : ℂ) * pivotalDimension ℂ p i.rep) / a) →
      (∀ j, IsIntegral ℤ (c j * pivotalDimension ℂ p j.rep.1 / a)) →
      IsIntegral ℤ (m * D / a)) →
    ∃ j : J, Protected V l (c j • row j) ∧
      ∃ i ∈ V, Protected V l ((c j * R i j) • single i)

omit [IsFusionCategory ℂ (Center C)] [Fintype J] in
theorem RelationDivisorTest.rows {p : PivotalStructure C} {V : Set I} {l : ℕ}
    (h : RelationDivisorTest p V l) : RowDivisorTest p V l :=
  fun c m miss dv => h 0 Relation.zero c m miss fun a ld _ => dv a ld

/-- The same prime and support work for all virtual objects. -/
def IndicatorTest (p : PivotalStructure C) (V : Set I) (l : ℕ) : Prop :=
  ∀ r : I → ℤ, r (fusionUnitClass ℂ) = 0 →
    ∀ m : ℤ, (∑ i, (r i : ℂ) * secondIndicator p i.rep) = m → ¬ (l : ℤ) ∣ m →
      ∃ j : J, Protected V l (inductionEntry r j • row j) ∧
        ∃ i ∈ V, Protected V l ((inductionEntry r j * R i j) • single i)

namespace Residue
open scoped NumberField
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
local notation "K" => field (δ)
local notation "u" => lift (δ) (fun i => pivotalDimension_isIntegral ℂ p (SimpleClass.rep i))

include hs in
omit [IsFusionCategory ℂ (Center C)] in
theorem relation_protection {A : Type} [CommRing A] [Finite A] (v : 𝓞 (K) →+* A)
    {x : I} (hx : v (u x) = 0)
    (hd : v (∑ i : I, u i^2) ≠ 0) (soc : ∀ a : A, a ≠ 0 → a ∣ v (∑ i : I, u i^2)) :
    ∀ {l : ℕ}, (∀ m : ℤ, ¬ (l : ℤ) ∣ m → IsUnit (m : A)) →
      RelationDivisorTest p {i | v (u i) ≠ 0} l := by
  let := numberField (δ) (fun i => pivotalDimension_isIntegral ℂ p i.rep)
  let w (i : I) := v (u i)
  let D := ∑ i : I, u i ^ 2
  intro l units
  have hw := reduced_character p hs v hd soc
  have keep (r : I → ℤ) (nz : value w r ≠ 0) : Protected {i | w i ≠ 0} l r := by
    intro m hm
    by_contra miss
    have h := vanish hw hm
    rw [map_smul,zsmul_eq_mul] at h
    exact nz ((units m miss).mul_right_eq_zero.mp h)
  intro r rel c m miss transfer
  let z := ∑ i, (r i : 𝓞 (K)) * u i
  have vz : v z = 0 := by
    simp only [z,map_sum,map_mul,map_intCast]
    exact vanish hw rel
  have van : v ((l : 𝓞 (K)) * D) = 0 := by
    obtain ⟨q,prime,zero,_⟩ := residue_prime hd soc
    have dv : l ∣ q := by
      by_contra h
      have un := units q (by exact_mod_cast h)
      rw [Int.cast_natCast] at un
      exact hd (un.mul_right_eq_zero.mp zero)
    rcases (Nat.dvd_prime prime).mp dv with e|e
    · exact (miss (by simp [e])).elim
    rw [map_mul,map_natCast,e]
    exact zero
  let y (j : J) := (c j : 𝓞 (K)) * ∑ i, (R i j : 𝓞 (K)) * u i
  have nz : ∃ j, v (y j) ≠ 0 := by
    by_contra! killed
    have hn : emb (K) (u x) ≠ 0 := by
      rw [lift_val]
      exact simple_quantumDimension_ne_zero ℂ (X := x.rep) (p.iso.app x.rep)
    have bad : (m : 𝓞 (K)) * D ∈ RingHom.ker v := by
      let Y : Option (Option J) → 𝓞 (K) := fun j =>
        j.elim ((l : 𝓞 (K)) * D) (fun b => b.elim z y)
      refine ideal_transfer (K) _ (x := u x) hx hn Y _ ?_ ?_
      · intro a div
        have h := transfer a (by
          simpa only [Y,Option.elim,D,map_mul,map_natCast,map_sum,map_pow,lift_val] using! div none)
          (by simpa only [Y,Option.elim,z,map_sum,map_mul,map_intCast,lift_val]
                using! div (some none))
          (fun j => by
            rw [pivotalDimension_sum_simples]
            simpa only [Y,Option.elim,y,map_mul,map_sum,map_natCast,map_intCast,lift_val]
              using! div (some (some j)))
        simpa only [D,map_mul,map_sum,map_intCast,map_pow,lift_val] using h
      rintro (_|(_|j))
      · exact van
      · exact vz
      exact killed j
    change v ((m : 𝓞 (K)) * D) = 0 at bad
    rw [map_mul,map_intCast] at bad
    exact hd ((units m miss).mul_right_eq_zero.mp bad)
  obtain ⟨j,hj⟩ := nz
  simp only [y,map_mul,map_intCast,map_sum,map_natCast] at hj
  refine ⟨j,keep _ ?_,?_⟩
  · rw [map_smul,zsmul_eq_mul]
    simpa only [value,row,LinearMap.coe_mk,AddHom.coe_mk,Int.cast_natCast,w] using hj
  rw [mul_sum] at hj
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hj
  refine ⟨i,fun h => hi (by rw [h,mul_zero,mul_zero]),keep _ ?_⟩
  rw [map_smul,zsmul_eq_mul,value_single,Int.cast_mul,Int.cast_natCast,mul_assoc]
  exact hi

include hs in
omit [IsFusionCategory ℂ (Center C)] in
theorem row_protection {A : Type} [CommRing A] [Finite A] (v : 𝓞 (K) →+* A)
    {x : I} (hx : v (u x) = 0)
    (hd : v (∑ i : I, u i^2) ≠ 0) (soc : ∀ a : A, a ≠ 0 → a ∣ v (∑ i : I, u i^2)) :
    ∀ {l : ℕ}, (∀ m : ℤ, ¬ (l : ℤ) ∣ m → IsUnit (m : A)) →
      RowDivisorTest p {i | v (u i) ≠ 0} l := by
  intro l units
  exact (relation_protection p hs v hx hd soc units).rows

include hs in
theorem indicators_of_rows {V : Set I} {l : ℕ} (h : RowDivisorTest p V l) :
    IndicatorTest p V l := by
  intro r zero m eq miss
  apply h (inductionEntry r) m miss
  intro a _ div
  have e := indicator_divisor p hs r zero a (by
    simpa only [inductionEntry,Int.cast_sum,Int.cast_mul,Int.cast_natCast] using div)
  rw [eq,mul_comm] at e
  exact e

include hs in
theorem indicator_protection {A : Type} [CommRing A] [Finite A] (v : 𝓞 (K) →+* A)
    {x : I} (hx : v (u x) = 0)
    (hd : v (∑ i : I, u i^2) ≠ 0) (soc : ∀ a : A, a ≠ 0 → a ∣ v (∑ i : I, u i^2)) :
    ∀ {l : ℕ}, (∀ m : ℤ, ¬ (l : ℤ) ∣ m → IsUnit (m : A)) →
      IndicatorTest p {i | v (u i) ≠ 0} l := by
  intro l units
  exact indicators_of_rows p hs (row_protection p hs v hx hd soc units)

def ProjectedField (V : Set I) (l : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L l) (χ : I → L),
    ResidueCharacter V χ ∧ ProjectedResidue V χ

def LocalCharacter (V : Set I) (l : ℕ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Finite A) (w : I → A),
    FiniteCharacter w ∧ V = {i | w i ≠ 0} ∧ ∀ m : ℤ, ¬ (l : ℤ) ∣ m → IsUnit (m : A)

include hs in
/-- The projector relations hold over the residue field of the
same quotient that witnesses all ordinary tests and divisor tests. -/
theorem projected_joint_with_scalar (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l, x ∉ V ∧ JointObstruction p hs V l ∧ RelationDivisorTest p V l ∧
      ProjectedField V l ∧ LocalCharacter V l ∧ (∃ a, ScalarTest s V l a) ∧ ∃ Q, ReductionKernel s V Q := by
  have missing := fail
  rw [intrinsic_eq_spherical s p hs,squaredNorm_eq_pivotal_sq p hs,← div_pow] at missing
  obtain ⟨A,c,f,v,onto,hx,hd,soc⟩ := reduce (δ) (fun i => pivotalDimension_isIntegral ℂ p i.rep) x
    (simple_quantumDimension_ne_zero ℂ (X := x.rep) (p.iso.app x.rep)) (fun h => missing (h.pow 2))
  obtain ⟨Q,k⟩ := reduction_kernel p hs s v hd
  have hw := reduced_character p hs v hd soc
  have cmp := compression p hs v onto hd soc
  obtain ⟨l,t,van,uL⟩ := common_prime_with_socle hw
  obtain ⟨L,fl,fin,ch,q,eq,hq⟩ := shared_lift hw t.prime van
  refine ⟨{i | v (u i) ≠ 0},l,fun h => h hx,?_,relation_protection p hs v hx hd soc uL,
    ⟨L,fl,fin,ch,_,hq,projected_residue p (u) (emb (K)) (injective (K))
      (fun i => by rw [lift_val]) v hw q eq⟩,⟨A,c,f,_,hw,rfl,uL⟩,
    scalar_test p hs s v onto hx hd soc van uL,Q,k⟩
  refine ⟨⟨A,c,f,_,hw,cmp,rfl⟩,t,fun i hi n => k.obstruction n hi,k.center p hs,?_,
    fun i hi n => pair_obstruction_of_failure s n i (k.miss hi),
    fun two i hi => even_pair_obstruction s two i (k.miss hi)⟩
  intro i hi j hj
  simpa only [norm_eq C s] using bad_ne_norm s i (k.separates i hi hj)

include hs in
theorem projected_joint_with_units (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l, x ∉ V ∧ JointObstruction p hs V l ∧ RelationDivisorTest p V l ∧
      ProjectedField V l ∧ LocalCharacter V l ∧ ∃ Q, ReductionKernel s V Q := by
  obtain ⟨V,l,out,joint,rows,field,units,_,ker⟩ := projected_joint_with_scalar p hs s x fail
  exact ⟨V,l,out,joint,rows,field,units,ker⟩

include hs in
/-- The projector relations hold over the residue field of the
same quotient that witnesses all ordinary tests and divisor tests. -/
theorem projected_joint (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l, x ∉ V ∧ JointObstruction p hs V l ∧ RelationDivisorTest p V l ∧
      ProjectedField V l ∧ ∃ Q, ReductionKernel s V Q := by
  obtain ⟨V,l,out,joint,rows,field,_,ker⟩ := projected_joint_with_units p hs s x fail
  exact ⟨V,l,out,joint,rows,field,ker⟩

include hs in
/-- Ordinary prime tests and the relation divisor tests use one prime
in the very same quotient, independent of the orbit. -/
theorem relation_joint (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l, x ∉ V ∧ JointObstruction p hs V l ∧ RelationDivisorTest p V l := by
  obtain ⟨V,l,out,joint,rows,_⟩ := projected_joint p hs s x fail
  exact ⟨V,l,out,joint,rows⟩

include hs in
/-- Ordinary prime tests and the divisor tests use one prime
in the very same quotient, independent of the orbit. -/
theorem row_joint (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l, x ∉ V ∧ JointObstruction p hs V l ∧ RowDivisorTest p V l := by
  obtain ⟨V,l,out,joint,h⟩ := relation_joint p hs s x fail
  exact ⟨V,l,out,joint,h.rows⟩

include hs in
/-- Ordinary prime tests and all indicator tests use one prime
in the very same quotient, independent of the orbit. -/
theorem indicator_joint (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l, x ∉ V ∧ JointObstruction p hs V l ∧ IndicatorTest p V l := by
  obtain ⟨V,l,out,joint,rows⟩ := row_joint p hs s x fail
  exact ⟨V,l,out,joint,indicators_of_rows p hs rows⟩

end Residue
omit [IsFusionCategory ℂ (Center C)] [Fintype J] in
/-- At a self-dual non-unit object one entire row and at least one
of its surviving entries remain protected after multiplying by the
induction multiplicity of that object. -/
theorem IndicatorTest.self_dual {p : PivotalStructure C} {V : Set I} {l : ℕ}
    (h : IndicatorTest p V l) (prime : l.Prime)
    {x : I} (ne : x ≠ fusionUnitClass ℂ) (sd : x.rep ≅ x.repᘁ) :
    ∃ j : J, Protected V l ((R x j : ℤ) • row j) ∧
      ∃ i ∈ V, Protected V l (((R x j : ℤ) * R i j) • single i) := by
  have sign : ∃ m : ℤ, secondIndicator p x.rep = m ∧ ¬ (l : ℤ) ∣ m := by
    have miss : ¬ (l : ℤ) ∣ 1 := fun dv =>
      (Nat.prime_iff_prime_int.mp prime).not_isUnit (isUnit_of_dvd_one dv)
    rcases secondIndicator_selfDual p x.rep sd with e|e
    · exact ⟨1,by simp [e],miss⟩
    exact ⟨-1,by simp [e],by simpa only [dvd_neg] using miss⟩
  obtain ⟨m,e,miss⟩ := sign
  have test := h (single x) (by simp [single,ne.symm]) m
    (by simpa [single,Pi.single_apply,ite_mul] using e) miss
  simpa [inductionEntry,single,Pi.single_apply,ite_mul] using test

/-- A virtual object may be chosen separately for each candidate
support and prime. The sign of its second indicator is immaterial. -/
theorem of_indicator_tests (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (cover : ∀ V l, x ∉ V → JointObstruction p hs V l →
      ∃ r : I → ℤ, r (fusionUnitClass ℂ) = 0 ∧ ∃ m : ℤ,
        (∑ i, (r i : ℂ) * secondIndicator p i.rep) = m ∧ ¬ (l : ℤ) ∣ m ∧
        ∀ j : J, Protected V l (inductionEntry r j • row j) →
          ∀ i ∈ V, ¬ Protected V l ((inductionEntry r j * R i j) • single i)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,out,joint,test⟩ := Residue.indicator_joint p hs s x fail
  obtain ⟨r,zero,m,eq,miss,cut⟩ := cover V l out joint
  obtain ⟨j,hj,i,hi,keep⟩ := test r zero m eq miss
  exact cut j hj i hi keep

end CatLib.Frobenius.Tower

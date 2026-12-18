/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:27:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitReduction

/-! # A common prime in the fusion and central restriction equations

For a putative support V, form integral relations by killing its complement,
identifying duals, commuting products and imposing the orbit traces of
all fusion subcategory projectors. Relations can also be multiplied
by arbitrary simple labels. The same prime must obstruct elimination of
every surviving row, with an extra grading factor on every positive stage.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "J" => SimpleClass (Center C)
local notation "N" => fusionMultiplicity ℂ
local notation "F" => restrictionCoeff ℂ (Center.forget C)
variable {R : Type} [CommRing R] [Finite R]
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
namespace PrimeOrbit

def single (i : I) : I → ℤ := Pi.single i 1
def product (a i : I) : I → ℤ := fun j => N a.rep i.rep j.rep
def row (b : J) : I → ℤ := fun i => F i b
def squares (S : Set I) : I → ℤ :=
  ∑ i ∈ univ.filter (· ∈ S), product i (fusionDualClass ℂ i)

/-- The trace on an orbit of the regular element of the acting subcategory. -/
def orbitTrace (S : ClosedSimpleClasses ℂ C) (x : I) : I → ℤ :=
  ∑ i ∈ univ.filter (· ∈ orbit (B) S.mem x),
    ∑ a ∈ univ.filter S.mem, (N a.rep i.rep i.rep : ℤ) • single a

/-- Integer relations in the commutative quotient with duals identified.
The coefficients use ordinary fusion multiplicities. -/
inductive Relation (V : Set I) : (I → ℤ) → Prop
  | missing (i : I) (h : i ∉ V) : Relation V (single i)
  | dual (i : I) : Relation V (single (fusionDualClass ℂ i) - single i)
  | comm (i j : I) : Relation V (product i j - product j i)
  | projector (S : ClosedSimpleClasses ℂ C) (x : I) :
      Relation V (orbitTrace S x - squares S.mem)
  | zero : Relation V 0
  | add {r t} (hr : Relation V r) (ht : Relation V t) : Relation V (r + t)
  | smul (m : ℤ) {r} (hr : Relation V r) : Relation V (m • r)
  | left (a : I) {r} (hr : Relation V r) : Relation V (∑ i, r i • product a i)
  | right (a : I) {r} (hr : Relation V r) : Relation V (∑ i, r i • product i a)

/-- The order of the vector modulo the relations must have a factor l.
This also allows infinite order. -/
def Protected (V : Set I) (l : ℕ) (r : I → ℤ) : Prop :=
  ∀ m : ℤ, Relation V (m • r) → (l : ℤ) ∣ m

structure Test (V : Set I) (l : ℕ) : Prop where
  prime : l.Prime
  shared : Shared V l
  unit : fusionUnitClass ℂ ∈ V
  dual : ∀ i, fusionDualClass ℂ i ∈ V ↔ i ∈ V
  singles : ∀ i ∈ V, Protected V l (single i)
  rows : ∀ b : J, Protected V l (row b)
  localRows : ∀ (S : ClosedSimpleClasses ℂ C) (b : SimpleClass (Center S.Category))
    (m : ℕ), IndexFactor S m →
      Protected V l ((m : ℤ) • fun i => (localRow S b i : ℤ)) ∧
      ∃ i ∈ V, localRow S b i ≠ 0 ∧ Protected V l (((m * localRow S b i : ℕ) : ℤ) • single i)
  subcategories : ∀ S : ClosedSimpleClasses ℂ C, Protected V l (squares {i | S.mem i})
  orbits : ∀ n i, Protected V l ((g : ℤ) • squares (piece C (n+1) i))
  meets : ∀ n i, ∃ j ∈ piece C (n+1) i, j ∈ V ∧ Protected V l ((g : ℤ) • single j)

def value (w : I → R) : (I → ℤ) →ₗ[ℤ] R where
  toFun r := ∑ i, (r i : R) * w i
  map_add' r s := by simp [add_mul,sum_add_distrib]
  map_smul' m r := by simp [zsmul_eq_mul,mul_sum,mul_assoc]

omit [Finite R] in
theorem value_single (w : I → R) (i : I) : value w (single i) = w i := by
  simp [value,single,Pi.single_apply,ite_mul]

section
variable {w : SimpleClass C → R} (h : FiniteCharacter w)
include h

omit [Finite R] in
theorem value_product (a i : I) : value w (product a i) = w a * w i := by
  simpa only [value,LinearMap.coe_mk,AddHom.coe_mk,product,Int.cast_natCast] using (h.mul a i).symm

omit [Finite R] in
theorem value_squares (S : Set I) :
    value w (squares S) = ∑ i ∈ univ.filter (· ∈ S), w i ^ 2 := by
  simp only [squares,map_sum,value_product h,h.dual,sq]

omit [Finite R] in
theorem vanish {r : I → ℤ} (hr : Relation {i | w i ≠ 0} r) : value w r = 0 := by
  induction hr with
  | missing i hi => simpa [value_single] using (show w i = 0 from not_not.mp hi)
  | dual i => rw [map_sub,value_single,value_single,h.dual,sub_self]
  | comm i j => rw [map_sub,value_product h,value_product h,mul_comm,sub_self]
  | projector S x =>
    rw [map_sub,value_squares h,sub_eq_zero]
    simp only [orbitTrace,map_sum,map_smul,value_single]
    simp only [zsmul_eq_mul,Int.cast_natCast]
    exact h.orbitTrace S x
  | zero => exact map_zero _
  | add _ _ hr ht => rw [map_add,hr,ht,add_zero]
  | smul m _ hr => rw [map_smul,hr,smul_zero]
  | @left a r _ ih =>
    simp only [map_sum,map_smul,value_product h]
    simp only [zsmul_eq_mul]
    simp_rw [mul_left_comm _ (w a)]
    rw [← mul_sum]
    change w a * value w r = _
    rw [ih,mul_zero]
  | @right a r _ ih =>
    simp only [map_sum,map_smul,value_product h]
    simp only [zsmul_eq_mul,← mul_assoc,← sum_mul]
    change value w r * w a = _
    rw [ih,zero_mul]

theorem common_prime_with_socle : ∃ l, Test {i | w i ≠ 0} l ∧ (l : R) * (∑ i, w i ^ 2) = 0 ∧
    ∀ m : ℤ, ¬ (l : ℤ) ∣ m → IsUnit (m : R) := by
  obtain ⟨l,prime,van,units⟩ := Residue.residue_prime h.global h.socle
  have keep (r : I → ℤ) (nz : value w r ≠ 0) : Protected {i | w i ≠ 0} l r := by
    intro m hm
    by_contra miss
    have z := vanish h hm
    rw [map_smul,zsmul_eq_mul] at z
    exact nz ((units m miss).mul_right_eq_zero.mp z)
  have one : (1 : R) ≠ 0 := fun e => h.global (by
    simpa only [one_mul,zero_mul] using congrArg (fun z => z * ∑ i, w i ^ 2) e)
  refine ⟨l,⟨prime,shared h prime van,h.unit.trans_ne one,fun i => by simp [h.dual],
    fun i hi => keep _ (by rw [value_single]; exact hi),?_,?_,?_,?_,?_⟩,van,units⟩
  · intro b
    apply keep
    simpa [value,row] using h.center b
  · intro S b m factor
    have nz := h.localCenter S b m factor
    constructor
    · apply keep
      rw [map_smul,zsmul_eq_mul,Int.cast_natCast]
      simpa [value] using nz
    rw [mul_sum] at nz
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero nz
    refine ⟨i,fun z => hi (by rw [z,mul_zero,mul_zero]),
      fun z => hi (by rw [z,Nat.cast_zero,zero_mul,mul_zero]),keep _ ?_⟩
    rwa [map_smul,zsmul_eq_mul,value_single,Int.cast_natCast,Nat.cast_mul,mul_assoc]
  · intro S
    apply keep
    rw [value_squares h]
    exact h.subcategories S
  · intro n i
    apply keep
    rw [map_smul,zsmul_eq_mul,Int.cast_natCast,value_squares h]
    exact h.orbits n i
  · intro n i
    by_contra! no
    apply h.orbits n i
    rw [mul_sum]
    apply sum_eq_zero
    intro j hj
    rw [sq,← mul_assoc]
    by_cases z : w j = 0
    · simp [z]
    by_cases e : (g : R) * w j = 0
    · rw [e,zero_mul]
    exact (no j (mem_filter.mp hj).2 z (keep _ (by
      rw [map_smul,zsmul_eq_mul,Int.cast_natCast,value_single]; exact e))).elim

theorem common_prime_with_units : ∃ l, Test {i | w i ≠ 0} l ∧
    ∀ m : ℤ, ¬ (l : ℤ) ∣ m → IsUnit (m : R) := by
  obtain ⟨l,t,_,units⟩ := common_prime_with_socle h
  exact ⟨l,t,units⟩

theorem common_prime : ∃ l, Test {i | w i ≠ 0} l := by
  obtain ⟨l,t,_⟩ := common_prime_with_units h
  exact ⟨l,t⟩

end

variable {V : Set (SimpleClass C)} {l : ℕ}

/-- Project away all labels outside V. An isolated nonzero coefficient
in a relation must then be divisible by the common prime. -/
theorem Relation.isolate {r : I → ℤ} (hr : Relation V r)
    {y : I} (uniq : ∀ j ∈ V, j ≠ y → r j = 0) :
    Relation V (r y • single y) := by
  have sum (S : Finset I) :
      Relation V (∑ i ∈ S, (-(r i)) • single i) ∨ ∃ j ∈ S, j = y := by
    induction S using Finset.induction_on with
    | empty => simp [Relation.zero]
    | @insert i S hi ih =>
      by_cases e : i = y
      · exact .inr ⟨i,mem_insert_self ..,e⟩
      rcases ih with ih | ⟨j,hj,h⟩
      · left
        rw [sum_insert hi]
        apply Relation.add _ ih
        by_cases hv : i ∈ V
        · rw [uniq i hv e,neg_zero,zero_smul]
          exact Relation.zero
        exact Relation.smul _ (.missing i hv)
      exact .inr ⟨j,mem_insert_of_mem hj,h⟩
  have he := (sum (univ.erase y)).resolve_right (by simp)
  have eq : r y • single y = r + ∑ i ∈ univ.erase y, (-(r i)) • single i := by
    ext j
    by_cases h : j = y
    · subst j
      simp [Finset.sum_apply,single,Pi.single_apply,mul_ite]
    simp [Finset.sum_apply,single,Pi.single_apply,mul_ite,h]
  rw [eq]
  exact hr.add he

theorem Test.coefficient (t : Test V l) {r : I → ℤ} (hr : Relation V r)
    {y : I} (hy : y ∈ V) (uniq : ∀ j ∈ V, j ≠ y → r j = 0) :
    (l : ℤ) ∣ r y := t.singles y hy _ (hr.isolate uniq)

theorem missing_product {i : I} (hi : i ∉ V) (a : I) : Relation V (product a i) := by
  simpa [single,Pi.single_apply,ite_smul] using (Relation.missing i hi).left a

/-- The same prime is required even after removing the grading factor. -/
theorem Test.residual (t : Test V l) {n : ℕ} {x y : I}
    (pair : piece C (n+1) x = {x,y}) (hx : x ∉ V) (a : I)
    (ha : a ∈ (B).upperCentralSeries (n+1)) :
    (l : ℤ) ∣ (N a.rep x.rep y.rep : ℤ) ∧
    ∀ m : ℤ, (N a.rep x.rep y.rep : ℤ) ∣ m * (g : ℤ) → (l : ℤ) ∣ m := by
  obtain ⟨j,hj,hv,hp⟩ := t.meets n x
  rw [pair] at hj
  rcases (show j = x ∨ j = y from hj) with e | e
  · exact (hx (e ▸ hv)).elim
  subst j
  have uniq (i : I) (hi : i ∈ V) (ni : i ≠ y) : product a x i = 0 := by
    by_contra nz
    have occ : (B).Occurs a x i := (Perron.occurs ..).mpr (by
      unfold product at nz
      unfold Perron.N
      exact_mod_cast nz)
    have h : i ∈ piece C (n+1) x := ⟨a,ha,occ⟩
    rw [pair] at h
    exact hx (((show i = x ∨ i = y from h).resolve_right ni) ▸ hi)
  have rel := (missing_product hx a).isolate uniq
  refine ⟨t.singles _ hv _ rel,fun m hm => hp _ ?_⟩
  obtain ⟨k,hk⟩ := hm
  rw [← mul_smul,hk,mul_comm,mul_smul]
  exact Relation.smul k rel


theorem Test.pair_multiple (t : Test V l) {n : ℕ} {x y : I}
    (pair : piece C (n+1) x = {x,y}) (hx : x ∉ V) (a : I)
    (ha : a ∈ (B).upperCentralSeries (n+1)) (two : g = 2) :
    (if l = 2 then 4 else l) ∣ N a.rep x.rep y.rep := by
  obtain ⟨dvd,res⟩ := t.residual pair hx a ha
  split
  next e =>
    subst l
    obtain ⟨m,h⟩ := dvd
    have h' : (2 : ℤ) ∣ m := by
      apply res
      rw [two,h,mul_comm m]
    obtain ⟨k,hk⟩ := h'
    have d4 : (4 : ℤ) ∣ (N a.rep x.rep y.rep : ℤ) := ⟨k,by rw [h,hk]; ring⟩
    exact_mod_cast d4
  exact_mod_cast dvd

theorem Test.pair_lower (t : Test V l) {n : ℕ} {x y : I}
    (pair : piece C (n+1) x = {x,y}) (hx : x ∉ V) (a : I)
    (ha : a ∈ (B).upperCentralSeries (n+1)) (two : g = 2) (mix : (B).Occurs a x y) :
    3 ≤ N a.rep x.rep y.rep := by
  have pos : 0 < N a.rep x.rep y.rep := Nat.pos_of_ne_zero
    (Nat.cast_ne_zero.mp ((Perron.occurs ..).mp mix : Perron.N a x y ≠ 0))
  have h := Nat.le_of_dvd pos (t.pair_multiple pair hx a ha two)
  have := t.prime.two_le
  split at h <;> omega

end PrimeOrbit
end CatLib.Frobenius.Tower

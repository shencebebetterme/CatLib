/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:09:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointMass

/-! # Stabilizers in the adjoint series

A parent orbit splits into r equally weighted child orbits. The acting
subring splits into r equally weighted fibers according to the child
reached from x. Each fiber is a union of t children of the acting
subring. Both integers are determined by the unsigned support alone.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open Finset
open scoped Classical
variable {ι A K : Type*} [Ring A] [Fintype ι] [Field K]
  (B : BasedRingData ι A) (hu : B.IsUnital)
  {S : Set ι} {d : ι → K} {M : ι → ι → ι → K}

def blocks (T U : Set ι) := (univ.filter (· ∈ U)).image (orbit B T)

def moved (a x : ι) := (B.exists_product_index hu a x).choose

omit [Fintype ι] in
theorem moved_occurs (a x : ι) : B.Occurs a x (moved B hu a x) :=
  (B.exists_product_index hu a x).choose_spec

def stabilizer (S : Set ι) (x : ι) :=
  {a ∈ S | moved B hu a x ∈ orbit B (B.adjointSupport S) x}

def splits (S : Set ι) (x : ι) :=
  (blocks B (B.adjointSupport S) (orbit B S x)).card

def fixes (S : Set ι) (x : ι) :=
  (blocks B (B.adjointSupport S) (stabilizer B hu S x)).card

variable {B} (w : Weights B d M) (cl : B.IsClosedSupport S)
local notation "T" => BasedRingData.adjointSupport B S

omit [Fintype ι] in
include cl hu in
theorem moved_assoc {a b c : ι} (ha : a ∈ S) (hb : b ∈ S) (h : B.Occurs a b c) (x : ι) :
    orbit B (T) (moved B hu c x) = orbit B (T) (moved B hu a (moved B hu b x)) := by
  obtain ⟨z,hz,az⟩ := (B.occurs_assoc a b x (moved B hu c x)).mp ⟨c,h,moved_occurs B hu c x⟩
  have mem := (translate B hu cl hb (moved_occurs B hu b x) hz).mp (self_mem B hu (closed_ad B S) x)
  exact orbit_eq B (closed_ad B S) ((translate B hu cl ha (moved_occurs B hu a _) az).mp mem)

omit [Fintype ι] in
include cl hu in
theorem stabilizer_closed {x a b : ι} (ha : a ∈ stabilizer B hu S x)
    (hb : b ∈ orbit B (T) a) : b ∈ stabilizer B hu S x := by
  obtain ⟨t,ht,tb⟩ := hb
  have h := moved_assoc hu cl (ad_le B cl ht) ha.1 tb x
  have mem : moved B hu t (moved B hu a x) ∈ orbit B (T) x :=
    trans B (closed_ad B S) ha.2 ⟨t,ht,moved_occurs B hu t _⟩
  refine ⟨cl.mul (ad_le B cl ht) ha.1 tb,?_⟩
  rw [← orbit_eq B (closed_ad B S) mem,← h]
  exact self_mem B hu (closed_ad B S) _

include hu in
theorem constant_blocks {U R : Set ι} (hr : B.IsClosedSupport R)
    (sat : ∀ a ∈ U, orbit B R a ⊆ U) (v : K) (same : ∀ a ∈ U, mass d (orbit B R a) = v) :
    mass d U = ((blocks B R U).card : K) * v := by
  let I := univ.filter (· ∈ U)
  let f := orbit B R
  have maps : ∀ i ∈ I, f i ∈ I.image f := fun i hi => mem_image_of_mem f hi
  change ∑ i ∈ I, d i ^ 2 = ((I.image f).card : K) * v
  rw [← sum_fiberwise_of_maps_to maps,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  have yu := (mem_filter.mp hy).2
  have eq : I.filter (fun i => f i = f y) = univ.filter (· ∈ f y) := by
    ext i
    simp only [I,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨_,e⟩
      rw [← e]
      exact self_mem B hu hr _
    exact fun h => ⟨sat y yu h,orbit_eq B hr h⟩
  rw [eq]
  exact same y yu

include w hu cl in
theorem split_mass (x : ι) :
    mass d (orbit B S x) = (splits B S x : K) * mass d (orbit B (T) x) := by
  apply constant_blocks hu (closed_ad B S) _ _ (fun _ h => (equal_mass w hu cl h).symm)
  rintro a ha b ⟨c,hc,cb⟩
  exact trans B cl ha ⟨c,ad_le B cl hc,cb⟩

include w hu cl in
theorem fiber_mass (x : ι) :
    mass d S = (splits B S x : K) * mass d (stabilizer B hu S x) := by
  let I := univ.filter (· ∈ S)
  let f (a : ι) := orbit B (T) (moved B hu a x)
  let U := blocks B (T) (orbit B S x)
  have maps : ∀ i ∈ I, f i ∈ U := by
    intro i hi
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,⟨i,(mem_filter.mp hi).2,moved_occurs B hu i x⟩⟩)
  change ∑ i ∈ I, d i ^ 2 = (U.card : K) * mass d (stabilizer B hu S x)
  rw [← sum_fiberwise_of_maps_to maps,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro u hu'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu'
  obtain ⟨a,ha,ay⟩ := (mem_filter.mp hy).2
  let F := I.filter (fun i => f i = orbit B (T) y)
  have eq : mass d (stabilizer B hu S x) = mass d (↑F : Set ι) := by
    apply transport_mass w a
    intro i j ij
    change (i ∈ S ∧ moved B hu i x ∈ orbit B (T) x) ↔ j ∈ F
    simp only [F,I,f,mem_filter,mem_univ,true_and]
    have both : i ∈ S ↔ j ∈ S :=
      ⟨fun h => cl.mul ha h ij,fun h => cl.mul (cl.dual ha) h ((B.occurs_left_dual ..).mp ij)⟩
    rw [← both]
    apply and_congr_right
    intro hi
    rw [moved_assoc hu cl ha hi ij]
    rw [translate B hu cl ha ay (moved_occurs B hu a (moved B hu i x))]
    exact ⟨orbit_eq B (closed_ad B S),fun e => by rw [← e]; exact self_mem B hu (closed_ad B S) _⟩
  rw [eq,mass]
  apply sum_congr _ (fun _ _ => rfl)
  ext b
  simp [F]

include w hu cl in
theorem stabilizer_mass (dual : ∀ i, d (B.dual i) = d i) (x : ι) :
    mass d (stabilizer B hu S x) = (fixes B hu S x : K) * mass d (T) := by
  apply constant_blocks hu (closed_ad B S) (fun _ h _ k => stabilizer_closed hu cl h k)
  intro a ha
  exact (local_mass w dual (closed_ad B S) a (fun _ e => .of_mem ⟨a,ha.1,e⟩)).symm

variable (B)

def orbitIndex (x : ι) : ℕ → ℕ
  | 0 => 1
  | n+1 => orbitIndex x n * splits B (B.upperCentralSeries n) x

def relativeMass (x : ι) : ℕ → ℕ
  | 0 => 1
  | n+1 => relativeMass x n * fixes B hu (B.upperCentralSeries n) x

variable {B}

include hu cl in
theorem splits_pos (x : ι) : 0 < splits B S x :=
  card_pos.mpr ((show (univ.filter (· ∈ orbit B S x)).Nonempty from
    ⟨x,mem_filter.mpr ⟨mem_univ _,self_mem B hu cl x⟩⟩).image _)

include w hu in
theorem index_mass (x : ι) (n : ℕ) :
    (∑ i, d i ^ 2) = (orbitIndex B x n : K) * mass d (orbit B (B.upperCentralSeries n) x) := by
  induction n with
  | zero => simp [orbitIndex,BasedRingData.upperCentralSeries,full_orbit hu,mass]
  | succ n ih =>
    rw [ih,split_mass hu w (closed_stage B n),orbitIndex,Nat.cast_mul,mul_assoc]
    rfl

include w hu in
theorem relative_mass [CharZero K] (dual : ∀ i, d (B.dual i) = d i) (x : ι) (n : ℕ) :
    mass d (orbit B (B.upperCentralSeries n) x) =
      (relativeMass B hu x n : K) * mass d (B.upperCentralSeries n) := by
  induction n with
  | zero => simp [relativeMass,BasedRingData.upperCentralSeries,full_orbit hu]
  | succ n ih =>
    have closed := closed_stage B n
    rw [split_mass hu w closed,fiber_mass hu w closed,stabilizer_mass hu w closed dual,
      mul_left_comm] at ih
    rw [relativeMass,Nat.cast_mul,mul_assoc,BasedRingData.upperCentralSeries]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (splits_pos hu closed x).ne') ih

end CatLib.Frobenius.Tower

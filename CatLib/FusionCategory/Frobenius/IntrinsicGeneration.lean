/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:56:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProjectedTraceTest
public import CatLib.FusionCategory.Frobenius.CommonSupport
public import CatLib.FusionCategory.Frobenius.SquareKernel

/-! # Generation from one orbit without a pivot

If the mass of an orbit divides the global dimension, the signed
fusion matrices on the surviving coordinates detect every surviving
actor. Those actors generate the whole acting subcategory by the
projected trace test. This applies simultaneously at all stages.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

local notation "M" => signedCoefficient C

/-- Lift the surviving actors to products of surviving labels in the orbit. -/
theorem generate_of_edges {T V U : Set I} {y : I} (cl : (B).IsClosedSupport T)
    (gen : (B).Generated (T ∩ V) = T)
    (hit : ∃ i ∈ orbit (B) T y, i ∈ V)
    (edge : ∀ a ∈ T, a ∈ V → ∃ i ∈ orbit (B) T y, i ∈ V ∧
      ∃ j ∈ orbit (B) T y, j ∈ V ∧ (B).Occurs a i j)
    (keep : orbit (B) T y ∩ V ⊆ U) :
    T ⊆ (B).Generated U ∧ orbit (B) T y ⊆ (B).Generated U := by
  have closed : (B).IsClosedSupport ((B).Generated U) :=
    ⟨fun e => .unit e,fun e => .dual e,fun r t e => .mul r t e⟩
  have sub : T ∩ V ⊆ (B).Generated U := by
    rintro a ⟨ha,va⟩
    obtain ⟨i,hi,vi,j,hj,vj,act⟩ := edge a ha va
    exact .mul (.of_mem (keep ⟨hj,vj⟩)) (.dual (.of_mem (keep ⟨hi,vi⟩)))
      (((B).occurs_right_dual ..).mp act)
  have all : T ⊆ (B).Generated U := by
    intro a ha
    exact (B).generated_subset closed sub (by rwa [gen])
  refine ⟨all,fun j hj => ?_⟩
  obtain ⟨i,hi,vi⟩ := hit
  rw [← orbit_eq (B) cl hi] at hj
  obtain ⟨a,ha,occ⟩ := hj
  exact .mul (all ha) (.of_mem (keep ⟨hi,vi⟩)) occ

namespace Residue
open scoped NumberField
local notation "K" => Residue.field (d)
local notation "u" => Residue.lift (d) (dim_integral C)
variable {R : Type} [CommRing R]

/-- A single finite quotient retaining the global dimension and its
divisibility by every nonzero element. -/
def Realized (V : Set I) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Finite A) (v : 𝓞 (K) →+* A),
    Function.Surjective v ∧ v (∑ i : I, u i ^ 2) ≠ 0 ∧
    (∀ a : A, a ≠ 0 → a ∣ v (∑ i : I, u i ^ 2)) ∧ V = {i | v (u i) ≠ 0}

theorem intrinsic_kernel (v : 𝓞 (K) →+* R)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hd : v (∑ i : I, u i ^ 2) ≠ 0) :
    ∃ Q, ReductionKernel s {i | v (u i) ≠ 0} Q ∧
      ∀ t : 𝓞 (K), emb (K) t ∈ Q ↔ v t = 0 := by
  let Q := (LinearMap.ker v.toIntAlgHom.toLinearMap).map (emb (K)).toIntAlgHom.toLinearMap
  have mem (z : ℂ) : z ∈ Q ↔ ∃ t : 𝓞 (K), v t = 0 ∧ emb (K) t = z := Iff.rfl
  have van (t : 𝓞 (K)) (ht : emb (K) t ∈ Q) : v t = 0 := by
    obtain ⟨a,ha,e⟩ := (mem _).mp ht
    exact (injective (K) e) ▸ ha
  refine ⟨Q,⟨?_,?_,?_,?_⟩,fun t => ⟨van t,fun ht => (mem _).mpr ⟨t,ht,rfl⟩⟩⟩
  · intro i
    change v (u i) ≠ 0 ↔ d i ∉ Q
    rw [mem]
    apply not_congr
    refine ⟨fun h => ⟨u i,h,rfl⟩,?_⟩
    rintro ⟨t,ht,e⟩
    exact (show t = u i from injective (K) e) ▸ ht
  · intro i z hz
    obtain ⟨a,ha,rfl⟩ := (mem z).mp hz
    exact (mem _).mpr ⟨u i * a,by rw [map_mul,ha,mul_zero],by rw [map_mul,lift_val]⟩
  · intro z hz nz div
    obtain ⟨a,ha,rfl⟩ := (mem z).mp hz
    apply survives _ v hd nz _ ha
    simpa only [map_sum,map_pow,lift_val,intrinsicDimension_eq_sum C s] using div
  · intro i hi j hj div
    obtain ⟨t,ht⟩ := (divides_iff (K) (u i) (u j) ((signed_weights C).nonzero i)).mpr div
    exact hj (by rw [ht,map_mul,show v (u i) = 0 from not_not.mp hi,zero_mul])

theorem signed_edge (v : 𝓞 (K) →+* R)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hd : v (∑ i : I, u i ^ 2) ≠ 0)
    (onto : Function.Surjective v)
    (soc : ∀ r : R, r ≠ 0 → r ∣ v (∑ i : I, u i ^ 2)) {T : Set I}
    (cl : (B).IsClosedSupport T) (y : I)
    (nz : mass d (orbit (B) T y) ≠ 0)
    (div : IsIntegral ℤ (categoricalDimOfIso ℂ s / mass d (orbit (B) T y)))
    (a : I) (ha : a ∈ T) (alive : v (u a) ≠ 0) :
    ∃ i ∈ orbit (B) T y, v (u i) ≠ 0 ∧
      ∃ j ∈ orbit (B) T y, v (u j) ≠ 0 ∧ M a i j ≠ 0 := by
  let := numberField (d) (dim_integral C)
  let S := univ.filter (· ∈ orbit (B) T y)
  have eq : emb (K) (∑ i ∈ S, u i ^ 2) = mass d (orbit (B) T y) := by
    simp only [S,map_sum,map_pow,lift_val,mass]
  have dvd : (∑ i ∈ S, u i ^ 2) ∣ ∑ i : I, u i ^ 2 := by
    rw [divides_iff (K) _ _ (eq.trans_ne nz),eq,map_sum]
    simpa only [map_pow,lift_val,intrinsicDimension_eq_sum C s] using div
  obtain ⟨k,hk⟩ := dvd
  have moves (i j : I) (ne : M a i j ≠ 0) : i ∈ S ↔ j ∈ S := by
    have ij : j ∈ orbit (B) T i := ⟨a,ha,(signed_weights C).support a i j (by exact_mod_cast ne)⟩
    simp only [S,mem_filter,mem_univ,true_and]
    exact ⟨fun hi => trans (B) cl hi ij, fun hj => trans (B) cl hj (back (B) cl ij)⟩
  by_contra! no
  apply alive
  apply cancel_square v onto hd soc
  rw [hk,← mul_assoc]
  apply Ideal.mul_mem_right
  apply square_mass v S S (u) (fun i j => (M a i j : 𝓞 (K))) (u a)
  · intro i hi
    rw [sum_subset (subset_univ S) (by
      intro j _ hj
      have z : M a i j = 0 := by
        by_contra ne
        exact hj ((moves i j ne).mp hi)
      rw [z,Int.cast_zero,zero_mul])]
    apply injective (K)
    simp only [map_mul,map_sum,map_intCast,lift_val]
    exact (signed_weights C).row a i
  · intro j hj
    rw [sum_subset (subset_univ S) (by
      intro i _ hi
      have z : M a i j = 0 := by
        by_contra ne
        exact hi ((moves i j ne).mpr hj)
      rw [z,Int.cast_zero,zero_mul])]
    apply injective (K)
    simp only [map_mul,map_sum,map_intCast,lift_val]
    exact (signed_weights C).col a j
  · intro i hi ni j hj nj
    rw [no i (mem_filter.mp hi).2 ni j (mem_filter.mp hj).2 nj,Int.cast_zero]

end Residue

section
variable (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (x : SimpleClass C)

/-- Every surviving actor acts nontrivially between surviving labels. -/
structure SignedOrbit (T : Set I) (y : I) (V : Set I) : Prop where
  hit : ∃ i ∈ orbit (B) T y, i ∈ V
  edge : ∀ a ∈ T, a ∈ V → ∃ i ∈ orbit (B) T y, i ∈ V ∧
    ∃ j ∈ orbit (B) T y, j ∈ V ∧ M a i j ≠ 0

/-- One subset simultaneously generates on every orbit of mass dividing D.
All its members have nonintegral dimension ratio to the proposed failure. -/
theorem intrinsic_survivors
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V ⊆ bad C x, x ∉ V ∧ Residue.Realized V ∧ ProjectedTest V ∧ (∀ n, ObstructionSet C n x V) ∧
      ∀ T, (B).IsClosedSupport T → ∀ y, mass d (orbit (B) T y) ≠ 0 →
        IsIntegral ℤ (categoricalDimOfIso ℂ s / mass d (orbit (B) T y)) →
        SignedOrbit T y V := by
  have miss : ¬ IsIntegral ℤ ((∑ i, d i ^ 2) / d x) := by
    intro h
    apply fail
    rw [intrinsicDimension_eq_sum C s,norm_eq C s,← div_pow]
    exact h.pow 2
  obtain ⟨R,cr,fr,v,onto,hx,hd,soc⟩ := Residue.reduce (d) (dim_integral C) x
    ((signed_weights C).nonzero x) miss
  obtain ⟨Q,k,_⟩ := Residue.intrinsic_kernel v s hd
  let V := {i | v (Residue.lift (d) (dim_integral C) i) ≠ 0}
  have out : x ∉ V := fun h => h hx
  have test : ProjectedTest V := by
    intro S y h
    apply k.subcategory S
    rw [← evaluate_projectedTrace S y]
    exact k.relation h
  refine ⟨V,k.separates x out,out,⟨R,cr,fr,v,onto,hd,soc,rfl⟩,test,fun n => k.obstruction n out,?_⟩
  intro T cl y nz div
  have hit : ∃ i ∈ orbit (B) T y, i ∈ V := by
    by_contra! lost
    apply k.exclude _ _ nz div
    exact Q.sum_mem fun i hi => by rw [sq]; exact k.mul i _ (k.killed (lost i (mem_filter.mp hi).2))
  exact ⟨hit,Residue.signed_edge v s hd onto soc cl y nz div⟩

/-- The same set works on every orbit, independently of the grading order. -/
theorem stage_survivors
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V ⊆ bad C x, Residue.Realized V ∧ ProjectedTest V ∧ (∀ n, ObstructionSet C n x V) ∧
      ∀ n y, SignedOrbit ((B).upperCentralSeries n) y V := by
  obtain ⟨V,sub,_,real,test,ob,edges⟩ := intrinsic_survivors s x fail
  refine ⟨V,sub,real,test,ob,fun n y => ?_⟩
  obtain ⟨m,eq⟩ := global_eq C s n y
  have nz : weight C n y ≠ 0 := fun z => categoricalDimOfIso_ne_zero ℂ s (by rw [eq,z,mul_zero])
  have div : IsIntegral ℤ (categoricalDimOfIso ℂ s / weight C n y) := by
    rw [eq,mul_div_cancel_right₀ _ nz]
    exact isIntegral_natCast _
  exact edges _ (closed_stage (B) n) y nz div

/-- The stage is generated even if we use only actors of nonintegral
ratio with a nonzero signed entry between the retained labels. -/
theorem actor_generation
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)))
    (n : ℕ) (y : I) {U : Set I}
    (keep : ∀ a ∈ (B).upperCentralSeries n, a ∈ bad C x →
      ∀ i ∈ piece C n y ∩ bad C x, ∀ j ∈ piece C n y ∩ bad C x, M a i j ≠ 0 → a ∈ U) :
    (B).upperCentralSeries n ⊆ (B).Generated U := by
  obtain ⟨V,sub,_,test,ob,edges⟩ := stage_survivors s x fail
  have gen := test.generates (ob n).dual (closed_stage (B) n)
  have incl : (B).upperCentralSeries n ∩ V ⊆ U := by
    rintro a ⟨ha,va⟩
    obtain ⟨i,hi,vi,j,hj,vj,ne⟩ := (edges n y).edge a ha va
    exact keep a ha (sub va) i ⟨hi,sub vi⟩ j ⟨hj,sub vj⟩ ne
  have closed : (B).IsClosedSupport ((B).Generated U) :=
    ⟨fun e => .unit e,fun e => .dual e,fun r t e => .mul r t e⟩
  intro a ha
  exact (B).generated_subset closed (fun _ h => .of_mem (incl h)) (by rwa [gen])

/-- An obstruction at x forces generation on *each* stage orbit,
even those which do not contain x. -/
theorem intrinsic_orbit_generation
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)))
    (n : ℕ) (y : I) {U : Set I} (keep : piece C n y ∩ bad C x ⊆ U) :
    (B).upperCentralSeries n ⊆ (B).Generated U ∧ piece C n y ⊆ (B).Generated U := by
  obtain ⟨V,sub,_,test,ob,edges⟩ := stage_survivors s x fail
  have cl := closed_stage (B) n
  apply generate_of_edges cl (test.generates (ob n).dual cl) (edges n y).hit _
    (fun _ h => keep ⟨h.1,sub h.2⟩)
  intro a ha va
  obtain ⟨i,hi,vi,j,hj,vj,ne⟩ := (edges n y).edge a ha va
  exact ⟨i,hi,vi,j,hj,vj,(signed_weights C).support a i j (by exact_mod_cast ne)⟩

/-- It suffices to find one orbit whose remaining norm classes cannot
generate it. No minimality, grading assumption or pivot is required. -/
theorem of_orbit_generation_gap (n : ℕ) (y : I) {U : Set I}
    (keep : ∀ i ∈ piece C n y, squaredNormOfIso ℂ (s i) ≠ squaredNormOfIso ℂ (s x) → i ∈ U)
    (gap : ¬ piece C n y ⊆ (B).Generated U) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  exact gap (intrinsic_orbit_generation s x fail n y
    (fun i hi => keep i hi.1 (bad_ne_norm s x hi.2))).2

/-- On a pair, the actors with a nonzero signed loop at the other
label have to generate the stage. This conclusion applies to arbitrary
fusion categories, even if the target is not a tensor generator. -/
theorem pair_loops_generate {n : ℕ} {y : I} (pair : piece C n x = {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    (B).upperCentralSeries n ⊆ (B).Generated
      {a | a ∈ (B).upperCentralSeries n ∧ a ∈ bad C x ∧ M a y y ≠ 0} := by
  have only (i : I) (hi : i ∈ piece C n x ∩ bad C x) : i = y := by
    rw [pair] at hi
    exact (show i = x ∨ i = y from hi.1).resolve_left
      (fun e => bad_ne_norm s x hi.2 (by rw [e]))
  apply actor_generation s x fail n x
  intro a ha ba i hi j hj ne
  rw [only i hi,only j hj] at ne
  exact ⟨ha,ba,ne⟩

theorem of_pair_loop_gap {n : ℕ} {y : I} (pair : piece C n x = {x,y})
    (S : ClosedSimpleClasses ℂ C) (proper : ¬ (B).upperCentralSeries n ⊆ {i | S.mem i})
    (loops : ∀ a ∈ (B).upperCentralSeries n, (B).Occurs a y y → S.mem a) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  apply proper
  intro a ha
  refine (B).generated_subset (closed_labels S) ?_ (pair_loops_generate s x pair fail ha)
  rintro b ⟨hb,_,ne⟩
  exact loops b hb ((signed_weights C).support b y y (by exact_mod_cast ne))

end

end CatLib.Frobenius.Tower

namespace CatLib.Frobenius
open CategoryTheory Tower FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- A discrete sufficient criterion at a single stage of the adjoint series.
The support has to pass the projected trace and the signed edge tests
simultaneously. -/
theorem divisibility_of_stage_survivors {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (n : ℕ)
    (exclude : ∀ (x : SimpleClass C) (V : Set (SimpleClass C)),
      ObstructionSet C n x V → ProjectedTest V →
      (∀ y, SignedOrbit ((fusionBasedRingData (C := C) ℂ).upperCentralSeries n) y V) → False) :
    Divisibility C := by
  intro s X _ u
  let x := SimpleClass.of X
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s x) u]
  by_contra fail
  obtain ⟨V,_,_,test,ob,edges⟩ := stage_survivors s x fail
  exact exclude x V (ob n) test (edges n)

end CatLib.Frobenius

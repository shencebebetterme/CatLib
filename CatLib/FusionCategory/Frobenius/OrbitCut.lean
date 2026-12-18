/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:24:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SignedOrbitPrime

/-! # A cut inside a single adjoint orbit

Every orbit lost by a smaller subcategory needs a surviving trace
outside that subcategory but still inside the acting stage. Taking the
subcategory preserving the missing part forces the same actor to cross
the cut and to have a signed return on each side in a two-label orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

local notation "M" => signedCoefficient C
local notation "T" => BasedRingData.upperCentralSeries (B)
namespace SignedElimination

theorem Row.off {V : Set I} {r : I → ℤ} (h : ∀ a ∈ V, r a = 0) : Row V r := by
  have eq : r = ∑ a, r a • (Pi.single a 1 : I → ℤ) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [eq]
  apply Row.sum
  intro a _
  by_cases ha : a ∈ V
  · rw [h a ha,zero_smul]; exact .base (Submodule.zero_mem _)
  exact .smul _ (.missing ha)

theorem PrimeTest.escape {V : Set I} {l : ℕ} (test : PrimeTest V l)
    {n : ℕ} (S : ClosedSimpleClasses ℂ C) (sub : ∀ a, S.mem a → a ∈ T n) (y : I)
    (lost : ∀ i ∈ orbit (B) S.mem y, i ∉ V) :
    ∃ a ∈ T n, a ∈ V ∧ ¬ S.mem a ∧ traceVector C (orbit (B) S.mem y) a ≠ 0 := by
  by_contra! no
  let O := orbit (B) S.mem y
  let r := ∑ i ∈ univ.filter (· ∈ O), entry n i i
  have hr : Row V r := by
    apply Row.sum
    intro i hi
    have hi' := lost i (mem_filter.mp hi).2
    exact Row.entry_missing hi' hi' ((piece_eq_iff n i i).mp rfl)
  have val (a : I) : r a = if a ∈ T n then traceVector C O a else 0 := by
    by_cases ha : a ∈ T n <;> simp [r,traceVector,Finset.sum_apply,entry,ha]
  have rest : Row V (projectedTrace S y - r) := by
    apply Row.off
    intro a ha
    rw [Pi.sub_apply,val,projectedTrace]
    by_cases h : S.mem a
    · simp [h,sub a h,O]
    rw [ite_eq_right h]
    split
    · next t => rw [show traceVector C O a = 0 from no a t ha h,sub_zero]
    · exact sub_zero _
  apply test.projected S y
  simpa only [sub_add_cancel] using rest.add hr

/-- The stage actors which preserve both parts of a partition. -/
def preserving (n : ℕ) (U : Set I) : Set I :=
  {a | a ∈ T n ∧ ∀ i j, (B).Occurs a i j → (i ∈ U ↔ j ∈ U)}

theorem preserving_closed (n : ℕ) (U : Set I) : (B).IsClosedSupport (preserving n U) := by
  have cl := closed_stage (B) n
  constructor
  · intro a e
    refine ⟨cl.unit e,fun i j h => ?_⟩
    have eq : (B).basis a = 1 := by
      obtain ⟨u,hu⟩ := (fusionBasedRingData_isFusion (C := C) ℂ).2
      by_cases g : a = u
      · exact g.symm ▸ hu
      rw [← hu,Module.Basis.repr_self,Finsupp.single_eq_of_ne g] at e
      exact (e rfl).elim
    rw [((B).occurs_unit_left eq _ _).mp h]
  · intro a ha
    exact ⟨cl.dual ha.1,fun i j h => (ha.2 j i (((B).occurs_left_dual ..).mpr h)).symm⟩
  · intro a b c ha hb hab
    refine ⟨cl.mul ha.1 hb.1 hab,fun i j h => ?_⟩
    obtain ⟨z,hz,hj⟩ := ((B).occurs_assoc a b i j).mp ⟨c,hab,h⟩
    exact (hb.2 i z hz).trans (ha.2 z j hj)

theorem PrimeTest.cut {V : Set I} {l : ℕ} (test : PrimeTest V l)
    (dual : ∀ a, fusionDualClass ℂ a ∈ V ↔ a ∈ V)
    (n : ℕ) (U : Set I) {x : I} (hx : x ∈ U) (lost : ∀ i ∈ U, i ∉ V) :
    ∃ a ∈ T n, a ∈ V ∧ (∃ i ∈ U, M a i i ≠ 0) ∧
      ∃ j ∈ U, ∃ k ∉ U, (B).Occurs a j k := by
  let S := ClosedSimpleClasses.generated ℂ (preserving n U)
  have sub : ∀ a, S.mem a → a ∈ preserving n U :=
    fun _ h => (B).generated_subset (preserving_closed n U) (Set.Subset.refl _) h
  have keep (i : I) (hi : i ∈ orbit (B) S.mem x) : i ∈ U := by
    obtain ⟨a,ha,e⟩ := hi
    exact ((sub a ha).2 _ _ e).mp hx
  obtain ⟨a,ha,va,out,nz⟩ := test.escape (n := n) S (fun b hb => (sub b hb).1) x
    fun i hi => lost i (keep i hi)
  have loop : ∃ i ∈ U, M a i i ≠ 0 := by
    by_contra! no
    apply nz
    rw [traceVector,Finset.sum_apply]
    exact sum_eq_zero fun i hi => no i (keep i (mem_filter.mp hi).2)
  have cross : ¬ ∀ i j, (B).Occurs a i j → (i ∈ U ↔ j ∈ U) :=
    fun h => out (BasedRingData.Generated.of_mem ⟨ha,h⟩)
  push Not at cross
  obtain ⟨i,j,e,ne⟩ := cross
  rcases ne with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · exact ⟨a,ha,va,loop,i,hi,j,hj,e⟩
  obtain ⟨b,hb,nz⟩ := loop
  exact ⟨fusionDualClass ℂ a,(closed_stage (B) n).dual ha,(dual a).mpr va,
    ⟨b,hb,by rwa [signed_transpose]⟩,j,hj,i,hi,
    ((B).occurs_left_dual ..).mp e⟩

/-- The same actor has a signed loop in the missing part, leaves that
part, and has a signed edge between survivors. -/
theorem PrimeTest.mixed {V : Set I} {l n : ℕ} {x : I} (test : PrimeTest V l)
    (ob : ObstructionSet C n x V) (edges : SignedOrbit (T n) x V) :
    ∃ a ∈ T n, a ∈ V ∧ (∃ i ∈ piece C n x \ V, M a i i ≠ 0) ∧
      (∃ j ∈ piece C n x \ V, ∃ k ∈ piece C n x ∩ V, (B).Occurs a j k) ∧
      ∃ u ∈ piece C n x ∩ V, ∃ w ∈ piece C n x ∩ V, M a u w ≠ 0 := by
  obtain ⟨a,ha,va,loop,j,hj,k,hk,e⟩ := test.cut ob.dual n (piece C n x \ V)
    (show x ∈ piece C n x \ V from ⟨(piece_eq_iff n x x).mp rfl,ob.outside⟩) (fun _ h => h.2)
  have h : k ∈ piece C n x := trans (B) (closed_stage (B) n) hj.1 ⟨a,ha,e⟩
  obtain ⟨u,hu,vu,w,hw,vw,nz⟩ := edges.edge a ha va
  exact ⟨a,ha,va,loop,⟨j,hj,k,⟨h,Classical.byContradiction fun nv => hk ⟨h,nv⟩⟩,e⟩,
    u,⟨hu,vu⟩,w,⟨hw,vw⟩,nz⟩

theorem pair_obstruction (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} {n : ℕ} (pair : piece C n x = {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    (∃ a ∈ T n, a ∈ bad C x ∧ M a x x ≠ 0 ∧ M a y y ≠ 0 ∧ (B).Occurs a x y) ∧
      ∃ l : ℕ, l.Prime ∧ ∀ a ∈ T n, (l : ℤ) ∣ M a x y := by
  obtain ⟨V,sub,l,prime,_,all,edges,test⟩ := simultaneous s x fail
  have ob := all n
  have live (i : I) (hi : i ∈ piece C n x ∩ V) : i = y := by
    have h := hi.1
    rw [pair] at h
    exact (show i = x ∨ i = y from h).resolve_left fun e => ob.outside (e ▸ hi.2)
  obtain ⟨a,ha,va,⟨i,hi,loop⟩,⟨j,hj,k,hk,cross⟩,u,hu,w,hw,nz⟩ := test.mixed ob (edges n x)
  have vy : y ∈ V := live k hk ▸ hk.2
  have lost (i : I) (hi : i ∈ piece C n x \ V) : i = x := by
    have h := hi.1
    rw [pair] at h
    exact (show i = x ∨ i = y from h).resolve_right fun e => hi.2 (e.symm ▸ vy)
  rw [lost i hi] at loop
  rw [lost j hj,live k hk] at cross
  rw [live u hu,live w hw] at nz
  refine ⟨⟨a,ha,sub va,loop,nz,cross⟩,l,prime,fun b hb => ?_⟩
  have r : Row V (M b x) := .base (Submodule.subset_span (Or.inr (Or.inl ⟨x,ob.outside,b,rfl⟩)))
  apply test.row y vy
  apply r.isolate
  intro z vz ne
  by_contra hz
  exact ne (live z ⟨⟨b,hb,(signed_weights C).support b x z (by exact_mod_cast hz)⟩,vz⟩)

/-- In a failure, one prime obstructs all reduced mixing denominators,
even after absorption by the two available orbit indices. -/
theorem pair_denominator (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} {n : ℕ} (pair : piece C n x = {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ l : ℕ, l.Prime ∧ ∀ a ∈ T n, M a x y ≠ 0 → ∀ m t : ℤ,
      M a x y ∣ m * (M a y y - M a x x) → ∀ (z : I) (j : ℕ),
      m^2 ∣ t * orbitIndex (B) x n * orbitIndex (B) z j → (l : ℤ) ∣ t := by
  obtain ⟨V,_,l,prime,_,all,_,test⟩ := simultaneous s x fail
  have hx := (all n).outside
  refine ⟨l,prime,fun a ha mix m t clear z j div => test.cert t ⟨n,j,x,z,?_⟩⟩
  intro i hi
  have h := hi.1
  rw [pair] at h
  have e := (show i = x ∨ i = y from h).resolve_left (fun eq => hx (eq ▸ hi.2))
  subst i
  have ne : x ≠ y := fun eq => hx (eq.symm ▸ hi.2)
  exact ⟨m,div,Row.pair hx ne pair ha mix clear⟩

/-- An unsigned criterion, independent of any choice of pivotal structure. -/
theorem of_no_mixed_pair (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} {n : ℕ} (pair : piece C n x = {x,y})
    (no : ∀ a ∈ T n, (B).Occurs a x y → (B).Occurs a x x → ¬ (B).Occurs a y y) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨a,ha,_,xx,yy,xy⟩ := (pair_obstruction s pair fail).1
  exact no a ha xy ((signed_weights C).support a x x (by exact_mod_cast xx))
    ((signed_weights C).support a y y (by exact_mod_cast yy))

end SignedElimination
end CatLib.Frobenius.Tower

namespace CatLib.Frobenius
open CategoryTheory FusionCenter Tower Tower.SignedElimination
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- A single finite support and a single prime must pass all stages. -/
theorem divisibility_of_prime_test {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)]
    (exclude : ∀ (x : SimpleClass C) (V : Set (SimpleClass C)) (l : ℕ), l.Prime →
      (∀ n, ObstructionSet C n x V) →
      (∀ n y, SignedOrbit ((fusionBasedRingData (C := C) ℂ).upperCentralSeries n) y V) →
      PrimeTest V l → False) : Divisibility C := by
  intro s X _ u
  let x := SimpleClass.of X
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s x) u]
  by_contra fail
  obtain ⟨V,_,l,prime,_,ob,edges,test⟩ := simultaneous s x fail
  exact exclude x V l prime ob edges test

end CatLib.Frobenius

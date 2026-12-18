/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:10:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitMinors
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Matching the actions on two orbits

A failure supplies simultaneous eigenvectors for all actors at each
stage, with the same eigenvalues across orbits. Their outer product
kills the differences of the two actions, even after removing all
columns indexed by a missing label on either side.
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

local notation "N" => fusionMultiplicity ℂ
namespace PrimeOrbit
variable {V : Set (SimpleClass C)} {l : ℕ} {K : Type} [Field K]

theorem Test.eigenvector {χ : SimpleClass C → K} (t : Test V l) (h : ResidueCharacter V χ) (n : ℕ) (x : I) :
    ∃ v : (SimpleClass C → K), (∃ j : I, v j = 1) ∧ (∀ j : I, v j ≠ 0 → j ∈ piece C (n+1) x ∧ j ∈ V) ∧
      ∀ a : I, a ∈ (B).upperCentralSeries (n+1) → ∀ i : I, χ a * v i = ∑ j, (N a.rep i.rep j.rep : K) * v j := by
  obtain ⟨j,hj,hv,_⟩ := t.meets n x
  obtain ⟨v,one,supp,row⟩ := h.localize (piece C (n+1) x) ⟨j,hj,hv⟩
  refine ⟨v,one,supp,fun a ha i => ?_⟩
  by_cases hi : i ∈ piece C (n+1) x
  · apply row a i (.inl hi)
    intro k _ occ
    rw [← (piece_eq_iff _ _ _).mpr hi]
    exact ⟨a,ha,occ⟩
  rw [show v i = 0 from Classical.byContradiction fun nz => hi (supp i nz).1,mul_zero]
  symm
  apply sum_eq_zero
  intro k _
  by_cases z : v k = 0
  · rw [z,mul_zero]
  have zero : N a.rep i.rep k.rep = 0 := by
    by_contra ne
    apply hi
    rw [← (piece_eq_iff _ _ _).mpr (supp k z).1]
    exact ⟨fusionDualClass ℂ a,(closed_stage (B) _).dual ha,(Perron.occurs ..).mpr
      (by rw [Perron.dual]; unfold Perron.N; exact Nat.cast_ne_zero.mpr ne)⟩
  rw [zero,Nat.cast_zero,zero_mul]

/-- The actor can vary from row to row. -/
def difference (a i j : I) (k : I × I) : ℤ :=
  (if k.2 = j then product a i k.1 else 0) - (if k.1 = i then product a j k.2 else 0)

theorem difference_sum (v w : I → K) (a i j : I) {z : K}
    (left : z * v i = ∑ k, (N a.rep i.rep k.rep : K) * v k)
    (right : z * w j = ∑ k, (N a.rep j.rep k.rep : K) * w k) :
    ∑ k : I × I, (difference a i j k : K) * (v k.1 * w k.2) = 0 := by
  simp only [difference,product,Int.cast_sub,Int.cast_ite,Int.cast_natCast,Int.cast_zero,
    sub_mul,sum_sub_distrib,Fintype.sum_prod_type,ite_mul,zero_mul]
  rw [sum_comm (f := fun k t : I => if k = i then (N a.rep j.rep t.rep : K) * (v k * w t) else 0)]
  simp only [sum_ite_eq',mem_univ,ite_true]
  simp_rw [← mul_assoc _ (v _) (w j),mul_left_comm _ (v i) (w _)]
  rw [← sum_mul,← mul_sum,← left,← right]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_dvd [CharP K l] {α : Type*} [Fintype α]
    (e : ι → α) (inj : Function.Injective e) (r : ι → α → ℤ) (v : α → K)
    (one : ∃ i, v i = 1) (cover : ∀ i, v i ≠ 0 → i ∈ Set.range e)
    (kill : ∀ b, ∑ i, (r b i : K) * v i = 0) :
    (l : ℤ) ∣ (Matrix.of fun i j => r i (e j)).det := by
  obtain ⟨i,hi⟩ := one
  obtain ⟨b,rfl⟩ := cover i (hi.trans_ne one_ne_zero)
  let M := Matrix.of fun i j => r i (e j)
  let q := Int.castRingHom K
  change (l : ℤ) ∣ M.det
  rw [← CharP.intCast_eq_zero_iff K l]
  change q M.det = 0
  rw [RingHom.map_det]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := v ∘ e) (i := b)
  · ext c
    refine Eq.trans ?_ (kill c)
    rw [Matrix.mulVec,dotProduct]
    refine Fintype.sum_of_injective e inj _ _ ?_ (fun _ => rfl)
    intro j hj
    rw [show v j = 0 from Classical.byContradiction fun nz => hj (cover j nz),mul_zero]
  · rw [Function.comp_apply,hi]
    exact one_mem _

theorem Test.matching (t : Test V l) (m n : ℕ) (x y : I)
    (e : ι → I × I) (inj : Function.Injective e)
    (cover : ∀ u ∈ piece C (m+1) x, u ∈ V → ∀ v ∈ piece C (n+1) y, v ∈ V → (u,v) ∈ Set.range e)
    (a i j : ι → I)
    (left : ∀ b, a b ∈ (B).upperCentralSeries (m+1))
    (right : ∀ b, a b ∈ (B).upperCentralSeries (n+1)) :
    (l : ℤ) ∣ (Matrix.of fun b c => difference (a b) (i b) (j b) (e c)).det := by
  obtain ⟨L,field,fin,ch,ψ,hψ⟩ := t.shared
  obtain ⟨v,⟨u₀,hu⟩,sv,ev⟩ := t.eigenvector hψ m x
  obtain ⟨w,⟨v₀,hv⟩,sw,ew⟩ := t.eigenvector hψ n y
  refine det_dvd e inj (fun b => difference (a b) (i b) (j b)) (fun k => v k.1 * w k.2)
    ⟨(u₀,v₀),by simp [hu,hv]⟩ ?_ (fun b =>
    difference_sum v w _ _ _ (ev _ (left b) _) (ew _ (right b) _))
  rintro ⟨u,v⟩ nz
  obtain ⟨hu,mu⟩ := sv u (left_ne_zero_of_mul nz)
  obtain ⟨hv,mv⟩ := sw v (right_ne_zero_of_mul nz)
  exact cover _ hu mu _ hv mv

/-- Only the target needs to be deleted. No knowledge of the other
missing labels is required. The two stages can also coincide. -/
def MatchingMinor (x : I) (z : ℤ) : Prop :=
  ∃ (m n : ℕ) (y t : I) (k : ℕ) (e : Fin k → I × I) (a i j : Fin k → I),
    Function.Injective e ∧
    (∀ u ∈ piece C (m+1) y, u ≠ x → ∀ v ∈ piece C (n+1) t, v ≠ x → (u,v) ∈ Set.range e) ∧
    (∀ b, a b ∈ (B).upperCentralSeries (m+1)) ∧
    (∀ b, a b ∈ (B).upperCentralSeries (n+1)) ∧
    (Matrix.of fun b c => difference (a b) (i b) (j b) (e c)).det ∣ z

theorem Test.dvd_matching (t : Test V l) {x : I} (hx : x ∉ V) {z : ℤ}
    (hm : MatchingMinor x z) : (l : ℤ) ∣ z := by
  obtain ⟨m,n,y,u,k,e,a,i,j,inj,cover,left,right,div⟩ := hm
  apply dvd_trans (t.matching m n y u e inj _ a i j left right) div
  exact fun _ hy hv _ hu hw => cover _ hy (fun h => hx (h ▸ hv)) _ hu (fun h => hx (h ▸ hw))

/-- When a single label survives on one orbit, the residue character
on the whole stage is determined by its diagonal entries. -/
theorem Test.diagonal (t : Test V l) {ψ : SimpleClass C → K} (h : ResidueCharacter V ψ)
    {m : ℕ} {x y : I} (only : ∀ j ∈ piece C (m+1) x, j ∈ V → j = y)
    (a : I) (ha : a ∈ (B).upperCentralSeries (m+1)) :
    ψ a = (N a.rep y.rep y.rep : K) := by
  obtain ⟨v,⟨j,hj⟩,supp,ev⟩ := t.eigenvector h m x
  have uniq (k) (nz : v k ≠ 0) := only k (supp k nz).1 (supp k nz).2
  obtain rfl := uniq j (hj.trans_ne one_ne_zero)
  have e := ev a ha j
  rw [sum_eq_single_of_mem j (mem_univ _),hj,mul_one,mul_one] at e
  · exact e
  intro k _ ne
  rw [show v k = 0 from Classical.byContradiction (fun nz => ne (uniq k nz)),mul_zero]

/-- A single surviving label forces an integer eigenvalue modulo the
common prime on every other orbit of the stage. Rows may use different
actors and can be sampled even at missing labels. -/
theorem Test.shifted (t : Test V l) {m : ℕ} {x y : I}
    (only : ∀ j ∈ piece C (m+1) x, j ∈ V → j = y)
    (z : I) (e : ι → I) (inj : Function.Injective e)
    (cover : ∀ j ∈ piece C (m+1) z, j ∈ V → j ∈ Set.range e)
    (a i : ι → I) (ha : ∀ b, a b ∈ (B).upperCentralSeries (m+1)) :
    (l : ℤ) ∣ (Matrix.of fun b c =>
      product (a b) (i b) (e c) - if e c = i b then product (a b) y y else 0).det := by
  obtain ⟨L,field,fin,ch,ψ,hψ⟩ := t.shared
  obtain ⟨v,one,supp,ev⟩ := t.eigenvector hψ m z
  refine det_dvd e inj (fun b j =>
    product (a b) (i b) j - if j = i b then product (a b) y y else 0) v one
    (fun j nz => cover j (supp j nz).1 (supp j nz).2) ?_
  intro b
  simp only [product,Int.cast_sub,Int.cast_natCast,Int.cast_ite,Int.cast_zero,sub_mul,
    ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [← ev _ (ha b) _,t.diagonal hψ only _ (ha b),sub_self]

def Certificate (x : I) (a : ℤ) := Minor x a ∨ MatchingMinor x a

theorem Test.dvd_certificate (t : Test V l) {x : I} (hx : x ∉ V) {z : ℤ}
    (hm : Certificate x z) : (l : ℤ) ∣ z :=
  hm.elim (t.dvd_minor hx) (t.dvd_matching hx)

end PrimeOrbit

variable (p : PivotalStructure C) (hs : p.IsSpherical)
include hs in
theorem of_coprime_certificates (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    {a b : ℤ} (ha : PrimeOrbit.Certificate x a) (hb : PrimeOrbit.Certificate x b)
    (cop : IsCoprime a b) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,f,w,hw,hx⟩ := Residue.of_failure p hs s x fail
  obtain ⟨l,t⟩ := PrimeOrbit.common_prime hw
  have out : x ∉ {i | w i ≠ 0} := fun nz => nz hx
  exact (Nat.prime_iff_prime_int.mp t.prime).not_isUnit
    (cop.isUnit_of_dvd' (t.dvd_certificate out ha) (t.dvd_certificate out hb))

end CatLib.Frobenius.Tower

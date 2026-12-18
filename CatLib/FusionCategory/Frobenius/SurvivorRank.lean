/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:36:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StageResidue

/-! # How much room remains for the residue field on an orbit?

The rows from a missing input or actor vanish on the localized
character, as do differences between dual actors. The evaluation
map on the remaining columns must still cover the full actor field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.PrimeOrbit
open CategoryTheory MonoidalCategory FusionCenter Finset Module IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "T" n => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ) ((n)+1)
local notation "N" => fusionMultiplicity ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {K : Type} [Field K]

def survivors (V : Set I) (n : ℕ) (x : I) : Finset I :=
  univ.filter fun j => j ∈ piece C (n+1) x ∧ j ∈ V

variable [Fact l.Prime]

def survivingRow (l : ℕ) (V : Set I) (n : ℕ) (x a i : I) :
    survivors V n x → ZMod l := fun j => N a.rep i.rep j.val.rep

/-- Right action after keeping only the surviving columns and rows. -/
def shiftRow (l : ℕ) (V : Set I) (n : ℕ) (x a : I) (r : survivors V n x → ZMod l) :
    survivors V n x → ZMod l := ∑ j, r j • survivingRow l V n x a j.val

/-- Relations in the compressed action, including the Frobenius
polynomial for the candidate residue degree k. -/
inductive SilentWith (P : (I → ℤ) → Prop) (l : ℕ) (V : Set I) (n : ℕ) (x : I) (k : ℕ) :
    (survivors V n x → ZMod l) → Prop where
  | missing (a : I) (ha : a ∈ T n) (i : I) (out : a ∉ V ∨ i ∉ V) :
      SilentWith P l V n x k (survivingRow l V n x a i)
  | dual (a : I) (ha : a ∈ T n) (i : I) :
      SilentWith P l V n x k (survivingRow l V n x a i - survivingRow l V n x (fusionDualClass ℂ a) i)
  | period (a : I) (ha : a ∈ T n) (r : survivors V n x → ZMod l) :
      SilentWith P l V n x k ((shiftRow l V n x a)^[l^k] r - shiftRow l V n x a r)
  | relation (r : I → ℤ) (zero : P r) (support : ∀ a, r a ≠ 0 → a ∈ T n) (i : I) :
      SilentWith P l V n x k (∑ a, (r a : ZMod l) • survivingRow l V n x a i)
  | act (a : I) (ha : a ∈ T n) {r} (hr : SilentWith P l V n x k r) :
      SilentWith P l V n x k (shiftRow l V n x a r)

abbrev Silent (l : ℕ) (V : Set I) (n : ℕ) (x : I) (k : ℕ) :=
  SilentWith (fun _ => False) l V n x k

def boundarySpace (l : ℕ) [Fact l.Prime] (V : Set I) (n : ℕ) (x : I) (k : ℕ)
    (P : (I → ℤ) → Prop := fun _ => False) :
    Submodule (ZMod l) (survivors V n x → ZMod l) :=
  Submodule.span (ZMod l) {r | SilentWith P l V n x k r}

theorem Test.field_rank_of [Finite K] [Algebra (ZMod l) K] {U : Set I} (t : Test U l)
    {χ : I → K} (h : ResidueCharacter U χ) {P : (I → ℤ) → Prop}
    (null : ∀ r, P r → value χ r = 0) (sub : U ⊆ V) (n : ℕ) (x : I) :
    let k := finrank (ZMod l) (actorField l χ n)
    k + finrank (ZMod l) (boundarySpace l V n x k P) ≤
      (survivors V n x).card := by
  obtain ⟨v,⟨j,hj⟩,supp,ev⟩ := t.eigenvector h n x
  let S := survivors V n x
  let L := Fintype.linearCombination (ZMod l) (fun k : S => v k.val)
  have eval (a : I) (ha : a ∈ T n) (i : I) :
      L (survivingRow l V n x a i) = χ a * v i := by
    rw [ev a ha i]
    let f (k : I) := (N a.rep i.rep k.rep : K) * v k
    have eq : (∑ k : S, f k.val) = ∑ k, f k := by
      refine (sum_subtype S (by simp : ∀ k, k ∈ S ↔ k ∈ S) f).symm.trans
        (sum_subset (subset_univ S) ?_)
      intro k _ hk
      have z : v k = 0 := by
        by_contra nz
        exact hk (mem_filter.mpr ⟨mem_univ _,(supp k nz).1,sub (supp k nz).2⟩)
      simp [f,z]
    simpa only [L,Fintype.linearCombination_apply,survivingRow,Algebra.smul_def,map_natCast] using eq
  have covers : (actorField l χ n).toSubalgebra.toSubmodule ≤ LinearMap.range L := by
    rw [actor_span l h]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨survivingRow l V n x a.val j,by rw [eval a.val a.property,hj,mul_one]⟩
  have shift (a : I) (ha : a ∈ T n) (r : S → ZMod l) :
      L (shiftRow l V n x a r) = χ a * L r := by
    rw [shiftRow,map_sum]
    simp only [map_smul,eval a ha]
    conv_rhs => rw [show L r = ∑ j, r j • v j.val from Fintype.linearCombination_apply ..,mul_sum]
    exact sum_congr rfl fun _ _ => (mul_smul_comm ..).symm
  let k := finrank (ZMod l) (actorField l χ n)
  have kills : boundarySpace l V n x k P ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    intro r hr
    change SilentWith P l V n x k r at hr
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    induction hr with
    | missing a ha i out =>
      rw [eval a ha]
      rcases out with out|out
      · rw [h.zero a (mt (@sub a) out),zero_mul]
      have z : v i = 0 := by
        by_contra nz
        exact out (sub (supp i nz).2)
      rw [z,mul_zero]
    | dual a ha i =>
      rw [map_sub,eval a ha,eval (fusionDualClass ℂ a) ((closed_stage (B) _).dual ha),h.dual,sub_self]
    | relation r zero support i =>
      rw [map_sum]
      have terms (a : I) : L ((r a : ZMod l) • survivingRow l V n x a i) =
          (r a : K) * χ a * v i := by
        by_cases z : r a = 0
        · simp [z]
        rw [map_smul,eval _ (support a z),Algebra.smul_def,map_intCast,mul_assoc]
      rw [sum_congr rfl (fun a _ => terms a),← sum_mul]
      change value χ r * v i = 0
      rw [null r zero,zero_mul]
    | act a ha hr ih => rw [shift a ha,ih,mul_zero]
    | period a ha r =>
      have power (m : ℕ) : L ((shiftRow l V n x a)^[m] r) = χ a ^ m * L r := by
        induction m with
        | zero => simp
        | succ m ih => rw [Function.iterate_succ_apply',shift a ha,ih,pow_succ',mul_assoc]
      rw [map_sub,power,shift a ha,show χ a ^ (l^k) = χ a from actor_period ha,sub_self]
  have bound := Nat.add_le_add (Submodule.finrank_mono covers) (Submodule.finrank_mono kills)
  rw [L.finrank_range_add_finrank_ker,finrank_pi,Fintype.card_coe] at bound
  exact bound

theorem Test.field_rank [Finite K] [Algebra (ZMod l) K] {U : Set I} (t : Test U l)
    {χ : I → K} (h : ResidueCharacter U χ) (sub : U ⊆ V) (n : ℕ) (x : I) :
    let k := finrank (ZMod l) (actorField l χ n)
    k + finrank (ZMod l) (boundarySpace l V n x k) ≤
      (survivors V n x).card := by
  exact t.field_rank_of h (P := fun _ => False) (fun _ h => h.elim) sub n x

end CatLib.Frobenius.Tower.PrimeOrbit

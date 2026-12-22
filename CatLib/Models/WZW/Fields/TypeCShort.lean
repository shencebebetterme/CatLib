/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:12:08 +08:00
-/
module

public import CatLib.Models.WZW.Fields.ShortOrbit
public import CatLib.Models.WZW.Fields.TypeCFields

/-! # The short-root shifts in type C -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "V" => exterior hn hk 1
local notation "O" => Weight.vacuum (T) k
local notation "J" => Bool × Fin n
local notation "L" => Weight (T) k
local notation "Y" => exterior hn hk 2
local notation "Z" => Equiv.symm (dynkinCoordinates (T))
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)

abbrev Letters (n : ℕ) := {x : (Bool × Fin n) × (Bool × Fin n) // x.1 ≠ x.2}

def pairStep (x : Letters n) : Fin n → ℤ := step x.val.1 + step x.val.2

theorem pair_level (x : Letters n) : (T).signedLevel (pairStep x) ≤ 1 := by
  rcases x with ⟨⟨⟨s,i⟩,⟨r,j⟩⟩,ne⟩
  cases s <;> cases r <;> simp [pairStep,step,level_eps hn,Fin.ext_iff] at ne ⊢ <;>
    split_ifs <;> omega

private theorem two_negative (i : Fin n) (j : J) (h : step j i < 0) :
    j = (false,i) ∨ ∃ p : Fin n, j = (true,p) ∧ i.val + 1 = p.val := by
  rcases j with ⟨_ | _,p⟩
  · left
    simp [step,eps,Fin.ext_iff] at h ⊢
    split_ifs at h <;> omega
  · right
    refine ⟨p,rfl,?_⟩
    simp [step,eps,Fin.ext_iff] at h
    split_ifs at h <;> omega

private theorem step_lb (i : Fin n) (j : J) : -1 ≤ step j i := by
  rcases j with ⟨_ | _,p⟩ <;> simp [step,eps] <;> split_ifs <;> omega

theorem pair_lower (x : Letters n) (i : Fin n) :
    -1 ≤ pairStep x i ∨ pairStep x = -(T).cartan i := by
  rcases x with ⟨⟨a,b⟩,ne⟩
  change a ≠ b at ne
  change -1 ≤ step a i + step b i ∨ step a + step b = _
  by_cases h : -1 ≤ step a i + step b i
  · exact Or.inl h
  right
  have := step_lb i a
  have := step_lb i b
  rcases two_negative i a (by omega) with rfl|⟨p,rfl,hp⟩ <;>
    rcases two_negative i b (by omega) with rfl|⟨q,rfl,hq⟩
  · contradiction
  · change -eps i + eps q = _
    rw [← eps_step hn i q hq]
    abel
  · change eps p + -eps i = _
    rw [← eps_step hn i p hp]
    abel
  · exact (ne (by simp [Fin.ext_iff,← hp,← hq])).elim

theorem pair_dominant (x : Letters n) (h : ∀ i, 0 ≤ pairStep x i) :
    pairStep x = 0 ∨ pairStep x = (Y).degree := by
  let a : Fin n → ℕ := fun i => (pairStep x i).toNat
  have e : (fun i => (a i : ℤ)) = pairStep x := funext fun i => Int.toNat_of_nonneg (h i)
  have hl := pair_level hn x
  rw [← e,signedLevel_cast] at hl
  have le : (T).level a ≤ 1 := by exact_mod_cast hl
  let b : L := ⟨a,le.trans hk⟩
  obtain ⟨r,hr,m⟩ := eq_exterior_of_level hn hk b le
  have eq : (exterior hn hk r).degree = pairStep x := m ▸ (show b.degree = _ from e)
  have z := boxes_exterior hn hk r hr
  rw [eq] at z
  have u : r = 0 ∨ r = 2 := by
    rcases x with ⟨⟨⟨s,i⟩,⟨v,j⟩⟩,ne⟩
    cases s <;> cases v <;> simp [pairStep,step,boxes_eps hn] at z <;> omega
  rcases u with rfl|rfl
  · left
    rw [← eq]
    ext i
    simp [Weight.degree,exterior,exteriorLabel]
  exact Or.inr eq.symm

theorem pair_orbit : ShortOrbit (Y) pairStep where
  level := pair_level hn
  lower := pair_lower hn
  dominant := pair_dominant hn hk
  perm w := by
    obtain ⟨e,he⟩ := step_permutation hn w
    refine ⟨Equiv.subtypeEquiv (e.prodCongr e) (by intro i; simp),?_⟩
    rintro ⟨⟨i,j⟩,ne⟩
    change (T).onLattice w ((Z) (step i + step j)) = (Z) (step (e i) + step (e j))
    rw [lattice_add,lattice_add,← he,← he]
    exact Subtype.ext (map_add w.val _ _)

end CatLib.WZW.TypeC

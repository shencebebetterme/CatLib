/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:57:32 +08:00
-/
module

public import CatLib.GroupTheory.CoprimeCommutator
public import Mathlib.Data.Nat.Factorization.Basic

/-! # When centralizing the minimal normal subgroups forces an abelian radical

Let S be a solvable normal subgroup of a finite group G. Suppose all
nilpotent normal subgroups of G inside S are abelian, and every minimal
normal subgroup of G inside S is centralized by S. A maximal abelian
normal subgroup F of G inside S must then equal S.

Indeed, for a minimal normal section M/F in S/F of prime exponent p,
the norm argument kills the commutator of M with the prime-to-p part of F.
Thus M modulo its center is a p-group. Now M is nilpotent and therefore
abelian, contradicting maximality.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Subgroup
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [Finite G] {F M S : Subgroup G}

section Coprime

variable [F.Normal] [M.Normal] [IsMulCommutative F] {p : ℕ}
    (hp : p.Prime) (hpow : ∀ x ∈ M, ∃ j : ℕ, x ^ (p ^ j) ∈ F)
    (hfixed : ∀ D : Subgroup G, D.Normal → D ≠ ⊥ → D ≤ F →
      ∃ x ∈ D, x ≠ 1 ∧ x ∈ Subgroup.centralizer (M : Set G))

include hp hpow hfixed

/-- All elements of F of order prime to p commute with M. -/
theorem centralizes_coprime_torsion {n : ℕ} (hn : p.Coprime n) :
    M ≤ Subgroup.centralizer (killedBy F n : Set G) := by
  let T := killedBy F n
  have le : ⁅M,T⁆ ≤ T := le_normalizer_iff_commutator_le_right.mp
    (by rw [normalizer_eq_top]; exact le_top)
  have sub : T ≤ F := fun _ h => h.1
  apply commutator_eq_bot_iff_le_centralizer.mp
  by_contra ne
  obtain ⟨x,hx,hne,hc⟩ := hfixed _ inferInstance ne (le.trans sub)
  exact hne (coprime_fixed_commutator_eq_one hp hpow hn
    (commutator_mono_right sub hx) (le hx).2 hc)

/-- A p-group acting modulo an abelian subgroup F as above forces the
whole extension to be nilpotent. No assumption that F is a p-group is used. -/
theorem nilpotent_of_coprime_fixed : Group.IsNilpotent M := by
  have : Fact p.Prime := ⟨hp⟩
  apply Group.of_quotient_center_nilpotent
  apply IsPGroup.isNilpotent (p := p)
  intro x
  obtain ⟨m,rfl⟩ := QuotientGroup.mk'_surjective (center M) x
  obtain ⟨j,hj⟩ := hpow m.val m.property
  let y := m.val ^ (p ^ j)
  obtain ⟨r,n,hpn,he⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos y).ne' p hp.ne_one
  have hy : y ^ (p ^ r) ∈ killedBy F n := by
    refine ⟨F.pow_mem hj _,?_⟩
    rw [← pow_mul,← he,pow_orderOf_eq_one]
  have hcen := centralizes_coprime_torsion hp hpow hfixed (hp.coprime_iff_not_dvd.mpr hpn)
  refine ⟨j+r,?_⟩
  rw [← map_pow,pow_add,pow_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.mem_center_iff.mpr
  intro t
  exact Subtype.ext (mem_centralizer_iff.mp (hcen t.property) _ hy).symm

end Coprime

/-- A local form of the radical criterion. It is enough that every
nontrivial normal subgroup inside S have a nonidentity S-fixed point. -/
theorem normal_solvable_abelian_of_fixed [hS : S.Normal] [Group.IsSolvable S]
    (hab : ∀ N : Subgroup G, N.Normal → N ≤ S → Group.IsNilpotent N → IsMulCommutative N)
    (hfixed : ∀ D : Subgroup G, D.Normal → D ≠ ⊥ → D ≤ S →
      ∃ x ∈ D, x ≠ 1 ∧ x ∈ Subgroup.centralizer (S : Set G)) :
    IsMulCommutative S := by
  obtain ⟨F,⟨hF,hFS,hcomm⟩,hmax⟩ :=
    (Set.toFinite {F : Subgroup G | F.Normal ∧ F ≤ S ∧ IsMulCommutative F}).exists_maximal
      ⟨⊥,inferInstance,bot_le,inferInstance⟩
  by_cases hle : S ≤ F
  · rwa [le_antisymm hle hFS]
  let π := QuotientGroup.mk' F
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective F
  have hker : π.ker = F := QuotientGroup.ker_mk' F
  have hne : S.map π ≠ ⊥ := by
    rw [Ne,Subgroup.map_eq_bot_iff,hker]
    exact hle
  have hn : (S.map π).Normal := hS.map π hπ
  have hs : Group.IsSolvable (S.map π) :=
    Group.isSolvable_of_surjective (π.subgroupMap_surjective S)
  obtain ⟨N,p,hN,nz,le,_,hp,_,pow⟩ := exists_minimal_normal_elementary (S.map π) hne
  let M := N.comap π
  have hFM : F ≤ M := hker.ge.trans (N.ker_le_comap π)
  have hMS : M ≤ S := by
    have h := comap_mono (f := π) le
    rwa [comap_map_eq,hker,sup_eq_left.mpr hFS] at h
  have hpow (x : G) (hx : x ∈ M) : ∃ j : ℕ, x ^ (p ^ j) ∈ F := by
    refine ⟨1,?_⟩
    rw [pow_one,← hker,MonoidHom.mem_ker,map_pow]
    exact congrArg Subtype.val (pow ⟨π x,hx⟩)
  have nil : Group.IsNilpotent M := by
    apply nilpotent_of_coprime_fixed hp hpow
    intro D n z d
    obtain ⟨x,hx,ne,hc⟩ := hfixed D n z (d.trans hFS)
    exact ⟨x,hx,ne,centralizer_le (show (M : Set G) ⊆ S from hMS) hc⟩
  have hMF : M ≤ F := hmax ⟨inferInstance,hMS,hab M inferInstance hMS nil⟩ hFM
  apply (nz _).elim
  apply comap_injective hπ
  rw [MonoidHom.comap_bot,hker]
  exact le_antisymm hMF hFM

/-- In particular the solvable radical is abelian, hence nilpotent, if
all nilpotent normal subgroups are abelian and the radical centralizes
each minimal normal elementary abelian subgroup. -/
theorem solvableRadical_isMulCommutative (G : Type*) [Group G] [Finite G]
    (hab : ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → IsMulCommutative N)
    (hc : ∀ (A : Subgroup G) (p : ℕ), A.Normal → A ≠ ⊥ → A ≤ solvableRadical G →
      (∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K) →
      p.Prime → IsMulCommutative A → (∀ x : A, x ^ p = 1) →
      solvableRadical G ≤ Subgroup.centralizer (A : Set G)) :
    IsMulCommutative (solvableRadical G) := by
  apply normal_solvable_abelian_of_fixed (fun N hN _ => hab N hN)
  intro D hD ne le
  have hs : Group.IsSolvable D :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective le)
  obtain ⟨A,p,n,z,d,m,hp,ab,pow⟩ := exists_minimal_normal_elementary D ne
  have cent := le_centralizer_iff.mp (hc A p n z (d.trans le) m hp ab pow)
  obtain ⟨x,hx⟩ := ne_bot_iff_exists_ne_one.mp z
  exact ⟨x.val,d x.property,(fun e => hx (Subtype.ext e)),cent x.property⟩

end CatLib

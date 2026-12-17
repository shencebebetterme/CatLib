/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:16:00 +08:00
-/
module

public import CatLib.GroupTheory.SymplecticUnique
public import CatLib.GroupTheory.SymplecticLevi
public import CatLib.GroupTheory.SymplecticRankTwo
import CatLib.GroupTheory.SolvableRadical

/-! # Rank two in even characteristic

A translation subgroup has a unique fixed point in an action of the
possible prime-power degree. Its abelian overgroup fixes the same point,
hence so does the block diagonal SL₂. This contradicts solvability of
the stabilizer.
-/

public section
namespace CatLib.SymplecticPrime

open Matrix Subgroup
open scoped MatrixGroups

universe w
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Finite F]

private theorem no_fixed {S : Type*} [Group S] [Finite S] (f : SL(2,F) →* S)
    (cent : f.ker ≤ center SL(2,F)) (hq : 4 ≤ Nat.card F) (J : Subgroup S)
    (sol : Group.IsSolvable J) (x : S ⧸ J) (fix : ∀ g, f g • x = x) : False := by
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  let g := (MulAut.conj y⁻¹).toMonoidHom.comp f
  have ker : g.ker ≤ center SL(2,F) := by
    rw [MonoidHom.ker_comp_of_injective f _ (MulAut.conj y⁻¹).injective]
    exact cent
  have top : J.comap g = ⊤ := by
    apply top_unique
    intro a _
    have h : y⁻¹ * (f a * y) ∈ J := QuotientGroup.eq.mp (fix a).symm
    change y⁻¹ * f a * (y⁻¹)⁻¹ ∈ J
    rwa [inv_inv,mul_assoc]
  have : Group.IsSolvable g.ker :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective ker)
  have : Group.IsSolvable (J.comap g) := solvable_comap g J
  let π := QuotientGroup.mk' (center SL(2,F))
  have proper := PSL2Prime.proper_of_solvable hq ((J.comap g).map π)
    (Group.isSolvable_of_surjective (π.subgroupMap_surjective _))
  rw [top] at proper
  exact proper (map_top_of_surjective π (QuotientGroup.mk'_surjective _))

/-- In rank two, the unique common fixed point of the upper
translations must have a nonsolvable stabilizer. -/
theorem even_two (N : Subgroup (symplecticGroup ι F)) [N.Normal]
    (cent : N ≤ center (symplecticGroup ι F)) (hn : Nat.card ι = 2)
    (hq : 4 ≤ Nat.card F) (even : Even (Nat.card F)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card (symplecticGroup ι F ⧸ N) ∧
      SatisfiesMp.{w} (symplecticGroup ι F ⧸ N) p ∧ SatisfiesCp (symplecticGroup ι F ⧸ N) p := by
  obtain ⟨p,hp,nt,d⟩ := fourth_prime (by omega : 2 ≤ Nat.card F)
  obtain ⟨m,cop,bound⟩ := fourth_bound N hn hp nt d
  obtain ⟨E,_,_,_,_,dim,size⟩ := PSLPrime.exists_extension F (by decide : 0 < 2)
  let e : Fin 2 ⊕ Fin 0 ≃ ι := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card, hn])
  let b := Module.finBasisOfFinrankEq F E dim
  let π := QuotientGroup.mk' N
  let f := π.comp (embedSL2 e b)
  have ker : f.ker ≤ center SL(2,E) := by
    unfold f π
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    exact (comap_mono cent).trans (comap_center_le_center (embedSL2_injective e b))
  rw [← size] at d bound
  obtain ⟨div,mp⟩ := SL2Section.multiplier.{w} f ker hp nt cop d bound
  refine ⟨p,hp,div,mp,?_⟩
  intro J sol i eq
  have dv := J.index_dvd_card.trans bound
  rw [eq] at dv
  have idx := ((hp.coprime_iff_not_dvd.mpr cop).pow_left i).dvd_of_dvd_mul_left dv
  rw [← eq] at idx
  have evenE : Even (Nat.card E) := by rw [size,sq]; exact even.mul_right _
  have co : (Nat.card E).Coprime J.index :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_right idx
  obtain ⟨x,fix,unique⟩ := unique_fixed f ker (by rw [size]; nlinarith) evenE J sol
    (Nat.le_of_dvd (Nat.succ_pos _) idx) co
  have all {g : symplecticGroup ι F} (hg : Upper g) : π g • x = x := by
    apply unique
    intro a
    have c := (upper_commute (upper_transfer e b a) hg).map π
    change f (SpecialLinearGroup.transvection zero_ne_one a) * π g = π g * _ at c
    rw [← mul_smul,c,mul_smul]
    exact congrArg (fun y => π g • y) (fix a)
  let u : Fin 2 ≃ ι := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hn])
  have lker : (π.comp (levi u (F := F))).ker ≤ center SL(2,F) := by
    unfold π
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    exact (comap_mono cent).trans (comap_center_le_center (levi_injective u))
  apply no_fixed _ lker hq J sol x
  intro g
  apply unique
  intro a
  have h := all (levi_normalizes u g (upper_transfer e b a))
  rw [map_mul,map_mul,map_inv,map_inv,mul_smul,mul_smul,inv_smul_eq_iff] at h
  exact h

end CatLib.SymplecticPrime

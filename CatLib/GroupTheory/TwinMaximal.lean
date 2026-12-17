/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:12:29 +08:00
-/
module

public import CatLib.GroupTheory.TwinBlocks
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Intermediate stabilizers and cyclic quotients

For F ≤ K ≤ H one can restrict the action of H to K, retaining the
multiplication on F. The resulting block embedding realizes the subgroup
interval used in Corollary II.12 of Gai, Schäfer-Nameki and Warman,
*Twin Algebras*, arXiv:2605.31602. If the interval has only its endpoints,
every nonidentity element of H/F generates H/F.
-/

@[expose] public section
namespace CatLib
variable {G : Type*} [Group G]

section
variable {F H : Subgroup G} [(F.subgroupOf H).Normal]
    (le : F ≤ H) (no : ∀ K : Subgroup G, F ≤ K → K ≤ H → K = F ∨ K = H)
include le no

/-- If [F,H] has only its endpoints, each subgroup of H/F is either
the trivial subgroup or all of H/F, by the subgroup correspondence. -/
theorem quotient_subgroup_eq_bot_or_top (L : Subgroup (H ⧸ F.subgroupOf H)) :
    L = ⊥ ∨ L = ⊤ := by
  let S := L.comap (QuotientGroup.mk' (F.subgroupOf H))
  have lower : F ≤ S.map H.subtype :=
    calc
      F = (F.subgroupOf H).map H.subtype := (Subgroup.map_subgroupOf_eq_of_le le).symm
      _ ≤ S.map H.subtype := Subgroup.map_mono (QuotientGroup.le_comap_mk' _ L)
  have inj := Subgroup.comap_injective (QuotientGroup.mk'_surjective (F.subgroupOf H))
  rcases no _ lower (Subgroup.map_subtype_le S) with bot | top
  · left
    apply inj
    rw [MonoidHom.comap_bot, QuotientGroup.ker_mk', ← Subgroup.map_subtype_inj,
      Subgroup.map_subgroupOf_eq_of_le le]
    exact bot
  · right
    apply inj
    rw [Subgroup.comap_top, ← Subgroup.map_subtype_inj, Subgroup.map_top, Subgroup.range_subtype]
    exact top

/-- If F ◁ H and no subgroup lies strictly between F and H, then H/F
is cyclic. The case F = H gives the trivial cyclic group. -/
theorem quotient_isCyclic_of_no_intermediate : IsCyclic (H ⧸ F.subgroupOf H) := by
  cases subsingleton_or_nontrivial (H ⧸ F.subgroupOf H) with
  | inl trivial => exact isCyclic_of_subsingleton
  | inr nontrivial =>
    obtain ⟨q, hq⟩ := exists_ne (1 : H ⧸ F.subgroupOf H)
    exact isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨q, (quotient_subgroup_eq_bot_or_top le no (Subgroup.zpowers q)).resolve_left
        (Subgroup.zpowers_ne_bot.mpr hq)⟩

end

namespace TwistedEtaleDatum
variable {U : Type*} [CommGroup U] {ω : G → G → G → U} (P : TwistedEtaleDatum ω)

/-- When every intermediate stabilizer K is F or H, the quotient H/F
of the stabilizer by the support of the block is cyclic. -/
theorem quotient_isCyclic_of_no_intermediate
    (no : ∀ K : Subgroup G, P.F ≤ K → K ≤ P.H → K = P.F ∨ K = P.H) :
    IsCyclic (P.H ⧸ P.F.subgroupOf P.H) :=
  CatLib.quotient_isCyclic_of_no_intermediate P.le no

/-- For F ≤ K ≤ H set P|K = (K,F,γ,R|_{K×F}). The multiplication
and all transport maps indexed by elements of K are unchanged. -/
def restrictStabilizer (K : Subgroup G) (le : P.F ≤ K) (sub : K ≤ P.H) :
    TwistedEtaleDatum ω where
  H := K
  F := P.F
  le := le
  normal x := P.normal (Subgroup.inclusion sub x)
  γ := P.γ
  assoc := P.assoc
  R x := P.R (Subgroup.inclusion sub x)
  action x y := P.action (Subgroup.inclusion sub x) (Subgroup.inclusion sub y)
  product x := P.product (Subgroup.inclusion sub x)
  comm := P.comm

/-- The identity on the F-graded lines gives a block embedding
A(H,F,γ,R) → A(K,F,γ,R|_{K×F}) with all change-of-basis scalars c(a) = 1. -/
theorem restrictStabilizer_embedding (n : IsNormalizedAssociator ω)
    (K : Subgroup G) (le : P.F ≤ K) (sub : K ≤ P.H) :
    P.BlockEmbedding (P.restrictStabilizer K le sub) 1 1 (fun _ => 1) := by
  let D := P.restrictStabilizer K le sub
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stabilizerAt_one, stabilizerAt_one]
    exact sub
  · rw [supportAt_one, supportAt_one]
    exact le_rfl
  · intro a b _ _
    rw [mul_one, one_mul, one_mul]
    rfl
  · intro a t ha ht
    rw [stabilizerAt_one] at ht
    have ha' := (P.active_identity a).mp ha
    rw [mul_one, one_mul, P.blockAction_identity n, D.blockAction_identity n,
      P.transportCoeff_of_mem (sub ht) ha', D.transportCoeff_of_mem ht ha']
    rfl

end TwistedEtaleDatum
end CatLib

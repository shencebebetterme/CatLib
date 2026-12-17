/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:51:40 +08:00
-/
module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Passing from central p-elements to a central extension

When the p-elements of a normal subgroup are central, Burnside transfer
gives a characteristic normal p-complement. After factoring out this
complement, the image of the subgroup is central. This is the passage
to a central extension used in Howlett–Isaacs, Theorem 7.3, Step 3.
-/

public section
namespace CatLib

open Subgroup

variable {H : Type*} [Group H] [Finite H] {p : ℕ} [prime : Fact p.Prime]

omit [Finite H] in
/-- A normal p-complement cut out by a homomorphism to a p-group
is characteristic, since every p′-element maps trivially. -/
theorem characteristic_ker_of_pgroup {P : Type*} [Group P] (g : H →* P)
    (pg : IsPGroup p P) (cop : ¬ p ∣ Nat.card g.ker) :
    g.ker.Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro a x hx
  change g (a x) = 1
  obtain ⟨n, hn⟩ := pg (g (a x))
  have pow : g (a x) ^ Nat.card g.ker = 1 := by
    rw [← map_pow, ← map_pow, show x ^ Nat.card g.ker = 1 from
      congrArg g.ker.subtype (pow_card_eq_one' (x := (⟨x, hx⟩ : g.ker))), map_one, map_one]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((prime.out.coprime_iff_not_dvd.mpr cop).pow_left n)
    (orderOf_dvd_of_pow_eq_one hn) (orderOf_dvd_of_pow_eq_one pow))

/-- A normal subgroup with central p-elements becomes central after
dividing out a normal p′-subgroup of the ambient group. -/
theorem exists_central_quotient (N : Subgroup H) [N.Normal]
    (cent : ∀ x : H, x ∈ N → ∀ n : ℕ, x ^ p ^ n = 1 → x ∈ center H) :
    ∃ (T : Subgroup H) (_ : T.Normal), T ≤ N ∧ (¬ p ∣ Nat.card T) ∧
      N.map (QuotientGroup.mk' T) ≤ center (H ⧸ T) := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := N)
  have pc (x : P) : (x.val : H) ∈ center H := by
    obtain ⟨n, eq⟩ := P.2 x
    exact cent _ x.val.property n (congrArg (N.subtype.comp P.1.subtype) eq)
  have hp : normalizer (P : Set N) ≤ centralizer (P : Set N) := by
    intro x _
    apply mem_centralizer_iff.mpr
    intro y hy
    exact Subtype.ext (mem_center_iff.mp (pc ⟨y,hy⟩) x.val).symm
  let g := MonoidHom.transferSylow P hp
  have cop : ¬ p ∣ Nat.card g.ker := MonoidHom.not_dvd_card_ker_transferSylow P hp
  let := characteristic_ker_of_pgroup g P.2 cop
  let T := g.ker.map N.subtype
  refine ⟨T, inferInstance, map_subtype_le _, fun h => cop
    (h.trans (g.ker.card_map_dvd N.subtype)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have dec : IsComplement' g.ker P.1 := MonoidHom.ker_transferSylow_isComplement' P hp
  obtain ⟨⟨z, y⟩, eq, _⟩ := (isComplement'_def.mp dec).existsUnique (⟨x, hx⟩ : N)
  have mul : (z.val : H) * (y.val : H) = x := congrArg N.subtype eq
  have kill : QuotientGroup.mk' T (z.val : H) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨z.val, z.property, rfl⟩
  rw [← mul, map_mul, kill, one_mul]
  exact map_center_le_center (QuotientGroup.mk'_surjective T)
    (mem_map_of_mem _ (pc y))

end CatLib

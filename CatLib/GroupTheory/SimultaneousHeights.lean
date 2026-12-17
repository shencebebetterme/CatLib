/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:15:38 +08:00
-/
module

public import CatLib.GroupTheory.TwoHeightAbelianization
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.GroupTheory.Index

/-! # Simultaneous realization of two-heights with a common quotient

Fix any finite group `G` and a central element `z` of square one. For a
finite family of prescribed heights, construct groups of the same order
with central involutions of those heights after abelianization. All their
central products with `(G,z)` are isomorphic.
-/

@[expose] public section
noncomputable section
namespace CatLib

/-- A nontrivial central involution with prescribed height in the abelianization. -/
structure HeightWitness (r : ℕ∞) where
  Γ : Type
  [group : Group Γ]
  [finite : Finite Γ]
  c : Γ
  ne : c ≠ 1
  sq : c ^ 2 = 1
  central : ∀ g, Commute c g
  height : twoHeight (Abelianization.of c) = r

attribute [instance] HeightWitness.group HeightWitness.finite

namespace HeightWitness
open DihedralGroup
open scoped commutatorElement

/-- A middle residue in a cyclic two-group realizes each finite height. -/
def cyclic (k : ℕ) : HeightWitness k where
  Γ := Multiplicative (ZMod (2 ^ (k + 1)))
  c := Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 1))) ^ k)
  ne := by
    intro h
    have bad := twoHeight_zmod k
    rw [h, twoHeight_one] at bad
    exact ENat.natCast_ne_top _ bad.symm
  sq := by
    apply Multiplicative.toAdd.injective
    change 2 • ((2 : ZMod (2 ^ (k + 1))) ^ k) = 0
    rw [nsmul_eq_mul, Nat.cast_ofNat, ← pow_succ']
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ (k+1))
  central _ := mul_comm _ _
  height := (twoHeight_of_commGroup _).trans (twoHeight_zmod k)

/-- The half-turn in the symmetry group of the square is a nontrivial
commutator, representing infinite height. -/
def dihedral : HeightWitness ⊤ where
  Γ := DihedralGroup 4
  c := r 2
  ne := by decide
  sq := by decide
  central := by
    intro g
    cases g with
    | r i => exact congrArg DihedralGroup.r (add_comm 2 i)
    | sr i =>
      change sr (i - 2) = sr (i + 2)
      rw [sub_eq_add_neg, show -(2 : ZMod 4) = 2 by decide]
  height := by
    apply (twoHeight_of_eq_top_iff (by decide : (r 2 : DihedralGroup 4) ^ 2 = 1)).mpr
    rw [show (r 2 : DihedralGroup 4) = ⁅(r 1 : DihedralGroup 4), (sr 0 : DihedralGroup 4)⁆ by decide]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Every height has a finite witness. -/
def ofHeight (r : ℕ∞) : HeightWitness r := by
  by_cases h : r = ⊤
  · exact h.symm ▸ dihedral
  · exact (ENat.ne_top_iff_exists.mp h).choose_spec ▸ cyclic _

variable {r : ℕ∞}

/-- Adjoining a direct factor with trivial mark preserves the height. -/
def inflate (W : HeightWitness r) (K : Type) [Group K] [Finite K] : HeightWitness r where
  Γ := W.Γ × K
  c := (W.c, 1)
  ne h := W.ne (congrArg Prod.fst h)
  sq := Prod.ext W.sq (one_pow _)
  central x := Prod.ext (W.central x.1).eq ((one_mul _).trans (mul_one _).symm)
  height := by rw [twoHeight_of_prod, map_one, twoHeight_one, min_eq_left le_top, W.height]

variable {G : Type*} [Group G] (z : G)

/-- A small model of the central product with a witness. -/
structure Target (W : HeightWitness r) where
  K : Type
  [group : Group K]
  [finite : Finite K]
  π : G × W.Γ →* K
  surj : Function.Surjective π
  ker : π.ker = Subgroup.zpowers (z, W.c)

attribute [instance] Target.group Target.finite

/-- Only the extra direct factors must be small, so shrink each quotient. -/
def target [Finite G] (central : ∀ g, Commute z g) (W : HeightWitness r) : Target z W := by
  let Z := Subgroup.zpowers (z, W.c)
  have h : Z ≤ Subgroup.center (G × W.Γ) :=
    Subgroup.zpowers_le.mpr (Subgroup.mem_center_iff.mpr fun g =>
      Prod.ext (central g.1).eq.symm (W.central g.2).eq.symm)
  letI := Subgroup.normal_of_le_center h
  let e : Shrink.{0} ((G × W.Γ) ⧸ Z) ≃* ((G × W.Γ) ⧸ Z) := Shrink.mulEquiv
  letI : Finite (Shrink.{0} ((G × W.Γ) ⧸ Z)) := Finite.of_equiv _ e.symm.toEquiv
  refine ⟨_, e.symm.toMonoidHom.comp (QuotientGroup.mk' Z),
    e.symm.surjective.comp (QuotientGroup.mk'_surjective Z), ?_⟩
  ext x
  change e.symm (QuotientGroup.mk x) = 1 ↔ x ∈ Z
  rw [map_eq_one_iff _ e.symm.injective, QuotientGroup.eq_one_iff]

variable {z} {W : HeightWitness r}

/-- Enlarging the witness by a factor with trivial mark enlarges its quotient
by precisely that factor. -/
def Target.inflate (Q : Target z W) (L : Type) [Group L] [Finite L] :
    Target z (W.inflate L) := by
  let π : G × (W.Γ × L) →* Q.K × L := {
    toFun x := (Q.π (x.1,x.2.1),x.2.2)
    map_one' := Prod.ext Q.π.map_one rfl
    map_mul' x y := Prod.ext (map_mul Q.π (x.1,x.2.1) (y.1,y.2.1)) rfl }
  refine ⟨Q.K × L, π, ?_, ?_⟩
  · rintro ⟨y,a⟩
    obtain ⟨⟨g,k⟩,eq⟩ := Q.surj y
    exact ⟨(g,k,a),Prod.ext eq rfl⟩
  · refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
    · rintro ⟨g,k,a⟩ h
      change (Q.π (g,k),a) = (1,1) at h
      have hp : (g,k) ∈ Subgroup.zpowers (z, W.c) := by
        rw [← Q.ker]
        exact congrArg Prod.fst h
      obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hp
      refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
      change (z,(W.c,(1 : L))) ^ m = (g,k,a)
      let ι : G × W.Γ →* G × W.Γ × L := {
        toFun y := (y.1,y.2,1)
        map_one' := rfl
        map_mul' _ _ := Prod.ext rfl (Prod.ext rfl (one_mul _).symm) }
      change ι (z,W.c) ^ m = _
      rw [← map_zpow, hm]
      exact Prod.ext rfl (Prod.ext rfl (congrArg Prod.snd h).symm)
    · have hp : (z,W.c) ∈ Q.π.ker := Q.ker.symm ▸ Subgroup.mem_zpowers _
      exact Prod.ext (show Q.π (z,W.c) = 1 from hp) rfl

theorem Target.card [Finite G] (Q : Target z W) (sq : z ^ 2 = 1) :
    Nat.card W.Γ = (2 * Nat.card Q.K) / Nat.card G := by
  have h := Subgroup.card_ker_mul_card_of_surjective Q.surj
  have ord : orderOf (z,W.c) = 2 :=
    orderOf_eq_prime (Prod.ext sq W.sq) (fun e => W.ne (congrArg Prod.snd e))
  rw [Q.ker, Nat.card_zpowers, ord, Nat.card_prod] at h
  rw [h, Nat.mul_div_cancel_left _ Nat.card_pos]

/-- A single quotient group realizes every height in a finite family.
In the `i`th witness adjoin all the other quotients as direct factors. -/
theorem simultaneous [Finite G] (z : G) (sq : z ^ 2 = 1) (central : ∀ g, Commute z g)
    {ι : Type} [Finite ι] (f : ι → ℕ∞) :
    ∃ (n : ℕ) (H : Type) (_ : Group H) (_ : Finite H), ∀ i,
      ∃ W : HeightWitness (f i), Nat.card W.Γ = n ∧
        ∃ π : G × W.Γ →* H, Function.Surjective π ∧ π.ker = Subgroup.zpowers (z,W.c) := by
  classical
  let W (i : ι) := ofHeight (f i)
  let Q (i : ι) := target z central (W i)
  let K (i : ι) := (Q i).K
  let H := ∀ i, K i
  refine ⟨(2 * Nat.card H) / Nat.card G, H, inferInstance, inferInstance, ?_⟩
  intro i
  let L := ∀ j : {j // j ≠ i}, K j
  let E : H ≃* K i × L := { toEquiv := Equiv.piSplitAt i K, map_mul' _ _ := rfl }
  let P := (Q i).inflate L
  refine ⟨(W i).inflate L, ?_, E.symm.toMonoidHom.comp P.π,
    E.symm.surjective.comp P.surj, ?_⟩
  · rw [P.card sq, Nat.card_congr E.toEquiv]
    rfl
  · ext x
    change E.symm (P.π x) = 1 ↔ _
    erw [map_eq_one_iff _ E.symm.injective]
    exact SetLike.ext_iff.mp P.ker x

end HeightWitness
end CatLib

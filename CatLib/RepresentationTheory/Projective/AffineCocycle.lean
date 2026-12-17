/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:00:38 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CharacterTranslation
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-! # The affine character cocycle on the centralizer quotient

The linear action is contragredient conjugation on the character group.
When lifts of the centralizer commute with the subgroup, the translation
term of the affine action descends to the same quotient. The resulting
cocycle is nonprincipal for a nondegenerate multiplier and a nontrivial
normal subgroup.
-/

@[expose] public section
namespace CatLib.ProjectiveRep

open Subgroup groupCohomology

variable {G k : Type*} [Group G] [Field k] {ψ : G → G → kˣ}
  {A : Subgroup G} [A.Normal]

local notation "C" => centralizer (A : Set G)
local notation "Q" => G ⧸ (C)
local notation "π" => QuotientGroup.mk' (C)

/-- The contragredient action on ordinary linear characters. -/
@[instance_reducible] def characterAction (A : Subgroup G) [A.Normal] (k : Type*) [Field k] :
    MulDistribMulAction (G ⧸ centralizer (A : Set G)) (A →* kˣ) where
  smul q l := l.comp (centralizerAction A q⁻¹).toMonoidHom
  one_smul l := by
    apply MonoidHom.ext
    intro a
    change l (centralizerAction A (1 : G ⧸ centralizer (A : Set G))⁻¹ a) = l a
    simp
  mul_smul q r l := by
    apply MonoidHom.ext
    intro a
    change l (centralizerAction A (q*r)⁻¹ a) =
      l (centralizerAction A r⁻¹ (centralizerAction A q⁻¹ a))
    rw [mul_inv_rev, map_mul, MulAut.mul_apply]
  smul_one q := by ext a; rfl
  smul_mul q l l' := by ext a; rfl

attribute [local instance] characterAction

variable (X : ProjectiveRep ψ) [Nontrivial X.V]
  {χ : A → kˣ} (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b))
  (cent : ∀ z ∈ centralizer (A : Set G), ∀ a : A, ψ z a = ψ a z)

theorem conjugationFactor_fixed {a : A} {z : G} (comm : Commute z (a : G)) :
    MulAut.conjNormal z a = a := by
  apply Subtype.ext
  rw [MulAut.conjNormal_apply, comm.eq, mul_inv_cancel_right]

include cent in
theorem characterTranslation_centralizer {z : G} (hz : z ∈ C) :
    X.characterTranslation mul z = 1 := by
  apply MonoidHom.ext
  intro a
  have comm : Commute z⁻¹ (a : G) := (mem_centralizer_iff.mp ((C).inv_mem hz) _ a.property).symm
  rw [X.characterTranslation_apply, conjugationFactor, conjugationFactor_fixed comm,
    cent z⁻¹ ((C).inv_mem hz)]
  simp

/-- The translation term of the affine action on the centralizer quotient. -/
def affineTranslation (X : ProjectiveRep ψ) [Nontrivial X.V]
    (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b))
    (cent : ∀ z ∈ centralizer (A : Set G), ∀ a : A, ψ z a = ψ a z) (q : Q) : A →* kˣ :=
  Quotient.liftOn' q (X.characterTranslation mul) (by
    intro g h rel
    have z := X.characterTranslation_centralizer mul cent (QuotientGroup.leftRel_apply.mp rel)
    apply MonoidHom.ext
    intro a
    have e := X.characterTranslation_mul mul g (g⁻¹ * h) a
    rw [z, mul_inv_cancel_left, MonoidHom.one_apply, one_mul] at e
    exact e.symm)

theorem affineTranslation_mk (g : G) :
    X.affineTranslation mul cent (π g) = X.characterTranslation mul g := rfl

theorem affineTranslation_cocycle : IsMulCocycle₁ (X.affineTranslation mul cent) := by
  intro r s
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (C) r
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (C) s
  apply MonoidHom.ext
  intro a
  exact X.characterTranslation_mul mul g h a

/-- Restrict to the stabilizer of a nonidentity element. Every
coboundary evaluates to one on such a pair, in contradiction with
nondegeneracy of the projective basis. -/
theorem affineTranslation_nonprincipal [Finite G]
    (b : Module.Basis G k (Module.End k X.V)) (hb : ∀ g, b g = X.ρ g)
    (hcard : (Nat.card G : k) ≠ 0) (ne : A ≠ ⊥) :
    ¬ IsMulCoboundary₁ (X.affineTranslation mul cent) := by
  let := A.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨x, nx⟩ := exists_ne (1 : A)
  obtain ⟨g, hg, bad⟩ := X.exists_noncommuting_lift b hb hcard x.val
    (fun eq => nx (Subtype.ext eq))
  have c : Commute g (x : G) := mem_centralizer_singleton_iff.mp hg
  have fix := conjugationFactor_fixed c
  rintro ⟨l, principal⟩
  have e := DFunLike.congr_fun (principal (π g⁻¹)) x
  change l (MulAut.conjNormal (g⁻¹)⁻¹ x) / l x = X.characterTranslation mul g⁻¹ x at e
  rw [X.characterTranslation_apply, conjugationFactor, inv_inv, fix] at e
  exact bad (X.commute_of_commutatorScalar_eq_one c (by simpa [commutatorScalar] using e.symm))

end CatLib.ProjectiveRep

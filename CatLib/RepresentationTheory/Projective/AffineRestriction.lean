/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:06:33 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.AffineCohomology
public import CatLib.RepresentationTheory.Projective.AffineTransitive

/-! # The character cocycle on nonsolvable subgroups

Liebler and Yellen, *In search of nonsolvable groups of central type*,
Lemma 2.4. If the action on the torsor of projective characters is
transitive with solvable stabilizer, a nonsolvable subgroup cannot have
a fixed point. Hence the translation cocycle stays nonprincipal on every
such subgroup. We do not need subnormality for this conclusion.
-/

@[expose] public section
namespace CatLib.ProjectiveRep

open Subgroup groupCohomology

attribute [local instance] characterAction

section Restriction

variable {G k : Type*} [Group G] [Field k] {ψ : G → G → kˣ}
  {A : Subgroup G} [A.Normal] (X : ProjectiveRep ψ) [Nontrivial X.V]
  {χ : A → kˣ} (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b))
  (cent : ∀ z ∈ centralizer (A : Set G), ∀ a : A, ψ z a = ψ a z)

local notation "C" => centralizer (A : Set G)
local notation "Q" => G ⧸ (C)
local notation "π" => QuotientGroup.mk' (C)

/-- Restrict the character cocycle to any subgroup of the acting group. -/
theorem affineTranslation_restrict (T : Subgroup (Q)) :
    IsMulCocycle₁ (fun t : T => X.affineTranslation mul cent t.val) :=
  fun s t => X.affineTranslation_cocycle mul cent s.val t.val

/-- A fixed point makes a subgroup conjugate into the image of the
inertia group. A nonsolvable subgroup therefore has no fixed point. -/
theorem affineTranslation_nonprincipal_subgroup (J : Subgroup G)
    (stab : ∀ g, X.characterTranslation mul g = 1 → g ∈ J)
    (solv : Group.IsSolvable J)
    (trans : @MulAction.IsPretransitive (Q) (A →* kˣ) (X.affineAction mul cent).toSMul)
    (T : Subgroup (Q)) (ns : ¬ Group.IsSolvable T) :
    ¬ IsMulCoboundary₁ (fun t : T => X.affineTranslation mul cent t.val) := by
  rintro ⟨l, principal⟩
  obtain ⟨r, er⟩ := trans.exists_smul_eq 1 l⁻¹
  have e : X.affineTranslation mul cent r = l⁻¹ :=
    (one_mul (X.affineTranslation mul cent r)).symm.trans er
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (C) r
  have fix (t : T) : X.affineTranslation mul cent (t.val * π g) =
      X.affineTranslation mul cent (π g) := by
    rw [X.affineTranslation_cocycle mul cent t.val (π g), e,
      ← show t • l / l = X.affineTranslation mul cent t.val from principal t]
    apply MonoidHom.ext
    intro a
    let b := centralizerAction A t.val⁻¹ a
    change (l b)⁻¹ * (l b / l a) = (l a)⁻¹
    rw [div_eq_mul_inv, inv_mul_cancel_left]
  let c := MulAut.conj (π g)⁻¹
  have le : T ≤ (J.map π).comap c.toMonoidHom := by
    intro x hx
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (C) x
    have eq := fix (⟨π u, hx⟩ : T)
    change X.affineTranslation mul cent (π u * π g) = X.affineTranslation mul cent (π g) at eq
    rw [← map_mul, X.affineTranslation_mk, X.affineTranslation_mk] at eq
    have j := QuotientGroup.eq.mp (X.characterTranslation_coset_eq mul J stab eq.symm)
    refine ⟨g⁻¹ * (u * g), j, ?_⟩
    change π (g⁻¹ * (u * g)) = (π g)⁻¹ * π u * (π g)⁻¹⁻¹
    rw [map_mul, map_mul, map_inv, inv_inv, mul_assoc]
  let : Group.IsSolvable (J.map π) :=
    Group.isSolvable_of_surjective ((π).subgroupMap_surjective J)
  let : Group.IsSolvable ((J.map π).comap c.toMonoidHom) :=
    Group.isSolvable_of_isSolvable_injective
      (c.toMonoidHom.subgroupComap_injective (J.map π) c.injective)
  exact ns (Group.isSolvable_of_isSolvable_injective (inclusion_injective le))

end Restriction

variable {G k : Type} [Group G] [Field k] {ψ : G → G → kˣ} {A : Subgroup G} [A.Normal]

/-- The dual character representation restricted to a subgroup. -/
noncomputable abbrev subgroupCharacterRepresentation (A : Subgroup G) [A.Normal]
    (k : Type) [Field k] (T : Subgroup (G ⧸ centralizer (A : Set G))) :=
  Rep.ofMulDistribMulAction T (A →* kˣ)

/-- The resulting nonzero first cohomology on every nonsolvable subgroup. -/
theorem nontrivial_character_H1_subgroup (X : ProjectiveRep ψ) [Nontrivial X.V]
    {χ : A → kˣ} (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b))
    (cent : ∀ z ∈ centralizer (A : Set G), ∀ a : A, ψ z a = ψ a z)
    (J : Subgroup G) (stab : ∀ g, X.characterTranslation mul g = 1 → g ∈ J)
    (solv : Group.IsSolvable J)
    (trans : @MulAction.IsPretransitive (G ⧸ centralizer (A : Set G)) (A →* kˣ)
      (X.affineAction mul cent).toSMul)
    (T : Subgroup (G ⧸ centralizer (A : Set G))) (ns : ¬ Group.IsSolvable T) :
    Nontrivial (H1 (subgroupCharacterRepresentation A k T)) := by
  have h := H1_ne_zero_of_nonprincipal (X.affineTranslation_restrict mul cent T)
    (X.affineTranslation_nonprincipal_subgroup mul cent J stab solv trans T ns)
  exact ⟨_, 0, h⟩

end CatLib.ProjectiveRep

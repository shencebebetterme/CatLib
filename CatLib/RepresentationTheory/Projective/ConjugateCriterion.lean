/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:45:00 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.RegularDegree
public import CatLib.RepresentationTheory.Projective.Conjugate
public import CatLib.Models.FiniteGroupRepresentations.ModuleDegreeTransport
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # Conjugacy from the translated regular modules (EGNO 7.12.24)

A module equivalence identifying the two regular function modules up to
translation induces a degree-conjugating isomorphism of their endomorphism
algebras. Comparing the homogeneous bases recovers both the conjugacy of
subgroups and the coboundary relating their multipliers.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open CategoryTheory MonoidalCategory MonoidalLeftAction
open FiniteGroupRepresentations FiniteGroupRepresentations.ModuleFrame
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {H K : Subgroup G}
    {ψ : H → H → kˣ} {χ : K → K → kˣ}
    (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ) (h1 : ψ 1 1 = 1)
    (hχ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) K χ) (h1' : χ 1 1 = 1)

local notation "R" => regular hψ h1
local notation "S" => regular hχ h1'
local notation "t" => regularBasis hψ h1
local notation "b" => regularBasis hχ h1'
local notation "A" => Mon.X (functionAlgebra k G)

/-- Compare two projective bases after an equivalence on the endomorphism
spaces. The comparison of their labels gives an injection of subgroups,
and their common dimension makes this injection surjective. -/
theorem conjugate_of_regular_basis (x : G)
    (W : ((R).A ⟶ (R).A) ≃ₗ[k] ((S).A ⟶ (S).A))
    (mul : ∀ g h : H, W (t g) ≫ W (t h) = (ψ g h : k) • W (t (g * h)))
    (homogeneous : ∀ g : H, proj (S) (x⁻¹ * g.val * x) ≫ W (t g) =
      (A) ⊴ₗ W (t g) ≫ (S).a) : Conjugate ψ χ := by
  have coeff (g : H) : ∃ (i : K) (a : kˣ),
      i.val = x⁻¹ * g.val * x ∧ W (t g) = (a : k) • b i :=
    regular_homogeneous hχ h1' _ _ (homogeneous g)
      (fun z => (t).ne_zero g (W.injective (z.trans W.map_zero.symm)))
  choose e a he ha using coeff
  have inj : Function.Injective e := by
    intro g h eq
    have hval := congrArg Subtype.val eq
    rw [he, he] at hval
    exact Subtype.ext (mul_left_cancel (mul_right_cancel hval))
  have card : Nat.card H = Nat.card K := by
    rw [← Module.finrank_eq_nat_card_basis (t), ← Module.finrank_eq_nat_card_basis (b)]
    exact W.finrank_eq
  have emul (g h : H) : e (g * h) = e g * e h := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, he, he, he, Subgroup.coe_mul]
    simp only [mul_assoc, mul_inv_cancel_left]
  let E : H ≃* K := { Equiv.ofBijective e ((Nat.bijective_iff_injective_and_card e).mpr
    ⟨inj, card⟩) with map_mul' := emul }
  refine ⟨x⁻¹, E, a, fun g => by rw [inv_inv]; exact he g, ?_⟩
  intro g h
  have eq := mul g h
  rw [ha, ha, ha, Linear.smul_comp, Linear.comp_smul, regularBasis_mul, ← emul,
    smul_smul, smul_smul, smul_smul] at eq
  apply Units.ext
  apply smul_left_injective k ((b).ne_zero (e (g * h)))
  exact eq.symm

/-- A translated identification of regular modules under a module equivalence
forces the two subgroup and multiplier pairs to be conjugate. The direction
of the conjugation follows from restriction of scalars by right translation. -/
theorem conjugate_of_translation_iso
    (E : ModuleEquivalence (FDRep k G) (ProjectiveRep ψ) (ProjectiveRep χ)) (x : G)
    (i : (translation k (ProjectiveRep χ) x).functor.obj
      ((LeftActionModules.mapFunctor (A) E.toFunctor).obj (R)) ≅ (S)) :
    Conjugate ψ χ := by
  let := abelian hψ h1
  let := abelian hχ h1'
  let := linearModuleCategory hψ h1
  let := linearModuleCategory hχ h1'
  let : E.toFunctor.Linear k := ModuleFunctor.linearOfAction k E.toModuleFunctor
  let : E.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let u : E.toFunctor.obj (R).A ≅ (S).A :=
    (leftActionMonad (ProjectiveRep χ) (A)).forget.mapIso i
  let W : ((R).A ⟶ (R).A) ≃ₗ[k] ((S).A ⟶ (S).A) :=
    (LinearEquiv.ofBijective (E.toFunctor.mapLinearMap k)
      ⟨E.toFunctor.map_injective, E.toFunctor.map_surjective⟩).trans (Linear.homCongr k u u)
  have comp (f g : (R).A ⟶ (R).A) : W (f ≫ g) = W f ≫ W g := by
    change (u.inv ≫ E.toFunctor.map (f ≫ g)) ≫ u.hom =
      ((u.inv ≫ E.toFunctor.map f) ≫ u.hom) ≫ (u.inv ≫ E.toFunctor.map g) ≫ u.hom
    simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  apply conjugate_of_regular_basis hψ h1 hχ h1' x W
  · intro g h
    rw [← comp, regularBasis_mul, map_smul]
  · intro g
    have hg : proj (R) g.val ≫ t g = (A) ⊴ₗ t g ≫ (R).a := regularBasis_mem hψ h1 g
    exact iso_homogeneous i (translate_homogeneous x (map_homogeneous E.toFunctor hg))

end CatLib.ProjectiveRep

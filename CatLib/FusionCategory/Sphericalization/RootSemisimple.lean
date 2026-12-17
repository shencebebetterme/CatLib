/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:04:05 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RootEquivalence

/-! # Semisimplicity of cyclic root covers

Average an extension of a map downstairs over the cyclic action. This
makes every object injective, so all short exact sequences split.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootCover

open CategoryTheory Limits FusionCenter
open QuarterCover (phase)
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable {N : ℕ} [NeZero N]
local notation "G" => Multiplicative (ZMod (2 * N))

private theorem commute_action {X Y : Cover C N} (f : X ⟶ Y) (a : G) :
    (action X a).asHom ≫ (forget C N).map f = (forget C N).map f ≫ (action Y a).asHom :=
  commute_pow f a.toAdd.val

/-- The conjugate of an ordinary morphism by the cyclic actions. -/
def conjugate (X Y : Cover C N) (t : X.obj ⟶ Y.obj) (a : G) : X.obj ⟶ Y.obj :=
  (action X a).asHom ≫ t ≫ (action Y a⁻¹).asHom

private theorem translated (X Y : Cover C N) (t : X.obj ⟶ Y.obj) (a g : G) :
    (action X g).asHom ≫ conjugate X Y t a =
      conjugate X Y t (a * g) ≫ (action Y g).asHom := by
  have h : (action Y (a * g)⁻¹).asHom ≫ (action Y g).asHom = (action Y a⁻¹).asHom := by
    change (action Y g * action Y (a * g)⁻¹).asHom = _
    rw [← map_mul, mul_inv_rev, mul_inv_cancel_left]
  rw [conjugate, conjugate, Category.assoc, Category.assoc, h, map_mul, End.mul_asHom,
    Category.assoc]

private theorem average_commute (X Y : Cover C N) (t : X.obj ⟶ Y.obj) :
    (∑ a : G, conjugate X Y t a) ≫ phase Y.lift =
      phase X.lift ≫ (∑ a : G, conjugate X Y t a) := by
  rw [← action_generator, ← action_generator, Preadditive.sum_comp, Preadditive.comp_sum]
  exact (Fintype.sum_equiv (Equiv.mulRight (Multiplicative.ofAdd (1 : ZMod (2 * N)))) _ _
    (fun a => translated X Y t a _)).symm

private theorem conjugate_factors {X Y Z : Cover C N} (f : X ⟶ Z) (g : X ⟶ Y)
    (t : Y.obj ⟶ Z.obj) (ht : (forget C N).map g ≫ t = (forget C N).map f) (a : G) :
    (forget C N).map g ≫ conjugate Y Z t a = (forget C N).map f := by
  have h : (action Z a).asHom ≫ (action Z a⁻¹).asHom = 𝟙 _ := by
    change (action Z a⁻¹ * action Z a).asHom = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [conjugate, ← Category.assoc, ← commute_action, Category.assoc, ← Category.assoc _ t,
    ht, ← Category.assoc, commute_action, Category.assoc, h]
  exact Category.comp_id _

theorem injective (Z : Cover C N) : Injective Z := by
  constructor
  intro X Y f g _
  let F := forget C N
  let := FusionCategory.projective ℂ Z.obj
  let := injective_of_projective Z.obj
  let : Mono g.1 := F.map_mono g
  let : Injective (pair Z).obj := inferInstanceAs (Injective Z.obj)
  let t : Y.obj ⟶ Z.obj := Injective.factorThru f.1 g.1
  let k : ℂ := Fintype.card G
  have hk : k ≠ 0 := by unfold k; exact_mod_cast Fintype.card_ne_zero (α := G)
  let u : Y ⟶ Z := ⟨k⁻¹ • (∑ a : G, conjugate Y Z t a), (hom_iff _).mpr (by
    rw [Linear.smul_comp, Linear.comp_smul, average_commute])⟩
  refine ⟨u, Subtype.ext ?_⟩
  change F.map g ≫ (k⁻¹ • (∑ a : G, conjugate Y Z t a)) = F.map f
  rw [Linear.comp_smul, Preadditive.comp_sum]
  have h (a : G) : F.map g ≫ conjugate Y Z t a = F.map f :=
    conjugate_factors f g t (Injective.comp_factorThru f.1 g.1) a
  simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ hk _

theorem forgetExact :
    PreservesFiniteLimits (forget C N) ∧ PreservesFiniteColimits (forget C N) := by
  apply ((Functor.exact_tfae (forget C N)).out 1 4).mp
  intro S hs
  let := injective S.X₁
  exact (hs.splittingOfInjective.map (forget C N)).shortExact

theorem semisimple (Z : Cover C N) : IsFiniteSemisimple Z := by
  let : PreservesFiniteLimits (forget C N) := forgetExact.1
  let : PreservesFiniteColimits (forget C N) := forgetExact.2
  exact semisimple_of_injectives injective (finiteLength_of_faithful_exact ℂ (forget C N) Z)

end CatLib.RootCover

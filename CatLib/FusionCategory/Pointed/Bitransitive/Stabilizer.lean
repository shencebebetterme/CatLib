/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:51:11 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Kernel
public import CatLib.FusionCategory.Pointed.TwistRigidity

/-! # The translation criterion at a simple base point for graded vector spaces -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction MonoidalRightAction Classical
open SubgroupDatum Functor.LaxLeftLinear
attribute [local instance] Abelian.hasFiniteBiproducts monoidalOppositeLeftAction FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    {M : Type (u+1)} [Category.{u} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction (Untwisted k G) M] [MonoidalRightAction (Untwisted k G) M]
    [LinearModuleCategory (Untwisted k G) M k] [LinearModuleCategory (Untwisted k G)ᴹᵒᵖ M k]
    [b : BimoduleCategory (Untwisted k G) (Untwisted k G) M]
    (ss : ∀ m : M, IsFiniteSemisimple m) (m : M) [Simple m]
local notation "V" => Untwisted k G
local notation "L" => homogeneousLine _ (trivialTwist k G)
local notation "R" => b.rightTranslations
local notation "I" => ModuleFunctor.id (V) M
local notation "irr" => IsIndecomposableSemisimpleAction (C := V) (M := M)

include ss

omit [Finite G] [IsAlgClosed k] [CharZero k] [FiniteAbelianCategory k M]
    [MonoidalRightAction (Untwisted k G) M] [LinearModuleCategory (Untwisted k G)ᴹᵒᵖ M k] in
theorem line_orbit_iff :
    irr ↔ ∀ i : SimpleClass M, ∃ g : G, Nonempty (L g ⊙ₗ m ≅ i.rep) := by
  let (n : M) : (actionRight (V) n).Additive := Functor.additive_of_preserves_binary_products _
  constructor
  · intro h i
    let := simpleAction _ (trivialTwist k G) M
    obtain ⟨g,hg⟩ := ((indecomposable_iff_pretransitive _ (trivialTwist k G) M ss).mp h).exists_smul_eq
      (SimpleClass.of m) i
    exact ⟨g,⟨(actionLeft M (L g)).mapIso (SimpleClass.repOfIso m).symm ≪≫
      (simpleActionRep _ (trivialTwist k G) M g (SimpleClass.of m)).symm ≪≫
      eqToIso (congrArg SimpleClass.rep hg)⟩⟩
  intro h
  apply IsIndecomposableSemisimpleAction.of_simple_generator ss m
  intro i
  obtain ⟨g,⟨e⟩⟩ := h i
  exact ⟨L g,e.hom,inferInstance⟩

section
variable {H : Type u} [Group H] [Finite H]
    [MonoidalRightAction (Untwisted k H) M]
    [LinearModuleCategory (Untwisted k H)ᴹᵒᵖ M k]
    [c : BimoduleCategory (Untwisted k G) (Untwisted k H) M]
local notation "Y" => homogeneousLine _ (trivialTwist k H)

omit [MonoidalRightAction (Untwisted k G) M] [LinearModuleCategory (Untwisted k G)ᴹᵒᵖ M k]
    [IsAlgClosed k] [CharZero k] [FiniteAbelianCategory k M] in
include c in
theorem translation_line_iff (tr : irr) (y : H) :
    Nonempty (c.rightTranslations.obj (Y y) ≅ I) ↔
      ∃ t : m ⊙ᵣ Y y ≅ m, ∀ (x : G) (f : L x ⊙ₗ m ≅ m),
        μₗ (MonoidalRightAction.actionRight M (Y y)) (L x) m ≫
          f.hom ⊵ᵣ Y y ≫ t.hom = L x ⊴ₗ t.hom ≫ f.hom := by
  let A := c.rightTranslations.obj (Y y)
  let : (actionRight (V) m).Additive := Functor.additive_of_preserves_binary_products _
  let : A.toFunctor.Additive := LinearModuleCategory.additive_left (k := k) (mop (Y y))
  let : (I).toFunctor.Additive := inferInstanceAs (𝟭 M).Additive
  have d := ModuleFunctor.dense_of_orbit (L) ss ((line_orbit_iff ss m).mp tr)
  rw [ModuleFunctor.isomorphic_iff_returns _ _ d]
  refine exists_congr fun t => ?_
  have inv (x : G) : IsTensorInvertible (L x) :=
    pointed _ (trivialTwist k G) _ (GradedVec.simple_line k x)
  have lines (i : SimpleClass (V)) : ∃ g : G, Nonempty (L g ≅ i.rep) :=
    @GradedVec.line_iso_simple k _ G i.rep i.simple_rep
  rw [ModuleFunctor.returns_iff_stabilizer (F := A.toFunctor) (G := (I).toFunctor) (L)
    (IsMultifusionCategory.semisimple k) lines inv]
  refine forall_congr' fun x => forall_congr' fun f => ?_
  unfold ModuleFunctor.Square
  rw [← cancel_epi (μₗ A.toFunctor (L x) m),ModuleFunctor.translated_μ_assoc]
  simp only [show μₗ (I).toFunctor (L x) m = 𝟙 _ from rfl,Category.id_comp]
  rfl

end

include m in
theorem translation_kernel_iff :
    (b.dualTranslations k).IsEquivalence ↔ irr ∧
      ∀ y : G, Nonempty ((R).obj (L y) ≅ I) → y = 1 := by
  let : Nonempty (SimpleClass M) := ⟨SimpleClass.of m⟩
  rw [BimoduleCategory.pointed_kernel_iff.{u+1,u,u} k b ss (pointed _ (trivialTwist k G)) rfl]
  apply and_congr_right
  intro _
  constructor
  · intro h y e
    apply (degreeClasses (trivialTwist k G)).injective
    obtain ⟨u⟩ := h (L y) (GradedVec.simple_line k y) e
    exact SimpleClass.of_eq_iff.mpr ⟨u ≪≫ (lineUnitIso _ (trivialTwist k G)).symm⟩
  · rintro h X sx ⟨e⟩
    obtain ⟨y,⟨u⟩⟩ := @GradedVec.line_iso_simple k _ G X sx
    have eq := h y ⟨(R).mapIso u ≪≫ e⟩
    subst y
    exact ⟨u.symm ≪≫ lineUnitIso _ (trivialTwist k G)⟩

end CatLib.TwistedGradedVec

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:22:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.DoubleDualAction
public import CatLib.CategoryTheory.RetractImage

/-! # Rank-one module functors and double duality

For a module functor `H : M → C`, the dual acts on `M` by the endofunctors
`R_t(n) = H(n) ⊙ t`. Commutation with these endofunctors recovers a
transformation of translations from a single component when
`𝟙` is a summand of `H(s)`. See EGNO, *Tensor Categories*, §7.12.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [MonoidalCategory C]
  [Abelian C] [Linear k C] [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [∀ t : M, PreservesFiniteColimits (actionRight C t)] [∀ t : M, (actionRight C t).Linear k]
  (H : RightExactModuleFunctor C M C k)
local notation "D" => DualModuleCategory C M k
local notation "hF" => H.obj.toFunctor

/-- The rank-one endofunctor associated with `H` and `t` acts by `n ↦ H(n) ⊙ t`. -/
def rankOne (t : M) : D :=
  letI : PreservesFiniteColimits hF := H.property.1
  letI : (hF).Linear k := H.property.2
  mop ⟨H.obj.comp (actionRightModuleFunctor t),
    ⟨inferInstanceAs (PreservesFiniteColimits (hF ⋙ actionRight C t)),
      inferInstanceAs ((hF ⋙ actionRight C t).Linear k)⟩⟩

/-- A map `t → t'` acts on rank-one functors by the transformations `H(n) ⊙ t → H(n) ⊙ t'`. -/
def rankOneMap {t t' : M} (f : t ⟶ t') : rankOne H t ⟶ rankOne H t' :=
  (ObjectProperty.homMk (ModuleFunctor.whiskerLeft H.obj ((ModuleFunctor.regularAction C M).map f))).mop

/-- The lineator of `P` intertwines the two rank-one actions
`H(n) ⊙ P(t) → P(H(n) ⊙ t)` as a transformation in the dual category. -/
def rankOneLineator (P : D) (t : M) :
    rankOne H (P.unmop.obj.toFunctor.obj t) ⟶ P ⊗ rankOne H t :=
  (ObjectProperty.homMk (show (rankOne H _).unmop.obj ⟶ (P ⊗ rankOne H t).unmop.obj from {
    hom := {
      app n := μₗ P.unmop.obj.toFunctor ((hF).obj n) t
      naturality _ _ f := μₗ_naturality_left P.unmop.obj.toFunctor ((hF).map f) t }
    comm := by
      intro X n
      let T := P.unmop.obj.toFunctor
      change ((αₗ X ((hF).obj n) (T.obj t)).inv ≫ μₗ hF X n ⊵ₗ T.obj t) ≫ μₗ T _ t =
        X ⊴ₗ μₗ T _ t ≫ μₗ T X _ ≫ T.map ((αₗ X ((hF).obj n) t).inv ≫ μₗ hF X n ⊵ₗ t)
      rw [Category.assoc, μₗ_naturality_left, T.map_comp, ← Category.assoc (μₗ T X _),
        ← Category.assoc (X ⊴ₗ _), μₗ_associativity_inv, Category.assoc]
      rfl })).mop

variable [RigidCategory C] [∀ X : C, (actionLeft M X).Linear k]
local notation "K" => doubleDualAction k C M
variable {X Y : C}

/-- Equivariance at `R_t` determines the component at `H(s) ⊙ t`
from `H(a_s)`, conjugated by the module functor comparisons. -/
theorem rankOne_comm (a : (K).obj X ⟶ (K).obj Y) (s t : M) :
    (αₗ X ((hF).obj s) t).inv ≫ (μₗ hF X s ≫ (hF).map (a.unmop.hom.hom.app s) ≫ δₗ hF Y s) ⊵ₗ t ≫
      (αₗ Y ((hF).obj s) t).hom = a.unmop.hom.hom.app ((hF).obj s ⊙ₗ t) := by
  let R := rankOne H t
  let T := R.unmop.obj.toFunctor
  have w := a.unmop.hom.comm R s
  change δₗ T X s ≫ a.unmop.hom.hom.app _ = T.map (a.unmop.hom.hom.app s) ≫ δₗ T Y s at w
  have eqn := congrArg (μₗ T X s ≫ ·) w
  rw [μₗ_comp_δₗ_assoc] at eqn
  have colin : δₗ (actionRightModuleFunctor (C := C) t).toFunctor Y ((hF).obj s) =
      (αₗ Y ((hF).obj s) t).hom := by
    apply (cancel_epi (μₗ (actionRightModuleFunctor (C := C) t).toFunctor Y ((hF).obj s))).mp
    rw [μₗ_comp_δₗ]
    exact (αₗ Y ((hF).obj s) t).inv_hom_id.symm
  change _ = ((αₗ X ((hF).obj s) t).inv ≫ μₗ hF X s ⊵ₗ t) ≫
    (hF).map (a.unmop.hom.hom.app s) ⊵ₗ t ≫ δₗ hF Y s ⊵ₗ t ≫ _ at eqn
  simp only [comp_actionHomLeft, Category.assoc, colin] at eqn ⊢
  exact eqn.symm

variable {s : M}

/-- Recover the arrow `X → Y` from the component at `s` by inserting the
summand `𝟙 ↪ H(s)`, applying `H(a_s)`, and projecting back to the unit. -/
def translationPreimage (p : Retract (𝟙_ C) (H.obj.toFunctor.obj s)) (a : (K).obj X ⟶ (K).obj Y) : X ⟶ Y :=
  (ρ_ X).inv ≫ X ◁ p.i ≫ μₗ hF X s ≫ (hF).map (a.unmop.hom.hom.app s) ≫
    δₗ hF Y s ≫ Y ◁ p.r ≫ (ρ_ Y).hom

/-- A split copy of the unit in `H(s)` makes the comparison
`X ↦ X ⊙ (−)` fully faithful. -/
def doubleDualFullyFaithful (p : Retract (𝟙_ C) (H.obj.toFunctor.obj s)) : (K).FullyFaithful where
  preimage a := translationPreimage H p a
  preimage_map {X Y} f := by
    change (ρ_ X).inv ≫ X ◁ p.i ≫ μₗ hF X s ≫ (hF).map (f ⊵ₗ s) ≫
      δₗ hF Y s ≫ Y ◁ p.r ≫ (ρ_ Y).hom = f
    rw [← μₗ_naturality_left_assoc, μₗ_comp_δₗ_assoc]
    change (ρ_ X).inv ≫ X ◁ p.i ≫ f ▷ (hF).obj s ≫ Y ◁ p.r ≫ (ρ_ Y).hom = f
    rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, p.retract]
    simp
  map_preimage {X Y} a := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext t
    let j := (λₗ[C] t).inv ≫ p.i ⊵ₗ t
    let r := p.r ⊵ₗ t ≫ (λₗ[C] t).hom
    have jr : j ≫ r = 𝟙 t := by simp [j,r, ← comp_actionHomLeft_assoc, p.retract]
    have nat := a.unmop.hom.hom.naturality j
    change X ⊴ₗ j ≫ a.unmop.hom.hom.app _ = a.unmop.hom.hom.app t ≫ Y ⊴ₗ j at nat
    change translationPreimage H p a ⊵ₗ t = a.unmop.hom.hom.app t
    calc
      _ = X ⊴ₗ j ≫ ((αₗ X ((hF).obj s) t).inv ≫
           (μₗ hF X s ≫ (hF).map (a.unmop.hom.hom.app s) ≫ δₗ hF Y s) ⊵ₗ t ≫
           (αₗ Y ((hF).obj s) t).hom) ≫ Y ⊴ₗ r := by
        have un : (ρ_ X).inv ⊵ₗ t ≫ (αₗ X (𝟙_ C) t).hom = X ⊴ₗ (λₗ[C] t).inv := by
          apply (cancel_epi ((ρ_ X).hom ⊵ₗ t)).mp
          rw [← comp_actionHomLeft_assoc, Iso.hom_inv_id, id_actionHomLeft, Category.id_comp,
            rightUnitor_actionHom, Category.assoc, ← actionHomRight_comp, Iso.hom_inv_id,
            actionHomRight_id, Category.comp_id]
        simp [translationPreimage, j, r, Category.assoc]
        rw [← Category.assoc ((ρ_ X).inv ⊵ₗ t), un]
      _ = _ := by
        rw [rankOne_comm, ← Category.assoc, nat, Category.assoc, ← actionHomRight_comp, jr]
        rw [actionHomRight_id]
        exact Category.comp_id _

variable (s : M) (F : DualModuleCategory (DualModuleCategory C M k) M k)
local notation "U" => F.unmop.obj.toFunctor

/-- A double-dual object commutes with each rank-one functor, giving
`H(Fs) ⊙ t ≅ F(H(s) ⊙ t)`, naturally and equivariantly in `t`. -/
def rankOneComparison : (K).obj ((hF).obj ((U).obj s)) ≅ F ⊗ (K).obj ((hF).obj s) := by
  let L := ((K).obj ((hF).obj ((U).obj s))).unmop.obj
  let R := (F ⊗ (K).obj ((hF).obj s)).unmop.obj
  let e : L.toFunctor ≅ R.toFunctor := NatIso.ofComponents
    (fun t => μₗIso U (rankOne H t) s)
    (fun f => μₗ_naturality_left U (rankOneMap H f) s)
  have equiv : IsModuleNatTrans D e.hom := by
    intro P t
    let T := P.unmop.obj.toFunctor
    let A := (hF).obj s
    let B := (hF).obj ((U).obj s)
    change δₗ T B t ≫ μₗ U (rankOne H (T.obj t)) s =
      T.map (μₗ U (rankOne H t) s) ≫ μₗ U P (A ⊙ₗ t) ≫ (U).map (δₗ T A t)
    have natural := μₗ_naturality_left U (rankOneLineator H P t) s
    change μₗ T B t ≫ μₗ U (P ⊗ rankOne H t) s =
      μₗ U (rankOne H (T.obj t)) s ≫ (U).map (μₗ T A t) at natural
    have assoc := μₗ_associativity U P (rankOne H t) s
    change μₗ U (P ⊗ rankOne H t) s ≫ (U).map (𝟙 _) =
      𝟙 _ ≫ T.map (μₗ U (rankOne H t) s) ≫ μₗ U P (A ⊙ₗ t) at assoc
    erw [(U).map_id, Category.comp_id, Category.id_comp] at assoc
    apply (cancel_epi (μₗ T B t)).mp
    apply (cancel_mono ((U).map (μₗ T A t))).mp
    simp only [μₗ_comp_δₗ_assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, δₗ_comp_μₗ]
    erw [(U).map_id, Category.comp_id, ← assoc]
    exact natural.symm
  exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk e equiv (equiv.inv e))).mop

/-- If `𝟙` is a retract of `H(s)`, then each `F` in the double dual is a
summand of the translation by `H(Fs)`. The inclusion and projection are
equivariant for the evaluation action of the entire dual category. -/
def translationRetract (p : Retract (𝟙_ C) (H.obj.toFunctor.obj s)) :
    Retract F ((K).obj ((hF).obj ((U).obj s))) := by
  let u := (ρ_ F).symm ≪≫ MonoidalCategory.whiskerLeftIso F (CategoryTheory.Functor.Monoidal.εIso K)
  exact ((Retract.ofIso u).trans ((p.map K).map (tensorLeft F))).trans
    (.ofIso (rankOneComparison H s F).symm)

/-- The canonical tensor functor to the double dual is an equivalence if
some right-exact module functor `H : M → C` has `𝟙` as a summand of `H(s)`. -/
theorem doubleDualIsEquivalenceOfRetract (p : Retract (𝟙_ C) (H.obj.toFunctor.obj s)) :
    (K).IsEquivalence := by
  let ff := doubleDualFullyFaithful H p
  let := ff.full
  let := ff.faithful
  let : (K).EssSurj := ⟨fun G => mem_essImage_of_retract ff (translationRetract H s G p)⟩
  exact { }

end CatLib.DualModuleCategory

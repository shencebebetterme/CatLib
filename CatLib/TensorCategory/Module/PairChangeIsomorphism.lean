/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:49:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleTensorSource
public import CatLib.TensorCategory.Module.ProductTargetCancel

/-! # Transport of isomorphisms of balanced bimodule pairings

Whiskering preserves the balancing square and both outer linearity squares.
The comparison of two changes of variables is itself linear, as is the
interchange between changing the inputs and changing the output.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.OuterActions
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {C D E M N P : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    {B B' B'' : BalancedBifunctor D M N P} (b : B.OuterActions C E)
    (b' : B'.OuterActions C E)

/-- A balanced isomorphism respecting both actions exists. -/
def Isomorphic : Prop := ∃ i : B ≅ B', IsLinearIso b b' i

variable {b b'} {b'' : B''.OuterActions C E}

theorem Isomorphic.symm (h : b.Isomorphic b') : b'.Isomorphic b := by
  obtain ⟨i, e⟩ := h
  exact ⟨_, e.symm⟩

theorem Isomorphic.trans (h : b.Isomorphic b') (h' : b'.Isomorphic b'') : b.Isomorphic b'' := by
  obtain ⟨_, e⟩ := h
  obtain ⟨_, e'⟩ := h'
  exact ⟨_, e.trans e'⟩

variable {M' N' Q : Type*} [Category* M'] [Category* N'] [Category* Q]
    [MonoidalLeftAction C M'] [MonoidalRightAction D M']
    [MonoidalLeftAction D N'] [MonoidalRightAction E N']
    [MonoidalLeftAction C Q] [MonoidalRightAction E Q]
    [BimoduleCategory C D M'] [BimoduleCategory D E N'] [BimoduleCategory C E Q]
    (F : BimoduleFunctor C D M' M) (G : BimoduleFunctor D E N' N) (K : BimoduleFunctor C E P Q)
local notation "Fm" m:max => F.toFunctor.obj m
local notation "Gn" n:max => G.toFunctor.obj n
local notation "T" => K.toFunctor

theorem Isomorphic.precompose (h : b.Isomorphic b') :
    (b.precompose F G).Isomorphic (b'.precompose F G) := by
  obtain ⟨i, e⟩ := h
  refine ⟨(precomposition F.asRight.toFunctor G.toFunctor).mapIso i, ?_⟩
  constructor
  · intro A m n
    change _ ≫ i.hom.hom.app (Fm (A ⊙ₗ m), Gn n) = A ⊴ₗ i.hom.hom.app (Fm m, Gn n) ≫ _
    rw [precompose_left, precompose_left, Category.assoc]
    erw [i.hom.hom.naturality (μₗ F.toFunctor A m ×ₘ 𝟙 (Gn n)), ← Category.assoc, e.left,
      Category.assoc]
    rfl
  · intro A m n
    change _ ≫ i.hom.hom.app (Fm m, Gn (n ⊙ᵣ A)) = i.hom.hom.app (Fm m, Gn n) ⊵ᵣ A ≫ _
    rw [precompose_right, precompose_right, Category.assoc]
    erw [i.hom.hom.naturality (𝟙 (Fm m) ×ₘ μₗ G.toFunctor (mop A) n), ← Category.assoc, e.right,
      Category.assoc]
    rfl

theorem Isomorphic.postcompose (h : b.Isomorphic b') :
    (b.postcompose K).Isomorphic (b'.postcompose K) := by
  obtain ⟨i, e⟩ := h
  refine ⟨(postcomposition K.toFunctor).mapIso i, ?_⟩
  constructor
  · intro A m n
    change (μₗ T A _ ≫ (T).map (b.leftIso A m n).hom) ≫ (T).map (i.hom.hom.app _) =
      A ⊴ₗ (T).map (i.hom.hom.app _) ≫ μₗ T A _ ≫ (T).map (b'.leftIso A m n).hom
    rw [Category.assoc, ← (T).map_comp, e.left, (T).map_comp, μₗ_naturality_right_assoc]
  · intro A m n
    change (μₗ T (mop A) _ ≫ (T).map (b.rightIso m n A).hom) ≫ (T).map (i.hom.hom.app _) =
      (mop A) ⊴ₗ (T).map (i.hom.hom.app _) ≫ μₗ T (mop A) _ ≫ (T).map (b'.rightIso m n A).hom
    erw [Category.assoc, ← (T).map_comp, e.right, (T).map_comp, μₗ_naturality_right_assoc]
    rfl

variable (b)

theorem postcompose_iso {K K' : BimoduleFunctor C E P Q} (i : K ≅ K') :
    (b.postcompose K).Isomorphic (b.postcompose K') := by
  refine ⟨(B.restrict Q).mapIso (BimoduleFunctor.forget.mapIso i), ?_⟩
  constructor
  · intro A m n
    change (μₗ K.toFunctor A _ ≫ K.toFunctor.map (b.leftIso A m n).hom) ≫ i.hom.hom.app _ =
      A ⊴ₗ i.hom.hom.app _ ≫ μₗ K'.toFunctor A _ ≫ K'.toFunctor.map (b.leftIso A m n).hom
    rw [Category.assoc, i.hom.hom.naturality, ← Category.assoc, i.hom.left, Category.assoc]
  · intro A m n
    change (μₗ K.toFunctor (mop A) _ ≫ K.toFunctor.map (b.rightIso m n A).hom) ≫ i.hom.hom.app _ =
      (mop A) ⊴ₗ i.hom.hom.app _ ≫ μₗ K'.toFunctor (mop A) _ ≫ K'.toFunctor.map (b.rightIso m n A).hom
    rw [Category.assoc, i.hom.hom.naturality, ← Category.assoc, i.hom.right, Category.assoc]

theorem precompose_postcompose :
    ((b.precompose F G).postcompose K).Isomorphic ((b.postcompose K).precompose F G) := by
  refine ⟨isoMk (Iso.refl _) ?_, ?_⟩
  · intro m d n
    change (T).map (B.contract d (δₗ F.toFunctor (mop d) m) (μₗ G.toFunctor d n)) ≫ 𝟙 _ =
      𝟙 _ ≫ (B.postcompose T).contract d (δₗ F.toFunctor (mop d) m) (μₗ G.toFunctor d n)
    rw [Category.comp_id, Category.id_comp, postcompose_contract]
  · constructor
    · intro A m n
      change (μₗ T A _ ≫ (T).map ((b.precompose F G).leftIso A m n).hom) ≫ 𝟙 _ =
        A ⊴ₗ 𝟙 _ ≫ _
      erw [Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
        precompose_left, precompose_left, (T).map_comp, ← Category.assoc]
      rfl
    · intro A m n
      change (μₗ T (mop A) _ ≫ (T).map ((b.precompose F G).rightIso m n A).hom) ≫ 𝟙 _ =
        𝟙 _ ⊵ᵣ A ≫ _
      erw [Category.comp_id, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
        precompose_right, precompose_right, (T).map_comp, ← Category.assoc]
      rfl

theorem precompose_id :
    (b.precompose (BimoduleFunctor.id C D M) (BimoduleFunctor.id D E N)).Isomorphic b := by
  refine ⟨isoMk (Iso.refl _) ?_, ?_⟩
  · intro m d n
    change B.contract d (𝟙 (m ⊙ᵣ d)) (𝟙 (d ⊙ₗ n)) ≫ 𝟙 _ = 𝟙 _ ≫ (B.balance m d n).hom
    erw [Category.comp_id, Category.id_comp, balance_eq_contract]
  · constructor
    · intro A m n
      change _ ≫ 𝟙 _ = A ⊴ₗ 𝟙 _ ≫ (b.leftIso A m n).hom
      erw [Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp, precompose_left]
      change _ ≫ (B.first n).map (𝟙 _) = _
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    · intro A m n
      change _ ≫ 𝟙 _ = 𝟙 _ ⊵ᵣ A ≫ (b.rightIso m n A).hom
      erw [Category.comp_id, MonoidalRightAction.id_actionHomLeft, Category.id_comp, precompose_right]
      change _ ≫ (B.second m).map (𝟙 _) = _
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl

theorem precompose_comp {M'' N'' : Type*} [Category* M''] [Category* N'']
    [MonoidalLeftAction C M''] [MonoidalRightAction D M'']
    [MonoidalLeftAction D N''] [MonoidalRightAction E N'']
    [BimoduleCategory C D M''] [BimoduleCategory D E N'']
    (H : BimoduleFunctor C D M'' M') (I : BimoduleFunctor D E N'' N') :
    ((b.precompose F G).precompose H I).Isomorphic (b.precompose (H.comp F) (I.comp G)) := by
  refine ⟨isoMk (Iso.refl _) ?_, ?_⟩
  · intro m d n
    change (B.precompose F.asRight.toFunctor G.toFunctor).contract d (δₗ H.toFunctor (mop d) m)
      (μₗ I.toFunctor d n) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp, precompose_contract]
    rfl
  · constructor
    · intro A m n
      change _ ≫ 𝟙 _ = A ⊴ₗ 𝟙 _ ≫ _
      erw [Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
        precompose_left, precompose_left, precompose_left, first_map, Category.assoc, ← (B.first _).map_comp]
      rfl
    · intro A m n
      change _ ≫ 𝟙 _ = 𝟙 _ ⊵ᵣ A ≫ _
      erw [Category.comp_id, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
        precompose_right, precompose_right, precompose_right, second_map, Category.assoc, ← (B.second _).map_comp]
      rfl

private theorem map_pair {m p : M} {n q : N} (a : m ⟶ p) (c : n ⟶ q) :
    B.toFunctor.map (a ×ₘ c) = (B.first n).map a ≫ (B.second p).map c := by
  change _ = B.toFunctor.map (a ×ₘ 𝟙 n) ≫ B.toFunctor.map (𝟙 p ×ₘ c)
  simp [← B.toFunctor.map_comp]

/-- Naturality of an outer lineator in the pair of input variables. -/
@[reassoc] theorem left_map_pair {m p : M} {n q : N} (A : C) (a : m ⟶ p) (c : n ⟶ q) :
    A ⊴ₗ B.toFunctor.map (a ×ₘ c) ≫ (b.leftIso A p q).hom =
      (b.leftIso A m n).hom ≫ B.toFunctor.map (A ⊴ₗ a ×ₘ c) := by
  let := b.leftLinear n
  have l : A ⊴ₗ (B.first n).map a ≫ (b.leftIso A p n).hom =
      (b.leftIso A m n).hom ≫ (B.first n).map (A ⊴ₗ a) := μₗ_naturality_right _ A a
  erw [map_pair a c, map_pair (A ⊴ₗ a) c, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    b.left_naturality, reassoc_of% l]
  rfl

/-- Naturality of the right lineator in both inputs. -/
@[reassoc] theorem right_map_pair {m p : M} {n q : N} (A : E) (a : m ⟶ p) (c : n ⟶ q) :
    B.toFunctor.map (a ×ₘ c) ⊵ᵣ A ≫ (b.rightIso p q A).hom =
      (b.rightIso m n A).hom ≫ B.toFunctor.map (a ×ₘ c ⊵ᵣ A) := by
  let := b.rightLinear p
  have r : (B.second p).map c ⊵ᵣ A ≫ (b.rightIso p q A).hom =
      (b.rightIso p n A).hom ≫ (B.second p).map (c ⊵ᵣ A) :=
    Functor.LaxRightLinear.μᵣ_naturality_left _ c A
  erw [map_pair a c, map_pair a (c ⊵ᵣ A), MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    r, reassoc_of% b.right_naturality]
  rfl

theorem precompose_iso {F F' : BimoduleFunctor C D M' M} {G G' : BimoduleFunctor D E N' N}
    (i : F ≅ F') (j : G ≅ G') :
    (b.precompose F G).Isomorphic (b.precompose F' G') := by
  let u := BimoduleFunctor.forget.mapIso i
  let v := BimoduleFunctor.forget.mapIso j
  have r (d : D) (m : M') : δₗ F.toFunctor (mop d) m ≫ i.hom.hom.app m ⊵ᵣ d =
      i.hom.hom.app (m ⊙ᵣ d) ≫ δₗ F'.toFunctor (mop d) m := by
    apply (cancel_epi (μₗ F.toFunctor (mop d) m)).mp
    erw [μₗ_comp_δₗ_assoc, reassoc_of% i.hom.right, μₗ_comp_δₗ, Category.comp_id]
    rfl
  refine ⟨isoMk (NatIso.ofComponents (fun x => B.toFunctor.mapIso
    ((u.app x.1).prod (v.app x.2))) ?_) ?_, ?_⟩
  · intro x y a
    change B.toFunctor.map (F.toFunctor.map a.1 ×ₘ G.toFunctor.map a.2) ≫
        B.toFunctor.map (u.hom.app y.1 ×ₘ v.hom.app y.2) =
      B.toFunctor.map (u.hom.app x.1 ×ₘ v.hom.app x.2) ≫
        B.toFunctor.map (F'.toFunctor.map a.1 ×ₘ G'.toFunctor.map a.2)
    rw [← B.toFunctor.map_comp, ← B.toFunctor.map_comp]
    exact congrArg B.toFunctor.map (CategoryTheory.Prod.hom_ext
      (i.hom.hom.naturality a.1) (j.hom.hom.naturality a.2))
  · intro m d n
    change B.contract d (δₗ F.toFunctor (mop d) m) (μₗ G.toFunctor d n) ≫
        B.toFunctor.map (i.hom.hom.app m ×ₘ j.hom.hom.app (d ⊙ₗ n)) =
      B.toFunctor.map (i.hom.hom.app (m ⊙ᵣ d) ×ₘ j.hom.hom.app n) ≫
        B.contract d (δₗ F'.toFunctor (mop d) m) (μₗ G'.toFunctor d n)
    rw [contract_map, map_contract, r, j.hom.left]
  · constructor
    · intro A m n
      change _ ≫ B.toFunctor.map (i.hom.hom.app (A ⊙ₗ m) ×ₘ j.hom.hom.app n) =
        A ⊴ₗ B.toFunctor.map (i.hom.hom.app m ×ₘ j.hom.hom.app n) ≫ _
      erw [precompose_left, precompose_left, Category.assoc, b.left_map_pair_assoc,
        map_pair (i.hom.hom.app (A ⊙ₗ m)) (j.hom.hom.app n),
        map_pair (A ⊴ₗ i.hom.hom.app m) (j.hom.hom.app n),
        Category.assoc, map_exchange, ← (B.first _).map_comp_assoc, ← (B.first _).map_comp_assoc, i.hom.left]
    · intro A m n
      change _ ≫ B.toFunctor.map (i.hom.hom.app m ×ₘ j.hom.hom.app (n ⊙ᵣ A)) =
        B.toFunctor.map (i.hom.hom.app m ×ₘ j.hom.hom.app n) ⊵ᵣ A ≫ _
      erw [precompose_right, precompose_right, Category.assoc, b.right_map_pair_assoc,
        map_pair (i.hom.hom.app m) (j.hom.hom.app (n ⊙ᵣ A)),
        map_pair (i.hom.hom.app m) (j.hom.hom.app n ⊵ᵣ A), Category.assoc, map_exchange_assoc, ← (B.second _).map_comp,
        ← (B.second _).map_comp, j.hom.right]
      rfl

end CatLib.BalancedBifunctor.OuterActions

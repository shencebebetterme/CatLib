/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:49:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.PairChange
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

/-- Retain the actual balanced isomorphism, including both linearity squares. -/
abbrev LinearIso := { i : B ≅ B' // IsLinearIso b b' i }

variable {b b'} {b'' : B''.OuterActions C E}

def LinearIso.symm (h : b.LinearIso b') : b'.LinearIso b := ⟨_,h.property.symm⟩

def LinearIso.trans (h : b.LinearIso b') (h' : b'.LinearIso b'') : b.LinearIso b'' :=
  ⟨_,h.property.trans h'.property⟩

theorem LinearIso.isomorphic (h : b.LinearIso b') : b.Isomorphic b' := ⟨_,h.property⟩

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

def LinearIso.precompose (h : b.LinearIso b') :
    (b.precompose F G).LinearIso (b'.precompose F G) := by
  let i := h.val
  have e := h.property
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

theorem Isomorphic.precompose (h : b.Isomorphic b') :
    (b.precompose F G).Isomorphic (b'.precompose F G) := by
  obtain ⟨i,e⟩ := h
  exact (LinearIso.precompose F G ⟨i,e⟩).isomorphic

def LinearIso.postcompose (h : b.LinearIso b') :
    (b.postcompose K).LinearIso (b'.postcompose K) := by
  let i := h.val
  have e := h.property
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

theorem Isomorphic.postcompose (h : b.Isomorphic b') :
    (b.postcompose K).Isomorphic (b'.postcompose K) := by
  obtain ⟨i,e⟩ := h
  exact (LinearIso.postcompose K ⟨i,e⟩).isomorphic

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

def interchangeIso :
    ((b.precompose F G).postcompose K).LinearIso ((b.postcompose K).precompose F G) := by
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

theorem precompose_postcompose :
    ((b.precompose F G).postcompose K).Isomorphic ((b.postcompose K).precompose F G) :=
  (b.interchangeIso F G K).isomorphic

/-- Retain the actual identity isomorphism when precomposing a pairing. -/
def precomposeId :
    { i : B.precompose (BimoduleFunctor.id C D M).asRight.toFunctor
        (BimoduleFunctor.id D E N).toFunctor ≅ B //
      IsLinearIso (b.precompose (BimoduleFunctor.id C D M) (BimoduleFunctor.id D E N)) b i } := by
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

theorem precompose_id :
    (b.precompose (BimoduleFunctor.id C D M) (BimoduleFunctor.id D E N)).Isomorphic b :=
  ⟨_, b.precomposeId.property⟩

/-- A linear isomorphism as a comparison over identity functors. -/
def identityChange {i : B ≅ B'} (h : IsLinearIso b b' i) :
    PairChange b b' (BimoduleFunctor.id C D M) (BimoduleFunctor.id D E N)
      (BimoduleFunctor.id C E P) :=
  let t := isLinearIso_of_trivialization b (Iso.refl (BimoduleFunctor.id C E P))
  ⟨_, (t.symm.trans h).trans b'.precomposeId.property.symm⟩

theorem identityChange_app {i : B ≅ B'} (h : IsLinearIso b b' i) (m : M) (n : N) :
    (b.identityChange h).i.hom.hom.app (m,n) = i.hom.hom.app (m,n) := by
  change (𝟙 _ ≫ _) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

def precomposeCompIso {M'' N'' : Type*} [Category* M''] [Category* N'']
    [MonoidalLeftAction C M''] [MonoidalRightAction D M'']
    [MonoidalLeftAction D N''] [MonoidalRightAction E N'']
    [BimoduleCategory C D M''] [BimoduleCategory D E N'']
    (H : BimoduleFunctor C D M'' M') (I : BimoduleFunctor D E N'' N') :
    ((b.precompose F G).precompose H I).LinearIso (b.precompose (H.comp F) (I.comp G)) := by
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

theorem precompose_comp {M'' N'' : Type*} [Category* M''] [Category* N'']
    [MonoidalLeftAction C M''] [MonoidalRightAction D M'']
    [MonoidalLeftAction D N''] [MonoidalRightAction E N'']
    [BimoduleCategory C D M''] [BimoduleCategory D E N'']
    (H : BimoduleFunctor C D M'' M') (I : BimoduleFunctor D E N'' N') :
    ((b.precompose F G).precompose H I).Isomorphic (b.precompose (H.comp F) (I.comp G)) :=
  (b.precomposeCompIso F G H I).isomorphic

/-- Equivariantly isomorphic changes of input give linearly isomorphic pairings. -/
def precomposeIso {F F' : BimoduleFunctor C D M' M} {G G' : BimoduleFunctor D E N' N}
    (i : F ≅ F') (j : G ≅ G') :
    (b.precompose F G).LinearIso (b.precompose F' G') := by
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
      erw [precompose_left, precompose_left, Category.assoc, b.left_map_assoc]
      apply congrArg (_ ≫ ·)
      change B.toFunctor.map (μₗ F.toFunctor A m ×ₘ 𝟙 _) ≫ _ =
        _ ≫ B.toFunctor.map (μₗ F'.toFunctor A m ×ₘ 𝟙 _)
      erw [← B.toFunctor.map_comp, ← B.toFunctor.map_comp]
      exact congrArg B.toFunctor.map (CategoryTheory.Prod.hom_ext (i.hom.left A m)
        ((Category.id_comp _).trans (Category.comp_id _).symm))
    · intro A m n
      change _ ≫ B.toFunctor.map (i.hom.hom.app m ×ₘ j.hom.hom.app (n ⊙ᵣ A)) =
        B.toFunctor.map (i.hom.hom.app m ×ₘ j.hom.hom.app n) ⊵ᵣ A ≫ _
      erw [precompose_right, precompose_right, Category.assoc, b.right_map_assoc]
      apply congrArg (_ ≫ ·)
      change B.toFunctor.map (𝟙 _ ×ₘ μₗ G.toFunctor (mop A) n) ≫ _ =
        _ ≫ B.toFunctor.map (𝟙 _ ×ₘ μₗ G'.toFunctor (mop A) n)
      erw [← B.toFunctor.map_comp, ← B.toFunctor.map_comp]
      exact congrArg B.toFunctor.map (CategoryTheory.Prod.hom_ext
        ((Category.id_comp _).trans (Category.comp_id _).symm) (j.hom.right (mop A) n))

theorem precompose_iso {F F' : BimoduleFunctor C D M' M} {G G' : BimoduleFunctor D E N' N}
    (i : F ≅ F') (j : G ≅ G') :
    (b.precompose F G).Isomorphic (b.precompose F' G') :=
  (b.precomposeIso i j).isomorphic

end CatLib.BalancedBifunctor.OuterActions

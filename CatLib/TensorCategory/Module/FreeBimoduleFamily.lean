/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:50:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBimoduleEnd

/-! # Free bimodule endofunctors and one-sided module transformations

Peel off either the left or the right action by applying the parameterized
probe theorem to the corresponding order of the two actions.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction jointAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe u v w z
variable {k : Type*} [Field k] {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory.{z,w} k C D)

local notation "P" => M.carrier
local notation "A" => C × Dᴹᵒᵖ
local notation "RR" => MonoidalRightAction.actionRight (P)

/-- The two-action orbit, with the left action on the outside. -/
def leftOrbitIso (m : P) : orbitFamily C (actionRight Dᴹᵒᵖ m) ≅
    𝟭 (A) ⋙ actionRight (A) m :=
  NatIso.ofComponents (fun p => μₗIso ((RR) p.2.unmop) p.1 m) (fun {p q} f => by
    change (f.1 ⊵ₗ (m ⊙ᵣ p.2.unmop) ≫ q.1 ⊴ₗ (m ⊴ᵣ f.2.unmop)) ≫
      μₗ ((RR) q.2.unmop) q.1 m = μₗ ((RR) p.2.unmop) p.1 m ≫
        (f.1 ⊵ₗ m) ⊵ᵣ p.2.unmop ≫ (q.1 ⊙ₗ m) ⊴ᵣ f.2.unmop
    have h : μₗ ((RR) p.2.unmop) q.1 m ≫ ((q.1 ⊙ₗ m) ⊴ᵣ f.2.unmop) =
        q.1 ⊴ₗ (m ⊴ᵣ f.2.unmop) ≫ μₗ ((RR) q.2.unmop) q.1 m :=
      M.bimodule.naturality f.2.unmop q.1 m
    rw [Category.assoc, ← h, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ ((q.1 ⊙ₗ m) ⊴ᵣ f.2.unmop)) (μₗ_naturality_left ((RR) p.2.unmop) f.1 m))

/-- The two-action orbit, with the right action on the outside. -/
def rightOrbitIso (m : P) : orbitFamily Dᴹᵒᵖ (actionRight C m) ≅
    CategoryTheory.Prod.swap Dᴹᵒᵖ C ⋙ actionRight (A) m :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {p q} f => by
    change (((p.2 ⊙ₗ m) ⊴ᵣ f.1.unmop) ≫ (f.2 ⊵ₗ m) ⊵ᵣ q.1.unmop) ≫ 𝟙 _ =
      𝟙 _ ≫ (f.2 ⊵ₗ m) ⊵ᵣ p.1.unmop ≫ ((q.2 ⊙ₗ m) ⊴ᵣ f.1.unmop)
    rw [Category.comp_id, Category.id_comp, MonoidalRightAction.action_exchange])

variable {M} {m : M.carrier} {W : M.endCat} {f : m ⟶ (M.eval m).obj W}
set_option quotPrecheck false in
local notation "T" => (M.endEmbedding.obj W).unmop.toFunctor

theorem leftOrbitIso_translates (X : C) (Y : Dᴹᵒᵖ) :
    (M.leftOrbitIso m).hom.app (X,Y) ≫ (translates W f).app (X,Y) =
      X ⊴ₗ (f ⊵ᵣ Y.unmop ≫ μₗ (T) Y m) ≫ μₗ (T) X (m ⊙ᵣ Y.unmop) ≫
        (T).map ((M.leftOrbitIso m).hom.app (X,Y)) := by
  rw [translates_app]
  change μₗ ((RR) Y.unmop) X m ≫ _ = _ ≫ _ ≫ (T).map (μₗ ((RR) Y.unmop) X m)
  have n : X ⊴ₗ (f ⊵ᵣ Y.unmop) ≫ μₗ ((RR) Y.unmop) X ((T).obj m) =
      μₗ ((RR) Y.unmop) X m ≫ (X ⊴ₗ f) ⊵ᵣ Y.unmop := μₗ_naturality_right ((RR) Y.unmop) X f
  rw [← Category.assoc, ← n, Category.assoc, (M.endEmbedding.obj W).unmop.interchange, actionHomRight_comp_assoc]

theorem rightOrbitIso_translates (Y : Dᴹᵒᵖ) (X : C) :
    (M.rightOrbitIso m).hom.app (Y,X) ≫ (translates W f).app (X,Y) =
      Y ⊴ₗ (X ⊴ₗ f ≫ μₗ (T) X m) ≫ μₗ (T) Y (X ⊙ₗ m) ≫
        (T).map ((M.rightOrbitIso m).hom.app (Y,X)) := by
  rw [translates_app, actionHomRight_comp_assoc]
  change 𝟙 _ ≫ _ = _ ≫ _ ≫ _ ≫ (T).map (𝟙 _)
  erw [(T).map_id, Category.comp_id, Category.id_comp]
  rfl

variable {K : Type z} [Category.{w} K] [Abelian K] [Linear k K]
    {S G : M.carrier ⥤ K}

/-- Natural families on the right translates classify left module maps. -/
theorem IsFreeEnd.existsUnique_leftFamily [MonoidalLeftAction C K]
    [S.LeftLinear C] [G.LeftLinear C] (h : IsFreeEnd W f)
    (hK : ∀ c : C, rightExactLinear k K K (actionLeft K c))
    (hs : rightExactLinear k (P) K S) (hg : rightExactLinear k (P) K G)
    (t : actionRight Dᴹᵒᵖ m ⋙ S ⟶ actionRight Dᴹᵒᵖ m ⋙ G) :
    ∃! η : (T) ⋙ S ⟶ G, (∀ (c : C) (n : P), δₗ S c ((T).obj n) ≫ c ⊴ₗ η.app n =
      S.map (μₗ (T) c n) ≫ η.app (c ⊙ₗ n) ≫ δₗ G c n) ∧
      ∀ Y : Dᴹᵒᵖ, S.map (f ⊵ᵣ Y.unmop ≫ μₗ (T) Y m) ≫ η.app (m ⊙ᵣ Y.unmop) = t.app Y :=
  IsRightExactProbe.linear_after_transfer (W := (T)) (hw := M.underlying_rightExact W)
    (R := actionRight (A) m) (d := translates W f)
    (u₀ := fun Y : Dᴹᵒᵖ => f ⊵ᵣ Y.unmop ≫ μₗ (T) Y m)
    h (𝟭 (A)) (M.leftOrbitIso m) leftOrbitIso_translates M.leftBy hK hs hg t

/-- Natural families on the left translates classify right module maps. -/
theorem IsFreeEnd.existsUnique_rightFamily [MonoidalLeftAction Dᴹᵒᵖ K]
    [S.LeftLinear Dᴹᵒᵖ] [G.LeftLinear Dᴹᵒᵖ] (h : IsFreeEnd W f)
    (hK : ∀ c : Dᴹᵒᵖ, rightExactLinear k K K (actionLeft K c))
    (hs : rightExactLinear k (P) K S) (hg : rightExactLinear k (P) K G)
    (t : actionRight C m ⋙ S ⟶ actionRight C m ⋙ G) :
    ∃! η : (T) ⋙ S ⟶ G, (∀ (c : Dᴹᵒᵖ) (n : P), δₗ S c ((T).obj n) ≫ c ⊴ₗ η.app n =
      S.map (μₗ (T) c n) ≫ η.app (c ⊙ₗ n) ≫ δₗ G c n) ∧
      ∀ X : C, S.map (X ⊴ₗ f ≫ μₗ (T) X m) ≫ η.app (X ⊙ₗ m) = t.app X :=
  IsRightExactProbe.linear_after_transfer (W := (T)) (hw := M.underlying_rightExact W)
    (R := actionRight (A) m) (d := translates W f)
    (u₀ := fun X : C => X ⊴ₗ f ≫ μₗ (T) X m)
    h (CategoryTheory.Prod.swap Dᴹᵒᵖ C) (M.rightOrbitIso m) rightOrbitIso_translates
    (fun Y => M.rightBy Y.unmop) hK hs hg t

theorem IsFreeEnd.leftFamily_ext [MonoidalLeftAction C K]
    [S.LeftLinear C] [G.LeftLinear C] (h : IsFreeEnd W f)
    (hK : ∀ c : C, rightExactLinear k K K (actionLeft K c))
    (hs : rightExactLinear k (P) K S) (hg : rightExactLinear k (P) K G)
    (η θ : (T) ⋙ S ⟶ G)
    (l : ∀ (c : C) (n : P), δₗ S c ((T).obj n) ≫ c ⊴ₗ η.app n =
      S.map (μₗ (T) c n) ≫ η.app (c ⊙ₗ n) ≫ δₗ G c n)
    (r : ∀ (c : C) (n : P), δₗ S c ((T).obj n) ≫ c ⊴ₗ θ.app n =
      S.map (μₗ (T) c n) ≫ θ.app (c ⊙ₗ n) ≫ δₗ G c n)
    (eq : ∀ Y : Dᴹᵒᵖ, S.map (f ⊵ᵣ Y.unmop ≫ μₗ (T) Y m) ≫ η.app (Y ⊙ₗ m) =
      S.map (f ⊵ᵣ Y.unmop ≫ μₗ (T) Y m) ≫ θ.app (Y ⊙ₗ m)) : η = θ := by
  let a := ModuleFunctor.translates (M.endEmbedding.obj W).unmop.asRight (m₀ := m) f
  let t : actionRight Dᴹᵒᵖ m ⋙ S ⟶ actionRight Dᴹᵒᵖ m ⋙ G :=
    CategoryTheory.Functor.whiskerRight a S ≫ CategoryTheory.Functor.whiskerLeft (actionRight Dᴹᵒᵖ m) θ
  exact (h.existsUnique_leftFamily hK hs hg t).unique ⟨l,eq⟩ ⟨r,fun _ => rfl⟩

theorem IsFreeEnd.rightFamily_ext [MonoidalLeftAction Dᴹᵒᵖ K]
    [S.LeftLinear Dᴹᵒᵖ] [G.LeftLinear Dᴹᵒᵖ] (h : IsFreeEnd W f)
    (hK : ∀ c : Dᴹᵒᵖ, rightExactLinear k K K (actionLeft K c))
    (hs : rightExactLinear k (P) K S) (hg : rightExactLinear k (P) K G)
    (η θ : (T) ⋙ S ⟶ G)
    (l : ∀ (c : Dᴹᵒᵖ) (n : P), δₗ S c ((T).obj n) ≫ c ⊴ₗ η.app n =
      S.map (μₗ (T) c n) ≫ η.app (c ⊙ₗ n) ≫ δₗ G c n)
    (r : ∀ (c : Dᴹᵒᵖ) (n : P), δₗ S c ((T).obj n) ≫ c ⊴ₗ θ.app n =
      S.map (μₗ (T) c n) ≫ θ.app (c ⊙ₗ n) ≫ δₗ G c n)
    (eq : ∀ Y : C, S.map (Y ⊴ₗ f ≫ μₗ (T) Y m) ≫ η.app (Y ⊙ₗ m) =
      S.map (Y ⊴ₗ f ≫ μₗ (T) Y m) ≫ θ.app (Y ⊙ₗ m)) : η = θ := by
  let a := ModuleFunctor.translates (M.endEmbedding.obj W).unmop.toModuleFunctor (m₀ := m) f
  let t : actionRight C m ⋙ S ⟶ actionRight C m ⋙ G :=
    CategoryTheory.Functor.whiskerRight a S ≫ CategoryTheory.Functor.whiskerLeft (actionRight C m) θ
  exact (h.existsUnique_rightFamily hK hs hg t).unique ⟨l,eq⟩ ⟨r,fun _ => rfl⟩

end CatLib.FiniteBimoduleCategory

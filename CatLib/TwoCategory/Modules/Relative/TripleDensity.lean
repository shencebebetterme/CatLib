/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:56:58 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Density

/-! # Descent from pure triples

The three factor arrows, two internal balances, and two outer action
maps suffice to descend an isomorphism between bimodule functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {A B C D : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k B C)
    (P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    {Z : FiniteSemisimpleBimoduleCategory.{u+1,u} k A D}
    {F G : (M.relativeProduct N).relativeProduct P ⟶ Z}

local notation "U" => (M.relativeTensor N).tensor.obj
local notation "V" => ((M.relativeProduct N).relativeTensor P).tensor.obj
local notation "u₀" => (M.relativeTensor N).outer
local notation "v₀" => ((M.relativeProduct N).relativeTensor P).outer
local notation "mn" m:max n:max => M.exterior N m n
local notation "src" m:max n:max p:max => (M.relativeProduct N).exterior P (mn m n) p
local notation "J" => F.obj.toFunctor
local notation "K" => G.obj.toFunctor

/-- A compatible isomorphism on triples extends uniquely. -/
theorem existsUnique_iso_of_triples
    (a : ∀ m n p, (J).obj (src m n p) ≅ (K).obj (src m n p))
    (nat : ∀ {m m' : M.carrier} {n n' : N.carrier} {p p' : P.carrier}
        (f : m ⟶ m') (g : n ⟶ n') (h : p ⟶ p'),
      let t := (V).toFunctor.map ((U).toFunctor.map (f ×ₘ g) ×ₘ h)
      (J).map t ≫ (a m' n' p').hom = (a m n p).hom ≫ (K).map t)
    (balance₁ : ∀ m x n p,
      let t := ((V).first p).map ((U).balance m x n).hom
      (J).map t ≫ (a m (x ⊙ₗ n) p).hom = (a (m ⊙ᵣ x) n p).hom ≫ (K).map t)
    (balance₂ : ∀ m n x p,
      let t := ((V).first p).map ((u₀).rightIso m n x).inv ≫ ((V).balance (mn m n) x p).hom
      (J).map t ≫ (a m n (x ⊙ₗ p)).hom = (a m (n ⊙ᵣ x) p).hom ≫ (K).map t)
    (left : ∀ x m n p,
      let t := ((v₀).leftIso x (mn m n) p).hom ≫ ((V).first p).map ((u₀).leftIso x m n).hom
      μₗ J x (src m n p) ≫ (J).map t ≫ (a (x ⊙ₗ m) n p).hom =
        x ⊴ₗ (a m n p).hom ≫ μₗ K x (src m n p) ≫ (K).map t)
    (right : ∀ m n p x,
      let t := ((v₀).rightIso (mn m n) p x).hom
      μₗ J (mop x) (src m n p) ≫ (J).map t ≫ (a m n (p ⊙ᵣ x)).hom =
        (a m n p).hom ⊵ᵣ x ≫ μₗ K (mop x) (src m n p) ≫ (K).map t) :
    ∃! e : F ≅ G, ∀ m n p, e.hom.hom.hom.app (src m n p) = (a m n p).hom := by
  have e := existsUnique_iso_of_dense (M.triple_dense N P) (F := F) (G := G)
    (fun i => a i.1.1 i.1.2 i.2) (by
      intro i j f hf
      cases hf with
      | first i j f hf p =>
        cases hf with
        | first m m' f _ n => exact nat f (𝟙 n) (𝟙 p)
        | second m g => exact nat (𝟙 m) g (𝟙 p)
        | balance m x n =>
          have w := balance₁ m x n p
          dsimp only at w
          change (J).map (((V).first p).map
            (((U).first n).map (𝟙 (m ⊙ᵣ x)) ≫ ((U).balance m x n).hom)) ≫ _ = _ ≫
            (K).map (((V).first p).map (((U).first n).map (𝟙 (m ⊙ᵣ x)) ≫ ((U).balance m x n).hom))
          erw [((U).first n).map_id, Category.id_comp]
          exact w
      | second i f =>
        have w := nat (𝟙 i.1) (𝟙 i.2) f
        dsimp only at w
        erw [(U).toFunctor.map_id (i.1,i.2)] at w
        exact w
      | balance i x p => exact balance₂ i.1 i.2 x p)
    (by
      rintro x ⟨⟨m,n⟩,p⟩
      have w := left x m n p
      dsimp only at w
      change μₗ J x (src m n p) ≫ (J).map (((v₀).leftIso x (mn m n) p).hom ≫
        ((V).first p).map (((u₀).leftIso x m n).hom ≫ ((U).first n).map (𝟙 (x ⊙ₗ m)))) ≫ _ =
          _ ≫ _ ≫ (K).map (((v₀).leftIso x (mn m n) p).hom ≫
            ((V).first p).map (((u₀).leftIso x m n).hom ≫ ((U).first n).map (𝟙 (x ⊙ₗ m))))
      erw [((U).first n).map_id, Category.comp_id]
      exact w)
    (fun i x => right i.1.1 i.1.2 i.2 x)
  obtain ⟨e,he,h⟩ := e
  exact ⟨e, fun m n p => he ((m,n),p), fun t ht => h t (fun i => ht i.1.1 i.1.2 i.2)⟩

end CatLib.FiniteSemisimpleBimoduleCategory

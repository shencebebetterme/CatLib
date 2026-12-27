/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.RegularGenerators

@[expose] public section
/-!
# Natural retracts of finite semisimple categories

Let linear functors `Φ : A ⥤ B` and `Ψ : B ⥤ A` make the identity of `A` a natural retract of
`Φ ⋙ Ψ`, with `B` finite semisimple. A morphism `f` of `A` then inherits a generalised inverse
from that of `Φ f`, so `A` is finite semisimple as soon as it has finite biproducts and split
idempotents.

The criterion also permits a finite sum of composites through different categories.
-/

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k]

open CategoryTheory Limits

namespace CategoryTheory

/-- **A category with finite biproducts and split idempotents whose identity is a natural retract of
a sum of functors through finite semisimple categories is finite semisimple.** -/
theorem Linear.IsFiniteSemisimple.of_naturalSum {A : Type u₁} [Category.{v₁} A] [Preadditive A]
    [Linear k A] [HasFiniteBiproducts A] [IsIdempotentComplete A] {I : Type*} [Fintype I]
    {B : I → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)] [∀ i, Linear k (B i)]
    (h : ∀ i, IsFiniteSemisimple k (B i)) (F : ∀ i, A ⥤ B i) [∀ i, (F i).Additive]
    [∀ i, (F i).Linear k] (G : ∀ i, B i ⥤ A) [∀ i, (G i).Additive] (s : ∀ i, 𝟭 A ⟶ F i ⋙ G i)
    (r : ∀ i, F i ⋙ G i ⟶ 𝟭 A) (hsr : ∀ a, ∑ i, (s i).app a ≫ (r i).app a = 𝟙 a) :
    IsFiniteSemisimple k A := by
  have hcut {a b : A} (f : a ⟶ b) :
      ∑ i, (s i).app a ≫ (G i).map ((F i).map f) ≫ (r i).app b = f := by
    have h₁ (i : I) : (s i).app a ≫ (G i).map ((F i).map f) ≫ (r i).app b =
        ((s i).app a ≫ (r i).app a) ≫ f :=
      (congrArg (_ ≫ ·) ((r i).naturality f)).trans (Category.assoc _ _ _).symm
    rw [Finset.sum_congr rfl fun i _ => h₁ i, ← Preadditive.sum_comp, hsr]
    exact Category.id_comp f
  have hreg {a b : A} (f : a ⟶ b) : ∃ g : b ⟶ a, f ≫ g ≫ f = f := by
    choose g hg using fun i => (h i).exists_regular ((F i).map f)
    have h₁ (i : I) : f ≫ ((s i).app b ≫ (G i).map (g i) ≫ (r i).app a) ≫ f =
        (s i).app a ≫ (G i).map ((F i).map f) ≫ (r i).app b := by
      have h₂ := (r i).naturality f
      have h₃ := (s i).naturality f
      simp only [Functor.id_map, Functor.comp_map] at h₂ h₃
      rw [Category.assoc, Category.assoc, ← h₂, reassoc_of% h₃, ← (G i).map_comp_assoc,
        ← (G i).map_comp_assoc, Category.assoc, hg]
    refine ⟨∑ i, (s i).app b ≫ (G i).map (g i) ≫ (r i).app a, ?_⟩
    rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_congr rfl fun i _ => h₁ i, hcut]
  have hfin (a b : A) : Module.Finite k (a ⟶ b) := by
    have (i : I) := (h i).finiteDimensional_hom ((F i).obj a) ((F i).obj b)
    refine Module.Finite.of_injective (LinearMap.pi fun i =>
      ((F i).mapLinearMap k : (a ⟶ b) →ₗ[k] _)) fun f g hfg => ?_
    rw [← hcut f, ← hcut g]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => _ ≫ (G i).map z ≫ _) (congrFun hfg i)
  choose S hS using fun i => (h i).exists_finset
  have hG (a : A) (ha : 𝟙 a ≠ 0) : ∃ (j : Σ i, S i) (f : (G j.1).obj j.2.1 ⟶ a), f ≠ 0 := by
    by_contra! hcon
    refine ha ?_
    rw [← hsr a]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨n, T, ι, p, hT, hsum⟩ := (h i).exists_cover ((F i).obj a)
    have h₀ : (r i).app a = 0 := by
      rw [← Category.id_comp ((r i).app a)]
      change 𝟙 ((G i).obj ((F i).obj a)) ≫ (r i).app a = 0
      rw [← (G i).map_id, ← hsum, (G i).map_sum, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun j _ => ?_
      obtain ⟨U, hU, ⟨e⟩⟩ := hS i (T j) (hT j)
      rw [← Category.id_comp (ι j), ← e.hom_inv_id, Category.assoc, ← Category.assoc (p j),
        (G i).map_comp, Category.assoc]
      exact (congrArg (_ ≫ ·) (hcon ⟨i, U, hU⟩ ((G i).map (e.inv ≫ ι j) ≫ (r i).app a))).trans
        comp_zero
    rw [h₀, comp_zero]
  exact isFiniteSemisimpleCategory_of_regular k hreg hfin
    (fun j : Σ i, S i => (G j.1).obj j.2.1) hG

namespace Linear.IsFiniteSemisimple

variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B]

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  (Φ : A ⥤ B) [Φ.Additive] [Φ.Linear k] (Ψ : B ⥤ A) [Ψ.Additive]
  (i : 𝟭 A ⟶ Φ ⋙ Ψ) (p : Φ ⋙ Ψ ⟶ 𝟭 A) (hip : i ≫ p = 𝟙 _)

include hip

omit [Linear k A] [Φ.Additive] [Φ.Linear k] [Ψ.Additive] [Preadditive B] [Preadditive A] in
/-- A morphism is the cut of the image of its image. -/
theorem eq_cut {X Y : A} (f : X ⟶ Y) : i.app X ≫ Ψ.map (Φ.map f) ≫ p.app Y = f := by
  have h := congr_app hip Y
  simp only [NatTrans.comp_app, NatTrans.id_app, Functor.id_obj] at h
  rw [← Category.assoc, ← Functor.comp_map, ← i.naturality, Functor.id_map, Category.assoc, h]
  exact Category.comp_id f

omit [Linear k A] [Φ.Additive] [Φ.Linear k] [Ψ.Additive] [Preadditive A] in
/-- The category inherits generalised inverses. -/
theorem exists_regular_of_naturalRetract (h : IsFiniteSemisimple k B) {X Y : A} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := exists_regular h (Φ.map f)
  refine ⟨i.app Y ≫ Ψ.map g ≫ p.app X, ?_⟩
  simp only [Category.assoc]
  have h₁ : p.app X ≫ f = Ψ.map (Φ.map f) ≫ p.app Y := (p.naturality f).symm
  have h₂ : f ≫ i.app Y = i.app X ≫ Ψ.map (Φ.map f) := i.naturality f
  rw [h₁, ← Category.assoc, h₂, Category.assoc, ← Ψ.map_comp_assoc, ← Ψ.map_comp_assoc,
    Category.assoc, hg, eq_cut Φ Ψ i p hip]

/-- **A category with finite biproducts and split idempotents whose identity is a natural
retract through a finite semisimple category is finite semisimple.** -/
theorem of_naturalRetract [HasFiniteBiproducts A] [IsIdempotentComplete A]
    (h : IsFiniteSemisimple k B) : IsFiniteSemisimple k A := by
  apply of_naturalSum (I := Unit) (B := fun _ => B) (fun _ => h)
    (fun _ => Φ) (fun _ => Ψ) (fun _ => i) (fun _ => p)
  intro X
  simpa only [Fintype.sum_unique, NatTrans.comp_app, NatTrans.id_app, Functor.id_obj] using congr_app hip X

end Linear.IsFiniteSemisimple
end CategoryTheory

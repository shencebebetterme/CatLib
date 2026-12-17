/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:59:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorSymmetrizer

/-! # Naturality of alternating sums

An intertwiner compatible with adjoining a strand and swapping the
last two strands intertwines every insertion and the full signed sum.
Apply this both to maps of objects and to braided tensor functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.AlternatingPower
open CategoryTheory MonoidalCategory BraidedCategory InvolutiveCrossing
open Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [SymmetricCategory C] [SymmetricCategory D] [Preadditive C] [Preadditive D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]

abbrev obj (X : C) (n : ℕ) := power (tensorRight X) (𝟙_ C) n
abbrev alt (X : C) (n : ℕ) := (tensorCrossing X).neg.sum (𝟙_ C) n
abbrev ins (X : C) (n : ℕ) := (tensorCrossing X).neg.insert (𝟙_ C) n

/-- The ordinary and the alternating permutation sums use the same recursion. -/
def crossing (b : Bool) (X : C) : InvolutiveCrossing (tensorRight X) :=
  if b then (tensorCrossing X).neg else tensorCrossing X

abbrev total (b : Bool) (X : C) := (crossing b X).sum (𝟙_ C)

omit [SymmetricCategory C] [SymmetricCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D] in
private theorem intertwine (F : C ⥤ D) [F.Additive] (X : C) (Y : D)
    (s : InvolutiveCrossing (tensorRight X)) (t : InvolutiveCrossing (tensorRight Y))
    (u : ∀ n, obj Y n ⟶ F.obj (obj X n))
    (append : ∀ n (f : obj Y n ⟶ obj Y n) (g : obj X n ⟶ obj X n),
      f ≫ u n = u n ≫ F.map g → f ▷ Y ≫ u (n+1) = u (n+1) ≫ F.map (g ▷ X))
    (cross : ∀ n, t.swap (obj Y n) ≫ u (n+2) =
      u (n+2) ≫ F.map (s.swap (obj X n))) (n : ℕ) :
    t.sum (𝟙_ D) n ≫ u n = u n ≫ F.map (s.sum (𝟙_ C) n) := by
  have step (m : ℕ) : t.insert (𝟙_ D) m ≫ u (m+1) = u (m+1) ≫ F.map (s.insert (𝟙_ C) m) := by
    induction m with
    | zero => simp [InvolutiveCrossing.insert]
    | succ m ih =>
      rw [InvolutiveCrossing.insert, InvolutiveCrossing.insert, Preadditive.add_comp,
        F.map_add, F.map_id, Preadditive.comp_add, Category.id_comp, Category.comp_id]
      congr 1
      change ((t.swap (obj Y m)) ≫ t.insert (𝟙_ D) m ▷ Y) ≫ u (m+2) =
        u (m+2) ≫ F.map ((s.swap (obj X m)) ≫ s.insert (𝟙_ C) m ▷ X)
      rw [Category.assoc, append _ _ _ ih, ← Category.assoc, cross, Category.assoc, F.map_comp]
  induction n with
  | zero => simp [InvolutiveCrossing.sum]
  | succ m ih =>
    change (t.sum (𝟙_ D) m ▷ Y ≫ t.insert (𝟙_ D) m) ≫ u (m+1) =
      u (m+1) ≫ F.map (s.sum (𝟙_ C) m ▷ X ≫ s.insert (𝟙_ C) m)
    rw [Category.assoc, step, ← Category.assoc, append _ _ _ ih, Category.assoc, F.map_comp]

variable {X Y : C}

/-- Tensor each slot by the same morphism, keeping the leading unit. -/
def map (f : X ⟶ Y) : ∀ n, obj X n ⟶ obj Y n
  | 0 => 𝟙 _
  | n+1 => map f n ⊗ₘ f

omit [SymmetricCategory C] [Preadditive C] [MonoidalPreadditive C] in
theorem map_retract (f : X ⟶ Y) (g : Y ⟶ X) (e : f ≫ g = 𝟙 X) (n : ℕ) :
    map f n ≫ map g n = 𝟙 _ := by
  induction n with
  | zero => simp [map]
  | succ n ih => rw [map, map, tensorHom_comp_tensorHom, e, ih, id_tensorHom, whiskerLeft_id]; rfl

omit [Preadditive C] [MonoidalPreadditive C] in
theorem swap_natural {A B : C} (u : A ⟶ B) (f : X ⟶ Y) :
    rightSwap X A ≫ ((u ⊗ₘ f) ⊗ₘ f) = ((u ⊗ₘ f) ⊗ₘ f) ≫ rightSwap Y B := by
  rw [rightSwap, rightSwap, associator_naturality_assoc, Category.assoc, Category.assoc,
    ← associator_inv_naturality, whiskerLeft_comp_tensorHom_assoc,
    tensorHom_comp_whiskerLeft_assoc, braiding_naturality]

theorem natural_sum (b : Bool) (f : X ⟶ Y) (n : ℕ) :
    total b X n ≫ map f n = map f n ≫ total b Y n := by
  refine intertwine (𝟭 C) Y X (crossing b Y) (crossing b X) (map f) ?_ ?_ n
  case refine_2 =>
    intro m
    cases b
    · exact swap_natural (map f m) f
    · change (-rightSwap X _) ≫ ((map f m ⊗ₘ f) ⊗ₘ f) = ((map f m ⊗ₘ f) ⊗ₘ f) ≫ (-rightSwap Y _)
      rw [Preadditive.neg_comp, Preadditive.comp_neg, swap_natural]
  intro m a b h
  change a ≫ map f m = map f m ≫ b at h
  change a ▷ X ≫ (map f m ⊗ₘ f) = (map f m ⊗ₘ f) ≫ b ▷ Y
  rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, h]

theorem natural (f : X ⟶ Y) (n : ℕ) : alt X n ≫ map f n = map f n ≫ alt Y n :=
  natural_sum true f n

variable (F : C ⥤ D) [F.Braided] [F.Additive]

/-- The canonical comparison of tensor powers under a tensor functor. -/
def comparison (X : C) : ∀ n, obj (F.obj X) n ≅ F.obj (obj X n)
  | 0 => εIso F
  | n+1 => whiskerRightIso (comparison X n) (F.obj X) ≪≫ μIso F _ X

omit [Preadditive C] [Preadditive D] [MonoidalPreadditive C] [MonoidalPreadditive D]
  [F.Additive] in
theorem map_swap (X V : C) :
    rightSwap (F.obj X) (F.obj V) ≫ μ F V X ▷ F.obj X ≫ μ F (V ⊗ X) X =
    μ F V X ▷ F.obj X ≫ μ F (V ⊗ X) X ≫ F.map (rightSwap X V) := by
  rw [rightSwap, rightSwap, F.map_comp, F.map_comp, Functor.LaxMonoidal.associativity_assoc,
    Category.assoc, Category.assoc, ← Functor.LaxMonoidal.associativity_inv,
    ← whiskerLeft_comp_assoc, ← Functor.LaxBraided.braided (F := F),
    whiskerLeft_comp_assoc, μ_natural_right_assoc]

theorem functor_natural_sum (b : Bool) (X : C) (n : ℕ) :
    total b (F.obj X) n ≫ (comparison F X n).hom =
      (comparison F X n).hom ≫ F.map (total b X n) := by
  apply intertwine F X (F.obj X) (crossing b X) (crossing b (F.obj X)) (fun m => (comparison F X m).hom) _ _ n
  · intro m a b h
    let c := (comparison F X m).hom
    change a ▷ _ ≫ c ▷ _ ≫ μ F _ X = (c ▷ _ ≫ μ F _ X) ≫ F.map (b ▷ X)
    rw [← comp_whiskerRight_assoc, show a ≫ c = c ≫ _ from h,
      comp_whiskerRight, Category.assoc, Category.assoc, μ_natural_left]
  · intro m
    suffices h : rightSwap (F.obj X) (obj (F.obj X) m) ≫ (comparison F X (m+2)).hom =
        (comparison F X (m+2)).hom ≫ F.map (rightSwap X (obj X m)) by
      cases b
      · exact h
      · simp only [crossing, ite_true, InvolutiveCrossing.neg, tensorCrossing, F.map_neg,
          Preadditive.neg_comp, Preadditive.comp_neg, h]
    let c := (comparison F X m).hom
    let a := μ F (obj X m) X
    change rightSwap _ _ ≫ (c ▷ _ ≫ a) ▷ _ ≫ μ F _ X =
      ((c ▷ _ ≫ a) ▷ _ ≫ μ F _ X) ≫ F.map (rightSwap X (obj X m))
    have nat := (tensorCrossing (F.obj X)).natural c
    change (c ▷ _) ▷ _ ≫ rightSwap _ _ = rightSwap _ _ ≫ (c ▷ _) ▷ _ at nat
    dsimp only [a]
    rw [comp_whiskerRight, Category.assoc, ← Category.assoc, ← nat, Category.assoc,
      map_swap, Category.assoc, Category.assoc]

theorem functor_natural (X : C) (n : ℕ) :
    alt (F.obj X) n ≫ (comparison F X n).hom =
      (comparison F X n).hom ≫ F.map (alt X n) :=
  functor_natural_sum F true X n

end CatLib.AlternatingPower

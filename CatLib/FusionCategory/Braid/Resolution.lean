/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:35:07 +08:00
-/
module

public import CatLib.FusionCategory.Braid.TensorSquare
public import CatLib.CategoryTheory.Monoidal.BraidImage
public import CatLib.TensorCategory.Center.DeligneExterior

/-! # Recovering finite images from the diagonal blocks of an exterior square -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

open ArtinBraid Functor.LaxMonoidal
universe w
variable {k : Type*} [Field k]
  {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [Preadditive C] [MonoidalPreadditive C]
  (F : C × C ⥤ D) [F.Monoidal] {X : C}

open Functor.Monoidal

def powerIso (Y : C) : ∀ n, tensorPower (F.obj (Y,Y)) n ≅ F.obj (tensorPower Y n,tensorPower Y n)
  | 0 => εIso F
  | n+1 => whiskerRightIso (powerIso Y n) (F.obj (Y,Y)) ≪≫ μIso F _ (Y,Y)

/-- Tensor a chosen endomorphism along the left-associated word. -/
def repeatMap {A : Type*} [Category* A] [MonoidalCategory A] {Y : A}
    (e : Y ⟶ Y) : ∀ n, tensorPower Y n ⟶ tensorPower Y n
  | 0 => 𝟙 _
  | n+1 => repeatMap e n ⊗ₘ e

/-- Resolving one tensor factor suffices. Orthogonality of the
resolving maps is unnecessary. -/
theorem resolve {J : Type w} [Fintype J] (p : J → (X ⟶ X)) (total : ∑ j, p j = 𝟙 X)
    (e : F.obj (X,X) ⟶ F.obj (X,X))
    (fix : ∀ j, F.map (p j ×ₘ p j) ≫ e = F.map (p j ×ₘ p j)) (n : ℕ) :
    ∃ I : Type w, ∃ _ : Fintype I, ∃ q : I → (tensorPower X n ⟶ tensorPower X n),
      (∑ i, q i) = 𝟙 _ ∧ ∀ i,
        F.map (q i ×ₘ q i) ≫ (powerIso F X n).inv ≫ repeatMap e n =
        F.map (q i ×ₘ q i) ≫ (powerIso F X n).inv := by
  induction n with
  | zero =>
    exact ⟨PUnit,inferInstance,fun _ => 𝟙 _,by simp,fun _ => by rw [repeatMap,Category.comp_id]⟩
  | succ n ih =>
    obtain ⟨I,t,q,hq,eq⟩ := ih
    refine ⟨I × J,inferInstance,fun ij => q ij.1 ⊗ₘ p ij.2,?_,?_⟩
    · rw [Fintype.sum_prod_type]
      have z := congrArg₂ (fun f g => f ⊗ₘ g) hq total
      rw [CategoryTheory.sum_tensor,id_tensorHom_id] at z
      simp_rw [CategoryTheory.tensor_sum] at z
      exact z
    rintro ⟨i,j⟩
    let a := (q i ×ₘ q i)
    let b := (p j ×ₘ p j)
    let c := (powerIso F X n).inv
    let m := Functor.OplaxMonoidal.δ F (tensorPower X n,tensorPower X n) (X,X)
    change F.map (a ⊗ₘ b) ≫ (m ≫ c ▷ _) ≫ (repeatMap e n ⊗ₘ e) =
      F.map (a ⊗ₘ b) ≫ m ≫ c ▷ _
    have qa : F.map a ≫ c ≫ repeatMap e n = F.map a ≫ c := eq i
    have qb : F.map b ≫ e = F.map b := fix j
    unfold m
    rw [Category.assoc,← Functor.OplaxMonoidal.δ_natural_assoc,
      ← Functor.OplaxMonoidal.δ_natural_assoc,← tensorHom_id,← Category.assoc (F.map a ⊗ₘ F.map b),
      tensorHom_comp_tensorHom,Category.comp_id,tensorHom_comp_tensorHom,
      Category.assoc (F.map a),qa,qb]

/-- Finiteness descends through any observation that distinguishes all
values of the target map. -/
theorem finite_of_observation {I U V : Type*} (f : I → U) (g : I → V)
    (h : (Set.range g).Finite) (detect : ∀ i j, g i = g j → f i = f j) :
    (Set.range f).Finite := by
  let : Finite (Set.range g) := h
  refine (Set.finite_range (fun y : Set.range g => f y.property.choose)).subset ?_
  rintro _ ⟨i,rfl⟩
  let y : Set.range g := ⟨g i,i,rfl⟩
  exact ⟨y,detect _ i y.property.choose_spec⟩

variable [Linear k C]

/-- A finite image on a diagonal part of an exterior square detects the
full image on the original tensor power. This uses the same representation
in both factors and works over fields of any characteristic. -/
theorem descent {J I : Type*} [Fintype J] (p : J → (X ⟶ X)) (total : ∑ j, p j = 𝟙 X)
    (e : F.obj (X,X) ⟶ F.obj (X,X))
    (fix : ∀ j, F.map (p j ×ₘ p j) ≫ e = F.map (p j ×ₘ p j))
    (n : ℕ) (ρ : I → (tensorPower X n ⟶ tensorPower X n))
    (faith : ∀ f g : tensorPower X n ⟶ tensorPower X n,
      F.map (f ×ₘ f) = F.map (g ×ₘ g) → f ⊗ₜ[k] f = g ⊗ₜ[k] g)
    (fin : (Set.range fun i => repeatMap e n ≫ (powerIso F X n).hom ≫
      F.map (ρ i ×ₘ ρ i)).Finite) : (Set.range ρ).Finite := by
  obtain ⟨R,t,q,eq,hq⟩ := resolve F p total e fix n
  apply finite_of_tests ρ (fun r x => q r ≫ x)
  · intro a b same
    simpa only [← Preadditive.sum_comp,eq,Category.id_comp] using
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => same r)
  intro r
  apply finite_of_tensor_square (k := k)
  refine finite_of_observation _ _ fin ?_
  intro i j h
  apply faith
  let c := powerIso F X n
  have w (a : I) :
      (F.map (q r ×ₘ q r) ≫ c.inv) ≫ repeatMap e n ≫ c.hom ≫ F.map (ρ a ×ₘ ρ a) =
      F.map ((q r ≫ ρ a) ×ₘ (q r ≫ ρ a)) := by
    rw [← Category.assoc,Category.assoc (F.map _),hq r,Category.assoc,Iso.inv_hom_id_assoc,
      ← F.map_comp]
    rfl
  rw [← w i,← w j]
  exact congrArg (fun f => (F.map (q r ×ₘ q r) ≫ c.inv) ≫ f) h

end CatLib.DiagonalBraid

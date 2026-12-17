/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:59:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskTable
public import CatLib.FusionCategory.Frobenius.ColorModel

/-! # Disk coordinates from the original word

An endpoint braid orders the labels, the monoidal equivalence moves
them to the small category, and concatenation places the parentheses
between disks. All three steps are isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid FullFiber
open Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe u
variable {I : Type u} {K : Type} {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {C : Type} [SmallCategory C] [FusionCategory ℂ C]
    (F : I → D) (E : D ≌ C) [E.functor.Monoidal] [E.functor.Linear ℂ]
    (τ : K ≃ I) {n m : ℕ}

theorem relabel_content (w : Fin n → I) :
    content (τ.symm ∘ w) = content w ∘ τ := by
  funext k
  let e : {i // τ.symm (w i) = k} ≃ {i // w i = τ k} :=
    Equiv.subtypeEquiv (Equiv.refl (Fin n)) fun _ => τ.symm_apply_eq
  exact Fintype.card_congr e

/-- A specified path, including the comparison of the two lengths. -/
inductive Order (w : Fin n → I) : {m : ℕ} → (Fin m → I) → Type u where
  | braid (u : Fin n → I) (b : GroupOn n) (h : u ∘ endpointPerm n b = w) : Order w u

theorem order_of_content [Fintype I] {w : Fin n → I} {u : Fin m → I}
    (h : content w = content u) : Nonempty (Order w u) := by
  have e : n = m := (weight_content w).symm.trans ((congrArg weight h).trans (weight_content u))
  subst m
  obtain ⟨b,hb⟩ := (content_eq_iff w u).mp h
  exact ⟨.braid u b hb⟩

def modelWord : {l : ℕ} → (u : Fin l → K) →
    word (modelColors F E τ) u ≅ E.functor.obj (word F (τ ∘ u))
  | 0, _ => εIso E.functor
  | _+1, u => (modelWord (u ∘ Fin.succ) ⊗ᵢ Iso.refl (modelColors F E τ (u 0))) ≪≫
      μIso E.functor (word F (τ ∘ u ∘ Fin.succ)) (F (τ (u 0)))

def modelSpace (u : Fin n → K) :
    (𝟙_ D ⟶ word F (τ ∘ u)) ≃ₗ[ℂ] (𝟙_ C ⟶ word (modelColors F E τ) u) :=
  let := Functor.additive_of_preserves_binary_products E.functor
  LinearEquiv.ofBijective (E.functor.mapLinearMap ℂ)
    (E.fullyFaithfulFunctor.map_bijective _ _) ≪≫ₗ
      Linear.homCongr ℂ (εIso E.functor).symm (modelWord F E τ u).symm

variable [Fintype I] [BraidedCategory D] {w : Fin n → I}

def Order.iso {u : Fin m → I} (b : Order w u) : word F w ≅ word F u :=
  match b with
  | .braid u b h =>
    let := block_isIso F w u b h
    asIso (block F w u b)

variable [BraidedCategory C] {l j k : ℕ}
    (a : Fin m → K) (b : Fin l → K) (d : Fin j → K) (e : Fin k → K)

abbrev joined := concat (concat (concat a b) d) e

def fourIso (X : K → C) :
    fourSource X a b d e ≅ word X (joined a b d e) :=
  whiskerRightIso (whiskerRightIso (concatIso X a b) (word X d) ≪≫
    concatIso X (concat a b) d) (word X e) ≪≫ concatIso X (concat (concat a b) d) e

theorem disk_order (hc : content w ∘ τ = content a + content b + content d + content e) :
    Nonempty (Order w (τ ∘ joined a b d e)) := by
  apply order_of_content
  funext i
  obtain ⟨x,rfl⟩ := τ.surjective i
  have hw := relabel_content τ (τ ∘ joined a b d e)
  rw [← Function.comp_assoc,τ.symm_comp_self,Function.id_comp] at hw
  have h : content w ∘ τ = content (τ ∘ joined a b d e) ∘ τ := by
    rw [← hw,hc,joined,content_concat,content_concat,content_concat]
  exact congrFun h x

def coordinates (o : Order w (τ ∘ joined a b d e)) :
    (𝟙_ D ⟶ word F w) ≃ₗ[ℂ] (𝟙_ C ⟶ fourSource (modelColors F E τ) a b d e) :=
  Linear.homCongr ℂ (Iso.refl _) (o.iso F) ≪≫ₗ
    modelSpace F E τ (joined a b d e) ≪≫ₗ
    Linear.homCongr ℂ (Iso.refl _) (fourIso a b d e (modelColors F E τ)).symm

end CatLib.Frobenius.Disk

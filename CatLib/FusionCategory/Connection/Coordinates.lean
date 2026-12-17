/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:46:06 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Entries
public import CatLib.FusionCategory.Connection.Transport

/-! # Linear coordinates from path projections -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {𝕜 : Type*} [Field 𝕜] {I C : Type*} [Fintype I]
    [Category* C] [Preadditive C] [Linear 𝕜 C]
    {V : I → C} {X : C ⥤ C} {d : I → I → ℕ}

namespace Basis
variable (s : Basis 𝕜 V) {B : C} {J : Type*} [Fintype J] {y : I}
    (i : J → (V y ⟶ B)) (p : J → (B ⟶ V y))

def read : (B ⟶ V y) →ₗ[𝕜] J → 𝕜 :=
  LinearMap.pi fun j => (s.scale y).symm.toLinearMap.comp (Linear.leftComp 𝕜 _ (i j))

omit [Fintype I] [Fintype J] in
theorem delta [DecidableEq J] (dual : ∀ a b, i a ≫ p b = if a = b then 𝟙 _ else 0)
    (a b : J) : s.read i (p a) b = if a = b then 1 else 0 := by
  apply (s.scale y).injective
  change s.scale y ((s.scale y).symm (i b ≫ p a)) = _
  rw [LinearEquiv.apply_symm_apply,dual,scale_apply]
  by_cases h : a = b
  · simp [h]
  simp [h,Ne.symm h]

def coords [DecidableEq J] (dual : ∀ a b, i a ≫ p b = if a = b then 𝟙 _ else 0)
    (span : ∀ f, f = ∑ j, s.read i f j • p j) : (B ⟶ V y) ≃ₗ[𝕜] J → 𝕜 where
  __ := s.read i
  invFun v := ∑ j, v j • p j
  left_inv f := (span f).symm
  right_inv v := by
    ext j
    simp [map_sum,map_smul,s.delta i p dual]

end Basis

namespace Horizontal
variable (h : Horizontal V X d) (s : Basis 𝕜 V)

def edges (x y : I) : (X.obj (V x) ⟶ V y) ≃ₗ[𝕜] Fin (d x y) → 𝕜 :=
  s.coords (h.into x y) (h.out x y) (h.dual x y) (h.project s x y)

theorem edges_out (x y : I) (a b : Fin (d x y)) :
    h.edges s x y (h.out x y a) b = if a = b then 1 else 0 :=
  s.delta _ _ (h.dual x y) a b

variable [X.Additive]

def pairs (x y : I) : (X.obj (X.obj (V x)) ⟶ V y) ≃ₗ[𝕜] Pair d d x y → 𝕜 :=
  s.coords (h.joinIn h x y) (h.joinOut h x y) (h.join_dual h s x y) fun f => by
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    exact h.expand s x y f

theorem pairs_out (x y : I) (a b : Pair d d x y) :
    h.pairs s x y (h.joinOut h x y a) b = if a = b then 1 else 0 :=
  s.delta _ _ (h.join_dual h s x y) a b

def single (x y : I) (a : Fin (d x y)) (one : ∀ b : Fin (d x y), b = a) :
    𝕜 ≃ₗ[𝕜] (X.obj (V x) ⟶ V y) :=
  letI : Unique (Fin (d x y)) := ⟨⟨a⟩,one⟩
  (LinearEquiv.funUnique _ 𝕜 𝕜).symm ≪≫ₗ (h.edges s x y).symm

omit [X.Additive] in
theorem single_one (x y : I) (a : Fin (d x y)) (one : ∀ b : Fin (d x y), b = a) :
    h.single s x y a one 1 = h.out x y a := by
  apply (h.edges s x y).injective
  ext b
  rw [single,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,edges_out,
    ite_eq_left (one b).symm]
  rfl

def start (r t : I) (a : Fin (d r t)) (only : ∀ k, 0 < d r k → k = t)
    (one : ∀ b : Fin (d r t), b = a) : X.obj (V r) ≅ V t where
  hom := h.out r t a
  inv := h.into r t a
  inv_hom_id := by rw [h.dual,ite_eq_left rfl]
  hom_inv_id := by
    rw [← h.resolve r,Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single a]
      · exact fun b _ ne => (ne (one b)).elim
      simp
    · intro k _ ne
      exact Finset.sum_eq_zero fun j _ => (ne (only k j.pos)).elim
    simp

end Horizontal
end CatLib.Connection

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:25:28 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Basic

/-! # The connection entries of a natural isomorphism

Insert a path inclusion on one side of the crossing and a path
projection on the other. The resulting endomorphism of a vertex is
a scalar, which is exactly the associated matrix entry.
-/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {𝕜 : Type*} [Field 𝕜] {I C : Type*} [Fintype I]
    [Category* C] [Preadditive C] [Linear 𝕜 C]
    {V : I → C} {X G : C ⥤ C} {d : I → I → ℕ} {R : I → I → Prop}
    (s : Basis 𝕜 V) (h : Horizontal V X d) (g : Vertical V G R)

theorem Horizontal.project (x z : I) (f : X.obj (V x) ⟶ V z) :
    f = ∑ b, (s.scale z).symm (h.into x z b ≫ f) • h.out x z b := by
  classical
  conv_lhs => rw [← Category.id_comp f,← h.resolve,Preadditive.sum_comp]
  rw [Finset.sum_eq_single z]
  · rw [Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun b _ => by
      conv_lhs => rw [Category.assoc,← s.recover z (h.into x z b ≫ f),Linear.comp_smul,Category.comp_id]
  · intro j _ ne
    rw [Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun b _ => by
      rw [Category.assoc,s.orthogonal ne (h.into x j b ≫ f),comp_zero]
  simp

theorem Vertical.project (x z : I) (f : G.obj (V x) ⟶ V z) :
    f = (s.scale z).symm (g.into x z ≫ f) • g.out x z := by
  classical
  conv_lhs => rw [← Category.id_comp f,← g.resolve,Preadditive.sum_comp]
  rw [Finset.sum_eq_single z]
  · conv_lhs => rw [Category.assoc,← s.recover z (g.into x z ≫ f),Linear.comp_smul,Category.comp_id]
  · intro j _ ne
    rw [Category.assoc,s.orthogonal ne (g.into x j ≫ f),comp_zero]
  simp

theorem direct_entry [X.Additive] (x k : I) (f : X.obj (G.obj (V x)) ⟶ V k) :
    f = ∑ v, ∑ b, (s.scale k).symm (h.into v k b ≫ X.map (g.into x v) ≫ f) •
      (X.map (g.out x v) ≫ h.out v k b) := by
  conv_lhs =>
    rw [← Category.id_comp f,← X.map_id,← g.resolve,X.map_sum,Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  conv_lhs => rw [X.map_comp,Category.assoc,h.project s v k (X.map (g.into x v) ≫ f),Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Linear.comp_smul]

theorem inverse_entry [G.Additive] (x k : I) (f : G.obj (X.obj (V x)) ⟶ V k) :
    f = ∑ j, ∑ t, (s.scale k).symm (g.into j k ≫ G.map (h.into x j t) ≫ f) •
      (G.map (h.out x j t) ≫ g.out j k) := by
  conv_lhs =>
    rw [← Category.id_comp f,← G.map_id,← h.resolve,G.map_sum,Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [G.map_sum,Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_lhs => rw [G.map_comp,Category.assoc,g.project s j k (G.map (h.into x j t) ≫ f),Linear.comp_smul]

/-- The mixed path bases determine both matrices of any crossing. -/
def Crossing.ofIso [X.Additive] [G.Additive] (χ : G ⋙ X ≅ X ⋙ G) : Crossing 𝕜 h g χ where
  D x j v k t b := (s.scale k).symm (h.into v k b ≫ X.map (g.into x v) ≫
    χ.hom.app (V x) ≫ G.map (h.out x j t) ≫ g.out j k)
  E x j v k b t := (s.scale k).symm (g.into j k ≫ G.map (h.into x j t) ≫
    χ.inv.app (V x) ≫ X.map (g.out x v) ≫ h.out v k b)
  d_zero x j v k ne t b := by
    by_cases p : R x v
    · simp [(g.zero j k (fun q => ne ⟨p,q⟩)).2]
    simp [(g.zero x v p).1]
  e_zero x j v k ne b t := by
    by_cases p : R x v
    · simp [(g.zero j k (fun q => ne ⟨p,q⟩)).1]
    simp [(g.zero x v p).2]
  direct x j k t := direct_entry s h g x k _
  inverse x v k b := inverse_entry s h g x k _

end CatLib.Connection

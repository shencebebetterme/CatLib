/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:07:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.RadicalCover

/-! # Symmetric forms of Loewy length at most two are diagonal on projective covers -/

@[expose] public section
noncomputable section
namespace CatLib.Loewy
open CategoryTheory Limits Category ActionEnd
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]

variable [IsAlgClosed k]
local notation "B" => SimpleProjectiveCovers.choose k M
local notation "P" => SimpleProjectiveCovers.obj B
local notation "p" => SimpleProjectiveCovers.π B
local notation "R" => rad k M

variable {N : RightExactLinearFunctor k M M} (d : NakayamaDuality N)
    {n : ℕ} (hn : n ≤ 2)
local notation "T" => cap k (M := M) n

include hn in
theorem commute (i : SimpleClass M) (f g : P i ⟶ P i) :
    f ≫ g ≫ proj k n (P i) = g ≫ f ≫ proj k n (P i) := by
  obtain ⟨a,b,rfl⟩ := decompose k f
  obtain ⟨c,e,rfl⟩ := decompose k g
  simp only [Preadditive.add_comp,Preadditive.comp_add,Linear.smul_comp,id_comp,
    Linear.comp_smul,smul_add,smul_comm a c,radical_product k hn b e,radical_product k hn e b]
  abel

include hn d in
/-- The only compatibility tests for an arbitrary family are cyclic trace
identities on the twofold truncation. Two radical factors give zero. -/
theorem diagonal_natural (u : ∀ i, (T).obj (P i) ⟶ N.obj.obj (P i))
    (i j : SimpleClass M) (f : P i ⟶ P j) :
    (T).map f ≫ u j = u i ≫ N.obj.map f := by
  apply (d.dual (P j) _).injective
  apply LinearMap.ext
  intro v
  obtain ⟨g,rfl⟩ := Projective.factors v (proj k n (P i))
  have l := d.natural (𝟙 (P j)) ((T).map f) (u j) (g ≫ proj k n (P i))
  have r := d.natural f (𝟙 ((T).obj (P i))) (u i) (g ≫ proj k n (P i))
  rw [N.obj.map_id,comp_id,id_comp,assoc,← proj_natural] at l
  rw [id_comp,comp_id] at r
  rw [l,r]
  by_cases eq : i = j
  · subst j
    rw [commute k hn i]
  obtain ⟨a,rfl⟩ := off_diagonal k eq f
  obtain ⟨b,rfl⟩ := off_diagonal k (Ne.symm eq) g
  rw [radical_product k hn a b,radical_product k hn b a,map_zero,map_zero]

/-- Unconstrained diagonal coordinates for the first two spaces of forms. -/
def diagonal (d : NakayamaDuality N) (hn : n ≤ 2) :
    (tau k (stage k n) ⟶ N) ≃ₗ[k] ∀ i, Module.Dual k (P i ⟶ (T).obj (P i)) := by
  let F := tau k (stage k (M := M) n)
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor M M _ F.property.1
  let : N.obj.Additive := rightExactFunctor_le_additiveFunctor M M _ N.property.1
  let : PreservesFiniteColimits F.obj := F.property.1
  let a : (F ⟶ N) →ₗ[k] ∀ i, (T).obj (P i) ⟶ N.obj.obj (P i) :=
    { toFun := fun t i => t.hom.app (P i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (LinearEquiv.ofBijective a ?_).trans (LinearEquiv.piCongrRight fun i => d.dual _ _)
  constructor
  · intro x y h
    apply ObjectProperty.hom_ext
    exact FiniteAbelianCategory.cover_ext k (fun i => congrFun h i)
  intro u
  obtain ⟨t,ht,_⟩ := FiniteAbelianCategory.extend_covers k (F := F.obj) (G := N.obj)
    u (diagonal_natural k d hn u)
  exact ⟨ObjectProperty.homMk t,funext ht⟩

end CatLib.Loewy

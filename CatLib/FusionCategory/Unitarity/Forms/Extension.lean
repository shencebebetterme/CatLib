/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:08:26 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Forms.Resolution

/-! # Propagation of admissible forms along a tensor generator

A resolution of the identity by objects that already have resolutions
may be flattened. It follows that the tensor closure problem can be
checked one edge at a time on a generating object.
-/

@[expose] public section
noncomputable section
namespace CatLib.ContravariantTensor
open CategoryTheory Category MonoidalCategory MonoidalPreadditive
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {D : ContravariantTensor C}
  {s : D.SimpleForms} {X Y : C} {p : D.Form X} {q : D.Form Y}

/-- Flatten resolutions of a family resolving the identity. -/
theorem admissible_of_family {J : Type} [Fintype J] {A : J → C} (a : ∀ j, D.Form (A j))
    (ha : ∀ j, D.Admissible s (a j)) (ι : ∀ j, A j ⟶ X) (π : ∀ j, X ⟶ A j)
    (total : ∑ j, π j ≫ ι j = 𝟙 X)
    (hι : ∀ j, D.adj (a j) p (ι j) = π j) (hπ : ∀ j, D.adj p (a j) (π j) = ι j) :
    D.Admissible s p := by
  let b (j : J) := Classical.choice (ha j)
  refine ⟨{
    index := Σ j, (b j).index
    label := fun u => (b u.1).label u.2
    ι := fun u => (b u.1).ι u.2 ≫ ι u.1
    π := fun u => π u.1 ≫ (b u.1).π u.2
    total := ?_
    adj_ι := fun ⟨j,k⟩ => by rw [D.adj_comp _ (a j),hι,(b j).adj_ι]
    adj_π := fun ⟨j,k⟩ => by rw [D.adj_comp _ (a j),hπ,(b j).adj_π] }⟩
  rw [Fintype.sum_sigma,← total]
  apply Finset.sum_congr rfl
  intro j _
  simp only [assoc,← Preadditive.comp_sum]
  simp_rw [← assoc ((b j).π _) ((b j).ι _) (ι j)]
  rw [← Preadditive.sum_comp,(b j).total,id_comp]

/-- A resolution pulls back along a retract with mutually adjoint structure maps. -/
theorem Admissible.retract (u : D.Admissible s q) (a : Retract X Y)
    (i : D.adj p q a.i = a.r) (r : D.adj q p a.r = a.i) : D.Admissible s p :=
  admissible_of_family (A := fun _ : Unit => Y) (fun _ => q) (fun _ => u)
    (fun _ => a.r) (fun _ => a.i) (by simp [a.retract]) (fun _ => r) (fun _ => i)

theorem Admissible.pull (u : D.Admissible s q) (a : X ≅ Y)
    (i : D.adj p q a.hom = a.inv) : D.Admissible s p :=
  u.retract ⟨a.hom,a.inv,a.hom_inv_id⟩ i (D.adj_inv i)

/-- Right tensoring by a given formed object preserves all admissible forms. -/
def Preserves (D : ContravariantTensor C) (s : D.SimpleForms) {Y : C} (q : D.Form Y) : Prop :=
  ∀ {X : C} {p : D.Form X}, D.Admissible s p → D.Admissible s (D.tensor p q)

theorem preserves_of_simples (h : ∀ i, D.Admissible s (D.tensor (s i) q)) :
    D.Preserves s q := by
  intro X p hp
  obtain ⟨b⟩ := hp
  refine admissible_of_family (A := fun j => (b.label j).rep ⊗ Y)
    (fun j => D.tensor (s (b.label j)) q) (fun j => h (b.label j))
    (fun j => b.ι j ⊗ₘ 𝟙 Y) (fun j => b.π j ⊗ₘ 𝟙 Y) ?_ ?_ ?_
  · simp only [tensorHom_id,← comp_whiskerRight,← sum_whiskerRight,b.total,id_whiskerRight]
  · intro j; rw [D.adj_tensor,b.adj_ι,D.adj_id]
  · intro j; rw [D.adj_tensor,b.adj_π,D.adj_id]

theorem Preserves.tensor (l : D.Preserves s p) (r : D.Preserves s q) :
    D.Preserves s (D.tensor p q) := by
  intro Z u hu
  exact (r (l hu)).pull (α_ Z X Y).symm (D.adj_inv (D.adj_associator u p q))

theorem Preserves.retract (u : D.Preserves s q) (a : Retract X Y)
    (i : D.adj p q a.i = a.r) (r : D.adj q p a.r = a.i) : D.Preserves s p := by
  intro Z v hv
  refine (u hv).retract ⟨𝟙 Z ⊗ₘ a.i,𝟙 Z ⊗ₘ a.r,?_⟩ ?_ ?_
  · rw [tensorHom_comp_tensorHom,a.retract,id_comp,id_tensorHom_id]
  · change D.adj _ _ (𝟙 Z ⊗ₘ a.i) = _
    rw [D.adj_tensor,D.adj_id,i]
  · change D.adj _ _ (𝟙 Z ⊗ₘ a.r) = _
    rw [D.adj_tensor,D.adj_id,r]

theorem tensor_admissible (h : ∀ i, D.Preserves s (s i)) (u : D.Admissible s p)
    (v : D.Admissible s q) : D.Admissible s (D.tensor p q) := by
  obtain ⟨b⟩ := v
  refine admissible_of_family (A := fun j => X ⊗ (b.label j).rep)
    (fun j => D.tensor p (s (b.label j))) (fun j => h (b.label j) u)
    (fun j => 𝟙 X ⊗ₘ b.ι j) (fun j => 𝟙 X ⊗ₘ b.π j) ?_ ?_ ?_
  · simp only [id_tensorHom,← whiskerLeft_comp,← whiskerLeft_sum,b.total,whiskerLeft_id]
  · intro j; rw [D.adj_tensor,D.adj_id,b.adj_ι]
  · intro j; rw [D.adj_tensor,D.adj_id,b.adj_π]

end CatLib.ContravariantTensor

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:45:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeFrame

/-! # Grafting two fusion tree decompositions

A path consists of a path on each child and a multiplicity slot at
the new vertex. The path type depends only on the fusion rules.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Semisimple FusionCenter Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] {I : Type} [Fintype I] {L : I → C}
    {X Y : C} {n m : I → Type} [∀ i, Fintype (n i)] [∀ i, Fintype (m i)]

namespace TreeFrame

variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C] [∀ i, Simple (L i)]
    (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (a : TreeFrame L X n) (b : TreeFrame L Y m)

open MonoidalPreadditive

abbrev Ends (n : I → Type) := Σ i, n i

include hl in
omit [IsAlgClosed k] in
theorem off_end (x y : Ends n) (h : x ≠ y) :
    a.col x.1 x.2 ≫ a.row y.1 y.2 = 0 := by
  obtain ⟨i,j⟩ := x
  obtain ⟨l,r⟩ := y
  by_cases e : i = l
  · subst l
    exact a.off i j r (fun h' => h (by rw [h']))
  · exact distinct k hl e _

variable {v : I → I → I → Type} [∀ i j l, Fintype (v i j l)]
    (u : ∀ i j, TreeFrame L (L i ⊗ L j) (v i j))

abbrev Paths (n m : I → Type) (v : I → I → I → Type) (l : I) :=
  Σ z : Ends n × Ends m, v z.1.1 z.2.1 l

def lower (z : Ends n × Ends m) : L z.1.1 ⊗ L z.2.1 ⟶ X ⊗ Y :=
  a.col z.1.1 z.1.2 ⊗ₘ b.col z.2.1 z.2.2

def upper (z : Ends n × Ends m) : X ⊗ Y ⟶ L z.1.1 ⊗ L z.2.1 :=
  a.row z.1.1 z.1.2 ⊗ₘ b.row z.2.1 z.2.2

omit [IsAlgClosed k] [∀ i, Simple (L i)] in
theorem lower_upper (z : Ends n × Ends m) : a.lower k b z ≫ a.upper k b z = 𝟙 _ := by
  rw [lower,upper,tensorHom_comp_tensorHom,a.diag,b.diag,id_tensorHom_id]

include hl in
omit [IsAlgClosed k] in
theorem lower_upper_off (z t : Ends n × Ends m) (h : z ≠ t) :
    a.lower k b z ≫ a.upper k b t = 0 := by
  rw [lower,upper,tensorHom_comp_tensorHom]
  by_cases e : z.1 = t.1
  · rw [off_end k hl b z.2 t.2 (fun h' => h (Prod.ext e h')),tensor_zero]
  · rw [off_end k hl a z.1 t.1 e,zero_tensor]

omit [IsAlgClosed k] [∀ i, Simple (L i)] in
theorem lower_total : ∑ z, a.upper k b z ≫ a.lower k b z = 𝟙 (X ⊗ Y) := by
  rw [Fintype.sum_prod_type]
  simp only [upper,lower,tensorHom_comp_tensorHom,← tensor_sum,← sum_tensor]
  rw [Fintype.sum_sigma,Fintype.sum_sigma,a.total,b.total,id_tensorHom_id]

def join (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (a : TreeFrame L X n) (b : TreeFrame L Y m)
    (u : ∀ i j, TreeFrame L (L i ⊗ L j) (v i j)) :
    TreeFrame L (X ⊗ Y) (Paths n m v) where
  col l z := (u z.1.1.1 z.1.2.1).col l z.2 ≫ a.lower k b z.1
  row l z := a.upper k b z.1 ≫ (u z.1.1.1 z.1.2.1).row l z.2
  diag l z := by
    rw [Category.assoc,← Category.assoc (a.lower k b z.1),lower_upper,Category.id_comp,diag]
  off l z t h := by
    obtain ⟨z,i⟩ := z
    obtain ⟨t,j⟩ := t
    dsimp only
    rw [Category.assoc,← Category.assoc (a.lower k b z)]
    by_cases e : z = t
    · subst t
      rw [lower_upper,Category.id_comp,off _ _ _ _ (fun he => h (by rw [he]))]
    · rw [lower_upper_off k hl a b z t e,zero_comp,comp_zero]
  total := by
    simp only [Paths,Fintype.sum_sigma]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (a.lower_total k b)
    apply Finset.sum_congr rfl
    intro z _
    have he := congrArg (fun e => a.upper k b z ≫ e ≫ a.lower k b z)
      (u z.1.1 z.2.1).total
    simpa only [Preadditive.sum_comp,Preadditive.comp_sum,Category.id_comp,Category.assoc] using he

end TreeFrame
end CatLib.Frobenius

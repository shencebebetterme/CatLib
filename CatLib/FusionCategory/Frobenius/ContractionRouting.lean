/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:45:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContractionGraph
public import CatLib.FusionCategory.Frobenius.MixedTuple

/-! # Edges of a place permutation

Each occurrence of a color gets its own edge. A bijection at each
color assigns the endpoints of the edges to the original tensor slots.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open PlacePermutation
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {I V : Type} [Fintype I] [Fintype V] {k : Type} [Field k]
    {n : I → ℕ} (d : I → ℕ) (p : V → I → ℕ)
    (r : ∀ i, Fin (total p i) ≃ Fin (n i))

abbrev Edges (n : I → ℕ) := Σ i, Fin (n i)
abbrev Values (d n : I → ℕ) (e : Edges n) := Fin (d e.1)

def assignment (d n : I → ℕ) : Words d n ≃ Labels (Values d n) where
  toFun b e := b e.1 e.2
  invFun x i j := x ⟨i,j⟩
  left_inv _ := rfl
  right_inv _ := rfl

def endpoint (e : Edges n) : V := ((position p e.1).symm ((r e.1).symm e.2)).1

def incident (a : V) : Finset (Edges n) :=
  Finset.univ.filter fun e => endpoint p r e = a

theorem incident_own : Own Finset.univ Finset.univ (incident p r) where
  sub _ _ := Finset.subset_univ _
  cover e _ := ⟨endpoint p r e, Finset.mem_univ _, by simp [incident]⟩
  unique a _ b _ e ha hb :=
    ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

def edgeAt (a : V) (i : I) (t : Fin (p a i)) : Edges n :=
  ⟨i,r i (position p i ⟨a,t⟩)⟩

theorem edge_mem (a : V) (i : I) (t : Fin (p a i)) :
    edgeAt p r a i t ∈ incident p r a := by
  simp [edgeAt,incident,endpoint]

theorem incident_card (a : V) : (incident p r a).card = ∑ i, p a i := by
  rw [← show Fintype.card (Σ i, Fin (p a i)) = ∑ i, p a i by simp [Fintype.card_sigma],
    ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun z _ => edgeAt p r a z.1 z.2)
    (fun z _ => edge_mem p r _ _ _) ?_ ?_
  · rintro ⟨i,t⟩ _ ⟨j,u⟩ _ he
    obtain rfl : i = j := congrArg Sigma.fst he
    have ht : r i (position p i ⟨a,t⟩) = r i (position p i ⟨a,u⟩) :=
      eq_of_heq (Sigma.mk.inj he).2
    have hu := (position p i).injective ((r i).injective ht)
    rw [eq_of_heq (Sigma.mk.inj hu).2]
  · rintro ⟨i,t⟩ ht
    have ha := (Finset.mem_filter.mp ht).2
    change ((position p i).symm ((r i).symm t)).1 = a at ha
    subst a
    refine ⟨⟨i,((position p i).symm ((r i).symm t)).2⟩,Finset.mem_univ _,?_⟩
    simp [edgeAt]

def readSlots (a : V) (x : Labels (Values d n)) : Words d (p a) :=
  fun i t => x (edgeAt p r a i t)

variable {d}

theorem read_eq (a : V) {x y : Labels (Values d n)}
    (h : ∀ e ∈ incident p r a, x e = y e) :
    readSlots d p r a x = readSlots d p r a y :=
  funext fun i => funext fun t => h _ (edge_mem p r a i t)

end CatLib.Frobenius.Contraction

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:15:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.WireRouting

/-! # Coherence for a specified permutation, with repeated letters

Mark each input occurrence separately and carry the marking along the path.
Paths with the same permutation acquire the same output marking, so the
multilinear coherence theorem applies even when the original letters repeat.
-/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram.StructuralPath
open CategoryTheory MonoidalCategory Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I J : Type*} {C : Type*} [Category* C]
  {X X' Y Y' Z Z' : C}

private structure Same {X X' Y Y' : C} (i : X ≅ Y) (j : X' ≅ Y') : Prop where
  src : X = X'
  tgt : Y = Y'
  eq : HEq i j

private theorem Same.refl (h : X = X') : Same (Iso.refl X) (Iso.refl X') := by
  subst X'
  exact ⟨rfl, rfl, HEq.rfl⟩

private theorem Same.symm {i : X ≅ Y} {j : X' ≅ Y'} (h : Same i j) :
    Same i.symm j.symm := by
  obtain ⟨rfl, rfl, hh⟩ := h
  cases eq_of_heq hh
  exact ⟨rfl, rfl, HEq.rfl⟩

private theorem Same.trans {i : X ≅ Y} {j : X' ≅ Y'} {k : Y ≅ Z} {l : Y' ≅ Z'}
    (h : Same i j) (g : Same k l) : Same (i ≪≫ k) (j ≪≫ l) := by
  obtain ⟨rfl, rfl, hh⟩ := h
  obtain ⟨_, rfl, gg⟩ := g
  cases eq_of_heq hh
  cases eq_of_heq gg
  exact ⟨rfl, rfl, HEq.rfl⟩

variable [MonoidalCategory C]

private theorem Same.pair {W W' : C} {i : X ≅ Y} {j : X' ≅ Y'} {k : W ≅ Z} {l : W' ≅ Z'}
    (h : Same i j) (g : Same k l) : Same (i ⊗ᵢ k) (j ⊗ᵢ l) := by
  obtain ⟨rfl, rfl, hh⟩ := h
  obtain ⟨rfl, rfl, gg⟩ := g
  cases eq_of_heq hh
  cases eq_of_heq gg
  exact ⟨rfl, rfl, HEq.rfl⟩

private theorem Same.assoc (x : X = X') (y : Y = Y') (z : Z = Z') :
    Same (α_ X Y Z) (α_ X' Y' Z') := by
  subst_vars
  exact ⟨rfl, rfl, HEq.rfl⟩

private theorem Same.left (x : X = X') : Same (λ_ X) (λ_ X') := by
  subst_vars
  exact ⟨rfl, rfl, HEq.rfl⟩

private theorem Same.swap [BraidedCategory C] (x : X = X') (y : Y = Y') :
    Same (β_ X Y) (β_ X' Y') := by
  subst_vars
  exact ⟨rfl, rfl, HEq.rfl⟩

variable {a b : Boundary I} (c : I → C)

private theorem marked [BraidedCategory C] (d : J → C) (p : StructuralPath I a b)
    (f : a.Port → J) (g : b.Port → J)
    (hf : ∀ i, d (f i) = c (a.letter i)) (hg : g = f ∘ p.route) :
    ∃ q : StructuralPath J (a.paint f) (b.paint g), Same (q.iso d) (p.iso c) := by
  induction p with
  | refl x =>
    subst g
    exact ⟨.refl _, .refl (x.obj_paint c d hf)⟩
  | left x =>
    subst g
    exact ⟨.left _, .left (x.obj_paint c d (f := f ∘ Sum.inr) fun i => hf (.inr i))⟩
  | swap x y =>
    subst g
    exact ⟨.swap _ _, .swap (x.obj_paint c d (f := f ∘ Sum.inl) fun i => hf (.inl i))
      (y.obj_paint c d (f := f ∘ Sum.inr) fun i => hf (.inr i))⟩
  | assoc x y z =>
    subst g
    refine ⟨.assoc _ _ _, Same.assoc ?_ ?_ ?_⟩
    · exact x.obj_paint c d (f := fun i => f (.inl (.inl i))) fun i => hf (.inl (.inl i))
    · exact y.obj_paint c d (f := fun i => f (.inl (.inr i))) fun i => hf (.inl (.inr i))
    · exact z.obj_paint c d (f := f ∘ Sum.inr) fun i => hf (.inr i)
  | symm p ih =>
    subst g
    obtain ⟨t, ht⟩ := ih (f ∘ p.route.symm) f
      (fun i => (hf _).trans (congrArg c (p.symm.letter_route i)))
      (by funext i; simp only [Function.comp_apply, Equiv.symm_apply_apply])
    exact ⟨.symm t, ht.symm⟩
  | trans p q ih jh =>
    obtain ⟨t, ht⟩ := ih f (f ∘ p.route) hf rfl
    obtain ⟨u, hu⟩ := jh (f ∘ p.route) g (fun i => (hf _).trans (congrArg c (p.letter_route i))) hg
    exact ⟨.trans t u, ht.trans hu⟩
  | pair p q ih jh =>
    subst g
    obtain ⟨t, ht⟩ := ih (f ∘ Sum.inl) _ (fun i => hf (.inl i)) rfl
    obtain ⟨u, hu⟩ := jh (f ∘ Sum.inr) _ (fun i => hf (.inr i)) rfl
    exact ⟨.pair t u, ht.pair hu⟩

/-- The structural maps of parallel paths coincide whenever their bijections
of input occurrences agree. No hypothesis on the labels or their values is needed. -/
theorem coherence_of_route [SymmetricCategory C] (p q : StructuralPath I a b)
    (h : p.route = q.route) : (p.iso c).hom = (q.iso c).hom := by
  let d (i : a.Port) := c (a.letter i)
  obtain ⟨u, hu⟩ := marked c d p id p.route (fun _ => rfl) rfl
  obtain ⟨v, hv⟩ := marked c d q id p.route (fun _ => rfl) (by rw [h]; rfl)
  have e : u.iso d = v.iso d := Iso.ext (coherence d u v (a.nodup_paint Function.injective_id))
  exact congrArg Iso.hom (eq_of_heq (hu.eq.symm.trans ((heq_of_eq e).trans hv.eq)))

end CatLib.StringDiagram.StructuralPath

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:38:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PlaceCrossing
public import CatLib.FusionCategory.Frobenius.FramedSlots
import Mathlib.Data.Fintype.Pigeonhole

/-! # A positive power intertwines with an ordinary Artin braid

The state is a placement. A transition pulls the placement through
the given endomorphism. An arbitrary choice of transitions on the
finite nonempty set has a cycle.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [MonoidalCategory C] {T : C}

variable {P : Slots T} {m n : ℕ} {A B D E : Word C} [BraidedCategory C]

private theorem cycle {S : Type*} [Finite S] (f : S → S) (a : S) :
    ∃ u k, 0 < k ∧ f^[k] u = u := by
  obtain ⟨i,j,hne,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun i => f^[i] a)
  have aux (p q : ℕ) (lt : p < q) (eq : f^[p] a = f^[q] a) :
      ∃ u k, 0 < k ∧ f^[k] u = u := by
    refine ⟨f^[p] a,q-p,by omega,?_⟩
    exact (Function.iterate_add_apply f (q-p) p a).symm.trans
      ((congrArg (fun t => f^[t] a) (Nat.sub_add_cancel lt.le)).trans eq.symm)
  rcases hne.lt_or_gt with l|l
  · exact aux i j l h
  · exact aux j i l h.symm

theorem Carries.cycle_power {f : A.obj ⟶ A.obj} (h : Carries P A A f)
    (hp : ∀ X, (P X).Finite) (hs : ∀ X i, i ∈ P X → ∃ j, i ≫ j = 𝟙 _)
    {j} (hj : Place P 0 A n j) :
    ∃ (k : ℕ) (_ : 0 < k) (b : GroupOn n) (a : Retract A.obj (word T n)),
      ((End.of f)^k).asHom ≫ a.i = a.i ≫ move T b := by
  let S := {g | Place P 0 A n g}
  let : Finite S := (Place.finite hp A 0 n).to_subtype
  have step (u : S) : ∃ (v : S) (b : GroupOn n), word T 0 ◁ f ≫ u.val = v.val ≫ move T b := by
    obtain ⟨v,hv,b,hb⟩ := h u.property
    exact ⟨⟨v,hv⟩,b,hb⟩
  choose s b hb using step
  obtain ⟨u,k,hk,he⟩ := cycle s ⟨j,hj⟩
  have iter (m : ℕ) : ∃ c : GroupOn n,
      word T 0 ◁ ((End.of f)^m).asHom ≫ u.val = (s^[m] u).val ≫ move T c := by
    induction m with
    | zero => exact ⟨1,by simp [move]⟩
    | succ m ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c*b (s^[m] u),?_⟩
      erw [pow_succ,End.mul_asHom,whiskerLeft_comp,Category.assoc,hc,
        ← Category.assoc,hb,Function.iterate_succ_apply']
      simp only [move,map_mul,Aut.mul_asIso,Iso.trans_hom,Category.assoc]
  obtain ⟨c,hc⟩ := iter k
  rw [he] at hc
  obtain ⟨v,hv⟩ := Place.split (show Place P 0 A n u.val from u.property) hs
  let a : Retract A.obj (word T n) := ⟨(λ_ _).inv ≫ u.val,v ≫ (λ_ _).hom,by
    rw [Category.assoc,← Category.assoc u.val,hv,Category.id_comp,Iso.inv_hom_id]⟩
  refine ⟨k,hk,c,a,?_⟩
  dsimp only [a]
  rw [leftUnitor_inv_naturality_assoc,Category.assoc]
  exact congrArg ((λ_ A.obj).inv ≫ ·) hc

end CatLib.Frobenius.Alexander

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:21:02 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.ShuffleSlide
public import CatLib.RepresentationTheory.OrientedBrauer.MatchingCount
public import CatLib.RepresentationTheory.OrientedBrauer.FiniteHom
public import Mathlib.GroupTheory.OrderOfElement

/-! # Finiteness of the group of through-strand diagrams

A shuffle is specified by the endpoint of the first strand and a
shuffle on the remaining strands. Thus for any two fixed words there
are finitely many shuffles. For equal words composition makes these
a finite cancellative monoid, hence a group.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 610000
variable {k : Type} [Field k] {t : k} {σ : Option k} {l m : List Bool}
local notation "w" => word t σ
local notation "V" => strand t σ
local notation "I" => inclusion (Word t σ)

private theorem Shuffle.empty {f : w l ⟶ w m} (h : Shuffle f) (a : l = []) :
    ∃ e : l = m, f = eqToHom (congrArg (w) e) := by
  induction h with
  | id => exact ⟨rfl,rfl⟩
  | step g len =>
    subst_vars
    cases g with
    | stay => exact ⟨rfl,rfl⟩
    | cup => simp at len
  | comp _ _ i j =>
    obtain ⟨rfl,e⟩ := i a
    obtain ⟨rfl,d⟩ := j a
    exact ⟨rfl,by rw [e,d,eqToHom_trans]⟩

variable (t σ) in
theorem shuffle_finite (l m : List Bool) :
    Finite {f : word t σ l ⟶ word t σ m // Shuffle f} := by
  induction l generalizing m with
  | nil =>
    have : Subsingleton {f : word t σ [] ⟶ word t σ m // Shuffle f} := by
      constructor
      intro f g
      obtain ⟨e,h⟩ := f.property.empty rfl
      obtain ⟨_,q⟩ := g.property.empty rfl
      exact Subtype.ext (h.trans q.symm)
    infer_instance
  | cons x l ih =>
    let A (m : List Bool) := {f : w l ⟶ w m // Shuffle f}
    have (p : Pick x m) : Finite (A p.1) := ih _
    let insert : (Σ p : Pick x m, A p.1) → {f : w (x :: l) ⟶ w m // Shuffle f} :=
      fun ⟨p,g⟩ => ⟨V x ◁ g.val ≫ p.2.push t σ, (g.property.under x).comp (p.2.push_shuffle t σ)⟩
    apply Finite.of_surjective insert
    intro f
    obtain ⟨r,q,g,h,e⟩ := f.property.slide_push (x := x) (.here l)
    rw [Insert.push,Category.id_comp] at e
    exact ⟨⟨⟨r,q⟩,⟨g,h⟩⟩,Subtype.ext e.symm⟩

variable (t σ l)

def shuffleMonoid : Submonoid (End (w l)) where
  carrier := {g | Shuffle g.asHom}
  one_mem' := Shuffle.id _
  mul_mem' := fun {_ _} ha hb => Shuffle.comp hb ha

theorem shuffle_group :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), ∃ ρ : G →* End ((I).obj (w l)),
      ∀ f : w l ⟶ w l, Shuffle f → ∃ g : G, (ρ g).asHom = (I).map f := by
  let S := shuffleMonoid t σ l
  have : Finite S := by
    have := shuffle_finite t σ l l
    exact Finite.of_injective
      (fun g : S => (⟨g.val.asHom,g.property⟩ : {f : w l ⟶ w l // Shuffle f}))
      fun a b h => Subtype.ext (End.ext (congrArg Subtype.val h))
  let : LeftCancelMonoid S :=
    { (inferInstance : Monoid S) with
      mul_left_cancel := by
        intro a b c h
        have e : Shuffle a.val.asHom := a.property
        have := e.isIso
        exact Subtype.ext (End.ext ((cancel_mono a.val.asHom).mp
          (congrArg (fun g : S => g.val.asHom) h))) }
  let : Group S := LeftCancelMonoid.groupOfFinite
  exact ⟨S,inferInstance,inferInstance,((I).mapEnd (w l)).comp S.subtype,
    fun f h => ⟨⟨End.of f,h⟩,rfl⟩⟩

end CatLib.OrientedBrauer

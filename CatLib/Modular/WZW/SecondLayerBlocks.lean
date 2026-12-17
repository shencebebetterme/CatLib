/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:29:23 +08:00
-/
module

public import CatLib.Modular.WZW.SecondLayerExtensions

/-! # Indecomposable blocks through the second layer

A nonsimple indecomposable must have both members of a linked pair
among its constituents. Conversely no other labels occur in that
indecomposable. This is a restriction on composition factors only.
It makes no assertion about which linked extensions are realized.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (hk : 1 ≤ k) (hd : 2 < t.dualCoxeter)
    (ht : ∀ i, t.adjointLabel i ≤ 1)
local notation "A" => Weight t (k+2)
local notation "C" => t.TypeOneModules k

/-- A two-label block. Both labels occur, and no others occur. -/
def SecondBlock (X : C) : Prop :=
  ∃ (a : Weight t k) (b : A), t.level a.val = k ∧ b.val = a.val + t.adjointLabel ∧
    IsSubquotientOf a.integrableModule X ∧ IsSubquotientOf (b.secondModule hk hd) X ∧
    ∀ S [Simple S], IsSubquotientOf S X →
      Nonempty (S ≅ a.integrableModule) ∨ Nonempty (S ≅ b.secondModule hk hd)

namespace BoundedAbove
variable {X : t.TypeOneModules k}

private theorem simple_of_one_label (d : Indecomposable X) (a : A)
    (h : ∀ S [Simple S], IsSubquotientOf S X → Nonempty (S ≅ a.secondModule hk hd)) :
    Simple X := by
  let L := fun _ : Unit => a.secondModule hk hd
  have hs : HasFiniteLength.FactorsIn L X := fun S _ u => ⟨(),h S u⟩
  obtain ⟨n,v,⟨e⟩⟩ := HasFiniteLength.decomposition_of_split L
    (LocallyFinite.finite_length ℂ X) hs (fun _ _ => a.second_selfExtension_split hk hd)
  let V := fun i => L (v i)
  have hn : Nonempty (Fin n) := by
    by_contra h0
    apply d.1
    rw [IsZero.iff_id_eq_zero, ← cancel_mono e.hom]
    exact biproduct.hom_ext _ _ fun i => (h0 ⟨i⟩).elim
  obtain ⟨i⟩ := hn
  let r : Retract (a.secondModule hk hd) X :=
    (show Retract (V i) (⨁ V) from
      ⟨biproduct.ι V i,biproduct.π V i,biproduct.ι_π_self _ _⟩).trans (Retract.ofIso e.symm)
  have : IsIso (r.i ≫ r.r) := by rw [r.retract]; infer_instance
  have := isIso_of_retract_of_indecomposable d (Simple.not_isZero _) r.i r.r
  exact Simple.of_iso (asIso r.i).symm

include ht in
private theorem block_of_pair (h : BoundedAbove X (k+2)) (d : Indecomposable X)
    (a b : A) (ha : IsSubquotientOf (a.secondModule hk hd) X)
    (hb : IsSubquotientOf (b.secondModule hk hd) X)
    (la : t.level a.val = k) (e : b.val = a.val + t.adjointLabel) :
    SecondBlock hk hd X := by
  refine ⟨⟨a.val,la.le⟩,b,la,e,ha,hb,?_⟩
  intro S s hs
  obtain ⟨c,hc,hc'⟩ := h.second_factor hk hd S hs
  rcases secondLinked_of_indecomposable hk hd ht d a c ha hc' with h|⟨lc,he⟩|⟨_,he⟩
  · subst c; exact Or.inl hc
  · rw [he,t.level_add,t.level_adjointLabel] at la
    omega
  · have eq : c = b := Subtype.ext (he.trans e.symm)
    subst c
    exact Or.inr hc

include ht in
/-- An indecomposable with this bound is either simple or supported
precisely on a reflective pair of levels k and k+2. -/
theorem indecomposable_second (h : BoundedAbove X (k+2)) (d : Indecomposable X) :
    (∃ a : A, Nonempty (X ≅ a.secondModule hk hd)) ∨ SecondBlock hk hd X := by
  obtain ⟨S,s,p,hp⟩ := (LocallyFinite.finite_length ℂ X).some.exists_simple_quotient (𝟙 X) d.1
  obtain ⟨a,_,ha⟩ := h.second_factor hk hd S ⟨X,𝟙 X,p,inferInstance,hp⟩
  by_cases u : ∀ b : A, IsSubquotientOf (b.secondModule hk hd) X → a = b
  · have : Simple X := by
      apply simple_of_one_label hk hd d a
      intro T st ht
      obtain ⟨b,hb,hb'⟩ := h.second_factor hk hd T ht
      exact (u b hb').symm ▸ hb
    exact Or.inl (h.simple_second hk hd)
  push Not at u
  obtain ⟨b,hb,ne⟩ := u
  rcases secondLinked_of_indecomposable hk hd ht d a b ha hb with eq|⟨l,e⟩|⟨l,e⟩
  · exact (ne eq).elim
  · exact Or.inr (h.block_of_pair hk hd ht d b a hb ha l e)
  · exact Or.inr (h.block_of_pair hk hd ht d a b ha hb l e)

include ht in
theorem second_decomposition (h : BoundedAbove X (k+2)) :
    ∃ n : ℕ, ∃ V : Fin n → (C), Nonempty (X ≅ ⨁ V) ∧ ∀ i, Indecomposable (V i) ∧
      ((∃ a : A, Nonempty (V i ≅ a.secondModule hk hd)) ∨ SecondBlock hk hd (V i)) := by
  obtain ⟨n,V,d,⟨e⟩⟩ := (LocallyFinite.finite_length ℂ X).exists_indecomposable_decomposition
  exact ⟨n,V,⟨e⟩,fun i => ⟨d i,
    (h.of_mono (biproduct.ι V i ≫ e.inv)).indecomposable_second hk hd ht (d i)⟩⟩

end BoundedAbove
end CatLib.WZW.DynkinType

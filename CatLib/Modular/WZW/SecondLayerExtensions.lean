/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:28:24 +08:00
-/
module

public import CatLib.Modular.WZW.SecondLayer
public import CatLib.Modular.WZW.SecondLayerModule
public import CatLib.Modular.WZW.ClosedSemisimple
public import CatLib.CategoryTheory.Abelian.CentralSubquotients

/-! # Separation of type-one modules one layer beyond the alcove

The central loop operators separate all pairs except the pairs allowed
by the top reflection. They also force every simple subquotient of one
indecomposable into the same affine orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory Limits DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {t : DynkinType} {k : ℕ} (hk : 1 ≤ k) (hd : 2 < t.dualCoxeter)
    (ht : ∀ i, t.adjointLabel i ≤ 1)
local notation "A" => Weight t (k+2)

theorem DynkinType.LongestAction.loop_second (h : t.LongestAction k) (a : A)
    (Y : t.TypeOneModules k) :
    (h.loop Y).app (a.secondModule hk hd) =
      t.probeValue k Y a.val • 𝟙 (a.secondModule hk hd) :=
  h.loop_top Y a.val (a.secondVector_highest hk hd).proj
    (a.secondVector_highest hk hd).ne_zero (a.second_top hk hd).le

include hk ht in
theorem DynkinType.exists_probe_ne_second (a b : A) (hne : ¬ t.SecondLinked k a b) :
    ∃ Y : t.TypeOneModules k, t.probeValue k Y a.val ≠ t.probeValue k Y b.val := by
  by_contra! h
  exact hne ((t.affineRelated_iff_secondLinked k ht a b).mp
    (t.affineRelated_of_probe k hk _ _ h))

include ht in
/-- Extensions split unless the two different endpoints are an interior
label of level exactly k and its translate by the highest long root. -/
theorem Weight.second_extension_split (a b : A)
    (hne : a ≠ b → ¬ t.SecondLinked k a b) {X : t.TypeOneModules k}
    (i : b.secondModule hk hd ⟶ X) (p : X ⟶ a.secondModule hk hd) (z : i ≫ p = 0)
    (h : (ShortComplex.mk i p z).ShortExact) : IsSplitEpi p := by
  by_cases he : a = b
  · subst b
    exact a.second_selfExtension_split hk hd i p z h
  obtain ⟨Y,hY⟩ := exists_probe_ne_second hk ht a b (hne he)
  let e := t.longestAction k
  exact splitEpi_of_distinct_scalars h (e.loop Y)
    (e.loop_second hk hd a Y) (e.loop_second hk hd b Y) hY

namespace DynkinType
variable {X : t.TypeOneModules k}

theorem BoundedAbove.simple_second (h : BoundedAbove X (k+2)) [Simple X] :
    ∃ a : A, Nonempty (X ≅ a.secondModule hk hd) := by
  obtain ⟨a,x,hx,_⟩ := h.highest
  exact ⟨a,a.iso_second_of_highest hk hd hx⟩

theorem BoundedAbove.second_factor (h : BoundedAbove X (k+2))
    (S : t.TypeOneModules k) [Simple S] (hs : IsSubquotientOf S X) :
    ∃ a : A, Nonempty (S ≅ a.secondModule hk hd) ∧ IsSubquotientOf (a.secondModule hk hd) X := by
  obtain ⟨U,i,p,hi,hp⟩ := hs
  obtain ⟨a,⟨e⟩⟩ := ((h.of_mono i).of_epi p).simple_second hk hd
  exact ⟨a,⟨e⟩,U,i,p ≫ e.hom,hi,inferInstance⟩

include ht in
theorem secondLinked_of_indecomposable (d : Indecomposable X) (a b : A)
    (ha : IsSubquotientOf (a.secondModule hk hd) X)
    (hb : IsSubquotientOf (b.secondModule hk hd) X) :
    t.SecondLinked k a b := by
  apply (t.affineRelated_iff_secondLinked k ht a b).mp
  apply t.affineRelated_of_probe k hk
  intro Y
  let e := t.longestAction k
  exact (LocallyFinite.finite_length ℂ X).central_scalar_eq d ha hb (e.loop Y)
    (e.loop_second hk hd a Y) (e.loop_second hk hd b Y)

end DynkinType
end CatLib.WZW

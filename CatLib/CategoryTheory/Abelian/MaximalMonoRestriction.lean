/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:17:23 +08:00
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.Order.Shrink
public import Mathlib.Order.Zorn

/-! # Simultaneous monomorphism restrictions in Grothendieck categories

A family of maps out of J may be monic on a given subobject A. Enlarge A
to a maximal subobject on which all these restrictions remain monic. The
AB5 axiom gives the upper bounds of chains needed for Zorn's lemma.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
attribute [local instance] IsFiltered.isConnected
set_option backward.isDefEq.respectTransparency false

universe w
variable {D : Type*} [Category* D] [Abelian D] [IsGrothendieckAbelian.{w} D]
    {J B : D}

omit [Abelian D] [IsGrothendieckAbelian.{w} D] in
lemma mono_restrict_mk {A : D} (i : A ⟶ J) [Mono i] (g : J ⟶ B) [Mono (i ≫ g)] :
    Mono ((Subobject.mk i).arrow ≫ g) := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc]
  infer_instance

/-- A filtered diagram of subobjects admits an upper bound preserving all
common monomorphism restrictions. -/
private lemma common_mono_upper_bound {I : Type w} [SmallCategory I] [IsFiltered I]
    (S : I ⥤ Subobject J) :
    ∃ M : Subobject J, (∀ i, S.obj i ≤ M) ∧
      ∀ g : J ⟶ B, (∀ i, Mono ((S.obj i).arrow ≫ g)) → Mono (M.arrow ≫ g) := by
  let F := S ⋙ Subobject.underlying
  let c : Cocone F := Cocone.mk J
    { app i := (S.obj i).arrow
      naturality i j f := by simp [F] }
  let u := colimit.desc F c
  have hu (i : I) : colimit.ι F i ≫ u = (S.obj i).arrow := colimit.ι_desc c i
  have hc : Mono c.ι := NatTrans.mono_of_mono_app _
  have : Mono u := colim.map_mono' c.ι (colimit.isColimit F) (isColimitConstCocone I J)
    u (by intro i; simpa [c] using hu i)
  refine ⟨Subobject.mk u, fun i => Subobject.le_mk_of_comm _ (hu i), ?_⟩
  intro g hg
  let t : F ⟶ (Functor.const I).obj B :=
    { app i := (S.obj i).arrow ≫ g
      naturality i j f := by simp [F] }
  have : Mono t := NatTrans.mono_of_mono_app _
  have : Mono (u ≫ g) := colim.map_mono' t (colimit.isColimit F) (isColimitConstCocone I B)
    (u ≫ g) (by intro i; simpa [t] using congrArg (· ≫ g) (hu i))
  exact mono_restrict_mk _ _

/-- Enlarge A maximally subject to every map in P being monic on A. -/
theorem maximal_mono_restriction (P : (J ⟶ B) → Prop) (A : Subobject J)
    (hA : ∀ g, P g → Mono (A.arrow ≫ g)) :
    ∃ M : Subobject J, A ≤ M ∧ Maximal (fun L => ∀ g, P g → Mono (L.arrow ≫ g)) M := by
  refine zorn_le_nonempty₀ {L : Subobject J | ∀ g, P g → Mono (L.arrow ≫ g)} ?_ A hA
  intro c hc chain y hy
  let e := orderIsoShrink.{w} c
  have : Nonempty (Shrink.{w} c) := ⟨e ⟨y, hy⟩⟩
  have : IsDirectedOrder (Shrink.{w} c) := by
    constructor
    intro i j
    obtain ⟨k,hk,hi,hj⟩ := chain.directedOn _ (e.symm i).property _ (e.symm j).property
    exact ⟨e ⟨k,hk⟩, e.symm_apply_le.mp hi, e.symm_apply_le.mp hj⟩
  let S : Shrink.{w} c ⥤ Subobject J :=
    (show Monotone (fun i => (e.symm i).val) from fun _ _ h => e.symm.monotone h).functor
  obtain ⟨M,hM,mono⟩ := common_mono_upper_bound (B := B) S
  refine ⟨M, fun g hg => mono g (fun i => hc (e.symm i).property g hg), ?_⟩
  intro z hz
  have h : (e.symm (e ⟨z,hz⟩)).val ≤ M := hM _
  simpa using h

end CatLib

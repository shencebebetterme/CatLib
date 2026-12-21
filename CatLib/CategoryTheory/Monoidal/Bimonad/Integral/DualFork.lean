/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:40:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Universal

/-! # Universal factorizations from equalizers after contravariant duality -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

open Opposite
variable {C : Type*} [Category* C]

variable (E : C ≌ Cᵒᵖ) {X Z : C}
    {P : ∀ {Y : C}, (X ⟶ Y) → Prop}
    {a b : (E.functor.obj X).unop ⟶ Z}
    (h : ∀ {Y} (f : X ⟶ Y), P f ↔
      (E.functor.map f).unop ≫ a = (E.functor.map f).unop ≫ b)
    {A : C} {i : A ⟶ (E.functor.obj X).unop}
    {e : i ≫ a = i ≫ b} (t : IsLimit (Fork.ofι i e))

def converted (i : A ⟶ (E.functor.obj X).unop) : X ⟶ E.inverse.obj (op A) :=
  E.functor.preimage (i.op ≫ E.counitIso.inv.app (op A))

theorem converted_map : E.functor.map (converted E i) = i.op ≫ E.counitIso.inv.app (op A) :=
  E.functor.map_preimage _

include t in
theorem converted_epi : Epi (converted E i) := by
  let : Mono i := Fork.IsLimit.mono t
  let : Epi (E.functor.map (converted E i)) := by rw [converted_map]; infer_instance
  exact E.functor.epi_of_epi_map inferInstance

def ofFork (h : ∀ {Y} (f : X ⟶ Y), P f ↔
      (E.functor.map f).unop ≫ a = (E.functor.map f).unop ≫ b)
    (t : IsLimit (Fork.ofι i e)) : Solution P where
  obj := E.inverse.obj (op A)
  arrow := converted E i
  prop := by
    rw [h,converted_map,unop_comp,Quiver.Hom.unop_op,assoc,assoc,e]
  desc f u := by
    let := converted_epi E t
    obtain ⟨p,w⟩ := Fork.IsLimit.lift' t _ ((h f).mp u)
    change p ≫ i = (E.functor.map f).unop at w
    refine ⟨E.functor.preimage (E.counitIso.hom.app (op A) ≫ p.op),?_,?_⟩
    · apply E.functor.map_injective
      rw [Functor.map_comp,converted_map,Functor.map_preimage,assoc,Iso.inv_hom_id_app_assoc,
        ← op_comp,w,Quiver.Hom.op_unop]
    · intro g hg
      apply (cancel_epi (converted E i)).mp
      rw [hg]
      apply E.functor.map_injective
      rw [Functor.map_comp,converted_map,Functor.map_preimage,assoc,Iso.inv_hom_id_app_assoc,
        ← op_comp,w,Quiver.Hom.op_unop]

def converted_limit (t : IsLimit (Fork.ofι i e)) :
    IsLimit (Fork.ofι (E.functor.map (converted E i)).unop
      (by rw [converted_map,unop_comp,Quiver.Hom.unop_op,assoc,assoc,e] :
        (E.functor.map (converted E i)).unop ≫ a = (E.functor.map (converted E i)).unop ≫ b)) := by
  refine IsLimit.ofIsoLimit t (Fork.ext (E.counitIso.app (op A)).unop ?_)
  change (E.counitIso.app (op A)).unop.hom ≫ (E.functor.map (converted E i)).unop = i
  rw [converted_map,unop_comp,Quiver.Hom.unop_op]
  exact (Iso.hom_inv_id_assoc ((E.counitIso.app (op A)).unop) i)

theorem converted_natural {Y A' : C} {j : A' ⟶ (E.functor.obj Y).unop}
    (f : X ⟶ Y) (p : A' ⟶ A) (w : j ≫ (E.functor.map f).unop = p ≫ i) :
    f ≫ converted E j = converted E i ≫ E.inverse.map p.op := by
  apply E.functor.map_injective
  have n := E.counitIso.inv.naturality p.op
  have eq : E.functor.map f ≫ j.op = i.op ≫ p.op :=
    Quiver.Hom.unop_inj w
  erw [Functor.map_comp,Functor.map_comp,converted_map,converted_map,assoc,
    ← n,← assoc,eq,assoc]
  rfl

variable {T : C ⥤ C} {Q : ∀ x : C, ∀ {Y : C}, (T.obj x ⟶ Y) → Prop}
    (s : ∀ x, Solution (Q x))
    (pre : ∀ {x y z : C} (f : x ⟶ y) (u : T.obj y ⟶ z), Q y u → Q x (T.map f ≫ u))

def identify (I : C ⥤ C) (p : ∀ x, (s x).obj = I.obj x)
    (w : ∀ {x y} (f : x ⟶ y), T.map f ≫ (s y).arrow ≫ eqToHom (p y) =
      (s x).arrow ≫ eqToHom (p x) ≫ I.map f)
    (u : ∀ x, Epi (s x).arrow) :
    Solution.functor s pre ≅ I :=
  NatIso.ofComponents (fun x => eqToIso (p x)) (by
    intro x y f
    apply (cancel_epi (s x).arrow).mp
    erw [← assoc,((s x).desc _ (pre f _ (s y).prop)).choose_spec.1,assoc]
    exact w f)

end CatLib.Bimonad.Integral

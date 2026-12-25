/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:40:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Tensorator

/-! # Transport of tensorators and gauge equivalence

A natural isomorphism determines the transported comparison. Gauge equivalence
is its expression in the coordinates of a fixed tensorator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C} {B : TensorReassociation D} {F : C ⥤ D}
  (p q : A.Comparison B F)
variable {G : C ⥤ D} (e : F ≅ G)

/-- Transport a candidate tensorator to a naturally isomorphic functor. -/
def transported : two B G ≅ pair A ⋙ G :=
  CategoryTheory.Functor.isoWhiskerRight (NatIso.prod e.symm e.symm) (pair B) ≪≫
    constraint p ≪≫ CategoryTheory.Functor.isoWhiskerLeft (pair A) e

@[reassoc] theorem transported_eq (X Y : C) :
    B.map (e.hom.app X) (e.hom.app Y) ≫ (transported p e).hom.app (X,Y) =
      (p.μ X Y).hom ≫ e.hom.app (A.tensor X Y) := by
  change _ ≫ B.map (e.inv.app X) (e.inv.app Y) ≫ _ = _
  rw [← assoc, B.map_comp, Iso.hom_inv_id_app, Iso.hom_inv_id_app, B.map_id, id_comp]
  rfl

@[reassoc] theorem map_right (B : TensorReassociation D) {X Y Z W V : D}
    (f : X ⟶ Y) (g : W ⟶ V) (h : Y ⟶ Z) :
    B.map f g ≫ B.right h V = B.map (f ≫ h) g := by
  rw [right, B.map_comp, comp_id]

@[reassoc] theorem map_left (B : TensorReassociation D) {X Y Z W V : D}
    (f : W ⟶ V) (g : X ⟶ Y) (h : Y ⟶ Z) :
    B.map f g ≫ B.left V h = B.map f (g ≫ h) := by
  rw [left, B.map_comp, comp_id]

/-- Transport preserves the tensorator axiom. -/
theorem compatible_transport : Compatible (transported p e) := by
  intro X Y Z
  have h : IsIso (B.map (B.map (e.hom.app X) (e.hom.app Y)) (e.hom.app Z)) :=
    (pair B).map_isIso (Iso.prod
      ((pair B).mapIso ((e.app X).prod (e.app Y))) (e.app Z)).hom
  apply (cancel_epi (B.map (B.map (e.hom.app X) (e.hom.app Y)) (e.hom.app Z))).mp
  rw [map_right_assoc, transported_eq, ← assoc _ (B.α _ _ _), B.naturality, assoc,
    map_left_assoc, transported_eq]
  have l : B.map ((p.μ X Y).hom ≫ e.hom.app (A.tensor X Y)) (e.hom.app Z) =
      B.right (p.μ X Y).hom (F.obj Z) ≫ B.map (e.hom.app (A.tensor X Y)) (e.hom.app Z) := by
    rw [right, B.map_comp, id_comp]
  have r : B.map (e.hom.app X) ((p.μ Y Z).hom ≫ e.hom.app (A.tensor Y Z)) =
      B.left (F.obj X) (p.μ Y Z).hom ≫ B.map (e.hom.app X) (e.hom.app (A.tensor Y Z)) := by
    rw [left, B.map_comp, id_comp]
  rw [l, r, assoc, assoc (B.left _ _), transported_eq_assoc, transported_eq,
    ← e.hom.naturality, p.assoc_assoc]

/-- The transported tensorator. -/
def transport : A.Comparison B G :=
  ofCompatible (transported p e) (compatible_transport p e)

theorem intertwines_transport (a : Aut F) : Intertwines p (transport p a.asIso) a :=
  fun X Y => (transported_eq p a.asIso X Y).symm

variable (r : A.Comparison B F) (a : Aut F)

theorem tensor_gauge_iff :
    outside B F a * tensorDiff p q = tensorDiff p r * merge p a ↔ Intertwines q r a := by
  rw [aut_eq_iff]
  have sq (X Y : C) :
      (outside B F a * tensorDiff p q).asIso.hom.app (X,Y) =
        (tensorDiff p r * merge p a).asIso.hom.app (X,Y) ↔
      (q.μ X Y).hom ≫ a.asIso.hom.app (A.tensor X Y) =
        B.map (a.asIso.hom.app X) (a.asIso.hom.app Y) ≫ (r.μ X Y).hom := by
    change ((p.μ X Y).hom ≫ (q.μ X Y).inv) ≫ B.map _ _ =
      ((p.μ X Y).hom ≫ a.asIso.hom.app (A.tensor X Y) ≫ (p.μ X Y).inv) ≫
        (p.μ X Y).hom ≫ (r.μ X Y).inv ↔ _
    simp only [assoc, Iso.inv_hom_id_assoc, Iso.cancel_iso_hom_left]
    rw [(q.μ X Y).inv_comp_eq, ← assoc, (r.μ X Y).eq_comp_inv, eq_comm]
    rfl
  exact ⟨fun h X Y => (sq X Y).mp (h (X,Y)), fun h X => (sq X.1 X.2).mpr (h _ _)⟩

/-- The usual relation by a monoidal natural isomorphism. -/
def tensorSetoid (A : TensorReassociation C) (B : TensorReassociation D) (F : C ⥤ D) :
    Setoid (A.Comparison B F) where
  r t s := ∃ f, Intertwines t s f
  iseqv := by
    have h (t s : A.Comparison B F) :
        (∃ f, Intertwines t s f) ↔
        Gauge (outside B F) (merge t) (tensorDiff t t) (tensorDiff t s) :=
      exists_congr fun _ => (tensor_gauge_iff _ _ _ _).symm
    constructor
    · intro t
      exact (h t t).mpr ((gauge_equivalence _ _).refl _)
    · intro t s e
      exact (exists_congr (fun _ => tensor_gauge_iff t s t _)).mp
        ((gauge_equivalence _ _).symm ((h t s).mp e))
    · intro t s u e d
      exact (h t u).mpr ((gauge_equivalence _ _).trans ((h t s).mp e)
        ((exists_congr (fun _ => tensor_gauge_iff t s u _)).mpr d))

variable [B.Coherent]

/-- The gauge action preserves the degree-two equation. -/
theorem twoCycle_gauge {b c : Aut (two B F)} (h : TwoCycle p b)
    (k : Gauge (outside B F) (merge p) b c) : TwoCycle p c := by
  obtain ⟨t, ht⟩ := (tensoratorEquiv p).surjective ⟨b,h⟩
  obtain ⟨f,hf⟩ := k
  have he := (tensor_gauge_iff p t (transport t f.asIso) f).mpr (intertwines_transport _ _)
  rw [show tensorDiff p t = b from congrArg Subtype.val ht, hf] at he
  rw [mul_right_cancel he]
  exact twoCycle_diff _ _

/-- The factor set of degree-two cocycles. -/
def hTwo := Quotient (gaugeSetoid (outside B F) (merge p) (fun b : {x // TwoCycle p x} => b.val))

/-- Davydov §4. `Ms(F) ≃ h²(F)` with the equivalence on the left expressed directly
in terms of monoidal natural isomorphisms. -/
def hTwoEquiv : Quotient (tensorSetoid A B F) ≃ hTwo p :=
  Quotient.congr (tensoratorEquiv p) fun t s =>
    exists_congr fun f => (tensor_gauge_iff p t s f).symm

end CatLib.Twisting

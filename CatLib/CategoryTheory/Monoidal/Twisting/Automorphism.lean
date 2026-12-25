/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:37:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Powers
public import CatLib.CategoryTheory.Monoidal.Twisting.Gauge

/-! # Monoidal automorphisms as the first nonabelian cocycles

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §§3–4.
No unit, pentagon or invertibility of reassociation is used in this degree.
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

/-- The binary comparison in the direction of a multiplication. -/
def constraint : two B F ≅ pair A ⋙ F :=
  NatIso.ofComponents (fun X => p.μ X.1 X.2) fun f => p.natural f.1 f.2

theorem constraint_injective :
    Function.Injective (constraint (A := A) (B := B) (F := F)) := by
  rintro ⟨c,hc,tc⟩ ⟨d,hd,td⟩ h
  have he : c = d := funext fun X => funext fun Y =>
    congrArg (fun e : two B F ≅ pair A ⋙ F => e.app (X,Y)) h
  cases he
  rfl

/-- The quotient `d ∘ c⁻¹` of two oplax tensorators. -/
def tensorDiff : Aut (two B F) := diff (constraint p) (constraint q)

theorem tensorDiff_injective :
    Function.Injective (tensorDiff p) :=
  (coordinates (constraint p)).injective.comp constraint_injective

theorem tensorDiff_mul (r : A.Comparison B F) :
    tensorDiff q r * tensorDiff p q = tensorDiff p r := diff_mul _ _ _

/-- The middle coface, evaluated on the merged pair. -/
def merge : Aut F →* Aut (two B F) := pull (pair A) (constraint p)

variable (B F) in
/-- The product of the outer cofaces. -/
def outside : Aut F →* Aut (two B F) where
  toFun a := .of (CategoryTheory.Functor.isoWhiskerRight (NatIso.prod a.asIso a.asIso) (pair B))
  map_one' := aut_ext fun _ => B.map_id _ _
  map_mul' a b := aut_ext fun X =>
    (B.map_comp (b.asIso.hom.app X.1) (b.asIso.hom.app X.2)
      (a.asIso.hom.app X.1) (a.asIso.hom.app X.2)).symm

theorem outside_eq (a : Aut F) :
    outside B F a = addLeft B F F a * addRight B F F a := by
  apply aut_ext
  rintro ⟨X,Y⟩
  change B.map _ _ = B.map (a.asIso.hom.app X) (𝟙 _) ≫ B.map (𝟙 _) (a.asIso.hom.app Y)
  rw [B.map_comp, comp_id, id_comp]
  rfl

theorem ends_commute (a b : Aut F) :
    Commute (addLeft B F F a) (addRight B F F b) :=
  aut_ext fun X => (B.exchange (b.asIso.hom.app X.1) (a.asIso.hom.app X.2)).symm

/-- Davydov's `z¹(F)`. -/
def oneCycles : Subgroup (Aut F) := (outside B F).eqLocus (merge p)

/-- Compatibility of a natural isomorphism with two tensorators on the same functor. -/
def Intertwines (a : Aut F) : Prop :=
  ∀ X Y, (p.μ X Y).hom ≫ a.asIso.hom.app (A.tensor X Y) =
    B.map (a.asIso.hom.app X) (a.asIso.hom.app Y) ≫ (q.μ X Y).hom

theorem mem_oneCycles (a : Aut F) : a ∈ oneCycles p ↔ Intertwines p p a := by
  change outside B F a = merge p a ↔ _
  rw [aut_eq_iff]
  constructor
  · intro h X Y
    exact ((p.μ X Y).eq_comp_inv.mp ((h (X,Y)).trans (Category.assoc _ _ _).symm)).symm
  · rintro h ⟨X,Y⟩
    exact ((p.μ X Y).eq_comp_inv.mpr (h X Y).symm).trans (Category.assoc _ _ _)

theorem oneCycles_iff (a : Aut F) :
    a ∈ oneCycles p ↔ addLeft B F F a * addRight B F F a = merge p a := by
  rw [← outside_eq]
  rfl

end CatLib.Twisting

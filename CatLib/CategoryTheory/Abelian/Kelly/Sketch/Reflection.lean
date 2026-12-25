/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:24:26 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Relations
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Adjunction.Reflective


/-! # Reflection of the Yoneda embedding in the specified relations
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]

variable {I : Type u} (r : I → Relation X)

instance reflective : Reflective (models k r).ι := by
  have := rightAdjoint k r
  exact ⟨_,Adjunction.ofIsRightAdjoint _⟩

instance : HasColimits (Models k r) := hasColimits_of_reflective (models k r).ι

abbrev reflect := reflector (models k r).ι

abbrev adj := reflectorAdjunction (models k r).ι

instance : (reflect k r).Additive := (adj k r).left_adjoint_additive

theorem adj_smul {A : Psh k X} {H : Models k r} (a : k) (f : (reflect k r).obj A ⟶ H) :
    (adj k r).homEquiv A H (a • f) = a • (adj k r).homEquiv A H f := by
  change (adj k r).unit.app A ≫ (models k r).ι.map (a • f) =
    a • ((adj k r).unit.app A ≫ (models k r).ι.map f)
  rw [Functor.map_smul,Linear.comp_smul]

instance : (reflect k r).Linear k := by
  apply (Functor.linear_iff k _).mpr
  intro A a
  apply ((adj k r).homEquiv A ((reflect k r).obj A)).injective
  rw [← comp_id ((reflect k r).map _), (adj k r).homEquiv_naturality_left]
  rw [Linear.smul_comp,id_comp,adj_smul]

/-- The free model on each object of the input category. -/
abbrev free : X ⥤ Models k r := y k X ⋙ reflect k r

/-- Reflected representables still represent evaluation on models. -/
def point (A : X) (H : Models k r) :
    ((free k r).obj A ⟶ H) ≃ₗ[k] H.obj.obj.obj (op A) :=
  let e : ((free k r).obj A ⟶ H) ≃ₗ[k] ((y k X).obj A ⟶ H.obj) :=
    { __ := (adj k r).homAddEquiv ((y k X).obj A) H
      map_smul' a f := adj_smul k r a f }
  e.trans (evaluate A H.obj)

theorem point_left {A B : X} (f : B ⟶ A) (H : Models k r) (a : (free k r).obj A ⟶ H) :
    point k r B H ((free k r).map f ≫ a) =
      H.obj.obj.map f.op (point k r A H a) := by
  change evaluate B H.obj ((adj k r).homEquiv _ _ ((reflect k r).map ((y k X).map f) ≫ a)) = _
  rw [(adj k r).homEquiv_naturality_left,evaluate_left]
  rfl

theorem point_right {A : X} {H G : Models k r} (g : H ⟶ G) (a : (free k r).obj A ⟶ H) :
    point k r A G (a ≫ g) =
      g.hom.hom.app (op A) (point k r A H a) := by
  change evaluate A G.obj ((adj k r).homEquiv _ _ (a ≫ g)) = _
  rw [(adj k r).homEquiv_naturality_right,evaluate_right]
  rfl

/-- The resulting functor really makes the marked pairs cokernel diagrams. -/
theorem free_respects : Respects r (free k r) := by
  intro i H a ha
  let e (A : X) := (adj k r).homEquiv ((y k X).obj A) H
  have nat {A B : X} (f : A ⟶ B) (b : (free k r).obj B ⟶ H) :
      e A ((free k r).map f ≫ b) = (y k X).map f ≫ e B b :=
    (adj k r).homEquiv_naturality_left _ _
  have h : (y k X).map (r i).f ≫ e _ a = 0 := by
    rw [← nat,ha]
    exact (adj k r).homAddEquiv_zero _ _
  obtain ⟨b,hb,uniq⟩ := (models_iff k r H.obj).mp H.property i _ h
  refine ⟨(e _).symm b,?_,fun c hc => ?_⟩
  · apply (e _).injective
    rw [nat, Equiv.apply_symm_apply]
    exact hb
  · apply (e _).injective
    rw [Equiv.apply_symm_apply]
    apply uniq
    rw [← nat,hc]

end CatLib.Kelly.Sketch

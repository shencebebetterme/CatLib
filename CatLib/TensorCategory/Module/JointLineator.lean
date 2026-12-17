/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:24:06 +08:00
-/
module

public import CatLib.TensorCategory.Module.SimultaneousAction

/-! # A lineator for the action of a category and its dual

Restrict a simultaneous lineator to `(X,id)` and `(1,F)`. Its associativity
first gives the two module structures and then their interchange. In this
setting the right action is evaluation and its associator is the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v
attribute [local instance 2000] MonoidalLeftAction.monoidalOppositeLeftAction
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]

local notation "R" => RightExactModuleFunctor C M M k
local notation "D" => DualModuleCategory C M k
local notation "A" => C × DualModuleCategory C M k
local notation "B" => BimoduleFunctor C (RightExactModuleFunctor C M M k) M M

/-- The ordinary endofunctor underlying a dual object. -/
abbrev carrier (U : D) := U.unmop.obj.toFunctor

/-- The endofunctor associated to a pure pair. -/
abbrev pairFunctor (P : A) : M ⥤ M := actionLeft M P.1 ⋙ carrier P.2

/-- The action of a morphism of pairs at a fixed module object. -/
def pairMap {P Q : A} (f : P ⟶ Q) (m : M) : pairObj P m ⟶ pairObj Q m :=
  (carrier P.2).map (f.1 ⊵ₗ m) ≫ f.2.unmop.hom.hom.app (Q.1 ⊙ₗ m)

/-- An associative lineator on the pure actions `F(X ⊙ m)`. -/
structure JointLineator (H : M ⥤ M) where
  iso (P : A) (m : M) : pairObj P (H.obj m) ≅ H.obj (pairObj P m)
  left {P Q : A} (f : P ⟶ Q) (m : M) :
    pairMap f (H.obj m) ≫ (iso Q m).hom = (iso P m).hom ≫ H.map (pairMap f m)
  right (P : A) {m n : M} (g : m ⟶ n) :
    (pairFunctor P).map (H.map g) ≫ (iso P n).hom =
      (iso P m).hom ≫ H.map ((pairFunctor P).map g)
  assoc (P Q : A) (m : M) :
    (iso (P ⊗ Q) m).hom ≫ H.map (pairAssoc P Q m).hom =
      (pairAssoc P Q (H.obj m)).hom ≫ (pairFunctor P).map (iso Q m).hom ≫
        (iso P (pairObj Q m)).hom

namespace JointLineator
variable {H : M ⥤ M} (d : JointLineator (k := k) (C := C) H)


abbrev rPair (Y : D) : A := (𝟙_ C, Y)

def rIso (Y : D) (m : M) : pairObj (rPair Y) m ≅ (carrier Y).obj m :=
  (carrier Y).mapIso (λₗ[C] m)

/-- Transport along a comparison to a single action functor. -/
def adapt (P : A) (L : M ⥤ M) (a : ∀ m, pairObj P m ≅ L.obj m) (m : M) :
    L.obj (H.obj m) ≅ H.obj (L.obj m) :=
  (a (H.obj m)).symm ≪≫ d.iso P m ≪≫ H.mapIso (a m)

@[reassoc] theorem adapt_comm (P : A) (L : M ⥤ M) (a : ∀ m, pairObj P m ≅ L.obj m) (m : M) :
    (a (H.obj m)).hom ≫ (d.adapt P L a m).hom = (d.iso P m).hom ≫ H.map (a m).hom := by
  simp [adapt]

/-- All four choices of successive translations obey the same comparison
diagram when the pair of acting objects is identified with its product. -/
theorem combine {P Q S : A} (f : P ⊗ Q ⟶ S) (epi : ∀ m, Epi (pairMap f m))
    (L U V : M ⥤ M) (a : ∀ m, pairObj P m ≅ L.obj m) (b : ∀ m, pairObj Q m ≅ U.obj m)
    (c : ∀ m, pairObj S m ≅ V.obj m) (t : ∀ m, V.obj m ⟶ L.obj (U.obj m))
    (nat : ∀ {m n} (g : m ⟶ n),
      (pairFunctor P).map g ≫ (a n).hom = (a m).hom ≫ L.map g)
    (eq : ∀ m, pairMap f m ≫ (c m).hom ≫ t m =
      (pairAssoc P Q m).hom ≫ (pairFunctor P).map (b m).hom ≫ (a (U.obj m)).hom)
    (m : M) :
    (d.adapt S V c m).hom ≫ H.map (t m) =
      t (H.obj m) ≫ L.map (d.adapt Q U b m).hom ≫ (d.adapt P L a (U.obj m)).hom := by
  apply (cancel_epi (c (H.obj m)).hom).mp
  apply (cancel_epi (pairMap f (H.obj m))).mp
  rw [adapt_comm_assoc, ← Category.assoc, d.left, Category.assoc,
    ← H.map_comp, ← H.map_comp, eq, H.map_comp, ← Category.assoc, d.assoc, reassoc_of% eq]
  simp only [Category.assoc, ← reassoc_of% nat]
  erw [← (pairFunctor P).map_comp_assoc, adapt_comm, (pairFunctor P).map_comp,
    Category.assoc, adapt_comm, ← Category.assoc ((pairFunctor P).map (H.map _)), d.right,
    Category.assoc, ← H.map_comp]

def l (X : C) (m : M) : X ⊙ₗ H.obj m ≅ H.obj (X ⊙ₗ m) :=
  d.iso (X, 𝟙_ D) m

def r (Y : D) (m : M) := d.adapt (rPair Y) (carrier Y) (rIso Y) m

theorem r_nat (Y : D) {m n : M} (g : m ⟶ n) :
    (pairFunctor (rPair Y)).map g ≫ (rIso Y n).hom =
      (rIso Y m).hom ≫ (carrier Y).map g := by
  change (carrier Y).map ((𝟙_ C) ⊴ₗ g) ≫ (carrier Y).map (λₗ[C] n).hom = _
  rw [← Functor.map_comp, ← actionUnitIso_hom_naturality, Functor.map_comp]
  rfl

theorem left_assoc (X Y : C) (m : M) :
    (d.l (X ⊗ Y) m).hom ≫ H.map (αₗ X Y m).hom =
      (αₗ X Y (H.obj m)).hom ≫ X ⊴ₗ (d.l Y m).hom ≫ (d.l X (Y ⊙ₗ m)).hom := by
  let f : (X, 𝟙_ D) ⊗ (Y, 𝟙_ D) ⟶ (X ⊗ Y, 𝟙_ D) :=
    𝟙 (X ⊗ Y) ×ₘ (λ_ (𝟙_ D)).hom
  have e := d.left f m
  change (𝟙 (X ⊗ Y) ⊵ₗ H.obj m ≫ 𝟙 _) ≫ (d.l (X ⊗ Y) m).hom =
    (d.iso ((X, 𝟙_ D) ⊗ (Y, 𝟙_ D)) m).hom ≫ H.map (𝟙 (X ⊗ Y) ⊵ₗ m ≫ 𝟙 _) at e
  erw [id_actionHomLeft, Category.id_comp, Category.id_comp, id_actionHomLeft,
    Category.id_comp, H.map_id, Category.comp_id] at e
  rw [e]
  have h := d.assoc (X, 𝟙_ D) (Y, 𝟙_ D) m
  change (d.iso ((X, 𝟙_ D) ⊗ (Y, 𝟙_ D)) m).hom ≫ H.map ((αₗ X Y m).hom ≫ 𝟙 _) =
    ((αₗ X Y (H.obj m)).hom ≫ 𝟙 _) ≫ X ⊴ₗ (d.l Y m).hom ≫ (d.l X (Y ⊙ₗ m)).hom at h
  erw [Category.comp_id, Category.comp_id] at h
  exact h

theorem right_left (X : C) (Y : D) (m : M) :
    (d.iso (X,Y) m).hom = (carrier Y).map (d.l X m).hom ≫ (d.r Y (X ⊙ₗ m)).hom := by
  let f : rPair Y ⊗ (X, 𝟙_ D) ⟶ (X,Y) := (λ_ X).hom ×ₘ (ρ_ Y).hom
  have e := d.combine (P := rPair Y) (Q := (X, 𝟙_ D)) (S := (X,Y)) f (by
    intro n
    change Epi ((carrier Y).map ((λ_ X).hom ⊵ₗ n) ≫ 𝟙 _)
    rw [Category.comp_id]
    exact inferInstanceAs (Epi ((carrier Y).map ((actionRight C n).map (λ_ X).hom))))
    (carrier Y) (actionLeft M X) (pairFunctor (X,Y)) (rIso Y) (fun _ => Iso.refl _)
    (fun _ => Iso.refl _) (fun _ => 𝟙 _) (r_nat Y) (by
      intro n
      change ((carrier Y).map ((λ_ X).hom ⊵ₗ n) ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ =
        (carrier Y).map ((αₗ (𝟙_ C) X n).hom ≫ 𝟙 _) ≫
          (carrier Y).map ((𝟙_ C) ⊴ₗ 𝟙 _) ≫ (carrier Y).map (λₗ[C] (X ⊙ₗ n)).hom
      simp) m
  change (𝟙 _ ≫ (d.iso (X,Y) m).hom ≫ H.map (𝟙 _)) ≫ H.map (𝟙 _) =
    𝟙 _ ≫ (carrier Y).map (𝟙 _ ≫ (d.l X m).hom ≫ H.map (𝟙 _)) ≫ (d.r Y (X ⊙ₗ m)).hom at e
  simp only [H.map_id, Category.comp_id, Category.id_comp] at e
  exact e

theorem left_right (X : C) (Y : D) (m : M) :
    (d.iso (X,Y) m).hom ≫ H.map (μₗIso (carrier Y) X m).inv =
      (μₗIso (carrier Y) X (H.obj m)).inv ≫ X ⊴ₗ (d.r Y m).hom ≫
        (d.l X ((carrier Y).obj m)).hom := by
  let f : (X, 𝟙_ D) ⊗ rPair Y ⟶ (X,Y) := (ρ_ X).hom ×ₘ (λ_ Y).hom
  have e := d.combine (P := (X, 𝟙_ D)) (Q := rPair Y) (S := (X,Y)) f (by
    intro n
    change Epi ((carrier Y).map ((ρ_ X).hom ⊵ₗ n) ≫ 𝟙 _)
    rw [Category.comp_id]
    exact inferInstanceAs (Epi ((carrier Y).map ((actionRight C n).map (ρ_ X).hom))))
    (actionLeft M X) (carrier Y) (pairFunctor (X,Y)) (fun _ => Iso.refl _) (rIso Y)
    (fun _ => Iso.refl _) (fun n => (μₗIso (carrier Y) X n).inv)
    (by intro p q g; exact (Category.comp_id _).trans (Category.id_comp _).symm) (by
      intro n
      change ((carrier Y).map ((ρ_ X).hom ⊵ₗ n) ≫ 𝟙 _) ≫ 𝟙 _ ≫ (μₗIso (carrier Y) X n).inv =
        ((carrier Y).map (αₗ X (𝟙_ C) n).hom ≫ (μₗIso (carrier Y) X _).inv) ≫
          X ⊴ₗ (carrier Y).map (λₗ[C] n).hom ≫ 𝟙 _
      simp) m
  change (𝟙 _ ≫ (d.iso (X,Y) m).hom ≫ H.map (𝟙 _)) ≫ H.map (μₗIso (carrier Y) X m).inv =
    (μₗIso (carrier Y) X (H.obj m)).inv ≫ X ⊴ₗ (d.r Y m).hom ≫
      𝟙 _ ≫ (d.l X ((carrier Y).obj m)).hom ≫ H.map (𝟙 _) at e
  simp only [H.map_id, Category.comp_id, Category.id_comp] at e
  exact e

theorem right_assoc (Y Z : D) (m : M) :
    (d.r (Y ⊗ Z) m).hom = (carrier Y).map (d.r Z m).hom ≫
      (d.r Y ((carrier Z).obj m)).hom := by
  let f : rPair Y ⊗ rPair Z ⟶ rPair (Y ⊗ Z) := (λ_ (𝟙_ C)).hom ×ₘ 𝟙 _
  have e := d.combine (P := rPair Y) (Q := rPair Z) (S := rPair (Y ⊗ Z)) f (by
    intro n
    change Epi ((carrier (Y ⊗ Z)).map ((λ_ (𝟙_ C)).hom ⊵ₗ n) ≫ 𝟙 _)
    erw [Category.comp_id]
    exact inferInstanceAs (Epi ((carrier (Y ⊗ Z)).map ((actionRight C n).map (λ_ (𝟙_ C)).hom))))
    (carrier Y) (carrier Z) (carrier (Y ⊗ Z)) (rIso Y) (rIso Z) (rIso (Y ⊗ Z))
    (fun _ => 𝟙 _) (r_nat Y) (by
      intro n
      let y := carrier Y
      let z := carrier Z
      change (y.map (z.map ((λ_ (𝟙_ C)).hom ⊵ₗ n)) ≫ 𝟙 _) ≫
          y.map (z.map (λₗ[C] n).hom) ≫ 𝟙 _ =
        y.map (z.map (αₗ (𝟙_ C) (𝟙_ C) n).hom ≫
          (μₗIso z (𝟙_ C) ((𝟙_ C) ⊙ₗ n)).inv) ≫
          y.map ((𝟙_ C) ⊴ₗ z.map (λₗ[C] n).hom) ≫ y.map (λₗ[C] (z.obj n)).hom
      simp only [Category.comp_id, leftUnitor_actionHom, z.map_comp,
        ← y.map_comp, ← actionUnitIso_hom_naturality, Category.assoc]
      simp) m
  erw [H.map_id, Category.comp_id, Category.id_comp] at e
  exact e

theorem left_map {X Y : C} (f : X ⟶ Y) (m : M) :
    f ⊵ₗ H.obj m ≫ (d.l Y m).hom = (d.l X m).hom ≫ H.map (f ⊵ₗ m) := by
  have e := d.left (P := (X, 𝟙_ D)) (Q := (Y, 𝟙_ D)) (f ×ₘ 𝟙 _) m
  change (f ⊵ₗ H.obj m ≫ 𝟙 _) ≫ (d.l Y m).hom =
    (d.l X m).hom ≫ H.map (f ⊵ₗ m ≫ 𝟙 _) at e
  erw [Category.comp_id, Category.comp_id] at e
  exact e

theorem right_map {Y Z : D} (f : Y ⟶ Z) (m : M) :
    f.unmop.hom.hom.app (H.obj m) ≫ (d.r Z m).hom =
      (d.r Y m).hom ≫ H.map (f.unmop.hom.hom.app m) := by
  let g : rPair Y ⟶ rPair Z := 𝟙 _ ×ₘ f
  have eq (n : M) : pairMap g n ≫ (rIso Z n).hom =
      (rIso Y n).hom ≫ f.unmop.hom.hom.app n := by
    change ((carrier Y).map (𝟙 (𝟙_ C) ⊵ₗ n) ≫ f.unmop.hom.hom.app ((𝟙_ C) ⊙ₗ n)) ≫
      (carrier Z).map (λₗ[C] n).hom = (carrier Y).map (λₗ[C] n).hom ≫ _
    erw [id_actionHomLeft, (carrier Y).map_id, Category.id_comp]
    exact (f.unmop.hom.hom.naturality _).symm
  unfold r
  apply (cancel_epi (rIso Y (H.obj m)).hom).mp
  erw [← Category.assoc, ← eq, Category.assoc, adapt_comm, ← Category.assoc,
    d.left, Category.assoc, ← H.map_comp, eq, H.map_comp, adapt_comm_assoc]

theorem right_obj (Y : D) {m n : M} (f : m ⟶ n) :
    (carrier Y).map (H.map f) ≫ (d.r Y n).hom = (d.r Y m).hom ≫ H.map ((carrier Y).map f) := by
  unfold r
  apply (cancel_epi (rIso Y (H.obj m)).hom).mp
  erw [← Category.assoc, ← r_nat, Category.assoc, adapt_comm, ← Category.assoc,
    d.right, Category.assoc, ← H.map_comp, r_nat, H.map_comp, adapt_comm_assoc]

variable [LinearModuleCategory C M k]

/-- The action restricted along the first inclusion. -/
def leftFunctor : ModuleFunctor C M M :=
  ModuleFunctor.ofLineator (F := H) d.l d.left_map
    (fun X _ _ f => d.right (X, 𝟙_ D) f) d.left_assoc

/-- The action restricted along the evaluation inclusion. -/
def rightFunctor : ModuleFunctor (DualModuleCategory C M k) M M :=
  ModuleFunctor.ofLineator (F := H) (fun Y => d.r Y) (fun f => d.right_map f)
    (fun Y _ _ f => d.right_obj Y f) (by
      intro Y Z m
      change (d.r (Y ⊗ Z) m).hom ≫ H.map (𝟙 _ ≫ 𝟙 _) =
        (𝟙 _ ≫ 𝟙 _) ≫ (carrier Y).map (d.r Z m).hom ≫ (d.r Y ((carrier Z).obj m)).hom
      erw [Category.id_comp, H.map_id, Category.comp_id, Category.id_comp, Category.id_comp]
      exact d.right_assoc Y Z m)

/-- The two restrictions commute by the two factorizations of a pure pair. -/
def bimodule : B where
  toModuleFunctor := d.leftFunctor
  rightLinear := d.rightFunctor.linear
  interchange X m F := by
    let Y := mop F
    change (μₗIso (carrier Y) X (H.obj m)).hom ≫ (carrier Y).map (d.l X m).hom ≫
        (d.r Y (X ⊙ₗ m)).hom =
      X ⊴ₗ (d.r Y m).hom ≫ (d.l X ((carrier Y).obj m)).hom ≫ H.map (μₗIso (carrier Y) X m).hom
    rw [← d.right_left]
    have h := (μₗIso (carrier Y) X (H.obj m)).hom ≫=
      d.left_right X Y m =≫ H.map (μₗIso (carrier Y) X m).hom
    simpa [← H.map_comp] using h

end JointLineator
end CatLib.DualModuleCategory

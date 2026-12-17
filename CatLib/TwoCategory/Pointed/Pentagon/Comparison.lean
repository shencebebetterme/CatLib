/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:44:14 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Coherence

/-! # The comparison modification of a monoidal change of degrees

The tensorator goes from `F(x) ⊗ F(y)` to `F(x ⊗ y)`. Its components
force the degree map to preserve products. The comparison modification
goes from the path applying the target associator first to the path
applying the image of the source associator last.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon
open CategoryTheory
open scoped Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {G : Type u} {H : Type w} {A : Type v} [Group G] [Group H] [CommGroup A]

open Gray Bicategory.Prod

local notation "V" => Vertex G A
local notation "W" => Vertex H A

omit [Group G] [Group H] in
/-- A pseudofunctor preserving scalar 2-cells and using identity comparison
2-cells is exactly a relabelling. -/
theorem eq_relabel (F : (V) ⥤ᵖ (W))
    (two : ∀ {x y : V} {f g : x ⟶ y} (η : f ⟶ g), (F.map₂ η : A) = η)
    (id : ∀ x, ((F.mapId x).hom : A) = 1)
    (comp : ∀ {x y z : V} (f : x ⟶ y) (g : y ⟶ z), ((F.mapComp f g).hom : A) = 1) :
    F = relabel A (fun a => (F.obj ⟨a⟩).degree) :=
  functor_ext (fun _ => rfl) two id comp

variable (A)

/-- Apply a degree map to each of two inputs, then tensor in its target. -/
def targetProduct (f : G → H) : (V) × (V) ⥤ᵖ (W) :=
  (pair ((fst _ _).toPseudofunctor.comp (relabel A f))
    ((snd _ _).toPseudofunctor.comp (relabel A f))).comp (tensor H A)

/-- A tensorator encodes multiplication on the degree map, and therefore
also forces preservation of the identity in a group. -/
def degreeHom {f : G → H}
    (t : targetProduct A f ⟶ (tensor G A).comp (relabel A f)) : G →* H :=
  MonoidHom.mk' f fun a b => (t.app (⟨a⟩,⟨b⟩)).eq.symm

local macro "unit_scalar" : tactic => `(tactic|
  (apply Eq.trans (b := (1 : _))
   · repeat' first | rfl | exact inv_one | apply mul_unit
   · symm
     repeat' first | rfl | exact inv_one | apply mul_unit))

variable (f : G →* H)

/-- The unit comparison `1 ⟶ F(1)`. -/
def unitMap : (gray H A).unit ⟶ (relabel A f).obj (gray G A).unit :=
  ⟨f.map_one.symm⟩

theorem tensor_eq : targetProduct A f = (tensor G A).comp (relabel A f) :=
  functor_ext (fun x => (f.map_mul x.1.degree x.2.degree).symm)
    (fun _ => rfl) (fun _ => by unit_scalar) (fun _ _ => by unit_scalar)

/-- The canonical pseudonatural tensorator. Every component is an equivalence. -/
def tensorator : targetProduct A f ⟶ (tensor G A).comp (relabel A f) :=
  path (tensor_eq A f) fun x => ⟨(f.map_mul x.1.degree x.2.degree).symm⟩

/-- Components of the tensorator are equivalences, even for noninjective degree maps. -/
def tensoratorEquivalence (x : (V) × (V)) :
    Bicategory.Equivalence ((targetProduct A f).obj x)
      (((tensor G A).comp (relabel A f)).obj x) :=
  arrowEquivalence ((tensorator A f).app x)

/-- The threefold product `(F(x) ⊗ F(y)) ⊗ F(z)`. -/
def triple : ((V) × (V)) × (V) ⥤ᵖ (W) :=
  (pair ((fst _ _).toPseudofunctor.comp (targetProduct A f))
    ((snd _ _).toPseudofunctor.comp (relabel A f))).comp (tensor H A)

theorem triple_eq : triple A f = (tensorRight (tensor G A)).comp (relabel A f) := by
  apply functor_ext
  · intro x
    change f x.1.1.degree * f x.1.2.degree * f x.2.degree =
      f (x.1.1.degree * (x.1.2.degree * x.2.degree))
    rw [map_mul, map_mul, mul_assoc]
  · intro x y a b η
    exact mul_assoc (η.1.1 : A) (η.1.2 : A) (η.2 : A)
  · intro x
    unit_scalar
  · intro x y z a b
    unit_scalar

/-- The first path uses the source associator after combining all inputs. -/
def viaSource : triple A f ⟶ (tensorRight (tensor G A)).comp (relabel A f) :=
  path (triple_eq A f) fun x =>
    (gray H A).map ((tensorator A f).app x.1) (𝟙 ((relabel A f).obj x.2)) ≫
    (tensorator A f).app ((tensor G A).obj x.1,x.2) ≫
    (relabel A f).map ((associator G A).app x)

/-- The second path uses the target associator before combining inputs. -/
def viaTarget : triple A f ⟶ (tensorRight (tensor G A)).comp (relabel A f) :=
  path (triple_eq A f) fun x =>
    (associator H A).app (((relabel A f).obj x.1.1,(relabel A f).obj x.1.2),
      (relabel A f).obj x.2) ≫
    (gray H A).map (𝟙 ((relabel A f).obj x.1.1)) ((tensorator A f).app (x.1.2,x.2)) ≫
    (tensorator A f).app (x.1.1,(tensor G A).obj (x.1.2,x.2))

/-- An associativity comparison of the tensorator is an invertible modification. -/
abbrev Comparison := viaTarget A f ≅ viaSource A f

variable {A}

/-- A three-cochain modifies the two three-input paths. -/
def comparison (j : G → G → G → A) : Comparison A f :=
  modification (fun x : ((V) × (V)) × (V) => j x.1.1.degree x.1.2.degree x.2.degree)
    fun a => Prod.ext (Prod.ext (Vertex.ext a.1.1.eq) (Vertex.ext a.1.2.eq))
      (Vertex.ext a.2.eq)

variable {f}

namespace Comparison

/-- The component over the triple `(a,b,c)`. -/
abbrev atTriple (J : Comparison A f) (a b c : G) :=
  J.hom.as.app ((⟨a⟩,⟨b⟩),⟨c⟩)

/-- The comparison's three-cochain of scalar components. -/
def scalar (J : Comparison A f) (a b c : G) : A := atTriple J a b c

@[simp] theorem scalar_comparison (j : G → G → G → A) :
    scalar (comparison f j) = j := rfl

@[simp] theorem comparison_scalar (J : Comparison A f) :
    comparison f (scalar J) = J := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro x
  rfl

/-- The comparison agrees with strict unit constraints on degenerate triples. -/
structure Unital (J : Comparison A f) : Prop where
  left (a b : G) : atTriple J 1 a b = 𝟙 ((viaTarget A f).app ((⟨1⟩,⟨a⟩),⟨b⟩))
  middle (a b : G) : atTriple J a 1 b = 𝟙 ((viaTarget A f).app ((⟨a⟩,⟨1⟩),⟨b⟩))
  right (a b : G) : atTriple J a b 1 = 𝟙 ((viaTarget A f).app ((⟨a⟩,⟨b⟩),⟨1⟩))

theorem unital_iff (J : Comparison A f) :
    Unital J ↔ IsNormalizedAssociator (scalar J) :=
  ⟨fun n => ⟨n.left,n.middle,n.right⟩,fun n => ⟨n.left,n.middle,n.right⟩⟩

end Comparison
end CatLib.TwoCategory.Pointed.Pentagon

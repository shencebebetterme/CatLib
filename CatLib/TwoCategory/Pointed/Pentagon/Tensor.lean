/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:39:59 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Skeleton

/-! # Strict tensor and the two sides of the pointed pentagon

The two composites from `(((a*b)*c)*d)` to `a*(b*(c*d))` are
pseudonatural transformations. Even though their components are
unique 1-cells, a modification comparing them need not be trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon
open CategoryTheory Bicategory.Prod Gray
open scoped Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

universe u v
variable {G : Type u} {A : Type v} [CommGroup A]

section Paths
variable {B : Type*} [Bicategory B] {F K : B ⥤ᵖ Vertex G A}

/-- Scalar components determine a pseudofunctor once the degree map is fixed. -/
theorem functor_ext
    (obj : ∀ x, (F.obj x).degree = (K.obj x).degree)
    (two : ∀ {x y} {f g : x ⟶ y} (η : f ⟶ g), (F.map₂ η : A) = K.map₂ η)
    (id : ∀ x, ((F.mapId x).hom : A) = (K.mapId x).hom)
    (comp : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z),
      ((F.mapComp f g).hom : A) = (K.mapComp f g).hom) : F = K := by
  obtain ⟨⟨⟨⟨P, f⟩, s⟩, _, _⟩, i, m, _, _, _, _, _⟩ := F
  obtain ⟨⟨⟨⟨Q, g⟩, t⟩, _, _⟩, j, n, _, _, _, _, _⟩ := K
  obtain rfl : P = Q := funext fun x => Vertex.ext (obj x)
  obtain rfl : @f = @g := by
    funext x y a
    exact @Subsingleton.elim (Arrow (P x) (P y)) _ _ _
  obtain rfl : @s = @t := by funext _ _ _ _ η; exact two η
  obtain rfl : i = j := by funext x; exact Iso.ext (id x)
  obtain rfl : @m = @n := by funext _ _ _ f g; exact Iso.ext (comp f g)
  rfl

/-- A path of reassociations has identity naturality squares. Its unique
1-cell at an object is given explicitly to record the composite. -/
def path (e : F = K) (p : ∀ x, F.obj x ⟶ K.obj x) : F ⟶ K where
  app := p
  naturality _ := cell 1
  naturality_naturality η := by
    subst K
    change (F.map₂ η : A) * 1 = 1 * (F.map₂ η : A)
    simp
  naturality_id x := by
    subst K
    change (1 : A) * ((F.mapId x).hom : A) = ((F.mapId x).hom : A) * (1 * 1⁻¹)
    simp
  naturality_comp f g := by
    subst K
    change (1 : A) * ((F.mapComp f g).hom : A) =
      ((F.mapComp f g).hom : A) * (1 * (1 * (1⁻¹ * (1 * 1))))
    simp

/-- On a source with no arrows between distinct objects, scalar values
give an invertible modification between any two reassociation paths. -/
def modification {e : F = K} {p q : ∀ x, F.obj x ⟶ K.obj x}
    (s : B → A) (h : ∀ {x y : B}, (x ⟶ y) → x = y) : path e p ≅ path e q :=
  Pseudofunctor.StrongTrans.isoMk (fun x => cell (s x)) fun {x y} f => by
    change (s y : A) * 1 = 1 * s x
    rw [h f, one_mul, mul_one]

end Paths

variable (G A) [Monoid G]
local notation "V" => Vertex G A
local notation "T" => tensor G A

/-- A scalar assembled entirely from identity 2-cells. -/
theorem mul_unit {a b : A} (ha : a = 1) (hb : b = 1) : a * b = 1 := by rw [ha,hb,mul_one]

local macro "unit_scalar" : tactic => `(tactic|
  (apply Eq.trans (b := (1 : _))
   · repeat' first | rfl | exact inv_one | apply mul_unit
   · symm
     repeat' first | rfl | exact inv_one | apply mul_unit))

/-- Strict associativity and units on the full tensor pseudofunctor. -/
def gray : Gray.MonoidStructure (V) where
  unit := ⟨1⟩
  tensor := T
  cubical := {
    normal := fun _ => ⟨rfl, Iso.ext rfl⟩
    fst := fun _ _ _ => ⟨rfl, Iso.ext rfl⟩
    snd := fun _ _ _ => ⟨rfl, Iso.ext rfl⟩ }
  assoc := functor_ext (fun x => mul_assoc x.1.1.degree x.1.2.degree x.2.degree)
    (fun η => mul_assoc (η.1.1 : A) (η.1.2 : A) (η.2 : A))
    (fun _ => by unit_scalar)
    (fun _ _ => by unit_scalar)
  left := functor_ext (fun x => one_mul x.degree) (fun η => one_mul (η : A))
    (fun _ => by unit_scalar)
    (fun _ _ => by unit_scalar)
  right := functor_ext (fun x => mul_one x.degree) (fun η => mul_one (η : A))
    (fun _ => by unit_scalar)
    (fun _ _ => by unit_scalar)

/-- The associator `((a*b)*c) ⟶ (a*(b*c))` is pseudonatural. -/
def associator : tensorLeft (T) ⟶ tensorRight (T) :=
  path (gray G A).assoc fun x => ⟨mul_assoc x.1.1.degree x.1.2.degree x.2.degree⟩

/-- A quadruple of homogeneous objects. -/
abbrev Quad := (((V) × (V)) × (V)) × (V)

/-- The fully left-parenthesized fourfold product. -/
def fourLeft : Quad G A ⥤ᵖ (V) :=
  (pair ((fst _ _).toPseudofunctor.comp (tensorLeft (T))) (snd _ _).toPseudofunctor).comp (T)

/-- The fully right-parenthesized fourfold product. -/
def fourRight : Quad G A ⥤ᵖ (V) :=
  let p := (fst (((V) × (V)) × (V)) (V)).toPseudofunctor
  let q := p.comp (fst _ _).toPseudofunctor
  (pair (q.comp (fst _ _).toPseudofunctor)
    ((pair (q.comp (snd _ _).toPseudofunctor) ((pair (p.comp (snd _ _).toPseudofunctor)
      (snd _ _).toPseudofunctor).comp (T))).comp (T))).comp (T)

theorem four_eq : fourLeft G A = fourRight G A := by
  apply functor_ext
  · intro x
    exact (mul_assoc (x.1.1.1.degree * x.1.1.2.degree) x.1.2.degree x.2.degree).trans
      (mul_assoc x.1.1.1.degree x.1.1.2.degree (x.1.2.degree * x.2.degree))
  · intro x y f g η
    exact (mul_assoc ((η.1.1.1 : A) * (η.1.1.2 : A)) (η.1.2 : A) (η.2 : A)).trans
      (mul_assoc (η.1.1.1 : A) (η.1.1.2 : A) ((η.1.2 : A) * (η.2 : A)))
  · intro x
    unit_scalar
  · intro x y z f g
    unit_scalar

/-- The path with two associators. -/
def short : fourLeft G A ⟶ fourRight G A :=
  path (four_eq G A) fun x =>
    (associator G A).app (((T).obj x.1.1,x.1.2),x.2) ≫
    (associator G A).app (x.1.1,(T).obj (x.1.2,x.2))

/-- The path with three associators, two of which are tensored with identities. -/
def long : fourLeft G A ⟶ fourRight G A :=
  path (four_eq G A) fun x =>
    (gray G A).map ((associator G A).app x.1) (𝟙 x.2) ≫
    (associator G A).app ((x.1.1.1,(T).obj (x.1.1.2,x.1.2)),x.2) ≫
    (gray G A).map (𝟙 x.1.1.1) ((associator G A).app ((x.1.1.2,x.1.2),x.2))

end CatLib.TwoCategory.Pointed.Pentagon

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:11:05 +08:00
-/
module

public import CatLib.ModularFunctor.BoundaryBlocks
public import CatLib.CategoryTheory.Monoidal.Braid.Free
public import Mathlib.CategoryTheory.SingleObj

/-! # Framed braids on the boundary circles of a marked sphere

Use distinct names for the circles, even if their colors happen to
coincide. Each name carries an integer framing. Morphisms combine
changes of the colors, integral turns and colored braids on bracketed
words. The tensor-unit state space is functorial in all three variables.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor

open CategoryTheory MonoidalCategory FreeBraided StringDiagram
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

universe u
variable {I : Type*} {C : Type*} [Category.{u} C]
  [MonoidalCategory C] [BraidedCategory C] (r : BraidingTwist C)

/-- The framing follows the name of a circle as the braid moves it. -/
abbrev Framing (I : Type*) := SingleObj (I → Multiplicative ℤ)

/-- Linear label changes and integer twists at the individual circles.
Naturality of the twist lets them compose in either order. -/
def turnLabels (I : Type*) : (I → C) × Framing I ⥤ (I → C) where
  obj X := X.1
  map {X Y} f i :=
    f.1 i ≫ ((Aut.of r.θ) ^ ((f.2 : I → Multiplicative ℤ) i).toAdd).asIso.hom.app (Y.1 i)
  map_id X := by
    funext i
    change 𝟙 _ ≫ ((Aut.of r.θ) ^ (0 : ℤ)).asIso.hom.app (X.1 i) = 𝟙 _
    rw [zpow_zero, Category.id_comp]
    rfl
  map_comp {X Y Z} f g := by
    funext i
    let m := ((f.2 : I → Multiplicative ℤ) i).toAdd
    let n := ((g.2 : I → Multiplicative ℤ) i).toAdd
    let t := Aut.of r.θ
    change (f.1 i ≫ g.1 i) ≫ (t ^ (n+m)).asIso.hom.app (Z.1 i) =
      (f.1 i ≫ (t ^ m).asIso.hom.app (Y.1 i)) ≫ g.1 i ≫ (t ^ n).asIso.hom.app (Z.1 i)
    have h := (t ^ m).asIso.hom.naturality (g.1 i)
    change g.1 i ≫ (t ^ m).asIso.hom.app (Z.1 i) =
      (t ^ m).asIso.hom.app (Y.1 i) ≫ g.1 i at h
    rw [zpow_add, Aut.mul_asIso, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
      Category.assoc, ← Category.assoc (g.1 i), h, Category.assoc]

/-- Evaluation on bracketed words before passing to invariant vectors. -/
def framedWord (I : Type*) : ((I → C) × Framing I) × FreeBraided I ⥤ C where
  obj X := X.2.word.obj X.1.1
  map {X Y} f :=
    X.2.word.map ((turnLabels r I).map f.1) ≫ (interpret Y.1.1).map f.2
  map_id X := by
    change X.2.word.map ((turnLabels r I).map (𝟙 X.1)) ≫
        (interpret X.1.1).map (𝟙 X.2) = _
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Boundary.map_id]
    rfl
  map_comp {X Y Z} f g := by
    have h := (interpretMap (C := C) ((turnLabels r I).map g.1)).naturality f.2
    change (interpret Y.1.1).map f.2 ≫ Y.2.word.map ((turnLabels r I).map g.1) =
      X.2.word.map ((turnLabels r I).map g.1) ≫ (interpret Z.1.1).map f.2 at h
    change X.2.word.map ((turnLabels r I).map (f.1 ≫ g.1)) ≫
      (interpret Z.1.1).map (f.2 ≫ g.2) = _
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Boundary.map_comp,
      Category.assoc, Category.assoc, ← Category.assoc ((interpret Y.1.1).map f.2), h,
      Category.assoc]

variable (k : Type u) [Field k] [Preadditive C] [Linear k C]

/-- The invariant-vector functor on marked genus-zero blocks. -/
def framedSphere (I : Type*) : ((I → C) × Framing I) × FreeBraided I ⥤ ModuleCat.{u} k :=
  framedWord r I ⋙ TensorCategory.unitHom k C

variable {a b : Boundary I} (c : I → C)

/-- Associators, crossings, their inverses, and all structural composites
act by the corresponding maps of the ribbon category. The same braid
gives the same map regardless of its expression as a path. -/
theorem framedSphere_path (p : StructuralPath I a b) (x : 𝟙_ C ⟶ a.obj c) :
    (framedSphere r k I).map (𝟙 (c, SingleObj.star (I → Multiplicative ℤ)) ×ₘ ofPath p) x =
      x ≫ (p.iso c).hom := by
  change x ≫ a.map ((turnLabels r I).map (𝟙 (c, SingleObj.star (I → Multiplicative ℤ)))) ≫
    (interpret c).map (ofPath p) = _
  erw [CategoryTheory.Functor.map_id, Boundary.map_id, Category.id_comp, interpret_path]

theorem framedSphere_associator (d : Boundary I)
    (x : 𝟙_ C ⟶ (a.obj c ⊗ b.obj c) ⊗ d.obj c) :
    (framedSphere r k I).map (𝟙 (c, SingleObj.star (I → Multiplicative ℤ)) ×ₘ
      ofPath (.assoc a b d)) x = x ≫ (α_ (a.obj c) (b.obj c) (d.obj c)).hom :=
  framedSphere_path r k c (.assoc a b d) x

theorem framedSphere_braid (x : 𝟙_ C ⟶ a.obj c ⊗ b.obj c) :
    (framedSphere r k I).map (𝟙 (c, SingleObj.star (I → Multiplicative ℤ)) ×ₘ
      ofPath (.swap a b)) x = x ≫ (β_ (a.obj c) (b.obj c)).hom :=
  framedSphere_path r k c (.swap a b) x


variable (I) in
/-- The object of the framing category. -/
abbrev framingBase := SingleObj.star (I → Multiplicative ℤ)

/-- A framing on the circles, without a change of colors. -/
def circleTurns (n : I → ℤ) :
    (c, framingBase I) ⟶ (c, framingBase I) :=
  (𝟙 c, fun i => Multiplicative.ofAdd (n i))

omit [Preadditive C] [Linear k C] in
theorem turnLabels_apply (n : I → ℤ) (i : I) :
    (turnLabels r I).map (circleTurns c n) i =
      ((Aut.of r.θ) ^ n i).asIso.hom.app (c i) := by
  exact Category.id_comp _

omit [Preadditive C] [Linear k C] in
theorem framedWord_turn (n : I → ℤ) (A : FreeBraided I) :
    (framedWord r I).map (circleTurns c n ×ₘ 𝟙 A) =
      A.word.map (c := c) (d := c) (fun i => ((Aut.of r.θ) ^ n i).asIso.hom.app (c i)) := by
  change A.word.map ((turnLabels r I).map (circleTurns c n)) ≫ (interpret c).map (𝟙 A) = _
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact congrArg (fun f : c ⟶ c => A.word.map f) (funext (turnLabels_apply r c n))

omit [Preadditive C] [Linear k C] in
private theorem untwisted_letters (n : I → ℤ) (a : Boundary I)
    (h : ∀ j ∈ a.word, n j = 0) :
    a.map (c := c) (d := c) (fun i => ((Aut.of r.θ) ^ n i).asIso.hom.app (c i)) =
      𝟙 (a.obj c) := by
  induction a with
  | empty => rfl
  | wire i =>
    rw [Boundary.map, h i (by simp [Boundary.word]), zpow_zero]
    rfl
  | pair a b ha hb =>
    rw [Boundary.map, ha (fun j hj => h j (List.mem_append.mpr (.inl hj))),
      hb (fun j hj => h j (List.mem_append.mpr (.inr hj))), tensorHom_id, id_whiskerRight]
    rfl

/-- One positive turn on the left boundary, leaving the remaining
boundaries fixed. -/
theorem framedSphere_turn (i : I) (a : Boundary I) (n : I → ℤ) (hi : n i = 1)
    (ha : ∀ j ∈ a.word, n j = 0) (x : 𝟙_ C ⟶ c i ⊗ a.obj c) :
    (framedSphere r k I).map (circleTurns c n ×ₘ 𝟙 (generator i ⊗ (⟨a⟩ : FreeBraided I))) x =
      x ≫ r.θ.hom.app (c i) ▷ a.obj c := by
  change x ≫ (framedWord r I).map (circleTurns c n ×ₘ 𝟙 (generator i ⊗ (⟨a⟩ : FreeBraided I))) = _
  rw [framedWord_turn]
  change x ≫ (((Aut.of r.θ) ^ n i).asIso.hom.app (c i) ⊗ₘ
    a.map (c := c) (d := c) (fun j => ((Aut.of r.θ) ^ n j).asIso.hom.app (c j))) = _
  rw [untwisted_letters r c n a ha, tensorHom_id, hi, zpow_one]

variable {c} {A B D E : FreeBraided I}

omit [Preadditive C] [Linear k C] in
/-- Juxtaposition on both the framing and braid variables. -/
theorem framedWord_tensor {d : I → C} (t : (c, framingBase I) ⟶ (d, framingBase I))
    (f : A ⟶ B) (g : D ⟶ E) :
    (framedWord r I).map (t ×ₘ (f ⊗ₘ g)) =
      (framedWord r I).map (t ×ₘ f) ⊗ₘ (framedWord r I).map (t ×ₘ g) := by
  let h := (turnLabels r I).map t
  change (A.word.map h ⊗ₘ D.word.map h) ≫ value d (f ⊗ₘ g) =
    (A.word.map h ≫ value d f) ⊗ₘ (D.word.map h ≫ value d g)
  erw [value_tensor, tensorHom_comp_tensorHom]

/-- The full twist braid on a bracketed configuration. A turn of each
individual circle is included separately by the framing variable. -/
def outerTwist : (a : Boundary I) → ((⟨a⟩ : FreeBraided I) ⟶ ⟨a⟩)
  | .empty => 𝟙 _
  | .wire _ => 𝟙 _
  | .pair a b => (outerTwist a ⊗ₘ outerTwist b) ≫
      (doubleBraiding (⟨a⟩ : FreeBraided I) ⟨b⟩).hom

variable (c)
omit [Preadditive C] [Linear k C] in
theorem framedWord_outerTwist (a : Boundary I) :
    (framedWord r I).map (circleTurns c (fun _ => 1) ×ₘ outerTwist a) =
      r.θ.hom.app (a.obj c) := by
  induction a with
  | empty =>
    rw [outerTwist, framedWord_turn]
    exact (FusionCenter.twist_tensorUnit r).symm
  | wire i =>
    rw [outerTwist, framedWord_turn]
    change ((Aut.of r.θ) ^ (1 : ℤ)).asIso.hom.app (c i) = _
    rw [zpow_one]; rfl
  | pair a b ha hb =>
    let A : FreeBraided I := ⟨a⟩
    let B : FreeBraided I := ⟨b⟩
    let f := circleTurns c (fun _ => 1)
    let p := outerTwist a ⊗ₘ outerTwist b
    let d := doubleBraiding A B
    have e : (f ×ₘ outerTwist (a.pair b)) =
        (f ×ₘ p) ≫ (𝟙 (c, framingBase I) ×ₘ d.hom) := by
      apply Prod.ext
      · exact (Category.comp_id _).symm
      · rfl
    rw [e, CategoryTheory.Functor.map_comp]
    dsimp only [f, p]
    erw [framedWord_tensor, ha, hb]
    have hd : (framedWord r I).map (𝟙 (c, framingBase I) ×ₘ d.hom) =
        (doubleBraiding (a.obj c) (b.obj c)).hom := by
      change (a.pair b).map ((turnLabels r I).map (𝟙 (c, framingBase I))) ≫
        (interpret c).map (ofPath ((StructuralPath.swap a b).trans (.swap b a))) = _
      erw [CategoryTheory.Functor.map_id, Boundary.map_id, Category.id_comp, interpret_path]
      rfl
    erw [hd, r.tensor]
    simp only [doubleBraiding, Iso.trans_hom]
    erw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc,
      BraidedCategory.braiding_naturality]
    exact (Category.assoc (β_ (a.obj c) (b.obj c)).hom (β_ (b.obj c) (a.obj c)).hom _).symm

/-- A simultaneous positive turn of all circles and full twist of all
strands acts trivially after capping the outer boundary. -/
theorem framedSphere_outerTwist (a : Boundary I) (x : 𝟙_ C ⟶ a.obj c) :
    (framedSphere r k I).map (circleTurns c (fun _ => 1) ×ₘ outerTwist a) x = x := by
  change x ≫ (framedWord r I).map (circleTurns c (fun _ => 1) ×ₘ outerTwist a) = _
  erw [framedWord_outerTwist]
  have h := r.θ.hom.naturality x
  erw [FusionCenter.twist_tensorUnit r, Category.id_comp] at h
  exact h

section Sewing
variable {D' : Type*} [Category.{u} D'] [FusionCategory k D'] [BraidedCategory D']
  [Fintype (SimpleClass D')] [IsAlgClosed k] (s : BraidingTwist D') {l m : I → D'}

/-- On a separating cut, a pair of framed braids and changes of colors
can be applied before or after contracting the seam. -/
theorem framedSphere_sew (t : (l, framingBase I) ⟶ (m, framingBase I))
    (f : A ⟶ B) (g : D ⟶ E) (i : SimpleClass D')
    (x : 𝟙_ D' ⟶ A.word.obj l ⊗ (i.repᘁ : D')) (y : 𝟙_ D' ⟶ i.rep ⊗ D.word.obj l) :
    (framedSphere s k I).map (t ×ₘ (f ⊗ₘ g))
        (sewSeparating k (A.word.obj l) (D.word.obj l) (DirectSum.lof k _ _ i (x ⊗ₜ[k] y))) =
      sewSeparating k (B.word.obj m) (E.word.obj m) (DirectSum.lof k _ _ i
        ((x ≫ (framedWord s I).map (t ×ₘ f) ▷ (i.repᘁ : D')) ⊗ₜ[k]
          (y ≫ i.rep ◁ (framedWord s I).map (t ×ₘ g)))) := by
  change sewSeparating k (A.word.obj l) (D.word.obj l) (DirectSum.lof k _ _ i (x ⊗ₜ[k] y)) ≫
      (framedWord s I).map (t ×ₘ (f ⊗ₘ g)) = _
  erw [framedWord_tensor]
  exact (sewSeparating_natural k i x y ((framedWord s I).map (t ×ₘ f))
    ((framedWord s I).map (t ×ₘ g))).symm

end Sewing

/-- Sphere normalization in the original list model. -/
theorem framedSphere_flat (U : C) (xs : List I) :
    ((framedSphere r k I).obj ((c, framingBase I), ⟨Boundary.flat xs⟩) : Type u) =
      surfaceBlock U 0 (xs.map c) := by
  have e : (Boundary.flat xs).obj c = (xs.map c).foldr (· ⊗ ·) (𝟙_ C) := by
    induction xs with
    | nil => rfl
    | cons i xs ih => exact congrArg (c i ⊗ ·) ih
  exact congrArg (fun Y : C => 𝟙_ C ⟶ Y) e

section Ordered
open InternalHochschild.Words
attribute [local instance] tupleCategory

local notation "W" => DavydovYetter.Multilinear.Word

/-- Read the colors in order, including on morphisms. -/
def namedTuple (C : Type*) [Category* C] :
    (xs : List I) → (I → C) ⥤ W C xs.length
  | [] => (Functor.const _).obj PUnit.unit
  | i :: xs => (CategoryTheory.Pi.eval (fun _ : I => C) i).prod' (namedTuple C xs)

/-- A fixed bracketed arrangement without rotations or crossings. -/
def fixedMarking (C : Type*) [Category* C] (a : Boundary I) :
    (I → C) ⥤ ((I → C) × Framing I) × FreeBraided I :=
  CategoryTheory.Prod.sectL (I → C) (framingBase I) ⋙
    CategoryTheory.Prod.sectL _ (⟨a⟩ : FreeBraided I)

def orderedComparison : (xs : List I) → (Boundary.flat xs).obj c ≅
    (tensorFunctor C xs.length).obj ((namedTuple C xs).obj c)
  | [] => Iso.refl _
  | i :: xs => whiskerLeftIso (c i) (orderedComparison xs)

variable {c}
omit [BraidedCategory C] [Preadditive C] [Linear k C] in
theorem orderedComparison_natural {d : I → C} (t : c ⟶ d) (xs : List I) :
    (Boundary.flat xs).map t ≫ (orderedComparison d xs).hom =
      (orderedComparison c xs).hom ≫
        (tensorFunctor C xs.length).map ((namedTuple C xs).map t) := by
  induction xs with
  | nil =>
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl
  | cons i xs ih =>
    change (t i ⊗ₘ (Boundary.flat xs).map t) ≫ d i ◁ (orderedComparison d xs).hom =
      c i ◁ (orderedComparison c xs).hom ≫
        (t i ⊗ₘ (tensorFunctor C xs.length).map ((namedTuple C xs).map t))
    erw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, ih]

omit [Preadditive C] [Linear k C] in
theorem fixedMarking_map {d : I → C} (a : Boundary I) (t : c ⟶ d) :
    (framedWord r I).map ((fixedMarking C a).map t) = a.map t := by
  let f : (c, framingBase I) ⟶ (d, framingBase I) := t ×ₘ 𝟙 _
  have h : (turnLabels r I).map f = t := by
    funext i
    change t i ≫ (Aut.of r.θ ^ (0 : ℤ)).asIso.hom.app (d i) = _
    rw [zpow_zero]
    exact Category.comp_id _
  change a.map ((turnLabels r I).map f) ≫ (interpret d).map (𝟙 (⟨a⟩ : FreeBraided I)) = _
  erw [h, CategoryTheory.Functor.map_id, Category.comp_id]

variable {D' : Type*} [Category.{u} D'] [FusionCategory k D'] [BraidedCategory D']
  [Fintype (SimpleClass D')] (s : BraidingTwist D')

/-- At a fixed marking the framed braid functor agrees naturally with
the genus-zero boundary functor, including all changes of the colors. -/
def sphereNormalization (xs : List I) :
    fixedMarking D' (Boundary.flat xs) ⋙ framedSphere s k I ≅
      namedTuple D' xs ⋙ boundaryBlock k D' 0 xs.length :=
  let e : fixedMarking D' (Boundary.flat xs) ⋙ framedWord s I ≅
      namedTuple D' xs ⋙ tensorFunctor D' xs.length :=
    NatIso.ofComponents (fun l => orderedComparison l xs) (by
      intro l m t
      rw [CategoryTheory.Functor.comp_map, fixedMarking_map]
      exact orderedComparison_natural t xs)
  Functor.isoWhiskerRight e (TensorCategory.unitHom k D')

end Ordered
end CatLib.ModularFunctor

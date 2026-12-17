/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:03:42 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Transport

/-! # Composing changes of triangular labels

Bundle an invertible 2-cell with its boundaries to rewrite whole
diagrams by strict associativity, including the comparison maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w v u t

variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}



/-- A path and its replacement in the same hom category. -/
structure Strand (X Y : B) where
  src : X ⟶ Y
  dst : X ⟶ Y
  iso : src ≅ dst

namespace Strand
variable {X Y Z W : B}

omit [Strict B] in
theorem ext {a b : Strand X Y} (p : a.src = b.src) (q : a.dst = b.dst)
    (e : a.iso.hom ≫ eqToHom q = eqToHom p ≫ b.iso.hom) : a = b := by
  cases a; cases b
  dsimp only at p q
  subst_vars
  congr 1
  apply Iso.ext
  simpa using e

omit [Strict B] in
theorem square {a b : Strand X Y} (e : a = b) (p : a.src = b.src) (q : a.dst = b.dst) :
    eqToHom p ≫ b.iso.hom = a.iso.hom ≫ eqToHom q := by
  subst b
  simp

def of {f : X ⟶ Y} (r : Replacement f) : Strand X Y := ⟨f,r.target,r.iso⟩

def unit (f : X ⟶ Y) : Strand X Y := ⟨f,f,Iso.refl _⟩

def seq (a : Strand X Y) (b : Strand Y Z) : Strand X Z :=
  ⟨a.src ≫ b.src,a.dst ≫ b.dst,whiskerRightIso a.iso b.src ≪≫ whiskerLeftIso a.dst b.iso⟩

scoped infixr:81 " ⋆ₛ " => Strand.seq

theorem assoc (a : Strand X Y) (b : Strand Y Z) (c : Strand Z W) :
    (a ⋆ₛ b) ⋆ₛ c = a ⋆ₛ b ⋆ₛ c := by
  apply ext (Category.assoc ..) (Category.assoc ..)
  rw [show eqToHom (Category.assoc a.src b.src c.src) = (α_ a.src b.src c.src).hom by
    rw [Strict.associator_eqToIso]; rfl,
    show eqToHom (Category.assoc a.dst b.dst c.dst) = (α_ a.dst b.dst c.dst).hom by
      rw [Strict.associator_eqToIso]; rfl]
  change (((a.iso.hom ▷ b.src ≫ a.dst ◁ b.iso.hom) ▷ c.src ≫
    (a.dst ≫ b.dst) ◁ c.iso.hom) ≫ (α_ _ _ _).hom) =
    (α_ _ _ _).hom ≫ a.iso.hom ▷ (b.src ≫ c.src) ≫
      a.dst ◁ (b.iso.hom ▷ c.src ≫ b.dst ◁ c.iso.hom)
  simp only [comp_whiskerRight,whiskerLeft_comp,Category.assoc,
    associator_naturality_right,associator_naturality_middle_assoc,associator_naturality_left_assoc]

theorem left_id (a : Strand X Y) : unit (𝟙 X) ⋆ₛ a = a := by
  apply ext (Category.id_comp _) (Category.id_comp _)
  simp [seq,unit,Strict.leftUnitor_eqToIso]

theorem right_id (a : Strand X Y) : a ⋆ₛ unit (𝟙 Y) = a := by
  apply ext (Category.comp_id _) (Category.comp_id _)
  simp [seq,unit,Strict.rightUnitor_eqToIso]

def applyF {C : Type*} [Bicategory C] {X Y : C} (F : C ⥤ᵖ B) (a : Strand X Y) : Strand (F.obj X) (F.obj Y) :=
  ⟨F.map a.src,F.map a.dst,(F.mapFunctor X Y).mapIso a.iso⟩

omit [Strict B] in
theorem functorial {C : Type*} [Bicategory C] {X Y Z : C} (F : C ⥤ᵖ B) (a : Strand X Y) (b : Strand Y Z) :
    (applyF F (a ⋆ₛ b)).iso.hom ≫ (F.mapComp a.dst b.dst).hom =
      (F.mapComp a.src b.src).hom ≫ (applyF F a ⋆ₛ applyF F b).iso.hom := by
  change F.map₂ (a.iso.hom ▷ b.src ≫ a.dst ◁ b.iso.hom) ≫ _ =
    _ ≫ F.map₂ a.iso.hom ▷ F.map b.src ≫ F.map a.dst ◁ F.map₂ b.iso.hom
  rw [F.map₂_comp,F.map₂_whisker_right,F.map₂_whisker_left]
  simp

omit [Strict B] in
theorem strict (F : StrictPseudofunctor B B) (a : Strand X Y) (b : Strand Y Z) :
    applyF F.toPseudofunctor (a ⋆ₛ b) =
      applyF F.toPseudofunctor a ⋆ₛ applyF F.toPseudofunctor b := by
  apply ext (F.map_comp ..) (F.map_comp ..)
  have w := functorial F.toPseudofunctor a b
  rw [F.mapComp_eq_eqToIso,F.mapComp_eq_eqToIso] at w
  exact w

theorem transport {C : Type*} [Bicategory C] {F H : C ⥤ᵖ B} (p : F = H)
    {U V : C} (a : Strand U V) :
    applyF F a ⋆ₛ unit (eqToHom (congrArg (fun L : C ⥤ᵖ B => L.obj V) p)) =
    unit (eqToHom (congrArg (fun L : C ⥤ᵖ B => L.obj U) p)) ⋆ₛ applyF H a := by
  subst H
  rw [eqToHom_refl,eqToHom_refl,left_id,right_id]

open scoped CategoryTheory.Prod

def pair {D : Type*} [Bicategory D] {Z W : D} (a : Strand X Y) (b : Strand Z W) : Strand (X,Z) (Y,W) :=
  ⟨(a.src,b.src),(a.dst,b.dst),{ hom := a.iso.hom ×ₘ b.iso.hom, inv := a.iso.inv ×ₘ b.iso.inv }⟩

variable (G)
def tensor (a : Strand X Y) (b : Strand Z W) : Strand (G.obj X Z) (G.obj Y W) :=
  applyF G.tensor (pair a b)

def left (X : B) (b : Strand Z W) := tensor G (unit (𝟙 X)) b
def right (a : Strand X Y) (Z : B) := tensor G a (unit (𝟙 Z))

theorem left_seq (X : B) (b : Strand Y Z) (c : Strand Z W) :
    left G X (b ⋆ₛ c) = left G X b ⋆ₛ left G X c := strict (G.tensoringLeft X) b c

theorem right_seq (a : Strand X Y) (b : Strand Y Z) (W : B) :
    right G (a ⋆ₛ b) W = right G a W ⋆ₛ right G b W := strict (G.tensoringRight W) a b

theorem tensor_assoc {P Q : B} (a : Strand X Y) (b : Strand Z W) (c : Strand P Q) :
    tensor G (tensor G a b) c ⋆ₛ unit (G.α Y W Q) =
      unit (G.α X Z P) ⋆ₛ tensor G a (tensor G b c) :=
  transport G.assoc (U := ((X,Z),P)) (V := ((Y,W),Q)) (pair (pair a b) c)

theorem tensor_id (X Y : B) :
    tensor G (unit (𝟙 X)) (unit (𝟙 Y)) = unit (𝟙 (G.obj X Y)) := by
  apply ext (G.map_id_id X Y) (G.map_id_id X Y)
  change G.tensor.map₂ (𝟙 (𝟙 (X,Y))) ≫ _ = _ ≫ 𝟙 _
  rw [G.tensor.map₂_id,Category.id_comp,Category.comp_id]

theorem rr (a : Strand X Y) (Z W : B) :
    right G (right G a Z) W ⋆ₛ unit (G.α Y Z W) =
      unit (G.α X Z W) ⋆ₛ right G a (G.obj Z W) := by
  simpa only [right,tensor_id] using tensor_assoc G a (unit (𝟙 Z)) (unit (𝟙 W))

theorem rl (X : B) (b : Strand Y Z) (W : B) :
    right G (left G X b) W ⋆ₛ unit (G.α X Z W) =
      unit (G.α X Y W) ⋆ₛ left G X (right G b W) :=
  tensor_assoc G (unit (𝟙 X)) b (unit (𝟙 W))

theorem ll (X Y : B) (c : Strand Z W) :
    left G (G.obj X Y) c ⋆ₛ unit (G.α X Y W) =
      unit (G.α X Y Z) ⋆ₛ left G X (left G Y c) := by
  simpa only [left,tensor_id] using tensor_assoc G (unit (𝟙 X)) (unit (𝟙 Y)) c

omit [Strict B] in
theorem seq_unit (f : X ⟶ Y) (g : Y ⟶ Z) :
    unit f ⋆ₛ unit g = unit (f ≫ g) := by
  apply ext <;> try rfl
  simp [seq,unit]

theorem left_unit (X : B) (f : Y ⟶ Z) :
    left G X (unit f) = unit (G.L X f) := by
  apply ext <;> try rfl
  change G.tensor.map₂ (a := (X,Y)) (b := (X,Z)) (𝟙 (𝟙 X,f)) ≫ _ = _ ≫ 𝟙 _
  rw [G.tensor.map₂_id,Category.id_comp,Category.comp_id]

theorem right_unit (f : Y ⟶ Z) (X : B) :
    right G (unit f) X = unit (G.R f X) := by
  apply ext <;> try rfl
  change G.tensor.map₂ (a := (Y,X)) (b := (Z,X)) (𝟙 (f,𝟙 X)) ≫ _ = _ ≫ 𝟙 _
  rw [G.tensor.map₂_id,Category.id_comp,Category.comp_id]

def before (f : X ⟶ Y) (a : Strand Y Z) : Strand X Z :=
  ⟨f ≫ a.src,f ≫ a.dst,whiskerLeftIso f a.iso⟩

omit [Strict B] in
theorem before_eq (f : X ⟶ Y) (a : Strand Y Z) :
    before f a = unit f ⋆ₛ a := by
  apply ext <;> try rfl
  simp [before,seq,unit]

/-- A square between two changes of composite paths. -/
def Comm (a b : Strand X Y) (i : a.src ≅ b.src) (j : a.dst ≅ b.dst) : Prop :=
  i.hom ≫ b.iso.hom = a.iso.hom ≫ j.hom

namespace Comm
variable {a b c : Strand X Y} {i : a.src ≅ b.src} {j : a.dst ≅ b.dst}

omit [Strict B] in
theorem trans {l : b.src ≅ c.src} {m : b.dst ≅ c.dst}
    (u : Comm a b i j) (v : Comm b c l m) : Comm a c (i ≪≫ l) (j ≪≫ m) := by
  unfold Comm at *
  simp only [Iso.trans_hom,Category.assoc,v,← Category.assoc i.hom,u]

omit [Strict B] in
theorem inv (u : Comm a b i j) : Comm b a i.symm j.symm := by
  unfold Comm at *
  apply (cancel_epi i.hom).mp
  simp only [Iso.symm_hom,← Category.assoc i.hom,u]
  simp

omit [Strict B] in
theorem of_eq (w : a = b) (p : a.src = b.src) (q : a.dst = b.dst) :
    Comm a b (eqToIso p) (eqToIso q) := square w p q

omit [Strict B] in
theorem pre (u : Comm a b i j) (f : Z ⟶ X) :
    Comm (before f a) (before f b) (whiskerLeftIso f i) (whiskerLeftIso f j) := by
  unfold Comm at *
  change f ◁ i.hom ≫ f ◁ b.iso.hom = f ◁ a.iso.hom ≫ f ◁ j.hom
  rw [← whiskerLeft_comp,u,whiskerLeft_comp]

omit [Strict B] in
theorem post (u : Comm a b i j) (f : Strand Y Z) :
    Comm (a ⋆ₛ f) (b ⋆ₛ f) (whiskerRightIso i f.src) (whiskerRightIso j f.dst) := by
  unfold Comm at *
  change i.hom ▷ f.src ≫ b.iso.hom ▷ f.src ≫ b.dst ◁ f.iso.hom =
    (a.iso.hom ▷ f.src ≫ a.dst ◁ f.iso.hom) ≫ j.hom ▷ f.dst
  rw [← comp_whiskerRight_assoc,u,comp_whiskerRight,Category.assoc,Category.assoc,
    whisker_exchange]

end Comm

omit [Strict B] in
theorem pair_seq {P Q : B} (a : Strand X Y) (b : Strand Y Z) (c : Strand W P)
    (d : Strand P Q) : a.pair c ⋆ₛ b.pair d = (a ⋆ₛ b).pair (c ⋆ₛ d) := by
  apply ext <;> try rfl
  rw [eqToHom_refl,eqToHom_refl,Category.comp_id,Category.id_comp]
  rfl

omit [Strict B] in
theorem mapped {C : Type*} [Bicategory C] {P Q : C} (F : C ⥤ᵖ B)
    {a b : Strand P Q} (w : a = b)
    (p : a.src = b.src) (q : a.dst = b.dst) :
    Comm (applyF F a) (applyF F b)
      (eqToIso (congrArg F.map p)) (eqToIso (congrArg F.map q)) :=
  Comm.of_eq (congrArg (applyF F) w) _ _

omit [Strict B] in
theorem compComm {C : Type*} [Bicategory C] {P Q R : C} (F : C ⥤ᵖ B)
    (a : Strand P Q) (b : Strand Q R) :
    Comm (applyF F (a ⋆ₛ b)) (applyF F a ⋆ₛ applyF F b)
      (F.mapComp a.src b.src) (F.mapComp a.dst b.dst) :=
  (functorial F a b).symm

theorem exchange (G : MonoidStructure B) (a : Strand X Y) (b : Strand Z W) :
    Comm (right G a Z ⋆ₛ left G Y b) (left G X b ⋆ₛ right G a W)
      (G.interchanger a.src b.src) (G.interchanger a.dst b.dst) := by
  have hu : a.pair (unit (𝟙 Z)) ⋆ₛ (unit (𝟙 Y)).pair b =
      (unit (𝟙 X)).pair b ⋆ₛ a.pair (unit (𝟙 W)) := by
    rw [pair_seq,pair_seq,right_id,left_id,left_id,right_id]
  exact (compComm G.tensor (a.pair (unit (𝟙 Z))) ((unit (𝟙 Y)).pair b)).inv.trans
    ((mapped G.tensor hu (congrArg Strand.src hu) (congrArg Strand.dst hu)).trans
      (compComm G.tensor ((unit (𝟙 X)).pair b) (a.pair (unit (𝟙 W)))))

end Strand

end CatLib.TwoCategory.StateSum.TenJ

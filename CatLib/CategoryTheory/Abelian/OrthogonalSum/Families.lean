/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:30:22 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Operations
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import CatLib.CategoryTheory.Linear.OrthogonalFunctor

/-! # Finite support families in an abelian category -/
@[expose] public section
noncomputable section
namespace CatLib.OrthogonalSum
open CategoryTheory Category Limits
open scoped Classical ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {I D : Type*} [Category* D] [Abelian D]

abbrev ev (D : Type*) [Category* D] (i : I) := (evaluation (Discrete I) D).obj ⟨i⟩

def bounded (I D : Type*) [Category* D] [Abelian D] : Topologizing (Discrete I ⥤ D) where
  obj X := ∃ s : Finset I, ∀ i ∉ s, IsZero (X.obj ⟨i⟩)
  zero := ⟨∅,fun i _ => (ev D i).map_isZero (isZero_zero _)⟩
  sub {X Y} f _ h := by
    obtain ⟨s,e⟩ := h
    refine ⟨s,fun i a => (IsZero.iff_id_eq_zero _).mpr ?_⟩
    apply (cancel_mono ((ev D i).map f)).mp
    exact (e i a).eq_of_tgt _ _
  quot {X Y} f _ h := by
    obtain ⟨s,e⟩ := h
    refine ⟨s,fun i a => (IsZero.iff_id_eq_zero _).mpr ?_⟩
    apply (cancel_epi ((ev D i).map f)).mp
    exact (e i a).eq_of_src _ _
  sum {X Y} h k := by
    obtain ⟨s,e⟩ := h
    obtain ⟨t,r⟩ := k
    refine ⟨s ∪ t,fun i a => (IsZero.iff_id_eq_zero _).mpr ?_⟩
    obtain ⟨b,c⟩ := not_or.mp (mt Finset.mem_union.mpr a)
    change 𝟙 ((ev D i).obj (X ⊞ Y)) = 0
    rw [← (ev D i).map_id,← biprod.total,Functor.map_add,Functor.map_comp,Functor.map_comp,
      (e i b).eq_of_tgt ((ev D i).map biprod.fst) 0,
      (r i c).eq_of_tgt ((ev D i).map biprod.snd) 0,zero_comp,zero_comp,add_zero]

abbrev Families (I D : Type*) [Category* D] [Abelian D] := (bounded I D).obj.FullSubcategory

def cut (D : Type*) [Category* D] [Abelian D] (i j : I) : D ⥤ D :=
  if j = i then 𝟭 D else 0

def single (D : Type*) [Category* D] [Abelian D] (i : I) : D ⥤ Families I D where
  obj X := ⟨Discrete.functor (fun j => (cut D i j).obj X), {i}, fun j a => by
    change IsZero ((cut D i j).obj X)
    rw [cut,ite_eq_right (mt Finset.mem_singleton.mpr a)]
    exact ((evaluation D D).obj X).map_isZero (isZero_zero _)⟩
  map f := ObjectProperty.homMk (Discrete.natTrans fun j => (cut D i j.as).map f)
  map_id X := by ext j; exact (cut D i j.as).map_id _
  map_comp f g := by ext j; exact (cut D i j.as).map_comp f g

instance (i : I) : (single D i).Additive where
  map_add {X Y} f g := by
    ext j
    change (cut D i j.as).map (f+g) = (cut D i j.as).map f + (cut D i j.as).map g
    have : (cut D i j.as).Additive := by
      unfold cut
      split <;> infer_instance
    exact (cut D i j.as).map_add

theorem off (i j : I) (X : D) (h : j ≠ i) :
    IsZero (((single D i).obj X).obj.obj ⟨j⟩) := by
  change IsZero ((cut D i j).obj X)
  rw [cut,ite_eq_right h]
  exact ((evaluation D D).obj X).map_isZero (isZero_zero _)

abbrev val (D : Type*) [Category* D] [Abelian D] (i : I) : Families I D ⥤ D :=
  (bounded I D).obj.ι ⋙ ev D i

def diagonal (D : Type*) [Category* D] [Abelian D] (i : I) :
    single D i ⋙ val D i ≅ 𝟭 D :=
  eqToIso (show cut D i i = 𝟭 D by rw [cut,ite_eq_left rfl])

instance (i : I) : (single D i).Faithful :=
  Functor.Faithful.of_comp_iso (diagonal D i)

theorem ext_single (i : I) {X : D} {Y : Families I D} (a b : (single D i).obj X ⟶ Y)
    (e : (val D i).map a = (val D i).map b) : a = b := by
  ext ⟨j⟩
  by_cases h : j = i
  · subst j; exact e
  · exact (off i j X h).eq_of_src _ _

instance (i : I) : (single D i).Full where
  map_surjective {X Y} f := by
    let F := single D i ⋙ val D i
    have : F.Full := Functor.Full.of_iso (diagonal D i).symm
    exact ⟨F.preimage ((val D i).map f),ext_single i _ _ (F.map_preimage _)⟩

def place (I D : Type*) [Category* D] [Abelian D] :
    OrthogonalSum (fun _ : I => D) ⥤ Families I D := fold (fun i => single D i)

instance : (place I D).Additive := inferInstanceAs (fold (fun i : I => single D i)).Additive
instance : (place I D).Faithful := inferInstanceAs (fold (fun i : I => single D i)).Faithful
instance : (place I D).Full :=
  fold_full (fun i => single D i) fun {i j} _X Y f h =>
    ext_single i f 0 ((off j i Y h).eq_of_tgt _ _)

end CatLib.OrthogonalSum

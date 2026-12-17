/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:14:04 +08:00
-/
module

public import CatLib.Models.GradedVec.LineTensorFiber
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Pushforward of a grading

The degree-h piece is the coproduct of the homogeneous pieces indexed by
the fibre of f at h. The injections and their universal property are
Mathlib's graded-object maps. Finite support is preserved under every
map of index sets.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.Pushforward
open CategoryTheory Limits
open scoped DirectSum Classical
universe u
variable {k G H : Type u} [Field k] (f : G → H)
local notation "D" I => Discrete I ⥤ ModuleCat k

abbrev pieces (X : D G) : GradedObject G (ModuleCat k) := fun g => X.obj ⟨g⟩

/-- Push a diagram forward along a map of grading sets. -/
def diagram : (D G) ⥤ (D H) where
  obj X := Discrete.functor ((pieces X).mapObj f)
  map {X Y} t := Discrete.natTrans fun ⟨h⟩ => GradedObject.mapMap (X := pieces X) (Y := pieces Y)
    (fun a => t.app ⟨a⟩) f h
  map_id X := NatTrans.ext (funext fun ⟨h⟩ => congrFun (GradedObject.mapMap_id (pieces X) f) h)
  map_comp {X Y Z} t s := NatTrans.ext (funext fun ⟨h⟩ => congrFun (GradedObject.mapMap_comp
    (X := pieces X) (Y := pieces Y) (Z := pieces Z) (fun a => t.app ⟨a⟩) (fun a => s.app ⟨a⟩) f) h)

abbrev inj (X : D G) {a : G} {h : H} (p : f a = h) :
    X.obj ⟨a⟩ ⟶ ((diagram f).obj X).obj ⟨h⟩ :=
  (pieces X).ιMapObj f a h p

abbrev desc (X : D G) {h : H} {T : ModuleCat k}
    (g : ∀ a, f a = h → (X.obj ⟨a⟩ ⟶ T)) : ((diagram f).obj X).obj ⟨h⟩ ⟶ T :=
  (pieces X).descMapObj f g

@[simp] theorem desc_inj (X : D G) {a : G} {h : H} {T : ModuleCat k}
    (g : ∀ a, f a = h → (X.obj ⟨a⟩ ⟶ T)) (p : f a = h) (x : X.obj ⟨a⟩) :
    desc f X g (inj f X p x) = g a p x := congr($(GradedObject.ι_descMapObj (pieces X) f g a p) x)

@[simp] theorem map_inj {X Y : D G} (g : X ⟶ Y) {a : G} {h : H} (p : f a=h) (x : X.obj ⟨a⟩) :
    ((diagram f).map g).app ⟨h⟩ (inj f X p x) = inj f Y p (g.app ⟨a⟩ x) :=
  congr($(GradedObject.ι_mapMap (X := pieces X) (Y := pieces Y) (fun i => g.app ⟨i⟩) f a h p) x)

/-- Vectors in the pushforward are generated additively by the homogeneous injections. -/
theorem induction (X : D G) (h : H) (P : ((diagram f).obj X).obj ⟨h⟩ → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (single : ∀ a (p : f a=h) x, P (inj f X p x)) (v) : P v := by
  let W := (pieces X).mapObjFun f h
  let e := (ModuleCat.coprodIsoDirectSum W).toLinearEquiv.symm
  obtain ⟨x,rfl⟩ := e.surjective v
  refine DirectSum.induction_on (motive := fun u => P (e u)) x ?_ ?_ ?_
  · rw [map_zero]; exact zero
  · intro i w
    have eq := congr($(ModuleCat.lof_coprodIsoDirectSum_inv W i) w)
    exact eq.symm ▸ single i.val i.property w
  · intro a b ha hb
    rw [map_add]; exact add _ _ ha hb

theorem finite (X : GradedVec k G) : IsFinite k H ((diagram f).obj X.obj) := by
  refine ⟨(X.property.1.image f).subset ?_, fun h => ?_⟩
  · intro h hh
    by_contra hn
    apply (not_nontrivial_iff_subsingleton.mpr ?_) hh
    apply (ModuleCat.isZero_iff_subsingleton).mp
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (pieces X.obj).mapObj_ext f
    intro i p
    exact (isZero_of_notMem_support X.obj (fun hi => hn ⟨i,hi,p⟩)).eq_of_src _ _
  · classical
    let I := {a : G // a ∈ support k G X.obj ∧ f a = h}
    have : Finite I := Set.Finite.to_subtype (X.property.1.subset (fun _ h => h.1))
    let W (a : I) := X.obj.obj ⟨a.val⟩
    let d := DirectSum.toModule k I _ (fun a : I => (inj f X.obj a.property.2).hom)
    have : Function.Surjective d := fun v => by
      change v ∈ LinearMap.range d
      induction v using induction f X.obj h with
      | zero => exact Submodule.zero_mem _
      | add a b ha hb => exact Submodule.add_mem _ ha hb
      | single a p x =>
        by_cases ha : a ∈ support k G X.obj
        · exact ⟨DirectSum.lof k I (fun i => ↑(W i)) ⟨a,ha,p⟩ x, DirectSum.toModule_lof ..⟩
        · have := (ModuleCat.isZero_iff_subsingleton.mp (isZero_of_notMem_support X.obj ha))
          simp [Subsingleton.elim x 0]
    exact Module.Finite.of_surjective d this

/-- Pushforward of finite-dimensional graded vector spaces, for any function on degrees. -/
def functor : GradedVec k G ⥤ GradedVec k H :=
  ObjectProperty.lift _ ((IsFinite k G).ι ⋙ diagram f) (finite f)

instance : (functor (k := k) f).Additive where
  map_add {X Y} p q := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨h⟩
    change GradedObject.mapMap (X := pieces X.obj) (Y := pieces Y.obj)
      (fun i => p.hom.app ⟨i⟩ + q.hom.app ⟨i⟩) f h =
      GradedObject.mapMap (X := pieces X.obj) (Y := pieces Y.obj) (fun i => p.hom.app ⟨i⟩) f h +
      GradedObject.mapMap (X := pieces X.obj) (Y := pieces Y.obj) (fun i => q.hom.app ⟨i⟩) f h
    apply (pieces X.obj).mapObj_ext f
    intro a ha
    dsimp only
    rw [Preadditive.comp_add, GradedObject.ι_mapMap]
    change _ = _ ≫ GradedObject.mapMap (X := pieces X.obj) (Y := pieces Y.obj)
      (fun i => p.hom.app ⟨i⟩) f h + _ ≫ GradedObject.mapMap (X := pieces X.obj) (Y := pieces Y.obj)
      (fun i => q.hom.app ⟨i⟩) f h
    rw [GradedObject.ι_mapMap, GradedObject.ι_mapMap, Preadditive.add_comp]

instance : (functor (k := k) f).Linear k where
  map_smul {X Y} p r := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨h⟩
    change GradedObject.mapMap (X := pieces X.obj) (Y := pieces Y.obj)
      (fun i => r • p.hom.app ⟨i⟩) f h = r •
      GradedObject.mapMap (X := pieces X.obj) (Y := pieces Y.obj) (fun i => p.hom.app ⟨i⟩) f h
    apply (pieces X.obj).mapObj_ext f
    intro a ha
    dsimp only
    rw [Linear.comp_smul, GradedObject.ι_mapMap]
    change _ = r • (_ ≫ GradedObject.mapMap (X := pieces X.obj) (Y := pieces Y.obj)
      (fun i => p.hom.app ⟨i⟩) f h)
    rw [GradedObject.ι_mapMap, Linear.smul_comp]

end CatLib.GradedVec.Pushforward

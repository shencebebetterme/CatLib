/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:36:17 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.Difference

/-! # Induction with the prescribed H-action -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
local notation "D" => EquivariantObject G C
local notation "cc" => conjugateCarrier
open Functor.OplaxMonoidal
variable {P : ObjectProperty (EquivariantObject G C)}
variable (k : Type*) [Field k] [FusionCategory k C] [TensorGroupAction k G C]
namespace Triple
variable (T : Triple G C)
variable [Fintype G]
local notation "Ind" => induction G C

/-- The sum factors in the equivariant category through a compatible object. -/
theorem traceMap_image {X : D} (x : T.E X.obj) :
    ∃ (Y : D) (_ : T.objects Y) (p : X ⟶ Y) (i : Y ⟶ X),
      Mono i ∧ p ≫ i = T.traceMap (X := X) x := by
  let f := T.traceMap (X := X) x
  let Y := image f
  let p := factorThruImage f
  let i := image.ι f
  have fac : p.hom ≫ i.hom = f.hom := congrArg Hom.hom (image.fac f)
  let : Mono i.hom := (forget G C).map_mono i
  let : Epi p.hom := (forget G C).map_epi p
  let y : T.E Y.obj := T.closed.subquotient ⟨Y.obj,i.hom,𝟙 _,inferInstance,inferInstance⟩ x
  refine ⟨Y,⟨y,?_⟩,p,i,inferInstance,image.fac f⟩
  intro h a
  have fixed : i.hom ≫ T.difference (X := X) x ⟨h,a⟩ = i.hom := by
    apply (cancel_epi p.hom).mp
    rw [← Category.assoc,fac]
    exact T.traceMap_difference x _
  apply (cancel_mono i.hom).mp
  rw [T.natural a y x i.hom]
  conv_lhs => rw [← fixed,← Category.assoc,i.comm,Category.assoc]
  rw [difference,Iso.hom_inv_id_assoc]

/-- The sum factors in the equivariant category through a compatible object. -/
theorem traceMap_factors {X : D} (x : T.E X.obj) :
    ∃ (Y : D) (_ : T.objects Y) (p : X ⟶ Y) (i : Y ⟶ X),
      p ≫ i = T.traceMap (X := X) x := by
  obtain ⟨Y,y,p,i,_,e⟩ := T.traceMap_image k (X := X) x
  exact ⟨Y,y,p,i,e⟩

variable {A : C} (a : T.E A)

include a in
theorem induced_mem : T.E ((Ind).obj A).obj := by
  let e := (Fintype.equivFin G).symm
  let u : (⨁ (orbit G A ∘ e)) ≅ ⨁ orbit G A := biproduct.whiskerEquiv e fun _ => Iso.refl _
  exact T.closed.of_retract (.ofIso u.symm) (T.closed.sum _ (fun i => T.stable (e i) a))

/-- On induction the discrepancy permutes summands by inverse left translation. -/
theorem difference_off (h : T.H) (g j : G) (ne : g ≠ h.val*j) :
    biproduct.ι (orbit G A) g ≫ T.difference (X := (Ind).obj A) (T.induced_mem k a) h ≫
      biproduct.π (orbit G A) j = 0 := by
  have b : (inductionAction A h.val).hom ≫ biproduct.π (orbit G A) (h.val*j) =
      (act C h.val).map (biproduct.π (orbit G A) j) ≫ (mulIso C h.val j).hom.app A := by
    exact inductionAction_π A h.val j
  have e : (inductionAction A h.val).inv ≫ (act C h.val).map (biproduct.π (orbit G A) j) =
      biproduct.π (orbit G A) (h.val*j) ≫ (mulIso C h.val j).inv.app A := by
    apply (cancel_epi (inductionAction A h.val).hom).mp
    erw [Iso.hom_inv_id_assoc,← Category.assoc,b,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]
  rw [difference, Category.assoc,T.natural h.property _ (T.stable j a)]
  change _ ≫ (inductionAction A h.val).inv ≫ _ ≫ _ = _
  rw [← Category.assoc (inductionAction A h.val).inv,e,Category.assoc,
    biproduct.ι_π_ne_assoc _ ne,zero_comp]

theorem difference_block (h : T.H) (g : G) (ne : g ≠ h.val) :
    biproduct.ι (orbit G A) g ≫ T.difference (X := (Ind).obj A) (T.induced_mem k a) h ≫
      biproduct.π (orbit G A) 1 = 0 := by
  exact T.difference_off k a h g 1 (by simpa using ne)

theorem traceMap_block (g : G) (hg : g ∉ T.H) :
    biproduct.ι (orbit G A) g ≫ (T.traceMap (X := (Ind).obj A) (T.induced_mem k a)).hom ≫
      biproduct.π (orbit G A) 1 = 0 := by
  simp only [traceMap,Preadditive.sum_comp,Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun h _ => T.difference_block k a h g (by rintro rfl; exact hg h.property)

theorem traceMap_identity :
    inductionι G A ≫ (T.traceMap (X := (Ind).obj A) (T.induced_mem k a)).hom ≫
      inductionπ G A = 𝟙 A := by
  simp only [traceMap,Preadditive.sum_comp,Preadditive.comp_sum]
  rw [Finset.sum_eq_single (1 : T.H),T.difference_one,Category.id_comp,inductionι_π]
  · intro h _ ne
    have b := T.difference_block k a h 1 (fun eq => ne (Subtype.ext eq.symm))
    rw [inductionι,inductionπ,Category.assoc,← Category.assoc _ (biproduct.π _ _),
      ← Category.assoc (biproduct.ι _ _),b,zero_comp,comp_zero]
  · simp

end Triple
end CatLib.EquivariantObject

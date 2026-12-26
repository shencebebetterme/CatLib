/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Cobordism.Bisimplicial.Diagonal
public import CatLib.HigherCategory.SimplicialSet.DiscreteBase

@[expose] public section
/-! # Pairs of simplices in a relation -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace HigherCat

variable {X X' : SSet.{u}}

/-- A simplicial set contracts to a point when its identity is homotopic, by a chain of
homotopies, to a map through the point. -/
def ContractsToPoint (X : SSet.{u}) : Prop :=
  ∃ v : 𝟙_ SSet.{u} ⟶ X, HomotopyClass.mk (toUnit X ≫ v) = HomotopyClass.mk (𝟙 X)

/-- Contraction to a point passes to retracts. -/
theorem ContractsToPoint.of_retract (h : ContractsToPoint X) (i : X' ⟶ X) (p : X ⟶ X')
    (hip : i ≫ p = 𝟙 X') : ContractsToPoint X' := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v ≫ p, ?_⟩
  have e := HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_comp_congr_right i hv) p
  rw [Category.comp_id, hip] at e
  rw [← e, ← toUnit_unique (i ≫ toUnit X) (toUnit X'), Category.assoc, Category.assoc,
    Category.assoc]

/-- A map to a discrete simplicial set whose fibres contract to points is a weak equivalence. -/
theorem isWeakEquivalence_of_contractsToPoint_fibres {I : Type u} {A : SSet.{u}}
    (π : A ⟶ discrete.obj I)
    (h : ∀ i, ContractsToPoint (SSet.DiscreteBase.fibre π i : SSet.{u})) :
    IsWeakEquivalence π := by
  choose v hv using h
  let F := fun i => SSet.DiscreteBase.fibre π i
  let a : I → A.obj (op ⦋0⦌) := fun i => ((v i).app (op ⦋0⦌) PUnit.unit).1
  let s : discrete.obj I ⟶ A :=
    { app := fun n => ↾fun i => A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (a i)
      naturality := fun n m f => by
        ext i
        exact ((A.map_comp_apply (SimplexCategory.const n.unop ⦋0⦌ 0).op f (a i)).symm).trans
          (congrArg (fun g => A.map g (a i)) (Subsingleton.elim (α := op ⦋0⦌ ⟶ m) _ _)) |>.symm }
  have hs : s ≫ π = 𝟙 _ := by
    ext n i
    exact (discrete_app_map π (SimplexCategory.const n.unop ⦋0⦌ 0).op (a i)).trans
      ((v i).app (op ⦋0⦌) PUnit.unit).2
  have hF : ∀ i, (F i).ι ≫ π ≫ s = toUnit _ ≫ v i ≫ (F i).ι := fun i => by
    ext n x
    change A.map _ (a (π.app n x.1)) = ((v i).app n PUnit.unit).1
    rw [show π.app n x.1 = i from x.2]
    exact congrArg Subtype.val
      (NatTrans.naturality_apply (v i) (SimplexCategory.const n.unop ⦋0⦌ 0).op PUnit.unit).symm
  intro W _
  refine ⟨fun c d hcd => ?_, fun c => ?_⟩
  · obtain ⟨c, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨d, rfl⟩ := HomotopyClass.mk_surjective d
    have h' := congrArg (HomotopyClass.precomp s W) hcd
    simp only [HomotopyClass.precomp_mk, reassoc_of% hs] at h'
    exact h'
  · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    refine ⟨HomotopyClass.mk (s ≫ g), ?_⟩
    rw [HomotopyClass.precomp_mk]
    refine (HomotopyClass.mk_eq_of_homotopy
      (SSet.DiscreteBase.nonempty_homotopy_of_fibres π fun i => ?_).some)
    have e : HomotopyClass.mk ((F i).ι ≫ π ≫ s ≫ g) = HomotopyClass.mk ((F i).ι ≫ g) := by
      have e' := HomotopyClass.mk_comp_congr_left (hv i) ((F i).ι ≫ g)
      simp only [Category.assoc, Category.id_comp] at e'
      rw [← e', reassoc_of% hF i]
    have key : ∀ {B : SSet.{u}} {b b' : B ⟶ W},
        Relation.EqvGen (fun b b' => Nonempty (SSet.Homotopy b b')) b b' →
          Nonempty (SSet.Homotopy b b') := by
      intro B b b' hbb'
      induction hbb' with
      | rel _ _ h => exact h
      | refl f => exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
      | symm _ _ _ ih => exact SSet.KanHomotopy.homotopy_symm ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact SSet.KanHomotopy.homotopy_trans ih₁ ih₂
    exact key (HomotopyClass.mk_eq_mk_iff.1 e)

end HigherCat

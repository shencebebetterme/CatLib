/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:01:23 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BalancedCentralSign
public import CatLib.FusionCategory.Finiteness.Pivotal

/-! # Descent of pivotal structures from the sphericalization

A pivot upstairs comes from the base exactly when its component at the
negative unit projects to the same map as the component at the unit.
The negative channels are the positive channels from the opposite lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover

open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Naturality makes a pivotal component intertwine every normalized lift. -/
def liftComponent (p : PivotalStructure C) (A : Cover C) :
    A ≅ (doubleDual (Cover C)).obj A :=
  SphericalCover.isoMk (p.iso.app A.obj) (by
    have h : p.iso.hom.app ((doubleDual C).obj A.obj) =
        (doubleDual C).map (p.iso.hom.app A.obj) :=
      (cancel_epi (p.iso.hom.app A.obj)).mp (p.iso.hom.naturality (p.iso.hom.app A.obj))
    have d : ((doubleDual (Cover C)).obj A).lift.1.hom = (doubleDual C).map A.lift.1.hom :=
      (cancel_epi A.lift.1.hom).mp (bidualIso C A).hom.2
    rw [d]
    change p.iso.hom.app A.obj ≫ (doubleDual C).map A.lift.1.hom =
      A.lift.1.hom ≫ (doubleDual C).map (p.iso.hom.app A.obj)
    rw [← h]
    exact (p.iso.hom.naturality A.lift.1.hom).symm)

/-- Pull a pivot back to both lifts of each object. -/
def liftPivot (p : PivotalStructure C) : PivotalStructure (Cover C) where
  iso := NatIso.ofComponents (liftComponent p) fun f => Subtype.ext (p.iso.hom.naturality f.1)
  tensor A B := Subtype.ext (p.tensor A.obj B.obj)

variable (p : PivotalStructure (Cover C))

/-- Forget the equivariance of a pivotal component. -/
def component (A : Cover C) : A.obj ≅ (doubleDual C).obj A.obj :=
  (SphericalCover.forget _).mapIso (p.iso.app A)

theorem component_natural {A B : Cover C} (f : A ⟶ B) :
    f.1 ≫ (component p B).hom = (component p A).hom ≫ (doubleDual C).map f.1 :=
  congrArg Subtype.val (p.iso.hom.naturality f)

theorem component_tensor (A B : Cover C) :
    (component p (A ⊗ B)).hom =
      ((component p A).hom ⊗ₘ (component p B).hom) ≫ (doubleDualTensor A.obj B.obj).hom :=
  congrArg Subtype.val (p.tensor A B)

variable (h : (component p (signObject C)).hom = doubleDualUnit.hom)
include h

/-- Tensoring by the negative unit leaves the projected pivot unchanged. -/
theorem component_opposite (A : Cover C) :
    (component p (opposite C A)).hom = (component p A).hom := by
  have nat := component_natural p (signLeft C A).hom
  have e : (signLeft C A).hom.1 = (λ_ A.obj).hom := Category.id_comp _
  rw [e, component_tensor, h] at nat
  apply (cancel_epi (λ_ A.obj).hom).mp
  exact nat.trans (Pairings.lift_left_unitor (component p A)).symm

/-- Naturality extends to all base morphisms by the two channel projections. -/
theorem component_natural_all (A B : Cover C) (f : A.obj ⟶ B.obj) :
    f ≫ (component p B).hom = (component p A).hom ≫ (doubleDual C).map f := by
  let T := channelOperator A.lift B.lift
  have split := signed_eigenspaces_isCompl T (channelOperator_involutive A.lift B.lift)
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
    (show f ∈ T.eigenspace 1 ⊔ T.eigenspace (-1) by rw [split.sup_eq_top]; exact Submodule.mem_top)
  let u := (homPositive C A B).symm ⟨a,ha⟩
  let v := (homNegative C A B).symm ⟨b,hb⟩
  have neg := component_natural p v
  rw [component_opposite p h] at neg
  rw [Preadditive.add_comp, Functor.map_add, Preadditive.comp_add]
  exact congrArg₂ (· + ·) (component_natural p u) neg

/-- The projected pivot is independent of the normalized lift. -/
theorem component_independent (A : Cover C) :
    (component p ⟨A.obj, lift C A.obj⟩).hom = (component p A).hom := by
  have eq := component_natural_all p h A ⟨A.obj, lift C A.obj⟩ (𝟙 _)
  erw [Category.id_comp, (doubleDual C).map_id A.obj, Category.comp_id] at eq
  exact eq

/-- Descent uses a fixed balanced lift. Its tensor law follows by comparing
the lift of a tensor product with the tensor product of lifts. -/
def descend (h : (component p (signObject C)).hom = doubleDualUnit.hom) :
    PivotalStructure C where
  iso := NatIso.ofComponents (fun X => component p ⟨X, lift C X⟩)
    fun {X Y} f => component_natural_all p h ⟨X, lift C X⟩ ⟨Y, lift C Y⟩ f
  tensor X Y := by
    let A : Cover C := ⟨X, lift C X⟩
    let B : Cover C := ⟨Y, lift C Y⟩
    exact (component_independent p h (A ⊗ B)).trans (component_tensor p A B)

omit h in
theorem liftPivot_sign (q : PivotalStructure C) :
    (component (liftPivot q) (signObject C)).hom = doubleDualUnit.hom :=
  pivotal_unit_component q

omit h in
/-- Pivotal structures are determined by their forward components. -/
theorem pivot_ext {D : Type*} [Category* D] [MonoidalCategory D] [RightRigidCategory D]
    {q r : PivotalStructure D} (e : ∀ X, q.iso.hom.app X = r.iso.hom.app X) : q = r := by
  have eq : q.iso = r.iso := Iso.ext (NatTrans.ext (funext e))
  cases q
  cases r
  cases eq
  rfl

/-- Descent and lifting are mutually inverse on precisely the pivots with
the specified component on the sign object. -/
def pivotDescentEquiv (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] :
    PivotalStructure C ≃ {q : PivotalStructure (Cover C) //
      (component q (signObject C)).hom = doubleDualUnit.hom} where
  toFun q := ⟨liftPivot q, liftPivot_sign q⟩
  invFun q := descend q.1 q.2
  left_inv _ := pivot_ext fun _ => rfl
  right_inv q := Subtype.ext (pivot_ext fun A => Subtype.ext (component_independent q.1 q.2 A))

end CatLib.BalancedCover

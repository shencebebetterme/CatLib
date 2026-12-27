/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:19:22 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Category
public import CatLib.Models.GradedVec.Reindex

/-! # Relabeling fusion rules with multiplicities

Pulling graded vector spaces back along a bijection of simple labels identifies
tensor channels whenever the bijection preserves the rules and the unit slot.
If it transports the forward recoupling matrices, this gives a linear monoidal
equivalence of the associated categories.
-/

@[expose] public section

universe z
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory FusionChannels
open scoped TensorProduct

variable {I J : Type z} {M : Type} {k : Type z} [DecidableEq I] [DecidableEq J] [DecidableEq M] [Field k]
  {N : Rules I M} {P : Rules J M}

/-- Relabel the simple indices by `e : I ≃ J` while keeping each multiplicity
index `i : M` fixed. -/
structure Relabel (N : Rules I M) (P : Rules J M) where
  /-- The bijection of simple labels. -/
  equiv : I ≃ J
  /-- The vacuum label maps to the vacuum. -/
  unit : equiv N.unit = P.unit
  /-- The chosen vacuum channel has the same slot on both sides. -/
  slot : N.unitSlot = P.unitSlot
  /-- Allowed channels correspond under the bijection. -/
  allows (a b c : I) (i : M) : P.allows (equiv a) (equiv b) (equiv c) i = N.allows a b c i

namespace Relabel
variable (e : Relabel N P)
local notation "r" => e.equiv
local notation "R" => CategoryTheory.Equivalence.functor (GradedVec.reindex (k := k) r)
set_option backward.isDefEq.respectTransparency false

/-- Pulling a degree-`r a` line back along `r` gives the degree-`a` line. -/
def lineIso (a : I) (b : J) (hb : r a = b) :
    GradedVec.line k a ≅ (R).obj (GradedVec.line k b) where
  hom := hom fun i => {
    toFun := fun v p => v ⟨e.equiv.injective (hb.trans p.down)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  inv := hom fun i => {
    toFun := fun v p => v ⟨hb.symm.trans (congrArg r p.down)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  hom_inv_id := by apply hom_ext; intro i; rfl
  inv_hom_id := by apply hom_ext; intro i; rfl

/-- The input summands for output `c` correspond by `(a,b,i) ↦ (r a,r b,i)`. -/
def inputsEquiv (c : I) : N.Inputs c ≃ P.Inputs (r c) :=
  Equiv.subtypeEquiv (e.equiv.prodCongr (e.equiv.prodCongr (Equiv.refl M))) fun p => by
    change N.allows p.1 p.2.1 c p.2.2 ↔ P.allows (r p.1) (r p.2.1) (r c) p.2.2
    rw [e.allows]

variable [Fintype I] [Fintype J] [Fintype M]

/-- On the degree-`c` fibre, the tensorator reindexes a dependent product
of ordinary tensor products of vector spaces. -/
def tensorLinear (X Y : GradedVec k J) (c : I) :
    Fiber (N.tensor ((R).obj X) ((R).obj Y)) c ≃ₗ[k] Fiber (P.tensor X Y) (r c) :=
  LinearEquiv.piCongrLeft k
    (fun p : P.Inputs (r c) => Fiber X p.val.1 ⊗[k] Fiber Y p.val.2.1) (e.inputsEquiv c)

/-- The tensor comparison `R X ⊗ R Y ≅ R (X ⊗ Y)`. -/
def tensorIso (X Y : GradedVec k J) :
    N.tensor ((R).obj X) ((R).obj Y) ≅ (R).obj (P.tensor X Y) where
  hom := hom fun c => (e.tensorLinear X Y c).toLinearMap
  inv := hom fun c => (e.tensorLinear X Y c).symm.toLinearMap
  hom_inv_id := by
    apply hom_ext
    intro c
    ext x
    exact (e.tensorLinear X Y c).symm_apply_apply x
  inv_hom_id := by
    apply hom_ext
    intro c
    ext x
    exact (e.tensorLinear X Y c).apply_symm_apply x

private theorem piCongrLeft_single {L O : Type z} [DecidableEq L] [DecidableEq O]
    (V : O → Type z) [∀ p, AddCommGroup (V p)] [∀ p, Module k (V p)] (f : L ≃ O)
    (i : L) (x : V (f i)) :
    LinearEquiv.piCongrLeft k V f (Pi.single i x) = Pi.single (f i) x := by
  apply (LinearEquiv.piCongrLeft k V f).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext j
  change (Pi.single i x : ∀ l, V (f l)) j = (Pi.single (f i) x : ∀ o, V o) (f j)
  by_cases h : j = i
  · subst j; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (f.injective.ne h)]

/-- A pure tensor in channel `(a,b;c,i)` goes to the same vector in
`(r a,r b;r c,i)`, also when this channel is absent. -/
@[simp] theorem tensorIso_pure (X Y : GradedVec k J) (a b c : I) (i : M)
    (x : Fiber ((R).obj X) a) (y : Fiber ((R).obj Y) b) :
    component (e.tensorIso X Y).hom c (N.pure _ _ a b c i x y) =
      P.pure X Y (r a) (r b) (r c) i x y := by
  by_cases h : N.allows a b c i
  · have h' : P.allows (r a) (r b) (r c) i := (e.allows a b c i).trans h
    rw [pure, pure, dite_eq_left h, dite_eq_left h']
    exact piCongrLeft_single (k := k) (fun p : P.Inputs (r c) =>
      Fiber X p.val.1 ⊗[k] Fiber Y p.val.2.1) (e.inputsEquiv c) ⟨(a,b,i), h⟩ (x ⊗ₜ[k] y)
  · simp [pure, e.allows, h]

omit [Fintype I] [Fintype J] [Fintype M] in
@[simp] theorem component_map {X Y : GradedVec k J} (f : X ⟶ Y) (a : I)
    (x : Fiber ((R).obj X) a) :
    component ((R).map f) a x = component f (r a) x := rfl

/-- Reindexing the channels commutes with homogeneous maps on either side. -/
theorem tensorIso_natural {X Y X' Y' : GradedVec k J} (f : X ⟶ X') (g : Y ⟶ Y') :
    N.tensorHom ((R).map f) ((R).map g) ≫ (e.tensorIso X' Y').hom =
      (e.tensorIso X Y).hom ≫ (R).map (P.tensorHom f g) := by
  apply N.tensor_hom_ext
  intro a b c i x y
  simp only [component_comp, tensorHom_pure, component_map, tensorIso_pure]

/-- Along a path only the intermediate simple label changes. -/
def pathEquiv : Path I M ≃ Path J M := e.equiv.prodCongr (Equiv.refl _)

variable {A : N.Recoupling k} {B : P.Recoupling k}

/-- Entrywise transport of the forward recoupling matrices `F`. -/
def Preserves (A : N.Recoupling k) (B : P.Recoupling k) : Prop :=
  ∀ a b c d p q, B.F (r a) (r b) (r c) (r d) (e.pathEquiv p) (e.pathEquiv q) =
    A.F a b c d p q

/-- Naturality of recoupling under the relabeling follows by changing the
summation index `q` in the expansion of a left-associated pure tensor. -/
theorem tensorIso_assoc (hf : e.Preserves A B) (X Y Z : GradedVec k J) :
    N.tensorHom (e.tensorIso X Y).hom (𝟙 ((R).obj Z)) ≫
      (e.tensorIso (P.tensor X Y) Z).hom ≫ (R).map (assocHom B X Y Z) =
    assocHom A ((R).obj X) ((R).obj Y) ((R).obj Z) ≫
      N.tensorHom (𝟙 ((R).obj X)) (e.tensorIso Y Z).hom ≫
        (e.tensorIso X (P.tensor Y Z)).hom := by
  apply N.leftTriple_hom_ext
  intro a b c d t i j x y z
  simp only [component_comp, tensorHom_pure, component_id, tensorIso_pure,
    component_map, assocHom_pure, map_sum, map_smul]
  rw [← e.pathEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  rw [← hf]
  rfl

omit [Fintype I] in
private theorem left_generator (X : GradedVec k J) (a c : J) (ha : a = P.unit)
    (x : Fiber X c) :
    component (P.leftUnitorHom X) c
      (P.pure (P.tensorUnit k) X a c c P.unitSlot (fun _ => 1) x) = x := by
  subst a
  exact (P.leftUnitorHom_pure X c P.unitGenerator x).trans (by simp)

omit [Fintype I] in
private theorem right_generator (X : GradedVec k J) (a c : J) (ha : a = P.unit)
    (x : Fiber X c) :
    component (P.rightUnitorHom X) c
      (P.pure X (P.tensorUnit k) c a c P.unitSlot x (fun _ => 1)) = x := by
  subst a
  exact (P.rightUnitorHom_pure X c x P.unitGenerator).trans (by simp)

/-- The vacuum line comparison sends the left unit vector to the left
unit vector in the relabeled degree. -/
theorem tensorIso_left (X : GradedVec k J) :
    (N.leftUnitor ((R).obj X)).hom =
      N.tensorHom (e.lineIso N.unit P.unit e.unit).hom (𝟙 ((R).obj X)) ≫
        (e.tensorIso (P.tensorUnit k) X).hom ≫ (R).map (P.leftUnitor X).hom := by
  apply (cancel_epi (N.leftUnitor ((R).obj X)).inv).mp
  rw [Iso.inv_hom_id]
  apply hom_ext
  intro c
  ext x
  simp only [component_id, component_comp, leftUnitor, component_hom, tensorHom_pure,
    tensorIso_pure, component_map, e.slot]
  exact (left_generator X (r N.unit) (r c) e.unit x).symm

/-- The vacuum line comparison is also compatible with right unitors. -/
theorem tensorIso_right (X : GradedVec k J) :
    (N.rightUnitor ((R).obj X)).hom =
      N.tensorHom (𝟙 ((R).obj X)) (e.lineIso N.unit P.unit e.unit).hom ≫
        (e.tensorIso X (P.tensorUnit k)).hom ≫ (R).map (P.rightUnitor X).hom := by
  apply (cancel_epi (N.rightUnitor ((R).obj X)).inv).mp
  rw [Iso.inv_hom_id]
  apply hom_ext
  intro c
  ext x
  simp only [component_id, component_comp, rightUnitor, component_hom, LinearMap.flip_apply,
    tensorHom_pure, tensorIso_pure, component_map, e.slot]
  exact (right_generator X (r N.unit) (r c) e.unit x).symm

/-- Pullback along `r : I ≃ J` is an equivalence of the categories
associated to the recouplings `B` and `A`. -/
def equivalence (_hf : e.Preserves A B) : B.Space ≌ A.Space :=
  GradedVec.reindex e.equiv

instance equivalence_linear (hf : e.Preserves A B) :
    (e.equivalence hf).functor.Linear k := GradedVec.reindexLinear e.equiv

/-- The pullback is strong monoidal, with tensorator given by relabeling
each multiplicity channel. -/
instance equivalence_monoidal (hf : e.Preserves A B) :
    (e.equivalence hf).functor.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := e.lineIso N.unit P.unit e.unit
  μIso := e.tensorIso
  μIso_hom_natural_left := fun {_ _} f Z => e.tensorIso_natural f (𝟙 Z)
  μIso_hom_natural_right := fun {_ _} Z f => e.tensorIso_natural (𝟙 Z) f
  associativity := e.tensorIso_assoc hf
  left_unitality := e.tensorIso_left
  right_unitality := e.tensorIso_right }

end Relabel
end CatLib.FusionMultiplicity.Rules

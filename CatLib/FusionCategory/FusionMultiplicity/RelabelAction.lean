/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:29:14 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Strict
public import CatLib.FusionCategory.FusionMultiplicity.Relabel

/-! # Tensor actions by relabeling vertices

A group that permutes the simple labels and trivalent bases while preserving
the recoupling matrices acts by tensor autoequivalences. The two comparison
maps are the canonical transports for reindexing the underlying diagrams.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroupAction FusionChannels
set_option backward.isDefEq.respectTransparency false

namespace GradedVec
variable {k I : Type z} [Field k]
theorem reindex_refl_obj (X : GradedVec k I) : (reindex (Equiv.refl I)).functor.obj X = X := by
  apply ObjectProperty.FullSubcategory.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) ?_
  intro i j f
  change X.obj.map ((Discrete.equivalence (Equiv.refl I)).functor.map f) =
    𝟙 _ ≫ X.obj.map f ≫ 𝟙 _
  rw [Category.comp_id,Category.id_comp]
  exact congrArg X.obj.map (Subsingleton.elim _ _)

theorem reindex_refl : (reindex (k := k) (Equiv.refl I)).functor = 𝟭 _ := by
  refine CategoryTheory.Functor.ext reindex_refl_obj ?_
  intro X Y f
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext i
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom, NatTrans.comp_app,
    eqToHom_app]
  change f.hom.app i = 𝟙 _ ≫ f.hom.app i ≫ 𝟙 _
  simp

end GradedVec

namespace FusionMultiplicity.Rules
variable {I k : Type z} {M : Type} {G : Type*} [DecidableEq I] [DecidableEq M] [Field k]
  {N : Rules I M}

namespace Relabel
def refl (N : Rules I M) : N.Relabel N where
  equiv := Equiv.refl _
  unit := rfl
  slots _ _ _ := Equiv.refl _
  allows _ _ _ _ := rfl

def trans {J L : Type z} [DecidableEq J] [DecidableEq L] {P : Rules J M} {Q : Rules L M}
    (e : N.Relabel P) (f : P.Relabel Q) : N.Relabel Q where
  equiv := e.equiv.trans f.equiv
  unit := (congrArg f.equiv e.unit).trans f.unit
  slots a b c := (e.slots a b c).trans (f.slots (e.equiv a) (e.equiv b) (e.equiv c))
  allows a b c i := (f.allows _ _ _ (e.slots a b c i)).trans (e.allows a b c i)
variable [Fintype I] [Fintype M] (e f : N.Relabel N)
local notation "R" => fun t : N.Relabel N => CategoryTheory.Equivalence.functor (GradedVec.reindex (k := k) (Relabel.equiv t))

theorem tensorIso_trans (X Y : GradedVec k I) :
    (e.tensorIso (((R) f).obj X) (((R) f).obj Y)).hom ≫
      ((R) e).map (f.tensorIso X Y).hom = ((e.trans f).tensorIso X Y).hom := by
  apply N.tensor_hom_ext
  intro a b c i x y
  simp only [component_comp, tensorIso_pure, component_map]
  exact ((e.trans f).tensorIso_pure X Y a b c i x y).symm

omit [Fintype I] [Fintype M] in
theorem lineIso_trans :
    (e.lineIso (k := k) _ _ e.unit).hom ≫
      ((R) e).map (f.lineIso _ _ f.unit).hom =
    ((e.trans f).lineIso _ _ (e.trans f).unit).hom := by
  apply hom_ext
  intro i
  rfl

omit [DecidableEq I] [Fintype I] in
theorem reindex_refl_apply (X : GradedVec k I) (i : I)
    (x : Fiber ((GradedVec.reindex (Equiv.refl I)).functor.obj X) i) :
    component (eqToHom (GradedVec.reindex_refl_obj X)) i x = x := by
  unfold component
  rw [ObjectProperty.eqToHom_hom,eqToHom_app]
  rfl

theorem tensorIso_refl (X Y : GradedVec k I) :
    ((refl N).tensorIso X Y).hom ≫ eqToHom (GradedVec.reindex_refl_obj _) =
    N.tensorHom (eqToHom (GradedVec.reindex_refl_obj X))
      (eqToHom (GradedVec.reindex_refl_obj Y)) := by
  apply N.tensor_hom_ext
  intro a b c i x y
  erw [component_comp, reindex_refl_apply, tensorIso_pure, tensorHom_pure,
    reindex_refl_apply, reindex_refl_apply]
  rfl

omit [Fintype I] [Fintype M] in
theorem lineIso_refl :
    ((refl N).lineIso (k := k) _ _ (refl N).unit).hom ≫
      eqToHom (GradedVec.reindex_refl_obj _) = 𝟙 _ := by
  apply hom_ext
  intro i
  ext x
  erw [component_comp, reindex_refl_apply, component_id]

variable {A : N.Recoupling k}
theorem mul_comparison {e f t : N.Relabel N} (he : e.Preserves A A)
    (hf : f.Preserves A A) (ht : t.Preserves A A) (h : t = e.trans f)
    (hF : (f.equivalence hf).functor ⋙ (e.equivalence he).functor = (t.equivalence ht).functor) :
    (eqToHom hF).IsMonoidal := by
  subst t
  constructor
  · rw [eqToHom_app]
    exact (Category.comp_id _).trans (lineIso_trans e f)
  · intro X Y
    simp only [eqToHom_app]
    have h' := tensorIso_trans e f X Y
    exact (Category.comp_id _).trans (h'.trans
      ((Category.id_comp _).symm.trans (by
        let U := ((e.trans f).equivalence ht).functor
        change _ = (𝟙 (U.obj X) ⊗ₘ 𝟙 (U.obj Y)) ≫ Functor.LaxMonoidal.μ U X Y
        rw [id_tensorHom_id]; rfl)))

theorem one_comparison {e : N.Relabel N} (he : e.Preserves A A) (h : e = refl N)
    (hF : (e.equivalence he).functor = 𝟭 _) : (eqToHom hF).IsMonoidal := by
  subst e
  constructor
  · rw [eqToHom_app]
    exact lineIso_refl
  · intro X Y
    simp only [eqToHom_app]
    exact (tensorIso_refl X Y).trans (Category.comp_id _).symm

end Relabel

variable [Fintype I] [Fintype M] [Group G] {A : N.Recoupling k}

/-- A right action on the degrees and their trivalent bases preserving `F`.
Pullback reverses composition, hence induces a left action on the category. -/
structure Symmetry (A : N.Recoupling k) (G : Type*) [Group G] where
  relabel : G → N.Relabel N
  preserves (g : G) : (relabel g).Preserves A A
  one : relabel 1 = Relabel.refl N
  mul (g h : G) : relabel (g*h) = (relabel g).trans (relabel h)

namespace Symmetry
variable (s : Symmetry A G)

abbrev step (g : G) : A.Space ⥤ A.Space :=
  ((s.relabel g).equivalence (s.preserves g)).functor

theorem step_one : s.step 1 = 𝟭 _ := by
  change (GradedVec.reindex (k := k) (s.relabel 1).equiv).functor = 𝟭 _
  rw [s.one]
  exact GradedVec.reindex_refl

theorem step_mul (g h : G) : s.step (g*h) = s.step h ⋙ s.step g := by
  change (GradedVec.reindex (k := k) (s.relabel (g*h)).equiv).functor = _
  rw [s.mul]
  rfl

@[instance_reducible] def action : CategoricalGroupAction G A.Space :=
  ofStrict s.step s.step_one s.step_mul

@[instance_reducible] def tensorAction : letI := s.action; TensorGroupAction k G A.Space := by
  letI := s.action
  exact {
  monoidal g := Relabel.equivalence_monoidal _ (s.preserves g)
  linear g := Relabel.equivalence_linear _ (s.preserves g)
  mul_monoidal g h := by
    rw [show (mulIso A.Space g h).hom = _ from ofStrict_mulIso s.step s.step_one s.step_mul g h]
    exact Relabel.mul_comparison (s.preserves g) (s.preserves h)
      (s.preserves (g*h)) (s.mul g h) (s.step_mul g h).symm
  one_monoidal := by
    rw [show (oneIso G A.Space).hom = _ from ofStrict_oneIso s.step s.step_one s.step_mul]
    exact Relabel.one_comparison (s.preserves 1) s.one s.step_one }

end Symmetry
end FusionMultiplicity.Rules
end CatLib

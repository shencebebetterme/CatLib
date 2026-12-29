/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:08:29 +08:00
-/
module

public import CatLib.Classification.Modular.RankClasses
public import CatLib.Modular.JointRealization
public import CatLib.Modular.DataEquiv

/-! # Classes of realizable numerical matrices

A representative consists just of two numerical arrays, their
vacuum and a proof of joint realizability. The relation forgets the
order of the labels and retains the vacuum. It does not use a category
or an equivalence of categories to compare representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- The numerical pair, including the vacuum and inverse twists. -/
structure RealizedMatrices (n : ℕ) where
  vacuum : Fin n
  S : Matrix (Fin n) (Fin n) ℂ
  T : Fin n → ℂ
  realized : ModularDatum.JointRealizable vacuum S T

variable {n : ℕ}

namespace RealizedMatrices

/-- One permutation for the vacuum and both arrays. -/
def Relabels (A B : RealizedMatrices n) : Prop :=
  ∃ f : Equiv.Perm (Fin n), f A.vacuum = B.vacuum ∧
    (∀ i j, A.S i j = B.S (f i) (f j)) ∧ ∀ i, A.T i = B.T (f i)

def labelSetoid (n : ℕ) : Setoid (RealizedMatrices n) where
  r := Relabels
  iseqv := by
    refine ⟨fun _ => ⟨.refl _,rfl,fun _ _ => rfl,fun _ => rfl⟩,?_,?_⟩
    · rintro A B ⟨p,u,s,t⟩
      exact ⟨p.symm,p.symm_apply_eq.mpr u.symm,fun i j => by simp [s],fun i => by simp [t]⟩
    · rintro A B C ⟨p,u,s,t⟩ ⟨q,v,a,b⟩
      exact ⟨p.trans q,by simp [u,v],fun i j => (s i j).trans (a _ _),fun i => (t i).trans (b _)⟩

abbrev Classes (n : ℕ) := Quotient (labelSetoid n)

end RealizedMatrices

namespace ModularRankModel

/-- Read numerical entries on the given numbering of a model. -/
def matrices (X : ModularRankModel.{1} n) : RealizedMatrices n where
  vacuum := X.numbering.symm (fusionUnitClass ℂ)
  S := (X.twist.sMatrix ℂ).submatrix X.numbering X.numbering
  T i := (twistScalar ℂ X.twist (X.numbering i))⁻¹
  realized := ⟨X.carrier,inferInstance,inferInstance,X.twist,X.numbering,X.modular.modular,
    X.numbering.apply_symm_apply _,fun _ _ => rfl,fun _ => (inv_inv _).symm⟩

theorem relabels_iff (X Y : ModularRankModel.{1} n) :
    X.matrices.Relabels Y.matrices ↔ Nonempty (ModularDataEquiv ℂ X.twist Y.twist) := by
  constructor
  · rintro ⟨p,u,h,t⟩
    let f := X.numbering.symm.trans (p.trans Y.numbering)
    refine ⟨⟨⟨f,?_,?_⟩,?_⟩⟩
    · change Y.numbering (p X.matrices.vacuum) = _
      rw [u]
      exact Y.numbering.apply_symm_apply _
    · intro i j
      obtain ⟨i,rfl⟩ := X.numbering.surjective i
      obtain ⟨j,rfl⟩ := X.numbering.surjective j
      simpa only [f,Equiv.trans_apply,Equiv.symm_apply_apply,matrices,Matrix.submatrix_apply]
        using h i j
    · intro i
      obtain ⟨i,rfl⟩ := X.numbering.surjective i
      simpa only [f,Equiv.trans_apply,Equiv.symm_apply_apply,matrices,inv_inj] using t i
  · rintro ⟨f⟩
    let p := X.numbering.trans (f.labels.trans Y.numbering.symm)
    refine ⟨p,?_,?_,?_⟩
    · simp only [p,matrices,Equiv.trans_apply,Equiv.apply_symm_apply,f.unit]
    · intro i j
      simp only [p,matrices,Matrix.submatrix_apply,Equiv.trans_apply,Equiv.apply_symm_apply,f.entry]
    · intro i
      simp only [p,matrices,Equiv.trans_apply,Equiv.apply_symm_apply,f.twist]

/-- Passing from ribbon classes to their numerical data forgets the
presentation of the category and the chosen numbering. -/
def matrixClass : Classes.{1} n → RealizedMatrices.Classes n :=
  Quotient.map matrices fun X Y ⟨E,t⟩ =>
    (relabels_iff X Y).mpr ⟨ModularDataEquiv.ofPreservesTwist ℂ X.twist Y.twist E t⟩

theorem matrixClass_eq {X Y : ModularRankModel.{1} n} :
    matrixClass (Quotient.mk _ X) = matrixClass (Quotient.mk _ Y) ↔
      Nonempty (ModularDataEquiv ℂ X.twist Y.twist) :=
  Quotient.eq.trans (relabels_iff X Y)

theorem matrixClass_surjective :
    Function.Surjective (matrixClass (n := n)) := by
  intro d
  obtain ⟨A,rfl⟩ := Quotient.exists_rep d
  obtain ⟨C,c,b,r,e,m,u,f,t⟩ := A.realized
  let := PremodularCategory.ofRibbon ℂ r
  let X : ModularRankModel.{1} n :=
    { carrier := C, modular := ModularFusionCategory.ofModular ℂ m, numbering := e }
  refine ⟨Quotient.mk _ X,Quotient.sound ?_⟩
  change X.matrices.Relabels A
  refine ⟨Equiv.refl _,e.symm_apply_eq.mpr u.symm,f,fun i => ?_⟩
  change (twistScalar ℂ r (e i))⁻¹ = A.T i
  rw [t,inv_inv]

end ModularRankModel
end CatLib

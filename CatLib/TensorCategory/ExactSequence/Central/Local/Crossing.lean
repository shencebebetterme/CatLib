/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:10:50 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.CentralProduct
public import CatLib.TensorCategory.ExactSequence.Central.Braided
public import CatLib.TensorCategory.Center.EndHalfBraiding

/-! # Crossings before and after passage to algebras -/

@[expose] public section
noncomputable section
namespace CatLib.CentralLocal
open CategoryTheory Category MonoidalCategory Limits MonoidalEM TensorFunctor
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasReflexiveCoequalizers C]
    [Polyad.TensorExact C] {T : Monad C} [IsMonoidalMonad T] [InvertibleStrength T]
attribute [local instance] exact_monad monoidal free MonoidalEM.forget adjunction projection left_iso right_iso
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable (A : Center T.Algebra) (B : T.Algebra) (X : C)

abbrev inducedObj := (RelativeCenter.induced T.adj).obj A

@[reassoc] theorem on_free :
    ((inducedObj A).2.β X).hom ≫ leftMap X A.1 =
      rightMap X A.1 ≫ (A.2.β (T.free.obj X)).hom.f := by
  have h : projLeft T.adj X A.1 = leftMap X A.1 := by rw [left_eq, Monad.adj_unit]; rfl
  have k : projRight T.adj A.1 X = rightMap X A.1 := by rw [right_eq, Monad.adj_unit]; rfl
  unfold inducedObj
  rw [← h,← k,RelativeCenter.induced_crossing]
  simp only [assoc,IsIso.inv_hom_id,comp_id,Monad.forget_map]

@[reassoc] theorem left_π :
    leftMap B.A A.1 ≫ (times (Monad.FreeCoequalizer.π B) (𝟙 A.1)).f = q B A.1 := by
  unfold leftMap
  erw [assoc,first_nat,← comp_whiskerRight_assoc,Monad.FreeCoequalizer.π_f,
    B.unit,id_whiskerRight,id_comp]

@[reassoc] theorem right_π :
    rightMap B.A A.1 ≫ (times (𝟙 A.1) (Monad.FreeCoequalizer.π B)).f = q A.1 B := by
  unfold rightMap
  erw [assoc,second_nat,← whiskerLeft_comp_assoc,Monad.FreeCoequalizer.π_f,
    B.unit,whiskerLeft_id,id_comp]

/-- The crossing descends along the universal bilinear quotient. -/
@[reassoc] theorem crossing :
    q A.1 B ≫ (A.2.β B).hom.f = ((inducedObj A).2.β B.A).hom ≫ q B A.1 := by
  rw [← left_π A B,← right_π A B,assoc,on_free_assoc,← Monad.Algebra.comp_f,
    ← Monad.Algebra.comp_f]
  have e := A.2.naturality (Monad.FreeCoequalizer.π B)
  exact congrArg (fun f : prod A.1 (T.free.obj B.A) ⟶ prod B A.1 =>
    rightMap B.A A.1 ≫ f.f) e

@[reassoc] theorem right_action :
    exchange T B.A X ≫ q B (T.free.obj X) = (B.a ▷ X) ≫ rightMap X B := by
  have e := exchange_map (T := T) B.A X
  have h := e =≫ (times (Monad.FreeCoequalizer.π B) (𝟙 (T.free.obj X))).f
  rw [assoc,rightMap_nat] at h
  unfold leftMap at h
  erw [assoc (T.η.app B.A ▷ _),first_nat,← comp_whiskerRight_assoc,Monad.FreeCoequalizer.π_f,
    B.unit,id_whiskerRight,id_comp] at h
  exact h

end CatLib.CentralLocal

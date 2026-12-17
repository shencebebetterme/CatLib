/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:53:01 +08:00
-/
import CatLib.TensorCategory.Deequivariantization.Map

/-! # Client tests for de-equivariantizing an equivalence over `Rep(G)` -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.Deequivariantization
open CatLib.CategoricalGroupAction

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (J : FDRep k G ⥤ Center C) (K : FDRep k G ⥤ Center D)
    (F : C ⥤ D) [J.Braided] [K.Braided] [F.Monoidal] [F.IsEquivalence]
    (e : K ≅ J ⋙ FusionCenter.mapEquivalence F) [e.hom.IsMonoidal]

local notation "U" => (J ⋙ Center.forget C)
local notation "V" => (K ⋙ Center.forget D)
local notation "S" => (CentralSquare.ofEquivalence e)

example :
    letI := action (U)
    letI := action (V)
    ModuleEquivalence (Discrete G) (Modules (U)) (Modules (V)) :=
  (S).deequivariantizeEquivalence

example [F.Additive] [F.Linear k] : (S).deequivariantize.Linear k := by infer_instance

example :
    letI := moduleTensor J
    letI := moduleTensor K
    (S).deequivariantize.Monoidal := (S).deequivariantizeMonoidal

example (g : G) :
    letI := moduleTensor J
    letI := moduleTensor K
    letI := action (U)
    letI := action (V)
    letI := tensorAction J
    letI := tensorAction K
    letI := (S).deequivariantizeLinear
    letI := (S).deequivariantizeMonoidal
    (lineatorIso (S).deequivariantize g).hom.IsMonoidal :=
  (S).deequivariantize_lineator_monoidal g

#print axioms RightModules.restrictIsoEquivalence
#print axioms CentralMonObj.BaseChange.monoidal
#print axioms CentralMonObj.BaseChange.quotient_μ
#print axioms CentralMonObj.BaseChange.equivariantEquivalence
#print axioms CentralMonObj.BaseChange.lineator_monoidal
#print axioms CentralSquare.ofEquivalence
#print axioms CentralSquare.intertwines
#print axioms CentralSquare.deequivariantizeEquivalence
#print axioms CentralSquare.deequivariantizeMonoidal
#print axioms CentralSquare.deequivariantize_lineator_monoidal

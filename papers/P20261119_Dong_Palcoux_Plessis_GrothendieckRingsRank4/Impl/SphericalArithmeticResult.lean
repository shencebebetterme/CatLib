/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SphericalArithmetic
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCandidates
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SphericalArithmetic
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCandidates

/-! # Exclusion of the 196 primitive spherical-arithmetic candidates -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.FusionCenter CatLib.SelfDualSphericalization CatLib.RankFour
attribute [local instance] centerRigid

/-- The divisor norm test and the first two twist moments suffice for
all 196 primitive rows, including the irreducible quartic. -/
theorem primitive_spherical_arithmetic_check :
    sphericalArithmeticRows.all (fun P => !sphericalArithmeticTest P)=true := by
  native_decide

/-- No self-dual complex fusion category with a spherical structure realizes
one of the 196 primitive spherical-character candidates. -/
theorem not_mem_sphericalArithmeticRows {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical) :
    Parameters.read (ordinaryTensor e) ∉ sphericalArithmeticRows := by
  classical
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (CategoryTheory.Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (CategoryTheory.Center C))
  obtain ⟨h,mem,_,norm,mom⟩ := actual_spherical_arithmetic_factor sd e hu p hs
  have pass : sphericalArithmeticTest (Parameters.read (ordinaryTensor e))=true :=
    List.any_eq_true.mpr ⟨h,mem,Bool.and_eq_true_iff.mpr ⟨norm,mom⟩⟩
  intro row
  have fail := List.all_eq_true.mp primitive_spherical_arithmetic_check _ row
  simp [pass] at fail

end Papers.Rank4

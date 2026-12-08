module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.RTwoTwistIdentity
public import CatLib.NumberTheory.EighteenRoots

/-! # Exclusion of the last quadratic candidate in rank four -/

@[expose] public section
namespace CatLib.RankFour.RTwo
open CategoryTheory SelfDualSphericalization

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The first and second indicators of the putative R₂ category contradict
the rational trace of the eighteen squared roots. -/
theorem excluded (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (p : PivotalStructure C) (hs : p.IsSpherical) : categoryTable ℂ e≠table := by
  intro tab
  obtain ⟨ξ,tor,sum,t,squares⟩ := eighteen_twists sd e hu tab p hs
  let r : ℂ := (Real.sqrt 10:ℝ)
  have root : r^2=10 := by dsimp only [r]; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤10)
  have h := eighteen_roots_squared_trace ξ tor r root sum (-2) t (by simpa [r] using squares)
  norm_num at h

/-- The R₂ tuple cannot occur in a self-dual spherical census. -/
theorem read_ne (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    Parameters.read (ordinaryTensor e)≠⟨1,1,2,2,2,2,2,2,3,3⟩ := by
  intro h
  apply excluded sd e hu p hs
  have T := read_ordinaryTensor sd e hu
  rw [h] at T
  funext i j k
  have eq := congrFun (congrFun (congrFun T i) j) k
  have hCast : (table i j k:ℤ)=(⟨1,1,2,2,2,2,2,2,3,3⟩:Parameters).tensor i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have hZ : (categoryTable ℂ e i j k:ℤ)=(table i j k:ℤ) := eq.symm.trans hCast.symm
  exact_mod_cast hZ

end CatLib.RankFour.RTwo

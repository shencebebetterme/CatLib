/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:18:30 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SolvableTower
public import CatLib.Models.GradedVec.Twist.Dimension

/-! # Cyclic towers for twisted graded vector spaces

The degree of a simple is the degree of its unique homogeneous line. This
grading realizes the composition series of any finite solvable group inside
Vec_G^ω, independently of the characteristic or the associator cocycle.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω)
local notation "𝒱" => TwistedGradedVec ω h

/-- The grading of the fusion rules by the original group G. -/
def lineGrading [Fintype (SimpleClass 𝒱)] : FusionGrading k 𝒱 G where
  degree := (degreeClasses h).symm
  mul_degree i j l nz := by
    let e := degreeClasses h
    obtain ⟨g, rfl⟩ := e.surjective i
    obtain ⟨t, rfl⟩ := e.surjective j
    obtain ⟨s, rfl⟩ := e.surjective l
    change e.symm (e s) = e.symm (e g) * e.symm (e t)
    simp only [e.symm_apply_apply]
    obtain ⟨f, nonzero⟩ := (fusion_coeff_ne_zero_iff k _ _ _).mp nz
    let (a : G) : Simple (show 𝒱 from line k a) := inferInstanceAs (Simple (line k a))
    let rep (a : G) : (e a).rep ≅ (show 𝒱 from line k a) :=
      SimpleClass.repOfIso (C := GradedVec k G) (line k a)
    let prod : (e g).rep ⊗ (e t).rep ≅ (show 𝒱 from line k (g * t)) :=
      ((rep g) ⊗ᵢ (rep t)) ≪≫ GradedVec.lineTensorIso k g t
    let : Simple ((e g).rep ⊗ (e t).rep) := Simple.of_iso prod
    let : IsIso f := isIso_of_hom_simple nonzero
    let iso : (show 𝒱 from line k s) ≅ line k (g * t) :=
      (rep s).symm ≪≫ asIso f ≪≫ prod
    apply e.injective
    exact SimpleClass.of_eq_iff.mpr ⟨iso⟩

/-- For solvable G every twist Vec_G^ω is obtained by cyclic extensions of Vec. -/
theorem cyclicallyNilpotent_of_solvable [Group.IsSolvable G] :
    CyclicallyNilpotentSubcategory (⊤ : ObjectProperty 𝒱) := by
  let := SimpleClass.fintype k 𝒱
  let d := lineGrading h
  have bij : Function.Bijective d.degree := (degreeClasses h).symm.bijective
  apply d.cyclicallyNilpotent_of_solvable bij.surjective
  have neutral : d.component k 𝒱 1 = IsSumOfTensorUnits := by
    funext X
    apply propext
    rw [← simpleSupport_unit_iff k X]
    exact forall_congr' fun i => imp_congr_right fun _ =>
      ⟨fun e => bij.injective (e.trans d.degree_unit.symm), fun e => e ▸ d.degree_unit⟩
  rw [neutral, ← tensorSerreClosure_unit k]
  exact .trivial

end CatLib.TwistedGradedVec

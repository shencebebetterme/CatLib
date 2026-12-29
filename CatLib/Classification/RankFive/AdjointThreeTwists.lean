/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:08:33 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.Classification.RankFive.Modular.AdjointPhases
public import CatLib.FusionCategory.EtaleTwists
public import CatLib.Modular.MugerNondegeneracy
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # The twist spectrum of the adjoint SU(3) rule at level four

The adjoint Vafa equations determine all twists from the second nontrivial
label. This parameter is a seventh root. Its trivial value makes every
simple transparent, so the parameter is primitive in every nondegenerate
realization. No positivity assumption or preselected model is needed.
-/

@[expose] public section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Category
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (e : Fin 5 ≃ SimpleClass C)
    (h : categoryTable k e = table .adjointSU3Level4)
    (nd : IsMugerNondegenerate C) (r : RibbonStructure C)

include h nd r

/-- All nonidentity labels have primitive seventh-root twists. In the native
numbering the spectrum is exactly one, the cube, the primitive parameter,
and two copies of its inverse. -/
theorem adjoint_twists :
    ∃ z : kˣ, IsPrimitiveRoot z 7 ∧
      (fun i => Vafa.twistUnit k r (e i)) = ![1,z^3,z,z⁻¹,z⁻¹] := by
  let := Fintype.ofEquiv _ e
  let t (i : Fin 5) := Vafa.twistUnit k r (e i)
  obtain ⟨pr,powers⟩ := AdjointThreeFour.unit_phases k h r
  change t 3 ^ 7 = 1 at pr
  change ∀ i, t i = t 3 ^ AdjointThreeFour.degree i at powers
  have nz : t 3 ≠ 1 := by
    intro trivial
    have all (i : SimpleClass C) : Vafa.twistUnit k r i = 1 := by
      obtain ⟨j,rfl⟩ := e.surjective i
      exact (powers j).trans (by rw [trivial,one_pow])
    let := BraidedFusionCategory.ofExisting k C
    apply (by decide : (1 : Fin 5) ≠ 0)
    apply e.injective
    rw [((table_laws .adjointSU3Level4).simple_labels k e h).1]
    apply (isMugerNondegenerate_iff k).mp nd
    intro j
    unfold Centralizes
    apply hom_ext_from_simple k
    intro i f
    rw [Vafa.doubleBraiding_channel k r f,all,all,all]
    simp
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have prim : IsPrimitiveRoot (t 3) 7 := (orderOf_eq_prime pr nz) ▸ IsPrimitiveRoot.orderOf (t 3)
  refine ⟨(t 3)⁻¹, prim.inv, ?_⟩
  funext i
  change t i = _
  rw [powers]
  fin_cases i
  · exact pow_zero _
  · change t 3 ^ 4 = (t 3)⁻¹ ^ 3
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left ((pow_add (t 3) 4 3).symm.trans pr)
  · change t 3 ^ 6 = (t 3)⁻¹
    exact eq_inv_of_mul_eq_one_left ((pow_succ (t 3) 6).symm.trans pr)
  · exact (pow_one _).trans (inv_inv _).symm
  · exact (pow_one _).trans (inv_inv _).symm

theorem adjoint_twist_primitive (i : SimpleClass C) (ne : i ≠ fusionUnitClass k) :
    IsPrimitiveRoot (twistScalar k r i) 7 := by
  obtain ⟨z,p,t⟩ := adjoint_twists k e h nd r
  obtain ⟨i,rfl⟩ := e.surjective i
  apply (IsPrimitiveRoot.coe_units_iff (ζ := Vafa.twistUnit k r (e i))).mpr
  rw [show Vafa.twistUnit k r (e i) = _ from congrFun t i]
  fin_cases i
  · exact (ne (((table_laws .adjointSU3Level4).simple_labels k e h).1)).elim
  · exact p.pow_of_coprime 3 (by decide)
  · exact p
  · exact p.inv
  · exact p.inv

/-- The adjoint SU(3) rule at level four excludes proper connected
étale algebras in every nondegenerate ribbon realization. -/
theorem adjoint_anisotropic : IsCompletelyAnisotropic k C :=
  completelyAnisotropic_of_primitive_twists r (by decide : 2 < 7)
    (adjoint_twist_primitive k e h nd r)

end Category

end CatLib.RankFive

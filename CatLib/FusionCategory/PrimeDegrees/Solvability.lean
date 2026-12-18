/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:55:02 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.Quotient

/-! # Solvability from a single prime in the integral simple degrees -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open ClosedSimpleClasses FusionSeries
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 950000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type (u+1)} [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C] {p : ℕ}

attribute [local instance] FusionGrading.neutralFusionCategory subBraided

omit [CharZero k] in
theorem pointed_solvable (pt : IsPointedTensorCategory (C := C)) :
    IsSolvableFusion k C := by
  let := SimpleClass.fintype k C
  have t := ClosedSimpleClasses.cyclic_tower (nilpotent_of_pointed (k := k) pt)
    (⊤ : ClosedSimpleClasses k C)
  rw [property_top] at t
  exact solvable_of_cyclicallyNilpotent t

theorem solvable_of_adjoint [Fintype (SimpleClass C)]
    (h : IsSolvableFusion k (fusionUniversalGrading k C).neutralClasses.Category) :
    IsSolvableFusion k C := by
  let U := fusionUniversalGradingGroup k C
  let := fusionUniversalGradingGroup_finite k C
  let d := fusionUniversalGrading k C
  have f := fusionUniversalGrading_faithful k C
  let : IsMulCommutative U := (fusionBasedRingData (C := C) k).faithfulGrading_isMulCommutative
    (fusionBasedRingData_isFusion k).2 d f (fusionClassBasis_comm k)
  exact d.solvable f h

theorem Powers.solvable (s : Powers k C p) (hp : p.Prime) (int : IsIntegralFusion (C := C) k) :
    IsSolvableFusion k C := by
  obtain ⟨n,nz,size⟩ := int.globalFPDim_nat
  clear nz
  induction n using Nat.strong_induction_on generalizing C with
  | h n ih =>
    let := SimpleClass.fintype k C
    have step {D : Type (u+1)} [CategoryTheory.Category.{u} D] [BraidedFusionCategory k D]
        (a : IsIntegralFusion (C := D) k) (b : Powers k D p)
        (lt : fusionGlobalFPDim (C := D) k < fusionGlobalFPDim (C := C) k) :
        IsSolvableFusion k D := by
      obtain ⟨m,_,e⟩ := a.globalFPDim_nat
      rw [e,size] at lt
      exact ih m (by exact_mod_cast lt) b a e
    by_cases pt : IsPointedTensorCategory (C := C)
    · exact pointed_solvable pt
    let T := (fusionUniversalGrading k C).neutralClasses
    by_cases all : T = ⊤
    · obtain ⟨R,ne,t,le,z⟩ := s.transparent hp pt all
      obtain ⟨H,g,f,j,rfl⟩ := Deequivariantization.present t
      have gt := strictMono_fpDim (bot_lt_iff_ne_bot.mpr ne)
      rw [bottom_eq_trivial,fpDim_trivial,image_dim] at gt
      have sol := pointed_solvable (k := k) ((image j).pointed_iff_le_invertibles.mpr le)
      let := (FiniteGroupRepresentations.solvable_iff k H).mp
        (sol.of_full (presentation j _ rfl).symm.equiv.functor)
      obtain ⟨D,c,br,a,b,lt,h⟩ := s.quotient hp int j (by exact_mod_cast gt) z
      exact h (step a b lt)
    · have lt := strictMono_fpDim (lt_top_iff_ne_top.mpr all)
      rw [fpDim_top] at lt
      exact solvable_of_adjoint (step (T.integral_of_ambient int) (s.sub T) lt)

/-- Natale, Theorem 7.2. Only integral simple dimensions need be
powers of the given prime. The adjoint category is integral. -/
theorem solvable (w : IsWeaklyIntegralFusion (C := C) k) (hp : p.Prime)
    (powers : ∀ i : SimpleClass C, ∀ n : ℕ, fusionFPDim k i.rep = n → ∃ a : ℕ, n = p ^ a) :
    IsSolvableFusion k C := by
  let := SimpleClass.fintype k C
  let T := (fusionUniversalGrading k C).neutralClasses
  have int : IsIntegralFusion (C := T.Category) k := by
    intro X
    rw [T.fpDim_obj]
    apply (integralClasses_iff k _).mp
    apply w.adjoint_le_integral k
    rw [← fusionUniversalGrading_neutral k C]
    exact X.property
  apply solvable_of_adjoint
  refine Powers.solvable ?_ hp int
  intro i
  obtain ⟨n,_,d⟩ := int.exists_pos_nat i
  have e := d
  rw [T.fpDim_obj,fusionFPDim_iso k (T.underlyingRepIso i).symm] at e
  obtain ⟨a,rfl⟩ := powers _ n e
  exact ⟨a,d⟩

end CatLib.PrimeDegrees

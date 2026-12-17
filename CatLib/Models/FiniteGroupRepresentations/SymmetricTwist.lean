/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:31:58 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.IsocategoricalFunctor
public import CatLib.Models.FiniteGroupRepresentations.TransportedSymmetry
public import CatLib.Models.FiniteGroupRepresentations.SymmetricUniqueness

/-! # Recovering the group law from the transported symmetry -/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]
open CategoryTheory MonoidalCategory FiniteGroupRepresentations.Crossing
open scoped TensorProduct
variable [Fintype G] {H : Type} [Group H] [Finite H]
    (E : FDRep ℂ G ≌ FDRep ℂ H)
    [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal]
local notation "b" => transported E
local notation "br" => @SymmetricCategory.toBraidedCategory _ _ _ (transported E)

def recovered : Datum G where
  A := support (br)
  R := (perfect (b)).symm
  diag χ := by
    obtain ⟨x,rfl⟩ := (perfect (b)).surjective χ
    rw [MulEquiv.symm_apply_apply]
    exact transported_alternating E x
  invariant := invariant (b)

local notation "D" => recovered E
variable (S : (recovered E).System)
local notation "F" => Datum.System.functor S
local notation "C" => FDRep ℂ G

omit [Finite H] in
theorem interchange {V U : C} {g h : (D).A} {v : V} {w : U}
    (hv : Degree (br) g.val v) (hw : Degree (br) h.val w) :
    cross (br) V U (S.tensor V U (v ⊗ₜ[ℂ] w)) =
      S.tensor U V (w ⊗ₜ[ℂ] v) := by
  let χ := (D).R.symm g
  let ψ := (D).R.symm h
  have a : (D).Weight χ v := fun x => weight_act (b) (g := g) x hv
  have c : (D).Weight ψ w := fun x => weight_act (b) (g := h) x hw
  have e : S.j χ ψ * ψ g = S.j ψ χ := by
    have e := S.skew χ ψ
    rw [show (D).R χ = g from (D).R.apply_symm_apply g] at e
    rw [e,mul_div_cancel]
  rw [S.tensor_apply a c,S.tensor_apply c a,map_smul,hv,c g,TensorProduct.smul_tmul,TensorProduct.tmul_smul,
    smul_smul,← Units.val_mul,e]

@[instance_reducible] def braided :
    letI := (br)
    (F).Braided := by
  letI := (br)
  refine { (inferInstance : (F).Monoidal) with braided := fun V U => ?_ }
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro v w
  change cross (br) V U (S.tensor V U (v ⊗ₜ[ℂ] w)) = S.tensor U V (w ⊗ₜ[ℂ] v)
  rw [← sum_part (br) (V := V) v, ← sum_part (br) (V := U) w]
  simp only [TensorProduct.sum_tmul,TensorProduct.tmul_sum,map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases n : part (br) (V := V) g v = 0
  · simp [n]
  by_cases m : part (br) (V := U) h w = 0
  · simp [m]
  let x : (D).A := ⟨g,V,_,n,part_degree _ _ _⟩
  let y : (D).A := ⟨h,U,_,m,part_degree _ _ _⟩
  exact interchange E S (g := x) (h := y) (part_degree _ _ _) (part_degree _ _ _)

theorem group_recovered : Nonempty (H ≃* S.Twist) := by
  let := (br)
  let := transportedBraided E
  let : (F).asEquivalence.functor.Additive := inferInstanceAs (F).Additive
  let : (F).asEquivalence.functor.Linear ℂ := inferInstanceAs ((F).Linear ℂ)
  let : (F).asEquivalence.functor.Braided := braided E S
  exact Tannaka.group_unique E (F).asEquivalence

end CatLib.Isocategorical
